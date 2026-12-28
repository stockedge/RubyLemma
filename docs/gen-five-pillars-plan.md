# 5本柱 対応計画（任意Ruby独自マッチャー / eval・未実行動的コード / 共有メモリ・デッドロック・配送保証 / 複数DB操作の整合性 / 全CRuby命令とソース→バイトコードの正しさ）

基準コミット: `origin/main` (`21434947`, W1–W70 反映済み)
対象ランタイム: CRuby 3.4.13 (`+PRISM`, 全220命令 = 基本110命令 + `trace_*` 110命令), Lean 4.36.0, Rails 8.0.5.2 / ActiveRecord / ActiveJob / SQLite3 / RSpec 3.13.6
並列実装基盤: OpenCode Go (`opencode-go/deepseek-v4.1-flash`, 独立 git worktree による5並列実行)

---

## 0. 判定分類の厳格原則（未証明を成功扱いしない）

本計画およびすべての実装・検査・証明出力では、対象を必ず次の3区分に厳密に分離し、**未証明・未対応・判定不能を成功 (`proved` / `verified`) として扱わない**。

1. **証明済み・検査済み範囲 (`proved` / `checked`)**:
   - 明示された有限・型付き・標準演算仮定下のサブセットに対して、Lean 4 カーネル（`sorry`/`admit`/未承認 `axiom` なし）で定理を検証し、かつ実ランタイム（CRuby / RSpec / SQLite3 / ActiveJob / Ruby Thread）との差分・負例テストで照合したもの。
2. **無条件の万能判定が不可能 (`undecidable_or_impossible` / `unknown` 固定)**:
   - 計算理論上・分散システム理論上・物理的信頼境界上、無条件の自動万能判定が不可能な領域。
   - 例: チューリング完全な任意 Ruby コードの停止性・意味同値性（Rice の定理）、任意外部入力から生成される動的 `eval` 文字列の網羅性・到達可能性、任意スレッド数・無制限ヒープ・公平性仮定なしの Liveness / Exactly-Once（FLP / 二将軍問題）、外部 DB エンジン・OS・電源断の物理耐久性、CRuby C 実装・Prism パーサ・`InstructionSequence#to_a` 出力自体の完全性。
   - これらに該当する上位フィールド（`whole_program`, `dispatch`, `model_correspondence`, `whole_cruby_compiler_correctness`, `external_delivery_guarantee`, `power_loss_durability` 等）は、個別モデルの証明が成功しても **`unknown` を維持**する。
3. **現在の未対応・段階的拡張領域 (`unsupported` / `unknown` 返却、W71 以降で順次縮小)**:
   - 理論上は明示的前提のもとでモデル化・翻訳検証・反例検出が可能だが、W70 時点で未実装・未証明の領域。入力に含まれた場合は必ず fail-closed (`unknown` / `unsupported`) とし、推測で補完しない。

---

## 1. 5本柱ごとの現状（W1–W70）・不可能境界・未対応領域・W71–W75 並列実装計画

### 柱1: 任意 Ruby 独自マッチャー

| 区分 | 内容 |
| --- | --- |
| **W1–W70 既対応** | `RSpec::Matchers.define` の `match` / `match_when_negated`、番号付き引数 `_1`、ローカル代入・途中終了 `next`・短絡論理、同一定義内ヘルパー (`GenHelper`)、実行時観測と特異メソッド差し替え検知 (`W29–W34`)、文字列・配列・Hash の基本述語。 |
| **無条件の万能判定が不可能** | (1) 任意の副作用・外部I/O・C拡張・任意ループを含む Ruby マッチャーの停止性・全入力等価性。(2) 実行時の動的ディスパッチ（モンキーパッチ、`prepend`/`refine`、RSpec が全実行で同一定義を選ぶ保証）は静的万能判定不能（`dispatch: "unknown"` 維持）。(3) 有限の実行時観測から未観測入力への全称推論。 |
| **未対応領域（段階的拡張対象）** | `chain` 修飾子による設定メソッド付き DSL マッチャー、クラス定義カスタムマッチャー (`class M; def initialize; def matches?`)、インスタンス変数 (`@ivar`) を介した状態保持、再帰ヘルパー（停止測度付き）、複合マッチャーの自動合成、`failure_message` 副作用非干渉。 |
| **W71（今回並列実装・担当: `gen/p1-matcher`）** | **クラス定義カスタムマッチャーおよび `chain` 付きマッチャーのインスタンス変数モデル検証 (`Rails/GenMatcherChain.lean`, `lib/rails_formal/gen_matcher_chain.rb`, `tools/gen_matcher_chain.rb`, `test/gen_matcher_chain_test.rb`)**。<br>- Prism 構文木と CRuby YARV (`setinstancevariable`, `getinstancevariable`, `getlocal_WC_0`, 整数演算・比較・`abs`) を独立に解析。<br>- Lean で `initialize` + `chain` セッター + `matches?` / `does_not_match?` のインスタンス変数フレーム合成と翻訳正しさを証明（未設定 ivar は `none` として fail-closed、上書きチェーンの後勝ち意味論、別名 ivar の非干渉）。<br>- 実 RSpec 3.13.6 + CRuby 3.4.13 で正例・未チェーン nil 負例・ivar 破壊負例・演算子改変/証明改ざん負例を検査。<br>- `dispatch: "unknown"`, `arbitrary_matcher_equivalence: "unknown"` を維持。 |
| **W76+ 後続計画** | 複数引数 `chain`、条件分岐付き `initialize`、再帰ヘルパーの停止測度付き証明、`failure_message` 読み取り専用検査。 |

### 柱2: `eval`・未実行動的コード

| 区分 | 内容 |
| --- | --- |
| **W1–W70 既対応** | リテラル・分岐・文字列連結・補間・`join`・`%`・`format`/`sprintf` からの静的候補抽出（最大16候補・64件/ファイル・深さ8）、`guard_partition` / `guard_correspondence` / `GuardVM.replay` / `selected_eval`、保存済み `Binding` 連続 `eval` と実測比較 (`W11–W18`)、変数除数ゼロ除算・複数 `rescue`・算術 `ensure` (`W52–W54`)。 |
| **無条件の万能判定が不可能** | (1) 外部入力（DB/HTTP/環境変数/ファイル）や任意計算から動的に組み立てられる文字列の網羅的列挙・到達可能性。(2) 未実行コード片が実際の実行時に到達するか否かの一般判定。(3) `eval` 本体で実行される任意 Ruby 副作用・クラス定義変更の完全意味保存。したがって `whole_program`, `eval_site_status`, `unexecuted_reachability` は常に `unknown` を維持。 |
| **未対応領域（段階的拡張対象）** | `begin ... rescue ... else ... ensure ... end` における **`else` 節**（正常終了時のみ実行され、`else` 内の例外は外側の `rescue` に捕捉されない CRuby 意味論）、例外変数参照、未実行分岐の `else` 候補と `rescue` 候補の独立検証、`class_eval`/`module_eval`/`instance_eval` の定数・メソッド再定義スコープ。 |
| **W72（今回並列実装・担当: `gen/p2-eval`）** | **`eval` 引数計算の `rescue` + `else` + `ensure` 統合翻訳検証と未実行分岐検査 (`Rails/GenEvalElseEnsure.lean`, `lib/rails_formal/gen_eval_else_ensure.rb`, `tools/gen_eval_else_ensure.rb`, `test/gen_eval_else_ensure_test.rb`)**。<br>- CRuby 3.4.13 の例外表 (`seq[12]` の `:rescue` 保護区間終端が `else` の直前にある構造と、`:ensure` が `begin` と `else` の双方を覆う構造) を Prism 構文木と独立に照合。<br>- Lean で `elseOnlyOnNormal`（正常時のみ `else` が選ばれる）、`elseExceptionNotRescued`（`else` 内のゼロ除算は `rescue` に捕捉されない）、`ensureOverridesBoth`（`ensure` のゼロ除算が `else`・`rescue` 双方の結果を上書きする）、`correspondence`（全整数入力でのソースと YARV モデルの一致）を証明。<br>- 実 CRuby 3.4.13 での実測差分検査（正常→`else` 経路、本体ゼロ除算→`rescue` 経路、`else` 内ゼロ除算→未捕捉伝播経路、`ensure` ゼロ除算→上書き伝播経路、未実行候補の分離、改ざん負例）。<br>- `whole_program: "unknown"`, `unexecuted_branch_reachability: "unknown"`, `eval_body_semantics: "unknown"` を維持。 |
| **W77+ 後続計画** | `eval` 内部での例外送出と外側 `rescue` の結合、`class_eval`/`module_eval` の定数探索スコープ、例外変数 `=> e` の型付きメッセージ非依存経路。 |

### 柱3: 共有メモリ・デッドロック・配送保証

| 区分 | 内容 |
| --- | --- |
| **W1–W70 既対応** | 有限状態遷移探索（上限5000状態・256状態以下で `GenSchedule` Lean 証明）、循環待ち `wait_cycle` と `noFirstAdvance`、Mutex・共有メモリ・単一書き込み DB トランザクションの反例到達証明 `TraceWitness` + 実 Ruby スレッド再生 (`W19–W20`)、Outbox/Callback 公開モデル・SQLite/ActiveJob 子プロセス再起動再現・無限列 `Delivery.stream` (`W21–W22`)、公平性仮定付き `GenWal.retry_eventually` (`W45`)。 |
| **無条件の万能判定が不可能** | (1) 任意スレッド数・動的スレッド生成・無制限共有ヒープを持つ一般並行プログラムのデッドロック不在・データ競合不在の万能判定。(2) 公平なスケジューリング仮定・ネットワーク復旧仮定・永続重複排除仮定なしでの無条件の Liveness / Exactly-Once 配送（FLP 不可能性 / 二将軍問題）。(3) 実 OS スケジューラ・外部ブローカーとモデルの一致。 |
| **未対応領域（段階的拡張対象）** | 条件変数 (`ConditionVariable` の `wait`/`signal`/`broadcast`) による **Lost Wakeup デッドロック**（ロック循環がない待機停止）、読み書きロック (**RWLock**) の共有→排他アップグレード・デッドロック、有限 TTL / 追い出し付き重複排除インボックスによる Exactly-Once 破綻の境界証明、Ractor チャネル・接続プール枯渇。 |
| **W73（今回並列実装・担当: `gen/p3-sync`）** | **条件変数 (Lost Wakeup)・RWLock アップグレード・追い出し付き重複排除の形式モデルと実スレッド検査 (`Rails/GenSync.lean`, `lib/rails_formal/gen_sync.rb`, `tools/gen_sync.rb`, `test/gen_sync_test.rb`)**。<br>- Lean で (a) `lost_wakeup_reachable`（ガードなしの `signal` 先行で待機スレッドが永久ブロックする到達可能反例）、(b) `guarded_condvar_no_lost_wakeup`（Mutex 保護下の状態フラグ確認による Lost Wakeup 防止）、(c) `rwlock_upgrade_deadlock`（2スレッド共有読み取り保持からの排他昇格による循環デッドロック）、(d) `persistent_dedup_at_most_once` vs `evicted_dedup_allows_duplicate`（永続重複排除では高々1回だが、インボックス追い出し後の遅延再送では2回実行が起きる構成的反例）を証明。<br>- Ruby で有限状態 BFS 探索器＋実 Ruby `Thread`/`Mutex`/`ConditionVariable` による制御済み再現テスト（無期限ハングを避けるタイムアウト/同期キュー制御付き）と状態数超過時の `unknown` 返却を実装。<br>- `unbounded_threads: "unknown"`, `os_scheduler_fairness: "unknown"`, `external_broker_exactly_once: "unknown"` を維持。 |
| **W78+ 後続計画** | Ractor 共有可能/非共有境界モデル、リースタイムアウト付き分散ロックとフェンシングトークン、Active Record 接続プール枯渇デッドロック抽出。 |

### 柱4: 複数 DB 操作の整合性

| 区分 | 内容 |
| --- | --- |
| **W1–W70 既対応** | 単一 SQLite WAL での 2〜4+ 取引の複数コミット順 (`W35–W40`, `W69–W70`)、行間複合ガード再評価、取引内分岐 `db_if`、コミット前クラッシュ復旧、コミット後 ACK 喪失とべき等キー (`W41`)、送信側→受信側 SQLite の 2 DB 間 Outbox スナップショット/差分配送と再送収束 (`W42–W45`)。 |
| **無条件の万能判定が不可能** | (1) 独立複数 DB に対するネットワーク分断・コーディネータ永続障害下での無条件の非ブロッキング原子的強一貫性（CAP / 2PC ブロッキング問題）。(2) 外部 DB エンジン（SQLite/PostgreSQL/MySQL の C 実装）・OS ページキャッシュ・電源断に対する物理耐久性の形式証明。(3) 任意の生 SQL・トリガー・暗黙型変換・未モデル化分離レベルの意味保存。 |
| **未対応領域（段階的拡張対象）** | 複数独立 DB（Shard A + Shard B）にまたがる**双方向/横断トランザクション**（Naive Dual-Commit の部分的コミット破綻、**Saga 補償トランザクション**の最終整合性・べき等補償と中間ウィンドウでの観測可能不整合、独立 Snapshot Isolation 下での**横断 Write Skew**、コーディネータ直列化プロトコル）。 |
| **W74（今回並列実装・担当: `gen/p4-multidb`）** | **複数独立 SQLite DB (Shard A + Shard B) 横断整合性・Saga 補償・横断 Write Skew 検証 (`Rails/GenMultiDb.lean`, `lib/rails_formal/gen_multi_db.rb`, `tools/gen_multi_db.rb`, `test/gen_multi_db_test.rb`)**。<br>- Lean で (a) `naive_dual_commit_torn_state`（Shard A コミット後・Shard B コミット前のクラッシュによる横断総和違反の存在）、(b) `saga_compensation_restores_total` & `saga_compensation_idempotent`（永続 Saga ログ駆動のべき等補償による総和回復と重複補償耐性）、(c) `saga_intermediate_inconsistency_visible`（結果整合性でも実行中ウィンドウでは外部読み手が中間不整合を観測し得ることの明示証明）、(d) `cross_db_write_skew_exists`（独立2DBの Snapshot Isolation では単一 WAL と異なり競合エラーなしで横断不変条件を破る同時コミットが存在する構成的反例）、(e) `serialized_cross_db_preserves_invariant`（コーディネータ直列化下での不変条件保存）を証明。<br>- 2つの独立一時 SQLite WAL ファイル (`shard_a.sqlite3`, `shard_b.sqlite3`) + クラッシュ子プロセス (`exit! 79`) で4シナリオすべてを実ランタイム再現・差分照合。<br>- `external_db_engine_correctness: "unknown"`, `power_loss_durability: "unknown"`, `arbitrary_sql_equivalence: "unknown"` を維持。 |
| **W79+ 後続計画** | 3+ シャードへの拡張、Rails `connected_to(shard:)` 通知からの自動マルチDB抽出、2PC Prepared-Log ブロッキング状態のモデル化。 |

### 柱5: 全 CRuby 命令とソース→バイトコードの正しさ

| 区分 | 内容 |
| --- | --- |
| **W1–W70 既対応** | CRuby 3.4.13 全 220 命令カタログ（基本 110 命令 + `trace_*` 110 命令）のうち **54/220 命令**を条件付き対応。`GenRuby`, `GenBranch`, `GenLocals`, `GenLoop`, `GenArray`, `GenHash`, `GenText`, `GenHelper` により Prism 構文木と YARV 命令列を独立解析し、W59–W68 で未正規化 YARV の直接デコード・ラベル解決・フレームスロット・整数演算展開・短絡分岐/否定を Lean 内で検証。 |
| **無条件の万能判定が不可能** | (1) CRuby C コンパイラ (`compile.c`) および VM 実行器 (`insns.def` / `vm_insnhelper.c`) 自体の全入力正当性は、Ruby ソースと YARV の翻訳検証だけでは証明不能（C 実装・LLVM 検証が必要）。(2) 動的再定義・refinements・C 拡張・`eval`・`invokebuiltin` を含む任意 Ruby プログラム全体の意味保存。(3) `Prism.parse` と `RubyVM::InstructionSequence#to_a` の出力自体（TCB 信頼境界）。 |
| **未対応領域（段階的拡張対象）** | 残り 56 個の基本命令（`nop`, `branchnil`, `opt_ary_freeze`, `opt_hash_freeze`, `duphash`, `newhash`, `opt_reverse`, `expandarray`, `dupn`, `setn`, `adjuststack`, `getlocal`, `setlocal`, `setlocal_WC_1`, `getinstancevariable`, `setinstancevariable`, `opt_aset`, `opt_aset_with`, `checkkeyword`, `invokeblock`, `toregexp`, `opt_regexpmatch2`, `throw` 等）と 110 個の `trace_*` 計測ミラー命令の厳密分類および純粋サブセットの段階的 Lean 化。 |
| **W75（今回並列実装・担当: `gen/p5-opcodes`）** | **全 220 CRuby 3.4.13 命令完全分類監査と拡張純粋命令群の直接 YARV 翻訳検証 (`Rails/GenOpcodeExt.lean`, `lib/rails_formal/gen_opcode_ext.rb`, `tools/gen_opcode_ext.rb`, `test/gen_opcode_ext_test.rb`)**。<br>- 新規純粋命令の Lean 操作的意味論・直接デコーダ・翻訳保存定理を追加:<br>  1. `nop`（無操作）<br>  2. `branchnil`（安全ナビゲーション `x&.abs` / `x&.succ` の Option 意味論）<br>  3. `opt_ary_freeze`（凍結整数配列リテラル `[1,2,3].freeze[i]`）<br>  4. `opt_hash_freeze` / `duphash` / `newhash`（リテラル/動的値 Hash 構築とキー参照）<br>  5. `opt_reverse`（3変数以上の多重代入 `a, b, c = c, a, b`）<br>  6. `expandarray`（固定長配列の分解代入 `a, b = xs`）<br>- **全 220 命令の機械検査分類台帳**: `RubyVM::INSTRUCTION_NAMES` 全 220 命令を `(a) conditionally_verified`, `(b) expandable_unmodeled`, `(c) dynamic_vm_or_runtime_unmodeled`, `(d) trace_mirror`（各 `trace_<op>` が基本命令 `<op>` と 1対1 対応）の 4 区分へ過不足なく分割し、未分類 0・重複 0 を機械検証。<br>- 実 CRuby 3.4.13 で各命令を実際にコンパイル・実行して Lean 評価結果と差分照合し、命令改ざん・フラグ改ざん・未対応命令混入の負例を拒否。<br>- `whole_cruby_compiler_correctness: "unknown"`, `dynamic_redefinition_absence: "unknown"` を維持。 |
| **W80+ 後続計画** | `getlocal`/`setlocal`/`setlocal_WC_1`（深階層クロージャ）、`opt_aset`/`opt_aset_with`（鮮度保証更新）、`checkkeyword`（キーワード引数）、`invokeblock`（高階ブロック）、`toregexp`/`opt_regexpmatch2`（有限オートマトン正規表現）。 |

---

## 2. 並列実行 DAG とファイル所有権（OpenCode Go 5並列）

5本の柱 W71–W75 は互いに完全に独立した新規ファイル群を所有するため、競合ゼロで同時並列実行できる。

```mermaid
flowchart LR
  Base["origin/main (21434947) + Plan"] --> W71["W71: gen/p1-matcher (OpenCode Go)"]
  Base --> W72["W72: gen/p2-eval (OpenCode Go)"]
  Base --> W73["W73: gen/p3-sync (OpenCode Go)"]
  Base --> W74["W74: gen/p4-multidb (OpenCode Go)"]
  Base --> W75["W75: gen/p5-opcodes (OpenCode Go)"]
  W71 --> Audit["独立監査・Lean公理検査・実ランタイム再検証"]
  W72 --> Audit
  W73 --> Audit
  W74 --> Audit
  W75 --> Audit
  Audit --> Merge["feat/gen-five-pillars 統合・Rails.lean/GEN_RSPEC.md 更新"]
```

| 作業ID | ブランチ / Worktree | 所有ファイル（排他） |
| --- | --- | --- |
| W71 | `gen/p1-matcher` (`../gen-p1-matcher`) | `Rails/GenMatcherChain.lean`, `lib/rails_formal/gen_matcher_chain.rb`, `tools/gen_matcher_chain.rb`, `test/gen_matcher_chain_test.rb` |
| W72 | `gen/p2-eval` (`../gen-p2-eval`) | `Rails/GenEvalElseEnsure.lean`, `lib/rails_formal/gen_eval_else_ensure.rb`, `tools/gen_eval_else_ensure.rb`, `test/gen_eval_else_ensure_test.rb` |
| W73 | `gen/p3-sync` (`../gen-p3-sync`) | `Rails/GenSync.lean`, `lib/rails_formal/gen_sync.rb`, `tools/gen_sync.rb`, `test/gen_sync_test.rb` |
| W74 | `gen/p4-multidb` (`../gen-p4-multidb`) | `Rails/GenMultiDb.lean`, `lib/rails_formal/gen_multi_db.rb`, `tools/gen_multi_db.rb`, `test/gen_multi_db_test.rb` |
| W75 | `gen/p5-opcodes` (`../gen-p5-opcodes`) | `Rails/GenOpcodeExt.lean`, `lib/rails_formal/gen_opcode_ext.rb`, `tools/gen_opcode_ext.rb`, `test/gen_opcode_ext_test.rb` |

## 3. 受入基準（全作業共通）

1. Lean ファイルに `sorry`、`admit`、未承認 `axiom` が一切含まれないこと（`#print axioms` で `propext`, `Classical.choice`, `Quot.sound` のみ許可）。
2. `lean Rails/Gen*.lean` および統合後の `lake build Rails` が終了コード 0 で通過すること。
3. 実ランタイム（CRuby 3.4.13、RSpec 3.13.6、SQLite3 2.6.0、Ruby `Thread`/`Mutex`/`ConditionVariable`）で正例・負例・反例・境界超過・改ざん検出がすべて実行・検証されること。
4. 無条件の万能判定が不可能な項目と未対応項目が明示的に `unknown` として出力され、成功扱いされないこと。
5. `main` への直接 push・Issue の自動 Close を行わないこと。

---

## 4. 第2波（W76–W80）5並列拡張計画

第1波（W71–W75、`6c018ae5` 統合済み、32 Lean 定理・32 テスト 642 アサーション全通過）に続き、各柱の未対応領域をさらに縮小する第2波（W76–W80）を排他ファイル所有権で 5 並列実行する。

| 作業ID | 柱 | ブランチ / Worktree | 所有ファイル（排他） | 新規到達内容と境界 |
| --- | --- | --- | --- | --- |
| **W76** | 柱1: 任意 Ruby 独自マッチャー | `gen/w76-matcher` (`../gen-w76-matcher`) | `Rails/GenMatcherCapture.lean`, `lib/rails_formal/gen_matcher_capture.rb`, `tools/gen_matcher_capture.rb`, `test/gen_matcher_capture_test.rb` | 複数引数 `chain`・条件分岐 `initialize`（両枝代入の全域性 vs 片枝未初期化反例）・`RSpec::Matchers.define` の外側ブロック引数キャプチャ (`getlocal_WC_1`) と `@ivar` (`getinstancevariable`) 混在の短絡論理 (`&&`/`||`) 検証。`whole_program`/`dispatch`/`arbitrary_matcher_equivalence` は `unknown` 維持。 |
| **W77** | 柱2: `eval`・未実行動的コード | `gen/w77-eval` (`../gen-w77-eval`) | `Rails/GenEvalNestedException.lean`, `lib/rails_formal/gen_eval_nested_exception.rb`, `tools/gen_eval_nested_exception.rb`, `test/gen_eval_nested_exception_test.rb` | `eval` **内部**の未実行候補コードで発生するゼロ除算例外が `eval` 境界を越えて外側の `begin ... rescue ... [else ...] [ensure ...] end` に伝播・捕捉・上書きされる結合意味論の Lean 証明と CRuby 3.4.13 実測差分検査。`whole_program`/`unexecuted_branch_reachability`/`arbitrary_eval_soundness` は `unknown` 維持。 |
| **W78** | 柱3: 共有メモリ・デッドロック・配送保証 | `gen/w78-sync` (`../gen-w78-sync`) | `Rails/GenPoolFence.lean`, `lib/rails_formal/gen_pool_fence.rb`, `tools/gen_pool_fence.rb`, `test/gen_pool_fence_test.rb` | 有限接続プール枯渇デッドロック（ロック循環なしの資源枯渇反例 vs 容量十分/単一保持安全証明）＋分散リースタイムアウト後の古いワーカー書き込み上書き反例 vs 単調フェンシングトークンによる恒久的排除の Lean 証明と実 Ruby `Thread`/SQLite 再現。`unbounded_threads`/`clock_drift_safety_without_fencing`/`os_scheduler_fairness`/`external_network_partition_liveness` は `unknown` 維持。 |
| **W79** | 柱4: 複数 DB 操作の整合性 | `gen/w79-multidb` (`../gen-w79-multidb`) | `Rails/GenThreeShard2pc.lean`, `lib/rails_formal/gen_three_shard_2pc.rb`, `tools/gen_three_shard_2pc.rb`, `test/gen_three_shard_2pc_test.rb` | 3 独立 SQLite WAL シャード + 永続コーディネータ DB による 2 相コミット (2PC) 準備・コミットべき等性・アボート復旧、および**コーディネータ障害時の PREPARED 状態ブロッキング不可能性定理**（局所ビュー識別不能な 2 履歴の存在）を Lean 証明＋子プロセス `exit! 81` で実 SQLite 再現。`external_db_engine_correctness`/`power_loss_durability`/`non_blocking_2pc_under_coordinator_crash`/`arbitrary_sql_equivalence` は `unknown` 維持。 |
| **W80** | 柱5: 全 CRuby 命令とソース→バイトコードの正しさ | `gen/w80-opcodes` (`../gen-w80-opcodes`) | `Rails/GenOpcodeDeep.lean`, `lib/rails_formal/gen_opcode_deep.rb`, `tools/gen_opcode_deep.rb`, `test/gen_opcode_deep_test.rb` | 深階層クロージャ (`getlocal`, `setlocal`, `setlocal_WC_1`)・鮮度保証更新 (`opt_aset`, `opt_aset_with`, `dupn`, `setn`)・計算既定値付きキーワード引数 (`checkkeyword`) の 8 命令を追加検証し、CRuby 3.4.13 全 220 命令の条件付き対応を **72/220（基本 110 命令中 72 = 65.5%、220/220 完全分類・未分類 0・重複 0）** へ拡張。`whole_cruby_compiler_correctness`/`dynamic_redefinition_absence` は `unknown` 維持。 |

---

## 5. 第3波（W81–W85）5並列拡張 ＋ 第4波（W86 統合監査器）計画

第1波（W71–W75）および第2波（W76–W80、累計 61 Lean 定理・60 テスト 1288 アサーション全通過）に続き、各柱の残存拡張領域を攻略する第3波（W81–W85）を 5 並列実行し、最後に全 5 本柱を束ねる統合監査器（W86）で機械検査可能な保証マトリクスを完成させる。

| 作業ID | 柱 | ブランチ / Worktree | 所有ファイル（排他） | 新規到達内容と境界 |
| --- | --- | --- | --- | --- |
| **W81** | 柱1: 任意 Ruby 独自マッチャー | `gen/w81-matcher` (`../gen-w81-matcher`) | `Rails/GenMatcherRecursive.lean`, `lib/rails_formal/gen_matcher_recursive.rb`, `tools/gen_matcher_recursive.rb`, `test/gen_matcher_recursive_test.rb` | 停止測度付き再帰マッチャーヘルパー（減少測度 `Nat` による全入力停止証明 vs 減少しない無限再帰の fail-closed 検出）、複合マッチャー自動合成 (`.and`/`.or`/`&`/`|`)、`failure_message` 副作用非干渉（ivar 変更・外部呼び出し検出）。`whole_program`/`dispatch`/`arbitrary_matcher_equivalence` は `unknown` 維持。 |
| **W82** | 柱2: `eval`・未実行動的コード | `gen/w82-eval` (`../gen-w82-eval`) | `Rails/GenEvalMetaprog.lean`, `lib/rails_formal/gen_eval_metaprog.rb`, `tools/gen_eval_metaprog.rb`, `test/gen_eval_metaprog_test.rb` | `class_eval`/`module_eval`/`instance_eval` 静的メソッド定義候補のレキシカル定数 vs 継承定数探索スコープ検証＋例外変数 `rescue ZeroDivisionError => e` のメッセージ非依存型検査経路。`whole_program`/`unexecuted_branch_reachability`/`arbitrary_eval_soundness` は `unknown` 維持。 |
| **W83** | 柱3: 共有メモリ・デッドロック・配送保証 | `gen/w83-sync` (`../gen-w83-sync`) | `Rails/GenRactorComposite.lean`, `lib/rails_formal/gen_ractor_composite.rb`, `tools/gen_ractor_composite.rb`, `test/gen_ractor_composite_test.rb` | CRuby 3.4.13 実 `Ractor` 隔離・共有可能/非共有オブジェクト境界検証＋接続プールと Mutex の異種資源順序逆転複合デッドロック（反例 vs 統一ロック順序安全証明）＋有限再送キューの Dead-Letter Queue (DLQ) メッセージ保存則 (`inFlight + acked + dlq = totalEnqueued`)。`unbounded_threads`/`os_scheduler_fairness`/`external_broker_exactly_once`/`ractor_runtime_soundness` は `unknown` 維持。 |
| **W84** | 柱4: 複数 DB 操作の整合性 | `gen/w84-multidb` (`../gen-w84-multidb`) | `Rails/GenMultiDbRails.lean`, `lib/rails_formal/gen_multi_db_rails.rb`, `tools/gen_multi_db_rails.rb`, `test/gen_multi_db_rails_test.rb` | **Rails 8 `ActiveRecord` 実マルチ DB（2 独立 SQLite DB＋`ActiveSupport::Notifications` 自動抽出）**の横断送金・ロールバック・Write Skew 検証＋**3PC (Three-Phase Commit) の非ブロッキング条件 vs ネットワーク分断スプリットブレイン反例**（W79 の 2PC ブロッキング不可能性と対比し CAP/FLP 境界を形式完結）。`external_db_engine_correctness`/`power_loss_durability`/`partition_tolerant_strong_consistency`/`arbitrary_sql_equivalence` は `unknown` 維持。 |
| **W85** | 柱5: 全 CRuby 命令とソース→バイトコードの正しさ | `gen/w85-opcodes` (`../gen-w85-opcodes`) | `Rails/GenOpcodeStruct.lean`, `lib/rails_formal/gen_opcode_struct.rb`, `tools/gen_opcode_struct.rb`, `test/gen_opcode_struct_test.rb` | 15 個の新規 CRuby 3.4.13 構造化命令（`putself`, `send`, `invokeblock`, `getblockparam`, `getblockparamproxy`, `setblockparam`, `throw`, `intern`, `toregexp`, `opt_regexpmatch2`, `sendforward`, `checkmatch`, `checktype`, `adjuststack`, `pushtoarraykwsplat`）の直接 YARV 意味論＋翻訳検証を追加し、**87/220（基本 110 命令中 87 = 79.1%、全 220 命令重複 0・未分類 0）** へ拡張。`whole_cruby_compiler_correctness`/`dynamic_redefinition_absence` は `unknown` 維持。 |
| **W86** | 全5柱統合監査（第4波） | `feat/gen-five-pillars` | `lib/rails_formal/gen_five_pillars_audit.rb`, `tools/gen_five_pillars_audit.rb`, `test/gen_five_pillars_audit_test.rb` | W71–W85 全 15 モジュールを横断集計し、`proved` / `undecidable_or_impossible` / `unsupported` の 3 区分保証マトリクスと Lean 公理監査・CRuby 220 命令内訳・実ランタイム証拠を単一 JSON レポートとして生成・検証する統合 CLI。 |

---

## 6. 第5波（W87–W91）5並列拡張 ＋ 第6波（W92–W93 全 220 命令完遂・統合監査 v2）計画

第1〜4波（W71–W86、累計 15 Lean モジュール・89 定理・87/220 命令・89 新規テスト 2,102 アサーション全通過）に続き、拡張可能ギャップを極限まで解消し、**CRuby 3.4.13 全 220 命令（基本 110 命令 100% ＋ `trace_*` 110 命令双模倣 100%）の明示的前提条件付き完全検証**および各柱の原理的不可能性定理の Lean 形式化を達成する。

| 作業ID | 柱 | ブランチ / Worktree | 所有ファイル（排他） | 新規到達内容と境界 |
| --- | --- | --- | --- | --- |
| **W87** | 柱1: 任意 Ruby 独自マッチャー | `gen/w87-matcher` (`../gen-w87-matcher`) | `Rails/GenMatcherMutual.lean`, `lib/rails_formal/gen_matcher_mutual.rb`, `tools/gen_matcher_mutual.rb`, `test/gen_matcher_mutual_test.rb` | 相互再帰マッチャーヘルパ（結合減少測度による全入力停止証明・非減少相互再帰反例）、複合マッチャー完全ブール代数（分配則・二重否定・De Morgan）、`description`/`failure_message_when_negated` 純粋性、および **Lean 対角線論法による任意マッチャー停止性/同値性決定不能定理**。`whole_program`/`dispatch`/`arbitrary_matcher_equivalence` は `unknown` 維持。 |
| **W88** | 柱2: `eval`・未実行動的コード | `gen/w88-eval` (`../gen-w88-eval`) | `Rails/GenEvalInstanceHier.lean`, `lib/rails_formal/gen_eval_instance_hier.rb`, `tools/gen_eval_instance_hier.rb`, `test/gen_eval_instance_hier_test.rb` | `instance_eval`（文字列 vs ブロックの `@ivar`・レキシカル捕捉スコープ）＋ `binding.eval` 閉候補検証＋**多段 Ruby 例外階層**（`StandardError` > `RuntimeError`, `NameError` > `NoMethodError`, `IndexError` > `KeyError`, `ArgumentError`, `ZeroDivisionError`）の順序ディスパッチ＆未実行 `eval` 内シャドー化 `rescue` 節検出。`whole_program`/`unexecuted_branch_reachability`/`arbitrary_eval_soundness` は `unknown` 維持。 |
| **W89** | 柱3: 共有メモリ・デッドロック・配送保証 | `gen/w89-sync` (`../gen-w89-sync`) | `Rails/GenOutboxWfg.lean`, `lib/rails_formal/gen_outbox_wfg.rb`, `tools/gen_outbox_wfg.rb`, `test/gen_outbox_wfg_test.rb` | 一般 N 資源 **Wait-For Graph (WFG)** 定理（厳密全順序獲得⇒無デッドロック／循環保持待機⇒デッドロック到達）＋ **Transactional Outbox + Relay + 永続重複排除 Inbox + DLQ** エンドツーエンド実質一回（Effectively-once）証明＋無 Outbox 障害ロスト反例（実 SQLite WAL + Ruby Thread + `exit! 83`）。`unbounded_threads`/`os_scheduler_fairness`/`external_broker_exactly_once` は `unknown` 維持。 |
| **W90** | 柱4: 複数 DB 操作の整合性 | `gen/w90-multidb` (`../gen-w90-multidb`) | `Rails/GenMultiDbQuorum.lean`, `lib/rails_formal/gen_multi_db_quorum.rb`, `tools/gen_multi_db_quorum.rb`, `test/gen_multi_db_quorum_test.rb` | **Quorum Intersection 定理**（`|Q1| + |Q2| > N ⇒ Q1 ∩ Q2 ≠ ∅`）＋ 3シャード過半数クォーラム線形化性・1シャード障害耐性・少数派分断スプリットブレイン防止（CAP トレードオフ形式化）＋実 **Rails 8 ActiveRecord 3独立 SQLite WAL DB** + `ActiveSupport::Notifications` 自動抽出検証。`external_db_engine_correctness`/`power_loss_durability`/`partition_tolerant_strong_consistency`/`arbitrary_sql_equivalence` は `unknown` 維持。 |
| **W91** | 柱5A: CRuby 残り全 23 基本命令（110/110 = 100%） | `gen/w91-opcodes` (`../gen-w91-opcodes`) | `Rails/GenOpcodeFullBase.lean`, `lib/rails_formal/gen_opcode_full_base.rb`, `tools/gen_opcode_full_base.rb`, `test/gen_opcode_full_base_test.rb` | 残り全 23 基本命令（拡張可能 2: `concatarray`, `splatkw` ＋ 動的 VM 21: `defineclass`, `defined`, `definedivar`, `definemethod`, `definesmethod`, `getclassvariable`, `getconstant`, `getglobal`, `getspecial`, `invokebuiltin`, `invokesuper`, `invokesuperforward`, `once`, `opt_getconstant_path`, `opt_invokebuiltin_delegate`, `opt_invokebuiltin_delegate_leave`, `putspecialobject`, `setclassvariable`, `setconstant`, `setglobal`, `setspecial`）を閉世界有界 VM 状態モデルで形式証明し **110/110 基本命令 100%** 達成。開世界動的再定義・C 拡張・`whole_cruby_compiler_correctness` は `unknown` 維持。 |
| **W92** | 柱5B: 全 110 `trace_*` 双模倣（220/220 = 100%） | `gen/w92-trace` (`../gen-w92-trace`) | `Rails/GenOpcodeTraceBisim.lean`, `lib/rails_formal/gen_opcode_trace_bisim.rb`, `tools/gen_opcode_trace_bisim.rb`, `test/gen_opcode_trace_bisim_test.rb` | 110 基本命令 ↔ 110 `trace_*` 命令の 1 対 1 全単射と無副作用 `TracePoint` 下の観測双模倣定理（**220/220 命令 100% 条件付き検証済**）＋状態変更 `TracePoint` による双模倣破壊反例を CRuby 3.4.13 実 `TracePoint` で検証。`arbitrary_tracepoint_hooks`/`whole_cruby_compiler_correctness` は `unknown` 維持。 |
| **W93** | 全5柱統合監査 v2 & Ractor 隔離安定化 | `feat/gen-five-pillars` | `lib/rails_formal/gen_ractor_composite.rb`, `lib/rails_formal/gen_five_pillars_audit.rb`, `test/gen_five_pillars_audit_test.rb`, `Rails.lean`, `GEN_RSPEC.md` | Windows CRuby 3.4 実験的 `Ractor` の子プロセス隔離化による単一プロセス全テスト実行安定化＋全 21 Lean モジュール（W71–W92）・全コア定理 `#print axioms` 監査・220/220 命令完全網羅・5 領域ライブプローブ統合検証。 |
