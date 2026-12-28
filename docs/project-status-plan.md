# Project Status 9-Capability Verification & Proof Plan (W172–W181)

本計画は `README.md` の **Project status** 9能力それぞれについて、既存の `W143–W171` および `W71–W93` の到達点を踏まえ、**OpenCode Go (`opencode-go/deepseek-v4.1-flash`) の並列活用**によって Lean 4 形式証明・実ランタイム検査（CRuby 3.4.13 / RSpec 3.13.6 / Minitest / Rails 8.0.5.2 ActiveRecord / SQLite3 WAL）・差分テストを前進させるとともに、**数学的・原理的に自動化/無条件判定が不可能な研究境界 (`unknown` / `research`) と検証済みサブセットを厳密に区別する**ことを目的とする。

## 1. 9能力の現状・強化目標・境界分離

| Cap | 能力（README Project status） | 現状ラベル | 作業ID | 所有ファイル（排他） | 新規 Lean 4 証明・実ランタイム検査 | 明示的 `unknown` / 研究境界 |
|---|---|---|---|---|---|---|
| **C1** | Restricted Lean → Ruby compilation | Partial | **W172** | `Rails/CapCompilerBridge.lean`, `lib/rails_formal/cap_compiler_bridge.rb`, `tools/cap_compiler_bridge.rb`, `test/cap_compiler_bridge_test.rb` | 4段エンドツーエンド精錬（LCNF → Core → Ruby AST → 全域プリンタ/パーサ往復 → YARV 実行、Int/Bool/String/Option/List/Let/If/Cases/Call）＋実 CRuby 3.4.13 ISeq 差分実行 | `partial` な `LeanRuby.Emit.printExpr` 全体・CRuby C VM 内部 |
| **C2** | RSpec expectation extraction | Experimental | **W173** | `Rails/CapRspecExtraction.lean`, `lib/rails_formal/cap_rspec_extraction.rb`, `tools/cap_rspec_extraction.rb`, `test/cap_rspec_extraction_test.rb` | `describe`/`context`/`let` 上書き・`to`/`not_to` 極性・1対1トレース全単射・複合マッチャー抽出健全性＋実 RSpec 3.13.6 差分検証 | 任意 RSpec DSL メタプログラミング・開世界モンキーパッチ |
| **C3** | Minitest extraction | Experimental | **W174** | `Rails/CapMinitestExtraction.lean`, `lib/rails_formal/cap_minitest_extraction.rb`, `tools/cap_minitest_extraction.rb`, `test/cap_minitest_extraction_test.rb` | `setup`/`teardown` 隔離・クラス継承・`assert`/`refute` 双対性・1対1トレース再束縛・`assert_raises`/`assert_in_delta`/`assert_includes`＋実 Minitest フック差分検証 | 任意 Minitest マクロ・動的アサーション生成 |
| **C4** | Specification candidate generation | Experimental | **W175** | `Rails/CapCandidateGen.lean`, `lib/rails_formal/cap_candidate_gen.rb`, `tools/cap_candidate_gen.rb`, `test/cap_candidate_gen_test.rb` | バージョン空間健全性・宣言ファミリ内完全性・CEGIS 識別反例による単調縮小/有限停止・空空間によるファミリ不足証人・唯一残存候補でも未承認定理＋実サブプロセス CEGIS ループ | 宣言ファミリ外の真の業務仕様・自律的規範承認 |
| **C5** | Specification ambiguity detection | Partial | **W176** | `Rails/CapAmbiguityDetect.lean`, `lib/rails_formal/cap_ambiguity_detect.rb`, `tools/cap_ambiguity_detect.rb`, `test/cap_ambiguity_detect_test.rb` | 2変数割引丸め曖昧性（全 `Int × Int` 上の `p*(100-r)/100` vs `p - p*r/100` 一致集合と `(101, 10)` 反例）・区分関数同値性・多変数線形/ブール CNF 識別証人＋無界候補空間完全性の不可能性定理 | 任意決定不能述語の曖昧性判定・無界候補網羅 |
| **C6** | Specification-only question answering | Experimental | **W177** | `Rails/CapSpecQA.lean`, `lib/rails_formal/cap_spec_qa.rb`, `tools/cap_spec_qa.rb`, `test/cap_spec_qa_test.rb` | ゼロハルシネーション全ゲート・SHA-256 ダイジェスト改ざん無効化・PR 差分境界検出（`<= 100_000` vs `< 100_000`）・多段契約グラフ合成健全性・範囲外/未規定の厳格拒否＋実 CRuby QA 評価 | モデル外副作用（メール/通知/Webhook）・未承認規範回答 |
| **C7** | Rails and ActiveRecord replay | Limited scenarios | **W178** | `Rails/CapRailsReplay.lean`, `lib/rails_formal/cap_rails_replay.rb`, `tools/cap_rails_replay.rb`, `test/cap_rails_replay_test.rb` | `before_validation`/`before_save`/`after_commit`/`after_rollback` 順序・バリデーション失敗中断・楽観ロック（`lock_version`）・DB UNIQUE 制約・ロールバック分離＋実 Rails 8 ActiveRecord SQLite WAL リプレイ | 任意生 SQL / DB トリガ / 外部サービス / DB エンジン C 実装 |
| **C8** | Arbitrary Rails application verification | Research | **W179** | `Rails/CapRailsAppVerify.lean`, `lib/rails_formal/cap_rails_app_verify.rb`, `tools/cap_rails_app_verify.rb`, `test/cap_rails_app_verify_test.rb` | 仮定保証（Assume-Guarantee）多層合成定理（Auth ∧ StrongParams ∧ ModelValidation ∧ DbConstraint）・認証迂回/マスアサインメント反例・層間ドリフト検出・**全アプリ無条件検証器不可能性定理**＋実 Rails 8 多層フィクスチャ検証 | 任意未知 Rails アプリ全体検証（`unknown` / `research`） |
| **C9** | Fully automated business-rule recovery | Research | **W180** | `Rails/CapRuleRecovery.lean`, `lib/rails_formal/cap_rule_recovery.rb`, `tools/cap_rule_recovery.rb`, `test/cap_rule_recovery_test.rb` | 複数ソース（テスト＋モデル＋DB スキーマ）横断回収・層間矛盾検出・コード変更による承認失効・人間承認必須定理・**オラクルなしではバグと意図が識別不能である定理**＋実 Rails 8 多ソース回収・署名レビュー束 | 人間承認なしの完全自律規範業務ルール確定（`unknown` / `research`） |
| **Master** | 9能力統合ステータス監査 | Audit | **W181** | `lib/rails_formal/cap_status_audit.rb`, `tools/cap_status_audit.rb`, `test/cap_status_audit_test.rb`, `Rails.lean`, `GEN_RSPEC.md`, `README.md` | W172–W180 全 9 Lean モジュール・54 コア定理の `#print axioms` 監査、禁止語 0 検査、9能力ライブランタイムプローブ、および保守的ラベルを誇張せず境界を分離した `project_status_audit.json` 生成 | 全研究境界・開世界境界を厳格に `unknown` 維持 |

## 2. 並列実行ウェーブ計画（排他ファイル所有権）

- **Wave A（OpenCode Go 5並列）**: `W172` (C1), `W173` (C2), `W174` (C3), `W175` (C4), `W176` (C5)
- **Wave B（OpenCode Go 4並列）**: `W177` (C6), `W178` (C7), `W179` (C8), `W180` (C9)
- **Wave C（統合監査・回帰検証）**: `W181`（`Rails.lean` 統合、`lake build Rails`、`#print axioms` 全 54 定理監査、全 9 能力ライブプローブ、既存回帰テスト、worktree クリーンアップ）

## 3. 受入基準（全作業共通）
1. Lean ファイルに `sorry`, `admit`, 未承認 `axiom`, `native_decide` が一切含まれないこと（標準公理 `propext`, `Classical.choice`, `Quot.sound` のみ）。
2. `lean Rails/Cap*.lean` および統合後の `lake build Rails` が終了コード 0・警告 0 で通過すること。
3. CRuby 3.4.13・RSpec 3.13.6・Minitest・Rails 8.0.5.2 ActiveRecord・SQLite3 2.6.0 上で全正例・負例・反例・改ざん検出が実行・通過すること。
4. 原理的不可能境界と未対応境界を常に `unknown` / `normative_approved=false` として扱い、保守的ステータスラベルを誇張しないこと。
5. `main` への直接 push・Issue の自動 Close を行わないこと。
