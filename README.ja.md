# RubyLemma

### 100万行のコードを、1,000行の仕様から理解できたら。

ソフトウェアの規模が大きくなるにつれ、業務ルールはモデル、コントローラー、コールバック、データベース、テストコードの中に分散していきます。

AIによってコードの生成コストが下がった今、私たちは新しい課題に直面しています。

**コードを書く速度に、人間がコードを理解する速度が追いつかない。**

RubyLemmaは、既存のRuby・Railsアプリケーションから業務仕様を復元し、形式手法によって仕様と実装の対応を検証するためのOSSです。

私たちが目指すのは、実装のすべてを読み直さなくても、検証された仕様を読むことでシステムを理解できる世界です。

現在は研究プレビュー段階であり、検証可能な範囲には制限があります。

## 最初に読む（リリースプレビュー要約）

- **対象者:** 既存の Ruby/Rails アプリケーションを仕様ベースで理解・評価したい開発者、保守担当者、レビュー担当者。
- **実行コマンド:** 外部APIキー不要・ネットワーク不要でオフラインデモを実行できます。
  ```bash
  ruby tools/run_spec_only_demo.rb
  ```
- **出力例（上記コマンドの実出力）:**
  ```text
  DEMO_Q1=answerable_from_spec(true) Q2=unsupported Q3={"base" => true, "head" => false, "changed" => true} Q4=underspecified Q5=evidence_stale/impl_violates_approved_spec
  ARM=guaranteed_spec_only_source_blocked ACC=1.0 ERR=0.0 ANS=30/50 LINES=0
  ```
- **証明範囲:** このオフラインデモは内部の中立fixture上で保存済み候補の再生を行い、回答可否の決定的な挙動（許可・範囲外拒否・PR差分・未規定の確認質問・実装変更後の証拠失効）を確認します。Lean の証明範囲は明示した形式モデルと前提に限定されます。
- **限界・非主張:** このデモは実AI推論ではなく保存済み候補の再生です。外部APIキー不要であり、一般的な人手理解負債削減を主張しません。実AI比較、外部の未見Railsアプリ、人手評価は `not_run`/`blocked` であり、行数削減はモデル上の推定で未測定（`measured=false`）です。
- **再現方法:** `ruby tools/run_spec_only_demo.rb` を再実行し、`rails_formal/evidence/work8_end_to_end_demo.json`、`rails_formal/evidence/work8_understanding_50q_report.json`、`rails_formal/evidence/g4_offline_demo_transcript.json` を確認します。ローカルのリリース準備検査は `ruby tools/gap_50_release_gate.rb release-readiness --output rails_formal/evidence/g4_release_readiness.json` で再現できます。

## できること

- 既存のRSpec・Minitestテストから、業務ルールの候補仕様を抽出する
- テストだけでは決まらない曖昧な仕様を発見し、競合する仕様を区別する入力を示す
- 対応する範囲で、Lean 4による証明と実行時の再生（replay）で仕様と実装の対応を検証する
- 仕様からは答えられない質問を、答えられないものとして明示する

仕様が既存テストを説明できることの証明は、その仕様が意図された業務要件そのものであることを保証しません。形式モデルについての証明も、実実装との対応付けが正当化されて初めて実実装に適用できます。

## クイックスタート

リポジトリの依存関係をセットアップしたうえで、同梱のデモを実行します。

```bash
ruby tools/run_spec_only_demo.rb
```

生成される証拠ファイル:

```text
rails_formal/evidence/
├── work8_end_to_end_demo.json
└── work8_understanding_50q_report.json
```

仕様ワークフローの各コマンドは次で確認できます。

```bash
ruby tools/spec_workflow.rb --help
```

対応するテストの形、候補 family、replay の挙動とその正確な限界を含む
コマンドリファレンス全文は [docs/reference.ja.md](docs/reference.ja.md) にあります。

## 例：4つのテスト、2つの価格

```ruby
expect(discount(1000, 10)).to eq(900)
expect(discount(2000, 20)).to eq(1600)
expect(discount(5000, 50)).to eq(2500)
expect(discount(1000,  0)).to eq(1000)
```

101円に10%割引を適用するといくらになるでしょうか。次の2つの仕様は
どちらも上の4テストを満たしますが、答えが食い違います。

- 候補A（割引後の価格を切り捨てる）: 90円
- 候補B（割引額を切り捨ててから引く）: 91円

RubyLemma はこの曖昧さを検出し、候補同士を区別する入力（101円・10%）を
提示します。どちらが業務ルールかの最終判断は人間に委ねられます。

### エージェントに推奨仕様を聞く

このリポジトリを Codex で開き、新しいチャットで次のように依頼します。
別のプロジェクトで使う場合は、先に [rubylemma-spec-advisor フォルダ](.agents/skills/rubylemma-spec-advisor)
を丸ごと、そのプロジェクトの `.agents/skills/` にコピーしてください。

```text
$rubylemma-spec-advisor
101円の10%引きは90円と91円のどちらにすべきですか？
料金仕様書、テスト、Git履歴を調べ、両案の根拠と回帰テスト案を示してください。
判断材料が足りなければ、結論を左右する質問を一つに絞ってください。
```

実際の案件では、対象のメソッド名、テストファイル、OGIS レポートのパスなどを添えます。
[このスキル](.agents/skills/rubylemma-spec-advisor/SKILL.md) は現行の動作と業務上の根拠を分けて示し、
回答に応じて推奨案を見直します。個別の例への回答を一般規則の承認とは扱いません。
仕様への署名やテストの書き込みも自動では行いません。

## 仕組み

```mermaid
flowchart TD
    A[既存の Ruby / Rails アプリ] --> B[RSpec / Minitest]
    B --> C[期待値の抽出]
    C --> D[候補仕様の生成]
    D --> E[Lean 4 の証明義務]
    D --> F[区別入力の探索]
    E --> G[仕様のレビュー]
    F --> G
    G --> H[実装との対応の検査]
    H --> I[仕様と証拠]
```

### Gemで手元のRailsプロジェクトを調べる

Ruby 3.4以上、Prism、RubyGems、Gitを用意します。このリポジトリでGemをビルドして
ローカルにインストールし、診断対象の外から実行します。

```sh
gem build rubylemma.gemspec --output rubylemma.gem
gem install --local --no-document ./rubylemma.gem
rubylemma diagnose /path/to/rails-app > inventory.json
rubylemma diagnose /path/to/rails-app --text
```

出力先も対象の外に置きます。アプリを起動せず、DBに接続せずにファイルを静的に調べ、
実行前後のファイルとGitの状態を比較します。通信の制限はRubyプロセス内で働きます。
RBSファイルを含む場合は、事前にローカルキャッシュから `rbs` Gemと依存ライブラリを
導入してください。未導入の場合、RBSファイルは未解析として記録されます。

終了コード0は解析済みファイルがあり、解析対象内に未解決のファイルが残らなかったことを示します。
1は解析未完了または安全性チェックの失敗、2は引数や対象の指定エラーです。
対象外のファイルと制約も確認してください。アプリの動作や仕様との一致は証明しません。

### Railsサンプルで再送時の動作を検証する

信頼できるチェックアウトでLean、[Railsの依存ライブラリ](rails_example/DEPENDENCIES.md)、
Quintを準備し、環境変数 `QUINT_BIN` にQuintの実行ファイルを指定します。

    ruby tools/verification_portfolio.rb request-run --output request-report.json

一時SQLite上でRSpecの通常例と32通りの再送シナリオを実行します。
HTTP応答とDB状態を計160操作にわたってQuintと照合し、Leanの2定理の型と依存公理を確認します。
対象は各シナリオで1人の申請者が同じキーを使って順番に再送する場合です。
並行実行やRailsとLeanの一般的な同値性は保証しません。
終了コードと `ci.strict_exit_code` を確認してください。
保存したJSONだけを `plan` や `ci` に渡しても実行済みとは判定されません。

## 証明の範囲

候補仕様が既存テストを説明できることの証明は、その仕様が意図された
業務要件そのものであることを保証しません。形式モデルについての証明も、
実実装との対応付けが正当化されて初めて実実装に適用できます。
検証可能な範囲は、対応している言語構成要素・モデル・明示した前提に
依存します。詳細は [docs/reference.ja.md](docs/reference.ja.md) を参照してください。

## プロジェクトステータス

| 能力 | ステータス |
|---|---|
| 制限付き Lean → Ruby コンパイル | **Verified (bounded subset)** — `LeanRuby/` 全 57 ファイル `partial` 0 件、本番 `compileExpr`→`printExpr`/`printExprTail`→パーサ→YARV の E2E 合成証明、CRuby 3.4.13 全 220 命令の `DEFINE_INSN` 直接パーサ・意味論、および高階 `Array#map`/`select`/`reduce`・`Hash#transform_values`・相互再帰トランポリン・辞書渡し多態を証明済。任意 Lean/Ruby・不純クロージャ・C プリプロセッサ／GCC 等の TCB は `unknown` |
| 多言語 Lean → Python / Java / Kotlin / Rust コンパイル＆深層検証 | **Verified (bounded subset)** — 全域（0 `partial`）5 言語マルチターゲットエミッタ＋**5 言語（CRuby 3.4.13 / CPython 3.12 / OpenJDK 21 / Kotlin 2.2.21 / Rust 1.96.1 `#![forbid(unsafe_code)]`）28/28 差分一致**＋各言語のバイトコード・借用検査（`E0382`/`E0499`）・並行性・FFI 検証スタックを証明・実測済。任意多言語等価性、各コンパイラ/VM/LLVM の TCB、`eval`/Reflection/`unsafe`/不透明 JNI・C 拡張は `unknown` |
| RSpec 期待値抽出 | **Partial (bounded subset)** — `describe`/`context`・`before`/`after` フック順・静的 `shared_examples`/`it_behaves_like`・`subject`/`let`/`let!`・`FactoryBot` トレイト/上書き・有界スタブ仮定（`AssumedContract → Property`）・Rails リクエスト/コントローラの HTTP ステータス/JSON/DB 件数変化スペック・制限付き独自マッチャーを RSpec 3.13 の 1 対 1 トレース照合＋Lean 証明で検証済。`allow_any_instance_of`・`receive_message_chain`・動的 `include_examples`・実行時 `it` ループ・任意マッチャー・外部 Rack ミドルウェアは `unknown` |
| Minitest 抽出 | **Partial (bounded subset)** — `setup`/`teardown`・継承・双対性・`assert_*` 群を 1 対 1 トレース再結合＋Lean 証明で検証済。任意拡張は `unknown` |
| 仕様候補生成 | **Partial (bounded OGIS + CEGIS)** — プロバイダ抽象化 LLM 候補＆一般性質提案ループ＋Lean 4 包摂/区別入力/一般性質証明＋人間対話 disambiguation＆RSpec 回帰テスト自動書き戻し（`bin/rubylemma discover`）、Z3＋実ランタイム CEGIS、および複数メソッド横断 ActiveRecord SQLite WAL の長さ k 区別シーケンス CEGIS を実装済。明示的人間署名のない生存候補は常に非規範（`normative_approved: false`） |
| 仕様曖昧性検出 | **Partial (extended bounded)** — 1 変数・2 変数整数、丸め・区分線形、Boolean CNF、文字列、`BigDecimal` 丸めモード（`HALF_UP`/`HALF_EVEN`/`FLOOR`）、日時・タイムゾーン境界、Array/Hash 同値性・マージ衝突の全入力同値性／区別反例を Lean 証明済（無界空間の不可能性定理含む）。`NaN`/Infinity・DST/TZDB・独自比較子は `unknown` |
| 仕様のみからの質問応答＆Spec-to-PBT 同期 | **Partial (typed, digest-bound & 3 実在 OSS 実測)** — 多段契約グラフ、承認済み仕様→実行可能 Ruby PBT 自動生成（500+ 試行＆シュリンク）＋`source_sha256`/`schema_sha256` `stale` 自動再検証＆PR 差分レポート、実 Cloudflare Workers AI GPU ハルシネーション検知、および実在 MIT OSS 3 リポジトリ（`blazer`/`pundit`/`devise`、実測 11,447 行・54 問・ハルシネーション 0 件）のベンチマークを実証済。LLM の確率的一般化は `unknown`、人間被験者評価は `not_run` |
| Rails / ActiveRecord リプレイ | **Partial (multi-layer & live DBs)** — Rails 8 ActiveRecord（コールバック・楽観ロック・関連・トリガ・Outbox）、実 SQLite WAL、実 PostgreSQL 18.7 SSI (`40001`)、Cloudflare D1/DO/Queues、実在 MIT OSS（`blazer`/`pundit`/`devise`）直接抽出を実証済。未導入の外部 MySQL/Redis/Kafka 実サーバは `blocked_not_installed` |
| 任意の Rails アプリケーション検証 | **Research** — 固定 7 層 Assume-Guarantee 合成検証と有界 OSS 抽出は実証済だが、仕様・不変条件のない無条件全体検証は原理的に不可能（`unknown`） |
| 業務ルールの完全自動復元 | **Research** — Ed25519 署名付き人間レビュー束およびバグと意図の識別不能性定理を実装済だが、自動的な規範承認は原理的に不可能（`normative_approved: false`） |

## 直近の検証済み部分範囲と未証明の限界

W143–W242 の検証済み部分範囲はすべて Lean 4 カーネル証明（`sorry`/`admit`/未承認 `axiom` 0 件、標準公理のみ）と実ランタイム検証で裏付けられています。主な到達点は、(1) `LeanRuby/` 配下 **全 57 ファイルの `partial` 0 件化**（`Emit`/`Frontend`/`IR`/`RubyImport`/`MultiTarget`/`RustTarget` 全域化・本番 `compileExpr`→`printExpr`/`printExprTail`→パーサ→YARV の E2E 合成証明および高階関数・相互再帰トランポリン・辞書渡し多態・`Hash#transform_values` 証明）、(2) CRuby 3.4.13 **全 110 基本命令＋110 `trace_*`＝220/220 命令の `DEFINE_INSN` 直接パーサ・操作意味論**、(3) **Python 3.12・Java 21・Kotlin 2.2.21・Rust 1.96.1** ネイティブ 5 言語マルチターゲットエミッタ（5 言語 28/28 差分一致）および各言語のバイトコード・借用検査（`E0382`/`E0499`）・並行性・FFI 深層検証スタック（`tools/polyglot_py_java_kt_audit.rb`, `tools/five_lang_differential.rb`）、(4) Zenn 記事フロー一気通貫（プロバイダ抽象化 LLM 候補＆一般性質提案→Lean 4 包摂/区別入力/一般性質証明→人間 disambiguation＆RSpec 回帰テスト自動書き戻し、`FactoryBot`/`let!`/有界スタブ仮定抽出、承認済み仕様→Ruby PBT 生成＆PR `stale` 自動再検証、実在 MIT OSS 3 リポジトリ 54 問・11,447 行実測ベンチマーク、`bin/rubylemma` CLI & `rubylemma.gemspec`、`tools/zenn_rust_complete_audit.rb`、計 36 定理）、(5) Track A+C 検証群（RSpec 階層＆Rails リクエストスペック・状態遷移 CEGIS・`BigDecimal`/日時/Array・Hash 曖昧性、`tools/track_ac_audit.rb`、計 30 定理）、(6) 実 **PostgreSQL 18.7** SSI（`SQLSTATE 40001`）・実 **Cloudflare D1 / Workers AI / DO / Queues**・9 能力横断監査（`tools/cap_status_audit.rb`）・Ed25519 署名付き人間レビュー束です。

一方で、無制限の任意 Lean/Ruby/Python/Java/Kotlin プログラム一般、各言語コンパイラ・VM・C プリプロセッサ・GCC 等の TCB、ソースのない不透明 C 拡張 / JNI、任意 `eval`/`exec`/動的 Reflection、未導入の外部 MySQL/Redis/Kafka 実サーバ（`blocked_not_installed`）、無仕様の任意 Rails アプリ全体検証、LLM の確率的一般化、実人間被験者による理解度評価（`not_run`）、および業務規範の自動承認（`normative_approved: false`）は未証明・未対応のままであり、常に `unknown` または `unsupported` として扱います。

## ドキュメント

- 英語版README: [README.md](README.md)
- コマンドリファレンス（完全版）: [docs/reference.ja.md](docs/reference.ja.md)
- 基盤となるLean → Rubyトランスパイラの技術資料（証明範囲と制限を含む）: [docs/internals/ruby_lemma.md](docs/internals/ruby_lemma.md)
- 貢献方法: [CONTRIBUTING.md](CONTRIBUTING.md)

## ライセンス

[MIT](LICENSE)
