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

## 証明の範囲

候補仕様が既存テストを説明できることの証明は、その仕様が意図された
業務要件そのものであることを保証しません。形式モデルについての証明も、
実実装との対応付けが正当化されて初めて実実装に適用できます。
検証可能な範囲は、対応している言語構成要素・モデル・明示した前提に
依存します。詳細は [docs/reference.ja.md](docs/reference.ja.md) を参照してください。

## 直近の検証済み部分範囲と未証明の限界

W143–W171 の検証済み部分範囲は台帳に記録しており、上記の状態を完了へ引き上げるものではありません。Lean フロントエンドの再帰的な呼び出し引数検査の健全性と `compileExpr_preserves_callsValid`、`PureExpr`/`PureCond`/`PureLet` に限定したプリンタ往復と `evalCore`/`evalRuby`/`execStraight` のスカラー・条件分岐の橋渡し（`LeanRuby.Emit.printExpr` は `partial`/不透明のまま）、LCNF コンストラクタ変換定理と PC 添字付き YARV 制御フロー細化、厳密な 1 対 1 のイベント別トレース再結合を行う `MinitestEvidenceVerifier` と `assert_raises`/`assert_same`/`assert_includes`/`within`/`change_by`/`respond_to`/`have_attributes` の抽出忠実性定理、候補集合が有界な文字列述語・文字列長・列挙メンバーシップの曖昧性検査（`all_strings_lean_checked`）、ノード証拠バインディングと DFS による循環検出、`ask --model-report` の source-root 来歴検証を備えた型付き `Bool`/`String`/`str_length` 契約グラフ、ActiveRecord の `allow_nil`/`other_than` 数値性・ASCII 限定正規化・`dependent: :destroy`/`:restrict_with_error`/`:nullify`/`:delete_all` 削除リプレイ、長さ・包含バリデーション定理、および規範承認を行わない `capability_boundary_summary` が含まれます。W155–W160 では、PR #286 の extras-allowed literal include family と既存の証明・検証器・文書を保持した `origin/main` 同期、`LeanRuntime` の算術・ガード則と配列 YARV 操作および `Lower` の call/ctor/bool-cases 意味論、`or`/`not` 文字列曖昧性の等価定理と `SpecCandidateGenerator` の曖昧性 dispatch、独立証拠検証器に裏付けられた契約グラフバインディング、ActiveRecord の `dependent: :restrict_with_exception` と `has_one` 削除 probe および人間レビュー用バンドル出力（`export_review_bundle`）、`spec_workflow --verify-evidence-integrity` を追加しました。W162–W171 では、末尾ループ・トランポリンと `Option`/`List`/`String` ランタイムガード・cases lowering の証明、制限付き Prism AST 抽出健全性モデルと RSpec トレース 1 対 1 claim 一意性、`SpecAnswerabilityGate` のゼロハルシネーション・逐次消去・witness 絞り込み・矛盾ゲート健全性証明、`eqConst`/長さ/吸収の文字列曖昧性証明と専用テストスイート、アンカー付き完全一致フォーマット・`has_one :restrict_with_exception`・exclusion の ActiveRecord リプレイ、リポジトリルート制限および `source_sha256` バインディング付き `model_replay` 契約グラフ検証、Ed25519 署名付き人間 `review-bundle` の出力・検証・`--diff`・成熟度監査、RubyLemma 名を含む `origin/main` 同期（PR #287–#303）と `Rails.Gen01`/`Rails.Gen04` の証明監査統合、および Windows での生バイト `source_digest`・オブザーバ TracePoint 移植性改善を追加しました。LCNF 変換の細化、`PureExpr`/`PureCond`/`PureLet` を超える完全な Ruby プリンタ、CRuby C VM の内部意味論、任意の Rails アプリケーション検証、自動的な規範業務ルール承認は未証明のままであり、未対応の形式は `unknown` または `unsupported` のままです。

## ドキュメント

- 英語版README: [README.md](README.md)
- コマンドリファレンス（完全版）: [docs/reference.ja.md](docs/reference.ja.md)
- 基盤となるLean → Rubyトランスパイラの技術資料（証明範囲と制限を含む）: [docs/internals/ruby_lemma.md](docs/internals/ruby_lemma.md)
- 貢献方法: [CONTRIBUTING.md](CONTRIBUTING.md)

## ライセンス

[MIT](LICENSE)
