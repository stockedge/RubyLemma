# Rails Formal 構想と現状のギャップ

更新日: 2026-12-06
対象: 添付「Rails Formal — 証拠誘導型形式仕様合成・検証システム 技術仕様書 v0.1.0」と、このリポジトリの実装

## 要約

このリポジトリには、限定されたRails休暇承認サンプルを対象にした、実用的な形式検証パイプラインがある。RSpecからシナリオを抽出し、Quintモデルを生成し、Quint/Veilで性質を検査し、counterexampleや通常の操作列をRails上で再実行し、Leanで変換・履歴・Effectの一部を証明するところまでつながっている。

> この文書の「現状」「理想とのギャップ」「仕様との対応一覧」は分析開始時点の基準記録である。2026-12-06に追加した実装と検証結果は後続の「ギャップ対応の実装状況」と[実装ガイド](RAILS_FORMAL_IMPLEMENTATION.md)を正とする。後続作業で有限Rails例の実行loopを追加したが、任意Rails/Rubyの一般refinementを証明したという意味ではない。

残作業の項目、受入条件、順序、概算は[残作業一覧](RAILS_FORMAL_REMAINING_WORK.md)に整理した。

一方、仕様書が目指す「既存Rails資産から仕様候補と帰納的不変条件を発見し、人間が承認して、実装変更に応じて継続検証するシステム」には、まだ大きなギャップがある。特に、**Veil `#updr` による不変条件の自動合成、一般化された証拠IR、複数ソースを統合した仕様候補の生成・承認、Rails実装との一般的なrefinement証明**は未実装または限定的である。

## ギャップ対応の実装状況（2026-12-06）

以下は本分析作成後に追加した実装の状態である。手順は[実装ガイド](RAILS_FORMAL_IMPLEMENTATION.md)に記載した。

| ギャップ | 追加した実装 | 残る境界 |
|---|---|---|
| Evidence IR・provenance | `lib/rails_formal/evidence.rb` がRSpec、Minitest/custom assertions、Ruby schema DSL/SQL、Rails model/controller/service/effect method source、REQ記法、RBS、JSON observationを抽出。commit/source hash/line/extractor versionを付与し、JSON Schemaとvalidatorを追加 | method bodyはsourceを保存するが汎用的な意味解釈はしない。未知構文はcoverageに残る。PRD自然言語の自動意味抽出はしない |
| 決定論的候補・LLM仮説・承認 | `governance.rb` がtest期待値候補と根拠付きmanual/LLM仮説を作り、検証成功前の承認を拒否し、reviewer/reason/履歴を記録 | 自動LLM providerは接続していない。候補の受理は人間の判断が必要 |
| Veil UPDR | `rails_formal.rb synthesize` と `updr_strengthening.qnt` を追加。非帰納性propertyに対し補助clauseを合成、Lean kernel certificateとstandard-axiom条件を保存・CIで要求 | 一般Rails modelがVeil論理fragmentに入る保証はない。UPDRの`UNSAFE`/`UNKNOWN`は成功扱いしない |
| entailment・non-vacuity | `obligation` が安全性到達検査、candidateの帰納閉包とproperty含意、observation到達性を別々に実行・保存 | 任意のRails service Hoare tripleを自動生成するものではない。対象は渡したQuint property/model |
| Rails refinement | `rails_example/formal/refinement.json`に状態写像、operations、observations、effect contract、assumptionsを記録しcheckerを追加。既存Lean scenario correspondenceとRails replayをパイプラインに統合 | SQLite/controllerへの全実行refinement・並行transactionのLean証明は未達。runtime replayとmodel theoremは独立の証拠 |
| 反例管理 | ITF artifactのingest、property違反位置までのprefix縮約、Rails replay、review済みfixture promotion、CI再実行を追加 | reducerはsimple comparison predicateの最初の違反stateまでのprefix短縮に限定。一般delta-debuggingと原因分類の自動判定は未達 |
| coverage・保証report | Evidence/candidate schema validation、unsupported/partial/failed-closed coverage、保証境界reportを追加 | L0–L5全体の汎用証明台帳や任意source向けcoverage推定ではなく、現在のextractor契約内のstatus |
| CI・増分実行 | end-to-end Actions job、job artifact、入力/tool内容hashに基づく成功scenario結果のcacheを追加 | Hosted CIの実行結果はpush後にしか確認できない。ローカル動作はActions hosted successの証拠ではない |

これらにより本リポジトリの有限Rails例に対する開発・検証loopを実行できる形にした。ただし仕様書の将来目標のうち、任意Railsへの意味保存refinement、自動LLM provider、任意反例の最小化、hosted CIの実測は依然として別の完了条件である。これらを保証済みとして扱わない。

## 現状の到達点

| 領域 | 現状 | 根拠・制約 |
|---|---|---|
| RSpec抽出 | Prismベースの限定構文から承認サンプルの操作・期待値をJSON scenarioへ抽出する | `tools/rspec_to_quint.rb`。任意RSpec、Minitest、mock、factory、複雑なmatcherの一般対応ではない |
| RSpec→Quint | 対応scenarioからQuintモデルと`run`条件を生成し、Quintで型検査・実行できる | `tools/rspec_to_quint.rb`、`tools/verify_rspec_quint.sh`。IRは汎用証拠台帳ではなく、サンプル固有のscenario表現 |
| Lean変換証拠 | JSON scenarioの検査、action順・expectation index、有限Quint AST構造と一部実行意味論、scenario全体のRailsアプリケーションモデルEffect/history対応を証明する | `Rails/ScenarioIR.lean`、`Rails/QuintAst.lean`、`test/scenario_ir_check.lean`。抽出器全体や任意Quint/Ruby/Railsプログラムの正しさは証明しない |
| Quint/Veil | 生成Quintモデルのstate projectionおよびチェックイン済みの縮約Rails modelについて、不変条件を検査・Lean proof auditする | `tools/verify_rspec_quint_proofs.sh`、`rails_example/quint/rails_core.qnt`、`VEIL_VALIDATION_STATUS.md`。手で与えた性質の証明が中心で、UPDRによる補助不変条件の自動合成ではない |
| Rails適合確認 | 選択した操作列とQuint counterexampleをRails/ActiveRecordでreplayし、DB・HTTP・Effect観測を比較する | `tools/replay_quint_trace.rb`、`rails_example/test/`。有限sampleの動的検証であり、すべてのRails実行に対する定理ではない |
| Effect・rollback | アプリケーションmodelのEffect列をLeanで扱い、fixture traceや選択したSQLite rollback traceを検査する | `LeanRuby/Effect/`、`Rails/ScenarioIR.lean`、`test/rails_rollback_trace_check.lean`。Veil抽象状態やActiveRecord全体との意味保存定理はない |
| CI | Lean、RSpec、Quint、Rails、依存snapshot等のローカル/Actionsゲートを定義する | `.github/workflows/lean_action_ci.yml`、`scripts/verify_all.sh`。ホストされたActionsの実行結果は未確認。増分検証・予算管理は限定的 |

## 理想とのギャップ

### 1. 仕様候補の発見と根拠管理

**理想:** RSpec、Minitest、DB制約、Active Record定義、RBS/Sorbet、実装、実行trace、PRDを共通IRに取り込み、根拠種別・ソース位置・commit・抽出器versionを追跡する。

**現状:** RSpecの限定サブセットを実行可能scenarioへ落とす専用経路が中心。DB schema、model validation、policy、型情報、設計書等を横断して根拠を正規化し、候補と根拠を結び付けるEvidence IR/traceability storeはない。

**必要な作業:** 共通Evidence/Observation/Requirement/Action/Propertyスキーマ、安定したsource locator、抽出器versionとcommit provenance、各extractorのcoverage報告、未対応構文のfail-closed処理。

### 2. 不変条件の自動合成（最重要）

**理想:** 承認済み安全性propertyと遷移モデルからVeil `#updr`を使って帰納的不変条件・補助不変条件を合成し、合成結果を再検証する。

**現状:** Veil公式連携経路を使った証明はあるが、repository pipelineは`quint verify --backend=veil --invariants ...`とLean proof scriptに不変条件名を明示している。`tools/verify_rspec_quint_proofs.sh`が実行するのは既知の6 invariantの証明であり、候補生成や`#updr`合成結果の受け取り・保存・再検査を行わない。`rails_core_proofs.lean`も4つの既知invariantを列挙する。

**必要な作業:** `#updr`対応Veil/Quintの正確なCLI/API・構文・対応論理を固定して最小PoCを作る。対象QuintモデルをUPDRへ渡し、合成結果・失敗分類・resource limitを機械可読化し、独立したproof/check段階で確認する。UPDR非対応モデルには`UNSUPPORTED`等を返し、手書き補助不変条件や有限述語合成へ切り替える。

> 仕様書ではUPDRの説明を採用方針としているが、現行コードにUPDR起動を示す`#updr`呼出し・合成APIは見当たらない。現在のVeil利用実績を自動合成実績と同一視しない。

### 3. 仕様推論・LLM・人間承認フロー

**理想:** 決定論的候補生成を優先し、必要な場合だけLLM仮説を追加。根拠、前提、未確定事項、反例を付けて人間が承認し、承認済みQuintを正本として保存する。

**現状:** サンプルのQuintモデルと性質はリポジトリに手作業で保持される。述語テンプレート列挙、候補の根拠スコア、LLM仮説のschema、承認状態・履歴、仕様正本の更新workflowはない。

**必要な作業:** 候補を`provenance/status/confidence/assumptions`付きで保存し、`hypothesis → checked → reviewed → accepted/rejected`の遷移を定義する。LLM出力は実行可能IRへのschema validation後も未承認として扱う。

### 4. テスト整合性・包含・非空虚性

**理想:** 既存testの期待値とモデルの整合性だけでなく、`P(s) ∧ T(s,s') ⇒ Q(s')`の全称的entailment、対象前提状態の到達可能性、操作の実行可能性を検査し、循環論証・過学習を避ける。

**現状:** 抽出scenarioのrun/expectationとLean loweringの対応、および限定モデルの実行・検査はある。train/evaluation test分割、汎用の全称entailment obligation、property単位のnon-vacuity report、仕様前提と証明仮定の循環検出は一体化されていない。

**必要な作業:** propertyごとの明示的proof obligation、precondition reachability、action enabledness、抽出testとの独立評価分割、仮定依存グラフを用意する。

### 5. QuintモデルとRails実装のrefinement

**理想:** Rails具体状態とQuint抽象状態の写像を定義し、状態遷移・例外・Effectsを含む適合性を体系的に確認する。トランザクション原子性が未保証なら境界を分割する。

**現状:** leave-approvalの固定アダプターでselected replayを比較する。scenario Lean定理はRails application modelとlowered traceの対応を扱うが、Rails controller/service/ActiveRecord/SQL全体をLeanで意味保存する定理ではない。Veil用縮約modelもRails DB状態に対するrefinement証明を持たない。

**必要な作業:** domainごとの抽象化アダプター契約、状態観測点、DB transaction境界、例外・rollback・concurrency semanticsを定義し、まず固定操作のsimulation/refinement theoremを作る。動的replayはその定理を置き換えず、実装接続の証拠として別に報告する。

### 6. Counterexampleの共通化と回帰資産

**理想:** 反例を最小化・分類し、仕様/モデル/実装/抽出器のどこに原因があるか記録して、再現RSpecと回帰ケースにする。

**現状:** Quint ITF traceをRailsでreplayする経路と、意図的counterexampleのCI検査がある。反例の分類体系、最小化、永続的なcounterexample database、根本原因との紐付けworkflowは未整備。

**必要な作業:** 共通counterexample artifact（model hash、seed、trace、観測差、provenance）と分類・縮約・再実行・承認済みregression化のCLIを作る。

### 7. 対応範囲と保証レベルの一元管理

**理想:** 対応Ruby/Rails構文、Quint/Veil表現、証明範囲、未対応箇所を入力ごとに明示し、解析不能を成功扱いしない。

**現状:** 各スクリプトやproof-scope文書に個別の制約が記録されているが、入力単位の機械可読coverage manifestや一貫したL0–L5/implementation-conformance status reportはない。

**必要な作業:** sourceごとに抽出率・未対応construct・model checker範囲・Lean theorem・Rails replay範囲を出すmanifestを追加し、CI statusへ公開する。

### 8. CI、再現性、運用コスト

**理想:** pinned toolchainで再現でき、変更影響に応じた増分検証、時間/状態数予算、artifact保存、hosted CI evidenceを持つ。

**現状:** 依存固定と広いCIゲートは整備されている一方、ホストCIの実行結果は未確認。大半は広い全体ゲートで、差分に応じたincremental proof、標準化されたtimeout/探索予算報告、結果artifactの統合dashboardはない。

**必要な作業:** pull request上の実CI結果を確認し、モデル・抽出器・証明依存に応じたjob分割、再利用cache、状態数/時間上限、テスト・証明・replay artifactを導入する。

## 仕様との対応一覧

| 仕様書の機能 | 現状判定 | 次の到達条件 |
|---|---|---|
| Prism/RSpecからscenario抽出 | **部分実装** | 対応構文coverageと未対応報告を汎用化 |
| DB/型/Policy/設計書のEvidence Extraction | **未実装** | extractorごとに共通Evidence IRへ出力 |
| 共通IRとprovenance | **部分実装** | source/commit/extractor versionを全entityに付与 |
| 決定論的仕様候補生成 | **未実装** | 有限述語テンプレートと反証・未確認の区別 |
| LLM仮説生成とgovernance | **未実装** | schema、根拠、承認状態、監査履歴 |
| Quint生成・test整合 | **部分実装** | 現行sample以外へのIR共通経路と全称検査 |
| Veil UPDR invariant synthesis | **未実装** | `#updr`最小PoC、合成結果の独立検証、失敗分類 |
| Lean proof obligations | **部分実装** | scenario/AST/Effect一部は証明済み。抽出器・Rails refinementは未接続 |
| ITF→Rails replay | **部分実装** | sampleのselected trace。汎用アダプター・縮約・artifact化が必要 |
| counterexample改善loop | **部分実装** | replayはあるが分類・自動縮約・承認済み回帰登録は未統合 |
| CI・増分検証・コスト計測 | **部分実装** | hosted実績、incremental jobs、予算とartifactの標準化 |

## 推奨する実装順

### Phase A — UPDR実現可能性を先に確定

1. Quint/Veil/Leanのversion・commitを固定し、現在のCLIがUPDRをどう公開するか確認する。
2. 小さな有限Rails状態モデルで`#updr`を直接実行するPoCを作る。
3. 自動合成された補助条件を別のLean proof/check jobで監査し、生成不能・timeout・unsupportedもテストする。
4. UPDR対応可能な論理・型・状態範囲を仕様として固定する。

**完了条件:** 合成器が既知の非帰納性propertyから必要な補助条件を生成し、偽propertyでは到達反例、非対応モデルでは`UNSUPPORTED`等を返す。合成結果を信頼して終わらず、独立検証が通る。

### Phase B — Evidence IRとcoverageを追加

RSpec scenarioから始め、schema制約とRails model/policyを順に追加する。すべての事実にprovenanceと根拠分類を持たせ、未対応箇所を出力する。

### Phase C — 候補生成と人間承認

機械的なテンプレート候補を先に作り、候補ごとにtest/constraint/traceの支持・反証を記録する。その後、必要箇所のみLLM候補を追加し、承認状態を管理する。

### Phase D — refinementと反例loop

休暇承認サンプルのRails observation adapterを明示化し、作成・承認・拒否・再送・rollbackごとに抽象化対応を作る。counterexample artifactを保存し、Rails再実行と回帰test化まで追跡する。

### Phase E — CI・運用評価

hosted CIを確認し、差分検知、時間・状態予算、証明/反例artifact、誤検出率・レビュー時間・検出不具合を測るMVP評価を追加する。

## 先に固定すべき設計判断

1. **UPDRをどのレベルで呼ぶか:** Quint CLI経由か、Veil Lean embeddingを生成する専用adapterか。CLI/APIの実際の対応に基づいて決める。
2. **仕様の正本:** 承認済みQuintを正本にする案を維持し、RSpec/DB/LLM由来の候補と生成modelを区別する。
3. **証拠の独立性:** テストから抽出した期待値をそのまま証明仮定へ入れて、その同じ期待値を証明したと誤認しないよう、抽出・model・proof obligationの依存を記録する。
4. **保証ラベル:** Lean model theorem、Veil proof、Quint bounded/exhaustive check、Rails runtime replay、SQL observationを別々の証拠として表示する。
5. **失敗時の扱い:** parse failure、unsupported AST、timeout、unknown、non-vacuity未確認を成功扱いしない。

## 完了イメージ

対象scenarioごとに、少なくとも次を機械可読・人間可読で出力できた状態を目標とする。

- 入力資産とprovenance、および抽出できなかった構文
- 根拠に結び付いた仕様候補と承認状態
- Quintモデル・安全性property・モデル検査範囲
- UPDR合成した補助不変条件、またはunsupported/unknown理由
- Lean proof obligationと依存する仮定・公理
- Rails/DB replayのtrace、比較結果、対応する具体的制約
- 保証レベルと、保証していない範囲

この文書は設計案とのギャップ分析であり、実装計画の受入条件を定義する。現状の証拠の詳細は[QUINT_TRANSLATION_PROOF_SCOPE.md](QUINT_TRANSLATION_PROOF_SCOPE.md)と[VEIL_VALIDATION_STATUS.md](VEIL_VALIDATION_STATUS.md)を参照。
