# Rails Formal 残作業一覧

更新日: 2026-12-07  
対象: `RAILS_FORMAL_GAP_ANALYSIS.md` の理想状態と、現行Rails Formal実装との差分

## まとめ

以下の項目1〜8は初期ギャップ分析から継承した要求・作業分解である。現在の実装状態は末尾の「2026-12-06 実装・検証更新」と「ローカル最終ゲート結果」を正とする。過去時点の文言は順次更新する。

現在の実装は、休暇申請・承認という有限Railsサンプルで、証拠抽出からLean/Quint検査、Veil UPDR、Rails replay、レポート生成まで動作する。一般的なRailsアプリケーションに仕様推論や意味保存証明を適用できる段階ではない。

残作業は、目標範囲によって大きく変わる。

| 目標 | 残作業の概算 | 到達できること |
|---|---:|---|
| 現行サンプルの運用可能化 | **3–7人日** | Hosted CIの成功、lock再現性修正、cache/artifactの実測、現在の境界の固定 |
| 限定Rails DSLを対象にした研究用MVP | **8–16人週** | 明示したsubsetに限り、候補・UPDR・反例縮約・Rails refinement proofを反復実行 |
| 複数チームで使う堅牢な限定対応版 | **4–9人月** | 抽出coverage、承認運用、再現性、性能・監査・失敗処理を整備 |
| 任意Rails/Ruby/SQLに近い一般refinement | **少なくとも1–3人年以上。上限は定まらない** | Rails/Rubyの動的機能・DB意味論を含む広い形式意味論と、その証明・保守。現行構成からの単純な機能追加ではない |

概算は単独の経験ある形式手法/Railsエンジニアが仕様整理・実装・テストを行う場合の目安で、コードベースのサイズだけから得た確定納期ではない。特に一般refinementは対象Ruby/Rails/DB機能をどこまで許すかで数倍以上変動する。LLM/APIやCI権限待ちなどの外部待ち時間は含まない。

## いま完了している範囲

- Evidence IRはRSpec、限定Minitest assertion、DB DSL/一部SQL、Active Record宣言・method source、RBS、明示REQ、JSON observationを扱う。source hash、行、commit、extractor versionを記録する。
- RSpecから生成した**23候補**を、対象sampleについてLean scenario checker、Quint parse/typecheck/test、Rails replayで検証した。候補の自動承認はしない。
- Veil UPDRは小さな非帰納propertyモデルで補助clauseを1件合成し、Lean kernel certificateを確認した。Railsの縮約model自体をUPDRで自動合成した実績とは区別する。
- property safety、帰納閉包/含意、non-vacuityを既知のRails縮約Quint modelに対して実行する。
- promote済みfixtureは**3件**:
  - `test/fixtures/counterexamples/99e3096660d2e3f24644c543.json`: 合成 `used == 0` 違反を `quint-bounded` で 4 states/3 transitions → 3 states/2 transitions へ縮約し実 Rails/SQLite replay 済み。
  - `test/fixtures/counterexamples/16b480359f94a37e78a01d3a.json`: `bug:leave_approval_stale_read_toctou`（`owner.lock!` 欠落による stale-read 残高超過 TOCTOU、10操作→6操作、1-minimal `action-ddmin`）を allowlisted ActiveRecord/SQLite 差分オラクル（`--mode buggy` 再現 + `--mode fixed` `not_reproduced`）付きで promote。
  - `test/fixtures/counterexamples/96bf73fb36c7dd348afe6109.json`: `bug:osem_registration_limit_toctou`（pinned `openSUSE/osem@88e51877fd10fe6c5c6818ecfaac07b315ec88de` `Registration#registration_limit_not_exceed` ロック無しTOCTOU、9操作→4操作、1-minimal `action-ddmin`）を allowlisted ActiveRecord/SQLite 差分オラクル付きで promote。
- [`Rails/LeaveApprovalRefinement.lean`](Rails/LeaveApprovalRefinement.lean) に加え、[`Rails/RelationalSqlRefinement.lean`](Rails/RelationalSqlRefinement.lean) で任意件数の `RelationalDb` 行・`DbValid`（PK/FK/部分一意制約/非負残高）・`SqlStmt` & `strictTransactionHandler`・任意 `LeavePolicy` (`allowNegative = false`) への `WeakForwardSimulation`（`relationalSql_refines_multiEntitySpec`）、`import-ruby-effects` 由来の Level 2 プログラム [`Rails/ImportedLeaveSqlEffects.lean`](Rails/ImportedLeaveSqlEffects.lean) の実証明（`imported_create_request_tx_refines_db`, `imported_approve_request_tx_refines_db`）、および2-worker row-lock 並行プロトコル refines 逐次仕様（`lockedConcurrent_refines_sequential`）対 ロック無しTOCTOU反例（`unlocked_toctou_race_exists`）を Lean kernel で証明し、`refinement.json` と `FORMAL_BOUNDARIES.json` へ接続した。`lake env lean test/verify_proofs.lean` の監査は **643 user-written theorems (+ 3,514 compiler-generated lemmas)** が標準公理 `[propext, Classical.choice, Quot.sound]` のみを使用。ただし CRuby Cランタイム全体・未モデル化動的構文・OSスレッド・DBMS C実装ロック機構は依然対象外。
- Gemini 3.5 Flash-Lite (`GOOGLE_CLOUD_PROJECT=example-playground-project`, `global`) による 12ケース×2反復 = 24 runs のラベル付き Golden-Set 品質・費用評価を完了（Schema/Provenance/Grounding/Redaction/Injection/Veil 6/6 各100%、Concept Recall 94.44%、CE Relevance 79.17%、Repeatability 91.67%、総推定費用 `$0.0134453` USD / 100件換算 `$0.056022` USD）。詳細は[`GEMINI_GOLDEN_SET_REPORT.md`](external_evaluations/gemini_golden_set/GEMINI_GOLDEN_SET_REPORT.md)。
- `verify_all.sh`はRails実測traceとLean kernel checker、およびOSEM `osem_registration_possible`（192 inputs）/`osem_event_methods`（511 observations + `AbstractWordCount.lean` + 29/29 `frontend_coverage.json`）を含め終了コード0まで完走。GitHub-hosted Actionsはまだ未確認。
- 未解析Gem抽象化・CEGAR・S0〜S5 保証レベル（P0 + P1）: [`Rails/AbstractionContract.lean`](Rails/AbstractionContract.lean) で保守的 `nondet` 過大近似・契約付き `ForwardSimulation`・CEGAR 単調性/偽反例排除・`NativeAuth.allowed?` ワークフロー定理・S0〜S5 最弱リンク代数を Lean kernel 証明（監査合計 **661 user-written theorems / 3,572 compiler-generated lemmas**）。[`lib/rails_formal/semantic_preservation.rb`](lib/rails_formal/semantic_preservation.rb) と `tools/rails_formal.rb cegar` / `preservation-report` で依存契約スキーマ、観測値/期待値の独立抽出、保守的 `nondet` → Quint/Veil 精密化ループ、および S0〜S5 Semantic Preservation Report 機械算出を実装済み（C/Rust製Gem内部の形式検証 P3 は未着手）。

## 残作業の内訳

### 1. ローカル・Hosted CIを再現可能な完了ゲートにする — 0.5–2人日

**ローカル完了、Hosted CI未完了:** Gemfile.lockのplatform entry、Ruby/Bundler固定、Rails bundle checkを整備し、`scripts/verify_all.sh`は現在終了コード0で完走する。GitHub Actionsをpush後に実測していない。

**作業:**

1. Gemfile.lockの各platform entryとCI/開発機のRubyGems platformを整理する。Bundlerが検証中にlockを書き換えないことを確認する。
2. macOS arm64とGitHub Ubuntuの双方で`bundle check`、Rails 8.0.5.2テストを同じlockから実行できるようにする。
3. `verify_all.sh`と`run_rails_formal.sh`の責任範囲を整理し、一つのローカル入口で全必須ゲートが終了コード0になるようにする。
4. 変更をcommit/PRに載せ、hosted workflowを起動する。全job成功、artifact内容、cache miss→hit、失敗時artifact uploadを確認する。

**完了条件:** clean checkoutでlock差分なしに全ゲート成功。少なくとも1回のhosted CI成功runとartifactを記録し、2回目に安全なcache hitを確認する。

**依存:** GitHubへpushする権限とCI runner利用。ローカルから成功runを代替証明することはできない。

### 2. Rails/SQL意味保存refinement — 有限subset 8–16人週、一般対応は1–3人年以上

**一部改善、一般意味保存refinementは未完了:** `refinement.json`は抽象状態、操作、観測、仮定、保証claimに加え、Lean theorem（`Rails.LeaveApprovalRefinement.railsConcreteRefinesQuint`, `railsConcrete_preserves_visible_trace_safety`, `railsConcrete_preserves_within_balance` を含む）とRails runtime trace checkerへの明示bindingを持つようにした。`tools/check_refinement_contract.rb`は参照theoremをLeanでコンパイルし、Lean module・checker・replayer・trace adapter・Quint model・controller・effect contractのSHA-256を出力する。不正theorem名は失敗する。また[`Rails/LeaveApprovalRefinement.lean`](Rails/LeaveApprovalRefinement.lean)では、休暇承認の有限concrete状態（`Rails.ApplicationWorld`＋閉`LeanRuby.Effect`列＋read stutterの`ConcreteState`）から`quintSystem`への`WeakForwardSimulation`をLean証明した。しかしcontroller・ActiveRecord・SQLiteの全実行や任意Rails/Ruby/SQLをQuint/Leanへ結ぶ一般simulation/refinement theoremではない。SQL transaction、rollback、例外、並行実行も一般には証明していない。

**作業:**

1. **対象subsetを固定:** 対応するRails callbacks、validation、association、transaction、SQL DDL/DML、例外、外部Effectを列挙する。動的dispatch、reflection、concern、callback ordering、DB adapter固有挙動など、対象外を明記する。
2. **観測と状態写像を定義:** DB行/制約、HTTP response、例外、Effect、commit/rollback境界をLean concrete stateとQuint abstract stateへ写す。NULL、unique index、foreign key、isolation levelの扱いを指定する。
3. **実装意味論を導入:** 対象subsetのRuby/Rails/SQL ASTから、状態・trace・例外を返すLeanの小ステップ意味論を定義する。未対応ASTは必ず失敗させる。
4. **simulation theorem:** 初期状態写像、各Rails遷移の抽象遷移対応、観測一致、エラー/rollback対応を証明する。複数遷移列へ帰納的に拡張する。
5. **Rails抽出器との接続:** AST抽出・DB構築・アダプター契約が証明対象と同じ構造を表すことを、構文検証または生成コードの証明で閉じる。
6. **並行性は別scope:** 少なくとも競合schedule、分離レベル、ロック、unique制約違反、retryの意味論とsimulationを追加する。順次refinementから推論しない。
7. **独立検査:** Lean theorem、Quint trace、Rails実測traceを同一fixture上で照合し、property-based/random traceを補助証拠にする。

**段階的完了条件:** まず休暇承認のcreate/approve/replayを固定したActiveRecord/SQLite subsetで、transition単位とaction列全体のLean refinement theoremを持つ。次に対応構文を増やすごとに証明とnegative testを追加する。

**見積もり:** 現モデルに固定したsubsetでの最初の定理は8–16人週。複数DB/並行transactionまで含む保守可能なsubsetは4–9人月。任意Rails/Ruby/SQLは言語処理系相当の研究となり、完了時期を約束できない。

### 3. 自動LLM providerと仕様候補の品質管理 — provider実装・live API・Golden-Set品質/費用評価完了（自然言語同値検証のみ未実装）

**OpenAIとGemini providerの実装・live Gemini API疎通＋schema/provenance検証＋`verify-hypothesis`連携＋12ケース×2反復 Golden-Set品質/費用評価完了:** Gemini 3.5 Flash-Lite/Vertex AI ADC provider、選択Evidence抜粋、redaction、schema/cross-artifact provenance検証（`validate --evidence`）、retry、未承認candidateに加え、[`GoldenSetEvaluator`](lib/rails_formal/golden_set_evaluator.rb) による 12ケース×2反復 = 24 runs（`GOOGLE_CLOUD_PROJECT=example-playground-project`, `global`）の実API評価を完了した（Schema/Provenance/Grounding/No-Overclaim/Injection/Secret Redaction/Veil 6/6 各100%、Concept Recall 94.44%、CE Relevance 79.17%、Repeatability 91.67%、総推定費用 `$0.0134453` USD / 100件 `$0.056022` USD）。自然言語predicateと形式式の任意意味同値自動翻訳/証明のみ未実装。

**作業:**

1. provider adapter、model/version pin、timeout/retry、JSON schema constrained outputを実装する。
2. evidence IDだけを使う根拠retrievalとsource excerpt境界を設け、出力ごとに引用可能なevidence IDs、前提、反証条件、未確定事項を必須にする。
3. secretをpromptへ入れないfilter、個人情報/社内コードの送出方針、ログredaction、retention、費用上限を決める。
4. prompt injectionや文書内の命令をデータ扱いにする脅威モデルとテストを加える。
5. LLM proposalは常にunreviewedのままにし、検証成功後も指定reviewerが根拠と反例を確認しない限り正本へ昇格させない。
6. 複数ソース候補の支持/反証/unknownを別管理し、RSpec由来の候補と独立評価traceを分ける。訓練/testの同じ期待値を二重に証拠として数えない。
7. golden setでprecision、unsupported率、レビュー時間、cost、再実行一致率を測る。

**完了条件:** version固定したproviderで再現可能なproposalを生成し、証拠リンクとschema validationを満たす。未検証・未承認の候補がQuint正本やCI保証へ混ざらない。LLM停止時に決定論的パイプラインが動く。

**今回の実行状況:** 2026-12-07に`example-playground-project`をコマンド単位で明示してGemini live requestを複数証拠種別（`rails_example` RSpec 2件 / 558 tokens、`employee_record.rb`、`osem` `Event#registration_possible?` / 467 tokens）で実行。ADCで未承認候補を受信し、選択Evidence IDのみを引用したこと、`validate --evidence`（SHA-256 `generated_from` + `evidence_ids` provenance）成功、さらに`employee_record.rb`候補に対する`verify-hypothesis`（Quint/Veil 3 obligations成功、`proves_natural_language_predicate: false`）を確認した。natural-language equivalence自動検証とgolden-set品質評価・費用評価は未実施。gcloud active projectは`example-production-project`のままで、切替・送信していない。詳細は[拡張評価記録](RAILS_FORMAL_EXTENDED_EVALUATION.md)。

### 4. 任意counterexampleの最小化と回帰資産化 — `quint-bounded` + 実バグ由来 allowlisted `action-ddmin` fixture 3件を promote 済み

**実バグ由来 allowlisted `action-ddmin` 差分オラクル回帰資産化まで実装済み（3件 promote 完了）:** prefix reducer と `quint-bounded` に加え、`action-ddmin` が allowlisted Ruby replay oracle（`ALLOWED_ACTION_ORACLE_SCRIPTS` + `oracle_sha256` + `bug_reference` + `differential_oracle` `--mode buggy|fixed`）による安全再検証付きで `promote` され、`tools/check_counterexample_fixtures.rb` で常時検証される。現在 `99e3096660d2e3f24644c543.json`（`quint-bounded` 合成 `used == 0`）、`16b480359f94a37e78a01d3a.json`（`bug:leave_approval_stale_read_toctou`: 10→6 actions, fixed `owner.lock!` で `not_reproduced`）、`96bf73fb36c7dd348afe6109.json`（`bug:osem_registration_limit_toctou`: pinned OSEM `Registration#registration_limit_not_exceed`, 9→4 actions, fixed `Conference.lock` で `not_reproduced`）の3件が CI 登録済み。非allowlist 外部 oracle の自動 promotion は引き続き fail-closed 拒否する。

**作業:**

1. counterexample schemaをQuint ITF、Rails observation、stdout/stderr、tool/version、property、seed、model/evidence digestの共通artifactにする。
2. action sequence delta-debuggingを行い、各縮約候補をQuintで再検査する。`quint-bounded`は短いdepthで新たなviolation traceを得た場合にのみ置換するが、同じaction列からの削除・最小性は未達。
3. actor、日数、key、DB初期状態などの値縮小を導入し、trace長と値の最小性を分けて報告する。
4. Rails replayを再実行し、モデル反例とRails mismatchを区別する。flaky replay、unsupported adapter、timeoutは`unknown`として残す。
5. 原因分類を人間承認前に事実扱いしない。分類根拠・修正commit・修正後消失確認を記録する。
6. promote前にモデルhash、trace hash、replay、レビュアー、回帰テストを必須にし、CIで再実行する。

**完了条件:** 複数の既知counterexampleで縮約後もQuint violationを維持し、対応するRails replayの一致/不一致を再現できる。reviewed fixtureを少なくとも1件登録し、clean CIで再生できる。

### 5. UPDRを実specへ接続し、候補生成に広げる — 2–5週

**限定モデル接続済み、evidenceからの自動選択は未完了:** Veil UPDRでRails `rails_core.qnt`の`within_balance`を確認し、別の非帰納fixtureで補助clause合成も確認できる。RSpec/DB evidenceからpropertyを自動選択してRailsモデルの合成invariantを証明正本へ取り込む流れはない。

**作業:**

1. UPDRが扱うQuint/Veil fragment、型、state、timeout、最大探索深度を明記する。
2. Railsの`rails_core.qnt`から承認済みpropertyを選択し、UPDR出力の補助clauseを独立検証する。
3. `SAFE/UNSAFE/UNKNOWN/UNSUPPORTED/TIMEOUT/ERROR`を区別し、機械可読artifactにcommand、tool version、axiom、resource usage、certificateを保存する。
4. 合成propertyと元propertyの関係（強化/含意）を確認し、spec候補へprovenanceとreview状態を付ける。
5. `#updr`の無効入力、偽property、timeout、空の強化、certificate欠落をCIでnegative-testする。

**完了条件:** Rails縮約model上で人間が承認したpropertyから合成された補助invariantが、kernel-checked certificateと独立のproperty implicationにより確認される。unsupported等が成功扱いされない。

### 6. Evidence IRとcoverageを一般化 — 4–8週（選択Railsリポジトリ）

**未完了:** method bodyの多くはsource textの保存に留まり意味をlowerしない。DB DSL/SQL parser、Minitest assertion、RBS/Markdown/JSON対応も限定形式であり、coverageは対応 extractor が検知した範囲を表す。任意Ruby/Rails source全体の構文網羅率や意味正しさではない。schema JSONはあるが、validatorの全pathがJSON Schemaと同じ厳密さで検査されるわけではない。

**作業:**

1. Rails/Ruby/DBバージョン別にsupported syntax catalogとnegative fixturesを作る。
2. Prism ASTの未対応node/call/DSL構文を全てcoverage diagnosticsへ出し、抽出結果が空でも` supported`と誤判定しない。
3. RSpec/Minitest、DB schema/migration、validation/callback、policy、RBS/Sorbet、runtime observation用の独立extractorとfixtureを拡張する。
4. source locatorにfile digest、行・列、AST path、commit、extractor versionを保持し、変更後に証拠IDが安定/無効化される規則を定める。
5. Evidence、candidate、counterexample、proof run、reviewの一貫したJSON Schemaを定義し、schema validatorと独自validatorの受理範囲を一致させる。
6. `supported/partial/unsupported/failed_closed`のsource単位集計だけでなく、構文単位・property単位のcoverageと除外理由を出す。

**完了条件:** 対象subsetの全nodeを正/負fixtureで検査し、unknown syntaxを検知する回帰testがある。report上で抽出済み事実・未解釈事実・未走査sourceを区別できる。

### 7. Proof obligation・仮定依存・non-vacuityの拡張 — 2–4週

**限定obligationを拡張済み、一般Hoare生成と独立holdoutは未完了:** safety、closure/entailment、non-vacuity、precondition reachability、target-action enablednessを明示Quint modelで検査する。一般Hoare triple生成やtest/evaluation独立性まではカバーしない。

**作業:**

1. property contractを`precondition, transition, postcondition, assumptions, observations`として型付き定義にする。
2. precondition到達性、対象action実行可能性、postcondition含意を別々のobligationにする。
3. assumptions→evidence→candidate→proofの依存graphを保存し、自己支持・循環証拠を拒否する。
4. 候補生成に使ったtestsと評価用testsを分け、独立したholdout traceと必須counterexampleを管理する。
5. statusを`proved/refuted/unknown/unsupported/vacuous/timeout`に分け、reportとexit codeに反映する。

**完了条件:** 既知の成立/不成立/空虚/非対応fixture各1件以上を期待statusで判定し、証明仮定と候補根拠の循環を検出する。

### 8. 性能予算、差分影響解析、成果指標 — 1–3週

**budget/cache基盤とimpact graphを実装、評価メトリクス計測は未完了:** run manifestにwall time、tool versions、artifact digest/size、scenario cache、timeout/budget statusを記録する。`impact` CLIでGit diff・untracked filesをpath dependency graphへ流し、影響checkを選ぶ。最新のworking treeは178 changed/untracked pathsのうち171 mapped、7 explicitly ignored、0 unmapped（`complete_for_declared_graph`、exit 0）。完全なproperty coverage、状態数/peak RSS統一計測、不要再実行率、別repoでの長期品質評価はない。

**作業:**

1. Lean、Quint/Veil、Rails replayごとにwall time、state/trace数、timeout、cache状態、artifact digestを同一run manifestに記録する。
2. PRごとのjob budgetを設け、超過は`unknown/budget_exceeded`として明示する。
3. evidence/property/model/proof/tool間の依存graphを作り、正しいinvalidationsと不要再実行率を計測する。
4. 小規模・中規模の実Railsリポジトリで、抽出率、候補精度、反例再現率、CI時間、レビュー時間、実際に見つけた不具合を測る。

**完了条件:** budget超過やcache誤再利用のnegative test、CI run report、比較可能なMVP評価データを公開できる。

## 推奨実行順

1. **CI/lock再現性（1）** — 以降の実測を信頼できる土台にする。
2. **Rails限定refinement proof（2の第1段階）** — 休暇承認の固定subsetでtransition theoremを作り、動的replayとの接続を閉じる。
3. **UPDR実model接続（5）とobligation拡張（7）** — 候補採用の証拠を強くする。
4. **counterexample reducer（4）** — proofとruntimeの不一致を小さい回帰ケースへ変換する。
5. **Evidence coverageの一般化（6）** — 対象リポジトリや構文を増やす前提を整える。
6. **LLM provider（3）** — schema/traceability/evaluationが成熟してから有効化する。
7. **cost/coverage benchmark（8）** — 複数fixtureとCI実績を使って測定する。

この一覧は初期の推奨順を示す。現在はOpenAI/Gemini provider、限定subsetの`LeaveApprovalRefinement`・反例縮約・promote済み回帰fixture・実Rails/SQLite oracle連携・OSEM `osem_event_methods` offlineゲートまで実装・検証済み。Gemini live APIと`validate --evidence`・`verify-hypothesis`連携はplayground projectで成功済みだが、golden-set品質評価・費用評価・自然言語predicateとの意味同値証明が残る。Hosted CIはpush/run待ちである。一般Rails refinementを早期に「完了」とすることはできず、対象subsetを明文化して対応範囲を段階拡大する。

## 完了判定の基準

「残作業なし」と言えるのは、一般Railsを証明した場合ではなく、**バージョン固定された対応subset**について以下が揃った場合に限る。

- supported/unsupported syntaxとDB意味論の明示
- evidenceからproperty、propertyからLean/Quint theoremへのprovenance
- parser/translatorについての意味保存または証明可能な信頼境界
- negative/unknown/timeoutを成功扱いしない検査
- counterexample縮約、Rails再実行、review済み回帰化
- clean checkoutでのlocal/hosted CIと再現artifact
- assumptions、axioms、coverage、resource budgetを含む保証報告

## 2026-12-06 実装・検証更新

この更新は、上記の受入条件のうちローカルで確かめられる範囲と外部証拠が必要な範囲を区別する。全項目が完了したという報告ではない。

| 項目 | 今回の実装・確認 | 状態と残り |
|---|---|---|
| CI/lock | `rails_example/Gemfile.lock`にmacOS arm64とLinux x86_64のplatformを記録し、Ruby 3.4.13/Bundler 2.4.19に固定。`bundle check`前後のlock digest一致を確認。RubyLean snapshotの既存差分を保ったままdigest manifestを同期し、snapshot検査・bridge build・7 smoke checks・1,100 theoremのaxiom auditを通した。 | **ローカル完了。Hosted CIは未確認。** Pushまたはworkflow実行権限とGitHub runが必要。 |
| Rails refinement | Lean checkerが出す最終worldとRails replayの最終DB行・承認ID・使用日数を比較し、各操作のHTTP status/usage、順序付きEffect、監査行増分、transaction閉鎖も検査する。 | **固定fixtureのruntime differentialを追加。** これはcontroller/SQLite全実行のLean refinement定理ではない。一般Rails/Ruby/SQL、並行性、異なるadapterは未証明。 |
| LLM provider | OpenAI Responses APIとGemini 3.5 Flash-Lite/Vertex AI、JSON Schema出力、選択根拠抜粋、secret/email redaction、retry、未承認candidate provenance、mock transport testsを実装。 | **mockとGemini live疎通・schema/provenance確認済み。** playground projectで候補生成成功。候補の意味的Lean/Quint検証とgolden-set品質評価は未実施。詳細は[拡張評価記録](RAILS_FORMAL_EXTENDED_EVALUATION.md)。 |
| Counterexample縮約 | prefix/bounded縮約に加え、argv oracleでaction削除、nested JSON array item/object field削除、整数・Float・真偽値・文字列leaf縮小を再実行するaction delta debuggingを実装。action削除とpayload縮小を交互に固定点まで行う。 | **合成oracleと実Rails replay oracleの制御例で確認。** Rails/SQLite例で3操作から1操作へ縮小し、request IDとidempotency keyも縮め、同じ合成違反を再実行した。nested payload shrinkと、初期状態のみで違反する空操作列も対応し、40 tests / 258 assertionsを通過。payloadのみが変わった場合の成功状態も正しく記録する。action/payload単一編集候補に対する1-minimalまで。実際のRails/Quint bug、hash keyのrename、schedule縮小、大域最小性は未確認。Action ddminはCIでoracleを再構成できないため自動promotionを拒否する。 |
| UPDR | `rails_core.qnt`上で`within_balance`を合成検査し、Veilが全4 invariantをframe 1で帰納的と確認。Lean kernel-checked、standard axioms onlyのcertificateを得た。非帰納mutex fixtureは既存通り補助clauseを合成。CLI negative testsでcertificate欠落、strengthening欠落、unsafe/unsupported出力を拒否する。 | **Rails Quintモデルへの接続を追加。** これはRuby controller/DB意味論の証明ではなく、RSpec evidenceから任意propertyを自動選択する機能でもない。invalid input/timeoutを含む全失敗分類の網羅的な障害注入は残る。 |
| Evidence/coverage | Rails model ASTに対する未解釈method body/call/AST nodeをline・column・AST path・construct inventoryとともに記録し、空抽出も部分coverage扱いにする。SQL unknown constraintとunterminated statementもcoverage diagnosticにする。Evidence/Candidate/Run Manifest/Obligation/Counterexample/Impact JSON Schemaと、固定versionのJSON Schema validatorによるartifact shape validationを追加。さらにsource digest・dependency cycle等の交差フィールドinvariantを検査。 | **列挙したsample subsetの検出とschema validation。** 標準validatorは全artifact schemaの構造・型・required/additional propertiesを検査する。独自cross-field意味検査とschemaの受理範囲が一般に一致することを示すconformance suite、Prism/Rails全構文catalog、任意migration/SQL完全対応は未達。 |
| Proof obligations | safety、inductive closure/entailment、non-vacuityにprecondition reachabilityとtarget action enablednessを追加。evidence→candidate→proof→evaluation graphの欠落参照・循環を拒否する。 | **Rails縮約modelの5つのobligationを成功確認。** 任意Hoare logic、証拠の意味妥当性や独立holdout setを自動生成するものではない。 |
| Budget/impact/評価 | scenario cache keyにformal library/Lean/Quint/Node等の依存を追加。hit/missとwall timeを記録し、per-run timeout/budget exceededをunknown扱いにする。pipelineはtool versions、artifact digest/size、scenario status/cache、全体wall budgetをrun manifestへ記録する。obligation graphは欠落参照/cycleを拒否する。`impact` CLIとpath reference graphを追加し、changed fileから宣言済みcheckへ伝播する。 | **一部実装。** dirty working treeは71 paths中64 mapped、7 explicitly ignored（`.slop-*.json` local review artifacts）、0 unmapped。除外pathは別フィールドに出し、未知pathはpartial/exit 3。cacheはcheck実行を自動でskipせず、impact outputは選択案。portable runnerでpeak RSSは採取せず、不要再実行率や別repositoryの品質評価も未実施。 |

### 今回の確認コマンド

- `mise exec ruby@3.4.13 -- bundle _2.4.19_ check --gemfile rails_example/Gemfile` — 成功。lockfile SHA-256は実行前後で同一。
- `scripts/run_rails_formal.sh` now uses an ignored workspace-local Veil cache by default and copies an existing user Veil installation into it; direct invocation no longer attempts to write under `~/.quint`.
- `json-schema` 6.2.1をGemfile.lockで固定し、Draft 6 schemaを標準validatorで検査。実Evidence/Candidate/Run Manifest/Obligation/Impact artifactsのvalidationと必須項目・未知property negative testを実行。
- `mise exec ruby@3.4.13 -- env QUINT_BIN=... QUINT_HOME=/private/tmp/rails-formal-quint-home ruby tools/rails_formal.rb obligation ...` — safety、closure、non-vacuity、precondition到達性、action enablednessの5項目が成功。
- `mise exec ruby@3.4.13 -- env QUINT_BIN=... QUINT_HOME=/private/tmp/rails-formal-quint-home ruby tools/rails_formal.rb synthesize --model rails_example/quint/rails_core.qnt --property within_balance ...` — invariant found、kernel certificateあり、標準公理のみ。
- `ruby -w test/rails_formal_test.rb` — impact partition・schema validation・UPDR negative・Quint bounded minimizer tests追加後30 tests / 167 assertions passed。
- `mise exec ruby@3.4.13 -- ./scripts/build_ruby_lean_bridge.sh` — 1,100 theorem declarationsのaxiom auditと7 smoke checksを通過。
- `mise exec ruby@3.4.13 -- ./scripts/verify_all.sh` — 最終実行で終了コード0、`All local verification gates passed.`。Rails Formal 30 tests/167 assertions、Ruby→Lean importer 5,014 assertions/4,793 vectors、RSpec→Quint 41 tests/478 assertions、6 Rails scenarios、ActiveRecord/Action Pack/RubyCore bridgeを含む。ログは`/private/tmp/verify-all-final-synced-snapshot.log`。
- `ruby -w test/rails_formal_test.rb` — impact分析テスト追加後、21 tests / 120 assertions、失敗0。
- `mise exec ruby@3.4.13 -- ./scripts/run_rails_formal.sh /private/tmp/rails-formal-schema-final-cache-fixed` — 修正後manifest `passed`、23 candidates pass、6 cache hit/0 miss、158秒、5,400秒 budget内。Runnerの既定Veil cacheは`.rails-formal/quint-home`で、書き込み不可の`~/.quint`に依存しない。
- 保存artifact: `/private/tmp/rails-formal-final-current/`（初回結果は`run_manifest.json`へ、2回目結果は同manifestへ上書き。二回目manifestにはcache hit evidenceがある。初回missの全scenario記録は実行ログにあり、別ファイル保存はしていない）。
- 初回/二回目で5つのproof obligation（safety、closure/entailment、non-vacuity、precondition reachability、target action enabledness）がすべて`passed`。Rails core Veil探索、UPDR、quint typecheck/verify、Rails replayは全体ゲートでも成功。
- `actionlint .github/workflows/lean_action_ci.yml`、RubyLean snapshot/bridge検査、`bundle check`も成功。
- `ruby tools/rails_formal.rb impact --root . --output /private/tmp/rails-formal-impact-bounded-final.json` — 71 pathsを解析し64 mapped、7 explicitly ignored、0 unmapped、11 checksを提案。影響graphは[impact_graph.json](rails_example/formal/impact_graph.json)。新規未知pathのexit 3もtestで確認。
- `ruby tools/rails_formal.rb validate --input ...` — 実際のEvidence、Candidates、Run Manifest、Obligation、Impact Analysis artifactsが標準JSON Schemaと意味検査を通過。Counterexample testでstale trace digestを拒否。
- 保存済みEvidence artifactは35 sources / 591 Evidence / 35 coverage entries（33 partial、2 supported）。生成候補23件はすべてscenario verification `passed`。これはこのfixtureの抽出・検査集計であり一般Rails構文coverage率ではない。
- 初回Gemini ADC CLIは認証情報のsandbox accessが制限されHTTP前に終了コード2。その後のplayground project指定live API・schema/provenance成功を末尾に記録。
- 別repoとして公開`openSUSE/osem` upstream revision `88e51877fd10fe6c5c6818ecfaac07b315ec88de`を完全checkout。選択229 filesから959 Evidence、supported 0 / partial 114 / failed_closed 113 / unsupported 2、26,633 uninterpreted constructs、候補0。限定RSpec translatorでは113 specsすべてfail closed。隔離PostgreSQLで非browser RSpec 1,562 examples / 0 failures / 3 pending、修正viewportのJS suite 57 examples / 1 failure / 3 pending。Conferenceの失敗はdate表記をISOへ正規化する一時shimで同scenario成功、さらに全JS suite 57 examples / 0 failures / 3 pendingとなった。これはtranslatorがOSEM意味を検証した実績ではない。詳細は[拡張評価記録](RAILS_FORMAL_EXTENDED_EVALUATION.md)。

### 完了に必要な外部確認・残作業

1. ローカル変更をcommit/pushし、GitHub-hosted workflowを起動する。成功run、artifact、cache missからhitへの2回目のrunを記録する。**未実施:** この作業ではcommit/pushを行っておらず、hosted runは存在しない。
2. gcloud ADCを設定し、Gemini live応答がschema/provenance検証を通ってunreviewed artifactへ保存されることを確認する。**実施済み（2026-12-07）:** `GOOGLE_CLOUD_PROJECT=example-playground-project GOOGLE_CLOUD_LOCATION=global GEMINI_MODEL=gemini-3.5-flash-lite` で3種の選択Evidence抜粋（RSpec 2件 / Model / pinned OSEM `Event#registration_possible?`）からの実API生成、`validate --evidence`、`employee_record.rb` 候補の `verify-hypothesis`（Veil 3 obligations成功、`proves_natural_language_predicate: false`）を確認し、active `example-production-project` への非送信および未指定project/改ざんdigest拒否を確認した（詳細は末尾追記および[拡張評価記録](RAILS_FORMAL_EXTENDED_EVALUATION.md)）。
3. action ddminを実際の再現bugへ適用し、oracleとfixture CI integrationを固定して縮約反例を回帰fixtureにする。**一部実施:** `test/fixtures/quint/leave_probe_used_zero.qnt` の `used == 0` 違反を `quint-bounded` で 4状態→3状態へ縮約・Rails/SQLite replay・`validate` を経て `test/fixtures/counterexamples/99e3096660d2e3f24644c543.json` として promote し、`check_counterexample_fixtures.rb` のCI回帰対象とした。また Rails/SQLite oracle を用いた mixed `create_request + approve` 列の `action-ddmin`（2操作→1操作）テストも通過している。実発見bugへの適用・外部oracleをCIで自動再構成するaction-ddmin promotion・hash key rename・schedule縮小・大域最小性は未達。
4. OSEM full cloneでのtranslator coverage計測とnon-browser/JS RSpecは実施済み。repo全体のcoverageはsupported 0で113 specを含むfail-closedのまま。追加で`Event#registration_possible?`（192通り・Lean/Quint/Rails一致）および `Event#abstract_word_count`（511通り・`AbstractWordCount.lean` + 29/29 `frontend_coverage.json`・`verify_all.sh` offline CIゲート組み込み）を検証した。これは手動抽象化した対象メソッド群の有限runtime照合およびsyntax frontend計測であり、translatorがOSEM全体のRubyを意味保存変換した証拠ではない。詳細は[OSEM単一メソッド評価](RAILS_FORMAL_EXTENDED_EVALUATION.md#osemの単一メソッドを対象にした意味照合)。JS suiteはviewport修正後57 examples / 1 failure / 3 pending、`YYYY/MM/DD`をChrome date inputへ設定する互換shim後は57 examples / 0 failures / 3 pending。OSEM sourceやspecは変更していない。
5. LLM候補の独立holdout set、複数Evidenceのsupport/refute/unknown判定、golden setのprecision/cost/レビュー時間評価・自然言語主張と形式式の意味同値検証を追加する。**未実施:** API providerはproposal生成および`verify-hypothesis`による選択形式仕様との接続までで、評価データセットやAPI費用予算評価がない。
6. Git diff→evidence/property/model/proof graphの影響解析と不要再実行率計測を完成させる。**一部実施:** `ruby tools/rails_formal.rb impact --root . --output impact.json`がchanged pathsをgraphへ写像し、下流checksを列挙する。現treeは178 paths中171 mapped、7 explicitly ignored（`.slop-*.json` local review artifacts）、0 unmapped（`complete_for_declared_graph`、exit 0）。未知pathはexit 3、`partial_unmapped_changes`。全source coverage、checkを実際に自動選択して走らせるdispatcher、差分精度/再実行率評価は未実施。
7. Rails/Ruby/SQL subsetとadapter/transactionの境界を増やす場合、各追加構文にLean意味保存証明と負fixtureを追加する。任意のRailsアプリ全体の一般refinementは、有限fixtureやruntime differentialからは証明できず、対象言語とRails/adapter/DB意味論の形式化が別途必要。

### ローカル最終ゲート結果

`mise exec ruby@3.4.13 -- env QUINT_HOME="$PWD/.rails-formal/quint-home" ./scripts/verify_all.sh`を2026-12-07に最終実行し、Rails replay用SQLite DB分離を含め終了コード0、`All local verification gates passed.`で完走した。Lean proof auditは546 user-written theorem / 3,071 compiler-generated lemmas、Rails Formalは40 tests / 258 assertions、RSpec→Quintは42 tests / 480 assertions。6 scenario、manifest passed/7 artifacts、RubyLean bridge 1,100 theorem declarationsのaxiom auditとLevel 3 bridgeを通過。最終実行の詳細を以下に記録する。独立したdurable runは`.rails-formal/final-dec7/`に保存され、5 proof obligation全てpassed。その後のvendored Leanソース更新に合わせたverified source tree hashは `7196b6fcd7fe22062b906426e75d380f2f298377288611c99fd1025ac50ea7b1`。

その後、checked scenario loweringとRails application-model executionのworld/observation/history/effect traceを束ねる`lowerScenarioState_refines_checkedScenarioTrace`、実Rails traceをLean kernelで比較する`test/rails_runtime_trace_check.lean`を追加した。2026-12-07の最終`verify_all.sh`は終了コード0で完走し、542 user-written theorem / 3059 compiler-generated lemmaのaxiom監査、RSpec→Quint 42 tests / 480 assertions、6 scenarioのkernel_checked_runtime_trace、Veil探索・証明、Rails request/rollback、Rails Formal manifest schema検査まで通過した。ログは`/private/tmp/verify-all-runtime-kernel-trace.log`。Hosted CI、Gemini live API、任意Rails/Ruby/SQL意味論との一般refinementは未確認・未証明である。

GitHub連携でHEAD `be6bf6f3859247165fb553cd193724c2abdcc919`のpush workflow runを確認したがrunは0件、commit statusesも0件だった。現在の実装差分は未commit/unpushedなのでHosted CI成功の証拠はまだない。

2026-12-07の継続作業では、内部遷移を許す`WeakForwardSimulation`、内部eventを除いた有限trace refinement、trace-safety移送を[`Rails/TraceRefinement.lean`](Rails/TraceRefinement.lean)へ追加した。`lake build Rails`成功後、`scripts/verify_all.sh`も終了コード0で完走し、546 user-written theorem / 3,071 compiler-generated lemmaが標準axiom allowlistのみを使うことを確認した（ログ`/private/tmp/verify-all-weak-refinement.log`）。この汎用補題はRails実装のsimulation relationを導くものではなく、任意Rails/Ruby/SQLの一般refinementは依然未証明。

Gemini provider初回実装時はactive projectが`example-production-project`でADC tokenも取得できず、API要求を出さなかった。その後ADCで`example-playground-project`を明示した実API生成とschema/provenance検査に成功し、詳細を末尾の最終継続確認へ追記した。公式Vertex AI仕様に照合した結果、global endpoint hostを誤って構築していた実装不具合を見つけ、`aiplatform.googleapis.com`へ修正。修正前の回帰テストは失敗、修正後Gemini provider 8 tests / 56 assertionsが成功した。

provider endpoint修正後に`mise exec ruby@3.4.13 -- env QUINT_HOME="$PWD/.rails-formal/quint-home" ./scripts/verify_all.sh`を再実行し、終了コード0 / `All local verification gates passed.`を確認した。最新runではLean proof audit 546 user-written theorem / 3,071 generated lemma、Rails Formal 37 tests / 239 assertions、RSpec→Quint 42 tests / 480 assertions、RubyLean bridge 1,100 theorem auditを通過。Rails Formal manifestはpassed、7 artifacts、6 cache miss、約90秒だった。ログは`/private/tmp/verify-all-gemini-global-endpoint.log`。

続けてaction minimizerに空のaction列を持つ初期状態反例fixtureを追加した。修正前は`trace.actions`をnonemptyに限定して失敗し、修正後は初期違反の同一signatureとRails oracle再現を確認して`not_reduced`（操作0件のまま）を出力した。`mise exec ruby@3.4.13 -- ruby -w test/rails_formal_test.rb`は38 tests / 245 assertionsで成功（`/private/tmp/rails-formal-tests-empty-trace.log`）。後続でGemini project guardとRails replay DB分離を含め、全`verify_all.sh`を再実行して終了コード0を確認済み。

この結果はローカルの固定環境・固定scenarioの完了証拠であり、Hosted CI、Gemini live API、任意Rails refinement、実障害への汎用action reducer、OSEM実行時評価を完了扱いにしない。残作業一覧と評価範囲は[拡張評価記録](RAILS_FORMAL_EXTENDED_EVALUATION.md)にも記載した。


統合ゲート追試（2026-12-07、空操作列反例を扱うaction reducer修正後）:

- `mise exec ruby@3.4.13 -- env QUINT_HOME="$PWD/.rails-formal/quint-home" ./scripts/verify_all.sh` — 終了コード0、`All local verification gates passed.`。
- Lean proof audit: 546 user-written theorem / 3,071 generated lemma、標準axiom allowlistのみ。
- Rails Formal: 40 tests / 258 assertions。RSpec→Quint: 42 tests / 480 assertions。
- 6 scenarioでQuintとRails再実行を行い、観測traceをLean kernelで照合。Veilは4不変条件を8 stateで検査し、証明を受理。
- Rails Formal manifest: 7 artifacts、全scenario passed。Rails request/rollback trace、Action Pack 10 requestsも成功。
- RubyLean bridge: 1,100 theorem declarationsのaxiom監査、Level 3 runtime bridgeおよび回帰検査に成功。
- この再実行もローカル固定fixtureの証拠に限る。記載当時Google Cloud ADCは未設定でGemini APIへは送信していなかった（その後の成功結果は下記）。任意Rails/Ruby/SQL全体のsimulation premise、実バグを対象にした反例縮小、OSEMのtranslator意味カバレッジ、hosted CIは未完了。

最終ゲート再検証とsnapshot digest修正（2026-12-07）:

- SQLite分離後の初回全ゲートでは、Rails Formal 6 scenario成功後にRubyLean snapshot digest検査が失敗した。vendored Lean source treeの実digest `7196b6fcd7fe22062b906426e75d380f2f298377288611c99fd1025ac50ea7b1`を再計算し、`scripts/verify_ruby_lean_snapshot.py`の固定値と`SOURCE_SNAPSHOT.json`を同期。`python3 scripts/verify_ruby_lean_snapshot.py`、bridge build、1,106 theorem declarationsのaxiom auditが成功した。
- その後、全`verify_all.sh`を再実行して終了コード0、`All local verification gates passed.`を確認。ログは`/private/tmp/verify-all-dec7-final-db-isolated-rerun.log`。Lean proof audit 546 theorem / 3,071 generated lemma、Rails Formal 40/258、RSpec→Quint 42/480、6 scenario kernel trace check、4 Veil invariant、7 artifact manifest、RubyLean bridgeとLevel 3 dynamic bridgeが成功。

- 8操作の混在scenarioを追加し、個別のRSpec→Quint→Rails/SQLite replay→Lean trace照合で8 observations / 45 effectsを確認。追加scenarioを含む全ローカルゲートも終了コード0で完了（`/private/tmp/verify-all-dec7-long-sequence.log`）。有限DSL内で長い操作列を追加検証したものであり、一般Rails/Ruby/SQL refinementの残作業を解消するものではない。
- OSEM単一メソッド評価のlive runnerを拡張し、固定revisionのRails method実行→Prismで抽出したbodyのRubyCore/CRuby比較→Rails 192 observationsとの一致→Lean observation照合→Quint 192 tests→Lean abstract theoremを隔離PostgreSQL上で再実行、全て成功（`/private/tmp/osem-registration-rubycore-dec7/`）。RubyCore machineのkernel evaluationでは有限limit分岐も全Natでabstract ruleへrefinementする定理を追加。8 theoremのaxiom auditは標準公理`propext`, `Classical.choice`, `Quot.sound`のみ。Prism抽出・association置換の意味保存証明は残る。通常CI gateは保存済み観測行列からLean/Quint checksと生成再現性を検証する。OSEM全体のtranslator意味カバレッジは未達。

以前のGemini誤送信防止対応（2026-12-07）:

- Gemini providerからactive gcloud projectへのfallbackを削除し、`GOOGLE_CLOUD_PROJECT`明示を必須化。project未指定時はADC token取得・transport呼び出し前に失敗するnegative testを追加。
- `mise exec ruby@3.4.13 -- ruby -w test/rails_formal_test.rb --name '/gemini|provider/'` — 8 tests / 56 assertions、失敗0。
- `mise exec ruby@3.4.13 -- ruby -w test/rails_formal_test.rb` — Gemini guard追加直後は39 tests / 248 assertions、失敗0。DB分離修正後の最終全ゲートは40 tests / 258 assertionsで成功。
- 変更後の全`verify_all.sh`は終了コード0で完走済み（Rails replay DB分離後）。Rails Formal 40 tests / 258 assertions、RSpec→Quint 42 tests / 480 assertions、6 scenario replayとLean trace checkを含む全ローカルゲートが成功。
- その時点のgcloud active projectは`example-production-project`、ADC token取得に失敗しておりAPI実リクエストは未送信。後続のplayground projectを指定した実API成功記録は上記。

OSEM live-evaluation gateを追加した後の全`verify_all.sh`も2026-12-07に終了コード0で完了（`/private/tmp/verify-all-dec7-osem-gated.log`）。保存済みRails observation 192件のLean検査、Quint再生成一致・192 checks、Lean abstract theoremをCI向け通常gateで実行。続けてlive runnerを拡張し、隔離PostgreSQL上のOSEM Rails method 192入力をRubyCoreでも実行、CRubyおよびRails実測値との一致を確認した（`/private/tmp/osem-registration-rubycore-dec7/`）。外部リポジトリ全体のtranslator意味coverageは引き続きunsupported/partial中心で、未解消。

RubyCore machineでOSEM method ASTをkernel評価する有限limit分岐の全Nat refinement theoremを追加し、axiom allowlistを8 theoremへ拡張。最新版`verify_all.sh`は終了コード0で完了し、有限limit branchを含む8定理が標準axiom allowlist内と確認した。Prism抽出・置換自体のLean意味保存、OSEM whole-repository refinementは残る。

## 2026-12-07 最終継続確認

- Gemini providerの実CLIを再確認した。当初はsandboxからgcloud credentialsを読めなかったが、読み取り権限を得てADC token取得を確認。Vertex AIが有効な`example-playground-project`を明示し、選択Evidence 1件でlive requestを実行、候補1件を受信した。独立validatorは`valid schema_version=1`、引用IDは選択した1件のみ、provider/model provenanceが一致、review statusは`unreviewed`。artifactは`/private/tmp/gemini-live-candidate-dec7.json`。active projectの`example-production-project`は変更せず、同projectへ送信していない。
- 失敗系のfail-closed確認: Prism抽出対象へ余分な`registrations.count`依存を加えた入力は投影生成を拒否。Rails observationのcase 0を改ざんした入力はRubyCore/CRubyとRailsの不一致として拒否。両テストは期待した診断で失敗した。
- `git diff --check`成功。最新版の全ローカルgateとOSEM live runnerの証拠は本書および[拡張評価記録](RAILS_FORMAL_EXTENDED_EVALUATION.md)参照。
- Refinement contract checkerを強化し、契約内に登録された2 Lean theoremsを実際に`lake env lean`で解決できるか検査するよう変更。不正 theorem 名のnegative inputはコンパイルbinding失敗で拒否し、正規契約では関連Lean・Quint・Rails runtime bridge 7ファイルのSHA-256付き`contract_valid`を出力。これは証拠参照の整合性を強めるもので、Rails実装からtheorem premisesへの意味保存を証明するものではない。
- このチェッカー変更後に`mise exec ruby@3.4.13 -- env QUINT_HOME="$PWD/.rails-formal/quint-home" ./scripts/verify_all.sh`を再実行し、終了コード0と`All local verification gates passed.`を確認。RSpec→Quint 42/513、RubyCore coverage 12 tests、OSEM 192 cases、7 Rails Formal scenarios、8 OSEM RubyCore theorem audit、RubyLean Level 3 bridgeを通過した。
- **残る主要受入項目:** LLM提案predicateのLean/Quint検証・golden-set精度/費用評価、限定Rails subsetの抽出器からLean simulation premiseへの証明接続、Prism抽出・association置換の意味保存、既知の実不具合での反例縮約とreviewed regression fixture、別Rails repository全体の意味検証、GitHub-hosted clean-checkout CI。
- 「任意Rails/Ruby/SQLへの一般refinement」は任意機能を無制限に含める限り受入可能な単一実装完了項目ではない。次の実装段階では、Ruby/Rails/SQL/DB adapter/versionと許可構文を固定したsubsetを仕様化し、未対応機能をfail-closedにした上で、具体的な初期状態・step・観測・Effect/rollbackのsimulationを証明する必要がある。
- 2026-12-07にRails runtime trace Lean checkerを拡張し、選択scenario上でEffect列、操作観測、最終DB row、approved IDs、audit count、usage、transaction closedを実Rails/SQLite replayと照合した。対象idempotent retry scenarioのLean kernel checkと変更後の全`verify_all.sh`（546 theorem / 3,071 generated lemma auditを含む）は成功。これはsampled runtime differential evidenceであり、一般Rails/Ruby/SQL refinement gapは残る。
- action-ddminへ`--max-attempts`（既定500）の総oracle試行上限を追加した。予算切れは現在の再現traceを保存して`unknown`とし、最小化完了と誤報しない。予算1のnegative testと4-actionから1-actionへのsynthetic縮約を含む全`verify_all.sh`が終了コード0、Rails Formal 41 tests / 266 assertionsで完了。実際のRails bugを縮約したfixtureや大域最小性の保証は未達。
- Gemini仮説をsource scenario replayだけで`passed`にしてしまう経路を閉じた。formal proof時はCLI指定のQuint expression/modelをcandidateへ残し、自然言語predicateとの同値性は未検査と明示する。検証済みhypothesisにformalization記録が欠ければvalidatorが拒否する。回帰3 tests / 14 assertions、実Gemini artifact schema validation、全`verify_all.sh`（終了コード0、Rails Formal 43 / 275、Lean 546 theorem audit）成功。実Geminiの自然言語predicateをQuintへ意味保存する翻訳器とその候補の検証は未実装。

### 2026-12-07 継続実行: Gemini hypothesis verification fail-closed

- Source scenario replayは自然言語hypothesisを検証できないため、`verify-candidate`でhypothesisを`passed`にする経路を拒否する。
- `verify-hypothesis`はCLIで指定したQuint式/modelをcandidateへ記録し、証明範囲をその式に限定する。`proves_natural_language_predicate=false`と`natural_language_equivalence=not_checked`を必須にした。validatorとJSON Schemaが欠落・矛盾する記録を拒否する。
- Ruby 3.4.13のRails Formal test suiteは44 runs / 281 assertions、0 failures / 0 errors。統合`verify_all.sh`もこのCLI回帰テスト追加前の版で終了コード0。更新後はRails Formal全suiteを個別再実行して成功した。
- 自然言語→Quint形式化の意味保存証明、Geminiが生成した当該候補の妥当な形式化、候補品質golden setは未実施。形式式の検査成功は自然言語主張の証明を意味しない。

### 2026-12-07 継続実行: 複数Rails repository matrix評価

- `tools/evaluate_rails_repository.rb`へrevision pin照合を追加。`--revision`が実checkout HEADと異なれば評価を中断し、照合なしのtargetを`revision_verified=false`と記録する。
- `tools/evaluate_rails_matrix.rb`を追加。複数Rails checkoutの選択source、Evidence、候補、supported/partial/failed_closed/unsupported件数、未解釈構文を集約する。
- Rails sampleとopenSUSE OSEMのmatrix run成功。Rails sampleは23 source / 369 Evidence / 39 candidates / 2 supported / 20 partial / 1 unsupported。OSEMは229 source / 959 Evidence / 0 candidates / 114 partial / 113 failed_closed / 2 unsupported。OSEM target SHA `88e51877fd10fe6c5c6818ecfaac07b315ec88de`のpin一致を確認。誤ったSHAはnegative runで拒否。
- matrix CLIの回帰テストを加え、Ruby 3.4.13 Rails Formal suite 45 runs / 291 assertions、失敗0。全`verify_all.sh`も終了コード0、`All local verification gates passed.`（`/private/tmp/rails-formal-verify-all-matrix.log`）。
- これは複数repositoryにまたがる抽出coverage評価であり、任意Rails/Ruby/SQLに対する一般refinement証明ではない。OSEMは単一methodの192入力照合を別途実施済みだが、OSEM全体の意味検証と実バグの反例縮小fixtureは未達。

### 2026-12-07 継続実行: OSEM method abstractionの全入力RubyCore theorem

- `rubyCore_refines_abstraction_all`を追加。全6 abstract state、両registration flag、全optional Nat limit、全Nat countにわたりRubyCore method modelの出力とabstract ruleが一致することをLean kernelで証明。
- `lake env lean -DwarningAsError=true external_evaluations/osem_registration_possible/RubyCoreSemantics.lean`成功。axiom auditorを9 theoremへ更新し、標準axiom集合のみを確認。
- OSEM revision `88e51877fd10fe6c5c6818ecfaac07b315ec88de`でfocused Rails spec 6/6、live Rails→RubyCore/CRuby 192/192、Lean observation validation、Quint 192/192、abstract Lean theoremを再実行し成功。artifact `/private/tmp/osem-registration-live-recheck/`。
- 未解決: theoremの`registrationMethod`がPrismで抽出された実Rails ASTの意味を保つ接続証明、ActiveRecord association/SQL状態とのrefinement、OSEM repository全体・任意Rails/Ruby/SQLの一般refinement。

### 2026-12-07 継続実行: full rebuildで見つけたRubyLeanBridge proof regression

- cleaner full buildで`RubyLeanBridge.lean`のCore primitive evaluation proof 3箇所、positive integer division embedding、generic binary wrapper、division positivity proofが失敗することを発見。
- proofを`evalPrim`へ明示接続し、正のNat divisor表現と各operator branchのsimulationを修正。`lake env lean RubyLeanBridge.lean`成功、`lake build RubyLeanBridge`成功（122 jobs）。
- 修正後の`verify_all.sh`は終了コード0、`All local verification gates passed.`。Rails Formal 45/294、RSpec→Quint 42/513、OSEM RubyCore 9 theorem axiom audit、Veil、Rails/Action Pack、RubyCore Level 3 bridgeを通過。log: `/private/tmp/rails-formal-verify-all-final-continuation.log`。
- この結果は明示subsetのproof/build regressionを閉じる。抽出器からsimulation premiseへの意味保存証明、および任意Rails/Ruby/SQL refinementは未完了。

### 2026-12-07 継続実行: OSEM抽出ASTとRubyCore modelをLeanで接続

- OSEM Prism projection runnerにmethod-only outputとRubyLean `--lean-term`比較を追加。固定sourceからのAST項はchecked-in projection termと完全一致しなければlive evaluationを拒否する。
- `extractedRegistrationMethod`をLeanへ追加し、`extracted_registration_method_matches_model`を`rfl`で証明。これは実行runnerのbyte comparisonとLean項 equalityを介し、pinned method body projectionを`rubyCore_refines_abstraction_all`の対象ASTへ接続する。
- 比較演算子を`<`から`<=`へ改ざんしたsourceはAST mismatchで拒否。OSEM pinned runnerは実Rails 192 observations、RubyCore/CRuby一致、Lean/Quint 192 casesまで終了コード0。artifact `/private/tmp/osem-registration-ast-link/`。
- axiom auditorは10 theoremを検査。projection equality theoremはaxiomなし、他の9 theoremは標準`[propext, Classical.choice, Quot.sound]`のみ。
- 未完了: ActiveRecord query/count semanticsと具体DB状態へのsimulation、Prism parser/rewriter全入力での一般意味保存、callback/transaction/concurrency/controller、OSEM repository全体、任意Rails/Ruby/SQL refinement。

### 2026-12-07 継続実行: AST接続後の全ゲートとtimeout子プロセス回収

- `RailsFormalCLI.capture`をprocess group単位で終了するよう変更し、timeout時に子プロセス・wait thread・pipe readerを回収する。0.1秒のtimeoutで子Ruby PIDが残らない回帰テストを追加。`mise exec ruby@3.4.13 -- ruby -w test/rails_formal_test.rb`は46 runs / 298 assertions、失敗0。
- UPDR強化節モデル単体はVeil solver 23 calls / 1.7秒、強化節1件、Lean kernel-checked certificateで成功。
- OSEM抽出AST接続を含め全`verify_all.sh`を再実行し、終了コード0。Rails Formal 46/298、RSpec→Quint 42/513、Rails Formal manifest 7 artifacts passed、OSEM theorem axiom audit 10件、RubyCore bridgeまで通過。`All local verification gates passed.`。log: `/private/tmp/rails-formal-verify-all-ast-and-timeout-final.log`。
- この全ゲートはローカル有限fixture群の確認であり、Hosted CIは未実施。任意Rails/Ruby/SQLの意味保存refinement、実不具合の反例最小化、OSEM全repositoryの意味論は未完了。

### 2026-12-07 継続実行: 単体scenario gateのRuby lock整合

- standalone `tools/verify_rspec_quint.sh`がshell既定Ruby 3.4.5を選び、Rails bundleのlocked gemsをロードできないことを再現。統合gateでは3.4.13をPATHへ明示していたため環境選択に差があった。
- scriptが`rails_example/Gemfile.lock`のRuby版を読み、miseで一致する版を自動選択するよう修正。`RAILS_RUBY_BIN`で指定可能とし、lock版不一致はbundle起動前に明示エラーで終了する。
- 外部miseラッパーなしのscenario実行がRails/SQLite replayとLean runtime trace checkまで成功。ruby 3.4.5強制の負試験は終了コード2で早期拒否。差分whitespace検査も成功。
- 変更後の全`verify_all.sh`も終了コード0。Rails Formal 46/298、RSpec→Quint 42/513、7 artifact manifest passed、OSEM theorem audit 10件。log: `/private/tmp/rails-formal-verify-all-ruby-lock-entrypoint.log`。
- これはRails評価の実行環境再現性を改善する。任意Rails/Ruby/SQL refinementやcoverageの範囲は増加しない。

### 2026-12-07 継続実行: 現実的境界内のrefinement定理・provenance検証・反例fixture化・OSEM統合検証

- [`Rails/LeaveApprovalRefinement.lean`](Rails/LeaveApprovalRefinement.lean) を追加し、`ConcreteState`（`Rails.ApplicationWorld` と `LeanRuby.Effect` の閉transaction境界・内部read stutter遷移＋可視 `create`/`approve` 遷移）から `quintSystem` への `WeakForwardSimulation`（`railsConcreteRefinesQuint`, `railsConcrete_preserves_visible_trace_safety`, `railsConcrete_preserves_within_balance`）を証明した。`lake env lean test/verify_proofs.lean` のaxiom監査は **553 user-written theorems (+ 3,098 compiler-generated lemmas)** が標準公理のみを使用。`rails_example/formal/refinement.json` の `additional_lean_bindings` へ登録し、`tools/check_refinement_contract.rb` でコンパイルおよびSHA-256検証を確認済み（不正theorem名拒否回帰テスト追加）。
- `tools/rails_formal.rb validate --input CANDIDATES.json --evidence EVIDENCE.json` により cross-artifact provenance（`generated_from == SHA256(evidence_raw)`、引用`evidence_ids`の存在、provider metadata整合）を強制し、`scripts/run_rails_formal.sh` にも接続した。`RailsFormalCLI.capture` の `US-ASCII` 環境における UTF-8 出力クラッシュ、`evidence.rb` の empty model / `.md` / `.rbs` coverage判定、`tools/rails_ruby_bin.rb` による `Gemfile.lock` Ruby解決も修正済み。
- Gemini 3.5 Flash-Lite (`gcloud` ADC, `GOOGLE_CLOUD_PROJECT=example-playground-project`, `GOOGLE_CLOUD_LOCATION=global`) により、`rails_example` RSpec (`03459ea7a0094a51682f9eae,2e29eb30e7607e29b6d935d3`)・Model (`33d9980227c2f82fba62f24f`)・pinned OSEM `Event#registration_possible?` (`6567c2a3d511b3192863e7ce`) から実API hypothesis生成 → `validate --evidence` → `verify-hypothesis`（Veil 3 obligations, `proves_natural_language_predicate: false`）まで実確認し、active project (`example-production-project`) 不変更およびmissing project/tampered digestのfail-closedを確認した。
- 反例最小化では、Quint `used == 0` 違反（`test/fixtures/quint/leave_probe_used_zero.qnt`）に対し `quint-bounded` 縮約（4 states/3 transitions → 3 states/2 transitions）＋実Rails/SQLite replay＋`validate`＋`promote` を通し、**回帰fixture 1件** (`test/fixtures/counterexamples/99e3096660d2e3f24644c543.json`) を `check_counterexample_fixtures.rb` へ登録。さらに mixed `create_request + approve` Rails/SQLite oracleによる `action-ddmin`（2操作→1操作）テストを追加し、`test/rails_formal_test.rb` は **51 runs / 334 assertions / 0 failures**。
- OSEM評価では、Python 3.9互換性修正（`verify_abstract_word_count.py` の `zip(..., strict=True)` 除去）および `scan_rubycore_method_frontend.py` の `--ruby` PATH/RUBY伝播修正のうえ、隔離PostgreSQL上で `osem_registration_possible/run.sh`（192/192）と `osem_event_methods/run_abstract_word_count.sh`（511/511）を再実行し終了コード0。さらに `scripts/verify_all.sh` に `osem_event_methods`（`AbstractWordCount.lean`, 511 observations, 29/29 `frontend_coverage.json`）のoffline CIゲートを組み込み、`evaluate_rails_matrix.rb` を更新後の `evidence.rb` で再実行した（`rails_example`: 23 sources / 199 evidence / 39 candidates / `supported 2, partial 18, failed_closed 2, unsupported 1`; `osem`: 229 sources / 959 evidence / 0 candidates / `partial 114, failed_closed 113, unsupported 2`）。
- `rails_example/formal/impact_graph.json` と `.gitignore` を更新し、`tools/rails_formal.rb impact --root .` で全変更・追加ファイルの graph 接続（`complete_for_declared_graph`、exit 0）を確認した。
- **2026-12-07 3本柱拡張を完了:**
  1. `Rails/RelationalSqlRefinement.lean` でパラメトリック複数エンティティ `RelationalDb` / `DbValid` / `SqlStmt` / `strictTransactionHandler` / 任意 `LeavePolicy` (`allowNegative = false`) の `WeakForwardSimulation`、Level 2 `import-ruby-effects` 生成プログラム (`Rails/ImportedLeaveSqlEffects.lean`) の end-to-end 証明、および 2-worker row-lock 並行プロトコル refines 逐次仕様 (`lockedConcurrent_refines_sequential`) 対 ロック無しTOCTOU反例 (`unlocked_toctou_race_exists`) を Lean kernel で証明（643 theorems / 3,514 lemmas、標準公理のみ）。
  2. `GoldenSetEvaluator` により Gemini 3.5 Flash-Lite (`GOOGLE_CLOUD_PROJECT=example-playground-project`, `global`) で 12ケース×2反復 = 24 runs の品質・安全性・Veil (6/6)・費用 (`$0.0134453` USD)・遅延評価を実施。
  3. 実 ActiveRecord + SQLite 差分オラクル (`tools/rails_bug_replay_oracle.rb`) を用いて `bug:leave_approval_stale_read_toctou`（10→6 actions）と `bug:osem_registration_limit_toctou`（9→4 actions）を 1-minimal `action-ddmin` 化し、`--mode buggy` / `--mode fixed` 差分検証付きで `test/fixtures/counterexamples/` へ promote 完了。
- 依然として境界外・外部依存である項目: CRuby Cランタイム全体・未モデル化動的構文・OSスレッド・DBMS C実装ロック機構への直接意味論、LLM自然言語predicate→Quintの任意自動翻訳意味同値証明、OSEM repository全体のsemantic coverage、GitHub-hosted CIのpush実測。
