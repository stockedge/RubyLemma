# Rails Formal ギャップ対応の実装と使い方

更新日: 2026-12-06

この文書は [ギャップ分析](RAILS_FORMAL_GAP_ANALYSIS.md) に対して追加した実行経路を説明する。対象の実証モデルは有限のRails休暇承認例であり、任意Ruby/Railsアプリケーションの自動形式化を主張しない。

## ローカル検証記録

2026-12-06に以下を実行した。

- `mise exec ruby@3.4.13 -- ./scripts/run_rails_formal.sh /private/tmp/rails-formal-schema-final-cache-fixed` — success manifest。6 scenario pass、23 candidates pass、6/6 cache hit、0 miss、158秒、wall budget 5,400秒以内。Evidence/候補/2 UPDR artifact/5 obligations/refinement contract/reportを生成。
- `mise exec ruby@3.4.13 -- ./scripts/verify_all.sh` — 2026-12-06に終了コード0で完了。RSpec、ActiveRecord、Quint/Veil、Lean bridgeを含む詳細は[残作業一覧](RAILS_FORMAL_REMAINING_WORK.md)に記録した。
- `mise exec ruby@3.4.13 -- ruby -w test/rails_formal_test.rb` — impact ignored-path partition・JSON Schema受理/拒否・UPDR証明書/unsafe/unsupported・counterexample bounded/action minimization・mixed create+approve Rails/SQLite ddmin・UTF-8 capture・cross-artifact provenance・refinement theorem binding拒否・Gemini endpoint regressionを含む51 tests / 334 assertions passed。
- Gemini providerの単体確認は`mise exec ruby@3.4.13 -- ruby -w test/rails_formal_test.rb --name '/gemini|provider/'`で8 tests/56 assertions。global host/pathとregional REST形状、gcloud ADC token header、選択Evidence redaction、JSON Schema、未選択Evidence引用拒否をmock transportで確認。global endpointの誤hostを修正。
- Gemini実CLIは選択Evidenceで起動し、active project (`example-production-project`) を変更せずコマンド単位で`example-playground-project`を指定してlive生成・`validate --input ... --evidence ...`のschema/provenance validation（SHA-256 `generated_from`、選択`evidence_ids`包含、provider metadata整合）および`verify-hypothesis`の明示Quint式検証（`proves_natural_language_predicate: false`）まで確認済み（`rails_example` RSpec/Modelおよびpinned OSEM `app/models/event.rb`）。詳細は[拡張評価記録](RAILS_FORMAL_EXTENDED_EVALUATION.md)。
- action sequence delta debuggingはmock oracle testのほか、一時SQLite-backed Rails replay oracleに接続し、意図的な合成failure signatureを3/4操作やmixed `create_request + approve`操作列から1操作へ縮約した。実サンプルcontroller/DB/effect traceでの接続確認で、実際のRails bugを縮約した結果ではない。
- 公開`openSUSE/osem` upstream revision `88e51877fd10fe6c5c6818ecfaac07b315ec88de`を完全checkoutし、選択229ファイル（52 models、61 controllers、113 specs、3 schema/config/Gemfile）を評価した。959 Evidence、supported 0、partial 114、failed_closed 113、unsupported 2、26,633 uninterpreted constructs、候補0。nested RSpec構造等のため113 specはすべてfail closed。隔離PostgreSQL上で非browser RSpec 1,562 examples / 0 failures / 3 pending、shimなし正規viewportのJS suite 57 examples / 1 failure / 3 pending、date入力互換shim使用時は57 examples / 0 failures / 3 pending。さらに`Event#registration_possible?`（192 inputs）および`Event#abstract_word_count`（511 inputs）のlive RubyCore/CRuby/Rails比較、ならびにoffline CIゲート（`RubyCoreSemantics.lean`, `AbstractWordCount.lean`, 511 observations, 29/29 frontend coverage）を検証。これはOSEM全体のtranslator意味保証ではない。詳細と証拠境界は[拡張評価記録](RAILS_FORMAL_EXTENDED_EVALUATION.md)に記録。
- `ruby tools/rails_formal.rb impact --root .` — 全changed/untracked filesが`complete_for_declared_graph`（0 unmapped、7 explicitly ignored `.slop-*.json`、exit 0）。未知pathは引き続きpartial/exit 3。
- Rails 8.0.5.2の`active_record_authorization_test.rb`、`leave_effects_test.rb`、RSpec 6 examples — HEADのplatform-specific Gemfile.lockを一時ディレクトリに複製して実行し、すべて成功。リポジトリのGemfile.lockはこの検証目的で変更しない。
- Quintが出力した意図的`used == 0`違反（`test/fixtures/quint/leave_probe_used_zero.qnt`）をingestし、`quint-bounded` re-simulation（4 states/3 transitions → 3 states/2 transitions）後にRails/SQLite replay・`validate`・`promote`を実行し、promote済み回帰fixture 1件（`test/fixtures/counterexamples/99e3096660d2e3f24644c543.json`、`check_counterexample_fixtures.rb`で常時再検証）を登録した。これはパイプラインの動作試験であり、実装バグの検出ではない。
- GitHub-hosted Actionsのrunは実施していない。workflowの実測結果はpush後に確認する。

## 一括パイプライン

```sh
QUINT_BIN="$PWD/tools/quint/node_modules/.bin/quint" \
QUINT_HOME=/path/to/writable/quint-home \
mise exec ruby@3.4.13 -- ./scripts/run_rails_formal.sh /path/to/output
```

Quintを初回利用する場合は、先に `quint veil install` を実行する。パイプラインは以下を順に実施する。

1. RSpec、RailsのMinitest/custom assertions、DB定義、Active Record宣言とmethod source、policy/controller、RBS、明示REQ行からEvidence IRを作る。
2. commit・source SHA-256・line・extractor versionを検査し、対応外構文を`partial`/`unsupported`として残す。
3. RSpec期待値を仕様候補にし、各候補をLean scenario checker、Quint parse/typecheck/test、Rails replayで検査する。
4. Veil `#updr`でRails `rails_core.qnt`の`within_balance`をkernel certificate付きで確認し、別の非帰納mutex模型で補助条件の合成も確認する。
5. Rails縮約モデルについて安全性、帰納閉包/含意、non-vacuity、precondition到達性、対象action enablednessを別々に検査する。proof dependency graphは欠落参照と循環を拒否する。
6. Lean/Quint/Railsの結果、根拠、保証境界をMarkdown/JSON artifactにまとめる。

## CLI

| コマンド | 用途 |
|---|---|
| `ruby tools/rails_formal.rb extract --root . --output evidence.json [paths...]` | 複数ソースからEvidence IRを生成 |
| `ruby tools/rails_formal.rb validate --input evidence.json [--evidence evidence.json]` | Evidence/candidate/counterexample構造とcross-artifact provenanceをfail-closedで検査 |
| `ruby tools/rails_formal.rb candidates --input evidence.json --output candidates.json` | RSpec期待値から、未承認の候補を生成 |
| `ruby tools/rails_formal.rb hypothesis --input evidence.json --proposal proposal.json --output candidates.json` | 外部LLMまたは人間の仮説を、根拠ID付き未承認候補として取り込む |
| `ruby tools/rails_formal.rb generate-hypothesis --provider openai|gemini --input evidence.json --evidence-ids ID[,ID...] --output candidates.json` | OpenAI Responses APIまたはGemini 3.5 Flash-Lite/Vertex AIへ選択根拠抜粋のみ送り、未承認候補を作る |
| `ruby tools/rails_formal.rb verify-scenarios --input candidates.json` | scenario単位でLean/Quint/Railsを検査。content hashが一致する成功結果を再利用 |
| `ruby tools/rails_formal.rb verify-hypothesis --input candidates.json --id ID --model MODEL --property Q --candidate I --observation O` | safety、inductive closure/implication、reachabilityを実行 |
| `ruby tools/rails_formal.rb review --input candidates.json --id ID --decision accepted --reviewer NAME --reason TEXT` | verification成功後に人間が承認/却下し履歴を保存 |
| `ruby tools/rails_formal.rb synthesize --model MODEL --property NAME --main MODULE --require-strengthening` | Veil UPDRで合成し、kernel証明付き結果を保存 |
| `ruby tools/rails_formal.rb obligation --model MODEL --property P --candidate I --observation O --precondition P0 --enabled-action A --dependency-graph graph.json` | safety、帰納閉包/含意、reachability、precondition/action enablednessと依存graphを検査 |
| `ruby tools/rails_formal.rb counterexample ingest|minimize|replay|promote ...` | ITF保存、prefixまたは`--strategy quint-bounded`による再探索短縮、Rails再実行、回帰fixture登録 |
| `ruby tools/rails_formal.rb impact --root . [--base REF] [--changed-file PATH] --output impact.json` | Git diffとuntracked pathsを宣言済みpath dependency graphへ伝播し、影響するcheckを列挙。unmapped fileがあればexit 3・`partial_unmapped_changes`を返す |
| `ruby tools/rails_formal.rb report --input evidence.json ...` | Evidence、候補、UPDR、obligation、refinement境界をレポート化 |

`impact`の判定は[impact_graph.json](rails_example/formal/impact_graph.json)に宣言したpathのみを対象にする。`ignored_paths`はlocal review artifact `.slop-*.json`を明示的に除外し、`ignored_files`へ記録する。`--explicit-only --changed-file PATH`は単一path分析とテスト用。`checks_to_run`は提案であり、自動dispatchやcheck omissionの安全性証明ではない。最新のworking-tree観測では全178 changed/untracked pathsが171 mapped、7 explicitly ignored、0 unmapped（`complete_for_declared_graph`、exit 0）。未知変更が一つでもあればpartial/exit 3となり、出力checksだけでfull gateを代替しない。

JSON契約は [`rails_formal/schemas`](rails_formal/schemas) に置く。OpenAI providerはmodel名を`OPENAI_MODEL`で指定し、TLS、`store:false`、JSON Schema出力、選択上限、request byte budget、secret/emailのredaction、429/5xx/timeout retryを適用する。Gemini providerはVertex AI `generateContent`、gcloud ADC bearer token、必須の明示`GOOGLE_CLOUD_PROJECT`、`GOOGLE_CLOUD_LOCATION`（既定`global`）、`GEMINI_MODEL`（既定`gemini-3.5-flash-lite`）、JSON structured outputを使う。active gcloud projectへはフォールバックしないため、誤ったprojectへの送信を防ぐ。両providerともEvidence ID、kind/class、最大2,000文字のstatement抜粋、相対path、行番号だけを送信し、Evidenceの`data`やsource bodyは送信しない。候補は常に未承認のまま、`validate --input CANDIDATES.json --evidence EVIDENCE.json` でSHA-256 `generated_from`と引用`evidence_ids` provenance・provider metadata整合も検査する。

Geminiを使う場合は、Vertex AI APIが有効で`roles/aiplatform.user`等の呼出権限を持つprojectに対してgcloud ADCを設定する。

```sh
gcloud auth application-default login
gcloud config set project PROJECT_ID
gcloud auth application-default print-access-token >/dev/null
export GOOGLE_CLOUD_PROJECT=PROJECT_ID
export GOOGLE_CLOUD_LOCATION=global
export GEMINI_MODEL=gemini-3.5-flash-lite
mise exec ruby@3.4.13 -- ruby tools/rails_formal.rb generate-hypothesis \
  --provider gemini --input .rails-formal/evidence.json \
  --evidence-ids ID[,ID...] --output .rails-formal/gemini-candidates.json
mise exec ruby@3.4.13 -- ruby tools/rails_formal.rb validate \
  --input .rails-formal/gemini-candidates.json --evidence .rails-formal/evidence.json
```

Tokenはコマンド出力やartifactへ保存しない。詳細な別repository計測と実API接続状態は[拡張評価記録](RAILS_FORMAL_EXTENDED_EVALUATION.md)を参照。

Evidence/Candidate/Run Manifest/Obligation/Counterexample/Impact AnalysisのDraft 6 schemasを用意し、固定versionの`json-schema` gemでartifact構造・型・required/additional propertiesを実検証する。さらに独自の交差フィールドinvariantを検査する。標準validatorで全schema constraintを検査するが、独自の意味検査が標準schemaより厳しい/異なる受理範囲を持たないことを一般的に証明するconformance suiteは未実装。

## UPDRの動作証拠

[`updr_strengthening.qnt`](rails_example/quint/updr_strengthening.qnt) は、到達状態では`mutually_exclusive`が成立する一方、単独では帰納的でない小さな状態機械である。UPDRは補助条件`active ∨ ¬committed`を合成し、Veil CLI出力をLean kernelで認証する。CIはstrengthening clauseが少なくとも1つ生成され、standard axiomsだけのcertificateが付くことを要求する。

Railsの`rails_core.qnt`では既知のpropertyをVeilで確認する。これはRails controller/SQLの証明ではなく、VeilのUniversal invariant synthesis範囲外のRuby/Rails構文を一般に受理する保証でもない。

## Counterexample lifecycle

- `ingest`はproperty、model hash、seed、ITF全体を保存する。分類は指定でき、省略時は`unclassified`として記録される。
- `minimize`は既定で違反stateまでのprefixを残し、`--strategy quint-bounded`は同じmodel/propertyをQuint TypeScriptでより短いdepthから再simulationする。`--strategy action-ddmin --oracle-command '["ruby","path/to/replay_oracle.rb"]'`は`trace.actions`をchunk単位で削り、さらに各操作のnested JSON array item/object field削除と整数・Float・真偽値・文字列leaf縮小候補を試し、毎回argv形式のoracleで再実行する。oracleは`status`, 同一`failure_signature`, regenerated `trace.actions`/`trace.states`, `replay.status="reproduced"`をJSONで返さなければ受理されない。外部コマンドはshell経由で起動しない。oracleが同じ失敗を再現できない候補は捨てる。1-minimal保証は単一操作削除と実装済みの単一payload編集候補に限る。実際のbugへの適用にはRails/Quint専用oracleが必要で、合成oracle testだけから実bugや大域最小性を主張しない。
- `replay`は既存ITF→Rails adapterでtraceを再実行し、再現できた結果だけがpromotion可能。
- `promote`は現在のmodel/trace digest、minimize後の同一traceのRails replay、空でないreviewer/reasonを要求して`test/fixtures/counterexamples/`へ保存する。prefix/boundedはCI fixture checkerが再検査する。action-ddmin出力は外部oracleをCIで再構成する仕組みが未定義のため自動promotionを拒否する。

## Rails adapterと保証境界

[`refinement.json`](rails_example/formal/refinement.json) はRails concrete fieldとQuint abstract field、HTTP/DB/effect observations、selected runtime evidence、前提を記録する。`check_refinement_contract.rb`は契約の対応先、状態フィールド、effect alphabet/transaction境界、実行証拠の存在を検査する。

実際の対応証拠は次の3種類に分かれる。

- Lean: checked scenarioからRails **Lean ApplicationWorld**への有限scenario state/effect/history対応。
- Quint/Veil: Quint縮約状態に対する探索・不変条件・UPDR certificate。
- Rails/ActiveRecord: 選んだRSpec/ITF操作列の各操作時点のHTTP状態、DB行、承認ID、監査event、ordered effectsとtransaction境界。各観測と最終worldをLean scenario出力と比較する。

これらの間に、Rails controller・ActiveRecord・SQLite・並行transactionの全実行をLeanで結ぶ一般refinement theoremはまだない。ただし、[`Rails/LeaveApprovalRefinement.lean`](Rails/LeaveApprovalRefinement.lean) には、休暇承認の有限concrete状態（`Rails.ApplicationWorld` と `LeanRuby.Effect` 閉transaction列、`ConcreteState`）から `quintSystem` への `WeakForwardSimulation`（`railsConcreteRefinesQuint` / `railsConcrete_preserves_visible_trace_safety` / `railsConcrete_preserves_within_balance`）を追加し、[`refinement.json`](rails_example/formal/refinement.json) と [`tools/check_refinement_contract.rb`](tools/check_refinement_contract.rb) でLeanコンパイルとSHA-256検査を結んでいる。これは固定されたconcreteモデル内の証明であり、任意Rails/Ruby/SQL意味論をLeanで一般証明するものではなく、報告書はこの境界を`not_kernel_proved`として明示する。

選択RSpec scenarioのRails replay traceについては、`tools/replay_leave_trace.rb`が各操作のeffects/status/usedを一時JSONに出し、`test/rails_runtime_trace_check.lean`がscenario JSONからLean期待値を再計算する。Lean kernelは効果列・観測列の実測一致と、Quint lowering historyからRails application semanticsへの有限scenario refinement lemmaを確認する。`scripts/verify_all.sh`上の全6 scenarioで実行し、2026-12-07に全ローカルゲートが終了コード0で完了した。これは選択fixtureの比較確認であり、一般Rails runtime refinement証明や全DB行/監査DBモデルの定理ではない。

任意のラベル付き遷移系について、各concrete stepを同じ観測labelのabstract stepへ写す`ForwardSimulation`に加え、抽象状態を変えない内部遷移を許す`WeakForwardSimulation`を[`Rails/TraceRefinement.lean`](Rails/TraceRefinement.lean)へ追加した。可視labelだけを射影した有限traceのsimulationとtrace-safety移送をLean kernelが検査する。これは一般的なproof composition theoremであり、特定Rails/Ruby/SQL semanticsがinternal stutter / visible-step premiseを満たすことを証明したものではない。固定scenario実測と任意コードからpremiseを得る証明の境界は引き続き残る。

## CIと増分実行

新しい`rails-formal-end-to-end` jobはGem/Quint/Lean/Veilを固定したうえで一括パイプラインを走らせ、evidence・候補・証明・replay reportをartifactとして保存する。各scenarioのcache keyはspec、変換器、formal Ruby library、Lean bridge、Rails adapter、effect contract、lockfile、Ruby/Quint/Lean versionの内容hashから作る。成功結果のみ再利用する。scenario wall timeとcache hit/missを出力し、budget超過は`unknown`/`timeout`として成功扱いしない。

CI workflowを追加しただけではGitHub-hosted jobが動いた証拠にならない。push後のrun結果は別途確認が必要。
