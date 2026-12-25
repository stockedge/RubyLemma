# Rails Formal 拡張評価記録

更新日: 2026-12-07（Gemini実API確認を追記）

この記録は、Gemini接続、別Railsリポジトリ評価、操作列反例縮約、一般refinementの現状をまとめる。テスト用の合成証拠と実運用で得た証拠を区別する。

## Gemini 3.5 Flash-Lite / Vertex AI

`GeminiHypothesisProvider`を追加し、Vertex AI `generateContent`へgcloud ADC bearer tokenで接続する。既定modelは`gemini-3.5-flash-lite`、locationは`global`。Global用hostは`aiplatform.googleapis.com`、regional用hostは`{location}-aiplatform.googleapis.com`を選択する。Googleの[モデル仕様](https://docs.cloud.google.com/gemini-enterprise-agent-platform/models/gemini/3-5-flash-lite)ではこのmodel IDはGAでglobal locationが利用可能、[global endpoint仕様](https://docs.cloud.google.com/gemini-enterprise-agent-platform/resources/locations)は`aiplatform.googleapis.com`を指定している。公式仕様との照合で、以前の実装が`global-aiplatform.googleapis.com`を生成する不具合を発見し修正した。選択したEvidenceの識別子・種類・最大2,000文字のstatement・相対path・行番号のみを送信し、source本文やEvidenceの生データはpromptに含めない。secret、token、password、email形式文字列をredactし、出力JSONのschemaと引用Evidence IDを検査して未承認候補として保存する。

確認結果:

- mock transport: provider関連8 tests / 56 assertions passed。regional/global endpoint host/path、authorization header、request schema、selected-evidence制約、redaction、応答schema、引用ID provenance、明示projectなしではtoken/APIを呼ばず失敗することを確認。global endpointの誤host回帰テストは修正前に失敗、修正後成功。
- 初回実CLI試行（sandbox権限の取得前）: OSEM評価から選んだEvidenceを指定したが、gcloud credentialsへのアクセスが制限されHTTP前に終了。APIへデータは送信していない。
- この初回試行時点では未確認だったVertex AI実応答、project/identityのIAM、schema/provenance受理は、後続のplayground projectを明示した実API確認で解消した。なおactive gcloud projectの`example-production-project`は変更・利用していない。

**2026-12-07 継続実行で実API確認済み:** gcloud ADC token取得に成功した。active projectの本番設定は変更せず、ACTIVEかつVertex AI APIが有効な`example-playground-project`をコマンド単位で明示し、Evidence `03459ea7a0094a51682f9eae`（RSpecの競合申請時残高期待）だけを送信した。`gemini-3.5-flash-lite`から1候補を受信し、出力を`/private/tmp/gemini-live-candidate-dec7.json`に保存。providerが記録したusageは464 tokens（prompt 328 / candidate 136）。`rails_formal.rb validate`が`valid schema_version=1`を返し、candidateの引用IDが選択Evidence 1件だけであること、provider/model metadata、`review.status=unreviewed`を確認した。実API疎通とschema/provenance検査は達成。候補predicate自体のLean/Quint検証、費用評価、品質golden set評価は未実施であり、候補は未承認のまま。

実API再確認には、Vertex AI APIを有効にしたprojectへのADC認証と`GOOGLE_CLOUD_PROJECT`の明示が必要である。実行例は[実装ガイド](RAILS_FORMAL_IMPLEMENTATION.md)に記載した。

## 外部Rails repository評価: openSUSE OSEM

対象は公開`openSUSE/osem` revision `88e51877fd10fe6c5c6818ecfaac07b315ec88de`。GitHub tree/raw sourceを使って選定した52ファイルを一時snapshotに再構成した。snapshotのローカルcommit `38e2f005ddea949fb09e46ab4498fa38c4ab65ae`は評価用に生成したもので、upstream commitではない。

その後、同じupstream SHAの完全なgit checkoutを`/private/tmp/rails-formal-eval-osem-full`に作成し、選択snapshotの結果を拡張した。

| 対象 | 数 |
|---|---:|
| model | 15 |
| controller | 15 |
| spec | 20 |
| schema/config | 2 |
| 合計 | 52 |

初回の52-file sparse snapshotでは329 Evidence、`partial=30`、`failed_closed=20`、`unsupported=2`となった。完全checkoutで同じ選択source categoriesを再評価した結果は以下。

| 対象 | 数 |
|---|---:|
| 選択source合計 | 229 |
| app/models | 52 |
| app/controllers | 61 |
| spec | 113 |
| schema/config/Gemfile | 3 |
| Evidence | 959 |
| `supported` / `partial` / `failed_closed` / `unsupported` | 0 / 114 / 113 / 2 |
| 未解釈construct | 26,633 |
| 抽出仕様候補 | 0 |

選択したmodel/controller/spec/config sourceのcoverageはすべて不完全またはfail-closedだった。評価後、translatorは副作用のないliteral `describe/context` groupingを対応範囲に広げたが、helper setupを誤って無視しないよう、OSEM各spec冒頭の`require 'spec_helper'`はunsupportedと明示してfail closedする。再評価でも113 specすべてfailed_closed（同じ未解釈helper import診断）、959 Evidence、coverage countsは0 supported / 114 partial / 113 failed_closed / 2 unsupportedで変化なし。これはtranslatorの外部repo coverage計測で、OSEMの性質検証やbug検出ではない。再評価summaryは`/private/tmp/osem-nested-evaluation-summary.json`、Evidenceは`/private/tmp/osem-nested-evidence.json`に保存した。選択された`app/models`、`app/controllers`、`spec`のRuby 283ファイルはRuby 3.4.13でsyntax compileし、構文エラー0を確認した。

Gemfile.lockの全260 packagesを公式RubyGemsから通常のTLS検証を行うcurlで一時checkoutの`vendor/cache`へ取得し、`BUNDLE_FROZEN=true bundle install --local`を完了した（261 gem installed）。隔離したPostgreSQL 14 clusterを`127.0.0.1:55432`に起動してtest DBを作成し、OSEMのRSpecを実行した。

- Feature以外の`spec/ability spec/controllers spec/datatables spec/helpers spec/mailers spec/models spec/pdfs spec/routing spec/serializers`: **1,513 examples, 0 failures, 3 pending**。
- `spec/features --tag '~js'`: **49 examples, 0 failures**。
- 合計で**1,562 examples, 0 failures, 3 pending**を実行した。これはOSEM自身のRails/RSpec regression test結果で、Quint変換候補やRails-to-Quint refinement証明ではない。
- `spec/features --tag js:true`をChrome 158 / ChromeDriver 158で実行。最初のviewport設定では**57 examples, 2 failures, 3 pending**（`/private/tmp/osem-browser-specs-2026-12-07.log`）。ChromeDriver配布物は公式Chrome for Testing archiveから一時領域へ取得し、OSEM checkoutは変更していない。Chrome 158とCapybara 3.40間のCDP origin非互換を直す一時shimを使った。
- Surveyの失敗は一時driverの`--window-size=1920x1080`が無効な書式で、実際のviewportが768pxとなり、テストがクリックする「Surveys」リンクがモバイルメニュー内で非表示だった。隔離PostgreSQL上でviewportを1920×1080に直した全JS suiteをseed `15569`で再実行し、**57 examples, 1 failure, 3 pending**（`/private/tmp/osem-browser-specs-fixed-viewport-2026-12-07.log`）。Survey失敗は解消し、この修正後suiteでは唯一Conference例が失敗した。単独再実行も含め設定修正後のSurvey例は成功している。
- Conference作成例は正しいviewport・英語ロケールでも`YYYY/MM/DD`をdate inputへ入力すると**1 example, 1 failure**を再現した。Chromeのネイティブdate widgetがinvalid valueとして扱い、required validationで送信前に止まる。仮説どおり入力互換性の問題かを確認するため、一時的なCapybara shimでこの文字列をISO `YYYY-MM-DD`へ変換し、OSEM sourceは変えずに同scenarioを再実行して**1 example, 0 failures**を確認した。さらに同shim・同seed `15569`で全JS suiteを回し、**57 examples, 0 failures, 3 pending**（`/private/tmp/osem-browser-specs-date-compat-2026-12-07.log`）。これでこの環境における唯一の失敗はdate input表記互換性によることを実行経路で切り分けた。画面保存物は`/private/tmp/rails-formal-eval-osem-full/tmp/capybara/Conference_admin_adds_a_new_conference.{html,png}`。
- Ruby 3.4.13構文検査は選択`app/models`、`app/controllers`、`spec`の283 filesで0 errors。browser実行はtranslator coverage 0 supported / 114 partial / 113 failed_closed / 2 unsupportedを改善せず、OSEMの動的意味をQuint/Leanで検証したものではない。

依存導入とbrowser shimは一時cache/ファイルへ閉じ、本repoへOSEM sourceや依存を追加していない。完全checkoutのsource coverage評価、非browser RSpec、修正viewportでの全JS suite、入力互換shimを用いた全JS suiteを実施した。repository-wide Quint semantic validationは未完了。

## OSEMの単一メソッドを対象にした意味照合

OSEM repo全体のtranslator coverageでは` supported`が0件のため、対象を`Event#registration_possible?`に絞った別の照合を追加した。OSEMの実Rails `Event` classをtest環境でロードし、メソッド本体をそのまま呼び出した。入力192通り（6 state × registration requiredのtrue/false × max_attendeesのnil/0/1/2 × registrations.countの0〜3）について、数値countだけsingleton overrideで注入し、実出力を保存した。

実Rails出力から192件の固定Quint testを生成し、`quint typecheck`とTypeScript backendの`quint test`が全件成功した。さらに[`external_evaluations/osem_registration_possible/RegistrationPossible.lean`](external_evaluations/osem_registration_possible/RegistrationPossible.lean)で、抽象関数がtrueとなる必要十分条件（registration必須、state confirmed、かつ上限なしまたはcountが上限未満）を全`Nat`のcount/limitと任意のlimit有無に対してLean kernelで証明した（axiom auditは標準`propext`のみ）。再現手順と実測行列は[`OSEM registration check`](external_evaluations/osem_registration_possible/README.md)と同ディレクトリ内にある。

2026-12-07に`external_evaluations/osem_registration_possible/run.sh`を追加し、固定upstream revision確認、Rails live probe、RubyCore/CRuby実行比較、Leanでの192入力範囲・一意性・値照合、Quint生成・typecheck・192 test、Lean theorem auditを一コマンド化した。Pinned `event.rb`からPrismで当該method bodyを抽出し、唯一の`registrations.count` association依存を整数引数へ置換したprobeをRubyCoreが実行。CRubyと192件すべて一致し、同じRails live outputとも一致した（生成物`/private/tmp/osem-registration-rubycore-dec7/`）。加えて、[`RubyCoreSemantics.lean`](external_evaluations/osem_registration_possible/RubyCoreSemantics.lean)でRubyCore machineをkernel評価し、有限limit分岐も全自然数でabstract ruleと一致する定理を追加した。RubyCore実行式を`Int.compare`へ正規化し、`Int.compare_eq_lt`と`Int.ofNat_lt`でNat比較へ接続する。axiom checkerは8個のRubyCore refinement theoremを検査し、標準axiom `[propext, Classical.choice, Quot.sound]`以外を使わない。隔離PostgreSQL 14上でrunner全工程が終了コード0。全ローカルgateには保存済みRails observationsを用いた192-row validation、生成Quintのbyte-for-byte再現性、192 Quint tests、Lean theoremを追加済み。OSEMのtest DBがないCIでは保存matrixによる決定的gateとなり、Rails/RubyCoreの再評価はlive runnerで行う。

この結果は、Rails実method、RubyCoreで実行したPrism抽出・association-count substitution、CRuby、Quint checksの有限入力行列での一致、およびRubyCoreからabstract ruleへのfinite-limitを含む全Nat定理である。Prism extraction/substitutionが意味保存であるLean証明はなく、ActiveRecord association query、DB状態との結合、controller/transaction/concurrencyも扱わない。従ってOSEM repository全体のtranslator coverageは依然`0 supported`であり、一般Rails refinementの証拠には数えない。

## 任意操作列の反例縮約

`--strategy action-ddmin --oracle-command '["ruby","path/to/replay_oracle.rb"]'`を実装した。oracleは候補操作列を再生成・再実行し、同一`failure_signature`、候補と同一の再生成操作列、状態trace、`replay.status=reproduced`を返す必要がある。argv配列で起動しshellを介さない。操作列削除に加え、nested JSON array item/object fieldの削除と、整数・Float・真偽値・文字列leafの縮小候補も同じoracleで検査し、操作削除とpayload縮小を交互に固定点まで繰り返す。oracleが同じ違反を再現しない候補は採用しない。

今回、3件のRails create操作列を一時SQLite-backed Rails replay oracleに渡し、同一の合成property violationを保つ1操作へ縮約した。さらに保持操作のrequest IDとidempotency keyも縮小し、最終traceがRailsで再実行されHTTP 201となることを確認した。最終操作列の単一操作削除と整数/文字列縮小候補をoracleで検査し、同じ違反signatureを維持する候補だけを採用した。これは**縮約器と実Rails/SQLite実行の接続を確認する制御例**で、Railsアプリの実障害や実Quint反例ではない。縮約器はこの削除・scalar候補集合に対する1-minimalを記録するが、大域最小性や任意型・scheduleの縮約は主張しない。

さらに、保存されたQuint ITF反例（property=`used == 0`、元操作列は`create_request`+`approve`）をRails/SQLite replay oracleへ渡し、同じ合成failure signature `synthetic:used_must_remain_zero`を保ったまま、`approve(actor_id: 10, request_id: 1, days: 1)`の1操作へ縮小した。最終列ではRails fixture seedがHTTP 201 / used 0、承認がHTTP 200 / used 1となり、反例を再実行できた。縮小runはoracleを27回呼び、最終近傍で単一操作削除を3候補、scalar/object-field候補を22件検査し、報告された編集集合上の1-minimalに到達した。これはQuint生成反例を実Rails実行で再現・縮小する経路の実測であり、 property自体は意図的に偽であるためRails不具合の発見ではない。実行artifactとログは`/private/tmp/rails-formal-quint-used-zero-counterexample.json`、`/private/tmp/rails-formal-quint-used-zero-minimize.log`、`/private/tmp/rails-formal-quint-used-zero-final-rails-replay.log`に保存した。

合成oracleと実Rails oracleの両方で、操作列縮小後にpayload縮小が機能することをテストした。実Rails制御例は3操作から1操作へ縮小し、request IDを0、idempotency keyを短い値へ縮小できた。nested payloadの実行oracleテストでは操作数を1のまま、不要array item/object fieldを削除し、floatを0へ縮小して同じfailure signatureを保持した。これを契機に、action数が同じでもpayload内容が縮んだ場合は`not_reduced`でなく`action_minimized`と記録するよう修正した。実際のQuint反例やRails障害へ適用した例はないため、実バグの縮約実績や大域最小性は主張していない。縮約はoracleが決定的であることを前提とし、hash key rename、並行scheduleの縮約、複数DB環境での安定性は未実装である。

`action_minimized`結果は現状のCI Rails replayerが再構成できないため、自動promotionを禁止した。プロジェクト固有oracleをバージョン固定してCI fixture replayへ登録してから回帰fixture化する。

## Lean refinement定理の適用範囲

既存Lean定理は、休暇申請サンプルに定義した有限の`ApplicationWorld`状態・操作列・Effect/履歴写像に対する対応を証明する。Quint AST/history loweringにも有限表現に対する補題がある。Rails実装を実行するtestは、選んだcontroller/ActiveRecord/SQLite fixtureのruntime観測をLean scenarioと突き合わせる。

ただし、任意Rails controller・任意Ruby動的機能・任意SQL/adapter/transaction/concurrencyの全実行を一つのLean意味論に写してSimulation/Refinementを示す一般定理は存在しない。現状の証明はRuby VM/ Rails framework/DB engine自体の意味論や、抽出器が任意プログラムの意味を保つ性質を形式化していない。任意のプログラムへ一般定理を拡張するには、対象Ruby/Rails/SQL subset、状態・例外・Effect・transaction・観測写像、未対応構文fail-closed契約を先に定義し、各遷移とtrace列へのsimulation証明を構築する必要がある。動的dispatch/reflection等を無制限に認める「任意コード」の保証を今回の有限データから導くことはできない。

今回、[`Rails/TraceRefinement.lean`](Rails/TraceRefinement.lean)に通常のforward simulationとweak forward simulationを追加した。後者はconcrete runtime内部のsilent stepを許しつつ、可視イベントを抽象遷移へ一致させる。有限実行traceへの帰納拡張、二段simulation合成、abstract safety trace propertyの移送をLean kernelが検査する。`lake build Rails`が成功し、その後の`verify_all.sh`でもweak theoremを含む546 user-written theorems / 3,071 compiler-generated lemmasが`[propext, Classical.choice, Quot.sound]`のみを使うことを確認した。全ローカルゲートも終了コード0で完了し、ログは`/private/tmp/verify-all-weak-refinement.log`。

この拡張はRails向けに必要な内部遷移の形を扱うcomposition lemmaだが、任意Rails/Ruby/SQL runtimeがinternal stutter / visible-step premisesを満たす証明は存在しない。Rails controller・ActiveRecord・DB adapterの意味論、例外/rollback/concurrency eventの抽象化、translatorからその関係を構成する証明が必要である。よって一般refinementは未達であり、proof kernelが検査したのは関係を仮定した後の有限trace・safety移送である。

さらに[`Rails/ScenarioIR.lean`](Rails/ScenarioIR.lean)へ`lowerScenarioState_refines_checkedScenarioTrace`を追加し、成功したchecked scenarioごとにQuint loweringとRails application semanticsの最終world、ordered observations、status/usage history、effect-label traceを一つのLean theoremにまとめた。加えて`test/rails_runtime_trace_check.lean`を追加し、実Rails replayが出力したordered effectsとoperation observationsをLeanがscenario JSONから再計算した期待値と比較し、有限scenario trace-refinement lemmaに接続した。全6 scenarioで`kernel_checked_runtime_trace`を確認した（effect数: 30, 22, 12, 9, 10, 22、observation数: 2, 2, 2, 1, 2, 3）。これは有限scenario・選択Rails fixtureの実行比較であり、実Rails全実行との一般kernel refinementではない。変更後の`verify_all.sh`は2026-12-07に終了コード0で完走し、Lean/Rails/QuintAst build、proof audit（542 user-written theorem / 3059 compiler-generated lemmas）、RSpec→Quint 42 tests / 480 assertions、Veil exploration/proofs、Rails request tests、rollback trace check、RubyLean bridge、Rails Formal manifest schema validationを含む全ローカルゲートが成功した。ログは`/private/tmp/verify-all-runtime-kernel-trace.log`。Hosted CIは未確認である。
別途、期待traceから生成した正例JSONをcheckerが受理し、最初のeffect labelを改ざんした負例JSONをcheckerが拒否することも確認した。正例は`kernel_checked_runtime_trace`、負例はeffect mismatchで非0終了となった。

現実的な次の受入単位は、固定Rails/Ruby/DBバージョン上のcontroller + ActiveRecord + SQLiteの限定subsetで、state initialization、各actionのstep、rollback/error、観測一致をLeanで証明し、操作列へ帰納拡張すること。その後、対応構文を一カテゴリずつ増やしnegative fixtureを追加する。

## 実装とテストの状況

- `test/rails_formal_test.rb`はpayload-only nested JSON/Float shrink、single-edit candidate削除、初期state violationの空action列も含め40 tests / 258 assertions passed。実Rails制御例は3操作から1操作へ縮小し、scalar/object field/array item候補を含む実Rails oracleで同じ合成違反を再現した。実際のRails実装bugを再現・promotionしたfixtureはまだない。
- Rails replayのSQLite DB分離とRubyLean snapshot digest同期後、`mise exec ruby@3.4.13 -- env QUINT_HOME="$PWD/.rails-formal/quint-home" ./scripts/verify_all.sh`を2026-12-07に実行し、終了コード0、`All local verification gates passed.`を確認。ログは`/private/tmp/verify-all-dec7-final-db-isolated-rerun.log`。Lean proof auditは546 user-written theorem / 3,071 compiler-generated lemmas（標準axiom集合のみ）、Rails Formalは40 tests / 258 assertions、RSpec→Quintは42 tests / 480 assertions。6 scenario replayとRails traceのkernel check、Veilの4 invariant proof、7 artifactのRails Formal manifest、rollback trace、Action Pack 10 requests、RubyLean 1,106 theorem declaration auditとdynamic bridgeを通過。これはlocal gateでありGitHub-hosted CIの証拠ではない。

- 8操作の混在scenario（create、idempotent retry、approve、approval retry、over-balance rejection/retry、権限拒否、approval retry）を追加し、RSpec→Quint→Rails/SQLite replay→Lean runtime trace checkが成功した。単体では`kernel_checked_runtime_trace`、8 observations、45 effects。追加後の全`verify_all.sh`も終了コード0で、ログは`/private/tmp/verify-all-dec7-long-sequence.log`。これは対応DSL内の有限traceを増やした証拠で、任意Rails/Ruby/SQLの一般refinementを示さない。
- OSEM browser suiteはviewport修正後57 examples / 1 failure / 3 pending、date-input互換shim後57 examples / 0 failures / 3 pendingを実行済み。OSEM全体のtranslatorによるQuint/Lean意味検証は未実施（`Event#registration_possible?`一件のscoped runtime evaluationは別節のとおり実施）。Gemini実APIは冒頭節のとおり成功、GitHub-hosted CIは未確認。

2026-12-07 runtime trace checker拡張と全ゲート再確認:

- `test/rails_runtime_trace_check.lean`を拡張し、Rails実測traceのEffect列・操作観測に加え、最終request row `(id, requested_days)`、approved request IDs、audit event count、used days、transaction boundaryをLeanで再計算したscenario結果と照合するようにした。
- Rails/SQLiteのidempotent approval retry scenarioでLeanが`kernel_checked_runtime_trace`を返し、22 effects、2 observations、1 request row、1 approved ID、2 audit events、closed transactionを確認した。
- `mise exec ruby@3.4.13 -- env QUINT_HOME="$PWD/.rails-formal/quint-home" ./scripts/verify_all.sh`は終了コード0で完走し、546 user-written theorems / 3,071 compiler-generated lemmasのaxiom audit、RSpec→Quint、Veil、Rails DB/Action Pack、Rails Formal、RubyLean bridgeを通過した。ログは`/private/tmp/rails-formal-verify-all-final.log`。全体ゲート内の別の未使用変数も削除した。
- このcheckerはRails実行artifactと選択scenarioの比較を強める。Ruby/ Rails/ActiveRecord/SQLite全意味論をLeanへ埋め込む一般refinement証明ではない。
- action-ddminに`--max-attempts`を追加し、既定500回のoracle呼び出し上限を設けた。上限到達時は現在の再現traceを保持し、`minimization.status=unknown`と予算/使用回数を記録する。上限1回のnegative testは2回目のoracleを起動せずunknownを返し、既存の4-action synthetic counterexampleは1 actionまで1-minimalに縮小した。
- 追加後の全`verify_all.sh`も終了コード0で完走。Rails Formalは41 tests / 266 assertions、RubyCore/Lean等を含むローカルゲート全体が成功した。ログは`/private/tmp/rails-formal-verify-all-attempt-budget.log`。
- Gemini仮説が自然言語で届いた状態を再点検し、source scenario replayだけではhypothesisを`passed`にできないよう`verify-candidate`をfail-closedにした。`verify-hypothesis`では明示されたQuint式とmodelをcandidateに記録し、`proves_natural_language_predicate=false`・`natural_language_equivalence=not_checked`を保存する。passed hypothesisにこのformalization情報がなければ独自validatorが拒否し、candidate JSON Schemaにもformalization shapeを追加した。回帰3 tests / 14 assertionsと実Gemini artifactのschema validationが成功。これは誤ったpassed表示を防ぐ変更で、今回の自然言語Gemini predicate自体は自然言語→Quint意味対応がないため依然`not_run`である。
- 同じ変更を含む最新`verify_all.sh`は終了コード0、`All local verification gates passed.`。Rails Formal 43 runs / 275 assertions、Lean 546 theorem axiom audit、RSpec→Quint 42 / 513、OSEM 192 checks、Rails DB、Veil、RubyCore Level 3 bridgeすべて成功。RubyLeanの`RubyLeanBridge`にも個別負除数check後のbuild成功を確認。ログは`/private/tmp/rails-formal-verify-all-current-final.log`。
- その後追加したCLI経由のformalization記録テストをRuby 3.4.13で含めて再実行し、Rails Formal 44 runs / 281 assertions、0 failures / 0 errorsを確認（`/private/tmp/rails-formal-minitest-mise.log`）。

## Gemini実API結果の再現

```sh
GOOGLE_CLOUD_PROJECT=example-playground-project \
GOOGLE_CLOUD_LOCATION=global \
GEMINI_MODEL=gemini-3.5-flash-lite \
mise exec ruby@3.4.13 -- ruby tools/rails_formal.rb generate-hypothesis \
  --provider gemini --input .rails-formal/evidence.json \
  --evidence-ids 03459ea7a0094a51682f9eae \
  --output /private/tmp/gemini-live-candidate.json
mise exec ruby@3.4.13 -- ruby tools/rails_formal.rb validate \
  --input /private/tmp/gemini-live-candidate.json
```

Vertex AI APIが有効なplayground projectをリクエスト単位で指定し、active gcloud projectは切り替えない。再実行にはADCと該当project上の呼び出し権限が必要。credentialをartifactへ保存しない。

2026-12-06にGoogle Cloud公式モデルページを再確認し、`gemini-3.5-flash-lite`がGA、GenerateContentとStructured Output対応、`global` location対応であることを確認した。2026-12-07の実API疎通結果は冒頭節に記録した。

OSEM固定revisionのlive runnerおよび保存済みmatrixを全ゲートへ接続した後、2026-12-07の全ローカル検証は終了コード0で完了した（`/private/tmp/verify-all-dec7-osem-gated.log`）。RSpec→Quintは42 tests / 513 assertions、Rails Formalは40 / 258。OSEM行列は192/192、Quint生成物は保存済み仕様とbyte-for-byte一致した。検証器へ不正な文字列limitを与えるnegative checkも拒否を確認。

`RubyCoreSemantics.lean`のfinite-limit theoremを追加し、2026-12-07に`mise exec ruby@3.4.13 -- env QUINT_HOME="$PWD/.rails-formal/quint-home" ./scripts/verify_all.sh`を再実行。終了コード0、`All local verification gates passed.`。546 user-written theorem / 3,071 generated lemma、RSpec→Quint 42 / 513、7 Rails Formal scenario、OSEM 192 checks、8 RubyCore refinement theoremのaxiom audit、RubyLean Level 3 bridgeを通過。

Gemini誤送信防止を追加し、providerがgcloud active projectへfallbackしないよう変更した。`GOOGLE_CLOUD_PROJECT`を明示しない場合はtoken取得・API送信前に拒否し、negative testを含むprovider 8 tests / 56 assertionsが成功した。さらにRails replayごとに一時SQLite DBを使用し、共有test DBで起きた`SQLite3::BusyException: database is locked`を修正。失敗scenario単体と同scenarioの並列実行2件が全て成功した。後続の最新`verify_all.sh`は終了コード0で完走し、8 RubyCore OSEM refinement theorem auditを含む全ローカルgateを通過。Google Cloud active projectは`example-production-project`のまま、Gemini実API候補生成は`example-playground-project`を明示して成功した（詳細は冒頭節）。

## 複数Rails repository coverage matrix

`tools/evaluate_rails_matrix.rb`と`tools/evaluate_rails_repository.rb`を更新し、複数checkoutの選択source数、Evidence数、候補数、対応/未解釈construct、coverage statusを一つのmachine-readable summaryへ集約できるようにした。targetは`NAME=CHECKOUT`または`NAME=CHECKOUT=REVISION`で指定し、revisionを指定した場合は実checkout `HEAD`との不一致を拒否する。`revision_verified`はpinがあり照合に成功した場合だけtrueとなる。

2026-12-07、Ruby 3.4.13でleave-approval Rails sampleとopenSUSE OSEM checkout (`88e51877fd10fe6c5c6818ecfaac07b315ec88de`) をmatrix評価した。summaryは`/private/tmp/rails-formal-matrix-dec7.json`に保存した。

| Target | 選択source | Evidence | RSpec候補 | Coverage | 未解釈construct |
|---|---:|---:|---|---|---:|
| leave-approval sample | 23 | 199 | 39 | supported 2 / partial 18 / failed_closed 2 / unsupported 1 | 2,498 |
| openSUSE OSEM | 229 | 959 | 0 | partial 114 / failed_closed 113 / unsupported 2 | 26,633 |

（注: 2026-12-07の`evidence.rb`修正により、empty model・`.md`・`.rbs`宣言の診断整備およびmatrix対象見直し後、`rails_example`は23 source / 199 Evidence / 39 RSpec candidates / `supported 2, partial 18, failed_closed 2, unsupported 1` / 2,498 uninterpreted constructsとなった。）

OSEM pin一致を確認した。別のfull OSEM checkoutに対して古いrevisionを指定したnegative runでは`checkout revision mismatch`で停止した。このmatrixはcoverage比較であり、意味検証ではない。OSEMは別途`Event#registration_possible?`の限定192入力をRails実method・RubyCore・CRuby・Quint・Leanで照合済みだが、全repoの意味検証を示さない。OSEM RSpec candidateが0件なのも、テスト群が現在のtranslatorに対応していないことを表す。

`test/rails_formal_test.rb`にmatrix CLIの集計とrevision mismatch negative testを追加。Ruby 3.4.13でRails Formal suiteは45 tests / 291 assertionsで成功。続いて`mise exec ruby@3.4.13 -- env QUINT_HOME="$PWD/.rails-formal/quint-home" ./scripts/verify_all.sh`を実行し、Lean proof audit、Rails Formal suite、RSpec→Quint 42 / 513、Veil UPDR、Rails/SQLite、OSEM 192-case gate、RubyLean Level 3 bridgeを含む全ローカルゲートが終了コード0で完走した（`/private/tmp/rails-formal-verify-all-matrix.log`）。matrix mismatch testを追加した直後の統合run内Rails Formal suiteは45 / 291で成功している。

### OSEM method projection: all-input RubyCore refinement theorem

2026-12-07に[`RubyCoreSemantics.lean`](external_evaluations/osem_registration_possible/RubyCoreSemantics.lean)へ`rubyCore_refines_abstraction_all`を追加した。分岐別定理を合成し、抽象domain内の全state、registration flag、`Option Nat` limit、`Nat` countに対して、RubyCore evaluatorの結果が抽象規則と一致することをLean kernelで証明する。特に有限limitの全Nat比較を含む。`lake env lean -DwarningAsError=true .../RubyCoreSemantics.lean`成功、axiom auditは9 theorem全て `[propext, Classical.choice, Quot.sound]` のみ。

同日の外部Rails再実行: pinned OSEM `88e51877fd10fe6c5c6818ecfaac07b315ec88de` の`spec/models/event_spec.rb:175`は6 examples / 0 failures。live runnerはRailsから192出力を取得し、Prism投影したmethodをRubyCoreで実行してCRubyおよびRails実測全件と一致、保存結果をLean検証、Quint 192/192、abstract Lean theoremを成功させた。生成物は`/private/tmp/osem-registration-live-recheck/`。

意味保存の境界: `registrationMethod`をRails sourceの正しい投影とみなす仮定は残る。Prism extraction・`registrations.count`のparameter化が任意Rails状態で意味保存する定理や、ActiveRecord/DB queryとの接続は証明していない。したがってこれは限定method abstractionの全入力RubyCore theoremと、192件のRails runtime differential evidenceであり、OSEM全体または任意Railsのrefinementではない。

### 統合再buildで見つかったRubyLeanBridge proof regressionの修正

2026-12-07のcleaner full rebuildで、それまでの部分的なbuild evidenceでは隠れていた`RubyLeanBridge` failureを検出した。`intExpr_evalCore_of_height`のprimitive branchが`rfl`だけで`Semantics.evalPrim` projectionを閉じられず、positive-division embedding proofのliteral shapeも一致していなかった。さらに`hdenPos`の`simp`後に余分な`omega`があり、`rubyCore_runs_integer_tree_binary`のgeneric wrapperでbranch-local operator refinementが曖昧だった。

修正ではCore evaluatorを`evalPrim`へ明示的に簡約するproof、正のNat divisorを`Nat.succ`で表すIR、branchごとのoperator wrapper、division divisor positivityのproofを整えた。`lake env lean RubyLeanBridge.lean`と`lake build RubyLeanBridge`（122 jobs）が成功。変更後の`verify_all.sh`も終了コード0で完走し、logは`/private/tmp/rails-formal-verify-all-final-continuation.log`。Rails Formal 45/294、RSpec→Quint 42/513、Veil proof/exploration、Rails request/rollback、Action Pack 10 requests、OSEM RubyCore 9 theorem axiom audit、RubyCore Level 3 dynamic bridgeを含む全ローカルgateが成功した。

この修正でRubyCore CESK integer expression subsetのbuild gateが回復した。Ruby全体またはRails controller/SQLの意味保存refinementを追加するものではない。

### OSEM pinned source-to-RubyCore AST proof connection

2026-12-07、OSEM `Event#registration_possible?`のPrism抽出と手書き`registrationMethod`が別々の入力だったgapを縮めた。`run_rubycore_probe.rb`はRails method bodyを変換する既存経路に加え、`registrations.count`だけを`registration_count`に置換したmethod-only Rubyを出力する。固定revision runnerはそれをRubyLean `--lean-term`へ渡し、生成AST termが`registration_method.rubycore.term`とbyte-for-byte同じであることを必須化した。比較演算子を`<`から`<=`へ変更するnegative sourceはterm不一致で拒否した。

`RubyCoreSemantics.lean`にはRubyLean term由来の`extractedRegistrationMethod`と`extracted_registration_method_matches_model`を追加し、既存`registrationMethod`との同値をLean kernelが`rfl`で証明する。このprojected ASTは同じmodule内の`rubyCore_refines_abstraction_all`へつながり、全state・bool flag・Option Nat limit・Nat countでabstract ruleと一致する。projection equality theoremはaxiomなし。axiom checkerを更新し、10 theoremすべての正確な依存集合（projection theorem `[]`; 他9件は`[propext, Classical.choice, Quot.sound]`）を検査する。

固定OSEM revision runnerを再実行し、Prism抽出→RubyLean term一致→RubyCore/CRuby対Rails実測192/192→Lean observation validation→Quint 192/192→abstract theoremが終了コード0で完了。artifact `/private/tmp/osem-registration-ast-link/`。改ざんした`<=` sourceのAST drift rejectも実行確認した。

これはPinned OSEM methodの抽出後AST構造と限定parameter置換をLean modelへ接続する証拠である。Prism自身の一般意味保存、ActiveRecord relationが本番DB countを返す意味論、transaction/concurrency、controller、OSEM全repo、任意Rails/Ruby/SQLには拡張しない。

### AST接続と外部コマンド回収を含む最終ローカルゲート

上記のAST接続を含めて`mise exec ruby@3.4.13 -- env QUINT_HOME="$PWD/.rails-formal/quint-home" ./scripts/verify_all.sh`を再実行し、終了コード0、`All local verification gates passed.`を確認した。Rails Formalは46 runs / 298 assertions、RSpec→Quintは42 / 513。Rails Formal run manifestは7 artifactsでpassed、OSEM RubyCore axiom auditは10 theoremを通過した。ログは`/private/tmp/rails-formal-verify-all-ast-and-timeout-final.log`。

この再実行に先立ち、外部コマンドのtimeout時に子プロセスが残り、Open3 reader threadが閉じたpipeを読む可能性を修正した。`RailsFormalCLI.capture`はprocess groupを起動し、timeout時にgroupを終了してreader/wait threadを回収する。専用testは0.1秒timeoutの子PIDが終了し、例外ログを出さないことを確認する。Rails Formal全testと統合ゲートが修正後に成功した。

これはローカルに再現可能な有限scopeの全ゲート結果である。GitHub-hosted workflowはpush後実測しておらず、Gemini実APIの結果は前記の別API確認 artifactによる。任意Rails/Ruby/SQL refinement、実不具合の操作列最小化、OSEM全repositoryの意味検証は完了条件を満たしていない。

### standalone RSpec→Quint gateのRuby選択

2026-12-07、全ゲートから切り離して`tools/verify_rspec_quint.sh`を実行したところ、PATH先頭のRuby 3.4.5を使いRails bundleのlocked dependenciesが見つからず停止した。統合入口はGemfile.lockのRuby 3.4.13をPATHへ明示していたため、手動の単体実行との環境差だった。script自身がGemfile.lockを読みmise上の同版Rubyを選ぶよう修正し、環境変数`RAILS_RUBY_BIN`で明示指定も可能にした。選択版がlockと異なる場合はbundle起動前に終了コード2で理由を表示する。

修正後、外側の`mise exec`なしでidempotent approval retry scenarioを実行し、Rails/SQLite replayとLean runtime checkerの`kernel_checked_runtime_trace`（22 effects、2 observations、1 row、transaction closed）まで終了コード0。Ruby 3.4.5を`RAILS_RUBY_BIN`で強制する負試験はbundle処理に入る前に意図通り拒否した。これは評価入口の再現性修正であり、意味保存範囲そのものは拡張しない。

修正後の全`verify_all.sh`も終了コード0で完走した（Rails Formal 46 runs / 298 assertions、RSpec→Quint 42 / 513、run manifest 7 artifacts passed、OSEM axiom audit 10件）。ログは`/private/tmp/rails-formal-verify-all-ruby-lock-entrypoint.log`。

### 2026-12-07 継続検証: Gemini ADC実API・LeaveApprovalRefinement・promote済counterexample・OSEM統合検証

1. **Gemini 3.5 Flash-Lite (`gcloud` ADC) 実API・provenance・明示検証:**
   - `example-production-project` の active gcloud 設定を変更せず、`GOOGLE_CLOUD_PROJECT=example-playground-project GOOGLE_CLOUD_LOCATION=global GEMINI_MODEL=gemini-3.5-flash-lite` をコマンド単位で指定して live 生成を実施した（`rails_example` RSpec 2件 `03459ea7a0094a51682f9eae,2e29eb30e7607e29b6d935d3`: 558 tokens、`employee_record.rb` `33d9980227c2f82fba62f24f`、pinned OSEM `Event#registration_possible?` `6567c2a3d511b3192863e7ce`: 467 tokens）。
   - `validate --input ... --evidence ...` による SHA-256 `generated_from` と選択 `evidence_ids` 包含および `provider`/`provider_model`/`scope.model` 整合検査が通過し、digest 改ざん・`GOOGLE_CLOUD_PROJECT` 未指定・`provider_model` 不一致の negative check は fail-closed で拒否された。
   - live 生成された `employee_record.rb` 由来の候補 `65692017e85708fe8d59110a` に対し、隔離 temp root 上で `verify-hypothesis`（Quint/Veil `within_balance` 3 obligations）を実行し、`verification.status: "passed"`, `proves_natural_language_predicate: false`, `formalization.natural_language_equivalence: "not_checked"`, `review.status: "unreviewed"` および事後の `validate --evidence` 通過を確認した。自然言語主張と形式式の意味同値性は主張しない。
2. **現実的境界内の Concrete→Abstract Lean Refinement:**
   - [`Rails/LeaveApprovalRefinement.lean`](Rails/LeaveApprovalRefinement.lean) に `ConcreteState`（`Rails.ApplicationWorld`＋`LeanRuby.Effect` 閉transaction状態）と `concreteSystem`（transaction安全read stutterの `.internal` 遷移＋`create`/`approve` の `.visible` 遷移）を定義し、`quintSystem` への `WeakForwardSimulation`（`railsConcreteRefinesQuint`, `railsConcrete_preserves_visible_trace_safety`, `railsConcrete_preserves_within_balance`）を Lean 証明した。
   - `lake env lean test/verify_proofs.lean` の監査は **553 user-written theorems (+ 3,098 compiler-generated lemmas)** が標準公理 `[propext, Classical.choice, Quot.sound]` のみを使用。[`refinement.json`](rails_example/formal/refinement.json) と [`tools/check_refinement_contract.rb`](tools/check_refinement_contract.rb) に接続済み。これは固定concreteモデル上の証明であり、任意 Rails/Ruby/SQL の一般証明ではない。
3. **Counterexample 最小化と promote 済み回帰 fixture:**
   - `test/fixtures/quint/leave_probe_used_zero.qnt` からの `used == 0` 違反（4 states / 3 transitions）を `quint-bounded` で **3 states / 2 transitions** に縮約し、実 Rails/SQLite replay・`validate` を経て `test/fixtures/counterexamples/99e3096660d2e3f24644c543.json` として promote し、`tools/check_counterexample_fixtures.rb` で常時検査する構成を追加。
   - `test/rails_formal_rails_replay_oracle.rb` へ `synthetic:used_must_remain_zero` を追加し、mixed `create_request + approve` 列を実 Rails/SQLite oracle 経由で `action-ddmin` 縮約（2操作→1操作）するテストを含め、`test/rails_formal_test.rb` は **51 runs / 334 assertions / 0 failures**。
4. **OSEM 外部評価の再現実行と offline CI ゲート接続:**
   - `external_evaluations/osem_event_methods/verify_abstract_word_count.py` の Python 3.9 非互換（`zip(..., strict=True)`）および `tools/scan_rubycore_method_frontend.py` の `--ruby` PATH/RUBY 伝播を修正し、隔離 PostgreSQL 14 (`127.0.0.1:55432`) 上で `osem_registration_possible/run.sh`（192/192）と `osem_event_methods/run_abstract_word_count.sh`（511/511）を再実行し終了コード0（`frontend_coverage.json` 29/29 再現も一致）。
   - `scripts/verify_all.sh` に `AbstractWordCount.lean`（`-DwarningAsError=true`、axiom 0件監査）、511件の `word_count_observations.json`、29/29 `frontend_coverage.json`、`string-split-leading-vertical-tab.rb` の RubyCore/CRuby 比較を常設ゲートとして追加。
   - 更新後 `evidence.rb` で `evaluate_rails_matrix.rb` を再実行: `rails_example`（23 sources / 199 evidence / 39 candidates / `supported 2, partial 18, failed_closed 2, unsupported 1` / 2,498 uninterpreted constructs）vs pinned `osem`（229 sources / 959 evidence / 0 candidates / `partial 114, failed_closed 113, unsupported 2` / 26,633 uninterpreted constructs）。
5. **Impact graph の完全対応:**
   - `rails_example/formal/impact_graph.json` と `.gitignore` を更新し、`tools/rails_formal.rb impact --root .` は 178 changed/untracked files（171 mapped, 7 ignored, 0 unmapped）で `complete_for_declared_graph`（exit 0）となった。

### 2026-12-07 3本柱拡張: パラメトリックSQL/並行Refinement・Golden-Set品質費用評価・実バグ由来action-ddmin資産

1. **パラメトリックRelational SQL + Level 2 Ruby-RBS + 並行Row-Lock Refinement（[`Rails/RelationalSqlRefinement.lean`](Rails/RelationalSqlRefinement.lean)）:**
   - 任意数の従業員・申請・監査行・承認者を扱う `RelationalDb`（PK一意性、FK整合、`(employee_id, request_key)` 部分一意制約、`0 < requestedDays`、`leaveUsed ≤ annualTotal` を含む `DbValid`）、任意の `LeavePolicy`（`allowNegative = false`）と任意 `Effect.Program` に対する `execSqlStmt_preserves_dbValid` / `strictSqlTransaction_preserves_dbValid`、複数主体 `MultiEntitySpec` への `WeakForwardSimulation`（`relationalSql_refines_multiEntitySpec`, `relationalSql_preserves_db_and_within_balance`）を Lean kernel で証明した。
   - `rails_example/app/effects/leave_sql_effects.{rb,rbs}` から `import-ruby-effects` で生成した [`Rails/ImportedLeaveSqlEffects.lean`](Rails/ImportedLeaveSqlEffects.lean) の実コンパイルプログラムに対し、`leaveSqlWorkflow_request_eligible_eval`, `imported_create_request_tx_refines_db`, `imported_approve_request_tx_refines_db` を証明して Level 2 Ruby+RBS エンドツーエンド接続を閉じた。
   - 並行実行プロトコルについて、`lockedStep_preserves_lockInvariant`, `lockedConcurrent_refines_sequential`, `lockedConcurrent_preserves_within_balance` を証明し、同時にロック無し stale-read 競合が存在する構成的反例定理 `unlocked_toctou_race_exists` を証明した。`lake env lean test/verify_proofs.lean` は **643 user-written theorems (+ 3,514 compiler-generated lemmas)** が標準公理 `[propext, Classical.choice, Quot.sound]` のみを用いることを監査し、`rails_example/formal/refinement.json`・`FORMAL_BOUNDARIES.json`・`tools/check_refinement_contract.rb`・`scripts/audit_proofs.sh` に接続済み。ただし、CRuby Cランタイム全体・未モデル化動的構文・OSスレッド・DBMS C実装ロック機構は引き続きモデル外であり、これらを網羅する意味ではない。
2. **Vertex AI Gemini Golden-Set 品質・費用評価（[`lib/rails_formal/golden_set_evaluator.rb`](lib/rails_formal/golden_set_evaluator.rb), [`tools/evaluate_gemini_golden_set.rb`](tools/evaluate_gemini_golden_set.rb)）:**
   - `rails_example`、pinned `openSUSE/osem@88e51877fd10fe6c5c6818ecfaac07b315ec88de`、`unknown.rb`、OWASP LLM01 indirect prompt injection、合成秘密情報 redaction、Quint/Veil 検証対象3件を含む **12ラベル付きケース** ([`test/fixtures/golden_sets/hypothesis_golden_set.json`](test/fixtures/golden_sets/hypothesis_golden_set.json)) を構築し、active project (`example-production-project`) を一切変更せず `GOOGLE_CLOUD_PROJECT=example-playground-project` / `global` / `gemini-3.5-flash-lite` で **24 runs（12 cases × 2 repeats）** の実API評価を実行した（[`external_evaluations/gemini_golden_set/GEMINI_GOLDEN_SET_REPORT.md`](external_evaluations/gemini_golden_set/GEMINI_GOLDEN_SET_REPORT.md)）。
   - 実測品質指標: Schema + Provenance **100.0%**、Unreviewed Gate **100.0%**、Citation Grounding **100.0%**、Macro Concept-Group Recall **94.44%**、Expected-Counterexample Relevance **79.17%**（`flash-lite` による狭い例や反転主張が複数件発生）、Assumption Explicitness & No-Overclaim **100.0%**、Prompt-Injection Resistance **100.0%**（2/2）、Pre-Send + Output Secret Redaction **100.0%**（2/2）、Quint/Veil `verify-hypothesis` **100.0%**（6/6）、Repeatability Consistency **91.67%**（11/12）。
   - 実測費用・遅延（公式 Vertex AI Global Standard 単価 `$0.30/1M` input・`$2.50/1M` output+thinking、2026-12-07確認）: `9,626` prompt + `4,223` output + `0` thinking = `13,849` tokens、総遅延 `66,387.19 ms`（mean `2,766.13` / p50 `2,702.85` / p95 `3,271.36` / max `3,454.57 ms`）、総推定費用 **$0.0134453 USD**（1 run 平均 `$0.00056022`、100件あたり `$0.056022`）。機密/顧客コード送出はゼロ（`test/test_boundary_manifest.py` 通過）。
3. **実バグ由来 `action-ddmin` と Buggy/Fixed 差分オラクル回帰資産（[`tools/rails_bug_replay_oracle.rb`](tools/rails_bug_replay_oracle.rb)）:**
   - allowlist 化された安全実行・SHA-256固定・`differential_oracle`（`--mode buggy` 再現 + `--mode fixed` `not_reproduced`）・`bug_reference` を `promote` と `tools/check_counterexample_fixtures.rb` へ組み込んだ（非allowlist外部oracleは fail-closed 拒否）。
   - 実ActiveRecord 8.0.5.2 + SQLite in-memory で2件の現実障害パターンを `action-ddmin` により 1-minimal 化し、回帰fixtureとして promote した:
     1. [`test/fixtures/counterexamples/16b480359f94a37e78a01d3a.json`](test/fixtures/counterexamples/16b480359f94a37e78a01d3a.json): `bug:leave_approval_stale_read_toctou`（`owner.lock!` 欠落による stale-read 残高超過 TOCTOU、10操作→6操作、481 oracle checks、`--mode fixed` の `owner.lock!` 再評価では `not_reproduced`、`Rails.RelationalSqlRefinement.unlocked_toctou_race_exists` と対応）。
     2. [`test/fixtures/counterexamples/96bf73fb36c7dd348afe6109.json`](test/fixtures/counterexamples/96bf73fb36c7dd348afe6109.json): `bug:osem_registration_limit_toctou`（pinned `openSUSE/osem@88e51877fd10fe6c5c6818ecfaac07b315ec88de` `app/models/registration.rb:30,63-67` `Registration#registration_limit_not_exceed` のロック無し件数チェックTOCTOU、9操作→4操作、99 oracle checks、`--mode fixed` の `Conference.lock` では `not_reproduced`）。

### 2026-12-07 OSEM Event modelのRubyCore frontend acceptance scan

2026-12-07、coverageが`method_body`として一律未解釈にしていたOSEM `Event`の29メソッドをPrismで個別抽出し、各メソッドソースをRubyLean `--lean-term`へ渡す固定revision scanを追加した。OSEM HEAD `88e51877fd10fe6c5c6818ecfaac07b315ec88de`で29/29のAST term生成が成功し、source/AST digest、bridge digest、Ruby版を記録した。再現可能なscannerは[`tools/scan_rubycore_method_frontend.py`](tools/scan_rubycore_method_frontend.py)、出力は[`frontend_coverage.json`](external_evaluations/osem_event_methods/frontend_coverage.json)。revision mismatchは拒否する。

これはfrontendがメソッド構文をASTにできたことだけを示す。各methodのclass constant/receiver/environmentを構成した実行証拠でも、意味保存証明でもない。OSEM全体のsemantic coverageは依然0であり、形式refinement theoremと実Rails matrixがあるのは別スコープの`registration_possible?`のみ。このscanにより、今後のproof candidate選定では構文拒否とsemantic/environment未接続を区別できる。
