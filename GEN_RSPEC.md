# Rails アプリの RSpec から一般化候補を検証する

対象は #290〜#298（GEN-01.W1〜GEN-09.W1）。Ruby 3.4、Prism、リポジトリ指定の Lean と Lake を使う。実行時の比較テストには Rails 8、RSpec、SQLite も必要になる。

## まず対象範囲を確認する

    ruby tools/spec_workflow.rb prove-rspec --app path/to/app --out tmp/inventory --json

アプリのルート、spec ディレクトリ、単一ファイルを指定できる。静的走査ではアプリを起動しない。候補なしでは証明がないため終了コードは 1。report.json の inventory、groups、issues から例、型、除外理由を確認できる。レポートは元のソース断片を含み得るのでローカルで管理する。

## 候補を与える

    ruby tools/spec_workflow.rb prove-rspec --app path/to/app --candidates rules.json --out tmp/proofs

たとえば Pair.sum(7, 2) の期待値が 9 なら、次の rules.json で加算という仮説を検査できる。キーには対象名または groups の id を指定する。型や前提が異なるグループには id を使う。

~~~json
{
  "Pair.sum": {
    "pre": {"op":"const","value":true},
    "body": {"op":"add","args":[{"op":"var","name":"x0"},{"op":"var","name":"x1"}]}
  }
}
~~~

単一引数は x、複数引数は位置順に x0、x1、… とする。入力と結果は Int または Bool。演算は add、sub、mul、div、eq、lt、le、and、or、not。div の分母はゼロ以外の整数定数とする。AI の出力は型を検査し、Ruby や Lean のコードとして直接実行しない。

公開可能なデータに限り、--candidates rules.json を --provider opencode、--provider openai または --provider gemini に置き換えて外部推論を選択できる。送信する例の名前と ID は別名に変換する。入出力の値はそのまま送る。評価用の例は推論対象のディレクトリから分離する。既定では外部推論を行わない。

## 保存した DeepSeek の提案を再検査する

    ruby tools/spec_workflow.rb prove-rspec --spec test/fixtures/gen03/fee_spec.rb --candidates test/fixtures/gen03/deepseek_fee.json --out tmp/fee
    lake env lean tmp/fee/deepseek-fee.lean

--spec は直接記述された単一引数の例と個別候補を詳しく検査する経路。--app は複数のファイルや引数を扱い、リテラルの let、単純な subject、described_class、is_expected、一部の共有例や等値マッチャーを正規化する。原文の生バイトの SHA-256、正規化後の SHA-256、変換記録と元の行を確認できる。出力には毎回新しいディレクトリを使い、現在の report.json に対応する証明だけを参照する。

## 証明の読み方

- applicable は例の入力が候補の前提を満たすことを示す。
- generalization_sound は候補を満たす任意の関数が、形式化した元の期待値をすべて満たすことを示す。
- candidate_exists は候補を満たす関数の存在を示す。strict_separation は元の期待値を満たして候補を満たさない関数の存在を示す。これで例の単なる列挙と区別できる。
- たとえば 100、200、500 だけでは、10 で割った商の切り上げと切り捨てを区別できない。101 を実装に入力すれば 11 と 10 に分かれる。証明が成立しても業務仕様の選択は別途必要になる。

--app は全グループで証明が成立し検出された問題がなければ proved で終了コード 0、一部のみなら partial、証明なしなら unverified でともに 1、入力不正なら 2 を返す。--spec の formal_status が verified でも業務上の仕様は underspecified になり得る。

Ruby 全体の意味保存、正規化の正しさ、実装と候補の全入力での一致は未証明。動的に生成される全例の列挙も保証しない。DB 全体の状態遷移、任意のフックやモックの効果、独自マッチャー、複雑な FactoryBot の意味論は証明の対象外。個別に検出できた問題は issues と inventory を参照する。実行時の観測だけで証明済みにはしない。

## 動的な例を実行して DeepSeek に候補を求める

    ruby tools/spec_workflow.rb prove-rspec --app test/fixtures/gen09/w1/rails_app --runtime --provider opencode --out tmp/live
    ruby tools/spec_workflow.rb prove-rspec --app test/fixtures/gen09/w1/rails_app --runtime --candidates tmp/live/candidates.json --out tmp/replay

--runtime は指定したアプリの RSpec を子プロセスで実行する。信頼できるテストと隔離したテスト用 DB を使うこと。RAILS_ENV と RACK_ENV は test に設定する。ファイル操作やネットワークなど、アプリの副作用は発生し得る。実行時間の上限は 300 秒。Gemfile があれば Bundler を使う。Ruby、RSpec、Prism とアプリの依存を用意する。

RSpec が実際に実行した例を列挙し、Ruby の TracePoint でクラスメソッドの引数を得る。let やループで値を渡す例、別ファイルの shared_examples も扱える。式は再実行しない。eq の期待値、肯定・否定、実測値を区別し、失敗例や pending は証明済み件数に含めない。呼び出しが曖昧な場合は除外する。実行対象がフィルタされた場合、対象外の例は実測に含まれない。runtime_observations_only が示す範囲は観測できた期待値に限る。実行時に計算した期待値の独立性は保証しない。

--provider opencode は認証済みの OpenCode CLI で opencode-go/deepseek-v4.1-flash を呼ぶ。例の ID と対象名を別名にし、入力値と期待値、制約を渡す。実測値を正解として送信しない。公開できる値に限って使う。--app では型検査に失敗した候補や期待値に反する候補の再提案を含めて最大 3 回まで問い合わせ、attempts に結果を残す。候補の再利用には candidates.json を指定する。再利用時も観測と証明は再実行する。モデルの出力には揺れがある。

## 副作用と例外を静的に扱う

--runtime を付けずに --app で走査すると、単純なブロックの期待値を観測対象別に分ける。静的解析と実測は別々に実行する。

- change(Model, :count).by(n) は件数の差を返す関数として扱う。
- change(Model, :count).from(a).to(b) は直前の値 a を入力に加え、直後の値 b を結果とする。
- raise_error(ArgumentError) は指定の例外を送出するかどうかを表す述語として扱う。

これらは RSpec の期待値を記述したモデルである。実データベース全体や例外処理全体の証明にはならない。report.json の target、observable、semantics で観測対象と形式化の内容を確認できる。

## 比較と未対応 Matcher を扱う計画

1. GEN-01.W1 で静的な比較式、実行時の比較式、コレクションなどの観測値を並列に抽出する。
2. GEN-03.W1 と GEN-05.W1 で比較の向き、境界、否定を保ち、AI に渡す制約と Lean の命題を生成する。
3. GEN-08.W1 と GEN-09.W1 で各経路を統合し、実際の RSpec、負例、Lean の型検査、オフライン再現を確認する。

### 比較と範囲

整数の >、>=、<、<=、be_between の inclusive と exclusive、be_positive、be_negative、be_zero に対応する。例えば not_to be_between(0, 6).exclusive は ¬ (0 < f x ∧ f x < 6) になる。期待値の境界を関数の出力と取り違えない。等値と比較を同じ対象の同じ型のグループに含められる。静的解析は位置の対応が一意な単純な期待式に限る。

### 実行時に扱う値とコレクション

--runtime では、組み込み Matcher の次の形を扱う。対応する引数の型は限定される。RSpec の内部表現を解釈できない場合は未対応になる。

| 期待式 | 形式化する対象 |
| --- | --- |
| eq の整数・真偽値 | 関数の結果 |
| eq の文字列・シンボル・nil | 指定値と等しいか |
| eql の整数・真偽値、be(true)、be(false) | 型と値を考慮した判定 |
| be_nil、be_truthy、be_falsey、be_empty | nil、真偽、空であるかの判定 |
| include の単一の単純値 | 配列の要素、Hash のキー、文字列の部分一致 |
| contain_exactly、match_array | 単純な値の集合を重複回数も含めて照合 |
| start_with、end_with | 文字列の先頭・末尾の一致 |

例えば include(2) と include(3) は別の述語で、証明からリストの全要素や順序は導けない。元のコレクションを AI に渡さず、指定した述語に対する肯定・否定を渡す。判定に使う文字列などはローカルの対象名やレポートに残る。入力値そのものが機密なら外部推論を使わない。

### プロジェクト固有の期待式


--runtime で RSpec が読み込む spec/support などに純粋な変換を登録できる。通常の RSpec 実行にも使う場合は次のようにガードする。独自クラス Cardinality は expected 個の要素があるかを判定する Matcher を想定する。

~~~ruby
if defined?(RailsFormal::GenMatcherAdapter)
  RailsFormal::GenMatcherAdapter.register(Cardinality, name: "size",
    expected: ->(matcher) { matcher.expected },
    project: ->(list) { list.size })

  RailsFormal::GenMatcherAdapter.inputs(Wallet, :enough?, name: "balance_amount") do |wallet, args|
    [wallet.balance, args.fetch(:amount)]
  end
end
~~~

Wallet#enough? の呼び出し直前に残高と金額を取り出す。クラスメソッドの場合は singleton: true を指定する。登録キーは受信側のクラスとメソッドで、project の返り値は整数または真偽値、inputs はその非空配列とする。RSpec の成功可否を期待値に使わない。登録したコード自体は実行されるため、副作用や DB への追加アクセスを起こさないようにする。

登録した変換が本来の Matcher や Ruby の意味に一致することは未証明。別の状態を同じ入力に写すと区別できない。グループは観測対象ごとに分け、名前に @ と #custom を使って区別する。証明範囲はその変換後の関数に限る。未登録の独自 Matcher や候補の入力を復元できない例は issues を確認する。

## ブロック、メッセージ、ジョブへの拡張

### 実装計画と処理の順序

1. GEN-01.W1 で整数述語、状態変化とジョブ、モックとスパイをそれぞれ独立に解析する。実行条件と元のファイルに結び付けられない箇所は除外する。
2. GEN-03.W1 と GEN-05.W1 で各条件の型を確認し、同じ制約を推論用の入力と Lean の期待式に渡す。
3. GEN-08.W1 と GEN-09.W1 で RSpec、SQLite、Active Job のテストアダプター、Lean を使い、肯定・否定・期待値の改変・保存済み候補の再現を検査する。

### 対応範囲

| 期待式 | モデルに残る条件 |
| --- | --- |
| satisfy { \|v\| v.even? && v > 10 } | 出力 v に対する整数述語。比較、加減乗算、論理演算、偶奇、正負、ゼロ、between? を扱う。自由変数や副作用を含む式は対象外 |
| change { Model.count }.by_at_least(2) | 件数の増分が 2 以上。by、by_at_most、from と to、修飾なしの変化判定にも対応 |
| expect(Sink).to receive(:deliver).with(3).twice | 直後の単一操作について指定したメッセージの回数が 2 回 |
| allow、単一操作、have_received の順のスパイ | 同じ受信先・メッセージの回数。with の引数はリテラルに限る |
| have_enqueued_job(NoticeJob).with(42) | テストアダプターへの投入がちょうど 1 回。否定形は 0 回。once、twice、exactly、at_least、at_most の基本形を扱う |

件数や例外のモデルは、期待式が課す条件を保存する。たとえば「2 以上」という判定に成功しても、2 を実測値として記録しない。実行時は成功した例で入力を一意に追跡できた場合のみ採用する。候補のグループ ID には期待式 ID の一覧を含める。異なる対象に保存済みの候補を使いたい場合は、対象名で規則を指定して再検査する。

メッセージ回数の証明から呼び出し順序、モックの戻り値、実物の外部サービスの挙動は導けない。ジョブの実行完了、並行処理の順序、DB 全体の状態、FactoryBot のコールバック、抽出した式と Ruby 全体の意味保存も未証明。

### FactoryBot と SQLite の再現例

Ruby 3.4、Rails 8、sqlite3、RSpec、factory_bot 6.7.0 を使用した。Active Job の回帰テストには rspec-rails も必要。アプリのモデルが持つ状態を入力として登録する例は test/fixtures/gen_extended/factory/setup.rb にある。

    ruby tools/spec_workflow.rb prove-rspec --app test/fixtures/gen_extended/factory --runtime --candidates test/fixtures/gen_extended/factory/candidates.json --out tmp/factory

この例では trait 付きの注文を SQLite に作成する。インスタンスメソッドの入力へ注文数量と使用済み数量を渡す。別の操作では DB の行数増加を検証する。AI に新しい候補を求める場合は --candidates とその引数を --provider opencode に置き換える。

## 回帰テスト




    lake build Rails.RSpecMatcherSemantics Rails.TestSubsumption
    ruby -Itest -e 'Dir[%q{test/gen*test.rb}].grep(%r{/gen(?:0[1-9]|_)}).sort.each { |f| require_relative f }'

GEN-09 は Rails 8 の手数料、認可、入力検証を実行する。学習例と評価例を分け、期待値の改変、例の削除、過学習、矛盾、未対応マッチャー、古い証明の再利用を検査する。


### 複数の副作用と順序を扱う手順

GEN-01.W1 で複合条件と順序付きのメッセージを別々に解析し、実行時に呼び出し元と照合する。
続いて GEN-03.W1 で観測対象ごとに候補を作り、GEN-05.W1 で各候補から元の制約が導けるかを調べる。
GEN-09.W1 では、書き込みの欠落と呼び出しの逆転を実際の RSpec で検査する。

```ruby
expect { perform_enqueued_jobs { Submit.run(2) } }
  .to change { Receipt.count }.by(2).and change { Entry.count }.by(2)
```

* 肯定の `.and` と `&` は全要素が解釈できる場合に分解する。実行時に対象を再実行しない。
  片方が未知の場合や `.or` は、片方だけを根拠に採用しない。
* 引数なしの `perform_enqueued_jobs` 内に直接書いた単一の呼び出しは、ラッパーのない呼び出しと区別する。
  ここで確認するのはブロックの前後に RSpec が検査した変化で、全ジョブの正常完了や非同期処理の保証は含まない。
* 異なる `expect(K).to receive(:event).ordered` が2個以上続き、末尾に対象の呼び出しが1個ある場合は、
  先頭から各位置までの順序条件を Bool として記録する。引数条件と回数も区別する。
  同じ条件を繰り返す場合は各回に順序指定が必要。別の条件には順序なしの回数制約を併記できる。
* Lean の証明は観測対象ごとに独立している。複数の候補が同じ実装で同時に成立することや、
  例のない入力での振る舞いは確認できない。

再現用のアプリは `test/fixtures/gen_extended/compound` にある。

    ruby -Itest test/gen_compound_test.rb
    ruby tools/spec_workflow.rb prove-rspec --app test/fixtures/gen_extended/compound --runtime --provider opencode --out tmp/compound

### 整数の複合条件、ブロックの選言、独自マッチャー

実装と検証の依存関係は次のとおり。

1. GEN-01.W1 で Prism による静的解析、RSpec オブジェクトの実行時解析、モックの回数と順序の記録を並行して実装する。
2. GEN-03.W1 で検査済みの式を候補生成に渡す。GEN-05.W1 で各候補の存在、元の制約への含意、逆向きの含意が成立しないことを Lean で確認する。
3. GEN-08.W1 と GEN-09.W1 で候補を再利用し、元の RSpec、静的解析、実行時観測を照合する。未知の枝と失敗例を証明の根拠から除く。

```ruby
expect(Scale.call(-2)).to be_even & (be_negative | eq(0))
expect(Scale.call(2)).to (be > 3).and(be_between(2, 6).exclusive)
expect { Booking.reserve(1) }.to change { Booking.count }.by(1).or change { Booking.count }.by(2)
```

整数出力は変数 y として扱う。比較、整数の等値、範囲、正負、ゼロ、偶奇を
`.and`、`.or`、`&`、`|` で組み合わせ、括弧と入れ子を保つ。
RSpec が受理しない複合式全体の `not_to` は対象外。
実行時には `define_negated_matcher` で定義した対応する整数条件を否定として扱う。

ブロックに選言が含まれる場合は条件式全体を1つの Bool として記録する。
上例で増分が1か2のどちらだったかは主張しない。どちらか一方でも解釈できないときは全体を除外する。
メッセージ列は単一の操作に結び付ける。`.twice.ordered`、同じメッセージの複数回の
`.ordered`、別の順序なし期待値の併記を扱う。順序付きの不定回数は対象外。

独自の RSpec DSL マッチャーを整数条件に対応付けるには、テスト用のヘルパーで次のように登録する。

```ruby
RSpec::Matchers.define :in_band do |lo, hi|
  match { |actual| actual.between?(lo, hi) }
end
if defined?(RailsFormal::GenMatcherAdapter)
  RailsFormal::GenMatcherAdapter.register_predicate(:in_band) do |lo, hi|
    RailsFormal::GenLogical.relation("between_inclusive", lo, hi)
  end
end
```

登録関数はマッチャーの整数・真偽値の引数だけを受け取る。アプリ側で信頼できる純粋な変換を登録する。
関数が返す式の型と観測値との整合性を検査する。独自のチェーンや暗黙の状態に依存するマッチャーには使わない。
登録式と実装のすべての入力に対する同値性は未証明。

    ruby -Itest test/gen_logical_test.rb
    ruby tools/spec_workflow.rb prove-rspec --app test/fixtures/gen_extended/logical --runtime --provider opencode --out tmp/logical
    ruby tools/spec_workflow.rb prove-rspec --app test/fixtures/gen_extended/logical --runtime --candidates tmp/logical/candidates.json --out tmp/logical-replay


## Ruby 実装と複数候補を同時に検証する

`--runtime --semantics` は信頼できるテストアプリで使う。RSpec とアプリのコードが実行される。
このモードを指定しない場合、従来の制約検証を行う。入力が外部送信可能な公開例に限り
`--provider opencode` を指定できる。メソッドの命令列は候補生成のリクエストから除外する。

    ruby tools/spec_workflow.rb prove-rspec --app test/fixtures/gen_extended/semantics --runtime --semantics --provider opencode --also test/fixtures/gen_extended/semantics/also.json --out tmp/semantics
    ruby tools/spec_workflow.rb prove-rspec --app test/fixtures/gen_extended/semantics --runtime --semantics --candidates tmp/semantics/candidates.json --also test/fixtures/gen_extended/semantics/also.json --out tmp/replay
    lake env lean tmp/semantics/joint.lean

### 計画と依存関係

1. GEN-01.W1 で独自マッチャーの抽出と動的ディスパッチの観測を並行して行う。
   前者は制約、後者は実行したメソッドの入力と命令列を供給する。
2. GEN-04.W1 で整数のスタック機械と、2つの独立したタスクの実行規則を定義する。
   並行して GEN-03.W1 で各観測対象の候補を生成する。
3. GEN-05.W1 と GEN-06.W1 で個別の含意と存在を証明する。GEN-08.W1 で
   命令列に対応する実装を固定し、全候補の連言に共通の証人を構成する。
4. GEN-09.W1 で実 RSpec、命令列の改変、観測値の改変、過学習、共有状態の負例を検査する。

### 1. 独自マッチャーの自動抽出

```ruby
RSpec::Matchers.define :inside_band do |lo, hi|
  match { |value| value >= lo && value <= hi }
end
```

実際に選ばれたマッチャーの `matches?` の元のブロックについて、CRuby のファイル名と
開始・終了位置を Prism の構文木と照合する。ファイル直下の定義で、単一の `match` ブロック、
通常の仮引数、整数の期待引数、対応する純粋な整数式に限る。実測値に対応する変数を y とし、
残りの変数には期待引数を代入する。明示登録された変換がある場合は登録を優先する。
外部関数、状態参照、独自チェーンなどを推測で補完しない。

### 2. 動的メソッド

`define_singleton_method` がループ内で生成された場合も、呼び出された名前と
`TracePoint` のメソッド所有者・ソース位置を照合し、実行時に取得した
`RubyVM::InstructionSequence` を解析する。リテラルのシンボルを渡す
`public_send(:name, n)` にも対応する。対象は整数1引数のクラス・モジュールメソッド。
命令列のダイジェスト、ソースファイルの SHA-256、正規化した命令列と復元式を証拠に残す。
未実行の分岐や生成可能なすべての名前を網羅する保証はない。

### 3. 非同期・並行処理

```ruby
def self.total(n)
  left = Thread.new { n + 1 }
  right = Thread.new { n - 1 }
  left.value + right.value
end
```

2つの独立した整数式を並行に計算し、両方の値を取得して加算する形を扱う。
`GenRuby.Finishes` は任意の1命令ごとに実行する側を選ぶ。各タスクのスタックは独立し、
どちらも同じ不変の整数入力を参照する。`join_exists` は完了する実行の存在、
`all_interleavings` は完了したすべての実行の結果の一致を保証する。
スケジューラの公平性、全実行の停止、共有メモリ、例外、実キューの配送保証は対象外。

### 4. 同時成立

`--also FILE` はターゲット名またはグループ ID をキーにした追加候補の JSON で、繰り返し指定できる。
同じ対象に対して各候補が要求する関数は1つに固定する。異なる対象にはそれぞれの
正規化命令列を満たす関数を与える。`joint_realization` が候補と元の制約の連言を証明する。
共通の DB 状態や複数メソッド間の時系列不変条件は含まない。
入力 0 と 2 だけでは x+x と x*x を区別できないが、実装が x+x の場合に両方を課すと
同時証明は成立しない。個別の証明が通っても `joint.status` は `unknown` となる。

### 5. 意味保存と信頼境界

`Rails/GenRuby.lean` の `stack_preservation` と `bytecode_correct` が、任意の整数入力に対する
正規化スタック機械と算術モデルの対応を証明する。命令列の線形変換と式の復元は別に行い、
生成した `bindingN` で命令列の一致を検査する。`runtime_agrees_N_K` は観測した入力ごとに
実際の戻り値と機械の出力を照合する。加減乗算・整数定数・引数読み出し以外の一般の命令は扱わない。

信頼境界には CRuby の命令取得と正規化、RSpec と Prism の対応付け、組み込みの整数演算・
Thread が再定義されないことが含まれる。CRuby 全体の意味保存、Ruby ソースと実行バイナリの
一致、アプリの業務要件は未証明。したがって `joint.scope` は
`normalized_cruby_integer_bytecode` に限定し、`implementation_equivalence` と
`runtime_binding_proof` は `unknown` のままにする。結果は必ず当該実行の `report.json` で確認する。


## 動的コード、並行処理、DB、配送の監査

次のコマンドは既存の一般化証明に追加する監査である。通常のソース調査ではアプリを起動しない。
`--runtime` は信頼できるアプリの RSpec を実行する。隔離環境ではない。

    ruby tools/spec_workflow.rb audit-rspec --app test/fixtures/gen_extended/audit --runtime --model test/fixtures/gen_extended/audit/model.json --out tmp/audit
    lake env lean tmp/audit/translation0.lean
    lake env lean tmp/audit/schedule.lean

この例では未解決のメソッドと動的な eval があるので監査の終了コードは 1 になる。
各証明の状態は当該実行の audit.json を参照する。0 は指定した検査の完了、1 は未解決箇所・
反例・テスト失敗等、2 は入力や起動のエラーを表す。プログラム全体の保証は whole_program に示す。

### 依存関係と作業計画

1. GEN-01.W1 で Prism による全ファイルの走査、TracePoint の観測、明示的な並行モデルの探索を分ける。
2. GEN-04.W1 で Prism の整数式と、独立にコンパイルした命令列の分岐先とオペランド順序を照合する。
   この作業と並行して配送履歴とコミット履歴の保存則を Lean で証明する。
3. GEN-05.W1 でメソッドごとの変換証明と到達グラフの証明を生成する。GEN-09.W1 で実スレッド、
   SQLite、Active Job、改変した証明を使い、成功・反例・判定不能を区別する。
4. 今後の作業は、未対応命令ごとの操作的意味論の追加、例外・ヒープ・呼び出し規約を含む検証、
   実 DB とスケジューラからモデルへの対応証明。これらを完了するまで whole_program と
   model_correspondence は unknown とする。

### 実行したマッチャーと eval

* 任意の処理を含む Ruby の matches? と does_not_match? の戻りを観測する。RSpec DSL の
  整数・真偽値の actual と例 ID を関連付ける。テスト結果と戻り値を分け、有限の観測から
  未観測入力への正しさを推論しない。副作用を起こすマッチャーを再実行しない。
* 未実行のメソッドも対象に eval、class_eval、module_eval、instance_eval を調査する。
  文字列リテラルは深さ8まで別のソースとして構文解析とコンパイルを行う。実際の束縛環境での
  意味は未証明。動的な引数は unknown とする。同じ文列のローカル変数、文字列連結、整数・文字列の補間、
  条件分岐から候補を最大16通り、ファイル単位で最大64件まで探索する。各候補は64 KiB以下に限る。
  候補が証明可能でも、その文字列が選択されるかは未証明。実行時の script_compiled では文字列のハッシュと
  命令数を記録し、プロジェクト内から生成した1 MB以下のコードについて実際の命令列と照合する。
  外部のコード、実行されなかった動的文字列、例外による途中終了は網羅できない。
* .rb ファイルの探索では vendor、tmp、node_modules、log、coverage とルート外を除く。
  監査にはパス、メソッド名、整数等が含まれる。SQL 本文と eval の原文は記録しない。
  実行時イベントは最大1万件で打ち切り、欠損を報告する。

### CRuby の命令と変換検証

RubyVM::INSTRUCTION_NAMES は当該実行環境の命令一覧。counts はコンパイル結果の命令数で、
実行回数を意味しない。binary_roundtrip は自分でコンパイルした命令列をバイナリにして再読込し、
構造が一致するかを検査する。外部からのバイナリは読み込まない。
translation_subset は条件付きで扱える命令名であり、任意の組み合わせを受け入れるわけではない。

対象は1個以上の必須整数引数を取るメソッド。整数定数、引数、加減乗算、符号反転、絶対値、
正の整数リテラルによる除算と剰余、整数比較、偶奇と整数定数範囲の判定を扱う。
条件式は if / elsif / else、unless、三項演算子、短絡評価、整数キーの case に対応し、
整数、真偽値、ASCII シンボルを区別する。case は分岐表と === を使う代替経路の両方を照合する。
第2引数以降も Lean の定理で全称量化し、ローカル変数のスロット順を照合する。
GenBranch.preserves が両分岐の意味保存を証明し、translationN が
具体的な命令列と式を照合する。組み込み演算の再定義がなく、Prism と YARV の読み取りと正規化が
正しいことを信頼する。CRuby のコンパイラ自体の正しさ、全命令や全 Ruby コードの証明は含まない。

### 並行モデルの入力と保証

JSON の threads は各スレッドの命令配列、memory と db は名前から整数への初期値、
jobs は配送完了を要求する ID の一覧。invariants は DB の列名一覧と合計期待値の組で、
初期状態と各操作後のコミット済み状態を検査する。final には終了時の memory と db の期待値を指定する。

| 命令 | 動作 |
|---|---|
| lock / unlock | 名前付き排他ロックの取得・解放 |
| read / inc / write | 共有値をローカルレジスタに読み、指定量を加算し、書き戻す。古い読み取りを検出 |
| add | 共有値への不可分な加算 |
| begin / db_add / enqueue / commit / rollback | 直列化したトランザクション。更新と outbox を同時に公開、または破棄 |
| attempt / once | 指定したジョブに対する配送。once は適用済み効果を重複排除 |

配送結果は ok（反映して確認）、retry（未反映）、crash（反映後に確認を失う）、drop（消失）から選ぶ。
JSON が列挙したすべての選択肢と実行順を幅優先で調べる。既定の上限は5000状態で、
超過時は unknown。違反時は最短の操作列を返す。256状態以下の完了した探索に対して Lean で
グラフの閉包、各状態の不変条件、残り命令数の減少、終了時の配送・最終状態を検査する。
Ruby が全遷移を正しく列挙したことは信頼境界に含む。実アプリと JSON モデルの一致は未証明。

GenDelivery.at_most_once と exactly_once_after_ack は重複排除する受信者の有限履歴を対象とする。
確認がいつか到達することは仮定できない。GenLedger.committed_consistency は残高不足のない
非負の送金、一意なイベント ID、直列化された履歴について残高合計・非負性・重複排除を証明する。
Active Job と Active Record の通知は実行証拠であり、外部キューや分散 DB の無条件の保証ではない。

### GEN-01/04/05.W1 独自マッチャーのブロック変換

`audit-rspec` は `RSpec::Matchers.define(:near) { |e, d| match { |x| (x-e).abs <= d } }` のような直接定義を検出する。
`methods` 内の `kind: matcher_block` では、実引数を先頭に、外側の必須引数を宣言順に並べた `parameters` を記録する。
Prism の変数名と深さ、YARV のローカルスロットと外側のフレーム（getlocal_WC_1）を個別に正規化する。
Lean の translationN は各引数を任意の整数としたときの正規化済みブロック本体の変換を検証する。
Ruby の組み込み演算が標準の意味を持つこと、正規化処理の正しさは仮定している。
RSpec が実際に選択する定義や再定義、引数の束縛は証明範囲外であり、dispatch は unknown のまま残る。
複数の match、引数名の重複、既定引数、未対応の本体は未解決件数に含める。

### GEN-01/04/05.W1 未実行の動的コードと制御フロー

`if`、`elsif`、`unless`、`case` の各分岐で代入されたローカル変数を経路ごとに記録する。
例えば一方で名前と係数が `one, 1`、もう一方で `two, 2` になる場合、分岐の合流後もこの組を保持する。
分岐式の戻り値も候補にできる。分岐の到達可能性や、別々の条件式間の相関は証明しない。
保持する経路は最大16件、各経路のローカル変数は最大64件。上限超過、未代入経路、未知の呼び出しによって情報を失うことがある。
候補のメソッド本体に対して translationN が成立しても、元の動的呼び出しの判定は unknown のままにする。

### GEN-09.W1 Active Job の開始列と有限モデルの照合

`audit-rspec --runtime --model model.json` で、モデルの各ジョブを異なるクラス名に対応付ける。

```json
{"jobs":["receipt"],"job_classes":{"receipt":"PostJob"},"threads":[[["enqueue","receipt"]],[["once","receipt",["ok"]]]]}
```

`schedule.projection` は perform_start.active_job を含む各 RSpec 例で、観測した開始列と同じ順序・回数で試行する終端経路を探索する。
同じ ID の再試行は個別に数える。既に ACK 済みのジョブに対するモデル上の空操作は数えない。
経路があれば compatible、該当経路がなければ mismatch、記録の欠落や同一クラスの複数 ID、例に帰属できないイベント、256件を超える開始通知は unknown とする。
通知のない例は比較対象外。全例に開始通知がない場合も unknown とする。
Lean の observedPathN、observedEdgeN_M、observedStartsN は生成したグラフの到達可能性、経路上のラベル、ラベル列と観測列の一致を検証する。
ラベルの生成、通知の完全性、クラス対応は仮定に含む。処理成功、永続化、ACK、外部配送の保証やアプリ全体との対応は未証明。

### GEN-09.W1 Active Record のトランザクションとジョブの照合

`db_operations` はモデルの各 DB キーに SQL 操作とテーブル名の一意な組を割り当てる。

```json
{"db":{"a":0,"b":0},"db_operations":{"a":["INSERT","credits"],"b":["INSERT","debits"]},"threads":[[["begin"],["db_add","a",1],["db_add","b",1],["commit"]]]}
```

`--runtime` で観測した開始、書き込み、commit または rollback を同じ例・スレッド・接続・トランザクションで対応付ける。
SQL 本文とバインド値は保存せず、単純な INSERT、UPDATE、DELETE のテーブル名は SHA-256 で照合する。
`job_classes` も指定すると、ジョブ開始と DB 操作の両方を同じ終端経路で照合する。
`schedule.projection.alphabet` の添字が Lean に渡す番号になる。
一致した場合、observedPathN、observedEdgeN_M、observedStartsN が生成グラフ上の経路と操作列を検証する。
mismatch の場合、モデル単体の certificate が proved でも実行との照合は失敗する。
異なる接続で重なるトランザクション、モデルにないセーブポイント、接続の不一致、未識別の書き込み、記録欠落は unknown とする。
これは通知で識別した操作の順序と境界の照合であり、更新行数、列値、トリガー、SQL の完全な解析、db_add の増減量や実 DB の永続性は未証明。

### GEN-09.W1 セーブポイント

モデルに `["savepoint"]` を含めると、同じ例、スレッド、接続の入れ子を検査する。
`["release"]` は内側の変更を外側に残し、`["rollback_to"]` はその階層の開始時の DB と未配送ジョブを復元して階層を閉じる。
この操作は Active Record の requires_new ブロック終了を表す。SQL の ROLLBACK TO 単独の意味とは異なる。
外側の commit で初めてジョブを公開する。各階層は直近のものから順に閉じる。

SQL の SAVEPOINT と RELEASE または ROLLBACK TO の名前をハッシュで照合し、Active Record の開始・終了通知にも対応付ける。
単純な非引用の識別子を扱う。対応する通知の欠落、未知の名前、異なる接続、外側のトランザクションを再開する方式は unknown とする。
Lean の GenLedger.savepoint_preserves は任意の整形式の入れ子をスタック命令に変換したとき、後続処理と既存のスタックを含めて結果が一致することを示す。
GenLedger.rollback_after_release は内側を解放した後でも外側の取り消しでイベントを含む元の状態に戻ることを示す。
この定理は抽象モデルについて成立する。SQL 通知の抽出処理や実 DB の実装との意味保存は未証明。

### GEN-01/04/05.W1 ローカル変数の代入

`audit-rspec` は必須整数引数を持つ直線的なメソッドで、ローカル変数の代入・再代入、+=、-=、*=、2変数の多重代入、最後の整数式を扱う。
Prism の変数名と宣言順を確認し、CRuby の getlocal_WC_0 と setlocal_WC_0 のオペランドを独立にスロットへ変換する。
`a,b=b,a` では両方の右辺を更新前の環境で評価し、swap と2回の書き込みに対応させる。
未初期化変数の読み出し、途中の任意の呼び出し、未対応の制御フロー、128文を超える本体はこの経路では証明しない。

GenLocals.emit_correct と GenLocals.preserves は任意の初期環境で正規化済みプログラムの返り値と最終環境が一致することを示す。
各 translationN は観測した正規化命令列と lower の出力が一致することも確認する。
整数演算の標準動作、Prism と CRuby の取り出し・正規化の正しさは仮定に含む。

### GEN-01/04/05.W1 条件分岐と合流後のローカル変数

整数比較を条件とする `x = a > b ? a-b : b-a`、if、unless を扱う。
分岐内でそれぞれ1回代入する場合、両側が同じ変数を初期化するか、代入先がいずれも初期化済みであることを確認する。
比較と branchunless を1命令に正規化し、ラベル位置から前方への移動量を計算する。比較と分岐の間をジャンプ先にできない。
GenLocals.skip_correct は指定した命令列を飛ばしたときの実行結果を、emit_append は後続命令との連結を扱う。
GenLocals.preserves は分岐の合流後も返り値と最終環境の一致を保証する。
後方ジャンプ、ループ、分岐内の任意の副作用、多段の分岐式はこの変換の対象外。

### GEN-01/04/05.W1 整数カウンターの while と until

整数式を返す直前の単一ループを扱う。例は `a=0; while n>0; a+=n; n-=1; end; a`。
条件は整数変数と定数または固定した変数の大小比較とし、本体の末尾で正の幅だけ停止条件に近づける。
初期化、条件の両辺、本体、返り値を別々に変換し、条件判定へのジャンプ、本体への後方ジャンプ、分岐方向を確認する。
putnil はループの結果が直後の pop で捨てられる命令列に限って扱う。一般の nil の意味は対象外。

GenLoop.preserves は任意の実行回数上限で正規化後の結果が一致することを示す。
各 decreasesN は上限を固定せず、条件が真なら境界までの距離が減ることを示す。
GenLoop.terminates と GenLoop.total により、各 translationN は任意の初期環境について有限回で終了し、返り値と最終環境が一致することを示す。
CRuby の命令列からループを取り出す処理、整数演算の組み込み実装、実行時の資源制限は証明範囲外。
任意の後方ジャンプ、break、ネストしたループは未対応。

### GEN-01/04/05.W1 入力や反復に応じて変化する更新幅

`step=k.abs+1; i=0; while i<n; step+=1; i+=step; end; i` のように反復ごとに幅が変わる場合も扱う。
GenLoop.Progress は初期化による不変条件の成立、ループ本体による保存、境界までの距離の減少を要求する。
生成する不変条件は、ループ条件が真のときに更新幅の式が正であること。終了後には正である必要がない。
更新前に幅が書き換わる場合も、反復の前後で距離が実際に縮むことを別に証明する。
GenLoop.totalInvariant により、証明した範囲では入力に追加条件を課さず停止性と正規化済み命令列との結果の一致を導く。
可変幅ごとに独立した証明ファイルを生成する。生の引数を幅にして0や負数を排除できない場合は unknown とする。

### GEN-01/04/05.W1 途中計算のある独自マッチャー

`match { |x| delta=x-target; magnitude=delta.abs; magnitude <= limit }` のようなブロックを扱う。
入力、外側の必須引数、内側のローカル変数の順に環境を構成し、Prism の参照深度と CRuby の2つのフレームのスロットを照合する。
同じ変換は整数計算の後に比較結果を返す通常のメソッドにも適用する。
GenLocals.boolean_result と生成した booleanResultN は、終端の比較を真なら1、偽なら0と符号化したモデルで同じ真偽値が得られることを示す。
この符号化は終端の比較に限る。Ruby の整数0を偽とみなす規則ではない。
外側の変数の変更、任意の呼び出し、RSpec の実行時の定義選択は未証明。

### GEN-01/04/05.W1 実行時に選ばれたマッチャーの照合

`audit-rspec --runtime` は RSpec のラッパーとユーザー定義の返り値を分けて記録する。
`matcher_body` の binding が observed になるには、相対パス、ファイルの生バイトの SHA-256、定義名、メソッド種別、ブロックの開始・終了位置、命令列のダイジェストが静的解析の1件と一致する必要がある。
通常の not_to では matches? 本体の値を使う。独自の match_when_negated は does_not_match? に対応する別の定理として扱う。
観測例を最大256件まで照合し、実引数と期待値が整数（各256ビット以内、期待値は最大32個）で、真偽値が返った場合に instancesN.lean で observedMatcherI_J を検査する。
instance_check が proved でも、その入力におけるモデルと観測値の一致に限る。動的ディスパッチ全体の正しさや異なる実行で同じ定義が選ばれることは未証明。
RSpec 内部の保持形式、実行記録の完全性、命令列の取り出しを信頼する。照合できない観測例は unknown とし、CLI は終了コード1を返す。

### GEN-01/04/05.W1 UTF-8 文字列の長さと空判定

`match { |v| v.length == n }` のような直接比較、size、bytesize、empty? に対応する。
先頭引数は有効な UTF-8 の String、比較対象は整数定数か別の必須整数引数とする。
length と size は Unicode コードポイント数、bytesize はバイト数であり、書記素クラスタ数は扱わない。
GenText.string_preserves は任意の Lean String に対し、文字数と UTF-8 バイト数を使った正規化済みソースと命令列の一致を示す。
Ruby の組み込み実装と Lean String の対応は仮定に含む。

実行時の matcher_body には本文を保存せず text_metrics に文字数とバイト数を格納し、observedMatcherI_J で具体例を照合する。
異なるエンコーディング、不正な UTF-8、String のサブクラス、対象メソッドの上書きがある場合には計測しない。
静的な型の推定は呼び出し元全体に対する保証ではない。整数入力の既存モデルと同様に scope を確認すること。

### GEN-01/04/05.W1 整数と nil を含む配列の添字アクセス

`match { |a| a[i] == expected }`、`a[i].nil?`、`a[-1] == nil` を扱う。添字と比較対象は整数定数または別の必須整数引数。
GenArray.negative_index は負の添字に対して末尾から数える定義と配列長で補正する計算が一致することを示す。
GenArray.preserves は正規化した opt_aref、opt_nil_p、opt_eq などの命令列とソースの結果の一致を示す。
配列の範囲外で読み取る nil と、添字の整数変換が扱えない場合を区別する。添字の変換はこの環境の Windows CRuby に合わせて符号付き32ビットの範囲に限定する。

`--runtime` では添字命令を含むマッチャーの実引数が標準の Array で、要素が整数（256ビット以内）または nil のみのとき、最大64要素を array_values として監査記録および生成証明に保存する。
範囲・複数引数の添字、独自に定義された []、サブクラス、上限超過は実行結果の証明対象外。
入力の観測はブロック復帰時点に行う。実行中に他スレッドから配列が変更されないこと、組み込み演算の意味と正規化の正しさを仮定する。

### GEN-01/04/05.W1 動的コンパイルの候補照合

`audit-rspec --runtime` は、実行時の script_compiled 通知を静的な eval、class_eval、module_eval、instance_eval の候補と照合する。
実ファイルの相対パス、呼び出し行、メソッド名で呼び出し元を絞り、実ファイルと動的コードの生バイトの SHA-256 を確認する。
監査フックが Prism でコンパイルされた環境に限り、CRuby の呼び出しフレームとその呼び出し元でファイル、行、ノード ID が一致するときは、Prism のノード ID で候補を絞る（node_id）。ID が不正または静的候補と一致しない場合は unknown とする。ID を取得できない場合は同じ行の同種の呼び出しが一つのときだけ照合し（unique_line）、複数なら ambiguous_site とする。
候補側と実行側のすべてのメソッドについて、Lean が両方の変換を検査し、名前・位置・引数・正規化済みソースと命令列の一致を Ruby 側で確認できた場合だけ candidate_binding を observed とする。
観測した候補の番号は各呼び出しの observed_candidates、集計は runtime.eval_bindings に記録する。
通知の欠落、ファイル変更、候補の不一致、証明できないメソッドは照合成功にしない。

コンパイル通知はメソッドの実行を保証しない。通知のパスと行番号の真正性、呼び出し時の環境、任意入力での到達可能性や候補の網羅性は未証明。
候補照合は動的サイトの unknown を解除しない。実行時のファイル名を上書きするコード等では呼び出し位置が不確かな場合がある。

### GEN-04/05.W1 整数のビット演算

Prism の二項演算と CRuby の opt_and、opt_or を別々に読み取り、整数式とスタック命令の対応を Lean で検査する。
負数は Int.negSucc n を n の無限ビット反転と解釈し、符号の組み合わせごとに自然数の論理積・論理和へ変換する。
GenRuby.stack_preservation と GenRuby.bytecode_correct は、この定義の下で任意の整数入力に対する変換を保証する。
CRuby 3.4.13 の命令名 220 個中、条件付きで扱う命令名は 34 個。残り 186 個は範囲外。
Ruby のメソッド再定義、型変換、非整数の演算、CRuby 自体と上記定義の全入力での一致は未証明。
test/gen_signed_bits_test.rb で実際の Ruby の演算結果と Lean の計算を比較する。

### GEN-04/05.W1 複数のDB操作と変更行数

db_operations を指定したモデルでは、全 db_add の第4要素に期待する変更行数（非負整数）を指定できる。
たとえば ["db_add","removed",-5,2] はモデルの値を5減らし、実行時に2行が変更されることを要求する。
第3要素の増減量と第4要素の件数は独立している。件数指定の有無が混在するモデルは拒否する。
全命令で省略すると従来どおり操作種別・テーブル・トランザクション境界を照合する。
件数は ActiveRecord 通知の affected_rows を優先し、未提供の SQLite では通知時の同一接続の changes を読む。
件数が必要な場合、観測できなければ unknown、可能な実行経路と一致しなければ mismatch とする。
この照合は通知の順序と接続の排他利用を前提とする。別の購読者が同一接続で書き込む場合、changes は上書きされ得る。
トリガーやカスケードによる間接変更、各行の値とモデルの増減量の対応は未証明。
Lean の safety と progress は有限モデルの到達状態を対象とし、実DBとの照合は実行時の観測に限る。

### GEN-04/05.W1 Active Job の試行結果

job_classes とともに "job_outcomes": true を指定すると、開始順に加えて各試行の終了通知も照合する。
例、スレッド、ジョブクラス、ジョブIDのダイジェストで開始と終了を対応付ける。
enqueue_retry は retry、discard と retry_stopped は drop、例外・中断は failed として扱う。
これらの通知がなく通常終了した場合だけ ok とする。failed は成功経路と一致しない。
終了通知の欠落、同一ジョブの重複実行で対応が曖昧な場合、必要な属性の不足は unknown とする。
DB操作を併用すると同じモデル経路で両方を照合する。Lean ではその経路の到達可能性と観測ラベル列を検査する。
終了結果は開始位置に付けるため、異なるジョブ間の終了順までは検査しない。
通常終了はキューのACK、再試行の実配送、外部副作用の一回性を保証しない。通知を伴わず内部で捕捉した例外も区別できない。
未指定時の検査範囲は従来の開始順のみ。

### GEN-04/05.W1 循環待ちと共有メモリの反例

各状態で次の命令が待つ Mutex またはモデル上の単一トランザクションの所有者をたどる。
他のスレッドが進める間でも閉じた待ちの連鎖を wait_cycle に出力し、判定は refuted とする。
128辺以下では noFirstAdvance が、所有者が待機者より先に進むという全辺の条件を同時に満たす自然数の時刻付けが存在しないことを示す。
待ち関係の抽出と到達可能性はこの定理の対象外。cycle_certificate は反例に付随する証明である。
32スレッド、2048手以内のメモリ・ロック命令列を Ruby の Thread と Queue で順序制御して再実行する。
Mutex の所有と try_lock の失敗、または読み取り以降の介在書き込みと最終メモリを確認する。
自己ロックやトランザクションを含む循環の実行確認は unknown。元アプリの任意のスレッド動作や実DBのロック機構は再現しない。

### GEN-01/04/05.W1 Ruby からの並行モデル抽出

audit-rspec は引数なしメソッドと it、example、specify のブロックから、整数・Mutex の初期化、複数の Thread.new、全ハンドルの join または value を認識する。
各スレッドの整数定数による += と -= を読み出し・加算・書き戻しに分け、lock、unlock、入れ子の synchronize をモデル化する。
最終値の候補には初期値と全増減の和を使う。RSpec 末尾の expect(変数).to eq(整数) はその変数の期待値を上書きする。
未対応の式、ブロック引数、ローカル変数の隠蔽を含む場合は部分的なモデルを生成しない。
audit.json の thread_schedules に抽出元の unit、行・列、モデル、検査結果を記録する。証明は threads_番号 配下に出力する。
未実行候補も対象にするため到達性は保証しない。定数解決、演算子再定義、実際の割込み位置とモデルの対応は unknown で、候補がある監査は終了コード1を返す。

### GEN-04/05.W1 不等比較と独自マッチャー

整数の条件分岐・局所変数・文字列長・配列要素の比較で != を扱う。
CRuby 3.4.13 の opt_neq は == と != の順に二つの呼び出し情報を持つ。両方のメソッド名、引数数、フラグが一致する場合だけ変換する。
配列では負の添字と範囲外の nil を含め、Option Int 上で等値判定の否定を計算する。
GenArray.preserves と整数の条件分岐および局所変数の保存定理は標準の等値関係を仮定する。
独自の == や !=、モンキーパッチや refinement の意味は未証明で、メソッド解決の判定は unknown のまま残す。
CRuby 3.4.13 の命令名のうち条件付きで扱えるものは 35/220、残りは 185。

### GEN-01/04/05.W1 未実行の文字列組み立て

静的な eval 系候補の探索は、文字列と整数からなる配列の join、文字列の %、レシーバを省略した format と sprintf を扱う。
たとえば args = ["residue", 7] と "def %s(x) = x %% %d" % args から剰余を計算するメソッドを抽出できる。
書式は %s、整数の %d、%% に限定し、アプリのメソッドや書式処理を実行せずに解析する。
配列は一つの値として保持し、各配列は最大64要素、候補集合は最大16通り、出力は各65,536バイトまでとする。
展開引数、未知の呼び出し、変更を受けた変数、未対応の書式や上限超過ではその式の候補を採用しない。
引数なしの join は標準の空区切りを想定する。メソッドの再定義、グローバルな区切り設定、分岐の到達性や候補集合の完全性は未証明。
Lean の translation 定理の対象は候補内の対応メソッド。呼び出し自体は unknown のままとし、実行時に観測した候補は observed_candidates で区別する。

### GEN-01/04/05.W1 動的コード候補の分岐条件

同じスコープのローカル変数を直接調べる if、elsif、unless と単純な三項代入について、真偽値ごとの経路を追う。
同一変数を再代入なしで真と偽の両方に要求する経路は候補から除く。変数への代入時はその変数の以前の条件を外す。
candidate_guards は candidates と同じ順序で、各候補について条件の組を列挙する。各組の中は論理積、組同士は論理和である。
guard_partition.variables は Lean の b0、b1 などに対応する変数名を順に示す。
条件変数が15個以内、証明用の分岐木が127ノード以内で候補の打ち切りがない場合、uniqueCandidate は抽出された条件式のうち任意の真偽値の組でちょうど一候補が成立することを検査する。
条件の重なりや欠落は unknown。証明は抽出後の論理式に限り、Ruby の到達性、候補集合の完全性、eval の意味保存を保証しない。

### GEN-04/05.W1 独自マッチャーの論理否定

整数、真偽値、対応するシンボルの結果に対する ! と繰り返しの否定を GenBranch.rubyNot で表す。
この型の範囲では false だけが偽であり、0 は真として扱う。nil はこの型に含まれない。
式の結果を否定する opt_not は GenBranch.Code.optNot に変換する。比較直後の分岐条件に含まれる否定は、否定の回数に応じて分岐先を交換する。
呼び出し情報のメソッド名、フラグ、引数数が対応しない場合は受理しない。
GenBranch.preserves は正規化後の変換を保証する。実ランタイムでの ! の再定義、分岐先交換を含む正規化処理自体の正しさは未証明。
CRuby 3.4.13 で条件付き対応の命令名は 36/220、残りは 184。

### GEN-04/05.W1 文字列補間と連結

UTF-8 の入力文字列をリテラルと連結した式について、length、size、bytesize、empty? を検査する。
入力の反復を含む補間と + を最大64要素まで扱い、リテラルの文字数・バイト数と入力位置だけを Lean に渡す。
GenText.measure_join は任意の文字列と断片列について連結後の測定値が各断片の測定値の和になることを示す。
GenText.preserves は正規化した連結命令列を含む。標準の String#to_s と + を仮定し、独自変換や破壊的変更は対象外。
ファイルのハッシュには生バイトを使い、コンパイルには Prism の判定した文字コードを使う。
putstring、putchilledstring、objtostring、anytostring、concatstrings を条件付き対象に追加した。CRuby 3.4.13 では 41/220、残りは179。

### GEN-04/05.W1 配列の組み立てと添字参照

整数と nil からなる入力配列を * で展開し、整数引数・リテラル・nil を加えた配列や + による連結結果の添字参照を検査する。
正規化した断片列は最大64要素。入力配列の長さにはこの証明上の制限はなく、実行時の観測件数には既存の制限を適用する。
デコーダーは入力配列と生成した配列を区別する。入力配列を直接書き換える pushtoarray と concattoarray は受け入れない。
GenArray.assemble_correct は任意の入力・断片列・初期配列について、順次追加した配列が初期配列と展開結果の連結に等しいことを示す。
GenArray.preserves ではこの定理と negative_index を使って比較結果を検証する。
独自の to_a、+、[]、エイリアス経由の副作用や命令の正規化自体は未証明。
newarray、duparray、splatarray、concattoarray、pushtoarray を加え、CRuby 3.4.13 の条件付き対応は46/220、残りは174。

### GEN-04/05.W1 文字列と配列に共通の要素数判定

入力に直接適用する length、size、empty? は string_or_array_cardinality として扱う。
GenText.array_preserves は任意の要素型とリストについて、長さだけを用いる比較の変換結果を保証する。
文字列には文字数とバイト数、配列には array_length だけを使う。配列の要素を記録せず、添字参照用の64要素上限も適用しない。
配列のサブクラスや測定メソッドを再定義した配列は実行時照合を unknown とする。bytesize と文字列の組み立てには配列の定理を適用しない。
記録はマッチャーから戻る時点の長さであり、実行中の別スレッドによる変更がないことや Ruby の動的ディスパッチは未証明。

### GEN-04/05.W1 Hash の存在判定と値の比較

文字列またはシンボルのリテラルキーについて、key?、[] の結果の nil?、整数や nil との ==、!= を扱う。
GenHash.lookup は欠落を none、値が nil の場合を some none として区別する。GenHash.presence は存在判定との対応を示す。
GenHash.projection_preserves は対象キーだけを残した場合の結果の一致、GenHash.preserves は正規化した命令列の変換結果を証明する。
実行時は最大128組の標準 Hash を対象とし、対象キーのダイジェスト、存在、値（整数または nil）を記録する。
デフォルト値が nil 以外の場合、デフォルト処理、同一性比較、サブクラス、独自の参照メソッドは照合しない。
実行中の変更、独自の等値関係、Rails の HashWithIndifferentAccess、Ruby のキー解決全体は未証明。
opt_aref_with の追加で CRuby 3.4.13 の条件付き対応命令名は47/220、残りは173。

### GEN-04/05.W1 Active Support のシンボルキー変換

標準 Hash は exact、ActiveSupport::HashWithIndifferentAccess は indifferent として扱う。
後者のリテラルキー参照と key? はシンボルを同じ名前の文字列へ正規化する。照合時には元のキーと保存キーのダイジェストを別々に確認する。
GenHash.key_agreement は正規化後のシンボルと同名文字列の判定一致を示し、GenHash.indifferent_preserves は正規化した命令の変換結果を保証する。
Active Support 8.0.5.2 で確認した。実際の Hash の格納内容を読み、変換処理やデフォルト処理を再実行しない。
独自サブクラス、変換の上書き、デフォルト値、比較方法の変更は対象外。メソッドの所有者と定義ファイルの照合だけでは gem 本体の正しさや変更の不在は証明できない。

### GEN-04/05.W1 Hash#fetch の欠落と既定値

標準 Hash と HashWithIndifferentAccess のリテラルキーに対する fetch を扱う。
既定値は整数、整数引数または nil とする。キーが存在すれば値が nil でも既定値は使わない。
GenHash.resolve は既定値なしで欠落した場合の KeyError を none とし、正常な nil を some none とする。
GenHash.run の外側の none は不正な命令列に対応する。strict_missing と existing_nil は欠落と nil の区別を検査する。
fetch は Hash の default と default_proc を無視する。ブロック付き fetch、独自の fetch、例外を捕捉する呼び出し元の意味は対象外。
実行時の例外に真偽値の証明を付けない。既存の opt_send_without_block を使うため条件付き対応命令名は47/220のまま。

### GEN-04/05.W1 単一行の整数更新を照合する

db_operations の全項目を ["UPDATE","accounts","balance","id",1] のように操作、表、対象列、絞り込み列、整数IDの順で指定する。
各 db_add は ["db_add","a",-7,1] のように符号付きの増減量と変更行数1を指定する。
監査は SQL 通知から単一の加減算と単一の等値条件を抽出し、行を特定する情報と増減量のダイジェストを経路上で照合する。
SQL やバインド値そのものは保存しない。ダイジェストは秘匿化を保証しない。
Rails の update_counters が出す COALESCE(列, 0) も扱う。整数列は非NULL、範囲超過なし、IDは一意、トリガー等の副作用なしを前提とする。
実DBの初期値と最終値を自動証明する機能ではない。Lean の safety は指定した初期値からのモデル上の整合性を対象とする。
対応しない SQL、遅延バインド、未登録行は unknown。一致する行の増減量が異なり対応する経路がない場合は mismatch。

### GEN-04/05.W1 SQLite のトランザクション境界の照合

単一行の整数更新モデルに "db_snapshots": true を追加すると、監査対象のテスト接続でトランザクション開始時と終了時の値を読む。
最大64件の対象を一つの SELECT 文で取得する。各対象に一致する行が一つだけで、値が整数の場合に限り、対象定義と値のダイジェストを記録する。
モデルは開始、コミット、ロールバックおよびセーブポイントの各境界にその状態のダイジェストを付け、更新やジョブと同じ実行経路に照合する。
モデルの期待値と異なる場合は mismatch、読めない場合は unknown。未指定時に追加の SELECT は発行しない。
証明は有限グラフ上の経路とラベルの一致を対象とする。実DBの値の取得とダイジェスト計算はRubyで行う。
追加の読み取りがSQLiteのロック取得時点に影響する可能性がある。コミット後から通知までの他接続の書き込みは区別できない。

### GEN-04/05.W1 再試行の再登録結果

`job_outcomes: true` では、同じ例・スレッド・ジョブクラス・ジョブ ID の実行中に届いた
`enqueue.active_job` または `enqueue_at.active_job` を `enqueue_retry.active_job` と順に照合する。
登録通知で `successfully_enqueued?` が true で例外も中止もない場合に限り retry とする。
登録拒否やコールバック中止は failed、登録通知の欠落・重複や成否不明は unknown とする。
通知の組が丸ごと失われた場合は通常終了と区別できない。通知の完全性は前提である。
Active Job が報告する成否から、トランザクション確定後の配送やブローカーの永続化は導けない。
Lean の証明範囲は有限モデルと照合できた経路に限る。

### GEN-04/05.W1 コミット後に延期された再試行

Rails 8 の after_all_transactions_commit は登録を延期するとき、一時的に
`successfully_enqueued?` を true にする。再試行の成功判定には追加で
`ActiveJob::Enqueuing#raw_enqueue` の戻り時点でのフラグを要求する。
実行開始から同じ例・ジョブ ID の次の実行開始までに記録された戻りが一つで、
登録要求とスレッド・クラス・ジョブオブジェクトが一致する場合だけ採用する。
ロールバックで呼び出されなかった場合や証拠の欠落は unknown、コミット後の
EnqueueError は failed になる。古いログに戻りの記録がなければ再収集が必要。
これは Rails がアダプター呼び出し後に設定した値の検査であり、配送先での受信、
永続化、重複排除、トランザクションとの原子性までは保証しない。

### GEN-04/05.W1 配送データと実行開始の対応

モデルで `job_classes` と `job_outcomes: true` を指定し、さらに
`job_delivery: true` を設定すると、同じ RSpec 例の中で次の順序を要求する。

1. ActiveJob::Core の serialize が配送データを返す。
2. 同じ送信オブジェクトの raw_enqueue が登録成功を報告する。
3. deserialize が同じジョブ ID、クラス、キュー、引数、実行回数、例外別回数を復元する。
4. 復元先のオブジェクトが同じ受信スレッドで実行を開始する。

配送記録には上記 6 項目を JSON 化した SHA-256 値と照合用メタデータを保存する。
再試行は初回の 0 から 1 ずつ増える実行回数で区別する。過去の配送データの再利用、
引数の変更は mismatch、手動の perform_now や記録不足は unknown になる。
正常な照合では projection.delivery に serialized_once を出力する。
これは同一プロセスの観測列に対する検査で、別プロセスのワーカーや登録完了前に
実行する同期アダプターは対象外。独自の直列化、キー順の変更、計測開始前から
存在するジョブにはこのモデルを適用できない。アダプターの永続性や外部副作用の
一回性は未証明。Lean が検査するのは有限モデル上の実行経路と安全性であり、
Ruby の配送記録の取得と照合は前提に含まれる。

### GEN-04/05.W1 DB と初回配送の順序

`job_delivery: true` と `db_operations` を併用すると、初回の登録依頼
`["enqueue", ジョブ名]` も DB 書き込み、トランザクション境界、実行結果と
同じ経路上で照合する。例えば次のモデルは INSERT の後に登録を依頼し、
コミット後にアダプターへの登録が成功してから実行する場合に対応する。

```json
{"jobs":["post"],"job_classes":{"post":"Post"},"job_outcomes":true,"job_delivery":true,
 "db":{"n":0},"db_operations":{"n":["INSERT","entries"]},
 "threads":[[["begin"],["db_add","n",1],["enqueue","post"],["commit"],["once","post",["ok"]]]]}
```

セーブポイント解放時は登録依頼を親に引き継ぎ、ロールバック時は該当範囲の依頼を破棄する。
最外コミットで残った依頼を、同じ例・スレッド・クラス・ジョブ ID・オブジェクトの
登録結果と依頼順に照合する。同じスレッドでトランザクション中に初回の登録成功を
観測した場合は published_before_commit として不一致を返す。別スレッドとの重なりは
unknown とする。この検査は直列化された DB 操作と順序どおりに実行されるコールバックを
想定する。Lean は登録依頼を含むモデル経路を検査する。コミットと登録の間のプロセス停止、
クラッシュ後の復旧、ブローカーでの永続化を含む原子性は未証明である。

### GEN-04/05.W1 コミット後の停止と復旧

`publication` を指定すると、トランザクション内の enqueue はコミット時に
公開待ちになる。次の例では公開前と副作用の確定後に各 1 回まで停止しうる。

```json
{"publication":"outbox","jobs":["msg"],"db":{"balance":10},"final":{"db":{"balance":17}},
 "threads":[[["begin"],["db_add","balance",7],["enqueue","msg"],["commit"]],
            [["publish","msg",["crash","ok"]],["publish","msg",["ok"]]],
            [["once","msg",["crash","ok"]],["once","msg",["ok"]]]]}
```

- outbox は DB と同じトランザクションで公開予定を永続化すると仮定する。
  publish の crash では予定が残り、次の publish で再開できる。
- callback は公開予定を単一プロセスのメモリに保持する。公開前に停止すると、
  その時点で待っている全コールバックが失われ、lost_job の反例になる。
- publish の ok は配送可能にする。公開済みなら再公開を省略する。
  トランザクション外の enqueue は従来どおり直接配送可能になる。
  once は永続的な重複排除を仮定し、attempt では再実行で副作用が重複しうる。
- 省略時は従来のコミット時に配送可能になるモデルを使う。

有限グラフの検査は指定した復旧回数と障害位置に限る。プロセス停止は公開待ちの
消失としてモデル化し、他のスレッドや進行中の別取引の再起動までは扱わない。
SQLite 差分テストは別プロセスを exit! で停止し、同じファイルを開き直して
コミット済み残高、未確認件数、副作用件数を調べる。電源障害や外部ブローカーは対象外。
Active Job の通知から永続化は導けないため、outbox_table を省略した場合の outbox の実行記録との対応は unknown。
callback の通常経路は job_delivery と db_operations の併用で publish まで照合できる。

### GEN-04/05.W1 SQLite にコミットされた配送予定の照合

`publication: "outbox"` で `outbox_table` にテーブル名と Active Job ID 列を指定する。
`db_operations` には同じテーブルの INSERT が必要。例を以下に示す。

```json
{"publication":"outbox","outbox_table":["messages","event_id"],
 "jobs":["send"],"job_classes":{"send":"Dispatch"},"job_outcomes":true,"job_delivery":true,
 "db":{"m":0},"db_operations":{"m":["INSERT","messages"]},
 "threads":[[["begin"],["db_add","m",1],["enqueue","send"],["commit"],
             ["publish","send",["ok"]],["once","send",["ok"]]]]}
```

取引開始時、最後の INSERT 直後、コミット後に ID の一覧を比較する。コミット後は
SQLite の main ファイルを読み取り専用の別接続で開き直す。初期状態に含まれない
各ジョブ ID が依頼ごとに一つだけ増え、他の行の ID が保たれることを要求する。
ロールバック時は初期状態と比較する。記録する ID は SHA-256 値に変換する。
Lean の経路には `["commit","outbox", ...ジョブ名の昇順]` が含まれる。
ID とジョブ名の照合、SQLite の読み取り、Ruby のイベント収集は証明の前提である。

対象は同一プロセスの Active Job と、他の書き手が介入しないファイル型 SQLite。
文字列 ID は 1〜256 バイト、表全体は最大 1024 行とする。上限超過、入れ子の取引、
読み取り失敗、証拠不足は unknown。配送本文の永続化、復旧ワーカーが当該行を
読み取ったこと、電源障害時の耐久性はこの検査から導けない。

### GEN-04/05.W1 保存本文とワーカーの読み取り

`outbox_table` の 3 番目に本文列を指定すると、ID に加えて初回配送の本文も照合する。
例えば `["mailbox","uid","body"]` と `db_operations` の `["INSERT","mailbox"]`
を組み合わせる。ワーカー側で観測できる読み取りの例を示す。

```ruby
SQLite3::Database.open(path, readonly: true) do |reader|
  text = reader.get_first_value("SELECT body FROM main.mailbox WHERE uid = ?", [job_id])
  ActiveJob::Base.execute(JSON.parse(text))
end
```

同じ SQLite ファイルで、INSERT 直後と再接続後の本文の SHA-256 値を比較する。
コミット後に ID をバインドした上記形式の読み取りを一度観測し、同じスレッドで
Active Job に渡された復元データを JSON 化した値と照合する。保存前に job.serialize
を観測した場合は、その本文も比較する。成功時は projection.delivery に
sqlite_payload_read が入る。本文およびファイルパスは配送証拠に原文で保存しない。

本文は JSON.generate で再生成できる 1〜65536 バイトの JSON オブジェクトに限る。
重複キー、記録の欠落、二重読み取り、未対応の SQL は unknown になる。
同一 RSpec 例・同一プロセス内の値と順序を照合する。読み取り結果から実行引数への
データフロー、別プロセスの再起動、外部キューの保証は未証明。Lean は照合後の
有限モデル経路を検査し、本文の照合処理自体は Ruby 側で実施する。

### GEN-04/05.W1 子プロセスによる SQLite 配送本文の復元

3 列指定の outbox_table と組み合わせてモデルに `"worker_process":true` を追加する。
監査用の RSpec 例でコミット後に次のようにワーカーを同期実行する。

```ruby
ok = RailsFormal::GenAuditHook.run_worker("worker.rb", path, job.job_id)
expect(ok).to be(true)
```

監査フックは子プロセスに Active Job と計測処理を読み込ませ、スクリプトに
文字列引数を渡す。子は上記の get_first_value で本文を取得し、
ActiveJob::Base.execute で実行する。run_worker の戻り値は記録の回収成否を表す。
本文の一致とモデル経路は後続の監査で判定する。通常の RSpec 実行ではこの
フックが存在しないため、専用の監査用例で使う。

親は子の終了コード、PID、RSpec 例、起動ごとの乱数、エラー・切り詰めの有無を確認し、
スレッド ID を起動ごとに区別する。待機中に親の記録が増えた場合は順序を確定できない。
タイムアウト（60 秒）、異常終了、記録の欠落、16 MiB 超の記録、別の例との混在は
unknown とする。正常な照合では projection.delivery が sqlite_worker_process になる。
子は専用の記録ファイルを使う。信頼できるテストコードを前提とし、改ざん耐性は保証しない。
すでに稼働中の外部ワーカーや非同期の複数プロセス、親の停止をまたぐ再開、
停止直前の副作用の有無は未判定。Lean が検査するのは照合後の有限モデル経路である。

### GEN-04/05.W1 並行する子プロセスの記録順

`worker_process: true` の例で複数の Ruby ワーカーを並行実行するには、
起動するスクリプトと引数を文字列の配列にして run_workers に渡す。

```ruby
tasks = jobs.map { |job| ["worker.rb", path, job.job_id] }
expect(RailsFormal::GenAuditHook.run_workers(tasks)).to be(true)
```

1〜16 子プロセスを起動し、親は全員の終了を待つ。各子は記録時に共通の一時ファイルを
排他ロックし、1 バイト追記して通し番号を取得する。親は起動識別子、PID、RSpec 例、
子ごとの件数と順序、番号の連続性、ファイル長を検査する。終了順が異なっても
記録順に統合し、実行開始順をモデルの経路と照合する。子の失敗、欠落、重複、
待機中の親の記録追加があればグループ全体を unknown とする。
60 秒の待機上限と 16 MiB の記録量上限はグループ全体に適用する。
run_worker も同じ形式を使うため、旧形式の子プロセス記録は再収集が必要。

連番は監査フックでの記録順を示す。ロックによるタイミングへの影響があり、
CPU のメモリ操作順序や全インターリーブを実測したことにはならない。
終了通知は開始通知との対応確認に使い、Lean のジョブ遷移には開始順と結果を渡す。

### GEN-04/05.W1 配送元の停止と別プロセスでの復旧

監査用の RSpec 例を監督役にし、配送元と復旧ワーカーを別々に起動する。
`worker_process: true`、`publication: "outbox"`、本文列を含む outbox_table を指定する。

```ruby
hook = RailsFormal::GenAuditHook
expect(hook.stop_after_commit("producer.rb", path, job_id)).to be(true)
expect(hook.run_worker("worker.rb", path, job_id)).to be(true)
```

stop_after_commit は障害注入用であり、専用のテスト DB とスクリプトで使う。
配送元は job.serialize の JSON を INSERT し、同じ取引で job.enqueue を依頼する。
最初の対象の最外コミット通知で SQLite の行を再読し、監査記録を fsync して
子プロセスを exit! 73 で停止する。通常終了時の後処理は実行されない。
監督役は終了コードと停止位置の記録の両方を確認する。
復旧側は別の起動識別子で同じファイルから本文を取得し、ActiveJob::Base.execute に渡す。

モデルの例では commit の後を次のように指定する。

```json
[["publish","send",["crash"]],["recover","send"],["once","send",["ok"]]]
```

recover は outbox に残った配送予定をワーカーが直接取得し、実行可能にする遷移である。
アダプターの登録成功を仮定しない。実行記録との対応には停止前の保存本文と
復旧側の読み取り・復元内容の一致が必要。終了コードだけが一致した場合は unknown。
監督役自体の停止、任意時点での強制終了、電源断、復旧処理の無限回の失敗は対象外。
Lean の経路検査は Ruby による記録収集と照合を前提とする。

### GEN-04/05.W1 整数の後続値と符号付きシフト

整数モデルで succ、next、左シフト、右シフトを扱う。Prism 側では演算式を作り、
YARV 側では opt_succ、opt_ltlt と next・右シフトの opt_send_without_block の
メソッド名・引数数・フラグを検査してスタック命令列に展開する。
シフト量は −4096〜4096 の整数リテラルに限定する。負のシフト量は方向を反転し、
負数の右シフトには正の 2 の累乗による床除算を使う。命令列側では直前の整数定数を
要求し、分岐ラベルを越えて定数を取り込まない。

GenRuby.run_succ、run_shiftLeft、run_shiftRight は任意の整数、残りの命令列と
スタックに対して展開後の実行結果を示す。シフト定理の量は任意の自然数。
変換器の上限は大きな定数を生成するコストを抑えるためのもの。
CRuby 3.4.13 で条件付き対応する命令名は 49/220、残りは 171。
文字列の succ、配列への追加、演算子の再定義、動的ディスパッチ、
コンパイラ全体の正当性はこの整数モデルの証明範囲外。

### GEN-04/05.W1 文字列リテラルの値比較

UTF-8 文字列とリテラルの ==、!= を両方のオペランド順で扱う。
文字数やバイト数が同じでも、値の比較には全バイトを使う。例えば
`match { |x| x == -"ab" }` は "ba" を拒否する。値比較のリテラルは
1024 バイトまでで、Lean 証明ファイルにはそのバイト列が含まれる。
opt_str_freeze と opt_str_uminus は文字列定数、メソッド名、フラグ、
引数数を照合する。連結後の文字数とバイト数の検査でもこれらの定数を扱う。

GenText.value_preserves は任意の Lean String について、値比較を命令列に変換しても
結果が一致することを示す。実行時の比較では入力の原文を監査ログに保存せず、Ruby 側で
リテラルのバイト列と一致したかを記録する。GenText.value_observation はこの真偽値と
比較演算の関係を示す。各 observedMatcher 定理は観測した一致判定を前提とする。
文字列オブジェクトの同一性、再利用、凍結の副作用、演算子の再定義、
異なるエンコーディング間の比較は未証明。CRuby 3.4.13 の条件付き対応命令名は
51/220、残りは 169。

### GEN-04/05.W1 整数配列の最小値・最大値と所属判定

CRuby 3.4.13 の opt_newarray_send は要素数に続く識別子が 1 の場合に max、
2 の場合に min を表す。Prism では配列要素を整数式に変換して右から畳み込み、
YARV では各要素の計算後に二項演算を要素数より 1 回少なく実行する。
例として `[[x, 0].max, 9].min` と `match { |x| x > [a, b].max }` を検証できる。
GenRuby.minimum_bound と maximum_bound は任意の非空整数式列について、
結果に対する下界・上界の条件が全要素に対する条件と同値であることを示す。
GenRuby.compiler_correct と stack_preservation も二項の min と max に拡張した。

整数リテラル配列の `[-1, 3, 8].include?(x)` は opt_duparray_send の
メソッド名と引数数を検査し、整数の等値比較と短絡分岐に展開する。
GenBranch.membership_correct はこの展開がリストの所属判定と一致することを示す。

いずれも要素数は 1〜64。比較ブロック、引数付き min/max、nil や異種値を含む配列、
独自の比較メソッドは未対応。所属判定の成功側に入れ子の判定木がある場合も、
同じ木の反復展開を避けるため対象外とする。命令名の条件付き対応は 53/220、残り 167。
命令番号の解釈と型の前提を含めた CRuby 全体の証明は未完了である。

### GEN-04/05.W1 整数範囲と case の順序

CRuby 3.4.13 の newrange と、putobject に格納された Range を扱う。
整数範囲の cover?、include?、member?、===、整数の between? で、
引数や整数式から決まる境界を使える。例えば次のマッチャーでは上端を含まない。

```ruby
RSpec::Matchers.define(:in_band) do |lo, hi|
  match { |x| (lo...hi).cover?(x) }
end
```

下端のない範囲と上端のない範囲を Option で区別し、端点を数値の番兵で代用しない。
Prism では境界と対象の式を取得する。YARV ではスタック演算から各式の命令列を
切り出し、newrange の除外フラグ、呼び出し情報、引数数を検査する。
case の範囲と整数の混在は topn で対象を複製して === を順に呼ぶ形を扱う。
最初に一致した節を選び、各分岐先で対象を pop することを確認する。
対象は else があり、比較項目が 64 個以内で、各分岐が直接値を返す形式。

GenBranch.covers_iff は区間の真偽と上下限の不等式の同値性、bound_preserves は
省略可能な端点のスタック評価を示す。GenBranch.preserves を範囲分岐に拡張した。
組み込み整数比較を仮定する。文字列範囲、独自の比較、外部から渡された Range、
副作用のある端点式は未対応。条件付き対応命令名は 54/220、残りは 166。

### GEN-01/04/05.W1　複合条件と未実行の eval 候補

同一スコープのローカル変数の真偽を追跡し、括弧、通常の否定、&&、|| を左から評価する。
式を省いた case では、先行する when に一致しなかった経路だけを次の条件へ渡す。
例えば when a,b の後の when a && b は到達できない。代入、文字列補間、連結内の三項式でも同じ条件を共有する。
経路は最大16本、条件の解析は1回の分割につき64構文ノードまでとする。
副作用を伴う条件や上限超過では条件の追跡を断念する。候補一覧は探索用であり、網羅性を保証しない。

Lean の uniqueCandidate は抽出済みの真偽条件に対する候補の一意性を証明する。
分岐ごとに残った条件で頻出する変数を優先して場合分けし、各葉で元の命題を簡約する。
Ruby での ! の再定義、個々の経路の到達可能性、eval の実際の呼び出し先や副作用は証明範囲外である。

### GEN-01/04/05.W2　整数の条件分岐

ローカル変数と整数リテラルの比較（<、<=、>、>=、==、!=）、整数範囲の cover?、
case の整数・範囲の when を扱う。比較の左右の入れ替え、負数、片端のない範囲にも対応する。
条件を「変数 < 上限」にそろえ、上限を含むときは整数の後続値を使う。
同一変数の下限以上かつ上限未満となる整数が存在しない経路は除外する。
再代入でその変数の条件を破棄する。正規化後の境界は1024ビットまでとする。

監査結果の integer_guard_partition は、比較対象が整数で、比較や範囲判定が組み込みの意味に従う場合の候補分割を表す。
uniqueCandidate は同じ変数の全境界を1個の Int に結びつけ、抽出した条件のうちちょうど1候補が選ばれることを示す。
真偽条件もある場合は独立した Bool として扱う。入力の型、演算子の再定義の有無、Ruby から条件を抽出する処理自体の正しさは未証明である。
例えば浮動小数では x <= 2 と x < 3 は同値にならない。この証明から任意の Ruby 値に対する網羅性は導けない。

### GEN-01/04/05.W3　分岐と候補の対応検査

uniqueCandidate だけでは、2候補の条件を丸ごと交換した誤りを検出できない。
audit-rspec は guard_partition と別に guard_correspondence を出力する。
pure_source_selection はメソッド直下の単一引数の呼び出しを対象とする。
GenGuardSource は元の Prism 木を読み直し、候補抽出器の上下限正規化や矛盾除去を使わずに、分岐の全経路とその出力を列挙する。
整数比較、範囲、真偽条件、case の順序、単一代入、文字列連結と補間を扱う。
副作用のある先行呼び出し、再代入、型の混用などは unknown とする。
経路数は32、真偽入力は5、生成する Lean ファイルは256 KiBを上限とする。

selection_*.lean の sourceSelectionN は、各経路の条件から、該当候補の条件が真で他候補の条件が偽であることを導く。
出力に対応する候補がなければ、経路の条件から False を証明する必要がある。
候補番号はファイル内で0から始まり、audit.json の candidates 配列の位置に対応する。
ファイル先頭と各定理のコメントで出力の SHA-256 を照合できる。
Prism の構文解析、経路列挙の完全性、文字列計算、ハッシュと候補の対応付けは Ruby 側の信頼範囲に残る。
Lean が検証するのは生成された経路条件と候補条件の論理的な対応である。
組み込み演算の意味と入力型を仮定しており、eval 自体の安全性や実行結果は保証しない。

### GEN-01/04/05.W4　経路の網羅性と出力バイトの検査

W3 の検査に加えて、selection_*.lean に次の定理を生成する。

- pathsCover は生成した全経路の条件の論理和を証明する。入力はモデル上の任意の Int と Bool である。
- outputBytesN は文字列リテラルのバイト列、リスト連結、整数の十進文字列化と UTF-8 変換を Lean で計算し、候補の生バイトとの一致を検査する。
- sourceBytesN は分岐を残した共通の条件式から、経路 N の条件の下で同じ候補バイト列が得られることを示す。
- 対応する候補がない経路では sourceSelectionN により到達不能性を証明する。

候補はメモリ内のバイト列で照合し、監査データの SHA-256 との整合性も確認する。
ハッシュの一致だけで出力の同一性を判定しない。検査の対象は生成した条件式とバイト列である。
Ruby 構文木から Lean 式への変換自体、エスケープの解釈、文字コードの互換性、動的ディスパッチ、eval の実行効果は引き続き信頼範囲または未証明事項に残る。

### GEN-01/04/05.W5　構文木モデルと直接生成式の照合

条件 x < 3 を x <= 3 に誤変換し、同時に候補側の境界を x < 4 に書き換えると、W4 の検査だけでは誤りを見逃す。
GenGuardAst は候補の経路列挙、条件式の出力処理、バイト列の出力処理から独立して、対象メソッドの Prism 木をもう一度読み取る。
整数比較、真偽演算、範囲を RubyTest に、分岐、バイト列、整数の十進表記と連結を RubyText に符号化する。
単一代入は参照箇所に展開し、case は先頭の when が優先されるように分岐を入れ子にする。

生成ファイル selection_*.lean の astTranslation は、RubyTest.run と RubyText.run でこの木を評価した結果が、W4 の分岐付き Lean 式と全モデル入力で一致することを検査する。
同じ文字を候補の期待値と直接生成式の両方で誤って置き換えた場合も、構文木モデルと食い違えば検出できる。
適用範囲は pure_source_selection に限る。未対応の式や証明失敗は unknown のままとする。

この検査は個々の変換結果に対する証明である。Prism による解析とリテラルの復号、変数と入力の対応付け、Prism 木から RubyTest と RubyText への符号化、組み込み演算の仮定は信頼範囲に残る。
CRuby が同じ意味で命令を実行することや、任意の動的なメソッド呼び出しの正しさはこの定理からは導けない。

### GEN-01/04/05.W6　CRuby 命令列と eval 引数の対応

guard_bytecode は guard_correspondence とは独立した結果を記録する。
symbolic_eval_argument の対象は、必須引数だけを持ち、単一引数の eval 系呼び出しを末尾に置くメソッドである。
GenGuardIseq はメソッドの位置に対応する実際の InstructionSequence から、ローカル変数、スタック、前方分岐、呼び出しの情報を読み取る。
整数比較、整数範囲、文字列の連結と補間を扱う。整数の opt_case_dispatch はジャンプテーブルと後続の === 判定列の両方を検査する。
通常の send はブロックなしで、対応する演算や呼び出しの情報が一致する場合に扱う。
例外ハンドラ、後方分岐、未知の命令、解決できない呼び出しは unknown とする。
命令の探索は延べ4096ステップ、出力は32経路、Lean ファイルは256 KiBまでとする。

iseq_*.lean の bytecodeCoverage は記号実行した経路の条件が全モデル入力を覆うことを示す。
bytecodePathN は各経路で eval に渡されるバイト列の式が RubyText.run の評価結果と一致することを証明する。
呼び出し後に生成される別の命令列や binding の状態はこの証明に含まれない。
命令列の読み取りと記号実行自体は Ruby 側の信頼範囲に残る。整数と真偽値の型、組み込み演算の意味を仮定しており、CRuby 全命令の意味保存証明には至っていない。

### GEN-01/04/05.W7　Lean による命令列の再実行

W6 の記号実行器が整数の 4 を 3 と誤読すると、条件が x < 3 の構文木と、実際の条件が x < 4 の命令列を同じものと判断し得る。
GenGuardReplay は元の InstructionSequence から独立に定数、ラベル、命令、初期ローカル変数を組み立てる。
生成する iseq_*.lean は guard_replay.lean の実行意味論を含む。命令列の長さは512命令までとする。

GuardVM.replay はプログラムカウンタを使って命令を読み、スタック、ローカル変数、経路条件を更新する。
分岐の選択情報は分岐を取るかどうか、またはディスパッチ表のどの項目を選ぶかだけを指定する。
条件、移動先、返すバイト列は Lean が再計算する。分岐情報が不足した場合や余った場合は成功しない。
replayPathN は各経路で再計算した条件と出力が Ruby 側の記号実行結果と一致することをカーネルの定義的等価性で確認する。
replayComplete は任意のモデル入力に対し、条件が成立し RubyText.run と同じ出力を返す再実行が存在することを示す。
この存在証明は全経路の一意性、記号実行器の全プログラムに対する正しさ、CRuby 実装との等価性を保証しない。
命令列のシリアライズ、命令モデル、入力の対応付け、元の構文解析は信頼範囲に残る。

### GEN-01/04/05.W8　全ての再実行に対する出力の一意性

W7 の存在証明では、整数の case の高速経路が一部欠けても通常経路が同じ入力を処理できる。
W8 は列挙済み経路の分岐選択列から接頭辞木を作り、任意の List Nat を場合分けする Lean 証明を生成する。
選択情報の不足、余分な末尾、未列挙の分岐、任意の範囲外の番号は、Lean 上で命令を再実行して none に簡約できる場合だけ除外できる。

- replaySound は任意の選択列について、再実行が成功し経路条件が真なら、出力が RubyText.run と等しいことを示す。
- outputUnique は同じ入力に対して条件を満たす2つの再実行の出力バイト列が一致することを示す。
- opt_case_dispatch がない場合は、さらに pathUnique が分岐選択列そのものの一致を示す。
- replayComplete により各モデル入力に一致する経路が存在するため、これらの主張は全経路の失敗による空虚な成功にはならない。

opt_case_dispatch ではジャンプテーブルと通常の === 判定列をどちらも許す。
例えば case x の最初の条件が 1 のとき、x = 1 で高速経路と通常経路が同じ文字列を返すことがある。
このため経路そのものの一意性は一般には成立しない。証明範囲は生成された GuardVM の命令列、初期状態、命令数を上限とする実行に限られる。

### GEN-01/04/05.W9　実行時のメソッド命令列と候補の照合

audit-rspec --runtime は、ファイルの読み込み時に得た InstructionSequence のうち、条件付きの eval 候補を持つメソッドを対象に TracePoint を設定する。
トレースは対象の命令列に限定し、呼び出しと復帰を Fiber ごとに追跡する。
同じファイルを再読み込みしたときは新しい命令列に別のトレースを設定する。上限は512個とする。

iseq_sha256 は InstructionSequence#to_a のパス2項目を除いた配列を Marshal.dump した生バイトから求める。
ファイルの実体パス、ソースの SHA-256、位置、Prism の呼び出しノードは別に照合する。
同じ CRuby 環境での比較を想定しており、VM のバージョンをまたぐ識別子には使わない。
監査用の子プロセスには一時ファイルで条件と対象位置を渡す。guard_frame には命令列のダイジェストと条件ごとの真偽を記録する。
整数引数の生値は保存しないが、比較結果から整数の範囲が分かることに注意する。

既存の candidate_binding がノード単位で observed になった対象について guard_execution を追加する。
実行時の命令列が一致し、候補分割、構文木対応、バイトコード対応の3検査が proved で、観測した入力の条件が実際の候補だけを選んだときに observed とする。
proof_sha256 はこの照合に使った iseq_*.lean を指す。
フレーム欠落、命令列の差、型の不一致、未証明、候補の不一致はそれぞれ missing_frame、different_iseq、input_type、unproved_guard、selection_mismatch として unknown を返す。
監査開始前にロード済みのファイルや、コンパイルイベントが得られないキャッシュ経由の読み込みでは観測できない場合がある。
観測結果から個々の命令の実行履歴、未実行の入力、演算子の再定義の有無、eval 後の副作用は証明できない。

### GEN-01/04/05.W10　実行時の演算子と eval 呼び出しの照合

同じ引数、同じ命令列、同じ出力でも、refine や prepend により実際の演算子が異なることがある。
監査開始時に整数比較、範囲判定、文字列連結、否定、eval 系メソッドなどの組み込み実装を UnboundMethod として記録する。
対象メソッドの実行中に TracePoint の call、b_call、c_call を観測する。
対象 Fiber で eval 系の呼び出しに入るまで、実際の定義元、元のメソッド名、呼び出し名と実装を検査する。
guard_frame.dispatch は確認できた組み込み呼び出しの名前を初出順に記録する。同じ名前の繰り返しは省略する。

再定義、異なる別名、Ruby メソッドやブロックへの遷移、許可範囲外の呼び出しを観測した場合は changed_dispatch として guard_execution を unknown にする。
対応する eval 系メソッドの入り口を確認できない場合は missing_dispatch とする。
動的に生成された文字列と候補の一致を記録する candidate_binding は別の検査であり、引き続き observed となる場合がある。
組み込み実装の復元後は呼び出しごとに再判定する。

この検査の対象はトレースイベントが発生した呼び出しである。
最適化でイベントが発生しない命令、監査開始前のネイティブ実装の変更、eval の内部や未実行経路は保証しない。
トレース対象中は別のスレッドでもコールバックが発生し得る。証拠は現在の Fiber に対応するフレームだけに記録する。

### GEN-01/04/05.W11　eval のローカル変数と書き戻し

audit-rspec --runtime はメソッド直下の暗黙の Kernel#eval について、呼び出し元と eval 内の2つのローカル変数表を照合する。
対象は単一引数の直接呼び出し、およびその値をローカル変数に代入する文である。
対象メソッドの :call 時点で Binding を取得し、同一 Fiber の呼び出しごとに保持する。
CRuby 3.4.13 では :script_compiled の途中で初めて Binding を生成すると、eval の書き込みが外側に反映されなくなる例を確認した。
このためコンパイル時は先に取得した Binding から変数表と整数型の有無だけを調べる。ローカル変数の生値は記録しない。

監査イベントの eval_scope は integer_eval_frames に限定した変換検証である。
ファイルと候補のハッシュ、行、ノード ID、変数表の順序を照合する。
Prism は外側のローカル変数を指定して候補を再解析する。実行時の命令列は WC_0 を内側、WC_1 を外側として独立に読み取る。
eval_scope_N.lean の evalScope は、整数入力を任意の Int として戻り値と実行後の両変数表が一致することを証明する。
例えば z = x + y; x = z * 2; x - y では z を内側に作り、外側の x だけを更新する。
代入、加減乗算、複合代入、括弧に対応する。同一の証明入力は監査内で再利用する。

整数以外の初期値は不透明な none として扱い、代入前に読み出す場合は unknown とする。
明示的な Binding、ブロックをまたぐ深い参照、未観測のコンパイル、例外処理、任意のメソッド呼び出しはこの検査の対象外である。
整数演算は組み込みの意味を仮定する。eval 内部での演算子の再定義、命令列の変換処理自体、実際の戻り値やヒープ全体については保証しない。
eval_scope はメソッド定義の対応を調べる candidate_binding および whole_program の判定とは独立している。

### GEN-01/04/05.W12　明示的な binding とブロックの変数参照

W11 の2つの変数表を、eval 内部を深さ0とする変数表のリストに拡張した。
対象はメソッド内とその配下のブロックで呼ぶ eval(text) および eval(text, binding) である。
直接書いた binding は Kernel#binding の復帰直後に Kernel#eval へ渡された場合に限って扱う。
他の呼び出しや復帰を挟むとこの対応を破棄する。変数に保存した Binding、別の環境を返す独自メソッド、ラムダは対象外である。

メソッドまたはブロックの命令列に限定した :call または :b_call で暗黙の束縛を取得する。
呼び出し元の命令列のハッシュ、ノード ID、可視変数の並び、明示的な束縛の有無を照合する。
Prism に渡すスコープは外側から順に並べる。Lean の EvalScope.run は getlocal と setlocal の深さとスロットを使い、個々の変数表を更新する。
同名の変数が複数の階層に存在するときは最も近いものだけを整数入力として使用できる。隠れた変数は不透明な none とする。

eval_scope.explicit_binding は直接の binding を観測したかを示し、write_depths は書き込み先の深さを示す。
例えばメソッド引数 x とブロック引数 x が重なる二重ブロックでは、深さ2の x を更新しても深さ3のメソッド引数 x は変わらない。
evalScope は任意のモデル整数入力で戻り値と更新後の全変数表を照合する。
呼び出し元は最大16階層、合計64スロットまでとし、条件が満たせない場合は unknown とする。実際のヒープやクロージャの生存期間は証明範囲外である。

### GEN-01/04/05.W13　保存された Binding とメソッド終了後のラムダ

W12 の対象に、ローカル変数に保存された Binding を使う eval(text, env) と env.eval(text) を加える。
作成元は監査対象のメソッドやブロックにある引数なしの binding 呼び出しとする。
Kernel#binding の復帰時にノード ID、ファイル位置、作成元の命令列を照合し、返されたオブジェクトを ObjectSpace::WeakMap で追跡する。
監査処理が Binding を保持し続けないよう、強参照で保存するのは最大1万件の作成元情報と監査内の連番に限定する。
実際の Binding がローカル変数に残っていれば GC 後も同じ記録に対応する。
同じ場所で作られた別のオブジェクトは異なる番号を持つ。dup のように作成を確認できない複製には証明を引き継がない。

監査の eval_scope.binding_origin は作成元位置、instance と returned を記録する。
returned は使用時点で作成元フレームの復帰を観測済みかを表す。binding_mode は argument または receiver である。
receiver の場合はコンパイルイベントのレシーバーと記録したオブジェクトの同一性も検査する。
ローカル変数表は作成元のものを使い、呼び出し元の同名引数から独立させる。
ラムダのブロックは Prism のノード ID と CRuby の命令列を照合する。
Binding の変数参照には取得済みの組み込み実装を使用し、オブジェクト上の同名メソッドを呼ばない。

evalScope は各呼び出しの整数モデルについて、戻り値と全変数表の更新を検証する。
オブジェクトの同一性とフレームの復帰は実行時の観測である。
異なる呼び出しの間に生じた外部変更、GC の正しさ、Binding の複製や任意の式から得た束縛、追加のローカル変数による表の変化は保証しない。

### GEN-01/04/05.W14　保存した Binding に対する連続 eval

`audit-rspec --runtime` は同じ生成元から作った別々の Binding を instance で区別する。追跡した同一個体への呼び出しが複数ある場合、`runtime.eval_chains` に件数、判定と証明ファイルまたは理由を記録する。引数で渡す eval と Binding#eval を混在できる。各回の終了時と次の開始時に見えるローカル名と整数値を子プロセス内で比較し、非整数は一律に空として扱う。比較用の値は出力しない。

`evalChain` は初期整数を変数として、観測した命令列を EvalScope.chain で順に実行した結果が、Prism の式から合成した各回の戻り値列と最終外側フレームに一致することを証明する。毎回の内側フレームは初期化する。外側の配置が一定で、最大16回、式全体で256ノード、観測整数は4096ビットまで。外部更新で境界の値が異なると state_gap、未対応命令や欠落があると incomplete_chain で unknown になる。

境界の一致は観測結果であり、間に書き換えて元に戻した操作、観測対象外の呼び出し、スレッド間の干渉を排除できない。Ruby の演算子再定義、非整数オブジェクトの内部状態、CRuby 全体の意味保存は証明範囲外。再現には `ruby -Itest test/gen_eval_chain_test.rb` を使う。

### GEN-01/04/05.W15　保存した Binding の実測値との照合

追跡した Binding の eval では、コンパイル時の整数入力と正規化した命令を使い、子プロセス内で GenEvalReplay が戻り値、外側の変数、追加されるローカル変数を予測する。整数の加減乗算には観測開始時に取得した組み込みメソッドを使う。評価終了時の実測値が一致した場合に限り、従来の Prism と Lean の翻訳検査に進む。比較用の整数は監査ファイルに含めない。

`eval_scope.runtime_comparison` の matched は観測した入力での一致を表す。return_mismatch は戻り値の相違、state_mismatch は更新後の変数または配置の相違、unavailable は観測の欠落や4096ビットの制限超過などを表す。後者3つは unknown とする。たとえば refine で加算を減算に変えると `x += 2; 42` は戻り値だけでは違いを検出できない。

`EvalScope.chain_append` は2つの成功した命令列が中間フレームを共有するとき、連結実行の戻り値列が各結果の連結に等しく最終フレームも一致することをリスト帰納法で示す。実測との照合は各入力についての差分検査であり、Ruby での全入力における演算子の同値性、再生器自体の形式検証、未追跡の暗黙の Binding や外部副作用には及ばない。

`ruby -Itest test/gen_eval_replay_test.rb` で実命令列と再生結果の差分、範囲外と不正な命令列を検査する。統合テストは `ruby -Itest test/gen_eval_chain_test.rb` で実行できる。

### GEN-01/04/05.W16　暗黙の eval と直接渡した binding の実測照合

W15 の照合を `eval(text)` と `eval(text, binding)` にも適用する。呼び出し元のメソッドまたはブロックに入った時点で取得した環境と、各スコープのローカル変数配置を使う。暗黙の eval では終了時に消える内側の変数は Lean モデル内で検査し、実測では戻り値と外側の変数を比較する。明示的な binding では残る内側の変数も実測する。複数階層の同名変数は最も内側だけが実測対象となる。

`runtime.events[].eval_scope` では、型やフレームが適合した場合にも毎回の実測一致を確認してから Lean の証明を再利用する。同じ式でも refine により演算の意味が変わると return_mismatch または state_mismatch となる。実測の対象は観測した呼び出しに限る。呼び出しをまたぐ evalChain は引き続き生成元を追跡した保存済み Binding が対象である。

### GEN-01/04/05.W17　未実行の eval 候補の翻訳検査

`audit-rspec --app APP --out OUT` の `audit.json` に `eval_frame_candidates` を追加した。静的に列挙できた eval 本体ごとに、ファイル・行・ノード番号・ソースと候補の SHA-256 を記録する。静的検査はアプリや候補を実行しない。実行を伴う比較は `--runtime` 指定時のみ行う。

Prism で構文と変数の参照先を調べ、呼び出し元と同じ順序で変数を宣言したブロックを階層ごとに作り、CRuby でコンパイルする。各階層の変数表を照合してから本体の正規化命令列を Lean の EvalScope.run に渡す。外側で読み出す変数は integer_inputs に列挙し、整数演算を仮定する。ほかの入力は空スロットとして抽象化する。evalScope はこのモデルで戻り値と更新後の各フレームが式の翻訳と一致することを示す。

- model_status が proved でも、未実行の Ruby コードに対する status は unknown のまま。実際の eval の判定は runtime.events の eval_scope に記録する。
- instruction_comparison は実行記録がなければ unobserved、比較材料が不足すると unavailable。内側の変数表と正規化命令列のダイジェストを同一箇所・同一候補の全観測と照合し、matched または different を記録する。完全な ISeq バイナリの同一性や全入力での動作を保証するものではない。
- 外部の Binding、対応外の構文、合成時に再現できない変数表は unknown。候補は16 KiB、フレーム全体は64スロット、式は256ノードまで。動的に生成され列挙できない文字列はこの一覧の対象外。

再現には `ruby -Itest test/gen_eval_static_test.rb` を使う。条件分岐の片側だけを実行する例、外部環境、未対応の構文、変数の隠蔽を含む実命令列との比較を検査する。

### GEN-01/04/05.W18　分岐の選択と eval 本体を結ぶ証明

`units[].dynamic[].selected_eval` は、有限個の候補をもつ eval についてソースの選択条件と本体の実行結果を結ぶ。候補を SHA-256 で対応付け、Lean 内では選択した文字列のバイト列を比較して実行する命令列を決める。条件と本体が同じ整数引数を読む場合は同じ Lean 変数を使う。候補ごとの整数入力の射影は eval_frame_candidates の integer_inputs に記録する。

- selectedEval はどの入力でも、少なくとも一つの経路条件が成立し、その経路の文字列、戻り値、更新後のフレームが選択結果と一致することを示す。pathsCover、astTranslation、sourceBytes を使う。model_status がこのモデルの判定を表す。
- selectedEvalReplay は GuardVM.replay が返した経路条件が成立するとき、その出力バイト列も同じ selectedOutcome を満たすことを replaySound から導く。replayComplete が成立する経路の存在を保証する。再生の証明が生成できなければ replay_status は unknown とする。
- 本体の一つでも証明がない場合は incomplete_candidates、真偽値の条件変数を整数として読む場合は input_type_conflict、引数以外の外側の値が必要な場合は non_parameter_input で結合を見送る。最大32経路、バイト列を表す Lean 式合計16 KiB、証明全体512 KiBまで。

本体は W17 の合成ブロックである。実際の eval と合成ブロックの普遍的な同値性、再定義された演算、例外や副作用のある任意の Ruby コードの動作は証明していない。selected_eval.status は unknown を維持する。再現テストは `ruby -Itest test/gen_eval_selection_test.rb`。

### GEN-01/04/05.W19　共有メモリと Mutex の反例の到達性

`thread_schedules[].result.trace_certificate` と明示モデルの `schedule.trace_certificate` に反例の再生証明を記録する。Lean の TraceWitness.run はモデルの各スレッドの先頭から命令を消費し、記録と次の命令が一致しないと停止する。reachableWitness は指定した順序での実行が成功し、最終メモリが報告値と一致し、次のいずれかが成立することを示す。

- deadlock では各参加者の次の命令が対応する Mutex の取得であり、次の参加者が所有しているため前進できない。参加者以外のスレッドが動ける部分デッドロックも含む。従来の noFirstAdvance は待ち順序に関する別の証明である。
- stale_write では最後に書いた変数の版が読み取り時から変化していた。値が同じでも書き込みは版を進める。

Ruby の再生でも元の命令順と待ち先、古い値を書いた変数を照合する。制御した Ruby スレッドで try_lock を使い、実際に無期限に待たせることなく所有者と競合を確認する。テストは `ruby -Itest test/gen_trace_witness_test.rb`。抽出モデルから実際のアプリへの意味保存や全スケジュールの検証は範囲外。対象は lock、unlock、read、inc、write、add からなる最大32スレッド、計1024命令、256ステップまでの反例。DB トランザクションとの混合など対象外の反例はこの証明では unknown となる。

### GEN-01/04/05.W20　DB の確定値と Mutex の待ち循環

`audit-rspec --model FILE` でトランザクションを含む待ち循環または確定値の合計制約違反が見つかると、schedule.transaction_certificate と schedule.sqlite_replay に独立した判定を記録する。Mutex 専用の trace_certificate と replay の判定は維持する。

Lean の TraceWitness.step は単一の書き込み所有者、確定値、未確定値、セーブポイントを持つ。begin、db_add、savepoint、rollback_to、release、commit、rollback に対応する。rollback_to は復元したセーブポイントを取り除く。rollbackPreserves と commitPublishes は任意の成功した各遷移に対する確定値の性質と所有権の解除を示す。reachableWitness は指定された命令順での到達性、確定値、所有者、未確定値、および待ち循環か合計制約違反を検査する。

SQLite の再現には一時ファイルとスレッドごとの接続を使用する。BEGIN IMMEDIATE で書き込み権を確保し、待ち時間をゼロにして別接続の BEGIN IMMEDIATE または UPDATE が BusyException となることを調べる。Mutex は try_lock を使用する。別の読み取り接続で確定値を、所有接続で未確定値を照合する。実際に無期限の待機を発生させず、競合を確認する。sqlite3 が利用できなければ blocked とする。

テストは `ruby -Itest test/gen_transaction_witness_test.rb`。明示した有限モデルと一時 SQLite DB の比較であり、任意の Rails コードからの抽出、他の分離レベル、実運用 DB のロック方式、ジョブの配送は証明範囲外。

### GEN-01/04/05.W21　コミットとジョブ配送の実行記録

`audit-rspec --model FILE` で jobs があるとき、schedule.delivery_witness は一つの実行順について元のスレッド命令列と障害の選択を Lean で再生する。探索で消失、効果の重複、配送未完了が見つかった場合はその反例を使う。探索が checked の場合は実行可能な障害を優先して一つの実行順を選ぶ。この標本は全経路に対する保証を与えない。

deliveryWitness はコミット済み DB、各ジョブの状態、効果回数と報告された事象の一致を検査する。トランザクション中の登録を保留し、セーブポイントの復元でも保留分を戻す。Delivery.onceBound は初期効果回数が1以下のとき、once の効果関数を任意の結果列に適用しても1以下となることを示す。これは再試行が必ず完了するという証明ではない。

sqlite は同じ実行記録を一時 SQLite DB と Ruby 子プロセスで再現する。コールバックは一時テーブル、outbox は永続テーブルで管理する。登録意図の記録と正常終了時の観測記録は配送には使わない。公開前または効果記録後かつ応答前に exit! 73 で終了し、後続の処理は新しいプロセスで実行する。DB とキュー、効果の全結果が一致した場合に限り reproduced とする。

対象は単一書き込みモデル、最大32ジョブ、32スレッド、計128命令。SQLite 再現では終了障害8回まで、別の処理が書き込み中のトランザクションに割り込む場合は unknown。実際の Active Job アダプターや外部サービスの配送、任意のプロセス障害、無限の実行に対する保証は含まない。再現テストは `ruby -Itest test/gen_delivery_witness_test.rb`。

### GEN-01/04/05.W22　Active Job の再配送と確認応答の条件

`schedule.delivery_witness.sqlite.active_job` は、隔離した Ruby 子プロセスで Active Job の test アダプターを使った実測結果を記録する。初回の処理時に perform_later で作成したシリアライズ済みデータを SQLite に保存し、再起動後も同じデータを ActiveJob::Base.execute に渡す。perform 内で記録した引数、処理順、結果の指定、ジョブ ID を照合する。attempts は実行回数、job_ids は異なる ID の数である。呼び出しがなければ unobserved、依存がなければ blocked とする。テスト専用ジョブを使い、アプリの任意のジョブは実行しない。再配送の順序と障害の発生時点は検査側が制御する。

Lean の Delivery.stream は、公開済みの単一ジョブについて、有限モデルと同じ nextPhase と effect を使って無限の結果列の各時点を定義する。重複抑止がある場合、stableAck は retry または crash が有限回続いた後に ok になれば、それ以降は確認済みで効果は1回であることを示す。ackRequiresSuccess は確認済みなら過去に成功が存在することを示す。endlessRetry、endlessCrash、permanentDrop は再試行の無限継続、効果記録後の無限の障害、成功前の破棄による未完了を示す。実際のスケジューラーが成功機会を与えるか、外部ブローカーが配送するかは未証明である。

再現には `ruby -Itest test/gen_delivery_witness_test.rb` を使う。異なるジョブをまたぐ再起動と、障害だけで確認済みになると主張する誤った証明の拒否を含む。

### GEN-01/04/05.W23　独自マッチャーの番号付き引数とローカル変数

RSpec::Matchers.define の match で番号付き引数 _1 と明示したブロックローカルを扱う。Prism が使用順で収集したローカル変数と、CRuby が先頭に引数を割り当てた変数表を照合する。description、failure_message、failure_message_when_negated は各1回まで許容し、監査では unmodeled_hooks として記録する。これらのフックの動作や副作用は証明しない。

一般化用の自動述語抽出でも同じ DSL の検査を使用する。整数と真偽値を扱う式の前にローカル変数への代入がある場合、評価順に式を代入し、最後の真偽値を取り出す。複数文では64文まで、式展開後に1024ノードまでとする。引数の書き換え、外部変数の更新、未知の呼び出しを含む式は対象外。match_when_negated がある場合は監査で別々に扱い、自動述語抽出での単純な否定を行わない。

Ruby 3.4.13 と RSpec Expectations 3.13.6 の実測では match の it が引数を配列で受け取ったため、_1 と同じ変数として扱わない。再現には `ruby -Itest test/gen_matcher_dsl_test.rb` を使う。joint_realization の例は一般化候補を明示して検査する。

### GEN-01/04/05.W24　独自マッチャーの否定と別名

実行時の `not_to` と `to_not` では、定義済みの `match_when_negated` を優先する。否定別名を通るごとに呼び出しの向きを反転し、観測には元の動詞を残す。整数式に変換できない独自否定は未対応として扱う。読み込まれたブロックの位置と命令列をファイルの再コンパイル結果と照合する。外部の可変状態や任意のメソッド呼び出しの等価性は保証しない。

`ruby -Itest test/gen_matcher_negation_test.rb` で正負の条件が補集合にならない例、別名、未対応の否定、読み込み後の同じ位置の変更を検査する。合成した5例で OpenCode Go の候補 x + 1 から元の期待値への含意と逆向きの反例を Lean で確認した。証明対象は抽出した整数モデルに限る。

既知の制限として、保存後に期待値の述語を差し替えると GenJoint.verify が古い Lean ソースを再利用する場合がある。変更した入力では元の RSpec から再生成すること。

### GEN-01/04/05.W26　条件分岐のある独自マッチャー

`satisfy`、`match`、`match_when_negated` の if / elsif / else、unless / else、三項演算子を扱う。条件と両方の枝が対応済みの純粋な真偽式の場合に限り、条件を C、各枝を A と B として (C ∧ A) ∨ (¬C ∧ B) に変換する。unless では枝を入れ替える。未実行の枝も解析し、else の省略、複数文の枝、非真偽値、未知の呼び出しは拒否する。分岐の展開は1,024ノードまで。

`test/gen_satisfy_test.rb` は整数 -16 から 16 で実際の RSpec と比較する。`test/gen_matcher_negation_test.rb` は7例で候補 x + 1 と抽出した述語を照合する。Ruby 実装全体の等価性は unknown のまま。

### GEN-01/04/05.W27　case / when の順序と範囲

整数・真偽値の比較対象を持つ case と、比較対象を省いた真偽式の case を述語に変換する。when 内の複数条件は論理和で結び、最後の枝から順に条件式を組み立てる。例えば先に 1 を受理し、後で -2..2 を拒否する場合、1 では最初の枝が選ばれる。整数範囲は終端を含む場合と含まない場合、始端または終端を省略した場合に対応する。

各枝と else に対応済みの真偽式を1つずつ要求する。未対応の条件や枝、else なし、任意オブジェクトの === は推測で補わない。標準の整数・真偽値・範囲演算を前提にする。Lean の対象は変換後の述語であり、CRuby の case 命令全体の等価性は未証明。

### GEN-01/04/05.W28　マッチャー内の補助メソッド

実行時抽出で RSpec::Matchers.define 直下の def を扱う。マッチャーの特異クラス、定義位置、実行中の命令列と再コンパイル結果を照合する。通常の必須位置引数を呼び出し元で評価し、新しい局所環境に束縛する。補助メソッドは整数または真偽値を返せる。呼び出し元の変数を暗黙に引き継がない。

対象は同じ定義内のレシーバーを省略した呼び出しである。再帰、未対応の副作用、動的な置き換えを検出した場合は抽出しない。定義数は32、展開する呼び出し数は128まで。実行時抽出が成功しても、独立した audit-rspec の呼び出し先・命令列全体の意味保存は unknown のままである。

### GEN-01/04/05.W29　補助メソッドの呼び出し記録

audit-rspec --runtime はマッチャー個体の特異メソッドへの Ruby 呼び出しを matcher_helper_call として記録する。アプリ内の呼び出し元と定義位置、ファイルの生バイト SHA-256、呼び出し時点で取得できた命令列のダイジェストを残す。必須位置引数のみで、32個以下かつ全値が256ビット以下の整数である場合だけ引数を記録する。

静的な units[].methods の matcher_name、name、location、iseq_digest と呼び出し記録を照合できる。未実行の定義には呼び出し記録がない。再定義や並行変更の可能性があり、TracePoint でのメソッド検索だけでは実行中のフレームの同一性を証明できない。semantics は unknown を保持する。別名、C 実装、アプリ外の呼び出しは対象外。

### GEN-01/04/05.W30　解決済みの補助メソッド呼び出し

`ruby tools/gen_helper_call.rb spec/example_spec.rb calls.lean` で新規ファイルに出力し、`lake env lean calls.lean` で検査する。出力の edges が対象の一覧である。生成だけでは証明成功を意味しない。対象が0件なら unknown で終了コード1を返す。

RSpec::Matchers.define 直下の def 同士について、呼び出し元が引数スロットを直接渡し、戻り値と整数式を比較する形を扱う。対象は必須位置引数と、局所代入を含む対応済みの整数計算である。Prism の引数順と CRuby のロード順を別々に読み、putself、送信先の名前、引数個数、FCALL と ARGS_SIMPLE、leave を確認する。GenHelper.pushArgs_order と GenHelper.call_preserves が、解決済みの呼び出しモデルで引数の順序、独立した局所環境、復帰後の比較を保証する。

W29 の監査例では above から distance への辺について helperCall0 が全整数環境で成立する。モデルでは整数演算と呼び出し先を固定する。動的ディスパッチ、外側の match からの呼び出し、CRuby 全体の正しさは未証明。audit-rspec のステータスは変更しない。

### GEN-01/04/05.W31　マッチャーから補助メソッドへの呼び出し

W30 のコマンドは edges に加えて blocks に対象ブロックを出力する。match と match_when_negated の両方について、補助メソッドの真偽結果を返す形と、整数の戻り値を局所変数に保存して比較する形を扱う。引数は実際値または外側の必須引数の直接参照に限る。平坦化した環境は内側の引数、内側の局所変数、外側の引数の順に並ぶ。Prism の変数名・深さとは別に、YARV の WC_0 と WC_1 のオフセットからロード順を復元する。

GenHelper.relay_preserves は解決済みの呼び出しから戻った後に呼び出し元の環境が保たれることを示す。GenHelper.stored_preserves は保存先を更新し、再ロードした値を比較する。生成した matcherBlock 定理はこのモデル上の全整数環境を対象とする。実行時ディスパッチ、RSpec 自体の制御、例外や外部状態は未証明。blocks にないブロックを証明済みと解釈しない。

### GEN-01/04/05.W32　実行記録と補助メソッドの証明の対応

`ruby tools/gen_helper_call.rb APP/spec/example_spec.rb calls.lean APP audit.json` で W29 の監査ログを指定し、`lake env lean calls.lean` で検査する。監査全体の判定とは独立に、実行した RSpec が正常終了し、ログに欠落フラグや記録エラーがない場合に限る。対象ブロックと補助メソッドのパス、生バイト SHA-256、命令列のダイジェスト、位置を照合する。同じ例・スレッド・マッチャーの呼び出しを順に集め、ブロック本体の終了ごとに、引数の順番と呼び出し元の行を確認する。同じ例内の反復呼び出しも個別に扱う。

出力の observations は監査 events の添字、blocks の添字、生成した定理名と例の ID を記録する。observedCall は解決済み整数モデルの返り値と観測した真偽値の一致を検査する。生成だけでは返り値の一致は確定しない。ログの完全性・真正性、実行中のメソッド再定義がないこと、未観測のディスパッチは証明しない。対象名で照合できない呼び出しがある場合は unknown とし、出力を作らない。

### GEN-01/04/05.W33　補助メソッドの復帰と途中結果

W32 のログ付き生成には、復帰情報を含む新しい audit-rspec --runtime のログを使う。古いログは unknown になる。matcher_helper_call の return.lookup は、呼び出し開始時と復帰時の UnboundMethod と命令列の同一性を比較する。same は両時点の一致、changed は変更、removed は削除を表す。復帰情報がない場合や一致しない場合、観測定理を生成しない。途中で差し替えて元に戻す操作の不在までは保証できない。

復帰を Fiber ごとのスタックで対応付ける。return.value は真偽値または256ビット以下の整数に限定する。observedHelper は各補助メソッドの入力に対するモデル上の計算結果と観測値を照合する。例えば差が負かどうかを調べるマッチャーで -2 を -3 に差し替えると、真偽結果が同じでも Lean が途中結果の証明を拒否する。実行中の再定義や削除は実際の RSpec で回帰検査する。

### GEN-01/04/05.W34　実行途中の差し替えと復元

W33 の開始・復帰時点の照合に加え、実行中の補助メソッドがある間に CRuby が発行する singleton_method_added、singleton_method_removed、singleton_method_undefined の Ruby と C の呼び出しを観測する。変更するスレッドが別の場合も、同じ特異クラスの実行中のメソッドを確認する。別名のメソッドを追加しても対象の定義が変わらなければ継続する。

途中の不一致は return.intermediate に changed または removed として残す。復帰時に同一の定義に戻っていれば return.lookup は restored になる。復元済みでも観測定理の生成を拒否する。mutation_watch のない古いログは再取得する。監視は通知時点の検索結果に依存し、通知されない変更や通知処理中の競合、全実行にわたる動的ディスパッチの正しさは保証しない。

### GEN-01/04/05.W35　SQLite WAL の古い読み取りと再試行

`ruby tools/gen_wal.rb model.json NEW_OUTPUT_DIR` は一時的な SQLite ファイルで2接続の競合を再現し、report.json と wal.lean を出力する。入力例は次の通り。

```json
{"db":{"a":8,"b":2,"c":4},"invariants":[[["a","b","c"],14],[["a","c"],12]],
 "threads":[[["begin"],["db_add","a",-5],["db_add","c",5],["commit"]],
            [["begin"],["db_add","a",2],["db_add","a",1],["db_add","c",-3],["commit"]]]}
```

2番目の接続が先にスナップショットを取得する。1番目がコミットした後も2番目の読み取り値が変わらず、書き込みで SQLITE_BUSY_SNAPSHOT (517) が発生することを確認する。ロールバックして最新値を読み直し、同じ増減を再試行する。未確定値が別接続から見えないことも調べる。対象は最大64行、各取引1〜64回の整数加算で、途中値も符号付き64ビットの範囲に制限する。

violations はコミットと不変条件の添字の組で、どちらも0から始まる。上記の 5 と -3 をそれぞれ 6 と -4 に変えると、最終値は同じでも最初のコミットで両条件に違反する。正常再現は終了コード0、違反・不明・依存不足は1。違反時に certificate.status が proved なら、違反を示す反例が証明されたことを表す。

GenWal.stale_retry は版番号モデルでの拒否と再試行を扱う。GenWal.all_commits は対象キーの増減合計が各取引でゼロなら任意の有限コミット列の各時点で総和が保たれることを示す。実測する順序は上記の1通りであり、SQLite 自体の実装や任意の SQL の意味保存、再試行の終了性は未証明。

### GEN-01/04/05.W36　両コミット順と行ごとの上下限

W35 の入力に `"bounds":{"a":[3,11],"c":[1,9]}` を追加すると、SQLite の一時ファイルを分けて2通りのコミット順を再現する。上下限は端点を含む。初期状態が範囲外の場合や、いずれかの順で途中の加算が符号付き64ビットを超える場合は入力を拒否する。bounds を省略した場合は W35 と同じ順序だけを調べる。

reverse は逆順の記録で、bound_violations の各要素は [順序, コミット位置, 行名, 観測値]。順序0は入力順、1は逆順。コミット位置は0から始まる。W35 の例で2番目の取引の増減を +5、+1、-6 とし、`"bounds":{"c":[0,20]}` を指定すると、両順の最終値は [9,2,3] だが逆順の最初に c が -2 となる。

GenWal.any_order は有限の整数加算取引列について、各取引の行ごとの純増減を求め、減少分だけの合計と増加分だけの合計から全順列の全コミット時点の上下限を証明する。生成する safeRow 定理と実測は入力の2取引を対象とする。取引内の未確定値や、読み取った値により処理が分岐する SQL は対象外。

### GEN-01/04/05.W37　再試行時に条件を読み直す取引

`guards` は各取引の更新前に評価する条件を2個指定する。条件は [行名, 比較演算子, 整数] で、比較には >=、>、<=、<、==、!= を使える。片方を null にすると常に実行する。条件を満たせば取引内の全加算を行い、満たさなければ全加算を見送る。条件を指定した場合は bounds の有無によらず両順を実測する。

```json
{"db":{"a":8,"b":2,"c":4},"invariants":[[["a","b","c"],14]],
 "bounds":{"a":[0,8]},"guards":[["a",">=",5],["a",">=",6]],
 "threads":[[["begin"],["db_add","a",-5],["db_add","c",5],["commit"]],
            [["begin"],["db_add","a",-6],["db_add","b",6],["commit"]]]}
```

比較は SQLite の SELECT で行う。条件付き取引では見送りも含めて版管理用の行を更新する。この行への書き込みで競合を再現するため、読み取り専用の取引が必ず競合するという意味ではない。decisions は先行取引、古いスナップショットでの後続取引、ロールバック後の再試行の順に判定を記録する。例ではどちらの順も [true,true,false] であり、最初に確定した引き出しだけが反映される。

GenWal.guarded_retry は現在の状態で条件を評価し直す版番号モデルを扱う。guarded_total は対象行の増減合計がゼロなら条件にかかわらず総和を保存する。guarded_debit は残高が引き出し額以上のときだけその額を引く場合の非負性を証明する。条件付きでは固定増減量向けの any_order は適用しない。任意の SQL、行間比較、取引途中での分岐、再試行の終了性は未証明。

### GEN-01/04/05.W38　行間比較と複合条件

W37 の比較の右辺に `["row","b"]` を置くと同じスナップショットの b 行を読む。二項の and / or と単項の not を深さ8、全31ノードまで入れ子にできる。例えば `["and",["a",">=",5],["not",["a","<=",["row","b"]]]]` は a が5以上かつ b より大きいときだけ更新する。a が8のままでも別取引で b が2から8になれば再試行時に見送る。

行番号と数値をバインドし、条件全体を1回の SQLite SELECT で評価する。Ruby での事前検査と Lean の判定式も生成する。整数下限を AND では強い方、OR では両枝で保証される弱い方にまとめる。その下限が引き出し額をカバーするとき、GenWal.funded_guard を使って非負性を証明する。実測した真偽値が一致することだけから全入力の安全性を推論しない。

対象は NULL のない整数行に限る。条件は取引の各試行の更新前に評価する。途中で状態が変わる複数の分岐や、任意の SQL の意味保存は対象外。

### GEN-01/04/05.W39　取引内の分岐と未確定値の読み取り

W35 の取引内で db_add に加えて `["db_if", 条件, 真の操作列, 偽の操作列]` を使用できる。条件は W38 と同じ形式を使う。両方の操作列に空配列や別の db_if を指定できる。取引ごとに未実行の枝も含めて64操作、分岐は8段まで。例えば次の操作を使うと、それ以前の加算結果を同じ接続で読んでから更新する。

```json
["db_if", ["a","<",["row","c"]],
 [["db_add","a",1],["db_add","c",-1]],
 [["db_add","a",-1],["db_add","c",1]]]
```

分岐のある入力は版管理行を使い、両コミット順で検査する。branches は確定順に各取引で実際に評価した条件の真偽を並べる。外側の guards で見送った取引の記録は空になる。GenWal.runPlan は直前の更新を反映して次の分岐を選択し、path0 と path1 が SQLite の経路を照合する。各枝の連続した加算群がそれぞれ対象行の合計を保つ場合、GenWal.plan_preserves から全整数初期状態での総和保存を示す。これは十分条件であり、別の群の増減と相殺するものには適用しない。

取引開始時の競合は版管理行への書き込みで再現する。実行は固定した2接続であり、任意の SQL や分岐内の例外、分岐途中の障害復旧は未証明。

### GEN-01/04/05.W40　分岐内での書き込みプロセス終了

W35〜W39 の入力に `"crash_after":[3,2]` を追加すると、入力の取引0では3回目、取引1では2回目の db_add 直後、コミット前に書き込み子プロセスを終了する。片方を null にするとその取引での終了を省く。両方のコミット順を検査する。回数は実際に選ばれた枝で数え、版管理行は含めない。指定地点に到達できなければ unknown を返す。

子プロセスは一時 SQLite ファイルで取引を開始し、終了直前の行を標準出力に書いて exit! 73 で終了する。親プロセスは別の読み取り専用接続で確定値を確認し、先頭から取引をやり直す。crashes の before、pending、recovered は開始時、終了直前、再接続時を表す。親の監視接続は開いたままにする。

GenWal.writes_correct は分岐ごとに選ばれた操作列と実行結果の等価性を証明する。GenWal.crash_retry はコミットだけが変更を公開するというモデルに基づく。生成する reached、recovery、replay は終了地点への到達、実測した3状態、再実行を照合する。これらは SQLite 自体のクラッシュ耐性や、停電、ディスク障害、コミット応答喪失時の再実行の安全性の証明ではない。

### GEN-01/04/05.W41　コミット後の応答喪失と再送

W35 のモデルに `"lost_ack":["request-a","request-b"]` を追加する。取引ごとに異なる空でないキーを指定する。通常の WAL 競合再現とは別の一時ファイルに、行の更新、版番号、依頼キー、内容、判定、分岐列、確定時の行を同一取引で記録する。各取引を実行する子プロセスは COMMIT 後に応答を返さず exit! 75 で終了する。

両順で各依頼を直後に再送し、後続取引のあとに先行依頼をもう一度送る。receipts の rows は現在の値、reply.rows は保存した応答時の値である。同一キー・同一内容なら保存した見送りを含めて応答を再利用し、内容が違えば拒否する。再送時に判定をやり直さない。業務の更新を行った回数は revision で確認する。見送りを確定した場合も版番号は増える。

GenWal.lost_ack、duplicate、other_key、different_payload は、状態と処理済み記録を原子的に保存し、キーを保持するモデルを扱う。receipt 定理は6回の再送で行、版番号、応答を照合する。キーと内容はモデル内で識別番号に抽象化する。実験の対象は一時 DB 内の処理であり、外部サービスの副作用や、処理済み記録を削除した後の再送は保証しない。

### GEN-01/04/05.W42　別 DB への配送と確認応答の再送

W41 の lost_ack に加えて `"outbox":true` を指定する。送信側は業務更新、処理済み記録、送信待ちの本文を同じ SQLite 取引で保存する。受信側は独立した SQLite ファイルを使用し、依頼キーと本文、受信した行のスナップショット、実行件数を原子的に記録する。見送りも配送するが、実行件数は増やさない。

受信処理を子プロセスで行い、受信側の確定後、送信側の確認前に exit! 77 で終了する。送信側の未確認行を再読し、同じキーと本文なら受信側の更新を省略する。別の本文への差し替えは拒否する。送信側では同じ確認操作を2回行い、2回目の変更が0行であることを検査する。delivery は送信順に、確認前後の未確認件数、受信済み件数、実行件数、受信側の現在値を記録する。

GenWal.repeat_delivery は同じ内容の任意の正の回数の連続配送、ack_twice と ack_other は確認の冪等性と他のキーへの非干渉、retry_ack は受信後に照合したキーの確認を扱う。実測は各送信順で先頭の未確認行から処理する。外部 API の副作用、順序を入れ替えたスナップショットの上書き、ネットワーク障害下の最終的な到達は未証明。

### GEN-01/04/05.W43　スナップショットの逆順配送

W42 の outbox を有効にすると、各コミット順について、確認前の送信 DB を VACUUM INTO で複製し、順方向の delivery と逆方向の reordered を別の受信 DB で再現する。送信時に版番号を本文に含め、受信時に現在の版より新しい場合だけ全行を置き換える。古い版でも未処理のキーなら受信済みとして記録し、実行件数には見送り以外の依頼を1回ずつ加える。source_revision は届いた版、revision は反映後の版を表す。

GenWal.no_regression は更新後の版が下がらないこと、GenWal.projection_perm は単一の送信元で各版の全行が一意に定まるとき、任意の有限配送列を並べ替えても最大版のスナップショットが同じことを示す。具体的な deliveryLate 定理は逆順での再配送、受信件数、版、行、確認操作の実測を照合する。差分だけのメッセージ、複数送信元の競合、順序依存の外部処理には適用しない。

### GEN-01/04/05.W44　差分配送と欠けた版の再開

W43 の入力で `"outbox":"delta"` を指定すると、送信側は変更した行の添字と増減量だけを版番号・実行可否と一緒に保存する。添字は初期行の並びに対応する。受信側は版を飛ばして適用せず、欠けた版が届いた時点で連続する差分をまとめて反映する。見送った依頼も空の差分で版を進める。received は永続化した件数、effects は反映済みの実行件数。受信後にプロセスが終了しても、再送で同じ差分を二重に加算しない。

GenWal.delta_perm、delta_duplicate、replay_complete は、固定した有限ログについて、受信順の変更と重複が結果を変えず、全版の受信後はログを順に実行した状態と一致することを示す。生成する patch…Rows と delivery… は2件の実行について各差分と要求の結果、受信状態、確認件数を照合する。単一の送信元で版は1から連続し、同じ版の本文は一意とする。欠けた版が必ず届くこと、SQLite 自体の正しさ、複数送信元間の分散合意は未証明。

### GEN-01/04/05.W45　再送と到達保証

W44 の差分配送で `"attempts":["drop","lost","ok","drop","ok"]` を指定すると、独立した送受信 DB で新しい版から再送する。1〜64回の各試行で drop は送信失敗、lost は受信コミット後の確認喪失、ok は受信と確認の成功を表す。送信待ちが空になった後の試行は状態を変えない。各試行後の行、反映版、実行件数、受信件数、未確認件数を Lean と照合する。試行を使い切った時点で未確認の依頼があれば、行が一致しても配送完了は unknown。既知の不変条件違反は violated のまま報告する。

GenWal.retry_length は残件数、retry_keeps は依頼が未確認か受信済みのいずれかであること、retry_delivers は十分な成功回数による全件受信を示す。retry_eventually と retry_converges は、任意の時点以降に必ず次の ok の機会があると仮定し、固定した任意の有限キューがいずれ空になり、その後も全版の反映結果が送信順の実行と一致することを示す。実際のネットワークがこの仮定を満たすかは未証明。永続的な通信断や無限の新規流入には適用しない。SQLite の実験は2件の両コミット順を対象とする。

### GEN-01/04/05.W46　eval の分岐条件に現れる整数の加減算

整数の仮引数に対する加減算と括弧を、比較や Range#cover? の条件で扱う。各演算の片側が整数リテラルの場合に、候補抽出では結果の半開区間を入力の区間に戻す。たとえば `10 - (x + 2) <= 3` の成立条件は `x >= 5`。定数から引く場合、下限と上限を交換し、整数の端点を1だけ調整する。複数の自由変数を含む演算や、動的なメソッド呼び出しはこの変換の対象外。

ソース側の条件式と Prism 木は元の加減算を保持する。命令列側は opt_plus、opt_minus と特殊化なしの send を処理し、GuardVM.replay はスタック上の型で整数加算とバイト列連結を区別する。生成された replayComplete、replaySound、outputUnique は抽出したメソッドの入力型と標準演算の意味を前提に eval に渡すバイト列を照合する。実行時は Integer#+ と Integer#- の呼び出し先も観測する。コンパイラ全体の正しさや eval 本体の任意の副作用は証明範囲に含まれない。

### GEN-01/04/05.W47　整数の一次式と乗算命令

比較の両辺をそれぞれ解析し、同じ整数引数 x と定数からなる式の差を a*x+b にまとめる。加減算、括弧、定数式との乗算、範囲判定に対応する。たとえば `-3 * (x + 1) < x * 2 - 10` から `x >= 2` を得る。係数がゼロでも入力の型を観測できるよう x < 0 とその否定で全域を分け、どちらも同じ結果を選ぶ。変数同士の積、異なる仮引数の混在、動的な呼び出しを含む式は対象外。

GuardVM.positiveCut と negativeCut は任意の整数係数、定数項、入力、しきい値について、係数の符号に応じた区間境界の丸めを証明する。負の係数では Lean の除数を正に直し、Ruby の床除算と対応させる。候補から独立したソース式と命令列の再実行では、元の乗算順序を保つ。opt_mult と特殊化なしの send、実行時の標準 Integer#* を扱う。Prism や CRuby の実装自体、標準演算を差し替えたプログラムの意味は証明していない。

### GEN-01/04/05.W48　負の除数と整数の床除算

整数の分岐条件で、ゼロ以外の整数リテラルによる / を扱う。一次式と組み合わせた商、入れ子の商、比較の右辺にある商、Range#cover? も対象とする。たとえば `(2*x + 1) / -3 < -2` は x が3以上のときに成立する。候補抽出では各段の一次式と除算を外側から逆にたどり、半開区間の境界を整数のまま求める。異なる商同士の比較、変数による除算、ゼロ除算の例外経路は未対応。

GuardVM.positiveQuotientCut と negativeQuotientCut は整数の商がしきい値未満になる条件を証明する。負の除数 d では Lean で (-x) / (-d) を計算し、Ruby と同じく負の無限大方向に丸める。命令列側では opt_div と特殊化を無効にした send を扱い、GuardVM.replay はスタック上で除数がゼロなら none を返す。実行時には Integer#/ の呼び出し先を確認する。証明範囲は標準の整数演算と抽出した eval 引数の選択まで。

### GEN-01/04/05.W49　周期的な分岐と剰余

`(2*x + 1) % -5 < -2` のような条件は、入力の連続した一区間に収まらない。候補には `x | * 2 | + 1 | % -5 < -2` として入力、演算順序、比較境界を記録する。GenGuardProjection は演算子と整数リテラルだけを読み取り、観測時には保存した組み込み演算で真偽を計算する。入力値は監査結果に記録しない。代入によって入力が変わった場合は以前の条件を破棄する。

候補の一意性は各演算結果を整数とみなして検査し、sourceSelection が演算結果とソース式の関係を証明する。GuardVM.replay では opt_mod と通常の send を扱う。positiveRemainder と negativeRemainder は正負それぞれの除数 d について、余り r の範囲と d × 商 + r = 入力を示す。d が負なら d < r ≤ 0 となる。ゼロ除算、変数の除数、異なる剰余式同士の比較は未対応。証明は標準の整数演算を仮定し、独自実装への差し替えは実行時に別途検査する。

### GEN-01/04/05.W50　複数の整数引数と異なる剰余式の比較

`x % 3 < y % 5` のような比較を単一の入力区間に戻せない場合、候補に両辺の差を表す式木を保存する。式木の葉は仮引数と整数定数で、演算は加減算、整数リテラルとの乗算、ゼロ以外の整数リテラルによる除算・剰余に限る。実行時はこの木を検査してから、保存済みの組み込み演算で各引数を評価する。どの引数でも再代入があれば、その引数を含む古い条件を取り除く。従来の単一引数の条件形式も読み込める。

GuardVM.differenceCuts は任意の整数2個について、6種類の比較を差と0、1の比較で表せることを示す。uniqueCandidate は抽象化した整数条件の分割を、sourceSelection は元の式が選ぶ候補との一致を、replayComplete と replaySound は引数の型を仮定した命令列の再実行とソースの対応を検査する。変数同士の乗算、変数の除数、型の異なる比較はこの拡張の対象外。

### GEN-01/04/05.W51　整数変数同士の積と二乗

W50 の式木で、乗算の両側に式を置けるようにした。たとえば `(x+y)*(x-y) >= x*y` では左右の積をそのまま保持し、比較結果から eval の候補を選ぶ。標準の整数演算を前提に、候補を選ぶ式、Prism から得たソース式、実際の命令列の再実行を照合する。一般の非線形方程式を解く機能は含まない。任意のメソッド呼び出し、セーフナビゲーション、変数による除算・剰余は引き続き対象外。

GuardVM.Calculates は位置と長さを指定した命令列の区間について、整数定数、整数のローカル変数、加減乗算から結果を導く関係を定義する。Calculates.replay_correct は、その導出が存在すれば、当該区間を実行した結果が、元のスタックに結果を一つ積み、直後の命令から再開した場合に一致することを示す。後続の命令、分岐ヒント、残りの実行ステップ数、元のスタックは任意。各メソッドの実際の命令列については従来どおり replayPath、replayComplete、replaySound で別途検査する。Ruby コンパイラの全出力にこの導出が存在することは未証明。

### GEN-01/04/05.W52　変数を除数に使う eval とゼロ除算

`ruby tools/gen_guard_exceptions.rb FILE_OR_RAILS_ROOT NEW_OUTPUT_DIR` は指定ファイル、または Rails ルートの app、lib、spec、test 配下の Ruby ファイルを静的に調べる。対象アプリを実行せず、report.json とサイト別の Lean ファイルを出力する。検出した eval が1件以上あり全件で証明が通れば終了コード0、それ以外は1。whole_program は常に unknown。既存の候補分割は全入力で文字列を選ぶことを要求するため、この検査は別の CLI で行う。

対象は必須の整数引数を取り、メソッド本体が `eval((x % y) / (y - 3) < 0 ? "11" : "22")` のような一つの呼び出しである場合。加減乗算、床除算、剰余、比較（<、<=、>、>=、==）、文字列リテラルの二分岐を扱う。Prism の式木をコンパイルした命令列と、CRuby の命令列から独立に復元した正規形を translation で照合する。分岐先、引数スロット、呼び出し情報も検査する。zeroExactly は例外を発生させる演算条件、preserve は式の途中での例外伝播と正常時のスタック保存、argumentOrException と zeroDivisionPath は全整数入力での eval 引数とゼロ除算経路の一致を示す。壊れたスタックは例外とは別の invalid とする。

標準の整数演算を仮定する。Ruby の再定義、rescue、ensure、eval 本体の動作、CRuby のコンパイラや命令デコーダ自体の正しさは未証明。未対応の直接 eval は unknown。動的な send 等による間接呼び出しの網羅性は保証しない。

### GEN-01/04/05.W53　eval 引数を計算する途中の rescue

W52 の CLI で `eval(begin; x/y < 2 ? "11" : "22"; rescue ZeroDivisionError; "33"; end)` を検査できる。整数式でゼロ除算が起きたときだけ代替文字列を渡す。例外クラスを省略した rescue、修飾子形式、標準の ZeroDivisionError、StandardError、Exception とそのトップレベル定数表記に対応する。例外定数が標準クラスを指し、標準のクラス照合が使われることを仮定する。対象は eval の呼び出し前までであり、渡したコード内で発生する例外は扱わない。

命令列から保護区間、復帰先、スタックの深さ、retry エントリ、例外照合、非該当時の再送出、代替文字列を検査する。zeroDivisionPath は捕捉前の計算を表す。recover_preserves は通常の引数と不正なスタックの判定を保持し、rescuedArgument は捕捉後に渡すバイト列が全整数入力でソースの選択と一致することを示す。例外表の解読は Ruby 側で行い、Lean は正規化した結果を扱う。複数の rescue 節、例外変数、else、ensure、動的な代替式は未対応。

### GEN-01/04/05.W54　複数の rescue と算術式の ensure

W52 の CLI で複数の rescue 節、1節の複数クラス、単一の整数式を実行する ensure を検査する。標準クラスの照合を前提に、ゼロ除算を捕捉できる最初の節を選ぶ。一致しなければ例外を伝播する。ensure は通常の引数を選んだ後も捕捉後も実行され、そこでゼロ除算が起きれば eval に到達しない。正常時の命令列と例外時の子命令列でローカル変数の参照先、演算、結果の破棄、再送出を照合する。

GuardException.firstMatch は先頭からの探索と最初の一致の同値性、cleanupEffect は終了時の処理が直前の結果を保持する条件、orderedRecovery と生成する rescuedArgument は両者を合わせた結果を示す。例外クラスの分類、保護範囲の検査と命令列の正規化は Ruby 側で行う。対応するクラスは GenGuardException の MATCHING と OTHER に列挙したものに限る。例外変数、else、外部への副作用を伴う ensure、任意の例外クラスは未対応。

### GEN-01/04/05.W25　同時成立証明の再検証

GenJoint.verify は各グループの現在の期待値を実測値と照合し、保存した候補と現在の行から個別証明を再生成する。候補、Lean ソース、ダイジェストが保存結果と一致したときだけ再生成した証明を joint_realization に組み込む。モデルへの再問い合わせは行わない。再検証に個別の Lean 実行が増える。証明の生成形式が変わった過去のレポートは再生成が必要な場合がある。

たとえば実測値4の期待値が 3 ≤ y ≤ 5 であるとき、述語を常に偽に置き換えると実測値との照合で拒否する。常に真に変えた場合も、以前の Lean ソースと証明対象が異なるので unknown とする。レポート内の整合性検査であり、変更後のレポート全体が元の RSpec ファイルに由来することを認証するものではない。

### GEN-01/04/05.W55　独自マッチャーの途中終了

RSpec::Matchers.define の match ブロックや satisfy で、`next false if actual < floor`、`next true unless actual > ceiling` のような途中終了を扱う。条件と next の値は対応する純粋な真偽式に限る。条件を記述順に判定し、最初に成立した next の値を返す。途中のローカル変数はその時点の値を述語に代入する。break、return、複数の戻り値、外部メソッド呼び出し、else に副作用を含む分岐はこの変換では扱わない。

途中終了が連続し最後に真偽式がある独自マッチャーでは、Prism から構成した条件木と CRuby の分岐・leave を別々に解析し、translation の定理で照合する。ローカル代入と途中終了を混在させた形は述語の抽出までで、ブロック全体の命令列との対応は未証明。joint_realization は抽出後の述語と対象メソッドの正規化済み整数命令列についての同時成立証明であり、任意の動的ディスパッチの意味保存は含まない。

### GEN-01/04/05.W56　ローカル変数の代入と途中終了の混在

独自マッチャーで `d = x - n`、`next false if d < 0`、`d = d + 1`、`next true unless d > 3`、`d == 6` と続くような処理を、命令列と照合できる。代入先と読み出し元は実引数、外側の引数、ブロックローカルの順に対応付ける。比較と分岐を一つの命令に、真偽値の読み込みと直後の leave を一つの終了命令に変換し、分岐先までの距離を変換後の命令数で再計算する。

GenLocals.preserves は、比較の結果に応じて現在の環境と真偽値を返すか、後続の処理を実行するかが、ソースの意味と一致することを示す。boolean_result は最後が述語であれば途中終了を含め返り値が0か1になることを示す。混在する形で扱う途中終了は整数比較を条件とする next true / next false。動的な戻り値や break、外部呼び出しの一般的な意味は未証明。

### GEN-01/04/05.W57　独自マッチャーの途中で計算した比較結果を返す

整数のローカル変数を代入・再代入する match ブロックで、`next d*d <= limit if d < 0` のような式を扱う。条件は if と unless に対応し、返す式と条件には個別の比較演算子を使える。条件が成立した経路だけで返す式を評価する。
Lean の `preserves` は返す式の命令数を使った分岐とローカル環境の保存を示し、`boolean_result` は結果が 0 または 1 であることを示す。CRuby の比較直後の leave を正規化した命令列と照合し、比較演算子の改変時は unknown にする。整数演算の再定義や任意のメソッド呼び出しの正しさは証明範囲に含まない。

### GEN-01/04/05.W58　途中で返す条件の短絡評価

独自マッチャーの `next ... if` と `next ... unless` で、整数比較を `&&` と `||` で組み合わせられる。たとえば `next d*d <= limit if d < 0 && (x > limit || n >= 2)` では、d が非負なら括弧内を飛ばし、x が limit より大きければ n の比較を飛ばす。

Lean の `Guard.correct` は条件木の深さにかかわらず分岐先とスタックを保存することを示す。`thread_guard` は比較結果を dup で複製して分岐する場合の値と pop 後のスタックを扱う。`preserves` と `boolean_result` はこの条件木を使うプログラムに対応する。
Ruby 側は CRuby の命令列から比較・dup・分岐・pop と合流点を確認して分岐先を計算する。複数の辺が合流する場合は各辺で複製を確認する。Ruby 実装による正規化全体の正しさ、任意の副作用を含む論理式、整数以外の真偽判定は未証明。

### GEN-01/04/05.W59　分岐の正規化前後を個別に検証する

GenLocals の前方分岐を含むメソッドと独自マッチャーについて、比較と分岐をまとめる前の命令列も Lean に渡す。ここでいう「前」はローカル変数の番号付け、整数命令の展開、ラベルの解決、終端の leave の処理を済ませた段階を指す。

生成する `normalizationN` は、任意のローカル環境とスタックで正規化前後の実行結果が等しいことを示す。各命令位置から末尾までの等価性を後ろから証明し、分岐先の一致は Lean が実際のオフセットを使って確認する。`same_dup` は分岐時に残る真偽値を、`same_test` は比較と条件分岐の結合を、`same_jump` は無条件分岐を扱う。`rawTranslationN` はこの等価性と既存の意味保存定理をつなぎ、空スタックからの結果がソースモデルと一致することを示す。

検証単位は抽出した個々のプログラム。Ruby の変換器そのもの、CRuby の命令デコード、任意の後方分岐や例外を含む実行の正しさは未証明。

### GEN-01/04/05.W60　前方分岐のラベル解決

GenLocals が扱うメソッドとマッチャーの前方分岐について、CRuby のラベルと参照先を命令列に残す。Ruby はラベル位置の表を使い、Lean の `LabelOp.resolve` は分岐命令の直後から目的のラベルまでを走査して、ラベルを除いた命令数を数える。参照先が見つからない場合、後方にしかない場合、同じラベルが複数ある場合は解決に失敗する。

`LabelOp.target` は解決したオフセットが命令列の長さ以下であり、そこからの命令列がラベル直後の解決結果に等しいことを示す。`LabelOp.resume` は任意の環境とスタックで、その位置からの実行結果も一致することを示す。生成した `resolutionN` が Ruby 側の命令列と照合し、`labelTranslationN` が W59 の証明を使ってソースモデルの結果につなぐ。

対象はローカル変数番号や整数命令などを変換した後のラベル付き命令列。CRuby 本体のパーサー、命令デコーダー、フレーム番号の変換、後方分岐を含む一般の制御フローについては別途検証が必要。

### GEN-01/04/05.W61　ローカル変数と外側の引数の位置

GenLocals の通常メソッドと独自マッチャーについて、CRuby の `getlocal_WC_0`、`getlocal_WC_1`、`setlocal_WC_0` の引数を変換前のまま残す。Lean ではフレームの要素数を s、命令の引数を n として、3 ≤ n ≤ s + 2 のときに位置 s + 2 − n を得る。マッチャーでは検査対象を先頭に置き、続いて外側の引数、最後に内側のローカル変数を配置する。通常メソッドでは外側の引数を0個として扱う。

`Frame.index_correct` と `index_unique` は有効な番号と位置の対応を示す。`local_injective`、`disjoint`、`coverage` は配置に重なりや欠落がないことを示す。`store_preserves_capture` と `store_preserves_other` は内側への書き込みが別の変数の値を保存することを示す。生成した `slotsN` が実際の命令の変数番号を照合し、`frameTranslationN` がラベル解決、分岐の正規化、ソースモデルの結果までをつなぐ。

対象は検査対象が1引数の match ブロックと、その直上の引数だけを読む場合を含む。外側への書き込み、さらに深いスコープ、ブロック引数の一般的な束縛規則、CRuby のフレーム生成処理は未証明。

### GEN-01/04/05.W62　整数演算の展開前からの検証

GenLocals のローカル変数を使うメソッドと独自マッチャーで、succ、next、整数配列の min と max、整数リテラルによる左右シフトの展開前の演算を記録する。Ruby 側の展開後の命令列と、Lean が演算の種類・要素数・シフト量から独立に展開した命令列を `expansionN` で照合する。`expandedTranslationN` は変数位置、ラベル解決、分岐の正規化を経てソースモデルの結果につなぐ。

Lean の `IntegerOp.increment_correct`、`shift_correct`、`extrema_correct` は各演算が後続の命令に渡すスタックを示す。`maximum_bound` と `minimum_bound` は全要素の上下限と演算結果の関係を示す。対象は1〜64個の整数と絶対値4096以下のシフト量。右に0ビット動かす場合は1での除算にそろえる。指数計算の上限は展開の等式を検査する箇所だけ4096に設定する。

CRuby の呼び出し情報から演算を識別する Ruby コード、整数演算の再定義、任意の動的シフト量はこの証明に含まれない。

### GEN-01/04/05.W63　CRubyの命令名と呼び出し情報の照合

GenLocals に渡す命令列では、ソース行番号と Ruby イベントを除いた CRuby の命令名、引数、ラベル、終端の leave を保持する。Lean の `YARV.classify` は整数演算、比較、変数の読み書き、スタック操作、前方分岐を識別する。呼び出し情報がある命令ではメソッド名、flag、orig_argc を照合し、opt_neq では == と != の両方を検査する。ここで扱う単純呼び出しの flag は16。ほかの形式は未対応として扱う。

`YARV.checked_iff` は呼び出し情報の照合条件を、`YARV.rejects_invalid` は分類できない命令がどの位置にあっても列全体のデコードが失敗することを示す。`YARV.assemble` はシフトと直前の整数リテラル、比較と leave の隣接関係を検査する。生成した `decodingN` で Ruby 側が取り出した演算列と一致することを確認し、`yarvTranslationN` で整数演算の展開、変数位置、ラベル解決、分岐の正規化からソースモデルの結果までをつなぐ。

反例として、opt_plus の flag だけを0に変えた場合、以前はその情報が失われて proved となった。現在は unknown になる。対象は GenLocals が扱う範囲であり、RubyVM の出力を Lean のデータ型に写す処理、メソッド再定義、CRuby 本体の各命令の実装、コンパイラ全体の正しさは未証明。

### GEN-01/04/05.W64　単一式のメソッドとマッチャーの命令照合

整数の算術式だけを返すメソッドと、整数比較を直接返すメソッド・独自マッチャーについて、既存の GenRuby または GenBranch の証明に加えて、元の CRuby 命令列から同じ式の結果に至る証明を生成する。正規化した命令列の検査も残す。

`GenLocals.YARV.lower` が命令と呼び出し情報の検査、整数演算の展開、変数番号の変換、ラベル解決を行う。`directLowerN` はその結果と式モデルから生成した命令列の一致を示す。`directTranslationN` は任意の整数引数で実行結果が一致することを示す。比較の場合は `directPredicateN` が GenBranch の真偽値と同じ比較を使うことも示す。

実行時に eval から得た単一式も、元の命令情報を記録して別の証明を生成する。静的候補と実行時の対応は観測結果として報告し、プログラム全体の正しさは unknown とする。複数経路の条件式、文字列や配列の一般的な操作、任意のメソッド再定義はこの追加証明の範囲外。

### GEN-01/04/05.W65　単一式の条件分岐と途中の leave

三項演算子、if、elsif、unless の条件が整数比較で、各経路が整数式・比較・真偽値を返す場合に、元の CRuby 命令列とソースの両方から証明を生成する。外側の引数を読む独自マッチャーと、実行時に eval で定義されたメソッドにも対応する。独自マッチャーの先頭の nop は元の命令列に残し、Lean のデコーダーでも処理する。

`Decision.correct` は任意の環境と後続命令列について、成立した分岐が leave で結果を返し、残りの経路を実行しないことを示す。`Decision.total` は対応する条件木が必ず結果を返すことを示す。`decisionAgreementN` は整数と真偽値を区別して既存の GenBranch の式と照合する。`directLowerN` と `directTranslationN` は元の命令列から各分岐の移動先と結果を検証する。

検査した負例は分岐の反転、別ラベルへの転送、leave の欠落、演算フラグの変更、真偽値 true の整数 1 への変更。短絡評価により複数の経路が同じ戻り先を共有する場合や、任意のメソッド呼び出しを条件に含む場合は、この追加証明の範囲外。

### GEN-01/04/05.W66　短絡評価で複数の経路が同じ分岐先を共有する場合

三項演算子、if、unless の条件に含まれる整数比較を `&&` と `||` で組み合わせた場合に、元の CRuby 命令列を Lean で検査する。たとえば `x < 0 || y > 3 && x < y` では、最初の比較が真の経路と最後の比較が真の経路が同じ式を返す。ソースの条件木は両方の経路に同じ式を持つが、実際の命令列は一つの戻り先を共有できる。

`Decision.check` は各比較の命令を照合し、真と偽の両方で到達する命令列をそれぞれ検査する。括弧付きの式で dup と pop が現れる場合は、合流点に残った真偽値に基づいて次の分岐をたどる。`follow_correct` は分岐先での実行が一致することを、`check_correct` は検査に通った条件木と命令列の結果が任意の環境で一致することを示す。生成する `sharedPathsN` と `directTranslationN` はこの証明を実際の命令列に適用する。

検査範囲は条件木から到達する経路である。leave より後の到達しない命令が存在しないこと、任意の副作用、後方分岐、例外経路の一般的な正しさは示していない。

### GEN-01/04/05.W67　短絡式の真偽値を直接返す場合

整数比較を `&&`・`||` で組み合わせたメソッドと独自マッチャーの `match` ブロックを対象にする。例えば `(x < 0 || x == y) && y < 4` では、最初の比較が真のとき、CRuby はその値をスタックに残して外側の分岐に進む。

`GenLocals.Decision.walk_correct` は、残した真偽値を再判定する各経路で、元の命令列と選択先の実行結果が等しいことを示す。`joined_correct` は、そのまま return する場合も扱う。分岐をたどる回数は命令列長で制限する。Ruby 側の木の展開上限は既存の 256 のまま。分岐先やスタック操作を照合できなければ直接証明は成立しない。

Ruby の `&&`・`||` は任意のオペランドを返しうる。この証明は整数比較から得た真偽値に限る。任意オブジェクトの真偽、比較演算子の再定義、CRuby コンパイラ全体の正しさは含まない。

### GEN-01/04/05.W68　短絡式と否定

比較の直後、短絡評価の合流点、次の分岐の直前にある `opt_not` を扱う。例は `!(x < 0 || !(x == y)) && y < 4`。構文木からは否定のたびに真偽の遷移先を入れ替える。命令列からは呼び出し先 `!`、フラグ 16、引数 0 を照合し、比較で得た真偽値を反転する。両者の経路を Lean で照合する。

`GenLocals.Decision.walk_correct` は残りのステップ数について帰納法を使い、途中で保持する真偽値が変わる場合にも成立する。0 と 1 はこの経路での false と true の内部表現。Ruby の整数 0 は真であり、任意の整数への否定にはこの規則を使わない。実行時の eval テストでは定義と観測した命令列を照合する。未実行の動的コードやプログラム全体の正しさは unknown のまま。

### GEN-01/04/05.W69　3件以上のコミットと配送

`ruby tools/gen_wal.rb MODEL.json NEW_OUTPUT_DIR` の `threads` に2件以上を指定できる。3件以上では、入力順と逆順に対して、各コミット直後の行を `commits` に、古いスナップショットからの書き込み拒否を `codes` に記録する。各段階で別の接続から未確定の変更が見えないこと、古い読み取りから更新すると SQLITE_BUSY_SNAPSHOT (517) になることを確認し、最新状態でガードを再評価する。`decisions` は最初の判定に続き、後続の各依頼について古い状態と再試行時の判定を順に並べる。2件の従来形式は維持する。

`guards`、`crash_after`、`lost_ack` は指定する場合に各依頼と同じ件数を用意する。送信側と受信側の SQLite を分け、スナップショットまたは差分の正順・逆順配送、プロセス終了、重複、確認応答の消失を照合する。差分の `attempts` では未確認のまま試行を使い切ると unknown。中間の違反は後で合計が戻っても残す。

`GenWal.schedule_preserves` と生成される `everyPrefix` は、全操作が対象の合計を任意の初期状態で保存する場合に、操作を任意に選び繰り返した列のすべての接頭辞で合計が保存されることを示す。これは残高の上下限や配送の実時間保証には及ばない。SQLite の観測は指定した2順序に限り、全スケジュールの網羅や実際のDBエンジン自体の正しさを意味しない。長い列は Lean の計算資源に依存する。

### GEN-01/04/05.W70　コミット順に依存する違反の検出

`orders` を指定すると、入力順と逆順に加えて指定した順序を SQLite で再現する。例えば `"orders":[[0,2,1],[2,0,1]]` の各番号は `threads` の 0 始まりの添字で、各依頼をちょうど1回ずつ含める。既出の順序は重複して実行しない。`"orders":"all"` は2〜4件の全順列を試す。5件以上で全列挙を要求すると、処理量が階乗で増えるため入力エラーとなる。明示的な順序指定は5件以上でも使える。

各結果の `order` が実行順を示す。`bound_violations` の先頭の添字は 0 が入力順、1 が `reverse`、2 以降が `additional_orders` の先頭から順に対応する。ガードの再判定、途中の合計と上下限、クラッシュ後の復旧、受領と配送を各順序について照合する。追加順序だけで違反が発生しても全体は `violated` となる。

例として、初期残高 5 に -4、+4、-3 を加える。入力順と逆順では負にならず、[0,2,1] と [2,0,1] では2件目で -2 になる。最終残高はどの順序でも 2。生成する Lean の `uniqueOrders` と `orderValid` は順序の重複がないことと各順序が順列であることを検査し、全列挙時の `orderCount` は順序数が件数の階乗に等しいことを照合する。対象はコミット順であり、トランザクション内部の任意の命令間の割り込みは網羅しない。

### GEN-01/04/05.W71　クラス定義・chain・インスタンス変数マッチャー

`ruby tools/gen_matcher_chain.rb FILE NEW_OUTPUT_DIR` は、`initialize` / `chain` セッター / `matches?` / `does_not_match?` を持つクラス定義マッチャー、および `RSpec::Matchers.define` + `chain` の `@ivar` 参照サブセットを Prism と CRuby 3.4.13 の YARV (`setinstancevariable` / `getinstancevariable`) から独立に解析する。

`Rails/GenMatcherChain.lean` の `lowerExpr_sound`、`lowerPred_sound`、`unset_ivar_fails_closed`、`chain_override_last_wins`、`chain_disjoint_preserves`、`matcher_pipeline_sound` が未初期化 ivar の fail-closed、後勝ちチェーン更新、異名 ivar 非干渉、および命令列実行とソース述語の一致を証明する。未設定 ivar 参照や `matches?` 内の副作用・ivar 書き換え・外部呼び出しは `unknown` を返す。`whole_program`、`dispatch`、`arbitrary_matcher_equivalence` は常に `unknown` を維持する。再現テストは `ruby -Itest test/gen_matcher_chain_test.rb`。

### GEN-01/04/05.W72　eval 引数の rescue・else・ensure 統合検証

`ruby tools/gen_eval_else_ensure.rb FILE NEW_OUTPUT_DIR` は `eval(begin ... rescue ... [else ...] [ensure ...] end)` を対象に、CRuby 3.4.13 の例外表（`:rescue` の保護区間終端が `else` の直前にあり `:ensure` が `begin` と `else` の双方を覆う構造）と Prism 構文木を独立に照合する。

`Rails/GenEvalElseEnsure.lean` の `zeroExactly`、`preserve`、`elseOnlyOnNormal`、`elseExceptionNotRescued`、`rescueSkipsElse`、`ensureOverridesAll`、`correspondence` が、正常終了時のみ `else` が選ばれること、`else` 内のゼロ除算は同じ `begin` の `rescue` に捕捉されないこと、`rescue` 捕捉時は `else` がスキップされること、`ensure` のゼロ除算が全経路を上書きすることを証明する。`whole_program`、`unexecuted_branch_reachability`、`eval_body_semantics` は常に `unknown` を維持する。再現テストは `ruby -Itest test/gen_eval_else_ensure_test.rb`。

### GEN-01/04/05.W73　条件変数 Lost Wakeup・RWLock 昇格デッドロック・追い出し付き重複排除

`ruby tools/gen_sync.rb MODEL.json NEW_OUTPUT_DIR` は `condvar`（`guarded: true/false`）、`rwlock`（`rlock`/`runlock`/`wlock`/`wunlock`/`upgrade`）、`dedup_delivery`（`eviction: true/false`）の有限状態探索と実 Ruby `Thread` / `Mutex` / `ConditionVariable` 再現検査を行う。状態数上限超過時は `status: "unknown", reason: "state_limit"` を返す。

`Rails/GenSync.lean` の `lost_wakeup_deadlock_reachable`（ロック循環なしの待機停止反例）、`guarded_condvar_no_lost_wakeup`（保護付きプロトコルの全到達終端完了）、`rwlock_upgrade_deadlock_reachable`（2スレッド共有→排他昇格デッドロック）、`rwlock_exclusive_no_concurrent_write`（排他不変条件）、`persistent_dedup_at_most_once`（永続インボックスでの高々1回）、`evicted_dedup_allows_duplicate`（追い出し後の再送による2回実行反例）を証明する。`unbounded_threads`、`os_scheduler_fairness`、`external_broker_exactly_once`、`model_correspondence` は常に `unknown` を維持する。再現テストは `ruby -Itest test/gen_sync_test.rb`。

### GEN-01/04/05.W74　2 独立 SQLite シャード横断整合性・Saga 補償・横断 Write Skew

`ruby tools/gen_multi_db.rb MODEL.json NEW_OUTPUT_DIR` は独立した2つの SQLite WAL ファイル（`shard_a.sqlite3`、`shard_b.sqlite3`）と子プロセス障害注入（`exit! 79`）を用いて、`naive_dual_commit`、`saga_compensation`、`cross_db_write_skew`、`serialized_cross_db` の4プロトコルを実測検証し、`multi_db.lean` を生成する。

`Rails/GenMultiDb.lean` の `naive_dual_commit_torn_state`、`saga_compensation_restores_total`、`saga_compensation_idempotent`、`saga_intermediate_inconsistency_visible`（結果整合性の中間ウィンドウ不整合の明示）、`cross_db_write_skew_exists`（独立 Snapshot Isolation 下での両コミット成功による横断不変条件違反）、`serialized_cross_db_preserves_invariant` を証明する。`external_db_engine_correctness`、`power_loss_durability`、`arbitrary_sql_equivalence`、`non_blocking_atomic_commit_under_partition` は常に `unknown` を維持する。再現テストは `ruby -Itest test/gen_multi_db_test.rb`。

### GEN-01/04/05.W75　全 220 CRuby 命令完全分類監査と拡張純粋命令の直接 YARV 翻訳検証

`ruby tools/gen_opcode_ext.rb FILE NEW_OUTPUT_DIR` は CRuby 3.4.13 の全 220 命令（基本 110 命令 + `trace_*` 110 命令）を重複0・未分類0で4区分に機械分類し、新規8命令（`nop`、`branchnil`、`opt_ary_freeze`、`opt_hash_freeze`、`duphash`、`newhash`、`opt_reverse`、`expandarray`）を加えた 62/220 命令の条件付き対応を検証する（`trace_*` 110命令が基本110命令と1対1対応することも機械検証する）。

`Rails/GenOpcodeExt.lean` の `safeNav_preserves`、`optAryFreeze_preserves`、`hashLiteral_preserves`、`optReverse_multiAssign_preserves`、`expandArray_preserves`、`nop_preserves`、`call_metadata_rejects_bad_flag` が各命令の直接 YARV デコード・操作意味論・不正 call flag 拒否を証明する。`whole_cruby_compiler_correctness` と `dynamic_redefinition_absence` は常に `unknown` を維持する。再現テストは `ruby -Itest test/gen_opcode_ext_test.rb`。

### GEN-01/04/05.W76　複数引数 chain・条件分岐 initialize・キャプチャ＋@ivar 混在マッチャー

`ruby tools/gen_matcher_capture.rb FILE NEW_OUTPUT_DIR` は、`RSpec::Matchers.define` における外側ブロック引数キャプチャ (`getlocal_WC_1`) と複数引数 `chain` が設定する `@ivar` (`getinstancevariable`) の混在短絡論理 (`&&`/`||`)、および条件分岐 `initialize` を持つクラス定義マッチャーを CRuby 3.4.13 の YARV から検証する。

`Rails/GenMatcherCapture.lean` の `capture_ivar_disjoint_sound`、`multi_arg_chain_order_sound`、`conditional_init_total_sound`、`partial_branch_init_unset_exists`、`conjunction_matcher_sound` が両枝代入の全域性と片枝初期化の未設定反例を証明する。片枝初期化 (`@tol = 2 if strict`) やキャプチャ書き換え (`setlocal_WC_1`)・`matches?` 内副作用は fail-closed (`unknown`)。`whole_program`、`dispatch`、`arbitrary_matcher_equivalence` は常に `unknown` を維持する。再現テストは `ruby -Itest test/gen_matcher_capture_test.rb`。

### GEN-01/04/05.W77　eval 内部送出例外と外側 rescue・else・ensure の結合検証

`ruby tools/gen_eval_nested_exception.rb FILE NEW_OUTPUT_DIR` は `begin; eval(cond ? "c0" : "c1"); rescue ... [else ...] [ensure ...] end` を対象に、外側メソッドの例外表 (`seq[12]`) と、未実行分岐を含む各 `eval` 文字列候補を独立コンパイルした YARV を照合する。

`Rails/GenEvalNestedException.lean` の `emit_preserve`、`eval_inner_zero_caught_by_outer_rescue`、`eval_inner_uncaught_propagates`、`eval_outer_else_runs_only_when_eval_normal`、`eval_outer_ensure_overrides_inner_and_rescue`、`selected_candidate_nested_correspondence` が、`eval` 内部で発生したゼロ除算が境界を越えて外側 `rescue` に捕捉・伝播すること、外側 `else` 内例外は外側 `rescue` 非捕捉であること、外側 `ensure` が全経路を上書きすることを証明する。`whole_program`、`unexecuted_branch_reachability`、`arbitrary_eval_soundness` は常に `unknown` を維持する。再現テストは `ruby -Itest test/gen_eval_nested_exception_test.rb`。

### GEN-01/04/05.W78　接続プール枯渇デッドロックとフェンシングトークン

`ruby tools/gen_pool_fence.rb MODEL.json NEW_OUTPUT_DIR` は有限接続プール (`connection_pool`) の枯渇デッドロック探索＋実 Ruby `Thread`/`Mutex`/`ConditionVariable` 再現、およびリースタイムアウト後の古いワーカー書き込みに対するフェンシングトークン検証 (`fencing_lease`)＋実 SQLite 再現を行う。

`Rails/GenPoolFence.lean` の `pool_exhaustion_deadlock_reachable`、`pool_capacity_sufficient_no_deadlock`、`pool_conservation_invariant`、`unfenced_stale_worker_overwrites`、`fenced_storage_rejects_stale_write`、`fenced_sequence_monotonic` が、ロック循環なしの資源枯渇デッドロック反例・容量十分時の安全性・単調フェンシングによる古い書き込みの恒久的排除を証明する。`unbounded_threads`、`clock_drift_safety_without_fencing`、`os_scheduler_fairness`、`external_network_partition_liveness` は常に `unknown` を維持する。再現テストは `ruby -Itest test/gen_pool_fence_test.rb`。

### GEN-01/04/05.W79　3 独立 SQLite シャード 2PC とブロッキング不可能性定理

`ruby tools/gen_three_shard_2pc.rb MODEL.json NEW_OUTPUT_DIR` は 4 つの独立 SQLite WAL ファイル（`shard_a/b/c.sqlite3`, `coordinator.sqlite3`）と子プロセス `exit! 81` により、2 相コミット (2PC) の決定後クラッシュ復旧・べき等適用・決定前アボート・残高不足投票 NO・コーディネータ不在時の局所状態識別不能性 (`blocked_uncertain`) を実測検証する。

`Rails/GenThreeShard2pc.lean` の `two_pc_commit_preserves_three_shard_total`、`two_pc_apply_idempotent`、`two_pc_abort_preserves_initial_state`、`two_pc_prepared_uncertain_blocking`（任意の局所単独決定規則に対し、Shard A の状態が同一ながらグローバル決定が `commit` と `abort` に分岐する 2 到達可能履歴の存在）、`two_pc_insufficient_vote_aborts` を証明する。`external_db_engine_correctness`、`power_loss_durability`、`non_blocking_2pc_under_coordinator_crash`、`arbitrary_sql_equivalence` は常に `unknown` を維持する。再現テストは `ruby -Itest test/gen_three_shard_2pc_test.rb`。

### GEN-01/04/05.W80　深階層クロージャ・鮮度保証更新・キーワード引数（72/220 命令達成）

`ruby tools/gen_opcode_deep.rb FILE NEW_OUTPUT_DIR` は CRuby 3.4.13 の新規 8 命令（`getlocal`, `setlocal`, `setlocal_WC_1`, `opt_aset`, `opt_aset_with`, `checkkeyword`, `dupn`, `setn`）の直接 YARV 翻訳検証を追加し、W1–W80 累計の条件付き対応を **72/220（基本 110 命令中 72 = 65.5%、全 220 命令重複 0・未分類 0・`trace_*` 110 命令 1 対 1 対応検証済み）** へ拡張する。

`Rails/GenOpcodeDeep.lean` の `deep_local_write_preserves`、`wc1_write_preserves`、`dupn_opt_aset_compound_preserves`、`setn_opt_aset_preserves`、`opt_aset_with_preserves`、`checkkeyword_default_preserves`、`rejects_bad_flag_or_oob_level` が各命令の直接意味論と範囲外レベル・不正フラグの fail-closed を証明する。`whole_cruby_compiler_correctness` と `dynamic_redefinition_absence` は常に `unknown` を維持する。再現テストは `ruby -Itest test/gen_opcode_deep_test.rb`。

### GEN-01/04/05.W81　停止測度付き再帰マッチャー・複合合成・failure_message 非干渉

`ruby tools/gen_matcher_recursive.rb FILE NEW_OUTPUT_DIR` は、減少測度付き再帰ヘルパー (`sum_down(n - 1)`) を持つ独自マッチャー、`.and`/`.or`/`&`/`|` による複合マッチャー合成、および `failure_message` の純粋読み取り専用性を Prism と CRuby 3.4.13 YARV から独立検証する。

`Rails/GenMatcherRecursive.lean` の `sumDown_closed_form`、`decreasing_rec_terminates`、`non_decreasing_rec_diverges`、`compound_matcher_de_morgan`、`pure_failure_message_noninterference` を証明する。非減少再帰 (`non_decreasing_recursion`) および `failure_message` 内の ivar 破壊・外部副作用 (`impure_failure_message`) は fail-closed (`unknown`)。`whole_program`、`dispatch`、`arbitrary_matcher_equivalence` は常に `unknown` を維持する。再現テストは `ruby -Itest test/gen_matcher_recursive_test.rb`。

### GEN-01/04/05.W82　class_eval/module_eval 定数スコープと例外変数非干渉

`ruby tools/gen_eval_metaprog.rb FILE NEW_OUTPUT_DIR` は、`Target.class_eval("def f(x); x + K; end")`（ターゲットクラスおよび親継承チェーン優先）とブロック形式 `Target.class_eval { define_method(:f) { |x| x + K } }`（レキシカルスコープ優先）の定数解決差、および `rescue ZeroDivisionError => e` のメッセージ非依存経路を検証する。

`Rails/GenEvalMetaprog.lean` の `string_class_eval_uses_target_const`、`string_class_eval_falls_back_to_parent`、`block_class_eval_uses_lexical_const`、`string_vs_block_scope_divergence_exists`、`rescue_var_message_noninterference`、`class_eval_method_correspondence` を証明する。`e.message` 等の不透明メッセージ参照は `unknown (opaque_exception_message)`、`whole_program`、`unexecuted_branch_reachability`、`arbitrary_eval_soundness` は常に `unknown` を維持する。再現テストは `ruby -Itest test/gen_eval_metaprog_test.rb`。

### GEN-01/04/05.W83　CRuby Ractor 隔離境界・異種資源複合デッドロック・DLQ メッセージ保存則

`ruby tools/gen_ractor_composite.rb MODEL.json NEW_OUTPUT_DIR` は、実 CRuby 3.4.13 `Ractor` の共有可能オブジェクト送受信・`Ractor::MovedError`・`Ractor::IsolationError` 実測、接続プール＋Mutex の異種資源順序逆転複合デッドロック探索と実 Ruby スレッド再現、および有限再送キューの Dead-Letter Queue (DLQ) メッセージ保存則を検証する。

`Rails/GenRactorComposite.lean` の `ractor_no_shared_mutable_alias`、`composite_pool_mutex_deadlock_reachable`、`composite_ordered_no_deadlock`、`dlq_message_conservation`、`dlq_exhausted_moves_to_dlq` を証明する。`unbounded_threads`、`os_scheduler_fairness`、`external_broker_exactly_once`、`ractor_runtime_soundness` は常に `unknown` を維持する。再現テストは `ruby -Itest test/gen_ractor_composite_test.rb`。

### GEN-01/04/05.W84　Rails 8 ActiveRecord マルチ DB 自動抽出と 3PC スプリットブレイン反例

`ruby tools/gen_multi_db_rails.rb MODEL.json NEW_OUTPUT_DIR` は、独立した 2 つの SQLite DB に接続する Rails 8 `ActiveRecord` 抽象基底クラス（`ShardABase`, `ShardBBase`）から `ActiveSupport::Notifications`（`sql.active_record` / `transaction.active_record`）でイベント列を自動抽出（SQL 原文非保存）して整合性・ロールバック分離を検証し、さらに 3PC の非分断復旧とネットワーク分断スプリットブレイン反例を検証する。

`Rails/GenMultiDbRails.lean` の `three_pc_no_partition_precommit_safe`、`three_pc_no_partition_waiting_abort_safe`、`three_pc_partition_split_brain_exists`（W79 の 2PC ブロッキング不可能性と対比し CAP 境界を完結）、`ar_rollback_restores_shard`、`ar_balanced_dual_commit_preserves_total` を証明する。`external_db_engine_correctness`、`power_loss_durability`、`partition_tolerant_strong_consistency`、`arbitrary_sql_equivalence` は常に `unknown` を維持する。再現テストは `ruby -Itest test/gen_multi_db_rails_test.rb`。

### GEN-01/04/05.W85　15 新規構造化 CRuby 命令の直接 YARV 検証（87/220 = 基本命令 79.1% 達成）

`ruby tools/gen_opcode_struct.rb FILE NEW_OUTPUT_DIR` は CRuby 3.4.13 の 15 個の構造化命令（`putself`, `send`, `invokeblock`, `getblockparam`, `getblockparamproxy`, `setblockparam`, `throw`, `intern`, `toregexp`, `opt_regexpmatch2`, `sendforward`, `checkmatch`, `checktype`, `adjuststack`, `pushtoarraykwsplat`）の直接 YARV 翻訳検証を追加し、W1–W85 累計の条件付き対応を **87/220（基本 110 命令中 87 = 79.1%、全 220 命令重複 0・未分類 0・`trace_*` 110 命令 1 対 1 対応検証済み）** へ拡張する。

`Rails/GenOpcodeStruct.lean` の `invokeblock_preserves`、`blockparam_proxy_and_default_preserves`、`throw_break_exits_send_block`、`intern_and_regex_match_preserves`、`checkmatch_and_pattern_checktype_adjuststack_preserves`、`sendforward_and_kwsplat_preserves`、`struct_rejects_bad_flag` を証明する。`whole_cruby_compiler_correctness` と `dynamic_redefinition_absence` は常に `unknown` を維持する。再現テストは `ruby -Itest test/gen_opcode_struct_test.rb`。

### GEN-01/04/05.W86 / W93　5本柱統合監査 CLI（全 21 モジュール・126 定理・220/220 命令完遂）

`ruby tools/gen_five_pillars_audit.rb NEW_OUTPUT_DIR` は W71–W92 全 21 モジュールを横断実行・検査し、(1) Lean 4 カーネル公理監査（全 126 コア定理、`sorry`/`admit`/未承認 `axiom` 0 件）、(2) CRuby 3.4.13 全 220 命令の明示的前提条件付き完全網羅（110/110 基本命令閉世界検証済＋110/110 `trace_*` 双模倣検証済＝220/220、未分類 0・重複 0）、(3) 各柱の実ランタイム検査結果（RSpec・CRuby・隔離 Ractor・Thread・SQLite WAL・Rails 8 ActiveRecord 3DB・TracePoint）、および (4) 無条件の万能判定が不可能な境界（常に `unknown`）と開世界未対応領域（常に `unknown`）を厳密分離した `five_pillars_audit.json` を出力する。`whole_program_unconditional_decision` は常に `unknown` を維持する。再現テストは `ruby -Itest test/gen_five_pillars_audit_test.rb`。

### GEN-01/04/05.W87–W92　第5〜6波（拡張可能ギャップ解消・原理的限界の形式化・220/220 命令完遂）

- **W87** (`Rails/GenMatcherMutual.lean`, `tools/gen_matcher_mutual.rb`, `test/gen_matcher_mutual_test.rb`): 相互再帰マッチャー停止性・非減少発散反例・複合マッチャー完全ブール代数（分配則・二重否定・De Morgan）・`description` 純粋性・対角線論法による任意マッチャー決定不能定理（`no_total_halting_decider_for_matchers`）。
- **W88** (`Rails/GenEvalInstanceHier.lean`, `tools/gen_eval_instance_hier.rb`, `test/gen_eval_instance_hier_test.rb`): `instance_eval`（文字列/ブロック）と `binding.eval`、多段 Ruby 例外クラス階層（`StandardError`/`NameError`/`NoMethodError`/`IndexError`/`KeyError` 等）ディスパッチ、および未実行 `eval` 内シャドー化 `rescue` 節検出。
- **W89** (`Rails/GenOutboxWfg.lean`, `tools/gen_outbox_wfg.rb`, `test/gen_outbox_wfg_test.rb`): 一般 N 資源 Wait-For Graph 無デッドロック/循環デッドロック定理、Transactional Outbox + Relay + 永続重複排除 Inbox による実質一回（Effectively-once）証明、および実 SQLite WAL `exit! 83` 障害再現。
- **W90** (`Rails/GenMultiDbQuorum.lean`, `tools/gen_multi_db_quorum.rb`, `test/gen_multi_db_quorum_test.rb`): 一般 Quorum Intersection 定理（`|Q1| + |Q2| > N`）、3シャード過半数クォーラム線形化性・1シャード障害耐性・少数派分断スプリットブレイン防止（CAP トレードオフ）、および実 Rails 8 ActiveRecord 3独立 SQLite WAL DB 自動抽出検証。
- **W91** (`Rails/GenOpcodeFullBase.lean`, `tools/gen_opcode_full_base.rb`, `test/gen_opcode_full_base_test.rb`): CRuby 3.4.13 残り全 23 基本命令（`concatarray`, `splatkw` ＋ 動的 VM 21 命令）を閉世界有界 VM 状態モデルで証明し **110/110 基本命令（100%）** 達成。開世界再定義・C 拡張は `unknown` 維持。
- **W92** (`Rails/GenOpcodeTraceBisim.lean`, `tools/gen_opcode_trace_bisim.rb`, `test/gen_opcode_trace_bisim_test.rb`): 110 基本命令 ↔ 110 `trace_*` 命令の 1 対 1 全単射および無副作用 `TracePoint` 観測双模倣定理（**220/220 命令 100% 条件付き検証済**）＋実 CRuby 3.4.13 状態変更/例外送出 `TracePoint` 反例。

詳細は [docs/gen-five-pillars-plan.md](file:///C:/Users/issei/orca/lean-ruby-transpiler/docs/gen-five-pillars-plan.md) を参照。

### Project Status 9能力検証群（W172–W181）

`ruby tools/cap_status_audit.rb NEW_OUTPUT_DIR` は `README.md` Project status 9能力（C1–C9）に対応する W172–W180 全 9 Lean モジュール・54 コア定理の `#print axioms` 公理監査および CRuby 3.4.13 / RSpec 3.13.6 / Minitest / Rails 8.0.5.2 ActiveRecord / SQLite3 WAL ライブプローブを一括検証し、`project_status_audit.json` を出力する。`arbitrary_rails_app_verification`・`fully_automated_normative_recovery`・`whole_program_unconditional_decision` は常に `unknown`、`normative_approved` は常に `false` を維持する。詳細は [docs/project-status-plan.md](file:///C:/Users/issei/orca/lean-ruby-transpiler/docs/project-status-plan.md) を参照。再現テストは `ruby -Itest test/cap_status_audit_test.rb`。

### `LeanRuby.Emit.printExpr` 全域化および開世界サブセット拡大検証群（W182–W187）

`ruby tools/open_world_audit.rb NEW_OUTPUT_DIR` は W182–W186 の全 5 領域・全 5 新規 Lean モジュール（計 34 定理：`LeanRuby.Emit.TotalPrintExpr` 10 定理、`OpenBrokerSync` 6 定理、`OpenRaftPaxos` 6 定理、`OpenNonStructMatcher` 6 定理、`OpenSqlTriggers` 6 定理）について、(1) `LeanRuby/Emit/Expr.lean` の `partial` キーワード 0 件確認、(2) 全モジュールの禁止トークン（`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`extern`）0 件確認、(3) `#print axioms` による標準公理（`propext`/`Classical.choice`/`Quot.sound`）限定監査、(4) CRuby 3.4.13 / 実 TCP ループバック＋SQLite WAL＋OS 子プロセス / Rails 8.0.5.2 ActiveRecord 5 SQLite WAL シャード / RSpec 3.13.6 / SQLite 2.6.0 トリガの 5 領域ライブプローブ、(5) すべての開世界・決定不能境界が厳密に `"unknown"` を維持すること、を一括検証し `open_world_audit.json` を出力する。詳細は [docs/open-world-expansion-plan.md](file:///C:/Users/issei/orca/lean-ruby-transpiler/docs/open-world-expansion-plan.md) を参照。再現テストは `ruby -Itest test/open_world_audit_test.rb`。

### 動的モンキーパッチ・C 拡張/FFI・CRuby C VM 精密化・固定 Rails 8 全 7 層検証群（W188–W192）

`ruby tools/deep_verification_audit.rb NEW_OUTPUT_DIR` は W188–W191 の全 4 領域・全 4 新規 Lean モジュール（計 24 コア定理：`DeepMonkeyPatch` 6 定理、`DeepCExtFfi` 6 定理、`DeepCrubyCVm` 6 定理、`DeepRailsFullstack` 6 定理）について、(1) 禁止トークン（`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`extern`/`partial`）0 件確認、(2) `#print axioms` による標準公理限定監査、(3) CRuby 3.4.13（MRO / BOP 隔離子プロセス）・実 `gcc -O2 -shared` DLL＋`Fiddle 1.1.6`・実 `RubyVM::InstructionSequence.compile` トレース・実 Rails 8.0.5.2 ActiveRecord＋SQLite3 2.6.0 WAL 7 層スタックのライブプローブ、(4) 数学的決定不能境界・未モデル化 C VM/外部バイナリ/無仕様任意アプリ・規範自動承認が厳密に `"unknown"` / `normative_approved: false` を維持すること、を一括検証し `deep_verification_audit.json` を出力する。詳細は [docs/deep-verification-plan.md](file:///C:/Users/issei/orca/lean-ruby-transpiler/docs/deep-verification-plan.md) を参照。再現テストは `ruby -Itest test/deep_verification_audit_test.rb`。

### フロンティア検証拡張群（W193–W198：`printExpr` 全ブランチ・本物 `ruby.h` `.so`・拡張 C VM・Multi-Paxos/MVCC/CTE・複雑 Rails 8 評価ハーネス）

`ruby tools/frontier_audit.rb NEW_OUTPUT_DIR` は W193–W197 の全 5 領域・全 5 新規 Lean モジュール（計 31 コア定理：`LeanRuby.Emit.FullPrintExpr` 7 定理、`NativeRubyCExt` 6 定理、`DeepCrubyCVmExt` 6 定理、`FrontierConsensusMvcc` 6 定理、`FrontierRailsEval` 6 定理）について、(1) `LeanRuby/Emit/Expr.lean` の `partial` 0 件および全モジュールの禁止トークン 0 件確認、(2) `#print axioms` による標準公理限定監査、(3) Prism 2.1.0 + CRuby 3.4.13 16 構文差分・本物 `#include <ruby.h>` `.so` ビルド＆子プロセス `require`・拡張 `InstructionSequence` トレース・TCP 遅延/分断 Multi-Paxos/Raft/Joint Consensus＋SQLite WAL CTE/MVCC・複雑 Rails 8 ActiveRecord（`has_many :through` / ポリモーフィック / 複合スコープ / `GROUP BY HAVING`）の 5 領域ライブプローブ、(4) 未インストール外部 DB/ブローカ（`blocked_not_installed`）・実 AI 比較/人間評価（`not_run`）・数学的決定不能境界（`unknown`）・`normative_approved: false` の厳格維持、を一括検証し `frontier_audit.json` を出力する。詳細は [docs/frontier-verification-plan.md](file:///C:/Users/issei/orca/lean-ruby-transpiler/docs/frontier-verification-plan.md) を参照。再現テストは `ruby -Itest test/frontier_audit_test.rb`。

### Cloudflare 実環境（D1・Workers AI）・`printExprTail` 全域化・`insns.def` 直接パーサ検証群（W199–W203）

`ruby tools/cloudflare_deep_audit.rb NEW_OUTPUT_DIR` は W199–W202 の全 4 領域・全 4 新規 Lean モジュール（計 25 コア定理：`LeanRuby.Emit.TailAndNumPrint` 7 定理、`CrubyInsnsDefParser` 6 定理、`CloudflareD1Sync` 6 定理、`CloudflareAiEval` 6 定理）について、(1) `LeanRuby/Emit/Expr.lean` の `partial` 0 件・`LeanRuby/Emit/Tail.lean` の `partial def printExprTail` 0 件および全モジュールの禁止トークン 0 件確認、(2) `#print axioms` による標準公理（`propext`/`Classical.choice`/`Quot.sound`）限定監査、(3) Prism 2.1.0 + CRuby 3.4.13 14 差分プローブ・実 CRuby 3.4.13 `RubyVM::INSTRUCTION_NAMES` & `InstructionSequence` と `DEFINE_INSN` パーサ照合・実 `wrangler.cmd d1 execute`（`--local` 決定論実行および自動破棄付き `--remote` Cloudflare Edge D1 実証）・実 Cloudflare Workers AI（`wrangler.cmd dev` + `env.AI.run` 実 GPU 推論＋仕様限定ゼロハルシネーションゲート）の 4 領域プローブ、(4) PII/Account ID 漏洩 0 件（`account_id_redacted: true`）・`human_understanding_evaluation: "not_run"`・`live_postgresql_server_execution: "blocked_not_installed"`・`llm_stochastic_generalization: "unknown"`・`normative_approved: false` の厳格維持、を一括検証し `cloudflare_deep_audit.json` を出力する。詳細は [docs/cloudflare-tail-insns-plan.md](file:///C:/Users/issei/orca/lean-ruby-transpiler/docs/cloudflare-tail-insns-plan.md) を参照。再現テストは `ruby -Itest test/cloudflare_deep_audit_test.rb`。

### 全 A トラック拡張検証群（W204–W210：`Tail.lean` 完全全域化・12 命令 `insns.def`・Cloudflare DO/Queues・実 PostgreSQL 18.7・OSS 構成 Rails 8・worktree 衛生監査）

`ruby tools/all_a_tracks_audit.rb NEW_OUTPUT_DIR` は W204–W209 の全 6 トラック・全 5 新規 Lean モジュール（計 30 コア定理：`LeanRuby.Emit.TailAnalysis` 6 定理、`CrubyInsnsDefExtended` 6 定理、`CloudflareDoQueues` 6 定理、`PostgresqlLiveMvcc` 6 定理、`OssRailsBenchmark` 6 定理）および非破壊的 worktree 衛生監査について、(1) `LeanRuby/Emit/Expr.lean` と `LeanRuby/Emit/Tail.lean` の双方で `partial` 0 件および全モジュールの禁止トークン 0 件確認、(2) `#print axioms` による標準公理限定監査、(3) 実 Prism 2.1.0 + CRuby 3.4.13 6 差分プローブ・CRuby 3.4.13 12 命令 `DEFINE_INSN` 直接パーサ照合・実 `wrangler.cmd dev --local` `workerd`（Durable Objects SQLite アクタ＋Queues リトライ/DLQ）・実 **PostgreSQL 18.7**（`pg 1.7.1`＋Rails 8 ActiveRecord `REPEATABLE READ` Write Skew 反例 vs `SERIALIZABLE` SSI `SQLSTATE 40001`・`SELECT ... FOR UPDATE`・`SAVEPOINT`）・クリーンルーム OSS 構成 Rails 8（Discourse / Mastodon / Redmine パターン）抽出/リプレイベンチマーク・非破壊的 worktree 衛生監査（[docs/worktree-hygiene-audit.md](file:///C:/Users/issei/orca/lean-ruby-transpiler/docs/worktree-hygiene-audit.md)）の 6 領域ライブプローブ、(4) PII/Account ID/ユーザーパス漏洩 0 件・`live_postgresql_server_execution: "executed_live_postgresql_18"`・未導入 `live_mysql_server_execution`/`live_redis_kafka_server_execution: "blocked_not_installed"`・`human_understanding_evaluation: "not_run"`・`normative_approved: false`・決定不能境界 `"unknown"` の厳格維持、を一括検証し `all_a_tracks_audit.json` を出力する。詳細は [docs/all-a-tracks-plan.md](file:///C:/Users/issei/orca/lean-ruby-transpiler/docs/all-a-tracks-plan.md) を参照。再現テストは `ruby -Itest test/all_a_tracks_audit_test.rb`。

### オプション項目 1 完全拡張検証群（W211–W216：`LeanRuby/Emit/` 全体 `partial` 0 件化・外部 MySQL/Redis/Kafka・実在 MIT Rails `ankane/blazer` 直接抽出・旧 22 worktree 退避統合・30 命令 `insns.def`）

`ruby tools/opt_track1_audit.rb NEW_OUTPUT_DIR` は W211–W215 の全 5 トラック・全 4 新規 Lean モジュール（計 24 コア定理：`LeanRuby.Emit.EmitterTotal` 6 定理、`ExternalBrokerMysqlSemantics` 6 定理、`RealOssRailsExtraction` 6 定理、`CrubyInsnsDef30` 6 定理）および旧 22 worktree 退避・検証済み統合（`gap-37`, `replay211`, `Rails/Gen02.lean`, `LeanRuby/IR/*`, `Rails/ML50/*`, `ML50IR/*`）について、(1) `LeanRuby/Emit/` 配下全 15 `.lean` ファイルの `partial` 0 件および全モジュールの禁止トークン 0 件確認、(2) `#print axioms` による標準公理限定監査、(3) Prism 2.1.0 + CRuby 3.4.13 入力ガード/ADT 5 プローブ・実 TCP RESP2 ループバックプローブ＆未導入 MySQL/Redis/Kafka `blocked_not_installed` 検証・実在 MIT Rails リポジトリ `ankane/blazer`（ピン留め SHA・一時クローン自動削除）直接 Prism 解析・worktree 衛生＆統合ファイル検証・CRuby 3.4.13 30 命令 `DEFINE_INSN` 直接パーサ照合の 5 領域プローブ、(4) PII/ユーザーパス漏洩 0 件・`human_understanding_evaluation: "not_run"`・`normative_approved: false`・未導入外部サーバ `blocked_not_installed`・決定不能境界 `"unknown"` の厳格維持、を一括検証し `opt_track1_audit.json` を出力する。詳細は [docs/opt-track-1-plan.md](file:///C:/Users/issei/orca/lean-ruby-transpiler/docs/opt-track-1-plan.md) を参照。再現テストは `ruby -Itest test/opt_track1_audit_test.rb`。

### オプション項目 2 完全拡張検証群（W217–W222：`LeanRuby/` 全体 52 ファイル `partial` 0 件化・60 命令 `insns.def`・実在 MIT `varvet/pundit`＋`heartcombo/devise` 直接抽出・49 ローカルブランチ整理・CI 配線）

`ruby tools/opt_track2_audit.rb NEW_OUTPUT_DIR` は W217–W221 の全 5 トラック・全 4 新規 Lean モジュール（計 24 コア定理：`LeanRuby.Frontend.FrontendTotal` 6 定理、`LeanRuby.RubyImport.RubyImportTotal` 6 定理、`CrubyInsnsDef60` 6 定理、`RealOssPunditDeviseExtraction` 6 定理）およびローカルブランチ衛生・CI 配線について、(1) `LeanRuby/` 配下 **全 52 `.lean` ファイルすべて** の `partial` 0 件および全モジュールの禁止トークン 0 件確認、(2) `#print axioms` による標準公理限定監査、(3) Frontend ライブコンパイル 3 プローブ・RubyImport ライブインポート 3 プローブ・CRuby 3.4.13 **60 命令**（基本 110 命令の 54.5%）`DEFINE_INSN` 直接パーサ照合・実在 MIT リポジトリ `varvet/pundit`＋`heartcombo/devise`（28 ファイル直接 Prism 解析・実動的メタプログラミング 13 箇所 fail-closed 検出・一時クローン自動削除）・ローカルブランチ衛生＆ `.github/workflows/formal_audit_suites.yml` 確認の 5 領域プローブ、(4) PII/ユーザーパス漏洩 0 件・`human_understanding_evaluation: "not_run"`・`normative_approved: false`・決定不能境界 `"unknown"` の厳格維持、を一括検証し `opt_track2_audit.json` を出力する。詳細は [docs/opt-track-2-plan.md](file:///C:/Users/issei/orca/lean-ruby-transpiler/docs/opt-track-2-plan.md) を参照。再現テストは `ruby -Itest test/opt_track2_audit_test.rb`。

### CRuby 3.4.13 全 110 基本命令（＋1対1 `trace_*` 220/220 命令）`DEFINE_INSN` 直接パーサ完遂（W223–W224）

`ruby tools/cruby_insns_def_110.rb SCENARIO.json OUTPUT_DIR` は CRuby 3.4.13 の全 110 基本命令（100.0% 厳密集合一致・欠落 0・余剰 0）および 1 対 1 `trace_*` 全単射（計 **220/220 命令**）を直接 `DEFINE_INSN` 宣言からパース・スタック増減算出・操作意味論検証する。`Rails/CrubyInsnsDef110.lean` の 8 定理（`all_110_base_insns_distinct_and_complete`, `all_110_define_insns_stack_delta_exact`, `parsed_wc_locals_and_int2fix_specializations_sound`, `parsed_constants_globals_specials_defined_sound`, `parsed_splat_expand_pattern_string_sound`, `parsed_opt_with_case_dispatch_once_sound`, `parsed_define_send_super_throw_builtin_sound`, `unmodeled_c_macro_or_open_world_c_builtin_fails_closed`）はすべて標準公理のみで証明され、実 CRuby 3.4.13 `RubyVM::INSTRUCTION_NAMES` & `InstructionSequence.compile` と照合される。`full_cruby_c_macro_preprocessor`・`c_compiler_tcb_gcc_clang`・`unmodeled_vm_c_helper_calls` および不透明 C ビルトインポインタは厳密に `"unknown"` を維持する。再現テストは `ruby -Itest test/cruby_insns_def_110_test.rb`。

### 多言語ネイティブ検証・トランスパイル基盤（Python 3.12・Java 21・Kotlin 2.2.21、W225–W229）

`ruby tools/polyglot_py_java_kt_audit.rb NEW_OUTPUT_DIR` は W225–W228 の全 4 トラック・全 4 新規証明モジュール（計 24 コア定理：`LeanRuby.Emit.MultiTarget` 6 定理、`PythonDeepVerification` 6 定理、`JavaDeepVerification` 6 定理、`KotlinDeepVerification` 6 定理）および `LeanRuby/` 全 54 `.lean` ファイルの `partial` 0 件化を一括検証し、`polyglot_py_java_kt_audit.json` を出力する。

- **W225** (`LeanRuby/Emit/MultiTarget.lean`, `LeanRuby/Emit/MultiTargetProofs.lean`, `tools/multi_target_emitter.rb`, `test/multi_target_emitter_test.rb`): 全域（`partial` 0 件）Lean 4 → Python 3.12 / Java 21 / Kotlin 2.2.21 マルチターゲットエミッタと CRuby 3.4.13・CPython 3.12.10・OpenJDK 21・Kotlin 2.2.21 の 4 言語実ランタイム差分実行（28/28 ベクタ完全一致）。
- **W226** (`Rails/PythonDeepVerification.lean`, `tools/python_deep_verification.rb`, `test/python_deep_verification_test.rb`): 実 CPython 3.12.10（`dis` 140 命令・`ast`・`pytest 9.1.1`・`gcc` `ctypes.CDLL`・`sqlite3` WAL・`threading.Lock`）によるバイトコード精密化・床除算/ゼロ除算・モンキーパッチ/デッドロック反例・`eval`/不透明 C 拡張 fail-closed。
- **W227** (`Rails/JavaDeepVerification.lean`, `tools/java_deep_verification.rb`, `test/java_deep_verification_test.rb`): 実 OpenJDK 21（`javac`・`javap -c`・`java`）による JVM バイトコード精密化・`int32` ラップオーバーフロー vs `Math.addExact`・ゼロ除算 `ArithmeticException`・ロック循環デッドロック vs 順序ロック/原子的残高保存・Reflection/不透明 JNI fail-closed。
- **W228** (`Rails/KotlinDeepVerification.lean`, `tools/kotlin_deep_verification.rb`, `test/kotlin_deep_verification_test.rb`): 実 Kotlin 2.2.21（`K2JVMCompiler`・`javap -c`・`kotlinx-coroutines 1.8.0`）による null 安全/Elvis/`!!` NPE 反例・`sealed class` `when` 網羅性・`tailrec`・`Mutex.withLock` 残高保存 vs 無同期コルーチン競合反例・Java プラットフォーム型 (`String!`) / `kotlin-reflect` fail-closed。

`full_arbitrary_polyglot_equivalence`・`arbitrary_python_eval_exec`・`cpython_c_vm_unmodeled_subsystems`・`hotspot_jit_c2_compiler_tcb`・`arbitrary_java_reflection_classloading`・`opaque_jni_native_library`・`kotlin_k2_compiler_and_jvm_tcb`・`java_platform_type_nullability_escape`・`arbitrary_kotlin_reflection_and_bytecode_weaving`・`whole_program_unconditional_decision` は常に `"unknown"`、`human_understanding_evaluation` は `"not_run"`、`normative_approved` は `false` を維持する。詳細は [docs/python-java-kotlin-plan.md](docs/python-java-kotlin-plan.md) を参照。再現テストは `ruby -Itest test/polyglot_py_java_kt_audit_test.rb`。

### Track A＋Track C 拡張検証群（E2E 合成証明・高階/多態・RSpec 階層/リクエストスペック・状態遷移 CEGIS・拡張ドメイン曖昧性、W230–W235）

`ruby tools/track_ac_audit.rb NEW_OUTPUT_DIR` は W230–W234 の全 5 トラック・全 5 新規証明モジュール（計 30 コア定理：`LeanRuby.Emit.EndToEndBridge` 6 定理、`CompilerHigherOrderPoly` 6 定理、`RspecHierarchyRequestExtract` 6 定理、`StatefulMultiMethodCegis` 6 定理、`ExtendedDomainAmbiguity` 6 定理）および `LeanRuby/` 全 55 `.lean` ファイルの `partial` 0 件化を一括検証し、`track_ac_audit.json` を出力する。

- **W230** (`LeanRuby/Emit/EndToEndBridgeProofs.lean`, `tools/e2e_compiler_bridge.rb`, `test/e2e_compiler_bridge_test.rb`): 本番 `compileExpr`→`printExpr`/`printExprTail`→パーサ→YARV 実行の E2E 合成証明（`partial` 0 件）と実 `lake env lean --run`＋Prism 2.1.0＋CRuby 3.4.13 `InstructionSequence.compile` による 22/22 E2E ベクタ検証。
- **W231** (`Rails/CompilerHigherOrderPoly.lean`, `tools/compiler_higher_order_poly.rb`, `test/compiler_higher_order_poly_test.rb`): 脱関数化クロージャ・`Array#map`/`select`/`reduce`・`Hash#transform_values`・相互再帰トランポリン・辞書渡し多態（`MonoidDict`/`OrdDict`）の Lean 証明と不純クロージャ／非減少再帰反例・動的 `Proc` fail-closed。
- **W232** (`Rails/RspecHierarchyRequestExtract.lean`, `tools/rspec_hierarchy_request_extract.rb`, `test/rspec_hierarchy_request_extract_test.rb`): `describe`/`context`・`before`/`after` フック順序・静的 `shared_examples`/`it_behaves_like`・`subject`/`let` 上書き・Rails 8 リクエストスペック（HTTP ステータス・JSON・`change(Model, :count)`）の RSpec 3.13 実測 1 対 1 照合と動的 `include_examples`/ループ fail-closed。
- **W233** (`Rails/StatefulMultiMethodCegis.lean`, `tools/stateful_multi_method_cegis.rb`, `test/stateful_multi_method_cegis_test.rb`): 複数メソッド横断 ActiveRecord SQLite WAL 状態遷移に対する長さ k 区別シーケンス CEGIS（`deposit`→`reserve`→`withdraw` で総残高 vs 利用可能残高を分離、キャンセル後 `capture` 反例、予算枯渇・外部 Webhook fail-closed、`normative_approved: false`）。
- **W234** (`Rails/ExtendedDomainAmbiguity.lean`, `tools/extended_domain_ambiguity.rb`, `test/extended_domain_ambiguity_test.rb`): 実 CRuby 3.4.13 `BigDecimal` 丸めモード（`ROUND_HALF_UP` vs `ROUND_HALF_EVEN` の `2.5` 証人と非中点全整数一致）、日時期限・UTC/`+09:00` JST 日跨ぎ境界、Array 階層（List/Bag/Set）・Hash マージ衝突の曖昧性証明と `NaN`/DST/独自比較子 fail-closed。

詳細は [docs/track-ac-plan.md](docs/track-ac-plan.md) を参照。再現テストは `ruby -Itest test/track_ac_audit_test.rb`。

### Zenn 構想完遂（P1–P6）＋Rust 1.96.1 ネイティブ対応・5 言語差分検証群（W236–W242）

`ruby tools/zenn_rust_complete_audit.rb NEW_OUTPUT_DIR`（または `ruby bin/rubylemma audit NEW_OUTPUT_DIR`）は W236–W241 の全 6 トラック・全 6 新規証明モジュール（計 36 コア定理：`OgisLlmSubsumption` 6 定理、`RspecFactoryStubAssumptions` 6 定理、`SpecToPbtAndStaleSync` 6 定理、`ExternalOssOgisBenchmark` 6 定理、`RustDeepVerification` 6 定理、`LeanRuby.Emit.RustTarget` 6 定理）、`LeanRuby/` 全 57 `.lean` ファイルの `partial` 0 件化、および `bin/rubylemma` CLI・`rubylemma.gemspec` パッケージングを一括検証し、`zenn_rust_complete_audit.json` を出力する。

- **W236** (`Rails/OgisLlmSubsumption.lean`, `tools/ogis_llm_subsumption.rb`, `test/ogis_llm_subsumption_test.rb`): プロバイダ抽象化 LLM 候補＆一般性質提案ループ、Lean 4 包摂・区別入力 `(101, 10)`・一般性質（`le_price`/`zero_rate`/`full_rate`）証明、ハルシネーション候補自動却下、対話/スクリプト人間承認、および新規 RSpec 回帰テスト自動書き戻し。
- **W237** (`Rails/RspecFactoryStubAssumptions.lean`, `tools/rspec_factory_stub_assumptions.rb`, `test/rspec_factory_stub_assumptions_test.rb`): `FactoryBot` トレイト/上書き・`let!` DB レコード・有界 `allow(...).to receive(...)` の明示的仮定抽出（`AssumedContract → Property`）とスタブドリフト反例・`allow_any_instance_of`/`receive_message_chain` fail-closed。
- **W238** (`Rails/SpecToPbtAndStaleSync.lean`, `tools/spec_to_pbt_and_stale_sync.rb`, `test/spec_to_pbt_and_stale_sync_test.rb`): 承認済み仕様→実行可能 Ruby PBT RSpec（500+ 試行＋境界値＋区別入力＋シュリンク）自動生成、`source_sha256`/`schema_sha256`/`spec_sha256` による `stale` 検知、および PR 差分レポート自動出力。
- **W239** (`Rails/ExternalOssOgisBenchmark.lean`, `tools/external_oss_ogis_benchmark.rb`, `test/external_oss_ogis_benchmark_test.rb`): 実在 MIT OSS 3 リポジトリ（`ankane/blazer`・`varvet/pundit`・`heartcombo/devise`、一時クローン自動削除）に対する 54 問・11,447 行実測 OGIS/QA ベンチマーク（ゼロハルシネーション、`human_understanding_evaluation: "not_run"`、`normative_approved: false`）。
- **W240** (`Rails/RustDeepVerification.lean`, `tools/rust_deep_verification.rb`, `test/rust_deep_verification_test.rb`): 実 `rustc 1.96.1` による借用検査（`E0382`/`E0499`/`E0502`）・`i32::checked_add` vs `wrapping_add`・8 スレッド `Arc<Mutex>` 残高保存 vs ロック循環デッドロック・`unsafe`/不透明 FFI fail-closed。
- **W241** (`LeanRuby/Emit/RustTarget.lean`, `LeanRuby/Emit/RustTargetProofs.lean`, `tools/five_lang_differential.rb`, `test/five_lang_differential_test.rb`): 全域（`partial` 0 件）Lean 4 → Safe Rust（`#![forbid(unsafe_code)]`）エミッタおよび CRuby 3.4.13・CPython 3.12・OpenJDK 21・Kotlin 2.2.21・Rust 1.96.1 の **5 言語同時実ランタイム差分実行（28/28 ベクタ完全一致）**。
- **W242** (`bin/rubylemma`, `rubylemma.gemspec`, `tools/zenn_rust_complete_audit.rb`, `test/zenn_rust_complete_audit_test.rb`): 統一 CLI・RubyGem パッケージングおよび全 36 定理・57 ファイル統合監査。

詳細は [docs/zenn-rust-complete-plan.md](docs/zenn-rust-complete-plan.md) を参照。再現テストは `ruby -Itest test/zenn_rust_complete_audit_test.rb`。

### GEN-01/04/05.WAL.W71　全順序での残高の上下限

`bounds` があると、`ruby tools/gen_wal.rb MODEL.json NEW_OUTPUT_DIR` は行ごとの `any_order_bounds` を出力する。`proved` は、登録した各依頼を1回ずつ並べた任意の順列について、任意のコミット直後と初期状態で上下限を守るという Lean 定理 `safePlanRow` が検査を通ったことを表す。実行した順序での違反は引き続き `bound_violations` で確認する。観測した範囲での `reproduced` と全順序の証明結果は別に表示する。

1. `GenWal.plan_range` は加減算の純増減を計算する。連続する処理では増減の範囲を足し、分岐では両方の結果を含む範囲を取る。`any_plan_order` は依頼単位の最大減少量と最大増加量の合計が初期残高からの余裕に収まることを使う。
2. 上記で証明できない場合は、ガードが成立したときの各操作が上下限を守り、見送り時は残高が変わらないことを示せれば、`invariant_plan_order` を適用する。例えば残高5から4と3を引き落とす際、各回で必要残高を確認すれば合計7でも下限0を守れる。

いずれの証明も生成できない場合や証明の検査に失敗した場合、その行は `unknown` とする。分岐間の相関を捨てるため安全なモデルでも未証明となりうる。対象は Lean の整数モデルで、SQLite の全実装、コミット前の一時残高、任意の割り込み、未観測順序での64ビット演算の安全性は保証しない。

### GEN-01/04/05.WAL.W72　各書き込み直後の64ビット整数範囲

`any_order_int64` は対象行ごとに、登録した各依頼を1回ずつ実行する任意のコミット順で、各 `db_add` 直後の値が符号付き64ビット整数の範囲内に収まるかを示す。業務上の残高制約 `bounds` を指定しない場合にも出力する。

`GenWal.batch_peaks` と `plan_peaks` は、空の接頭辞から最後の更新まで、各時点の増減量の上下限を計算する。連続する処理では先行部分の純増減を後続部分の途中の値に加える。分岐では両方の経路を含める。`GenWal.any_order_int64` は、処理中の依頼を先行コミットの集合から外し、他の依頼による増減と現在の依頼の途中の値を合成する。行ごとの `safeWrites` が Lean の検査を通った場合だけ `proved` になる。

例として、初期値が上限より3小さく、依頼が順に [+2]、[-2]、[+2,-2] の場合、入力順と逆順ではあふれない。[0,2,1] の順では依頼2の最初の更新で上限を超える。後で相殺されても全順序の安全性は証明できない。

実行されない分岐やガードで見送られる処理も計算に含めるので、実際には安全な場合にも `unknown` になりうる。保証対象はモデルに含まれる行への加算で、任意の SQL 式、DB エンジンの実装、外部プロセスによる未記録の更新は含まない。

### GEN-01/04/05.WAL.W73　ガードによる途中の書き込みの保護

WAL.W72 の判定だけでは安全性が分からないとき、`any_order_int64` は依頼の開始時に再評価する `guards` も使う。各依頼について、先行コミットから得られる開始値の範囲と、ガードが真になる範囲を組み合わせる。複合条件の否定は比較演算子を反転し、論理積と論理和を入れ替えて範囲を見積もる。SQL、実行時の判定、Lean の命題には元の式を使う。

`GenWal.guarded_order_int64` は先行する全書き込みが範囲内に収まることを帰納的に示す。生成した `safeWrites` は各ガードが偽なら更新がないこと、真なら全書き込みの途中の値も安全であることを検査する。例えば上限を M とすると、+2 の直後に -2 を行う依頼には開始値が M-2 以下という条件で十分。M-1 以下に緩めると途中であふれうる。

この判定ではトランザクション内部の `db_if` について両経路を含む範囲を使う。行同士の相関を必要とする場合や、この範囲が広すぎる場合は安全でも unknown になりうる。実行順を直接検査する `orders` の結果は別に扱う。

### GEN-01/04/05.YARV.W1　整数式のソースと実コンパイル結果の照合

`ruby tools/yarv_source_bridge.rb EXPRESSION.json NEW_OUTPUT_DIR` は、例えば次の入力をとる。

```json
{"params":["n","limit"],"body":"!((n - 1) * (n + 1) <= limit)"}
```

Prism から式を読み、同じ本体を引数付き proc として CRuby でコンパイルする。CLI は入力の proc を実行しない。対象は整数引数、整数・真偽値リテラル、括弧、整数の加減乗算・比較、否定から成る単一の式。未対応の命令や呼び出し情報、複数文、動的呼び出しは unknown。出力の `report.json` は本体のハッシュ、引数、実行環境、コンパイルした proc を含む ISeq バイナリのハッシュ、変換した命令列と Lean 証明の検査結果を記録する。W223 由来の `compile_live` でも `source_sha256` をソース用、`iseq_sha256` を `to_binary` のバイト列用に分離した。従来の `iseq_sha256` はソースのハッシュだった。

`source_yarv.lean` の `decodedBlock` はスロット番号、演算子、フラグ、引数個数を含む元の命令を Lean でデコードしてインポート結果と照合する。`emittedMatches` は構文木から得た式のコンパイル結果と、末尾の leave まで一致することを示す。`rawSourceReturns` は任意の整数引数で、式の評価とデコード後の命令列の実行がともに定義され、同じ値を返すことを示す。テスト入力の有限集合に限定しない。

この定理は Prism の解析と式への変換、実行中の CRuby が返す ISeq の抽出、組み込み演算子の通常の振る舞いを前提とする。任意の Ruby コード、演算子の再定義、C 実装、JIT の正しさは未証明。W223 の命令集合の網羅率からこれらの意味保存を推論しない。

### GEN-01/04/05.YARV.W2　整数引数の分岐

YARV.W1 の式に、比較などの真偽値を条件とする if / elsif / else、unless、三項演算子とその入れ子を追加した。各枝には値を返す式が必要になる。例として {"params":["a","b"],"body":"a > b ? a-b : b-a"} を tools/yarv_source_bridge.rb に渡せる。

Prism から作る ProcTree と CRuby が出力したラベル付き命令列を別々に取り込む。decodedBlock でラベル解決を、emittedMatches で到達しない pop を含む命令列の一致を確認する。sourcePaths は AtPC.choose で両方の経路を証明する。rawSourceReturns は任意の整数引数について、取り込んだ命令列の評価結果が式の値になることを示す。

Prism の解析、命令の取り込み、組み込み演算の意味は信頼境界に含む。CRuby コンパイラ全体の正しさは未証明。整数を直接条件にする式や未対応の呼び出しを含む枝は unknown とする。

### GEN-01/04/05.YARV.W3　短絡条件のジャンプ先

比較を && や || で結んだ条件のうち、各比較が branchunless と jump に変換されるものに対応する。例は a > 0 || b > 0 && a < b ? 1 : 0。ProcPlan.expand は左辺で結果が決まる経路と右辺に進む経路を分ける。ProcGuard.lower_length は入れ子の深さによらず、各条件の幅と出力命令数が一致することを示す。各プログラムの emittedMatches と rawSourceReturns は W2 と同じく実際に取り込んだ命令列を対象とする。

CRuby 3.4.13 では (a > 0 || b > 0) && a < b ? 1 : 0 の括弧内に dup / branchif / pop が現れた。値をスタックに残すこの形式は W3 の対象外で、結果は unknown となる。

### GEN-01/04/05.YARV.W4　値を返す短絡式

W3 で未対応だった (a > 0 || b > 0) && a < b ? 1 : 0 を含め、dup、branchif または branchunless、pop の順に出力される短絡式を扱う。例えば a > 0 && b は a が正なら整数 b、そうでなければ false を返す。右辺の値を真偽値には変換しない。

ProcValue.eval が元の式を評価し、ProcValue.lower が左辺と右辺の長さから飛び先を計算する。AtPC.short は、短絡時には複製した値の一方がスタックに残り、続行時には pop の後で右辺を評価することを示す。ProcValue.lower_length は開始位置を変えても命令数が変化しないことを示す。取り込み側のラベル解決と命令列の一致は decodedBlock と emittedMatches で照合する。

証明は両辺がモデル内で定義される場合に限る。実行されない側に未対応のメソッドや副作用を含む場合も unknown とする。整数引数、組み込み演算、指定したコンパイル設定という W2 の前提は引き続き必要になる。

### GEN-01/04/05.YARV.W5　ローカル変数の代入と再代入

整数引数を持つブロックで、結果式に先行する代入列を扱う。例えば d = a - b; a = d * d; a > 0 ? a : b では、新規ローカル d に差を保存した後で引数 a を上書きする。各分岐内にも代入列を書ける。各枝には独立した初期化済み変数の一覧を渡す。

Prism が返すローカル変数の並びを CRuby の変数表と照合する。引数の個数はブロックの引数情報と別途照合し、残りのスロットの初期値を nil とする。decodeProc は変数表全体の長さから setlocal_WC_0 の添字を再計算する。AtPC.bind は右辺の評価が成功して得られた値で環境を更新し、次の命令から後続式の実行を証明する。rawSourceReturns の対象は任意の整数引数に対する取り込み後のプログラムの戻り値であり、外部の状態変化は含まない。

初期化前の読み出し、代入そのものを戻り値にする式、多重代入、外側のスコープへの書き込みは未対応。右辺や後続の演算を証明できない場合も unknown とする。

### GEN-01/04/05.YARV.W6　整数ローカルの複合代入

初期化済みの整数ローカルと整数引数を対象に +=、-=、*= を扱う。右辺の読み出しは更新前の環境を使う。例えば a += a*b; b -= a; a *= b の結果は a*(1+b)*(b-a*(1+b)) になる。右辺の演算は組み込み整数演算を前提とする。

後続式がある場合は AtPC.bind を使う。複合代入自体を返す場合には AtPC.storeReturn が dup、setlocal、後続のジャンプまたは leave を通じ、代入値が戻り値として残ることを示す。これはブロックの戻り値についての証明で、外部から観察可能な副作用は扱わない。未初期化変数、型の合わない更新、除算代入、論理代入は unknown とする。

### GEN-01/04/05.YARV.W7　RSpec の独自マッチャー本体の検証

次のような宣言を単独で含むファイルに対し、ruby tools/yarv_source_bridge.rb --matcher matcher.rb out_dir を実行する。出力先には新規ディレクトリを指定する。

    RSpec::Matchers.define :within_square do |center, limit|
      match do |actual|
        delta = actual - center
        delta *= delta
        delta <= limit
      end
    end

解析器は入力を実行せず、元の宣言全体から CRuby が生成した match ブロックを取り込む。report.json の params は外側の必須引数、実測値の順で、すべて整数を仮定する。matcher_yarv.lean の decodeClosure は getlocal_WC_1 と getlocal_WC_0 をそれぞれの変数表で検査する。captureIndex と innerIndex は両者の添字の範囲が重ならないことを示す。rawSourceReturns は取り込んだ命令列の戻り値を、matchBlockTruth はその真偽判定を式の意味と照合する。

proved の範囲は正方向の match 本体。RSpec の登録、メソッド探索、引数の受け渡し、期待値の一般化、Prism と CRuby 自体の正しさは含まない。外側の引数の書き換え、同名変数の隠蔽、追加の DSL 設定、任意のメソッド呼び出し、複数宣言を含むファイルは unknown となる。

### GEN-01/04/05.YARV.W8　複数の独自マッチャーと期待値の同時検証

ruby tools/yarv_source_bridge.rb --spec example_spec.rb out_dir で、同一ファイル内の RSpec::Matchers.define と RSpec.describe を照合する。入力は実行しない。トップレベルの各定義を個別にコンパイルし、マッチャー名と引数の個数で期待値を対応付ける。report.json にファイルの生バイトの SHA-256、定義の位置、各期待値の行・実測値・引数・極性・参照先を記録する。

    RSpec::Matchers.define(:above_limit) { |n| match { |x| x > n } }
    RSpec::Matchers.define(:positive_int) { match { |x| x > 0 } }
    RSpec.describe "integers" do
      it "checks both predicates" do
        expect(4).to above_limit(3)
        expect(0).not_to positive_int
      end
    end

spec_yarv.lean の allExpectations は入力の全期待値の連言。各項で、取り込んだ命令列の復号、ソース式の真偽値、命令列の実行結果が指定の期待値と整合することを検証する。否定は既定の not_to / to_not に限る。扱う値は整数リテラルで、各定義の本体については W7 の前提が適用される。

同名定義、未解決の呼び出し、フック、動的な引数、スキップ、期待値のない入力、未対応の文があればファイル全体を unknown とする。RSpec の動的ディスパッチ、外部の定義や設定、有限個の期待値からの普遍的な業務規則の導出はこの定理の範囲外。

### GEN-01/04/05.YARV.W9　一般化候補の検査と元の期待値の導出

W8 のファイルに対して ruby tools/yarv_source_bridge.rb --generalize example_spec.rb candidates.json out_dir を実行する。候補ファイルは全マッチャー名をキーとし、外側と内側の引数名だけを変数として使う Ruby の真偽式を値とする。例えば W8 の入力には次の候補を渡せる。

    {"above_limit":"x > n","positive_int":"x + 3 > 3"}

CLI は AI を呼び出さず、別途推測した候補を受け取る。候補は Prism で解析し、整数の加減乗算、比較、対応する論理演算に限定して Lean に変換する。Ruby や Lean の任意のコードとして実行しない。入力の不足、余分な定義、未対応の式は unknown とする。

各 Law は、任意の整数引数に対して元のマッチャーの真偽判定と候補の予測が一致するという命題である。verifiedLaws が全 Law の連言を証明する。generalizes は連言を仮定し、候補の具体値での計算と matchBlockTruth を使って、元の各期待値と命令列の結果を導く。allExpectations はこの二つを合成する。検証ごとに現在の定義・候補・期待値を取り込み直す。

例が 0 と 4 だけなら x > 1 でも x > 0 と同じ結果になるが、1 では異なる。有限例への一致だけでは proved にしない。定義的等価性と整数算術で示せない場合は、正しい候補でも unknown になりうる。証明範囲は取り込んだマッチャー本体であり、業務要件の一意性や RSpec の動的な呼び出し全体は含まない。

### GEN-01/04/05.YARV.W10　OpenCode Go での推測から Lean 検証まで

    ruby tools/yarv_source_bridge.rb --infer example_spec.rb inferred
    ruby tools/yarv_source_bridge.rb --generalize example_spec.rb inferred/candidates.json replay

1 行目は OpenCode CLI の opencode-go/deepseek-v4.1-flash を使う。入力の対応範囲は W8 と同じ。静的解析が完了してから各マッチャーの推測を最大 2 件並列で実行する。外部に渡す情報は変数を番号で表した命令列と引数の個数、具体的な整数の入力と期待する真偽値である。元のファイル全体、説明文、マッチャー名や変数名はプロンプトに含めない。数値や処理内容も外部に送信できない場合はローカルの候補を使う W9 を利用する。

全候補を構文検査して元の引数名に戻し、candidates.json に保存する。元の入力から証明を再構築し、W9 の verifiedLaws、generalizes、allExpectations を Lean で検証する。結果は report.json、証明は spec_yarv.lean に出力する。2 行目は保存した候補を使うため AI を呼び出さない。どちらのコマンドも新しい出力先を指定する。

OpenCode が利用できない場合は blocked、不完全な応答、ツール使用、候補の構文エラー、未証明の性質は unknown とする。候補の保存だけでは成功にならない。入力ファイルや AI 出力を Ruby として実行しない。

### GEN-01/04/05.YARV.W11　複数の spec とマッチャー定義の接続

    ruby tools/yarv_source_bridge.rb --spec path/to/app checked
    ruby tools/yarv_source_bridge.rb --infer path/to/app inferred
    ruby tools/yarv_source_bridge.rb --generalize path/to/app inferred/candidates.json replay

各モードで単一ファイルの代わりに spec ディレクトリを含むアプリのルートを渡せる。spec 配下の全 *_spec.rb を起点に、文字列リテラルの require_relative と、spec をロードパスとする require をたどる。RSpec 自体の読み込みは rspec、rspec/core、rspec/expectations を前提とする。別の spec だけが読み込む定義は参照できない。複数のファイルから読み込む共通の定義は一度だけ解析する。各定義と各期待値のファイル名と行を記録し、全期待値を一つの Lean 証明にまとめる。

report.json の project には起点、依存関係、到達した各ファイルの生バイトの SHA-256、参照されなかった Ruby ファイル名を記録する。ディレクトリ入力の source_sha256 はこの情報を JSON 化した値の SHA-256。未参照ファイルの内容は証明範囲外である。

この処理は Rails を起動しない。spec 外の読み込み、動的な読み込み、同名定義、未対応のトップレベル処理やフックがある場合は unknown とする。読み込み順、副作用、Rails の自動ロード、実際のロードパスは証明していない。例えば rails_example の rails_helper.rb が読み込む config/environment は対象外である。外部への送信範囲は W10 と同じで、--infer だけがモデルを呼び出す。

### GEN-01/04/05.YARV.W12　Rails 環境との境界と部分検証

    ruby tools/yarv_source_bridge.rb --coverage path/to/app coverage_dir

アプリを実行せず、spec の入口ごとの依存関係、解決できない読み込みの元ファイル・行・読み込み先、各ファイルの expect 呼び出しの位置と極性を report.json に記録する。expect_call_count は構文上の呼び出し数で、実行件数や証明件数ではない。構文エラーがある場合、Prism が復元できた範囲だけを列挙する。

全体を証明できないときは、問題のある読み込みに依存しない入口ごとに、到達するファイルだけを使って Lean を実行する。scope が isolated の結果は当該入口を単独で解釈したときの証明で、他の spec による再定義や副作用を保証しない。個別検証が通っても全体の status を proved には変更しない。CLI は全体の証明に成功した場合だけ終了コード 0 を返す。

ルートの .rspec にある静的な --require と -r は全入口からの依存として扱い、設定ファイルの生バイトのハッシュも記録する。未解決の設定は全入口に影響する。通常の --spec、--infer、--generalize でも未解決の設定や読み込みを無視しない。--coverage では外部 AI を呼び出さない。

### GEN-01/04/05.YARV.W13　実行した eq と元の期待値の対応

    ruby tools/yarv_source_bridge.rb --observe TRUSTED_ROOT observed_dir

このモードはテスト環境で実際に RSpec とアプリのコードを実行する。子プロセスはサンドボックスではない。DB や外部サービスへの副作用がありうるので、信頼済みのプロジェクトと破棄可能なテスト環境で使う。外部 AI は呼ばない。

整数・真偽値のリテラルを指定した eq に対して、比較直前の値と例の終了状態を記録する。ファイル・動詞の行・肯定否定・期待値をソースと照合する。ループの反復は個別のイベントになる。同じ行の複数の呼び出し、実行前後の spec の変更、失敗・保留、未実行箇所、未対応の比較がある場合は unknown とする。

report.json の events にソースの行・列、ファイルの生バイトと式の SHA-256、例 ID、実測値と期待値を記録する。observations.lean にイベント列のハッシュを付け、observedComparisons が有限個の比較について件数、非空性、真偽の一致を証明する。観測とその検証が完了した場合だけ status が observed となり終了コード 0 を返す。project_proof は unknown のままである。計測処理や RSpec 自体、DB の状態遷移、未実行の入力に対する正しさはこの定理の範囲外。

### GEN-01/04/05.YARV.W14　SQLite の操作履歴と期待値の照合

    ruby tools/yarv_source_bridge.rb --observe-db TRUSTED_ROOT targets.json observed_db

W13 と同様、信頼済みの RSpec とアプリを実行する。テスト専用の使い捨て DB を使うこと。targets.json は引数なしのアクセサー名を既存の GenDbDelta 形式に対応付ける。次の例では expect(used) の実測値を employees の id が 1 の行の leave_used と照合する。

    {"used":["UPDATE","employees","leave_used","id",1]}

UPDATE は監視セルを指定するタグであり、計測コードは更新 SQL を発行しない。各例の同じ SQLite 接続から BEGIN、INSERT、UPDATE、DELETE、COMMIT、ROLLBACK と期待値の比較時に、指定したセル群を一度の問い合わせで読む。順序はアクセサー名の昇順。対象行の不在は null、重複行や整数以外の値は未対応。指定しなかったアクセサーは W13 の期待値比較だけを検査する。

observedDbTransitions は記録された各履歴について、書き込み以外での値の保持、コミット時の値、ロールバックによる復元、トランザクションの対応、指定した実測値とセルの一致を検査する。DbHistory.rollbackRestores は検査を通るロールバックで保存値と復元値が等しいことを示す。書き込み自体の業務上の正しさ、別接続の操作、非同期処理、未観測の DB 状態は証明しない。セーブポイントや同じ例での複数接続には未対応。成功時も status は observed、project_proof は unknown となる。

### GEN-01/04/05.YARV.W15　名前付きセーブポイントと部分ロールバック

W14 の --observe-db で SQLite の SAVEPOINT、ROLLBACK TO、RELEASE を扱う。名前は英字または下線で始まる ASCII 識別子で、二重引用符も扱える。名前の大小文字は区別せず、同名の保存点は新しいものを優先する。Lean に渡すときは例ごとに識別子を自然数に置き換える。

DbHistory.seekRetained と rollbackToRestores は、検査を通った部分ロールバックで対象の保存値に戻り、それより新しい保存点だけが破棄されることを確認する。releaseKeepsState は解放時に値を維持し、対象とそれ以降の保存点を取り除いた状態で後続の履歴を検査することを示す。外側のトランザクションを取り消すと、解放済みの内側の変更も取り消される。

対象は同じ接続の観測履歴。完全な SQL 構文、未観測の更新、並行する接続間の分離は証明範囲外。認識できない制御文や閉じていない保存点は unknown とする。

### GEN-01/04/05.YARV.W16　SQLite の複数接続の観測

`--observe-db` は同一 example 内で同じ SQLite ファイルを使う複数の接続に、記録順に ID を割り当てる。接続 ID の欠落と番号の飛びを拒否する。すべての ID を省略した旧履歴は単一接続として読む。観測には直近のキャッシュされていない SELECT または記録対象の操作に使った接続を用いる。値の由来までは証明しない。

`DbHistory.isolated` は接続ごとの読み取り値とセーブポイント、共有のコミット済み値と世代、単一の書き手を追跡する。世代はモデル内の番号であり、WAL の物理位置とは独立している。古い読み取り世代からの書き込み、未コミット値の他接続への漏出、終了していないトランザクションを拒否する。書き込み後の値は観測入力であり、SQL 式の計算結果は未証明。

実測例は単一 Ruby スレッド上で二つの接続を交互に操作する。BEGIN DEFERRED 直後の計測用 SELECT 自体が読み取り時点を固定するため、計測なしの実行とは結果が異なり得る。対象は計測中の有限履歴に限る。別スレッドの網羅性、別 DB 間の原子性、ロック取得や配送の保証は含まない。結果は observed、プロジェクト全体は unknown のままとする。

### GEN-01/04/05.YARV.W17　遅延トランザクションの読み取り開始

W16 で BEGIN 直後に行っていた計測用 SELECT を、BEGIN と BEGIN DEFERRED では発行しない。DEFER は空の状態列で待機を記録する。キャッシュを使わない SELECT が成功し、EXPLAIN に main DB の Transaction 命令がある場合に ACQUIRE を記録する。SELECT 1 だけでは取得しない。最初が書き込みなら ActiveSupport の開始通知で直前の値を記録する。取得前の COMMIT と ROLLBACK は終了後の状態だけを照合する。

Lean の DbHistory.deferredNoRead は待機への遷移、DbHistory.acquireLatest は既知のコミット済み値と一致する取得で最新世代を固定する遷移を証明する。待機中の接続で取得を飛ばした書き込みや観測、未終了の待機は受理しない。

実測では定数 SELECT、他接続の更新、初回読み取り、再更新、再読み取り、終了後の読み取りで 2、2、4 を得た。EXPLAIN は命令の実行を保証しない。最初の SAVEPOINT や書き込み前の計測がロック取得時点を変える可能性、通知外の操作、別スレッドの網羅性は未証明。

### GEN-01/04/05.YARV.W18　初回アクセス前の SAVEPOINT

W17 に残っていた初回 SAVEPOINT 時の計測用 SELECT を取り除いた。SQLite が操作前にトランザクション外なら IMPLICIT_START、遅延開始後なら DEFER_SAVEPOINT として名前を記録する。初回アクセス前の ROLLBACK TO は最新の同名フレームを残し、RELEASE はそこまでを取り除く。最後のフレームを解放したとき、暗黙開始なら終了し、明示的な BEGIN があれば待機を続ける。

DbHistory.pinFrames は初回アクセス時にすべての待機フレームへ同じ値を割り当てても、名前で検索した結果が保存されることを示す。DbHistory.releaseLastPending は最後のフレームの解放による待機状態の違いを示す。実測は同一ファイル、単一スレッド、二接続の SQLite WAL を対象とした。通知外の操作、並行スレッド、SQL 実行計画と実行経路の一致は引き続き未証明。

### GEN-01/04/05.YARV.W19　RSpec の子スレッドで実行した SQL

`--observe-db` の子プロセスでは Thread.new、Thread.start、Thread.fork で生成したスレッドにテスト例の ID を引き継ぐ。RSpec の current_example は書き換えない。テスト例ごとに親を 0 とし、子孫には別の番号を割り当てる。接続の選択はテスト例とスレッドの組ごとに保持し、実際の SQLite 接続 ID は引き続き同じテスト例の全スレッドで共有する。

SQL 通知の開始から終了後の計測までに別 Fiber の SQL または観測が重なった場合、処理順を確定できないため unknown とする。同一 Fiber の入れ子の通知は許可する。例の終了時点で生きている子孫、所属を特定できない実行中の SQL、終了後の子孫からの SQL も受理しない。事前に作られたプールへのタスク委譲は自動追跡しない。

生成した observedDbWorkers は各 observe のイベント番号とスレッド番号を期待値側の列と照合する。DbHistory.sameWorker はこの検査が成功した任意の組の一致を示す。観測列そのものの完全性、SQL 書き込み元の真正性、全スケジュールでの直列化可能性やデッドロック不在は証明しない。スレッド情報がない旧形式からは observedDbWorkers を生成しない。

### GEN-01/04/05.YARV.W20　実行時間が重なる SQL の照合

W19 で一律に拒否した別 Fiber の重なりについて、通知開始、状態記録、通知終了に同じ論理時計で番号を付ける。番号は経過時間を表さない。intervals に重なった区間だけを保存し、SQL 開始時に未接続なら終了時に実接続を照合する。接続が途中で変化した場合や履歴に対応する接続がない場合は unknown とする。

DbHistory.checkOverlaps は開始順に並ぶ区間を対ごとに照合する。別接続の読み取り同士は許可する。読み取りと変更が重なる場合、読み取りの開始より前の履歴を step で再生し、既にその接続の読み取り値が固定されていることを要求する。開始順が逆の場合も同様である。各区間の変更の有無は同じ接続の状態記録と照合する。読み取りの取得と期待値の観測は変更に含めない。重なった二つの変更、同じ実接続の並行利用、読み取り時点が不明な競合は unknown に残す。

SQLite WAL でユーザー定義関数により読み取りを一時停止し、別接続で更新してから再開した。固定済みの読み手は終了まで 1、終了後には 2 を見た。同じ操作から明示トランザクションを除くと RSpec は成功しても検査結果は unknown になった。対象は通知と計測値から構成した有限履歴である。SQL 関数の副作用、通知外の変更、任意のスケジュールの直列化可能性は証明していない。

### GEN-01/04/05.YARV.W21　実際に停止した Mutex 待機の循環

`ruby tools/yarv_source_bridge.rb --observe-locks TRUSTED_ROOT NEW_OUTPUT_DIR` は信頼できるプロジェクトの RSpec をテスト環境の子プロセスで実行する。隔離環境を使うこと。循環を検出すると計測用の子プロセスを終了コード 86 で打ち切るため、後続の例や終了フックは実行されない。60 秒の上限に達しただけでは循環と判定しない。

CRuby の TracePoint でプロジェクト内の Mutex#lock と synchronize の要求を記録し、要求したスレッド自身の owned? で既知のロックの所有を確認する。監視スレッドは sleep 状態、スタック先頭のメソッド名、ファイルと行を照合する。25 ミリ秒間隔の連続する二つの標本で同じ要求オブジェクトが同じ循環を構成した場合に限り、記録を保存する。try_lock はロックの識別に利用するが、待機辺にはしない。入れ子の呼び出しはスレッド別に保持する。

Lean の observedCycle はスレッドと所有の重複、自己待ち、次の所有者への辺、閉路を検査する。ObservedWait.chain と ObservedWait.noFirstAdvance により、循環の各辺で所有者が待ち手より先に進む必要があるなら、全員の進行時刻を割り当てられない。noWakeOrder は実測した循環への適用である。検査が通った循環は refuted として CLI 終了コード 1 で返す。正常終了時の observed は実行した例に限る。呼び出しがない場合や通常の RSpec 失敗は unknown とする。

外部割り込み、キャンセル、非同期例外で待ちを解除できる場合の永久停止、全スケジュールでの安全性、ネイティブ拡張内の待機、共有変数の全読み書きは未証明。例 ID は観測時に実行中の例を示す。ファイルの照合対象は app、lib、spec 配下の Ruby ファイルである。

### GEN-01/04/05.YARV.W22　共有する配列・ハッシュの更新を観測する

`ruby tools/yarv_source_bridge.rb --observe-memory TRUSTED_ROOT NEW_OUTPUT_DIR` は信頼できるプロジェクトで RSpec を子プロセス実行する。TracePoint で app、lib、spec 配下からの Array と Hash のネイティブな `[]` と `[]=` 呼び出しを記録する。Prism でファイル・行・メソッドに一意に対応する単一行の添字アクセスに結び付ける。対象は整数値と、非負整数の添字、またはハッシュの文字列・シンボルのリテラルキーである。変数名が異なっても同じオブジェクトとキーなら一つの履歴にまとめる。

同じ例で複数スレッドがアクセスするセルについて、`+=` などの複合代入の読み取りと書き戻しを照合する。Ruby は最後に書き込んだ位置、Lean は書き込みごとに増える世代で独立に判定する。stale はセル内で 0 から数えた古い書き戻しの位置を示す。途中で値が元に戻る場合も世代は元に戻らない。ObservedMemory.staleWrite、freshWrite は保存世代と現在世代による分類、staleReported は再生が成功したときに古い書き戻しが報告されることを示す。

RSpec が成功しても古い書き戻しを検出すると refuted で終了コード 1 になる。これは観測した履歴で読み取り時の世代が維持されなかったという意味である。業務ルール違反や全スケジュールでの競合を意味しない。履歴が整合して古い書き戻しがなければ observed、未対応の共有インデックスや曖昧な行、重なるネイティブアクセス、不完全な履歴は unknown とする。

TracePoint はタイミングに影響する。対象外のネイティブ処理、別ファイルの未計測コード、変数全般、動的な添字、複合代入の演算本体や結果の正しさは証明しない。project_proof は unknown のままにする。

### GEN-01/04/05.YARV.W23　実行時に決まる添字とソース位置

`ruby tools/yarv_source_bridge.rb --observe-indexes TRUSTED_ROOT NEW_OUTPUT_DIR` は信頼できるプロジェクトの RSpec を CRuby の子プロセスで実行する。計測コードを追加せず TracePoint だけで観測する W22 の `--observe-memory` も引き続き使える。

新モードは RubyVM::InstructionSequence.load_iseq で読み込む app、lib、spec の Ruby ファイルを Prism で解析し、角括弧による単一添字アクセスのレシーバーをメモリ上で包む。ディスク上のソースは書き換えない。キー式や右辺を再評価せず、実際に渡された整数・文字列・シンボルのキーを記録する。配列の負の添字はアクセス時の長さを使って非負の位置に変換する。ファイルの生バイトの SHA-256、元の開き角括弧の行とバイト位置、呼び出し番号で、同一行の複数箇所と同じ箇所の繰り返しを区別する。

動的なキーが読み取りと書き戻しで変わった場合、同一性比較のハッシュ、読み込んだファイルと検査対象が一致しない場合は unknown とする。Ruby 側でソースとイベントを照合し、対象セルごとにファイル・バイト位置・呼び出し番号の組を Lean に渡す。ObservedMemory.wrongInvocation は保留中の読み取りと異なる番号で書き戻せないことを示す。実測で RSpec が成功しても古い書き戻しがあれば refuted を返す。

対象は組み込みの Array と Hash の観測した整数値。変換が Ruby のあらゆる意味を保存すること、独自の添字メソッド、動的に生成したソース、別経路でロードしたコード、全スケジュールでの競合の有無は未証明。計測によって実行タイミングや呼び出しスタックが変わり得る。

### GEN-01/04/05.YARV.W24　eval で生成したコードの共有インデックス

`--observe-indexes` は eval、Binding#eval、class_eval、module_eval、instance_eval の文字列引数を計測する。呼び出しそのものと binding の位置を保ち、最初の引数の評価結果を一度だけ受け取る。呼び出し元のバイト位置とハッシュを記録し、生成したソースにも同じ添字計測を適用する。CRuby の script_compiled 通知で計測後の文字列を照合する。TracePoint から binding を取得しない。

同じファイル名と行番号で複数回コンパイルしても、生成ごとの ID と親 ID を使い分ける。親プロセスでは元のソースから計測内容を再構成し、呼び出し箇所・親のハッシュ・コンパイルされた文字列のハッシュを検査する。生成元の文字列はプロセス間の一時ファイルにだけ渡し、report.json の eval_origins にはハッシュと位置情報を残す。unobserved_eval_sites は対象ファイルと観測済みの生成ソースで静的に識別した未観測の呼び出しを unknown として列挙する。未実行の分岐を強制実行しない。

ObservedMemory.everyParentBeforeChild は検査された列の任意の位置で、生成された親のコンパイルが子に先行することを示す。observedEvalOrigins は観測列への適用である。Ruby が行うソース照合、CRuby コンパイラの意味保存、未実行コードの動作はこの定理に含めない。間接呼び出しなどで計測に対応付けられない動的コンパイルを対象範囲で検出した場合は unknown とする。任意の別名、独自の同名メソッド、別ローダーやネイティブ拡張まで網羅する保証はない。

### GEN-01/04/05.YARV.W25　未実行の eval に渡る文字列候補

`ruby tools/yarv_source_bridge.rb --eval-candidates ROOT NEW_OUTPUT_DIR` は app、lib、spec の Ruby ファイルを Prism で解析し、対象の Ruby コードや RSpec を実行せずに候補を列挙する。対象は eval、class_eval、instance_eval、module_eval の文字列引数。未観測の候補にこれらの呼び出しが含まれる場合は、その文字列もハッシュごとに解析する。eval_candidates.lean は証明対象のバイト列を含むため、元のソースと同様に取り扱う。

モデルは文字列リテラル、連結、括弧、文字列と整数リテラルの補間、両側に式のある if、unless、三項演算子、else のある case/when を扱う。分岐条件は真偽値の任意の割り当てとして扱うため、実際には到達しない組み合わせも候補に含み得る。EvalCandidates.covers は任意の割り当てでモデルの結果が列挙に含まれることを示す。exactEnumeration と coversSite は各箇所で Ruby 側の列挙との一致と候補の網羅性を検査する。ローカル変数などの既存のデータフロー解析だけで候補が得られる場合は discovery_only とし、網羅性は unknown に残す。1 式 64 項、16 候補、1 文字列 4096 バイト、全体 64 証明箇所と候補バイト数に応じた 65536 の予算を上限とする。

`--observe-indexes` は実行した呼び出しと未観測の呼び出しの両方に eval_candidates を添える。観測文字列が有限モデルの列挙外なら unknown にする。同一箇所でも候補ごとに compiled と unobserved を区別する。compiled はコンパイル通知との一致を示す。証明するのは有限な文字列モデルの包含であり、条件の到達可能性、Ruby の演算子の再定義、生成コードの実行結果は含まない。execution_proof と project_proof は unknown のままにする。

### GEN-01/04/05.YARV.W26　未実行の eval 候補と整数式の翻訳

`ruby tools/yarv_source_bridge.rb --eval-semantics ROOT NEW_OUTPUT_DIR` は対象アプリを実行せず、W25 の有限文字列モデルで列挙した候補を検査する。Prism と CRuby のスコープ ID、種別、ローカル変数表が一致する呼び出し位置で、暗黙の binding または直接取得した binding を扱う。外部から渡された環境、対応外の式、一部しか翻訳できない分岐では全体を proved にしない。

`coverage.sites[].translation` に呼び出し位置ごとの証明、各候補の `translation` に入力を整数と仮定する変数、書き込み先、命令のダイジェストを記録する。`EvalCandidates.selectValid` と生成する `preservesSiteN` は、任意の分岐選択で得られるバイト列に対応する証明が存在することを示す。重複する選択肢も順序を保って照合する。個別の証明は整数式のモデルと同じ変数配置の合成ブロックから得た命令モデルの戻り値・更新後フレームを比較する。

バイト列から式と命令への変換は Ruby 側の生成器を信頼する。実行時のメソッド差し替え、実際の分岐の到達可能性、任意の Ruby の解釈、CRuby コンパイラ全体の正しさは証明範囲外であり、`execution_proof` と `project_proof` は unknown のままにする。

### GEN-01/04/05.YARV.W27　条件と選択結果の照合

`ruby tools/yarv_source_bridge.rb --eval-selection ROOT NEW_OUTPUT_DIR` では W26 に加え、複数の選択肢を持つ全箇所の `selection.status` が proved のときだけ成功する。単一リテラルには分岐の証明を要求しない。`--eval-semantics` でも同じ証明を試みるが、終了コードは W26 の翻訳結果に基づく。

各候補に分岐の真偽を記録し、文字列連結では両辺の条件を組み合わせる。生成定理 `allChoices` は各分岐の全真偽割り当てについて、描画したバイト列による命令選択と条件から求めたバイト列・戻り値・更新後フレームの組が一致することを示す。`selectedSiteN` は条件の整数入力と候補が読む同一ローカル変数をフレーム深さと位置で共有する。条件は真偽値、真偽型のローカル変数、整数リテラルと整数変数の比較を扱う。モデルは標準の演算を仮定する。

条件の副作用、型の不一致、case、6箇所以上の条件はこの検査では unknown。Prism から条件モデルへの変換は信頼対象で、CRuby が実際にその条件を評価した証明や実行経路の到達性証明は含まない。

### GEN-01/04/05.YARV.W28　case と when の選択

`--eval-selection` は W27 の条件に加え、else のある case の各 when を上から順に扱う。同じ when の複数条件は論理和で結ぶ。先行する when がすべて偽の場合だけ次の候補を選ぶ。対象式がある場合は整数の等値と範囲（両端を含む、上端を除く、片端省略）に対応する。対象式を省略した場合は W27 の真偽条件を使う。条件数の上限は全体で5分岐、各 when 内で32項目。独自の ===、副作用のある式、動的な条件配列の展開は unknown とする。

生成する Lean の `evaluatedSiteN` は選択したバイト列と、命令モデルの実行結果を返す。テストでは境界値を含む14入力を独立した期待値と照合し、CRuby の実行と Lean の簡約をそれぞれ検査する。式の抽出と標準の整数・範囲演算への変換は信頼対象に残る。

### GEN-01/04/05.YARV.W29　複合条件と短絡評価

`--eval-selection` で、真偽値と整数比較を括弧、`!`、`not`、`&&`、`and`、`||`、`or` で組み合わせられる。結合順序は Prism の構文木に従う。解析する条件木の合計を256ノード、深さを48までに制限する。変数は整数または真偽値として型が一貫していることを仮定する。任意のオブジェクトの真偽判定や演算の再定義は対象外。右辺に代入などがある場合、ある入力で短絡していても選択の証明は unknown となる。

`Rails/EvalGuard.lean` の `EvalGuard.run` は各条件木の真偽と評価した葉の先頭バイト位置を順に返す。`EvalGuard.sound` は通常の真偽計算との一致、`skipRightAnd` と `skipRightOr` は短絡時に右辺の履歴が残らないことを示す。各木を生成した `guardTreeN` として参照できる。履歴は一つの条件木の内部を対象とし、case 全体やアプリ全体の実行履歴を表さない。

差分テストでは CRuby の TracePoint が記録した整数比較の演算名を期待列と照合し、Lean の評価位置も独立に検査する。同名の演算のバイト位置は TracePoint から直接取得できない。Ruby の構文木から条件木への変換は信頼対象に残る。

### GEN-01/04/05.YARV.W30　CRuby の eval 引数の分岐命令

`ruby tools/yarv_source_bridge.rb --eval-bytecode ROOT NEW_OUTPUT_DIR` は、全箇所で W29 の選択証明と `selection.bytecode.status` の proved を要求する。暗黙のレシーバーで引数一つの eval を対象に、Prism の呼び出し ID と一致する putself から eval 送信までの区間を抽出する。アプリの実行は不要。最適化で命令がない場合や、一意に対応しない場合は unknown とする。

比較の両オペランドのノード ID、整数値またはローカル変数の深さと位置、演算名、引数情報を Ruby で照合し、一つの真偽入力にまとめる。Lean の EvalBranch.execute はその入力、否定、dup、pop、前方分岐、ジャンプ、文字列、送信を扱う。生成する branchAgreement は比較の真偽の全組み合わせで選択バイト列と評価順を照合する。compiledSiteN はその結果を W29 と同じ型付き入力に適用する。検証対象は単一条件木、葉1〜5個、正規化後96命令以内。短絡判定があっても、コンパイラが比較を省略した場合には評価履歴の一致を要求するため証明できないことがある。

この検査は呼び出し位置に到達した場合の引数生成に限定される。命令抽出と比較の正規化、標準の整数演算は信頼対象で、到達性、eval 本体の実際のディスパッチ、コンパイラ全体の正しさは証明しない。定数のみ、複数条件木、外部 binding 等で命令証明が得られない場合も、このモードでは成功にならない。

### GEN-01/04/05.YARV.W31　比較オペランドの実行

`--eval-bytecode` は W30 の分岐証明に加え、整数定数、getlocal（WC_0、WC_1、明示した深さ）、整数比較6種類と真偽値の読み込みを検証する。opt_neq は == と != の両方の呼び出し情報を照合する。読み込みと分岐が同じノード ID を共有する場合は命令種別で区別する。

`Rails/EvalOperand.lean` の readSlot は CRuby の末尾から数える添字を検査し、範囲外や値のない位置では none を返す。run は型付きスタックでオペランドを積み、左辺と右辺の順序を保って比較する。生成定理 operandAgreement は実際の命令から取り出した深さ・位置・整数・比較種別で求めた分岐コードと、構文木から得た条件によるコードが同じことを全入力で示す。compiledSiteN はこの等式を使い、選択文字列と評価履歴まで照合する。

副作用のない型付き比較を事前に計算し、分岐モデルで採用された比較だけを履歴に残す。フレーム配置の抽出、CRuby 命令から Lean 命令へのデコード、標準演算の仮定は信頼対象に残る。VM 全命令やコンパイラ全体への証明は含まない。

### GEN-01/04/05.YARV.W32　入れ子の分岐と文字列連結

`--eval-bytecode` は if、elsif、unless、三項演算子の組み合わせと、文字列同士の標準の + に対応する。W30 の単一条件木という制限を外し、全条件木を合わせて最大5個の比較・真偽入力を扱う。case のバイトコード、独自の +、オブジェクトの文字列化は証明範囲に含めない。

EvalCandidates.traced は、条件のバイト位置で対応する条件木を選び、その評価履歴に選択した子の履歴だけを追加する。連結では左から右の順に両辺の履歴を追加する。tracedRender は履歴を除いた結果が従来の render に一致することを示す。EvalBranch.run のスタックは真偽値とバイト列を区別する。連結命令は右辺、左辺の順に取り出し、左辺の後ろに右辺をつなぐ。送信時に文字列が一つだけ残ることを要求する。

生成する branchAgreement は全真偽割り当てで引数バイト列と評価履歴の一致を検査する。compiledSiteN は実際の比較オペランドを適用した命令モデルと、ソース側の選択モデルを結ぶ。実行履歴は比較と真偽値の読み込み位置に限る。実際の到達性と CRuby 全体の正しさは引き続き未証明。

### GEN-01/04/05.YARV.W33　case 分岐命令の照合

`--eval-bytecode` は整数を対象とする case の when に対し、整数リテラルと定数の整数範囲（端点省略を含む）を扱う。各 when の条件を左から短絡評価する木にし、先行する when の不一致時だけ次へ進む。対象を省略した case では既存の条件木を使う。対象式と条件の照合には Prism のノード ID を用いる。既存の葉数・命令数上限が適用される。

CRuby の topn 1 と標準の === の組を照合して、Lean の EvalOperand.run で整数の等値または範囲の上下限判定を行う。EvalBranch.run は対象をスタックに保持し、対象の識別子が異なる条件を拒否する。整数の opt_case_dispatch がある場合は、各キーの最初の比較成功先と既定の遷移先を Ruby 側で照合し、一致する場合だけ逐次比較に展開する。照合した表の数は checked_dispatch_tables に記録する。

履歴は正規化した逐次比較で調べる条件の位置を表す。高速経路で実際に === が同じ順番で呼ばれることは保証しない。ジャンプ表の照合、命令のデコード、標準演算の仮定が信頼対象に残る。任意の独自 === や副作用を含む条件をこの証明の対象に含めない。

### GEN-01/04/05.YARV.W34　整数ジャンプ表の遷移先

`--eval-bytecode` は opt_case_dispatch のキーと遷移先、既定の遷移先、逐次比較の全キーと成功先、逐次比較が終わる位置を Lean に出力する。逐次比較の終端は表の既定位置と独立に最初の pop から抽出する。重複キーは逐次比較側に順序どおり残す。ジャンプ表側の重複は Ruby で拒否する。

`Rails/EvalDispatch.lean` の check は両方のキー集合に含まれる入力と既定の遷移先を照合する。sound はこの有限検査に成功したとき、全整数について同じ命令位置に到達することを示す。resume は同じ後続処理を適用した結果も等しいことを示す。各表の dispatchAgreementN は実際に抽出したデータを使い、分岐証明と同じファイル内で検査する。証明が通った表の定理名は selection.bytecode.dispatch_theorems に記録される。

証明範囲は命令位置の一致まで。compiledSiteN は別途、正規化した逐次比較モデルを検査する。CRuby のハッシュ実装、命令列とラベルの抽出、実行時の最適化条件、実際の VM 状態が等しいことまでは示していない。

### GEN-01/04/05.YARV.W35　ジャンプ先と正規化後の位置の照合

`--eval-bytecode` のジャンプ表ごとに relocatedDispatchN を生成する。rawStarts は正規化した各命令に対応する元の ISeq 命令配列の添字を格納する。添字は行番号、イベント、ラベルを除いて0から数える。VM 内のバイトアドレスではない。

Lean の EvalDispatch.aligned は、各条件が元の4命令の先頭に対応すること、分岐がその3命令後にあること、正規化した比較と真の場合の分岐が隣接することを照合する。各成功先と既定位置について、元の位置の一致と正規化後の pop を確認する。EvalDispatch.relocated は W34 の sound と逐次比較に関する linearRoute を合成し、任意の整数で選んだ正規化後の位置が元の高速経路の遷移先に対応することを示す。

証明は branchCode から投影した制御フローを使用する。成功した定理名は selection.bytecode.relocation_theorems に記録する。元の命令とラベルの抽出、正規化前後の VM スタック全体の一致はこの定理の範囲に含まれない。

### GEN-01/04/05.YARV.W36　整数 case の分岐境界でのスタック保存

EvalDispatch.fastRun は比較対象の複製、ジャンプ表による選択、遷移先での pop をモデル化する。fallbackRun は定数の積み込み、topn 1、整数の ===、真偽値の消費と分岐、最後の pop を順に扱う。fallbackStack と stackAgreement は任意の整数、任意のスタック下部について、両経路が比較対象だけを消費して同じ命令位置に進むことを示す。

生成する dispatchStackN は W35 の対応位置と直後の位置を検査し、正規化後の EvalBranch.run で同じスタック下部と評価履歴を維持して次の命令を実行することを示す。定理名は selection.bytecode.stack_theorems に記録する。二つの case を連結する場合、最初に組み立てた文字列を下部に保持したまま次の case を処理できる。

各証明は分岐境界で比較対象がスタック上にある場合を扱う。命令列の抽出、VM の実メモリ、例外や独自演算子、任意の入口からこの境界に到達することは証明範囲外。実行比較で取得するのは eval に渡したバイト列と戻り値であり、CRuby 内部のスタックを直接観測したものではない。

### GEN-01/04/05.YARV.W37　整数 case の開始から pop 後までの実行

生成定理 dispatchPrefixN は、正規化された subject 命令から最初の一致先または既定位置まで、実際の branchCode を EvalBranch.run で実行する。dispatchSeenN は比較した条件の位置を履歴への追加順（新しいものが先）で保持する。比較が k 回なら、subject、k 組の caseTest と branch、最後の pop で合計 2k + 2 命令を消費する。これは正規化モデルの命令数であり、CRuby 高速経路の実行命令数ではない。

dispatchRouteN はデコードした比較値を使った分岐先が W35 の route と一致することを示す。dispatchRunN はこの対応、operandAgreement、W36 の dispatchStackN を合成する。任意の入力、スタック下部、過去の履歴、残り実行予算について、元の高速経路の pop 後に対応する位置で、同じスタック下部と比較履歴を使って実行を再開できる。証明済みの定理名は selection.bytecode.path_theorems に出力する。

入口は各整数ジャンプ表に対応する subject 命令。呼び出し元の全経路からの到達性、例外処理、実 VM メモリや命令抽出の正しさは保証しない。

### GEN-01/04/05.YARV.W38　引数評価の入口から整数 case への到達判定

EvalBranch.step は通常の run と、指定位置に最初に到達するまで進む seek が共有する1命令の意味論を定める。到達時には、残りの命令数、スタック、そこまでの履歴を Checkpoint に保存する。EvalBranch.resume はその状態から再開しても元の実行結果と一致することを示す。

各ジャンプ表について checkpointN は正規化した引数命令列の先頭から subject までを評価する。reachesDispatchN はその到達判定が、ソースの評価履歴に最初の when 条件の位置が含まれることと同値だと示す。entryCasesN は到達時の残り命令数が W37 の経路を実行するのに十分であることも検証する。resumeDispatchN は到達した状態で W37 を適用し、pop の次から実行を続けると最終的な文字列と履歴がソースモデルに一致することを示す。証明の名前は selection.bytecode.entry_theorems に記録する。

外側の条件で case をスキップする入力では checkpointN は none になる。到達判定の起点は eval の引数評価が始まった時点であり、アプリの起動や RSpec の実行から呼び出し位置までの到達性は対象外。比較を逐次評価する履歴は W33 の正規化モデルを用いる。

### GEN-01/04/05.YARV.W39　メソッド入口から eval への到達判定

`ruby tools/yarv_source_bridge.rb --eval-caller ROOT NEW_OUTPUT_DIR` は、各 eval の引数バイトコード証明に加え、定義されたメソッドの入口からその呼び出しに到達する条件を検査する。結果は coverage.sites[].caller に出力する。対象アプリを実行せず、ソースの if、unless、早期 return から得た条件と、CRuby の受信者を積む直前までの命令列を独立に解析する。入口は必須の位置引数だけを持つメソッドの本体。追加の条件は整数と真偽値を使う最大5個の葉に制限する。

prefixAgreement は各真偽割り当てで到達の有無を比較し、到達時の式評価用スタックが空であることも検査する。callerReach は呼び出し元のフレームから読み出した値を使う。callerAgreementN は同じ入力に対し、到達した場合に引数の文字列と評価履歴が W38 までの引数モデルに一致し、スキップした場合に callerResult が none になることを示す。none はメソッドの戻り値を表さない。

早期 return の定数は制御フローだけを扱い、返した値の正しさを証明しない。呼び出し前の代入、別メソッドの呼び出し、例外処理、ブロック経由の到達、動的なディスパッチなど、このモデルで検査できない場合は unknown。Rails や RSpec がそのメソッドを呼び出すこと、実際の eval メソッドの動作は証明範囲外。

### GEN-01/04/05.YARV.W40　メソッド先頭の整数代入と更新

`ruby tools/yarv_source_bridge.rb --eval-state ROOT NEW_OUTPUT_DIR` は W39 に加えて、メソッド先頭で連続する整数の代入、加算・減算・乗算、複合代入を扱う。既存の --eval-caller は代入のない制御フローを検査する。代入がある場合は coverage.sites[].caller.inputs に入口で必要な引数と型、writes に書き込み順を記録する。

Prism の各代入を順に評価して、同名変数の更新前の値と更新後の値を別々の let 束縛にする。CRuby の命令列は最後の代入のノード ID と setlocal_WC_0 を照合して分割する。EvalScope.run に push 0 と leave を末尾に付けて、スタックが空になり変数表がソースの計算結果と一致することを writesAgreement で検査する。0 は検査用の終了値である。stateAgreementN は変数表から値を読み戻し、W39 の到達判定と引数計算に渡す。stateResult の some none は早期リターンなどのスキップ、外側の none は計算の失敗を表す。

整数として参照したスロットをモデル化し、未使用スロットは none とする。変更されない真偽引数はそのまま渡す。変数表は最大64スロット、先頭の代入は最大64文・256命令。分岐内の代入、任意のメソッド呼び出し、型が変わる更新、例外処理は対象外。標準演算と命令の抽出を信頼する。アプリ全体の実行や早期リターンで返した値の正しさは証明しない。

### GEN-01/04/05.YARV.W41　分岐ごとの代入と合流後の eval

`--eval-state` は、メソッド先頭の代入列に含まれる if、unless とその入れ子を扱う。条件は真偽引数または整数比較で、先行する代入が条件の読み出す変数を変更していない場合に限る。条件は最大4個で、真偽の組合せを最大16通り調べる。合流後に必要な整数が一つでも未初期化となる組合せがあれば unknown とする。実際には到達しない組合せも検査するため、保守的な判定になる。

Prism の各経路で計算した変数表と、CRuby の前方ジャンプをたどって選んだ命令列の実行結果を writesAgreement で照合する。guardAgreement は条件のオペランドと比較結果を、pathAgreement は各経路の更新後の値を使った呼び出しを検査する。stateAgreementN はこれらを合成し、メソッド入力から eval 到達判定と選択文字列・トレースまでを結ぶ。条件付き代入では caller.conditional_writes が true になり、writes は代入先の重複を除いた一覧となる。

W40 と同じく標準の整数演算と命令抽出を前提とする。後方ジャンプ、任意の副作用、命令ごとの実行時間、CRuby コンパイラ全体の正しさは証明範囲に含まない。

### GEN-01/04/05.YARV.W42　更新された整数を読む分岐

`--eval-state` で、代入後の引数や分岐の合流後に定義されたローカル変数を後続の整数比較に使える。例えば `x += y; if x < 0; z = 0 - x; else; z = x; end` の条件は更新後の x を参照する。

EvalUpdated.run は分岐までに蓄積した命令を EvalScope.run で実行し、更新後の変数表で EvalOperand.run の比較を評価する。Prism 側では各条件を読み取った時点の式と、実際に通る分岐を経路ごとに記録する。writesAgreement は両者の変数表の一致を示す。EvalUpdated.join で各経路の callerAgreementN を合成し、stateAgreementN で eval への到達と文字列・トレースを照合する。

W41 の条件数と命令数の制限を引き継ぐ。条件を読む時点で未初期化の整数が必要な経路、真偽値を上書きする経路は unknown とする。整数の標準演算と命令抽出を前提とする。各分岐の実行時刻や CRuby 全体についての証明は含まない。

### GEN-01/04/05.YARV.W43　代入を制御する短絡条件

`--eval-state` は、代入列中の if と unless で、真偽引数や整数比較を &&、||、!、括弧で組み合わせた条件を扱う。W41 の上限は複合条件を構成する個々の比較・真偽引数に適用する。合計4個までで、同じ式が複数箇所に現れれば別々に数える。

Prism 側は左辺の値に従って必要な右辺だけを評価する。命令側は比較や真偽引数の読み出し、dup、pop、opt_not、前方ジャンプを別々に実行する。EvalUpdated.run は評価した条件のソース上の開始バイト位置を順に記録する。shortCircuitAgreement が訪問順を照合し、writesAgreement が合流後の整数変数表を、stateAgreementN が後続の eval の到達と引数選択を検査する。バイト位置の対応には CRuby の node_ids と Prism の位置情報を使う。

演算子の再定義、条件内の副作用、任意の Ruby オブジェクトの真偽判定には対応していない。証明は型の仮定と標準演算の下での正規化した命令列に限る。

### GEN-01/04/05.YARV.W44　比較の両辺にある整数式

`--eval-state` は代入条件、呼び出しに至る条件、eval の文字列を選ぶ条件で、比較の両辺に整数の加減乗算と括弧を使える。例えば `(x - 2) * (y + 1) < y * y - x && x + y != 3` では、左の比較が偽なら右の比較を省略する。

ソース側は Prism の式木から整数式を生成する。命令側は比較命令の直前から右辺、左辺の順に遡ってノード ID、読み出すスロット、リテラル、演算子と引数情報を確認する。EvalOperand.run は命令順にスタック上の整数を計算する。減算は先に積んだ値から後に積んだ値を引く。条件の実行順と更新後の変数表、eval の到達・文字列選択は W43 までの定理で検査する。

式の深さは48までで、条件の個数や命令数には既存の上限がある。標準の整数演算とソース位置の対応を前提とし、除算、式中の代入、ユーザー定義メソッドや複数文を含む括弧は対象外。早期リターンの場合は eval を呼び出さないことを検査し、返した値は証明しない。

### GEN-01/04/05.YARV.W45　独自マッチャーの明示的な否定

`--matcher`、`--spec`、`--infer`、`--generalize` で、整数の match 本体と match_when_negated 本体を同じ宣言から抽出できる。各本体は独立したローカル変数表を持つ。宣言の引数は両方で共有する。

    RSpec::Matchers.define :near_gap do |n|
      match { |x| x > n }
      match_when_negated { |value| value < n }
    end

この例では値が n と等しいとき、肯定も否定も失敗する。候補 JSON は `{"near_gap":"x > n","near_gap#match_when_negated":"value < n"}` とする。明示的な否定がある場合は両方の候補が必要で、--infer は各命令列と対応する期待値を別々に推測に渡す。

期待値の positive は to なら true、not_to と to_not なら false を保持する。predicate_key は検証に使った本体のキーで、expected_truth はその本体に必要な真偽値を表す。明示的な否定があれば否定本体に true を要求し、省略されていれば従来どおり肯定本体に false を要求する。

各本体の matchBlockTruth と候補の同値性から verifiedLaws を作り、generalizes で各期待値を導く。重複宣言、片方の候補の欠落、未対応の式は unknown とする。対象は閉じた整数マッチャーのブロックと静的な対応付けで、RSpec 自体の登録処理や動的なメソッド探索の形式証明は含まない。

### GEN-01/04/05.YARV.W46　クラス形式のマッチャー

`--matcher`、`--spec`、`--infer`、`--generalize` は、継承を明示しないトップレベルのクラスと整数リテラルによる `ClassName.new(...)` を扱う。例を示す。

    class OutsideBand
      def initialize(low, high)
        @upper = high
        @lower = low
      end
      def matches?(x)
        x < @lower || x > @upper
      end
      def does_not_match?(value)
        value > @lower && value < @upper
      end
    end

候補名は OutsideBand と OutsideBand#match_when_negated で、候補式にはコンストラクタの引数名と各判定メソッドの仮引数名を使う。否定メソッドを省略すると matches? の結果が偽であることを検査する。initialize を省略した引数なしのクラスも扱える。

初期化は整数引数からインスタンス変数への直接代入に限定する。constructorAgreement は初期化命令を引数番号で記号実行し、フィールドと引数の対応がソースと一致することを示す。decodedMethod はその対応に従ってフィールドの読み出しを引数参照に変換し、命令列が emitted と一致することを示す。各期待値の check はこの復号結果を含む。matchBlockTruth と verifiedLaws、generalizes の対象はその命令列とソースの真偽値である。

静的に一意な定数と通常の new、初期化後の不変なフィールド、標準の整数演算を前提とする。クラスの再オープン、動的ディスパッチ、継承、計算を伴う初期化、判定中のフィールド更新は対象外。failure_message、failure_message_when_negated、description は引数なしで固定文字列を返す場合だけ許可し、メッセージの内容は証明しない。

### GEN-01/04/05.YARV.W47　クラス初期化時の整数式

W46 のコンストラクタで、引数と整数定数、先に初期化したフィールドを使う加減乗算と括弧を扱う。例えば次の初期化では、引数 center、radius と判定メソッドの引数が候補式の入力になる。

    def initialize(center, radius)
      @width = radius * 2
      @upper = center + @width
      @lower = center - @width
    end

constructorAgreement は実際の命令順に復元した式木と Prism から作った式木を比較する。constructorValues は、任意の整数入力で初期化命令を数値実行した結果と式木の評価結果が全フィールドで一致することを示す。decodedMethod は不変なフィールドの参照を対応する式の命令列に展開し、判定メソッドの検証と一般化に接続する。fields には直接代入なら従来どおり引数番号を、定数と演算なら式の構造を記録する。

フィールドごとに代入は一度だけで、未初期化の読み出し、自己参照、除算、副作用のある呼び出し、判定中の更新は unknown とする。初期化式の構文の深さは48まで、各フィールドの展開後の命令数は256まで。標準の整数演算と閉じたクラスの前提は W46 と同じ。

### GEN-01/04/05.YARV.W48　初期化中のローカル変数と引数の再代入

initialize の直線的な処理で、一時変数、引数の再代入、整数の +=、-=、*= を扱う。例えば次の処理では上限と下限が異なる時点の width を参照する。

    width = radius
    width *= 2
    @upper = center + width
    width += 1
    center -= width
    @lower = center

一般化候補の入力は呼び出し時の center、radius と判定メソッドの引数である。上限は center + radius * 2、下限は center - (radius * 2 + 1) になる。ローカル変数を更新しても、既に保存したフィールドの式は変わらない。

constructor_slots は引数を含む CRuby の変数表の大きさを示す。初期状態で値を持つのは引数だけで、読み出しと書き込みはこの表の大きさに基づく。readAfterAssign と otherLocalUnchanged は書き込み先とそれ以外のスロットの読み出しを検証する。constructorAgreement と constructorValues はメソッドごとに構築した式と数値実行の結果を最終フィールドについて照合する。不要な一時変数の最終値や initialize 自体の戻り値は証明対象に含めない。未初期化の読み出し、分岐やループを含む初期化、判定中のフィールド変更は unknown とする。

### GEN-01/04/05.YARV.W49　条件分岐を含むクラス初期化

initialize 内で if、unless、elsif とその入れ子を扱い、整数の比較に従って代入先や計算が変わる場合も合流後まで検査する。例えば次の形では radius の符号に応じて width が決まる。

    if radius < 0
      width = 0 - radius
    else
      width = radius
    end
    @upper = center + width
    @lower = center - width

Prism の経路ごとに、判定時点での条件式と各代入を記録する。CRuby の前方ジャンプは命令位置を使って独立に追う。route は分岐までの命令を再実行し、比較の両オペランドを読み出して次の命令を決める。constructorRoute は任意の整数入力について真偽の列と選んだ初期化命令列がソースの分岐に対応することを示す。各経路で W48 の constructorAgreement、constructorValues と decodedMethod を検証する。

分岐がある場合、候補のキーには #path0、#path1 のように経路番号が付く。肯定と明示的な否定がある場合は、例えば OutsideBand#path0 と OutsideBand#match_when_negated#path0 を区別する。番号はソースの比較が真になる経路から深さ優先で付ける。definitions の guards に条件式と必要な真偽値、trace に通過順を出力する。--infer は各経路を独立に推測する。--generalize では観測がない経路についても候補が必要になる。各候補の Law は当該経路の式に対してすべての整数入力で検査し、各期待値の check は具体的な入力で選択した経路と初期化命令列の両方を要求する。

1経路あたり最大4比較、全体で最大16経路、初期化は最大256命令。条件内の副作用や短絡式、後方ジャンプ、判定に必要なフィールドが未定義になる経路は unknown とする。到達不能な分岐の除外は行わない。

### GEN-01/04/05.YARV.W50　初期化条件の短絡評価

W49 の整数比較を &&、||、!、括弧で組み合わせられる。例えば `(a < 0 && b > 0) || a == 3` で a が非負なら b の比較は行わず、a が負かつ b が正なら最後の比較を行わない。

ソース側は比較結果から次に進む条件を決める。命令側は真偽値のスタックを持ち、dup、pop、opt_not と前方ジャンプを実行する。分岐命令自体がジャンプ先である場合は直前の比較と分離し、保存していた真偽値を使えるようにする。constructorRoute は、各比較のクラス宣言内の開始バイト位置と真偽値を通過順に並べた visitedInit および選択した命令列を検査する。位置は guards の offset にも記録する。selectedInit は従来どおり真偽列と命令列を返す。

上限は経路あたり4比較、全体で16経路。条件に副作用がある場合は unknown となる。論理的に矛盾する比較結果の組も候補検査に残る。例では a が負でありながら a == 3 が真となる経路を静的に扱うが、その経路を実行したとはみなさない。

### GEN-01/04/05.YARV.W51　スレッド終了待ちの循環

`--observe-locks` の子プロセスで、プロジェクト内の無期限の `join`、`join(nil)`、`value` を追跡する。時間制限付きの join は辺に含めない。終了待ちを含む循環の理由は `thread_wait_cycle`。Lean の waitFor は Mutex を偶数、各スレッド自身の終了を奇数で表す。noWakeOrder が否定するのは、各待機先が先に進むという条件を満たす循環内の進行順序である。外部からの例外やキャンセル、観測されなかった実行、フックの意味保存は証明範囲外。project_proof は unknown のままとする。

### GEN-01/04/05.YARV.W52　循環内の一部だけが進む実行

`ObservedWait.mutexEdge` と `completionEdge` は、符号化した辺と実際の待機先の条件が同値であることを任意の自然数 ID について示す。生成する `noPartialWake` は、進行時刻を持たないスレッドも許し、循環内のどのスレッドも進行できないことを示す。前提 `respects` は、待機の解消には所有者の先行する進行が必要だという条件である。外部介入や CRuby 自体がこの前提を満たすことは未証明。条件変数と Mutex#sleep の一時解放・再取得は実行テストの対象であり、待機中のシグナルの配送保証は扱わない。

### GEN-01/04/05.YARV.W53　複数ジョブの配送と再起動

`Delivery.jointStableAck` は、公開済みの有限個のジョブがそれぞれ retry または crash を経て有限時刻に成功するなら、全件が同時に ack・効果1回で安定する時刻が存在することを示す。他ジョブの実行と空き時間は対象ジョブの状態を変えない。成功時刻の存在やキューの公平性そのものは未証明。

delivered の証拠で attempt を含まない場合、Lean が同じ schedule とプログラムカウンタから once の結果を抽出する。allSettled で全件を照合し、jointContinuation でその履歴の任意の後続について確認済みの効果数が保存されることを示す。対象は同一 ID の重複を防ぐ配送モデルで、ID の再利用、永続記録の消失、外部サービスへの非原子的な副作用は対象外。実行比較は ActiveJob の test アダプターと SQLite の単一スケジュールに限る。

### GEN-01/04/05.YARV.W54　配送期限の条件

`Delivery.deliveryDeadline` は、成功することを仮定せず、待機中のジョブが正の W ステップ以内に毎回処理され、retry と crash が合計 F 回以下で、drop されないなら、(F+1)×W ステップ以降に ack・効果1回になると示す。monitor は開始から最初の処理までと以後の処理間隔を数え、他ジョブの処理や SQL 操作は待ち時間に含める。

重複防止付きで配送を完了した履歴について、observed_budgets にジョブごとの window、failures、deadline_steps を記録する。observedBudgets はこの上限と履歴の整合性を検査する。値は単一履歴から求めたもので、将来のキューの公平性や実時間の SLA は保証しない。

### GEN-01/04/05.YARV.W55　固定順での再配送

スケジュール入力で jobs と round_robin の2項目を指定する。

```json
{"jobs":["a","b","c"],"round_robin":{"a":["retry","crash","ok"],"b":["ok"],"c":["retry","ok"]}}
```

全件を jobs 順に登録してから同じ順で1回ずつ処理する。完了済みの枠は空ける。ok と drop は末尾だけに置ける。未完了の列には最終ラウンドまでの結果が必要で、成功は補わない。上限は32ジョブ、登録と空き枠を含む128ステップ。

rotationService は登録後の0始まりのジョブ番号 j、ラウンド k、ジョブ数 N に対し、指定された処理が j+k×N 番目の枠で実行されることを示す。rotationDeadline は先行する試行が retry または crash で当該枠が ok のとき、その枠以降の ack と効果1回を示す。rotationReplay はモデルから生成した履歴と実際の検査対象の履歴を照合する。反例では停止までの接頭辞が対象。実ランタイムは ActiveJob test アダプターと SQLite で順序を再現する。実運用のアダプターがこの順序を採用するか、途中参加や動的な優先度変更がある場合の公平性は未証明。

### GEN-01/04/05.YARV.W56　途中参加と FIFO 再試行

```json
{"jobs":["a","b","c"],"fifo":[[["a","b"],"retry"],[["c"],"ok"],[[],"ok"],[[],"ok"]]}
```

各要素で新着 ID を順に末尾に入れ、先頭を1件処理する。この例の処理順は a, b, a, c。retry と crash は末尾に戻し、ok と drop は取り除く。各 ID は1回だけ登録する。空キューへの処理指示は拒否し、履歴が尽きた時点で未完了なら delivery_incomplete とする。最大32ジョブ、登録と処理の合計128ステップ。

fifoService と fifoRetry は、前に p 件並んでいて今後 p+1 件以上の処理があれば、新着や前のジョブの再試行にかかわらず p+1 件目で対象の順番が来ることを示す。fifoReplay は入力から Lean が計算したプログラムと検査対象のプログラムを照合する。SQLite と ActiveJob の実行では生成した順序を再生する。実キューの永続化や自律的な再起動、実時間の上限は未証明。

### GEN-01/04/05.YARV.W57　SQLite による FIFO の復旧

FIFO 再生の子プロセスには新着 ID と試行結果を渡す。処理対象の ID は SQLite の ready から連番順に取得し、削除と inflight への移動を同一トランザクションで行う。効果の記録直後に終了コード73で停止した場合、次のプロセスが inflight を末尾に戻す。最終試行がクラッシュなら復旧専用プロセスを起動する。sqlite.fifo の dispatches、recovered、pending はそれぞれ実際の取得順、復旧した ID、最終待機順を表す。期待履歴と一致しない場合、SQLite 再生結果は unknown となる。

restartTwice は復旧の冪等性、restoredOrder と restartPreservesHeads は抽象的な永続状態からの復旧と FIFO の処理順の一致を示す。recoveredFIFO は検査履歴の処理順と最終待機順を照合する。単一の消費者が前プロセスの終了後に起動する条件で、再起動は親プロセスが指示する。複数消費者、電源断、SQLite の実装自体の正しさは未証明。

### GEN-01/04/05.YARV.W58　複数ワーカーの世代管理

GenDurableFifo.new(conn, slot: 1) の slot は正の整数で、ワーカーごとに独立した SQLite 接続と異なる番号を使う。同じ番号で再起動すると、その番号の世代だけを更新し、処理中のジョブを待機列の末尾に戻す。世代確認とジョブ取得、SQLite 内の効果の記録、完了処理をそれぞれ同じ書き込みトランザクション内で行う。処理中のジョブは各番号につき1件。各再生では新規 DB を使い、以前のスキーマからの移行は含まない。

rejectStale は同じジョブを再取得しても旧世代が権限を失い、その後の任意回の再起動でも復活しないことを示す。otherWorker は別の番号の世代が変化しないことを示す。複数接続による同時取得は SQLite で検査した。ActiveJob の履歴再生は引き続き単一ワーカーで行う。実キューのワーカー割り当て、外部サービスへの書き込み、SQLite 実装の意味保存は未証明。

### GEN-01/04/05.YARV.W59　取得順と完了順が異なる ActiveJob 再生

FIFO の連続する成功試行を先頭から2件ずつ組にする。1件目の perform 内で SQLite の書き込みトランザクションを解放した状態で別スレッドを起動し、別接続の2件目が完了した後に1件目の効果を記録して完了する。2件が同時に処理中であることを検査する。奇数件目の余り、再試行、破棄、クラッシュは個別に処理する。sqlite.fifo.completions に完了順で ID とワーカー番号を保存する。

fifoCompletionOrder は検査するスケジュールから完了順を導く。independentCompletions は異なるジョブの成功時の状態更新が可換であることを示す。比較対象はジョブ単位の状態と重複防止付き効果回数。共有する業務データへの任意の更新が可換であることや、すべての並行実行順序での正しさは未証明。ActiveJob が利用できない場合は active_job.status が blocked となり、並列再生の証拠には使えない。

### GEN-01/04/05.YARV.W60　共有する複数行への加減算

FIFO 入力の db で初期値、job_deltas でジョブごとの整数の増減、invariants で指定した行の合計を指定する。

```json
{"jobs":["a","b"],"fifo":[[["a","b"],"crash"],[[],"ok"],[[],"ok"]],"db":{"x":100,"y":20},"job_deltas":{"a":{"x":-30,"y":30},"b":{"x":5,"y":-5}},"invariants":[[["x","y"],120]]}
```

初回の効果記録と全行の更新を同じ SQLite トランザクションで確定する。再配送で効果が記録済みなら加算しない。更新は既存のセルに限り、省略したセルの増減はゼロとする。deliveryWitness が重複防止と DB 状態を再計算し、合計違反の反例では違反した式も検査する。

postingsCommute と postingPermutation は同じ加減算の並べ替えが最終値を変えないことを示す。postingSum は同じ長さの増減ベクトルの総和だけ残高の総和が変化することを示す。Lean は数学的整数を使い、SQLite では整数範囲を超える更新を成功扱いしない。単一 SQLite ファイルの複数行が対象で、複数の独立した DB 間の原子性、条件付き更新、外部副作用は未証明。

### GEN-01/04/05.YARV.W61　複数の SQLite ファイルにまたがる更新

FIFO 入力の db_partitions に、各ファイルに置く行のキーを指定する。2〜9個の空でないグループに全キーを重複なく割り当てる。

```json
{"jobs":["move"],"db":{"x":5,"y":7},"db_partitions":[["x"],["y"]],"job_deltas":{"move":{"x":-3,"y":3}},"invariants":[[["x","y"],12]],"fifo":[[["move"],"crash"],[[],"ok"]]}
```

先頭のファイルには配送情報と効果の記録も置く。検査用の一時ファイルを各ワーカー接続で ATTACH し、全ファイルで DELETE ジャーナルを確認して synchronous=FULL を設定する。効果の記録と加減算は同じトランザクションに含める。再生後にファイルごとに独立した接続で行の所属と値を読み、sqlite.partitions に記録する。

filePosting はファイル別の行の抽出と加減算の順序を交換できることを示す。partitionWitness は指定した配置での最終値を検査する。SQLite での更新拒否、コミット前の子プロセス停止、コミット後の再配送を実行テストに含めた。コミット中の電源断、WAL、独立した DB サーバー間の分散トランザクション、SQLite 自体の正しさは証明範囲外。

### GEN-01/04/05.YARV.W62　符号付き整数除算とゼロ除算

`ruby tools/yarv_source_bridge.rb EXPRESSION.json NEW_OUTPUT_DIR` の入力例

```json
{"params":["x","y"],"body":"(x + 1) / (y - 1)"}
```

最外の整数除算では rawDivisionOutcome が、実際の opt_div の呼び出し情報と命令列を照合し、除数がゼロの場合の ZeroDivisionError と、それ以外の床除算の戻り値を整数引数全体について示す。floorDivisionBounds は負の除数を含む丸め方向を示す。非ゼロの整数リテラルによる除算は算術式の内部とローカル変数の /= にも対応する。

明示的なリテラルゼロによる除算、内側で変数を除数とする入れ子の除算、変数による /= は未対応。整数演算の再定義や Float、Prism と CRuby コンパイラ全体の正しさは証明範囲外。

### GEN-01/04/05.YARV.W63　入れ子の整数演算と例外の伝播

`ruby tools/yarv_source_bridge.rb --outcomes EXPRESSION.json NEW_OUTPUT_DIR` で整数の戻り値と ZeroDivisionError の両方を検証する。既存モードの受理範囲は維持する。

```json
{"params":["x","y","z"],"body":"x / (y / z) + (x - y) * (z / x)"}
```

対象は整数引数、整数リテラル、括弧、加減乗除からなる単一式。ゼロ除算が起きる入力を含めて proved になるため、例外が起きないという保証には使えない。arithmeticCases は整数に評価されるか、実行中に除数がゼロの opt_div に到達するかを示す。zeroLeft と zeroRight は式の左右で発生した例外が後続の演算を止めることを支える。rawArithmeticOutcome は実際に取り込んだ命令列の復号と評価結果を照合する。算術式以外を拒否することで、未対応の式の評価失敗をゼロ除算と混同しない。

演算子の再定義、Float、代入、rescue、任意のメソッド呼び出しはこのモードの対象外。Prism と CRuby の変換処理全体の正しさは未証明。

### GEN-01/04/05.YARV.W64　代入を含む整数演算の結果と例外

`ruby tools/yarv_source_bridge.rb --outcomes EXPRESSION.json NEW_OUTPUT_DIR` でローカル変数への代入と +=、-=、*=、/= を含む直線的な処理を検査する。

```json
{"params":["x","y","z"],"body":"q = x / y; q *= z; q /= y / z; x += q; x /= z"}
```

引数以外の初期値は nil とし、initializedCases で初期化済みの整数だけを読めることを確認する。runExpression はゼロ除算時に後続の命令を実行せず例外を返すことを示す。LocalArithmetic.sound は中間の setlocal と最終代入の dup、setlocal、leave を区別する。rawLocalOutcome は取り込んだローカルスロット番号と命令列を検査し、全整数引数について戻り値または例外が一致することを示す。

代入は文の位置に限る。式の内部での代入、条件分岐、rescue、例外ハンドラーから見たローカル変数の状態はこの証明の対象外。

### GEN-01/04/05.YARV.W65　分岐とゼロ除算

`ruby tools/yarv_source_bridge.rb --outcomes EXPRESSION.json NEW_OUTPUT_DIR` で、整数の比較を条件とし、各枝が整数式を返す末尾の if、elsif、unless、三項演算子を検査する。

```json
{"params":["x","y","z"],"body":"x / y < 0 ? x / z : z / x"}
```

guardCases は比較の両辺の評価とゼロ除算を区別する。OutcomesAt.choose は条件式で例外が起きた場合はそこで停止し、比較が完了した場合は選ばれた枝だけを実行することを示す。OutcomesAt.bind は代入後の初期化済みスロットを追跡する。rawBranchOutcome は全整数引数について、抽出した命令列のデコードとモデル上の戻り値または ZeroDivisionError の一致を示す。Prism と CRuby からの抽出処理は信頼境界に残る。短絡条件、else の省略、各枝が代入で終わる形、演算子の再定義、例外の捕捉はこの証明の対象外。

### GEN-01/04/05.YARV.W66　比較の短絡評価と例外

`--outcomes` で整数比較を `&&` と `||` で組み合わせた分岐を検査できる。

```json
{"params":["x","y","z"],"body":"x == 0 || (y != 0 && x / y > 0) && z / x > 0 ? 7 : y / z"}
```

この例では x が 0 なら 7 を返す。x が 1、y が 0 なら x / y を評価せず、最後の y / z を評価する。そこで z が 0 なら ZeroDivisionError になる。

ProcGuard.expand_eval と ProcPlan.expand_denote は、条件を直接評価した結果が分岐木の評価と一致することを示す。OutcomesAt.short は dup、branchif または branchunless、pop を使って左辺を保持する命令列について、右辺を実行する条件と例外の伝播を証明する。rawBranchOutcome は展開前の sourcePlan を使う。対象は各条件が整数比較で各枝が整数式を返す場合に限る。任意の Ruby オブジェクトの真偽値やユーザー定義演算子は扱わない。

### GEN-01/04/05.YARV.W67　独自マッチャーの真偽値と例外

`ruby tools/yarv_source_bridge.rb --matcher-outcomes DECLARATION.rb NEW_OUTPUT_DIR` は、RSpec::Matchers.define の match と、明示された match_when_negated を別々に検証する。

```ruby
RSpec::Matchers.define :quotient_above do |divisor, limit|
  match { |actual| divisor != 0 && actual / divisor > limit }
  match_when_negated { |actual| actual / divisor <= limit }
end
```

divisor が 0 なら、肯定側は false を返し、否定側は ZeroDivisionError を送出する。matchBlockOutcome と Negated.matchBlockOutcome はそれぞれの結果を全整数引数で証明する。matcherResult の外側の none は VM の異常を表し、正常な不一致や Ruby の例外とは区別する。proved は抽出した各ブロックと命令列の結果が一致することを示す。すべての入力でマッチが成功することや、例外が発生しないことは保証しない。

対象は整数引数、整数の局所代入、比較、真偽値リテラル、短絡条件、各枝が真偽値を返す分岐。クラス形式、独自演算子、例外捕捉、RSpec の DSL 自体の正しさはこのモードでは検証しない。

### GEN-01/04/05.YARV.W68　例外を含むマッチャーの一般化

`--spec`、`--infer`、`--generalize` は、従来の変換で扱えない DSL 形式のマッチャーに対して W67 の変換を試す。対象ブロックは report.json の scope が integer_rspec_match_outcomes になる。AI に渡すプログラムの変数名は匿名化し、整数の床除算と短絡評価を保つ候補を求める。

```ruby
RSpec::Matchers.define :quotient_above do |divisor, limit|
  match { |actual| divisor != 0 && actual / divisor > limit }
  match_when_negated do |actual|
    q = actual / divisor
    q <= limit
  end
end
RSpec.describe "quotient" do
  it "checks both blocks" do
    expect(8).to quotient_above(2,3)
    expect(-5).not_to quotient_above(2,-3)
  end
end
```

上の例を spec.rb として保存し、各出力先には新しいディレクトリ名を指定する。

```sh
ruby tools/yarv_source_bridge.rb --spec spec.rb checked
ruby tools/yarv_source_bridge.rb --infer spec.rb inferred
ruby tools/yarv_source_bridge.rb --generalize spec.rb inferred/candidates.json replayed
```

verifiedOutcome は全整数引数について候補の予測と命令列の実行結果を照合する。候補の評価で値が得られない場合は ZeroDivisionError に対応する。これは型検査済み整数式と比較からなる候補に限った解釈である。generalizes は候補の同時成立から各期待値を導く。個別の期待値では真偽値の返却を要求するため、例外は not_to の成功にもならない。否定側の候補に divisor != 0 のガードを加えると、この例の入力だけでは区別できないが、ゼロ除算を隠すため全称証明は通らない。証明に失敗した候補は unknown とする。

### GEN-01/04/05.YARV.W69　クラス形式マッチャーの除算と例外

`--matcher-outcomes` はクラス形式の matches? と、指定されている場合は does_not_match? も検証する。RSpec の例を含むファイルには `--spec`、`--infer`、`--generalize` を使う。各メソッドの scope は integer_rspec_class_outcomes となる。

```ruby
class RatioLimit
  def initialize(divisor, limit)
    @threshold = limit
    @denominator = divisor
  end
  def matches?(actual)
    @denominator != 0 && actual / @denominator > @threshold
  end
  def does_not_match?(actual)
    q = actual / @denominator
    q <= @threshold
  end
end
```

methodOutcome は、コンストラクタの計算結果、フィールド参照を展開したメソッド命令列、真偽値またはゼロ除算の一致をまとめて示す。コンストラクタに分岐があるときは各経路で証明を生成し、個別の期待値では引数に対して選んだ経路を selectedInit で照合する。引数の順とフィールドへの保存順が異なる場合も、各読み出し位置を元のフィールド番号で検査する。

扱うのは整数の初期化と初期化後にフィールドを変更しないメソッド。コンストラクタ自身での除算、メソッド内でのフィールド変更、例外捕捉、動的ディスパッチ全体の意味保存は対象外。

### GEN-01/04/05.YARV.W70　初期化中に起きるゼロ除算

分岐のない initialize で整数の / と局所変数の /= を使える。クラス宣言のみを検証するときは `--matcher-outcomes`、期待値まで検証するときは `--constructor-outcomes` を次のように指定する。

```sh
ruby tools/yarv_source_bridge.rb --constructor-outcomes --spec spec.rb checked
ruby tools/yarv_source_bridge.rb --constructor-outcomes --infer spec.rb inferred
ruby tools/yarv_source_bridge.rb --constructor-outcomes --generalize spec.rb inferred/candidates.json replayed
```

```ruby
class AboveRatio
  def initialize(n, d)
    @threshold = n / d
  end
  def matches?(x)
    x > @threshold
  end
end
RSpec.describe "ratios" do
  it "checks the quotient" do
    expect(3).to AboveRatio.new(5, 2)
    expect(-3).not_to AboveRatio.new(-5, 2)
  end
end
```

constructorValues はソースから集めた除数を評価順に検査した結果と、初期化命令を実行した結果の一致を示す。局所変数が上書きされても、それ以前の除算は検査対象に残る。classAgreement では初期化が成功したときだけメソッドの実行へ進む。verifiedOutcome は初期化を含めたクラスの結果を推測した候補と比較する。上の例で候補は `x > n / d` となる。d が 0 なら new が例外を送出し、否定の期待値も成立しない。

条件分岐を含む initialize 内での除算、初期化中の例外捕捉、任意の副作用は未対応。従来のオプションで扱うコンストラクタの範囲は変わらない。

### GEN-01/04/05.YARV.W71　初期化経路ごとのゼロ除算

W70 のオプションで、分岐や短絡条件を含む initialize の除算も検査できる。

```ruby
class ConditionalRatio
  def initialize(n, d)
    if d == 0 || n / d > 1
      @limit = n
    else
      @limit = n / (d + 1)
    end
  end

  def matches?(x)
    x > @limit
  end
end
```

d が 0 のときは最初の比較だけで条件が成立する。n が 1 で d が -1 のときは else に進み、そこでゼロ除算になる。各経路が持つ除数の一覧は、それ以前に実行した代入と比較を含む。選ばれなかった枝の除数は含まない。

Lean の route は除算命令に到達すると、通過済みの命令列を再生してスタック上の除数を検査する。initOutcome は正常な経路を some (.ok ...)、ゼロ除算を some (.error "ZeroDivisionError")、不正な経路を none で表す。constructorRoute がソースから作った経路選択との一致を証明する。selectedInit は正常な経路だけを返す。

一般化候補は経路別に検証する。各経路に展開した式について全整数入力の例外を保存する必要があり、例えば `(1 / d == 1 / d) && x > n` の先頭の比較は d が 0 のときに例外を起こすために必要となる。具体的な期待値にはその引数で選ばれる経路を使う。既存の比較回数と経路数の上限、整数演算と不変フィールドの制約は残る。

### GEN-01/04/05.YARV.W72　例外を期待する RSpec

`--spec`、`--infer`、`--generalize` は、対応する整数マッチャーについて、次のような通常の期待値と例外の期待値を同時に検査する。

```ruby
RSpec::Matchers.define :quotient_above do |divisor, limit|
  match { |actual| divisor != 0 && actual / divisor > limit }
  match_when_negated { |actual| actual / divisor <= limit }
end

RSpec.describe "division" do
  it "checks the negative predicate" do
    expect(8).to quotient_above(2, 3)
    expect { quotient_above(0, 3).does_not_match?(7) }.to raise_error(ZeroDivisionError)
    expect { expect(1).not_to quotient_above(0, 4) }.to raise_error(ZeroDivisionError)
  end
end
```

例外の行には expected_exception を記録する。exceptionConsequence は候補がその入力で値を返さないことと一般化した法則から、命令列が ZeroDivisionError を送出することを導く。正常な false、VM の異常、証明失敗はいずれも例外の成立には使えない。

初期化中の例外を検査する場合は W70 と同じく `--constructor-outcomes` を指定する。`expect { AboveRatio.new(4, 0) }.to raise_error(ZeroDivisionError)` のような初期化だけの行は constructor_only として記録し、初期化の結果を直接検証する。メソッドが呼ばれる前の例外は、メソッドの真偽値の学習例には含めない。分岐を含む初期化では、全経路を持つ最初の名前空間の initOutcome を使う。

対応する外側の形式は単一の式を含むブロックと `to raise_error(ZeroDivisionError)`。任意の例外クラス、例外メッセージ、例外を検査する追加ブロック、任意の Ruby 文の実行は対象外。

### GEN-01/04/05.YARV.W73　独自マッチャーを使わない例外の期待値

`ruby tools/yarv_source_bridge.rb --spec spec.rb checked` は、外部変数に依存しない整数式や比較を含む expect ブロックも検査する。

```ruby
RSpec.describe "integer division" do
  it "raises on the selected path" do
    expect { 7 / 0 }.to raise_error(ZeroDivisionError)
    expect { d = 2 - 2; 1 / d }.to raise_error(ZeroDivisionError)
    expect { (1 / 2) == 0 ? 7 / (2 - 2) : 6 }.to raise_error(ZeroDivisionError)
  end
end
```

ファイルの保存済みバイト列を実行せずに CRuby でコンパイルし、expect の送信命令と Prism のブロック ID で対応づける。同じ行の複数のブロックも個別に扱う。各行の node_id と iseq_sha256 をレポートに残す。Expression 各名前空間の checked は、ブロックの命令列をデコードした結果とソース式の評価を確認し、VM が ZeroDivisionError で停止することを示す。ソースの解析、コンパイラによる ID の割り当て、RSpec のディスパッチは信頼境界に残る。

独自マッチャーがある場合は、直接検査した行も allExpectations に含める。これらの行をマッチャーの学習例に混ぜない。直接検査だけのファイルは --spec を使う。推測対象となるマッチャーがない場合、--infer と --generalize は unknown を返す。任意のメソッド呼び出し、ブロックの外部変数、例外の捕捉、例外メッセージの照合は未対応。

### GEN-01/04/05.YARV.W74　整数式と真偽値の通常の期待値

`ruby tools/yarv_source_bridge.rb --spec spec.rb checked` は、引数が外部変数に依存しない整数式や真偽値のとき、次の期待値を直接検査する。

```ruby
RSpec.describe "values" do
  it "checks expressions" do
    expect(2 + 3 * 4).to eq(7 + 7)
    expect(-7 / 2).not_to eql(-3)
    expect(2 < 3).to be(true)
    expect(1 + 1).to be >= 2
    expect(0).to be_truthy
    expect(1 == 2).to be_falsey
  end
end
```

eq と eql は整数と真偽値、be(value) は期待値が真偽値の場合に対応する。引数なしの be、be_truthy、be_falsey、be_falsy は Ruby の真偽判定を使う。be に続く <、<=、>、>= は肯定の整数比較に限る。not_to と to_not でも両引数の正常な評価を要求する。

CRuby の送信命令とノード ID から実値と期待値の命令列を取り出し、それぞれをソース式から生成した命令列と照合する。各 Expression の checked は任意の初期スタックについて、各引数が対応する値を先頭に積むことと、指定した判定の成立を示す。マッチャーの意味は上記の型に限定したモデルを使う。RSpec 本体や Ruby のメソッド再定義、短絡分岐を含む引数、外部変数は証明範囲に含まない。独自マッチャーとの混在時も直接検査した行は一般化候補の学習例に含めない。

### GEN-01/04/05.YARV.W75　引数内の分岐と短絡評価

W74 の実値と期待値のどちらにも、整数または真偽値を返す条件分岐と、真偽値の短絡評価を含められる。Ruby の命令列から呼び出し直前のラベルまでを取り出し、decodeProc とソースから構成した ProcPlan.lower の一致を検査する。選ばれない枝にゼロ除算があってもよい。選ばれた枝が例外になる場合は否定の期待値でも unknown になる。

ExpressionN.checked は各引数の計算結果と判定に加え、任意のスタックにその値だけを積み、環境を保存して命令列の終端に到達することを示す。execArgument_continuation は、その終端から任意の後続命令列の実行を再開できることを evalYarvLoop との等式で示す。対象はサポートする命令に変換できる閉じた式に限る。外部変数、任意の Ruby 呼び出し、RSpec 本体のディスパッチは証明範囲に含まない。

### GEN-01/04/05.YARV.W76　例の中での代入と再代入

組み込みの値マッチャーを使う例では、期待値の前や期待値同士の間に置いたローカル変数への代入を順に追跡する。Prism の変数名の並びを CRuby のローカル変数表と照合し、各書き込みのノード ID とスロットを確認する。通常の代入と整数の +=、-=、*=、/= に対応する。各行の assignments に、その時点までの代入を記録する。

ExpressionN.writeK は右辺が正常に値を返し、実際の命令列を復号した結果がソースから生成した計算と書き込みに一致し、任意のスタックを保ったまま次の環境を作ることを示す。checked は先行する全代入の成立を要求する。未使用の変数への代入が例外になる場合も unknown になる。直前の組み込み期待値の呼び出し自体はローカル変数を変えないとモデル化する。分岐を含む代入の右辺、外部スコープの変数、最後の期待値より後の代入、同じ例での独自マッチャーとの併用には対応していない。

### GEN-01/04/05.YARV.W77　代入の右辺の条件分岐

W76 の通常代入と再代入では、同じ型の値を返す条件分岐と真偽値の短絡評価も扱う。右辺を ProcPlan に変換し、分岐ラベルを残して復号した命令列が、計算の後に該当スロットへ書き込む命令列と一致することを確認する。先に代入した真偽値を後続の分岐条件に使える。選択した枝の例外、未初期化の読み込み、整数をそのまま条件にした分岐は unknown とする。演算子代入の右辺は引き続き直線的な式に限る。

### GEN-01/04/05.YARV.W78　独自マッチャーに渡す整数式とローカル変数

組み込みの値マッチャーと同じ例で、RSpec::Matchers.define の独自マッチャーや対応するクラスのコンストラクターに整数式を渡せる。引数を省略した DSL 呼び出し、複数の引数、否定、途中の再代入も扱う。たとえば次の最初の呼び出しでは推測用の入力列が [3, 4, 15]、最後では [3, 4, 12] になる。

```ruby
RSpec::Matchers.define :above_quotient do |d, limit|
  match do |n|
    d != 0 && n / d > limit
  end
end
RSpec.describe "bindings" do
  it "binds ordered inputs" do
    n = 15
    d = n > 0 ? 3 : 1 / 0
    bound = 3
    expect(n).to above_quotient(d, bound + 1)
    n -= d
    expect(n).to eq(12)
    expect(n).not_to above_quotient(d, bound + 1)
  end
end
```

YarvMatcherInputs は対象プログラムを実行せず、Prism の式から推測用の整数を計算する。BoundN.checked が先行する代入、各式の意味、実際の命令列の復号、任意のスタック上での引数の順序と環境の保存を検査する。マッチャー引数と実値を並べた同一の入力列を、個別の観測と generalizes の両方が参照する。判定結果が変わらない整数への差し替えも検出できる。

この検査は整数式を渡す通常の期待値が対象で、例外用の expect ブロックへの外部変数の取り込み、任意のメソッド呼び出し、動的な定数解決、RSpec 本体の挙動は証明していない。リテラルだけを渡し例内に代入がない従来の行には呼び出し側の命令列検査を追加していない。

### GEN-01/04/05.YARV.W79　リテラルを渡す通常の独自マッチャー

W78 の呼び出し側の検査を、代入を伴わず整数リテラルだけを渡す場合にも適用する。BoundN.checked は入力列の長さも要求する。末尾の値が 0 のとき、要素の欠落を既定値の 0 で補っても成立しない。引数なしのマッチャーではマッチャー引数の命令列が空であることも検査する。例外を検査するブロック内の呼び出しはこの段階の対象外である。

### GEN-01/04/05.YARV.W80　独自マッチャーの例外と入力評価

raise_error(ZeroDivisionError) のブロックが単一の独自マッチャー呼び出しを含むとき、内側の expect と、matches? または does_not_match? の直接呼び出しの両方で入力を検査する。対象のブロックと呼び出しの命令列、ノード ID、末尾の leave を照合する。直接呼び出しではファクトリーの後に実値を計算するため、各引数の命令列を呼び出し順に従って切り出す。

BoundN.checked が両方の引数列の正常評価を要求する。たとえば引数の 3 / 0 によって RSpec が成功しても、マッチャー本体が例外を返すという一般化の根拠にはできない。この場合は unknown を返す。初期化自体の例外を検査する constructor_only は従来のリテラル限定の検査を使う。外部変数の取り込みや RSpec の例外捕捉機構全体は証明していない。

### GEN-01/04/05.YARV.W81　初期化の例外と引数の評価順

--constructor-outcomes では、初期化中のゼロ除算を検査する例についても、元の expect ブロックからコンストラクター引数の命令列を取り出して BoundN.checked で照合する。対象は単独の new、matches? などの直接呼び出し、内側の expect を使う形式である。

* AboveRatio.new(1, 0).matches?(1 / 0) では初期化が先に失敗する。メソッド引数を評価せず、推測の観測値にも含めない。
* expect(3 + 1).to AboveRatio.new(1, 0) では先に 4 を計算する。pre_constructor_actual に記録して証明し、初期化に渡すのはコンストラクター引数だけにする。
* 実値やコンストラクター引数の計算が先に失敗するときは、初期化での例外の証拠にはできないので unknown を返す。

分岐のない初期化では sourceFields と runInit の失敗、classSource と classRun の結果を照合する。一般化時は未使用のメソッド引数の位置に任意の整数を補っても候補が例外を予測することを Law から導く。分岐のある初期化は initOutcome の経路上の例外を直接検査する。成功した経路に対する候補の定理を失敗経路に適用しない。到達しない式自体の意味や、任意のクラスの動的メソッド探索を証明するものではない。

### GEN-01/04/05.YARV.W82　整数の剰余

CRuby の opt_mod と送信情報（%、フラグ 16、引数 1 個）を検査し、整数の % と %= を扱う。floorModuloSpec が商と剰余による復元式と正負の除数に応じた範囲を示す。ゼロ除算は Int.fmod を呼ぶ前に検出する。zeroPrefix は実際に先頭から実行して除数 0 に到達した命令が opt_div または opt_mod であることを要求する。短絡評価、ローカル変数、独自マッチャー、対応するクラスの初期化でもこの区別を使う。

例として -7 % 3 は 2、7 % -3 は -2 になる。ゼロ除算を含む複合算術式には --outcomes、初期化には --constructor-outcomes を使う。文字列の書式指定や整数以外の演算、演算子の再定義は対象外である。

### GEN-01/04/05.YARV.W83　例外ブロックによる親スコープの参照

同じ it 内の代入、値の期待値、ゼロ除算を検査する算術ブロックを順に検証する。たとえば d -= 2 の後で expect { x = total + 2; x % d }.to raise_error(ZeroDivisionError) を実行するときは、その時点までの代入の結果をブロックの環境として使う。後続の代入はこの環境に影響しない。

getlocal_WC_1 は親の変数表、getlocal_WC_0 はブロックの変数表に照らして decodeClosure で復号する。レポートの captures は親の変数表全体をスロット順に列挙する。ExpressionN.checked は先行する書き込み、復号、ソースからの命令生成、具体的な環境におけるソースと VM の例外をまとめて検査する。親への書き込み、複数段の取り込み、例外ブロック内の独自マッチャーへの親変数の受け渡しは未対応である。

### GEN-01/04/05.YARV.W84　例外ブロックの独自マッチャーに渡す親変数

例の中で初期化した変数を、raise_error のブロック内でマッチャーの引数や実値、コンストラクター引数に使える。外側の expect 呼び出しとブロックの対応を確認し、直前までの代入から作った環境に対して getlocal_WC_1 を decodeClosure で復号する。BoundN.checked が代入、各入力の値、命令列、スタックと環境の保存を検査する。AI の推測にはその時点の値が渡る。

例外を起こしたのがマッチャーの入力計算である場合、マッチャー本体の例外とは認めない。初期化で失敗する直接呼び出しでは、到達しないメソッド引数を観測値に含めない。対象はブロック内に単一の呼び出しがある場合で、親変数の更新や多段の取り込みには対応していない。

### GEN-01/04/05.YARV.W85　例外ブロック内の一時変数と再代入

独自マッチャーやコンストラクターを呼ぶ前に、同じブロック内でローカル変数を初期化・再代入できる。親の変数を読み取る命令とブロック内の変数を変更する命令は、それぞれの変数表に照らして decodeClosure で復号する。各書き込みの正常終了とスタック保存を示し、最後の書き込みの直後から引数の評価を検査する。

例の中の代入は assignments、ブロック内の代入は block_assignments に記録する。同じ名前の変数が別のブロックで使われても一時変数の状態は引き継がない。未使用の代入が先に例外を起こした場合は unknown とする。ブロックから親変数を書き換える場合、任意の副作用、複数のマッチャーを含むブロックは対象外である。

### GEN-01/04/05.YARV.W86　独自マッチャーの例外より前に書いた親変数

raise_error のブロックで独自マッチャーを呼ぶ前に、例のローカル変数を代入・演算子代入で更新できる。Prism の深さと変数表、CRuby の setlocal_WC_1、書き込み先の逆順スロットを照合する。親への書き込みを扱う命令列には decodeWritableClosure を使う。引数評価などで使う decodeClosure は親への書き込みを引き続き拒否する。

parentStoreIndex は親スロットを平坦化しても正しい親変数の添字に復号されることを示す。projectParent_update は親の更新だけが残り、ブロック内の一時変数が外側に漏れないことを示す。後続の期待値の証明は、先行ブロックの BoundN.checked、ブロック開始時の状態の一致、親の変数表への射影を要求する。各ブロックの更新先は parent_writes に記録する。

このモデルではマッチャーの例外を RSpec が捕捉すると、正常に完了した代入の効果が残る。例外の成立は別途 allExpectations で要求する。RSpec 自体の例外捕捉、任意の副作用、複数段の親への書き込み、代入の右辺で失敗した後の状態は証明していない。

### GEN-01/04/05.YARV.W87 算術例外と親変数

整数を扱う expect ブロックで、外側の初期化済み変数への代入を追跡する。除算や剰余の計算が失敗したときは、完了した代入だけが次の期待値から見える。parent_writes は構文上の書き込み先であり、失敗・未到達の命令も含む。

runWithLocals_outcome は任意の命令列、初期状態、実行ステップ上限で、状態を返す実行器の結果が既存の evalYarvLoop と一致することを示す。OutcomesAt.storeReturn は末尾の代入式の成功と失敗を扱う。各対象例では、実際の命令列を復号し、例外時の変数表とソースから計算した ProcPlan.finalEnv の一致を Lean で検査する。

状態の一致は対象例の具体的な初期値について検証する。分岐内の親変数への書き込み、任意の副作用、RSpec の例外捕捉処理全体、CRuby コンパイラ全体の正しさは未証明。

### GEN-01/04/05.YARV.W88 分岐と代入の完了

整数演算の例外を検査するブロックの末尾に if / else があるとき、入れ子の分岐にも親変数のスロット情報を渡す。推論の入力を作る際は、条件の計算時点の値で経路を選び、例外が発生した時点で処理を打ち切る。Lean では両経路の命令列を検査する。

ProcPlan.committed は実行した経路で代入に成功したスロットを順に記録する。ProcPlan.unchanged_of_not_committed は任意の ProcPlan と初期変数表について、この列に含まれないスロットの値が変わらないことを示す。命令列での例外発生時の変数表とソースの変数表の一致は、引き続き各具体例について確認する。

末尾以外の条件付き代入から共通処理へ合流する命令列は未対応である。

### GEN-01/04/05.YARV.W89 条件付き代入の合流

整数演算の例外を検査する expect ブロックで、末尾の式より前にある if / unless の代入を扱う。後置条件、複数の代入、連続する分岐では、条件に応じて更新した変数表で後続の処理を実行する。途中で演算に失敗すると後続の代入は実行しない。

StatementPrefix.thenPlan は各経路に同じ後続処理を接続する。StatementPrefix.lower は後続処理を一度だけ配置し、合流先の命令位置を計算する。復号した実命令列との一致を emittedMatches で検査する。OutcomesAt.forward は前方ジャンプの先で成立する実行結果をジャンプの手前でも保証する。各例の rawBranchOutcome は任意の整数引数の結果を、checked は具体的な入力の例外と変数表を検査する。

分岐ごとに証明を展開するため、連続した分岐が多い場合は証明が大きくなる。ループや任意の副作用を含む分岐、CRuby 全体のコンパイルの正しさは未証明。

### GEN-01/04/05.YARV.W90 合流後の証明の共有

条件付き代入の合流点ごとに後続処理の証明を一度生成する。各経路から同じ命令位置の定理を参照し、OutcomesAt.weaken で後続処理が要求する初期化済みスロットを利用できることを確認する。片方の経路でしか代入されないブロック内変数は合流後の初期化済み変数に含めない。合流を含む命令列の復号定理だけ maxRecDepth を 4096 に設定する。

同じ整数変数に対する後置 if を 3、6、9、12 個と増やすと、生成した分岐の証明数は従来の 7、63、511、4095 から 3、6、9、12 になった。12 個のとき emittedMatches の直後から rawBranchOutcome の直前までの生成量は 1,693,070 バイトから 9,193 バイトに減少した。これは該当例の証明テキストの測定で、Lean の検証時間や任意の条件式についての計算量の保証は含まない。

### GEN-01/04/05.YARV.W91 事前判定ループの例外と変数表

初期化済みの整数変数を使う expect ブロックで while / until の反復、入れ子、複数の代入、末尾の整数式を扱う。LoopPlan.run はソースの条件判定、代入、継続を実行する。LoopPlan.lower は本体と条件の位置を計算し、後方ジャンプ、putnil、末尾以外での pop を含む命令列を生成する。実際のブロックから復号した命令列と照合し、具体的な初期値でソースと VM が同じ例外と変数表を返したことを checked で検査する。

ソースは 128 ステップ、VM は命令数の 128 倍を上限とし、レポートの source_step_limit と vm_step_limit に記録する。推論入力を収集する Ruby 側でもブロック全体で反復回数を制限する。上限到達は例外の証拠として使えない。runWithLocals_raised_more は任意の VM 命令列について、一度到達した例外と変数表が実行上限を増やしても変わらないことを示す。

任意の入力での停止性、全ループの意味保存、ループ内の条件付き代入、break / next、後置判定の begin ブロックは未証明である。

### GEN-01/04/05.YARV.W92 反復ごとの条件分岐

LoopPlan.branch は現在の変数表で条件を評価し、選択した側の処理を共通の後続処理より先に実行する。整数変数を更新する if / else、unless、後置条件を扱う。分岐先は各本体の命令数から計算し、親変数の更新と例外発生時の変数表を実際の命令列と照合する。合流後に読み出す変数には両経路での初期化を要求する。

LoopPlan.raised_more は任意のソース側の実行状態で、すでに例外に到達していれば上限を増やしても同じ例外と変数表になることを示す。各例の checked ではこの定理と VM 側の runWithLocals_raised_more を用いる。上限内に終了しない場合や、任意の入力に対する意味保存はこの証明の対象外である。break / next は未対応。

### GEN-01/04/05.YARV.W93 ループ内の break と next

while / until の本体で、引数なし、または整数式を一つ取る break と next を扱う。LoopPlan.seek は実行中の最も内側のループの再開位置を探す。分岐後に予定されている未実行のループと実行中のループを区別する。引数でゼロ除算が起きると、移動前の変数表が残る。

LoopPlan.lowerAt は next の移動先を条件判定の先頭、break の移動先を通常終了時の putnil の直後に設定する。LoopPlan.lowerAt_length は任意の計画と開始位置、ジャンプ先について、命令位置の計算に使う幅が生成した命令数と一致することを示す。実際の命令列との対応と例外時の変数表は具体例ごとに検証する。

再開時の条件判定は通常の判定と同じ一ステップを消費する。単純な加算を繰り返してからゼロ除算する例では、42 回の反復で 128 ステップを使い切って例外に到達する。43 回では上限内に例外を確認できず unknown となる。ループの戻り値を利用する式、複数の引数、redo、非局所的なブロック脱出は未対応。

### GEN-01/04/05.YARV.W94 ループ内の redo

while / until の redo は条件判定を経由せず、実行中の最も内側のループ本体へ戻る。LoopPlan.restart_innermost は、途中に別の再開フレームがなければ、保留中の文を捨てて本体を再開し、現在と外側のフレームを保つことを示す。LoopPlan.lowerAt_length は本体先頭へのジャンプを含む命令列でも成立する。

Ruby 側の入力収集では redo ごとに反復回数を消費する。Lean 側ではソースが例外に到達したことを先に検査する。上限に達した場合は unknown となる。具体例の証明から任意入力の停止性は導かない。イテレータブロック内の redo と後置判定の begin は対象外である。

### GEN-01/04/05.YARV.W95 後置判定ループ

begin ... end while と begin ... end until は初回だけ条件判定より先に本体を実行する。後続の next は条件判定へ、redo は本体先頭へ進む。通常の後置修飾式と begin を伴う後置判定は Prism の begin_modifier? で区別する。

LoopPlan.postTest_entry は初回のソース側の実行順序を示す。LoopPlan.entry_step は任意の本体と初期状態について、生成した先頭命令がスタックと変数表を保ち、事前判定では本体の直後、後置判定では本体先頭に移ることを示す。ループ全体の例外と変数表は具体例ごとに検証する。

rescue / else / ensure を伴う begin は例外ハンドラの意味が必要になるため unknown とする。ソース側の実行上限は 128 ステップである。

### GEN-01/04/05.YARV.W96 後置判定ループの ensure

expect ブロックの先頭にある begin ... ensure ... end while / until を扱う。本体と後処理はいずれも整数式の代入列で、例外は ZeroDivisionError を対象とする。通常の経路では本体に続く後処理を実行し、保護範囲内の例外では子命令列に移る。後処理が成功すると元の例外が再送出され、後処理自体が失敗するとその時点で代入を止める。

Ruby 側で例外処理テーブルと子命令列の種類、変数の深さ、例外の読み出しと throw 0 を検査する。Lean ではラベルから求めた保護範囲と継続位置、通常の命令列、例外用に復号した後処理を照合する。EnsureEntry.outside は範囲外の結果と変数表が変わらないことを示す。runWithEnsure_raised_more は例外到達後に主命令列の実行上限を増やしても結果と変数表が同じであることを示す。後処理は有限の直線命令列として評価する。

検証範囲は具体的な初期状態での例外種別と変数表である。例外オブジェクトの同一性、バックトレース、一般の throw、複数のハンドラ、rescue、ループ外の ensure は未対応。

### GEN-01/04/05.YARV.W97 ループ外の ensure

整数の代入列に続く begin ... ensure ... end と、expect do の本体に直接書く ensure を扱う。保護範囲の開始位置を先行する代入の命令数から求める。末尾の式の値を保持する場合はスタックの深さが 1、結果を捨てて後続の文を実行する場合は 0 となる。保護範囲、スタックの深さ、代入式の dup と後処理を実際の命令列と照合する。

LoopPlan.cleanup_success は成功する後処理の代入列について、所定のステップを消費した後の変数表と継続を示す。LoopPlan.saved_assignment は末尾の代入が成功し後処理も成功した場合に、後処理前の代入値が式の結果となることをソースモデルで示す。RSpec の例外検査では具体的な初期状態から例外と変数表を確認する。複数のハンドラ、rescue、任意の副作用は未対応である。

### GEN-01/04/05.YARV.W98　ゼロ除算の捕捉と後処理

整数の期待値ブロックで、単一の `rescue ZeroDivisionError` に続く `ensure` を扱う。Ruby 側で例外クラス、分岐、再送出、例外表の順序と範囲を照合する。Lean 側では復号した子命令列を実行し、正常復帰時には更新後の局所変数と返り値で保護区間の末尾から再開する。捕捉中の再度のゼロ除算は同じ節に戻さず、後処理を一度実行する。

`rescue_child_return` と `rescue_child_fault` は子の実行結果を前提とした遷移を示す。個々の入力ではソース側の実行（上限128ステップ）と命令列の結果を具体的なフレームで照合する。例外変数、複数の捕捉節、else、明示的な retry、任意の例外階層や CRuby コンパイラ全体の正しさは対象外。

### GEN-01/04/05.YARV.W99　ensure のない例外捕捉

整数の期待値ブロックの明示的な begin とブロック直下の単一の `rescue ZeroDivisionError` に対応する。Ruby 側は rescue と retry の例外表を確認し、ensure がない場合は余分なエントリを拒否する。後処理を空の命令列で表し、レポートには実在するハンドラだけを記録する。空の捕捉節は CRuby の putnil と leave に対応し、変数を変更せず nil を返す。

Lean の `rescue_without_cleanup` は保護区間内で捕捉した後、子命令列が例外で終了した場合に、その例外と子の最終環境をそのまま伝えることを示す。個別の期待値は W98 と同じ実行上限で検証する。else、複数節、例外変数、明示的 retry は未対応。

### GEN-01/04/05.YARV.W100　rescue の else と再開位置

整数の期待値ブロックで単一の `rescue ZeroDivisionError` に続く else を扱う。ソース側の LoopPlan は本体が正常終了したときだけ else を実行する。捕捉節と else では同じ捕捉を無効にし、外側の ensure は残す。命令列側は例外表の保護区間の終点と再開位置を別々に照合し、捕捉成功時は else を飛ばす。式の値が必要なら else の前で本体の値を捨てる。不要なら合流点でスタックから値を捨てる。

Lean の `rescue_else_fault` は保護区間の終点以降のゼロ除算がこの rescue に戻らないことを示す。具体例では両経路の局所変数、再送出と後処理を W98 の上限で検証する。未実行の else も命令列の照合対象になる。例えば文字列を渡す raise は未対応で unknown となる。任意の Ruby メソッドの動的ディスパッチやコンパイラ全体の正しさは未証明。

### GEN-01/04/05.YARV.W101　分岐内の文字列付き raise

保護区間、捕捉節、else の末尾で、暗黙の受け手に文字列リテラルを一つ渡す raise を照合する。Ruby 側で連続する putself、文字列ロード、opt_send_without_block を確認し、メソッド名、引数の個数、呼び出しフラグが一致するときだけ一命令にまとめる。途中にジャンプ先があれば拒否する。Lean では Prism の文字列と命令列のバイト列を照合する。実行されなかった分岐も対象となる。

`LoopPlan.literal_raise_bypasses_zero` は標準の raise を仮定したモデルで、RuntimeError が ZeroDivisionError の捕捉節に入らず後処理へ進むことと、対応する命令の例外種別を示す。例外メッセージの観測、メソッドの再定義、文字列補間、任意の送信、命令をまとめる処理そのものの意味保存は未証明。期待する例外が ZeroDivisionError で実際には RuntimeError となるケースは unknown とする。

### GEN-01/04/05.YARV.W102　例外処理内の文字列 eval

保護区間、rescue、else の末尾で、既存の親フレームの整数変数を更新する暗黙の受け手の eval を扱う。引数は ASCII の文字列リテラル一つとし、各文は整数リテラルの代入または +=、-=、*=、/=、%= に限る。複数の書き込みに対応する。検証器は文字列を実行しない。Prism で親変数への書き込みを解析し、外側の命令列から取り出した文字列は独立に CRuby でコンパイルする。断片のローカル変数を名前で親スロットへ対応させ、呼び出しの位置に展開する。

証明には実行されない側を含む文字列のバイト列の一致、展開した命令列とソース側の変換結果の一致、具体的な例外と最終環境の一致を含める。LoopPlan.eval_drop_preserves_write と eval_drop_vm_suffix は、返り値を捨てても更新が残ることをソースと命令列の両側で示す。後続のゼロ除算では完了済みの代入と ensure による変更が残る。

標準の eval と上記部分言語でのスロット対応を仮定する。独立コンパイルと CRuby 内部の eval コンパイルの一般的な同値性は未証明。明示的な binding、補間、別の変数を読む右辺、新規ローカル、任意の Ruby コードにはこの変換を適用しない。

### GEN-01/04/05.YARV.W103　eval 内の親変数の読み取り

W102 の代入の右辺に、既存の親変数、整数、括弧、加減乗算、整数除算と剰余を組み合わせた式を許す。Prism には親スコープを渡す。CRuby の独立コンパイルでは、読み取り専用の変数がメソッド呼び出しに変わらないよう、親変数を同じ順序で宣言する。ローカル変数表と宣言部分の全命令を照合してから宣言部分を取り除き、変数番号を維持して参照の深さを変更する。

Lean の eval_read_after_write は、書き込んだスロットを読むと新しい値が得られ、他のスロットの値は変わらないことを示す。具体例では、書き込み後の値を使った計算、途中のゼロ除算、未選択の分岐と親スロット番号の改変を検証した。W102 の標準 eval の仮定は引き続き必要で、eval 内だけの新規変数、明示的な binding、任意のメソッド送信は未対応。

### GEN-01/04/05.YARV.W104　eval 内だけで使う一時変数

W103 の整数式を使う代入列で、一時変数を新しく定義して後続の式で参照できる。各文字列を個別に解析し、最初の代入の右辺を検査してから変数を初期化済みとして扱う。別の分岐でしか定義されない変数や、初回の複合代入は拒否する。Ruby 側の再現実行は親変数への代入だけを完了順に反映し、途中で例外になってもそれまでの更新を残す。

展開後の命令列では既存ブロック変数の後ろに一時領域を設け、CRuby の逆順のスロット番号を補正する。Lean の eval_private_write_preserves_caller は境界より後ろへの書き込みが境界より前の読み取りを変えないことを示す。各例では実際の配置と命令列の一致を確認する。既存ブロック変数と一時変数の同名利用、明示的な binding、任意の Ruby コード、CRuby 内部の動的コンパイルの一般的な正しさは対象外。

### GEN-01/04/05.YARV.W105　eval の戻り値と外側の代入

例外処理の各節の末尾に置く文字列 eval で、代入列の後に整数式を一つ書ける。最後の式の値を捨てる場合も、ゼロ除算の可能性があるため評価する。外側で値を変数に代入するときは、内側の書き込みを反映した環境で末尾の式を評価し、成功した場合だけ代入する。最後が代入文なら内側と外側に同じ値を書き込む。

Lean の LoopPlan.eval_result_store は値を返す式とその結果を代入する式の関係を示す。LoopPlan.eval_store_fault は二重代入の右辺が失敗したとき、両方の書き込みが行われず、直前の環境を保って再送出することを示す。個別の命令列では返り値を保持する経路と捨てる経路を照合する。W102 の標準 eval の仮定と整数式の制限は継続する。節の途中の eval や任意の動的呼び出しは未対応。

### GEN-01/04/05.YARV.W106　節の途中の eval と後続の代入

保護区間、rescue、else の途中で、通常の整数代入と複数の文字列 eval を順番に扱う。ArmStep は通常の代入、戻り値の破棄、内側の代入だけを残す処理、内側と外側の両方に代入する処理を表す。各文字列の一時変数は個別に初期化を検査する。式の値を使わない場合も例外の有無を評価する。

Lean の LoopPlan.catch_prefix_success は、任意の長さの文列を正常に評価できた場合に、更新後の環境で残りの文を実行することを示す。LoopPlan.catch_prefix_fault は失敗した文より後を飛ばし、それまでの環境で例外処理へ移ることを示す。LoopPlan.eval_prefix_fault は rescue を伴わない保護区間の式が失敗したときの後処理を扱う。これらはソースモデルの定理で、命令列との照合は個々の入力で行う。W102 の標準 eval の仮定と実行上限が残る。ensure 内の eval は未対応。

### GEN-01/04/05.YARV.W107　ensure 内の eval

ensure の後処理も ArmStep の列として実行する。通常経路のインライン命令列と例外経路の子命令列の両方について、eval 引数のバイト列をソースと照合し、展開した命令列を同じ後処理と比較する。後処理が成功すると元の結果を引き継ぐ。途中でゼロ除算が起きると、それまでの書き込みを保持し、残りの文を飛ばして新しい例外を伝える。

Lean の LoopPlan.cleanup_steps_success と LoopPlan.cleanup_step_fault は任意の後処理列の正常終了と失敗時の状態を扱う。cleanup_eval_write と cleanup_eval_fault は例外経路の命令列で代入結果の破棄と例外の置き換えを示す。個別の照合では通常終了、元の例外の再送出、RuntimeError から ZeroDivisionError への置き換えを検査した。W102 の標準 eval の仮定と整数式の制限は継続する。明示的な binding や任意の Ruby コードの動的コンパイルは未証明。

### GEN-01/04/05.YARV.W108　現在のスコープの binding

例外処理内の文字列 eval で、第2引数にその場の binding または binding() を渡せる。Ruby 側では暗黙の受け手と引数なしの binding 呼び出し、命令の連続性、eval の呼び出し情報を確認する。ソース側では Prism の引数と括弧の有無を調べる。Lean は各呼び出しの引数の数と binding のフラグを復号し、暗黙の環境、binding、binding() の順序と種類を各命令列で照合する。通常経路と例外経路の ensure は独立に照合する。

explicit_eval_frame は、明示的な環境の復号に成功する条件が引数2個かつフラグ28または20であることを示す。標準の binding と eval を仮定する。別の環境から渡された Binding、保存した変数経由の呼び出し、ファイル名や行番号付きの呼び出し、メソッド再定義を含む一般的な意味保存は未証明。

### GEN-01/04/05.YARV.W109　例外ブロック内に保存した Binding

expect ブロック冒頭の連続したローカル変数への binding または binding() の代入を扱う。Ruby 側はソース上の変数名と CRuby のローカル変数表から保存先を求め、putself、呼び出し情報、保存命令を照合する。保存先は再代入できず、文字列 eval の第2引数としてだけ読み出せる。複数の保存先を区別し、ブロックの親変数は呼び出し時の値を使う。

Lean の saved_binding_origin は検査を通過した保存先が登録された呼び出しフラグを持つことを示す。個々の証明ではソース側の保存先と正規化した命令列の読み出し先を照合する。標準の binding と eval を仮定し、保存と読み込みを取り除く変換の一般的な意味保存は未証明。expect 外で保存した Binding、複数の eval にまたがる新規ローカル変数の共有、任意の別スコープは未対応。

### GEN-01/04/05.YARV.W110　同じ Binding を使う eval 間のローカル変数共有

W109 の保存先と文字列内の変数名の組ごとに領域を割り当てる。同じ Binding で先に完了した代入は、後続の eval から参照できる。後の文で例外が発生しても、その前の書き込みは残る。別々の Binding で同じ名前を使った場合は別の領域を参照する。直接の binding 呼び出しと暗黙の環境では W104 の各呼び出し内での初期化検査を続ける。

具体的な実行経路で変数が初期化されたことを Ruby 側の再現実行で検査する。未初期化、nil や未定義の読み取りは整数モデルの対象外で unknown とする。Lean では領域の識別子の重複がないこと、展開後の各命令列、期待値を照合する。eval_binding_isolation は異なる2スロットへの書き込みが互いの値を保持することを示す。Ruby 側のフレーム配置の一般的な意味保存、expect 外で保存した Binding、別名経由の参照や任意の Ruby コードは未証明。

### GEN-01/04/05.YARV.W111 — example 内で保存した Binding

`it` で保存した `ctx = binding` を、内側の例外処理ブロックから `eval("x += y", ctx)` のように参照できる。Ruby 側で代入のノード ID、呼び出しフラグ、格納命令を照合する。整数の状態には Binding 自体を入れず、親のスロット番号にブロックの元のローカル変数数を足して保存先を識別する。Lean の `outer_binding_separate` は親と子の番号が重ならないことを示す。個別の証明では参照先と呼び出しフラグを検査し、例外処理後の整数値を照合する。

保存先への再代入は対象外。別の expect で eval が新設した私有変数に依存する場合は unknown とする。任意の Binding オブジェクトや CRuby 全体の意味保存は未証明。

### GEN-01/04/05.YARV.W112 — 複数の expect にまたがる Binding の私有変数

W111 で未対応だった私有変数の引き継ぎを、同じ example の例外処理ブロック間で扱う。保存先の変数名と eval 内の変数名の組で、直前に検証した終了状態のスロットを検索する。ブロックごとにローカル変数の数が変わっても、復元先は現在のローカル変数表から計算する。Lean の restore_binding_slot は指定した値の復元と、他のスロットの不変性を示す。各復元には前のブロックの checked が必要になる。

例外の前に完了した書き込みだけが残る。未初期化の読み出しや、別の Binding でしか定義されていない変数への依存は unknown。同名のブロックローカルとの共存、Binding の別名経由の操作、動的に組み立てた文字列は対象外。

### GEN-01/04/05.YARV.W113 — 外側の Binding と同名のブロック変数

example で保存した Binding を eval に渡す場合、呼び出し元の expect ブロックで新しく定義した変数はその Binding から見えない。再生処理はブロックに入る直前の名前だけを記録し、それぞれの値は eval の時点で読み取る。Lean 証明では同名のブロック変数と私有変数の格納位置の大小関係、命令列、例外発生後の状態を検査する。例えばブロックで tmp に 100 を代入しても、外側の Binding に保存した tmp が 3 なら、eval 内で加算した結果は 4 になり、ブロックの tmp は 100 のまま残る。

ブロック内で取得した現在の Binding から同じブロックの変数を更新する場合は別途検証が必要となる。

### GEN-01/04/05.YARV.W114 — 現在のブロックのローカル変数を更新する eval

引数を省略した eval、binding を直接渡す eval、ブロック冒頭で保存した binding を渡す eval では、そのブロックのローカル変数を参照できる。Ruby のソース側では現在のスコープの名前を Prism に渡す。命令側では元のブロックの変数表から格納先を求め、eval の私有変数に割り当てたスロット数を加えて WC_0 の命令を復元する。外側の example の Binding を渡した場合にはブロックの名前を追加しない。

Lean では復元後の命令とソースから生成した計算の対応、例外時の終了状態、後続の期待値を検査する。Ruby 側の構文解析と命令の復元処理自体は信頼境界に残る。Binding を別のローカル変数に代入して渡す場合は対象外。

### GEN-01/04/05.YARV.W115 — ブロック冒頭の Binding の別名

expect ブロック冒頭で作成した Binding を、続けて別のローカル変数に代入できる。各コピーの読み出し元と格納先を Prism の変数名と CRuby の WC_0 命令から照合する。eval に直接渡したスロットは個別に検査し、私有変数の格納先は元の Binding ごとに共有する。独立に binding を呼んだ場合は別の私有変数表を使う。

Lean の binding_copy_owner はコピー後の格納先がコピー前の参照元と同じ所有者を持つことを示す。各証明で bindingCopies を順に適用し、別名ごとに元のスロットと一致することを確認する。ブロック外の別名、再代入、条件分岐での参照先変更は対象外。

### GEN-01/04/05.YARV.W116 — example 内の別名を複数の expect で共有

example 内で保存した Binding とその別名について、コピー元とコピー先のスロット、代入と読み出しのノード ID を照合する。各ブロックでは親のスロットをブロックの変数表に合わせて換算し、bindingOwners で別名の参照先を確認する。私有変数は元の Binding をキーにして次のブロックに引き継ぐ。具体値の再生時には変数表をオブジェクトの同一性で区別する。中身が等しい独立の Binding は状態を共有しない。

現時点では同一スコープ内の直線的な代入を扱う。親から子への別名の代入、再代入、分岐による参照先変更は対象外。

### GEN-01/04/05.YARV.W117 — 親から子に渡した Binding の別名

example で作成した Binding やその別名を expect ブロック冒頭でローカル変数に代入できる。親からの読み出しは WC_1、子への格納は WC_0 と照合する。親のコピーを先に処理し、子の別名を経由しても元の所有者が変わらないことを Lean の bindingOwners で検査する。

eval が参照できる変数は元の Binding のスコープで決まる。子の変数に別名を保存しても、その子で定義したローカル変数は見えない。私有変数への書き込みは次の expect に引き継がれる。整数代入と別名の代入を交互に行う場合や条件付きの再代入は未対応。

### GEN-01/04/05.YARV.W118 — 整数代入と Binding の取得・コピーの混在

例外処理の前にある直線的な代入列をソース順に読み、整数代入では対応する格納命令まで進む。Binding の取得・コピーでは、その位置の命令列とスロットを照合してから整数の命令列から除く。整数計算の順序と例外処理の開始位置は、Lean で prefixStores と命令列を照合して検査する。途中でゼロ除算が起きる場合は、その後の代入も、まだ入っていない begin の ensure も実行されない。

保存先への再代入、条件付きの取得、変数に保存した文字列の eval は引き続き対象外。取得・コピー命令の抽出自体は Ruby 側の信頼境界に残る。

### GEN-01/04/05.YARV.W119 — ブロック変数に保存した eval の文字列

expect ブロック内の例外処理より前に一度だけ代入した文字列リテラルを eval の第 1 引数として使える。Ruby 側で文字列を生成する命令、バイト列、格納先を確認する。展開時には実際の読み出し命令から変数を特定する。Lean では各呼び出しで使った変数のスロットとバイト列をソース側の期待値と照合し、展開後の計算、例外、後続の期待値を検査する。同じバイト列の変数も格納先で区別する。

検証器は文字列を実行しない。解析可能な整数演算に限り、文字列の再代入、変更、補間、外側の example からの文字列の読み出しは対象外。Prism の解析と CRuby 命令からの抽出は信頼境界に残る。

### GEN-01/04/05.YARV.W120 — example から読み出す eval の文字列

example で一度だけ代入した文字列リテラルを、複数の expect ブロックから eval の第 1 引数として参照できる。Ruby 側で代入のノード ID、命令、文字列のバイト列、格納先を確認する。親の読み出し命令 WC_1 の位置は、元のブロック変数の数を加算して WC_0 の位置と区別する。Lean では初期化時のバイト列と格納先、各呼び出しで参照する位置と内容、例外後の整数状態を照合する。

再代入、文字列の変更、動的な連結や補間は対象外。Ruby 側の命令抽出と文字列解析自体については意味保存を証明していない。

### GEN-01/04/05.YARV.W121 — 連結した eval 引数と例外後の期待値

既存の W3〜W6 は文字列の生成や eval 引数と命令列の対応を検査する。ここでは RSpec の expect ブロックから例外処理後の整数の期待値までを追跡する。親・子のローカル変数への代入と eval への直接指定で、文字列リテラル同士の + と括弧を扱う。ScriptExpr.compile_correct はバイト列の連結式をスタック命令へ変換したときの結果を任意の後続命令とスタックについて証明する。CRuby の文字列命令と opt_plus の識別は Ruby 側で行い、組み込みの + を前提とする。任意のメソッド再定義や補間はこの証明の範囲外。

main の 9f9a133d では test_eval_script_addition_checks_tree_order_and_bytes と同じ例に対して gen_eval_else_ensure と gen_eval_nested_exception が各 3 か所で unknown を返した。yarv_source_bridge --spec では例外後の x = 13、y = 8 を検証できる。

### GEN-01/04/05.YARV.W122 — main との照合と文字列解析の共通化

比較元は origin/main の 9f9a133d、比較先は gen/wal-prefix の 0c3091b6。両方で tools/gen_five_pillars_audit.rb を実行した。比較先は未ビルドのため当初 unknown となり、監査ファイルが import する 21 モジュールを lake build して再実行した。両者の five_pillars_audit.json は同一で SHA-256 は f5162e07173b4e8ec885221405d3f0d1cc0c53e6be3e9f70a46316b0dff47235。全 126 定理の公理検査と 5 分野の実行検査が通った。監査対象は W71〜W93 の限定モデルで、追加した RSpec 検証経路は個別に検査する。

| 領域 | main で確認した対象と定理数 | ブランチの追加経路 | 未証明の範囲 |
|---|---|---|---|
| 独自マッチャー | W71/76/81/87、22 | yarv_class_matcher と yarv_generalization で整数フィールド、コンストラクタ、期待値を照合 | 任意の動的ディスパッチ |
| eval | W72/77/82/88、25 | yarv_ensure で例外処理後の状態を後続の期待値に接続 | 任意の外部入力によるコード生成と未実行経路の到達性 |
| 並行処理と配送 | W73/78/83/89、23 | yarv_memory、yarv_locks の観測と gen_delivery_witness の配送記録 | 無制限の実行履歴や外部ブローカーの振る舞い |
| DB | W74/79/84/90、22 | yarv_db_history と gen_wal_bounds でセーブポイント履歴、コミット前の値域を検査 | 任意の SQL、トリガー、分散障害 |
| CRuby | W75/80/85/91/92、34 | yarv_source_bridge で個別のソースと命令列を照合 | Prism、ISeq 出力、任意の C 拡張や組み込みの差し替え |

監査の 220 命令は基本 110 と trace 110 の分類および限定モデル上の対応を示す。前提に閉じた有限の VM 状態、純粋または無効な TracePoint、信頼する構文解析と ISeq 出力がある。全プログラムの無条件の判定は unknown のまま。

W122 では main の GenText.source_literal と GenText.instruction_literal を呼び出し、通常の文字列、freeze、単項マイナスのソースと命令の識別を共通化した。例外処理用の経路では変数名・深さ・バイト列を照合し、親と子の変数を使う連結にも対応する。組み込みの文字列操作を前提とし、値の変更や未解決のメソッド呼び出しは対象外。例外の前後をまたぐ計算については test/yarv_spec_bridge_test.rb の eval_script 系と script_store_rejects 系を実行する。

### GEN-01/04/05.YARV.W123 — 静的抽出と Lean 証明の対応範囲

`ruby tools/yarv_source_bridge.rb --coverage ROOT NEW_OUTPUT_DIR` は、読み込み済みの同じ Prism 構文木に main の RSpecExpectationExtractor::StaticSpecVisitor を適用する。アプリを起動せず、入力ファイルを読み直さない。expect_calls の extraction_status は既存抽出器の判定であり、証明結果は proof_scope に記録する。joint はプロジェクト全体で検証した対象、isolated は対象ファイルとその依存だけで検証した対象、unknown は対応する証明が確認できない対象を表す。証明がある場合は proof_file と theorem で参照できる。

ファイル、開始・終了バイト位置、呼び出しの SHA-256 で照合する。同じ行に同じ式が複数回登場しても別々に数える。抽出器だけが見つけた箇所は extractor_only に残し、summary.site_count に含める。未対応の読み込み、構文エラー、スキップ、曖昧な対応を証明済みとして扱わない。件数は静的に見つかった箇所の集計であり、動的に作成される期待値の網羅性は保証しない。

rails_example では 2 ファイルの 39 件を抽出した。rails_helper.rb からの外部読み込みを解決できず静的証明は 0 件だった。別途、隔離したテスト DB で --observe を実行し、7 例の 39 件を同じプロジェクトとファイルのハッシュ、行、列、呼び出しのハッシュで照合した。observedComparisons が証明する範囲は観測した値の比較に限られる。

### GEN-01/04/05.YARV.W124 — 観測した等式から整数の性質を推論する

次の二つのコマンドは信頼できるアプリの RSpec とフックを実行する。テスト専用の DB と環境を使う。出力先は毎回新しいディレクトリを指定する。

    ruby tools/yarv_source_bridge.rb --infer-observed TRUSTED_ROOT inferred
    ruby tools/yarv_source_bridge.rb --generalize-observed TRUSTED_ROOT inferred/candidates.json replayed

最初のコマンドは、既存抽出器が抽出した引数なしのアクセサに対する肯定形の整数 eq と実行時のイベントを照合する。ファイルと呼び出しのハッシュ、行、列を照合し、各イベントにソースの開始・終了位置を付ける。全件が対応した場合だけ、アクセサ名ごとに重複を除いた整数値を OpenCode Go に送る。値そのものは外部に送信されるため、機密値を含むアプリには使わない。ファイル名、変数名、ソース本文は送らない。同名のアクセサは一つの集合として扱い、レシーバや事前状態の同一性は仮定しない。

候補は整数の下限、上限、正の刻み幅を持つ等差数列である。二番目のコマンドは AI を呼ばず、現在の spec のハッシュを確認し、テストを再実行して Lean 証明を再生成する。必須の候補が欠けた場合、対象外の期待値、曖昧な対応、未実行の箇所がある場合は unknown とする。

observedComparisons は実測値と期待値の一致、sourceComparisons は候補に結び付けた等式と観測列の一致、jointCoverage は全行について候補が期待値と両端を含むことを検査する。generalizes は各等式 x = e から候補が導かれ、かつその等式を満たさない値も候補が許すことを示す。全観測値の集合より広いこと、未観測の実行で候補が成立すること、アプリの業務規則であることは示さない。project_proof と unseen_executions は unknown のまま残す。

隔離した rails_example の実測では status の 20 件から 200〜422 の整数、used の 19 件から 0 と 2 が提案された。status の上限を 421 に変更した再検証は 422 の期待値を満たさず失敗した。

### GEN-01/04/05.YARV.W125 観測したDB状態の増減

隔離したテストDBと信頼できるプロジェクトで実行する。TARGETS は --observe-db と同じ形式。どちらもRSpecを実行する。

    ruby tools/yarv_source_bridge.rb --infer-db TRUSTED_ROOT TARGETS.json OUT
    ruby tools/yarv_source_bridge.rb --generalize-db TRUSTED_ROOT TARGETS.json OUT/candidates.json REPLAY

各対象について同一example内の連続した観測をRuby側で組にし、後の期待値から前の期待値を引く。対象ごとに最低1組を要求する。OpenCode Goには値と増減量の整数集合を別々に送る。再検証ではソースのダイジェストと対象の指定を照合し、DB履歴、元の等式、増減量を同じLeanファイルで検査する。jointChanges と deltaConsequence は指定した観測番号における差を扱う。間の書き込み回数、因果関係、未観測の実行における不変条件は保証しない。

隔離したrails_exampleでは employees.leave_used の12組の差は0または2だった。上限を0にした候補は失敗した。

### GEN-01/04/05.YARV.W126 同一スナップショットの複数項目

    ruby tools/yarv_source_bridge.rb --infer-relations TRUSTED_ROOT TARGETS.json OUT
    ruby tools/yarv_source_bridge.rb --generalize-relations TRUSTED_ROOT TARGETS.json OUT/candidates.json REPLAY

W125と同じ隔離条件で実行する。異なる対象を2件以上指定する。各項目の値と増減に加え、名前順の全ペアについて和と差の整数集合をOpenCode Goに送る。項目数を n とするとペア用の推論は n(n−1) 回。再検証はAIに問い合わせない。途中の書き込みも検査し、対象行が欠ければ unknown とする。スナップショットを採取しない遅延開始などの制御イベントは除く。

Ruby側がSQLiteの同一クエリで取得した履歴をLeanの sampledStates に変換する。jointCellCoverage と cellConsequence が全サンプルへの適合を示す。conservedSum は和の上下限が等しい場合に、任意の2サンプルで一方の増分が他方の減分に等しいことを示す。採取と変換は信頼境界に含む。全実行の不変条件や未観測の中間状態には及ばない。

隔離したRailsの送金例では [8,2] → [5,5] → [4,6] の合計10が成立した。中間だけを [6,6] に変え、変更後のソースに同じ数値候補を適用するとRSpec成功後に jointCellCoverage が失敗した。

### GEN-01/04/05.YARV.W127 更新列に対する保存証明

    ruby tools/yarv_source_bridge.rb --infer-preservation TRUSTED_ROOT TARGETS.json OUT
    ruby tools/yarv_source_bridge.rb --generalize-preservation TRUSTED_ROOT TARGETS.json OUT/candidates.json REPLAY

W126と同じく、隔離したテストDBで信頼できるRSpecだけを実行する。上下限が一致する和・差が少なくとも1つ必要。単一接続、同じテーブルの同じキーの行、列への整数代入または自列と整数の加減算を扱う。バインド値は実行時の整数に限定する。更新前の記録がない場合、非対応の更新、重複するSQL区間、挿入、削除、または実測値とモデルの不一致は成功扱いしない。

Lean の replayN はペアごとに更新前後の一致と保存条件を調べる。preserveSequence と preservedN は、初期値が固定の和または差を満たせば、記録した更新モデルを任意の順序で有限回適用してもその等式が保たれることを示す。N は候補名の辞書順の添字。範囲だけの候補は引き続き観測の検査に限る。SQLの読み取りと変換を信頼し、数学的整数を使う。SQLiteのオーバーフロー、トリガー、未観測の更新、ロールバックや並行実行を含むDB全体の意味保存は未証明。

実測例では (x−3,y+3) と (4,6) への置換が合計10を保存した。(x−3,5) は (8,2) では同じ更新結果だが (9,1) では合計11になる。後者はRSpecが通っても replayN が拒否する。

### GEN-01/04/05.YARV.W128 コミットとロールバック

    ruby tools/yarv_source_bridge.rb --infer-transactions TRUSTED_ROOT TARGETS.json OUT
    ruby tools/yarv_source_bridge.rb --generalize-transactions TRUSTED_ROOT TARGETS.json OUT/candidates.json REPLAY

W127の隔離条件と更新モデルを使用する。単一接続の明示的な BEGIN と COMMIT または ROLLBACK の対を例ごとに抽出する。途中の更新は記録順に照合する。未終了、暗黙の更新、遅延開始、セーブポイントはこのモードでは unknown となる。

txReplayN が固定関係の対象ペアについて、各更新の前後、コミット後の値、ロールバックによる開始値の復元を検査する。rollbackRestores はモデルでの復元を定義から示す。preserveTransactions と txPreservedN は、初期状態が固定の和・差を満たし、各更新がW127で検証した集合に含まれる場合に、任意の有限個のトランザクションを順に処理しても等式が維持されることを示す。Rubyによる操作の抽出、SQLite自体の正しさ、クラッシュ時の永続性や並行実行の分離性は証明範囲外。

隔離したRailsの実測では (8,2) → (5,5) → (4,6) をコミットし、続く (3,7) への更新を取り消して (4,6) に戻した。SQLiteの差分テストでは初期値3通りと確定・取消の列8通りを組み合わせた。

### GEN-01/04/05.YARV.W129 名前付きセーブポイント

W128 の --infer-transactions と --generalize-transactions で、明示的な BEGIN 内の SAVEPOINT、ROLLBACK TO、RELEASE を扱える。単一接続で W127 の更新条件を満たす必要がある。暗黙開始、遅延開始、接続間の競合はこのモードでは未対応。

Lean の nestedStep は更新番号の列を保存する。同名なら最も新しい保存先を選ぶ。ROLLBACK TO は対象を残してその後の保存先を破棄し、RELEASE は対象も破棄して現在値を維持する。txReplayN は取り消される更新を含め各段階で期待した状態に一致するかを検査する。preserveNested と nestedPreservedN は compileTx が正常に生成したブロックの任意の有限列で、開始時に成り立つ固定の和または差が保たれることを示す。SQLite実装の正しさや任意のSQLへの対応は含まない。

隔離したRailsでは同名の保存先から順に (7,3) と (5,5) を復元した。別途SQLiteで同名の保存先、別名の内側の保存先、同じ対象への反復ロールバックを検査した。復元値の取り違え、破棄済みの内側の名前、解放済みの名前はLeanが拒否した。

### GEN-01/04/05.YARV.W130 遅延開始と暗黙開始

--infer-transactions と --generalize-transactions は、単一接続における BEGIN DEFERRED と外側の SAVEPOINT からの開始にも対応する。取得前の保存先を新しい順に保持し、最初の ACQUIRE で有効な保存先だけに同じ初期状態を割り当てる。暗黙開始の最も外側の RELEASE はコミットとして扱う。取得前に解放だけで終了した暗黙の区間は元の履歴で検査し、更新ブロックには数えない。更新が全くない実行は引き続き対象外。

DbHistory.isolated が生の履歴を検査し、Ruby が取得時の名前列を構成する。pinAtAcquisition はその列から各保存先に空の更新列を割り当てることを示し、txReplayN が復元先を検査する。nestedPreservedN の範囲は W129 と同じ。名前列への変換や他接続との競合はこの証明には含まれない。

隔離したRailsで遅延開始2件と暗黙開始2件の再検証に成功した。取得時の保存先を除去すると後続の ROLLBACK TO を解決できず、txReplay5 が失敗した。

### GEN-01/04/05.YARV.W131 複数接続のスナップショットと更新順序

--infer-transactions と --generalize-transactions で、同じSQLiteデータベースへのトランザクションが接続間で交錯する場合も扱う。各SQL呼び出しの実行区間自体が重なる場合は unknown となる。W127 の更新式の制限は引き続き適用する。

まず DbHistory.isolated で読み手を含む全履歴を検査する。読み手が古い値を保つ間に別接続が確定できる。Ruby は更新を含む取引を終了順に取り出し、例ごとに区切る。複数接続モードの transaction_count と rollback_count は更新を含む取引だけを数える。writer_connections の番号は例ごとに割り当てる。writer_chains の添字は取り出した取引を指す。

writerChainN が直前の確定値と次の書き手の開始値を照合する。publishPreserves と publishedN はコンパイルと照合に成功する任意の有限列で、初期値が満たす固定の和・差を最終値も満たすことを示す。履歴の抽出と並べ替えはRubyに依存する。未観測の並行スケジュールの分離性、実装自体の正しさ、障害回復は未証明。

隔離したWAL環境で、接続0は接続1のコミット後も (8,2) を読み、読み取り終了後に (5,5) を読んだ。接続0の更新 (4,6) は取り消された。書き手の順序を逆転すると個々の取引の検査は通るが chainOK は失敗した。

### GEN-01/04/05.YARV.W132 読み取り中に別接続が更新する場合

W131 の実行区間に関する制限を拡張した。--infer-transactions と --generalize-transactions で、DbHistory.checkOverlaps が確認した別接続の読み取り同士、および事前にスナップショットを取得済みの読み取りと書き込みの重なりを扱う。記録された区間と件数が対応し、状態を変更する区間が互いに重ならないことを要求する。checkedWriteOrder と writesDisjoint が各例で記録された変更区間の順序を検査する。時計と区間の取得およびLeanへの変換はRubyを信頼する。書き込み同士の重なりや未観測のスケジュールの正しさは未証明。

SQLite WAL の2接続で読み取り中に別スレッドが BEGIN IMMEDIATE、UPDATE、COMMIT を実行した。読み手は取引を閉じるまで元の値を保持した。変更区間を重ねた負例はLeanが拒否した。

### GEN-01/04/05.YARV.W133 別接続の操作と古い読み取り状態

DbHistory.stepStability は成功した1操作が他接続のセッションを変えず、バージョンを減らさないことを示す。foreignStability はこれを読取接続以外による任意の有限操作列に拡張する。staleUpgradeRejected は読み取り開始時と一致していたバージョンが進んだ場合に元の値が見え続け、書き込みへの昇格が失敗することを示す。staleRemainsRejected は別接続の操作だけでは古いセッションが再び書き込み可能にならないことを示す。読取接続自身がトランザクションを閉じた後は対象外。

ruby -Itest test/yarv_wal_stale_reader_test.rb はSQLite WALの2接続で SQLITE_BUSY_SNAPSHOT (517) を確認し、取り消してから読み直した更新の確定と取消を検査する。観測した2値を使ってLeanでも古い状態からの書き込みを拒否する。SQLite内部や全SQLの意味保存は証明していない。

### GEN-01/04/05.YARV.W134 動的整数配列の生成と参照

通常の tools/yarv_source_bridge.rb の式入力で、整数引数から構成する空でない配列の length、size、単一の整数添字を扱う。例は [x,y+1,x*y][i]。Prismの式と実際の命令を別々に取り込み、newarray の要素数と opt_length、opt_size、opt_aref の呼出情報を照合する。要素数を固定しない。静的な duparray、splat、独自メソッド、ブロック、非整数の要素、動的な除数は範囲外。

rawArrayReturns は数学的整数のYARVモデルでの結果を示す。添字の場合は nativeArrayReturns が実行環境の C long 幅を使い、配列外の nil と変換範囲外の RangeError を区別する。Windows の CRuby 3.4.13 では 2147483647 は配列外で nil、2147483648 は RangeError だった。変換幅の取得とPrism、実命令の取り込みは信頼境界にある。メソッド再定義やCRubyコンパイラ全体の正しさは証明していない。

### GEN-01/04/05.YARV.W135 定数配列、空配列、真偽値と nil

W134 の配列式に duparray、newarray 0、putnil を追加した。整数引数から生成する真偽値、真偽値リテラル、nil も要素にできる。整数以外の要素を含むときの scope は scalar_array_expression。添字は整数式に限る。

compileArrayItems は元の要素がすべてリテラルで空でないとき定数配列を選ぶ。literalItemsEval がその値と各要素の評価の一致を示す。実際の duparray のオペランドは別に取り込み、decodedBlock と emittedMatches で照合する。レシーバーの生成直後に length、size または添字参照を行う範囲で配列を値として扱う。複製した配列の同一性、変更、別名参照、ネスト、splat は証明していない。定数の順序だけを入れ替える負例は decodedBlock が拒否した。

### GEN-01/04/05.YARV.W136 入れ子の配列式

YARV の式入力で [[1, -2], [x, nil], []][i] や [x, [y, [i + 1, true]]].size を扱う。scope は nested_array_expression。Prismの配列を再帰的に変換し、各階層で定数配列と動的配列を判別する。生の duparray に入れ子の配列を直接埋め込んだ不正な入力は引き続き拒否する。

Lean の itemPushes と elementsPushes は、評価が成功する任意の有限な配列式について、コンパイル後の直線命令列が元のスタックを保持して同じ値を積み、ローカル変数への代入を含まないことを相互帰納法で示す。AtPC.nestedArray はこの性質を実際の命令列の接頭部に適用する。CRuby の命令取得とPrismによる構文解析は信頼境界に残る。対象は外側の長さまたは添字1回の値で、連続する添字アクセス、別名参照、破壊的変更、splat は対象外。

CRuby とLeanで添字 −4 から 3 までの8例を照合した。内側の newarray の個数や duparray の順序を変えると decodedBlock が成立しない。

### GEN-01/04/05.YARV.W137 — 配列を使う独自マッチャー

整数引数の `match` と `match_when_negated` で、対応する配列式の
`[]`、`length`、`size` を検査する。例えば
`match { |actual| [actual < limit, actual == limit][0] }` に対し
候補 `actual < limit` を全整数入力について検査できる。
`decodeArrayClosure` は外側と内側のスロット範囲を別々に検査し、
`matchArrayTruth` は整数環境でモデルの実行結果と式の真偽を結ぶ。
配列外の nil は偽、C long の範囲を超える添字は RangeError であり、
後者を否定期待の成功として扱わない。対象は抽出されたブロックであり、
RSpec の登録・ディスパッチや CRuby コンパイラ全体の正しさは含まない。

### GEN-01/04/05.YARV.W138 — 配列添字の例外期待

整数入力が確定した配列マッチャーでは、外側の raise_error(RangeError) を検査する。Lean の case 定理は式の結果が none であり、かつモデルが RangeError を送出することを要求する。組み込み例外定数の再定義は対象外。例外を含む配列マッチャーの一般化候補は引き続き unknown とする。

### GEN-01/04/05.YARV.W139 — 例外を含む配列マッチャーの一般化

W138 の制限のうち、整数添字の配列候補に対応した。例えば候補
`[actual < limit, actual == limit, actual > limit][index + 0]`
を独立に構文解析し、全整数入力に対して真偽と例外の一致を検査する。
通常の範囲外は nil（偽）、C long の範囲外は RangeError とする。
`exceptionConsequence` は候補が値を返さない場合に、証明済みの Law と
`nativeArrayReturns` からモデルでの例外名を導く。比較はマッチャーの真偽であり、
真とみなされるオブジェクト同士の値の同一性は要求しない。
未対応の候補構文や Lean が証明できない同値性は unknown となる。

### GEN-01/04/05.YARV.W140 — 添字を使うマッチャーの候補推測

`--infer` は各マッチャーの変数を x0, x1, … に置き換え、整数の観測例と命令列を
OpenCode Go に渡す。配列の要素数 n、要素の順序、負の添字、nil と RangeError の区別、
実行環境の C long の範囲も伝える。数値や真偽値は匿名化されない。
返された式は制限した構文で解析し、変数名を復元してから Lean で再検査する。

2 個のマッチャーを並列に推測した試行で、余分な角括弧を持つ候補
`[[entry == 0, entry > 2]][position]` は unknown になった。
position = -1, entry = 1 では配列自体が真と判定され、本来の偽と異なる。
再試行で得た `[entry == 0, entry > 2][position]` ともう一方の候補は
verifiedLaws で同時に検証し、generalizes で 4 件の期待値を導出した。
モデルの応答は毎回同じとは限らない。候補を保存して再検査するには
`candidates.json` を `--generalize` に渡す。

### GEN-01/04/05.YARV.W141 — 整数範囲で選ぶ eval 文字列

整数範囲リテラルの include? と member? を、整数引数に限り範囲の上下限で判定する。
終端を含む .. と含まない ... を区別する。配列や文字列のメンバー判定、
ブロック付き呼び出し、浮動小数点の引数はこの変換では扱わない。

組み込みの演算を仮定したモデルでは、未実行の候補も静的にコンパイルして
selectedEval と selectedEvalReplay で分岐と本体の結果を結び付けられる。
実際の命令列がない候補の instruction_comparison は unobserved のまま残す。
メソッド定義を生成する eval で分岐条件のメソッド差し替えを検出すると、
guard_execution は changed_dispatch を理由に unknown になる。整数式だけを
返す eval にはこの欄がないため、命令列の一致だけから呼び出し先の一致は主張しない。
任意の Binding、実行時にしか得られないコード、プログラム全体の正しさは対象外。

### GEN-01/04/05.YARV.W142 — 整数式の eval と実行時の分岐を照合する

W141 で guard_execution が付かなかった整数式は、監査結果の
runtime.events[].eval_selection で照合する。ファイルと呼び出し位置、
候補のバイト列、実行された命令列、メソッドの命令列、分岐入力を照合し、
selectedEval と selectedEvalReplay のモデル証明が成立した場合に限り、
既存の分岐照合が認めた実行を observed とする。これは個別実行の記録である。

例えば Range#member? を cover? に差し替えると、同じ整数入力で同じ値が
返っても、その実行は changed_dispatch により unknown となる。
eval_scope は式単体の証明、candidate_binding は生成メソッドの照合であり、
いずれの判定も変更しない。未実行の候補には実行記録を補わない。

### GEN-01/04/05.YARV.W143 — 読み取りと書き込みの間でロックする場合

Thread.new 内で共有整数を一時変数に保存し、同じ共有変数へ整数定数を
加減して書き戻す形を抽出する。各スレッドの保存値は同時に一つまで追跡し、
ネストした synchronize をまたぐ場合も変数の定義位置を照合する。
Thread.pass は切り替えを保証しない。有限モデルでは各命令の間で既に
切り替えを許しているため、pass 自体は共有状態を変更しない。

初期値 5 に二つのスレッドが 4 ずつ加える例で、読み取り後にだけロックすると
両者が 5 を読み、最終値 9 が到達可能になる。ロック内で読み取れば最終値は 13。
逆順に二つのロックを取る例では循環待ちが到達可能になる。
テストでは隔離した CRuby の TracePoint で両スレッドを pass で待ち合わせ、
更新消失と CRuby 自身のデッドロック診断を確認する。時間切れは失敗とする。
reachableWitness と noFirstAdvance はモデル内の到達性と循環待ちの証明であり、
Ruby の全実行との対応は unknown とする。

### GEN-01/04/05.YARV.W144 — 複数の共有整数を読み取ってから書き戻す

同じスレッドで複数の共有変数を一時変数に保存できる。各読み取りについて
値、変数名、読み取り時のバージョンを保持する。read、inc、write の第3要素が
保存先番号で、省略時は 0、明示する場合は 1〜255 とする。
使い終えた番号は次の読み取りで再利用できる。抽出時に同時に必要な保存先が
256 個を超えた場合や、読み取り元と異なる共有変数に書き戻す場合は対象外となる。

例えば u = x; v = count; x = u - 2; count = v + 4 では x への書き込み後も
count の読み取り時点を保持する。TraceWitness.otherRegister は、別スレッド
または別の保存先への更新がこの記録を変えないことを示す。reachableWitness は
命令と保存先を含む具体的な反例の到達性を検査する。Ruby 側の再生では
バージョン番号の代わりに、読み取り以降の書き込み履歴で古い値を検出する。
任意の Ruby プログラムと有限モデルの対応は引き続き unknown とする。

### GEN-01/04/05.YARV.W145 — Mutex 所有中のスレッド終了待ち

先に作成したワーカーに対する、戻り値を使わない引数なしの join と value を
終了待ちとして抽出する。有限モデルの ["join", j] はワーカー j に未実行命令が
残っている間は進めない。TraceWitness.joinRequiresExit はこの必要条件を証明する。
Mutex と終了待ちの循環は reachableWitness で到達性を、noFirstAdvance で
各参加者が待ち先より先には進めないことによる矛盾を検査する。

反例の再生では、対象のプログラム終了を命令列から確認してからキューを閉じ、
実スレッドの終了を待つ。循環待ちの確認では join(0) と try_lock を使用する。
別プロセスでの CRuby 実験では、Mutex を保持する側がその Mutex を必要とする側を
join するとデッドロックし、ロックの取得前に待つと完了した。
タイムアウト付き join、スレッド例外の伝播、value の戻り値、任意のハンドルの
動的解決は扱わない。実際の Ruby とモデル全体の対応は unknown のままとする。

### GEN-01/04/05.YARV.W146 — 有限時間のスレッド終了待ち

ワーカー内で戻り値を使わない join(秒数) を join_poll として抽出する。
対象は絶対値が 2,147,483,647 以下の整数・浮動小数点リテラルである。
join(nil) と引数なしの join は終了を待ち続ける。外側のスレッドで全ワーカーの
完了を確認する箇所には、有限時間の待ちを使えない。

実時間を捨象し、終了待ちから戻る時点を一つの遷移とする。対象が未終了なら
タイムアウト、終了済みなら終了確認となる。TraceWitness.pollPreservesTarget は
呼び出し側だけが進み、対象の残りの命令列が変わらないことを示す。
反例の再生では join_polls に両者の区別を記録する。未終了時には実際の待ち時間を
再現せず join(0) で確認する。実時間の期限や公平性、戻り値で分岐するコードの
性質は証明しない。有限待ちを含む反例は実時間の制約下で実現できるとは限らない。

### GEN-01/04/05.YARV.W147 — join の結果による更新の分岐

ワーカー内の if と unless で、先に生成したスレッドの join(数値リテラル) を
直接条件にできる。待ち先の命令が尽きていれば真、残っていればタイムアウトで
偽となる。各分岐の保存値の対応は合流時に一致する必要がある。共有変数の
更新量が分岐間で異なるときは、その変数の最終値を明記した RSpec 期待を要求する。
実時間を捨象する範囲と数値の制限は W146 と同じ。

TraceWitness.branchOnExit は、対象の残り命令列を保ったまま呼び出し側の
実行位置が正しい分岐に移ることを示す。共有メモリだけを最終条件とする
反例では reachableWitness が全スレッドの命令消化、ロック解放、古い値に
よる書き込みがないこと、および期待値との不一致を検査する。実行途中で
既に値が違っていても、その時点では最終値の反例として受理しない。

初期値 5、先行スレッドの加算量 4、待ち先終了時の加算量 2、タイムアウト時の
加算量 1 の例では、モデルで 11 と 10 の双方に到達する。別プロセスの CRuby では
待ち先がロックを取る前に待ち合わせ、タイムアウト側の 10 を確認した。

### GEN-01/04/05.YARV.W148 — 終了待ちの結果をローカル変数に保存する

ワーカー内で finished = left.join(0) のように保存し、後の if / unless で
変数を直接参照できる。保持する情報は終了確認（真）かタイムアウト（偽）かである。
後から left.join が完了しても、保存した偽は真に変わらない。保存先はスレッドと
字句スコープで区別し、分岐の片側だけで初期化される変数は未対応とする。

TraceWitness.savePollResult は保存時点での終了判定と他の保存先の不変性を、
awaitPreservesSaved は無期限の終了待ちによる保存値の不変性を、
branchUsesSaved は保存値に基づく分岐先を証明する。反例の再生時には実行順から
各保存時点の結果を復元し、Ruby のスレッドで照合する。
W146 の時間に関する制約は維持する。Thread オブジェクトそのものの同一性、
保存した値への任意のメソッド呼び出し、例外の伝播は証明範囲に含まない。

### GEN-01/04/05.YARV.W149 — join が返したスレッドを再び待つ

W148 の保存値を拡張し、未初期化、タイムアウトの nil、正常終了した
スレッドの識別子を区別する。例えば t = left.join(0) の後で t&.join や
if t; t.value; end を実行できる。戻り値を使わない引数なしの呼び出しを対象とする。
無期限の代入 t = left.join と t = left.join(nil) は終了待ちの後に結果を保存する。
モデルではこの保存を別の命令として扱う。再生時の saved_joins に実際の待ち先を記録する。

TraceWitness.savePollResult は保存した識別子と真偽を結び付け、
joinSavedResult は対象が終了済みなら再度待ち合わせできることを示す。
nilJoinRejected は nil を受信側とする直接呼び出しに成功遷移がないことを示す。
この場合 CRuby では NoMethodError が発生し、モデルの探索は unknown となる。
例外の伝播、value の戻り値を利用する計算、未終了スレッドを含む任意の参照、
プログラム全体の対応は未証明である。

### GEN-01/04/05.YARV.W150 — 実行中のスレッドへの参照と循環待ち

先に作成したワーカーをローカル変数に代入し、その参照を別のローカル変数に
コピーできる。例えば t = left; ref = t; t = left.join(0) で t が nil になっても
ref は left を指す。ref.join や戻り値を使わない ref.value では、対象の終了まで
呼び出し側を待たせる。コピー先からの終了待ちも Mutex との循環の検査対象になる。

TraceWitness.copiedHandle は代入先と他の保存先の値を、pendingHandleBlocks は
対象が未終了なら待ち合わせが完了しないことを証明する。反例の再生は命令列から
参照の代入と上書きを復元して待ち先を照合する。待ち先の終了前にそのスレッドを
強制終了することはない。共有コンテナ経由の参照、任意の動的呼び出し、スレッドからの
例外伝播は対象外である。全 Ruby 実行と有限モデルの対応は unknown のままとする。

### GEN-01/04/05.YARV.W151 — ワーカーの未処理例外と終了待ち

引数なしの raise / fail、文字列リテラル、または組み込みの RuntimeError、
ArgumentError、TypeError、RangeError、ZeroDivisionError、IndexError、KeyError
と任意のリテラルメッセージを扱う。例外クラスの再定義は想定しない。
ワーカーは失敗時に残りの命令を破棄し、自分が所有している Mutex を解放する。
失敗したワーカーを直接 join / value で待つワーカーも同じクラスの例外で終了する。
全ワーカーの終了時に未処理例外がある経路は worker_exception として報告する。

failureUnlocks は所有者に応じた解放を、joinPropagates は例外の伝播を表す。
reachableWitness は全ワーカーの終了、ロック解放、最終メモリ、例外クラスを照合する。
これは有限モデル上で失敗経路が到達可能という証明であり、仕様の成功を意味しない。
制御した Ruby スレッドによる再生では join による再送出を検査する。
実時間、例外メッセージやバックトレース、親側の rescue / ensure は証明しない。
例外と DB 操作やジョブ配送との組み合わせは
未対応。例外終了時のロック解放は一遷移にまとめており、個別の解放の間に生じる
割り込みや CRuby の全実行との対応は unknown とする。

### GEN-01/04/05.YARV.W152 — コピーしたスレッド参照からの例外伝播

ワーカー内で保存・コピーした参照から終了を待つ場合にも、参照先の未処理例外が
待機側に伝播する。コピー元の変数を上書きしても、コピー先の参照は変わらない。
joinSavedResult は正常終了と例外終了の両方の遷移を記述し、joinSavedPropagates は
失敗した参照先の例外クラスが待機側に伝わることを示す。

### GEN-01/04/05.YARV.W153 — タイムアウト付き join と未処理例外

判定時点で相手が生きていれば timeout となり、その後の例外は遡って伝播しない。
正常終了済みなら exited、例外終了済みなら raised として実スレッドの再生結果に
記録する。raised の場合は戻り値を保存せず、条件分岐のどちらの本体も実行しない。
待機側は同じクラスの例外で終了し、所有していた Mutex を解放する。

TraceWitness.pollPreservesTarget、branchOnExit、savePollResult は、例外終了時の
failWorker への遷移と、それ以外の通常の遷移を区別する。証明範囲は有限の命令列と
指定された実行順に限る。再生は生存中の相手に join(0) を使い、終了済みの相手は
終了を同期してから例外を確認する。実時間の経過や指定秒数内の終了は証明しない。

### GEN-01/04/05.YARV.W154 — ワーカー内の rescue・else・ensure

例外経路が実行順に依存しない領域では、ネストした begin、組み込み例外の
raise / fail、引数なしの再送出、複数の rescue 節と例外クラス、else、ensure を
扱う。最初に一致する節を選び、正常時だけ else を実行する。ensure の例外は
保留中の例外に優先する。共有整数の加減算は読み出し・加算・書き込みに分け、
Mutex#synchronize は例外が外側の rescue に届く前に解放命令を発行する。

thread_handlers.lean の firstMatch、normalElse、ensureOverrides、unmatchedRethrows
は抽象的な命令列と例外に対する性質を示す。クラスの照合関数はパラメータであり、
Ruby の定数解決や Prism からの変換全体は未証明。テストでは抽出した更新順と
再送出クラスを具体的な Lean モデルと照合し、順序を改変した記録が拒否されることも確認する。
動的な例外式、例外変数への束縛、retry、親側での捕捉は未対応。
同じ Mutex を入れ子の synchronize で再取得すると ThreadError が発生するため、
この場合の抽出は拒否する。組み込みメソッドの再定義、非同期例外、
実行環境からの割り込みはモデル化していない。

### GEN-01/04/05.YARV.W155 — 保護領域内でのスレッド終了待ち

ワーカーの begin 本体の直下に、先に作ったスレッドを直接待つ join または
value が一つある場合を扱う。戻り値は使わず、join の引数は省略・nil・対応する
数値リテラルに限る。待機前の処理は一度だけ実行する。正常終了とタイムアウトは
通常経路へ進み、失敗時は例外クラス別の命令列へ移る。各経路には対応する
rescue・else・ensure と必要な再送出を含める。待機側が例外を捕捉しても、
失敗した元のワーカーの記録は残る。

TraceWitness.guardedPending は実行中の相手への待機とタイムアウトを区別し、
guardedDispatch は例外終了時に指定された分岐先へ進むことを示す。
Lean では分岐表を入力とする。Ruby の各節から分岐表を生成する処理の意味保存は
未証明。実時間の上限、保護領域内での別名を使った待機は対象外。

### GEN-01/04/05.YARV.W156 — 同じ保護領域内の複数回の待機

begin 本体の直下にある複数の join・value を順に扱う。同じ相手への再待機と、
異なる相手への待機を組み合わせられる。タイムアウト後の待機ではその時点の
終了状態を再評価する。最初に例外が発生した待機で残りの本体を飛ばし、
その例外クラスに対応する処理に移る。正常終了時だけ else を通り、
どの終了経路でも ensure の命令列を一度だけ実行する。

例外処理の命令列は例外クラスごとに一つ生成し、各待機位置からの相対距離を
分岐表に記録する。TraceWitness.guardedSkipsRemainder は、分岐表の距離が
飛ばす命令列の長さと一致するとき、残りの命令列が指定した処理から始まる
ことを証明する。抽出器が任意の Ruby ソースから正しい距離と処理を生成する
ことは未証明。保護領域内で待機の戻り値を使う式は対象外。

### GEN-01/04/05.YARV.W157 — rescue・else・ensure の中での待機

各節の直下で複数回の join・value を扱う。rescue・else 内の待機で起きた例外は
同じ段の rescue で捕捉せず、残りの節本体を飛ばして ensure へ進む。ensure が
正常に終われば保留中の例外が残り、そこで新たに例外が発生すれば置き換わる。
タイムアウトは例外を置き換えない。各待機先で起こり得る例外クラスは、先に
作られたワーカーの明示的な送出と待機経由の伝播から求める。参照先が保存された
変数の場合は、それ以前の全ワーカーを候補とする。

ThreadHandlers.rescueNewFaultBypassesSiblings、rescueNewFaultSurvivesEnsuring、
rescueNewFaultThenEnsureOverrides は抽象的な処理結果と例外の優先順位を示す。
検証済みの実行記録は個々の命令列の到達可能性を示す。例外候補の計算や
ソースから命令列への変換全体は未証明。例外オブジェクトの同一性や cause は対象外。

### GEN-01/04/05.YARV.W158 — 入れ子の例外処理と同期ブロック内での待機

保護領域内の begin と Mutex#synchronize を再帰的に処理し、内側の join・value
から伝わった例外を外側の節に渡す。同期ブロックが内側の begin を囲む場合、
内側の ensure はロックを所有した状態で実行する。同期ブロックを出るときに
ロックを解放するので、外側の rescue で同じ Mutex を再取得できる。
内側で例外を捕捉し正常に戻ると、外側の引数なしの raise は元の例外を再送出する。

ThreadHandlers.nestedInnerCleanupUnlockBeforeOuterRescue は、内側の抽象的な
処理が例外を残した場合に、当該処理の命令列、解放命令、外側のハンドラーの
命令列がこの順に並ぶことを示す。実際の所有状態と命令の実行順は個別の
CRuby 実行と Lean の到達可能性検査でも照合する。ネストの深さは最大 32 で、
分岐の追加時には実行記録の検証上限である 1024 命令を確認する。
Ruby 全体での意味保存や任意のスケジュールでの終了は証明しない。

### GEN-01/04/05.YARV.W159 — 配列の empty? と独自マッチャー

CRuby の opt_empty_p を命令として取り込み、組み込み配列・文字列の空判定を
Lean で実行する。配列式の証明では呼び出し先 empty?、フラグ 16、引数 0 を
検査する。AtPC.arrayEmpty と生成する rawArrayReturns により、対応する配列式で
実際の命令列の復号結果と、全整数入力での戻り値を照合する。
独自マッチャーでは empty? を真偽値として推測器に渡す。生成される verified は
候補の述語が全入力でマッチャーと一致することを示す。外側の要素数が固定の
配列リテラルを対象とし、任意のオブジェクトの empty? や再定義は対象外。

### GEN-01/04/05.YARV.W160 — 単項符号を含む eval の選択条件

整数上の単項 + と - を条件の候補抽出と Lean の EvalOperand.run で扱う。
比較の両辺を命令列から復号するときは opt_send_without_block のメソッド名、
フラグ、引数数と構文木のノード ID を検査する。候補を選ぶ条件を未実行の
分岐も含めて扱う。任意のメソッド呼び出しや動的に構築する文字列の完全な
解析は行わない。整数演算には組み込みの意味を仮定する。

### GEN-01/04/05.YARV.W161 — WAL トランザクションの範囲条件

更新条件に `["a","between",[4,10]]` と `["a","not between",[4,10]]` を指定できる。
SQLite では両端を含む範囲とその否定を束縛パラメータで評価し、Ruby の判定と
Lean の二つの不等式を照合する。端点は符号付き 64 ビット整数で、逆順は拒否する。
範囲外の条件から単一の上下限を仮定しない。境界を保つことの証明は指定した
更新計画と不変条件に限り、任意の SQL や他の DB の分離レベルには適用しない。

### GEN-01/04/05.YARV.W162 — 配列の include? とマッチャーの一般化

配列リテラルに対する include? を対象に、CRuby が生成する次の三形式を区別する。

* opt_newarray_send は検索値を含むスタック上の値の個数を持つ。実行中の
  CRuby で同じ呼び出しをコンパイルし、メソッド番号 6 の対応を確認する。
* opt_duparray_send は定数配列、メソッド名、引数数を照合する。
* opt_send_without_block は引数を作る命令を逆にたどり、直接配列を作る
  命令がレシーバーを供給する直線的なコードに限る。

AtPC.arrayOperands は要素と検索値の評価順を、AtPC.arrayInclude、
AtPC.literalInclude、AtPC.arrayMember は各命令の実行結果を扱う。
生成される rawArrayReturns は復号結果、要素の評価、戻り値を照合する。
独自マッチャーでは AI が推測した比較式を verified で全整数入力について検査する。
例として [lo,hi].include?(actual) に対し、lo == actual だけでは未観測の
actual == hi かつ lo != hi の場合に失敗する。

組み込みの値と等価比較を前提とする。独自の ==、任意の Enumerable、
実行時に組み替えられるレシーバーや別の VM での命令番号の対応は未証明。
候補式が正しくても既存の証明手続きで解けない場合は unknown とする。

### GEN-01/04/05.YARV.W163 — 配列内の条件をまとめる独自マッチャー

配列リテラルに対する引数・ブロックなしの `any?`、`all?`、`none?`、`one?` を扱う。
Ruby の真偽判定では nil と false だけが偽で、0 と空配列は真になる。
空配列では all? と none? が成立する。Lean の AtPC.arrayTest は配列が
スタック先頭にある場合の命令の実行を示す。生成証明ではメソッド名、
呼び出しフラグ、引数の数を元の命令列と照合する。

例えば `[lo <= actual, actual <= hi].all?` から推測した上下限の論理積を
全整数入力で照合する。区間 [4,8] で 4 と 9 だけを試すと上限だけでも
同じ結果になるが、3 を渡すと異なる。ブロックやパターン引数、任意の
Enumerable、組み込みメソッドの再定義はこの証明の対象外。

### GEN-01/04/05.YARV.W164 — 外側の整数を参照する比較ブロック

配列リテラル上の `any?`、`all?`、`none?`、`one?` で、単一のブロック引数を
左辺、外側の整数変数を右辺とする `<`、`<=`、`>`、`>=`、`==` を扱う。
例えば `[lo,hi].all? { |v| v < actual }` の条件は
`lo < actual && hi < actual` となる。配列の長さや変数名は固定しない。

Ruby 側でブロックの引数、例外ハンドラの不在、命令列を確認する。
Lean の decodeComparison は正規化したローカル変数の深さとスロット、
比較命令とメソッド名、呼び出しフラグ、引数の数、leave を照合する。
AtPC.arrayCompare と生成する rawArrayReturns は、各比較が値を返すことを
示した上で配列判定の結果を証明する。汎用の send や CRuby 自体の
コンパイラの正しさは証明していない。

### GEN-01/04/05.YARV.W165 — 比較ブロックの短絡評価

配列の構築後、ArrayTest.scan が左から比較し、確定した時点で停止する。
one? は最初の真の後、残りの要素について none? を実行する。
比較が未定義なら失敗した呼び出しも数え、結果を none とする。

- scan_agrees は全比較が定義された場合に、全要素の判定と結果が一致することを示す。
- scan_bound は呼び出し回数が配列長以下であることを示す。
- scan_stopped は末尾まで進まずに停止した場合、要素を追加しても結果と回数が変わらないことを示す。

CRuby と Lean の比較では、長さ 0〜4 の 0 と 1 の全列と、各列に nil を
追加した列を使う。4 種の判定で計 248 ケースの結果と回数を照合する。
nil に到達した場合は失敗の有無のみを比較し、例外のクラスやメッセージは
証明しない。混合型の配列を整数比較の一般化対象に加えるものではない。

### GEN-01/04/05.YARV.W166 — 比較ブロックの整数リテラル

比較の右辺には外側の整数変数に加えて整数リテラルを使える。
例えば `[actual,other].all? { |v| v > 0 }` の一般化候補は
`other > 0 && actual > 0` となる。実行例で other が常に 8 でも、
全整数に一般化するには other の条件が必要になる。

ArrayBound は環境から読み出す変数と整数定数を区別する。CRuby の
`putobject_INT2FIX_0_`、`putobject_INT2FIX_1_`、整数の `putobject`
を証明書に記録し、decodedBlock と emittedMatches で構文上の値と照合する。
対象は静的な整数リテラルで、任意のメソッド呼び出しや浮動小数点数を
整数として扱わない。

### GEN-01/04/05.YARV.W167 — 比較ブロック内の整数算術

両辺で整数の加算・減算・乗算を入れ子にできる。左辺は配列の要素を参照し、
右辺には整数リテラルと外側の整数変数を使う。例えば
`[actual,other].all? { |v| (v+1)*2 > other-3 }` を扱える。
除算、剰余、べき乗、任意のメソッド呼び出しはこの経路では未対応。

Prism の構文木と CRuby の命令列から独立に式を復元する。decodeOperand は
スタックから右辺、左辺の順に値を取り出し、命令名とメソッド名の組を確認する。
比較の直前に式がちょうど二つなければ復元に失敗する。
ArrayBound.decode_compile は、有効な変数を参照する任意の式を Lean 内の
ArrayBound.compile で命令列に変換して再度読み取ると、元のスタックの上に
その式が復元されることを示す。実際の CRuby 出力との一致は入力ごとに
decodedBlock と emittedMatches で確認する。

### GEN-04/05.W206 — 配送モデルの全終了状態と副作用回数

配送成功の実行例が得られたとき、`delivery_witness.all_deliveries` に
個別の実行列を使わない検査結果を記録する。Lean の `deliveryClosure` は
各状態から有効なワーカー選択と結果を全てたどり、途中の各ジョブの
副作用が 1 回以下であることを確かめる。進める命令がない状態では
全命令の消化、配送確認、各ジョブの副作用 1 回、失敗・未確定処理の
不在を要求する。処理待ちのまま止まる状態も検査対象になる。

`deliveryExists` は完了する実行列の存在、`deliveryBound` は全実行列の
長さの上限、`noDuplicateEffect` は途中の副作用回数の上限、
`deliveryOnce` は全終了状態の配送完了を示す。有限の命令列とモデルで
指定した結果の選択肢が対象である。FIFO や自動再試行は展開後の命令列に
対する保証となる。任意の時刻に実行を中断した状態や、モデルにない
プロセス停止、実環境のスケジューラがジョブを実行することは保証しない。
反例がある場合や全探索を検証できなかった場合は proved としない。

### GEN-04/05.W205 — 直接の DB 操作と配送が混在する場合の残高保存

通常の `threads` 入力でジョブと `invariants` を指定すると、
配送証明に変換できるモデルについて `delivery_witness.transaction_balance`
を出力する。Lean の `everyNext` は各ワーカーと結果の全組み合わせを
`Delivery.step` で評価する。`allDeliveryStates` は初期状態と到達する
全状態の確定残高を検査する。探索の深さは命令数の合計で、上限で
実行可能な遷移が残れば検査は失敗する。

`transactionClosure` と `Delivery.deliveryRunSafe` から得る
`transactionBalance` は、途中で終わる実行列を含む全ての有効な
`Delivery.run` に適用できる。振替中の未確定残高は対象外である。
違反例の再現と全実行列の保証は別々に報告する。違反例が証明されても
残高保存の保証は unknown のままとする。探索が大きく Lean が時間内に
終了しない場合も unknown である。配送完了、SQL エンジン自体の正しさ、
実環境での全スケジュールの再現はこの定理の範囲外である。

### GEN-04/05.W204 — 配送状態の遷移と残高保存

`Delivery.jobStep` は配送命令を一つ実行したとき、指定項目の合計と
更新量の表が変わらないことを示す。前提は、プログラムが配送命令だけで
構成され、各ジョブの対象項目への加算量が合計ゼロになることである。
`Delivery.jobRunBalance` はこの性質を任意の有限な実行列に拡張する。
各ステップが成立する限り、ワーカーの選択順や許可された結果の選択に
依存せず、未完了の実行列にも成り立つ。

FIFO と自動再試行では、入力から生成した初期状態に対して前提を
Lean で検査し、各条件の定理名を `posting_balance.run_theorems` に記録する。
対象は enqueue、recover、publish、attempt、once で、SQL 命令を含む
プログラムは対象外となる。この保証は配送完了や実際の並行 Ruby 実装と
Lean モデルの意味の一致までは示さない。

### GEN-04/05.W203 — 任意の順序での残高保存

`auto_retry` と FIFO の入力で `invariants` が指定されている場合、
`delivery_witness.posting_balance` は個々のジョブの加算量を検査する。
初期値の合計が指定値と一致し、各ジョブが対象項目に加える量の合計が
ゼロなら、Lean の `Delivery.postingBalance` と各条件に対応する
`arbitraryPostingBalance0` などが任意の有限な更新列の全接頭辞について
合計の保存を示す。対象項目の重複は入力のとおり数え、対象外の値は
変化してもよい。ジョブの省略、順序の入れ替え、同じ更新の反復も含む。

実行前に例外が起きたジョブの加算量も検査する。合計を変えるジョブが
あれば `posting_balance.status` は unknown となり、該当するジョブ名と
条件の添字を示す。その更新が実際に起こるかは別途、実行列で検査する。
この定理は整数ベクトルの加算を原子的な一操作として扱う。
各項目の非負性、配送完了、重複実行の防止、任意の Ruby 処理がこの
加算モデルに従うことは保証しない。

### GEN-04/05.W202 — 自動再試行の全中間状態の照合

自動再試行の `delivery_witness.sqlite.db_prefixes` には初期状態と各命令の
確定後の値を、入力の DB キー順に記録する。子プロセスは各命令後に
別の読み取り接続を開き、再起動前にも観測結果を書き出す。
Ruby の探索結果と全行が一致しなければ再現結果は unknown になる。
生成する `retryDatabases` は同じ全行を Lean の実行結果と照合する。
合計が同じでも途中の項目別残高を変更すると照合に失敗する。

不変条件の違反時は `retryViolation` が最終状態の違反を示す。
違反前の命令列がある場合はその範囲を `retryBalances` が検査する。
初期状態に違反がある場合は初期値だけを照合する。停止時に未処理の
再試行が残る場合はジョブ名、ID、クラス、引数、実行回数を照合し、
実行済みの再配送については順序と通算実行番号を確認する。
範囲は選択した有限の命令列で、他の並行実行への一般化は含まない。

### GEN-04/05.W201 — 複数ファイルにまたがる再試行と残高の検査

`auto_retry` でも FIFO と共通の `db_partitions` と `invariants` を使える。
各項目は一つのファイルにだけ配置する。SQLite は主 DB と接続先の
ファイルを同じ接続で更新する。各ファイルは DELETE ジャーナルと
同期設定 FULL を使用する。独立した読み取り接続で各ファイルの値を照合する。

```json
{"jobs":["move"],"max_retries":1,"restart_after_retry":true,
 "auto_retry":{"move":["raise_after","ok"]},
 "db":{"x":10,"y":4,"z":1},"db_partitions":[["z"],["x"],["y"]],
 "job_deltas":{"move":{"x":-5,"y":3,"z":2}},"invariants":[[["x","y","z"],15]]}
```

`Delivery.checkedPrefix` と生成する `retryBalances` は、選択した実行列の
初期状態と各命令後の合計を検査する。合計が崩れた場合は違反直前までを
検査し、違反そのものは `deliveryWitness` で示す。初期状態での違反には
違反前の状態はない。再試行が登録済みなら、違反時点に残るジョブ名を
`pending_retries` に記録する。
強制終了の検査はコミット前の SQL 文の境界で行う。電源断や独立した
DB サーバー間の分散コミットは含まない。

### GEN-04/05.W200 — 自動再試行の副作用と配送確認

`auto_retry` に `db` と `job_deltas` を指定できる。たとえば次の入力は
初回の副作用を適用した後に例外を発生させ、再試行の成功時には
残高を再度変更せずに配送を確認する。

```json
{"jobs":["move"],"max_retries":1,"auto_retry":{"move":["raise_after","ok"]},
 "db":{"left":10,"right":0},"job_deltas":{"move":{"left":-3,"right":3}}}
```

再現用の SQLite では、再試行情報の消費、実行記録、副作用と各項目の更新、
成功時の配送確認を同じトランザクションに含める。捕捉したジョブ例外では
配送確認の代わりに例外と、残り枠があれば次回の再試行情報を確定する。
プロセス停止でコミットできなければ、今回の試行全体を取り消す。
元のジョブ ID は試行の外で永続化する。

`Delivery.interruptedDeliveryExact` はこの原子性を仮定し、任意の
コミット・ロールバック列で配送段階と副作用回数が確定した試行だけを
順に実行した結果と一致することを証明する。DB の具体値は
`deliveryWitness` と SQLite で照合する。別接続の書き込み、外部 API、
実運用のキューバックエンドと DB の分散トランザクションは対象外である。

### GEN-04/05.W199 — 再試行の読み出しから実行記録までの停止

再試行データは Active Job の実行直前まで SQLite に残す。`perform` の
開始時に、読み出したデータと一致する行の削除、試行回数の確認、
再配送番号と実行履歴の記録を一つの即時トランザクションで行う。
同じデータの二重消費や回数の不一致は拒否する。

テストでは実行直前と、削除・再配送記録・実行記録の各 SQL 文の直後に
子プロセスを強制終了する。コミット前なら元の再試行データが残り、
再配送番号と試行回数は増えないことを別接続で照合する。
`Delivery.retryStartsAtomic` は原子的なコミットを仮定し、任意の
コミット・ロールバック列から得られる試行列が、コミット回数と残り枠の
小さい方を上限とする連続実行と一致することを示す。
実行履歴の確定後から副作用や配送確認の確定までの停止は範囲外である。

### GEN-04/05.W198 — 再試行登録直後のプロセス停止

W197 の入力に `"restart_after_retry": true` を加えると、Active Job の
テストアダプターが再登録したデータを SQLite に確定した直後に
子プロセスを終了コード 75 で停止する。新しいプロセスはジョブ ID、
クラス、引数、実行回数を元の登録内容と試行履歴に照らして確認する。
再試行情報の消費と再実行番号の記録は同一トランザクションで行う。
再試行上限に達した場合は登録も再起動も行わない。
実行再現は停止 8 回までで、超過時は unknown を返す。

`Delivery.retryResume` は過去の失敗回数を差し引いた残りの試行列が
連続実行の後半と一致することを示す。`resumedEffectBound` は保存済みの
適用回数から再開した once の適用回数が 1 以下に保たれることを示す。
SQLite の永続性は実行テストで照合する。再試行情報の消費直後から
次の実行開始までの停止や、任意の命令位置での停止は対象外。

### GEN-04/05.W197 — Active Job の自動再試行と上限

次の入力では初回に加えて最大 2 回まで再試行する。各ジョブを順に処理し、
最初の成功または上限で打ち切る。成功も上限も観測できない短い入力は拒否する。

```json
{"jobs":["mail"],"max_retries":2,"auto_retry":{"mail":["raise_after","raise_before","ok"]}}
```

再現用の Active Job は例外時に `retry_job(wait: 0)` を呼ぶ。次回の実行には
テストアダプターが再登録したデータを使い、ジョブ ID、クラス、引数、
実行回数を照合する。`redeliveries` は再実行したジョブ名と通算実行番号を記録する。
上限で失敗したジョブは pending のまま残り、結果は delivery_incomplete になる。
副作用の重複は once で防ぐ。

Lean の `Delivery.retryBound` は実行回数が与えた試行枠以下であることを示す。
`retryPolicyChecked` は初回を含む試行枠と結果列から命令列を再構成し、
`deliveryWitness` は選択した実行列の配送結果と副作用を検査する。
この範囲にプロセス再起動後の自動再試行や本番キューの配送時刻は含まれない。

### GEN-04/05.W196 — ジョブ本体の例外と再試行

通常のスケジュールで `once` と `attempt` の結果に `raise_before` と
`raise_after` を指定できる。前者は副作用の前、後者は副作用の処理後かつ
配送確認の前に Active Job の `perform` 内で例外を発生させる。
再現器はこの例外だけを捕捉し、SQLite から読み出した副作用件数を各時点で
照合する。プロセスは継続し、再試行には同じジョブ ID を使う。
再試行するには後続の命令が必要で、自動再配送の保証はない。

Lean の `Delivery.bodyFailure` は副作用と配送確認に着目し、前者を
`retry`、後者を `crash` と同じ状態遷移に写す。`bodyFailureRetry` は
初期件数 0 から例外後に 1 回成功すると、`once` の副作用は 1 回、
`attempt` では例外の位置に応じて 1 回または 2 回になることを証明する。
この抽象化はプロセスの寿命や任意のジョブ実装の例外処理を扱わない。

### GEN-04/05.W195 — ジョブ登録中の例外

DB 命令、ジョブ登録・配送命令、明示的な `raise` を含むモデルで、
書き手の失敗時に未確定のジョブとセーブポイントを破棄する。
`Delivery.producerRollback` は既存キュー・適用回数・確定済み DB の保持を、
`Delivery.otherProducerFailure` は別の書き手の未確定ジョブ・保存状態・
DB 更新の保持を証明する。`deliveryWitness` は選択した実行列の最終状態と
各スレッドの例外クラスを検査する。例外は引き続き反例として報告する。

SQLite の再現用子プロセスでは、指定されたクラスの Ruby 例外を発生させ、
書き手の場合だけ ROLLBACK を行う。例外の記録は DB とは別に保持し、
終了済みスレッドの再実行を拒否する。これは単一の実行列の検査であり、
任意の Rails コールバック、ジョブ本体内の例外、全スケジュールでの
最終配送を証明するものではない。

### GEN-04/05.W194 — 例外伝播時のトランザクション

スケジュールモデルで、例外により終了したスレッドが書き手なら、
未確定の更新とセーブポイントをすべて破棄する。確定済みの DB は変えない。
別のスレッドが失敗しても、書き手がその例外を受け取るまでは
トランザクションを維持する。Lean の `TraceWitness.failureRollback` と
`failurePreservesOtherWriter` がこの二つの状態遷移を証明する。

`worker_exception` は引き続き反例である。DB 命令を含む場合は
`transaction_certificate` でその実行列を検証し、`sqlite_replay` で
各スレッドの接続と独立した読み取り接続を使って確定値を照合する。
再現器が例外時に明示的に ROLLBACK する規約をモデル化している。
任意の接続が例外で自動的にロールバックされる保証はない。
対象は単一書き手のモデル入力で、ジョブとの混在や任意の Rails コードからの
トランザクション境界の抽出は含まない。

### GEN-04/05.W193 — 正常終了時の Mutex 解放

待ち関係の探索では、最後の命令や分岐でスレッドが終了する遷移の中で、
そのスレッドが所有する Mutex を解放する。Lean の `Program.mutexes` は
Mutex に割り当てた資源番号だけを列挙する。正常終了時の解放は
トランザクションと他のスレッドの所有権を変更しない。例外終了時には
W192 の解放規則を使う。実行再現では命令列から終了位置を再計算し、
次の命令を送る前に該当する Ruby スレッドの終了を確認する。

明示的な解放漏れを検出する通常の安全性検査は引き続き
`unclosed_resource` を報告する。待ち関係の探索が完了したことは
リソースの利用規約を満たしたことを意味しない。

### GEN-04/05.W192 — 例外終了と待ち関係

Lean の制御状態に各スレッドの例外番号を追加した。番号は
`exception_classes` の添字である。`raise` または待ち先の例外伝播で
終了したスレッドについて、そのスレッドが所有するロックだけを解放する。
保存済み参照の join も同じ規則に従う。時間制限付きの join では、
待ち先がすでに失敗していれば代入や分岐の前に例外が伝わる。
`guarded_join` は対応する例外の分岐先を選び、未定義の分岐は拒否する。
対象は GenThreadFault の命令・例外クラスに限る。DB やジョブを伴う
例外終了、任意の ensure、正常終了時の暗黙の Mutex 解放は証明範囲外。

### GEN-04/05.W191 — 保存したスレッド参照とタイムアウト

W190 の到達範囲の検査に `save_handle`、`save_poll`、`copy_handle`、
`branch_saved`、`join_saved` を加えた。証明内の各保存先と
「スレッド番号、ローカル番号」の対応を `handle_slots` に記録する。
未初期化、時間切れによる nil、保存済みの参照を区別し、コピーはその時点の
値を保存する。Lean は待ち先を保存済みの値から読み出し、終了済みなら
次の命令へ進み、実行中ならそのスレッドへの待ち関係を再計算する。
nil への join は通常の待ちとして扱わず、探索結果を unknown とする。
例外の伝播とジョブ配送の制御は引き続き対象外である。

### GEN-04/05.W190 — 待ち関係を決める状態遷移の閉包

`--wait-catalog` の `reachability_certificate` では、各スレッドの実行位置、
Mutex と書き込みトランザクションの所有者を Lean に渡す。Lean は全スレッドの
次の命令を再評価し、初期状態が表に含まれること、進行可能な遷移の行き先が
表内にあること、各行の待ち関係が W189 の同じ行のグラフ番号と一致することを
確認する。`reachableCoverage` はこの制御モデルで到達できるすべての状態に
W189 の循環一覧の保証を適用する。表に余分な状態がないことまでは要求しない。

対象は Mutex、直接の join とタイムアウト分岐、書き込み権の取得・解放・競合など。
共有値の計算やセーブポイントなど待ち先を変えない命令は実行位置のみを進める。
保存したハンドル経由の待ち、例外、ジョブ配送など制御に別の状態が必要な場合は
この証明を unknown とする。Ruby から制御命令への変換と実ランタイムの同値性、
DB の値の整合性はこの定理の対象外。

### GEN-04/05.W189 — 書き出した待ちグラフと循環一覧の照合

`--wait-catalog` の探索が尽きた場合、`coverage_certificate` に
`wait_coverage.lean` の検証結果を記録する。各状態のグラフ番号を graphIds に、
資源番号に対応する種類とキーを resources に保存する。各待ち手の待ち先は
高々一つとし、待ち先の順位が下がらない辺には、同じ状態に全辺が存在する
登録済み循環が必要となる。順位は循環の列挙と別に計算する。

`catalogCoverage` は待ち先が閉じた任意の空でない辺集合が、同じ状態にある
登録済み循環と辺を共有することを示す。`listedOccurs` は一覧の各循環が
少なくとも一つのグラフに存在することを確認する。`stateCoverage` は
各グラフ番号に対応する検査済みグラフの存在を示す。Ruby が生成した遷移や
待ち関係そのものの完全性はこの証明の範囲外。探索打ち切り時は unknown とする。

### GEN-04/05.W188 — 実行順序を変えて待ち循環を列挙する

`ruby tools/gen_audit.rb --app ROOT --out OUT --model model.json --wait-catalog --limit 5000`
で、従来の安全性判定とは別に指定モデルの到達状態を幅優先で探索する。
部分的なデッドロックを見つけても、進行可能なスレッドの探索を続ける。
`audit.json` の `schedule.wait_catalog.cycles` には、待ち手・待ち先・
資源の種類とキーで区別した循環ごとに、最初に見つかった実行記録、
実ランタイムの再現結果、Lean の実行記録と循環の証明結果を格納する。
循環の開始位置や、循環外の待ち手だけが異なる場合は重複とする。

`search: exhausted` はこの有限モデルで探索が尽きたことを表す。
探索自体の完全性や Ruby 全体の安全性を Lean で証明したことは意味しない。
状態数上限に達したら登録済みの状態を最後まで調べ、新規状態への遷移で
省略した回数を `omitted_transitions` に記録する。未探索の遷移があれば
`search: unknown` のまま、既に得た証拠を残す。この件数は未探索の状態数とは異なる。

### GEN-04/05.W187 — 同じ状態に存在する複数の待ち循環

探索で最初に検出したデッドロック状態に複数の循環がある場合、各循環と
その直接・間接の待ち手を `wait_components` に分けて記録する。従来の
`wait_cycle` と `wait_dependents` は先頭の組を示す。
`components_certificate` は循環ごとの接続、待ち手の重複がないこと、
待ち先の閉包を検査する。`simultaneousWaits` は待ち順序を満たす実行列で
どの組の待ち手も進行できないことを示す。`components_probe` は再生時の
全組の確認結果である。自己待ちを含む場合と合計128辺を超える場合は
合同の証明を unknown とする。実行時の再生は既存の32スレッド上限に従う。
別のスケジュールで将来発生する循環の網羅性は主張しない。

### GEN-04/05.W186 — 間接的な待ち手の実行時確認

W185 の待ち関係を初期状態と実行記録から再構成し、報告された循環と
依存関係の全件が一致する場合に、再現中のワーカーで追加の確認を行う。
`replay.dependent_probe` は Mutex の所有と try_lock の失敗、または
join(0) で終了を確認できないことを記録する。SQLite の書き込み待ちでは
`sqlite_replay.dependent_probe` で所有側のトランザクションと待ち側の
SQLITE_BUSY を確認する。実際に無期限の待ちを起こすことはない。
この観測は当該時点の証拠であり、将来の進行不能は W185 の待ち順序を前提とする。
追加の確認が unknown でも、元の循環の再現結果とは分けて報告する。

### GEN-04/05.W185 — 循環に依存する待ち手

検出した循環から待ち関係を逆向きにたどり、直接・間接の待ち手を
`wait_dependents` に待ち先が先に現れる順で記録する。別の循環と時間制限付きの
待ちは含めない。`dependent_certificate` は各待ち先が既に集合に含まれること、
待ち手が重複しないことを確認する。`WaitGraph.extendClosed` と
`dependentAdvances` は、報告した待ち順序を守る実行列では追加した待ち手も
進行できないことを示す。循環と追加分の合計が128辺を超えると証明は unknown。
実行時の replay は元の循環を対象とし、追加分はモデル上の依存関係である。

### GEN-04/05.W184 — 循環待ちに参加する各スレッドの進行不能

`wait_cycle.lean` の `futureAdvances` は、待ち先が集合内に閉じたグラフで、
任意の有限な実行列が待ち順序を満たすことと、集合内の誰も進行しないことの
同値性を示す。実行列は観測時点以降に成功したステップのスレッド番号を並べる。
待ち順序とは、待ち手が進む前に待ち先が一度以上進むという条件である。
無関係なスレッドの進行をこの条件は制約しない。逆方向は実行列の実現可能性まで
保証しない。タイムアウトや外部からの解除で待ち順序が崩れる場合は対象外。

### GEN-01/04/05.YARV.W183 — eval の整数分岐を実行記録と照合する

W182 の `succ`、`next`、`pred` を候補抽出、入力値からの条件計算、
命令列の照合、Lean の GuardVM による再実行に対応させた。
実行時は Integer の組み込みメソッドの呼び出しを記録し、同じ値を返す
再定義でも実装が変わった場合は `changed_dispatch` として判定を保留する。
実行されなかった候補の命令照合結果は `unobserved` のまま保持する。

### GEN-01/04/05.YARV.W182 — 未観測の eval 分岐と整数の後続・先行値

静的な eval 候補選択の整数比較で `succ`、`next`、`pred` の連鎖を扱う。
CRuby 3.4 の `opt_succ` と `opt_send_without_block` を区別し、
呼び出し先、フラグ、引数数とソースのノードを照合する。
`EvalOperand.integerSteps` は任意の有限な連鎖をスタック上で実行した後の
継続が、元の整数に同じ順序で演算を施した場合と一致することを示す。
組み込み整数演算が対象で、再定義や任意オブジェクトの next は含まない。
選択の証明だけでは未観測の候補の execution_proof は unknown のままである。

### GEN-01/04/05.YARV.W440

    ruby tools/gen_spec_suite.rb --infer --preserve-arguments APP_ROOT NEW_OUTPUT_DIR [SEED]

マッチャー引数の条件に整数比較を組み合わせた && と || を使える。
例えば (x < 0 || x >= 2) && 6 / x > 1 では、x が 0 なら除算しない。
Lean の value_lower と shortCircuit_correct は、任意の環境で短絡評価と
分岐への変換が一致することを示す。後者は任意のスタックと後続コードにも成立する。

CRuby が比較結果を dup、条件分岐、pop で一時保存する場合、Ruby 側で分岐先の
条件を確認し、既知の真偽値から次の実行位置を求める。除去する命令への外部ジャンプは
拒否する。opcodeAgreement と argumentPreservation の対象は正規化後の命令列で、
任意の Ruby オブジェクトの真偽判定は証明範囲に含まない。

Rails/GenGuardFusion.lean の GuardFusion.fusion は、比較結果の複製、分岐、
不要な値の破棄を単一の分岐にまとめても、次の実行位置と残りのスタックが一致する
ことを示す。分岐しない場合は右辺の入口まで、分岐する場合は合流先の分岐を消費する
ところまでが対象。テストで分岐の向きの全4組を Ruby の変換結果と照合する。

条件式を含む引数の検証では、さらに Rails/GenRawArguments.lean.inc の decodeRaw が
短絡分岐をまとめる前の命令列を元の命令位置で読む。比較結果の両方を探索し、dup と
pop の効果を真偽値スタックで追跡する。各例の normalizationAgreement は変換前後の
分岐木の一致を、rawArgumentPreservation は任意の環境と初期スタックでの引数の
評価結果の一致を示す。対象はラベル解決とオペランド変換を済ませた命令列であり、
CRuby からの抽出自体と、あらゆる命令列に対する変換アルゴリズムの正しさは未証明。

さらに GenArgumentLabels.lean.inc では、引数部分にある CRuby の label_N を識別子
として扱い、命令だけを数えてジャンプ先を計算する。labelAgreement はその結果と
Ruby 側で解決した命令列との一致を検査する。重複定義や未定義参照は拒否する。
labeledArgumentPreservation はラベル付きの引数部分から評価結果の一致を導く。
引数部分の切り出しは後述の frameAgreement で別途照合する。

GenArgumentOperands.lean.inc の translateOperands は、条件式を含む引数について、
getlocal_WC_0 の番号が 3 以上かつローカル変数の個数 + 2 以下かを確認し、
先頭からの添字に変換する。整数定数、算術、比較、単項演算、短絡分岐を扱い、
演算子のメソッド名はバイト列で照合する。呼出しフラグと引数個数も検査する。
operandAgreement はラベル解決前の命令列との一致を示し、operandPreservation は
そこから引数の意味保存を導く。命令のシリアライズ、実行時の
メソッド再定義の有無は証明範囲に含まない。

GenArgumentFrame.lean.inc は、行番号とイベントを除いたブロックの命令列から
最初の expect 呼出しを探し、直後の putself と末尾のマッチャー呼出し、
to・not_to・to_not のいずれか、leave を確認する。マッチャー名と外側の
メソッド名は Prism から取得し、引数の個数は変換した式のリスト長と照合する。
frameAgreement は抽出した命令列が Ruby 側と一致することを示す。
framePreservation はこの抽出結果から、任意の環境と初期スタックについて
引数の評価結果の一致を導く。expect より前の未対応命令は other として扱い、
引数内に other があれば抽出を拒否する。前処理の実行、実際のメソッド探索、
フレームのシリアライズの正しさはこの証明に含まない。

GenArgumentSites.lean.inc は、Prism が示すブロックの開始行・開始列・終了行・終了列を
CRuby の code_location と照合する。Ruby の検索用インデックスとは別に子命令列を
幅優先で列挙し、Lean がその表から該当ブロックを選ぶ。対象外のブロックも位置は
表に残す。siteAgreement は一致する候補が一つで、そのローカル変数の個数と命令列が
検証対象と等しいことを示す。sitePreservation はその候補から引数の評価結果を導く。
Prism の位置情報と、RubyVM から表への列挙の完全性は引き続き信頼する。

GenArgumentOffsets.lean.inc は Prism の開始・終了バイト位置から行と列を再計算する。
元ファイルをバイナリとして LF で区切り、CR を含む行ごとのバイト数を Lean に渡す。
行は 1 始まり、列は 0 始まりで、終了位置は最後のバイトの直後を指す。
offsetAgreement は再計算結果と Prism の行・列の一致を示し、offsetPreservation は
その位置から選んだブロックについて引数の評価結果を導く。空区間、逆順、範囲外は拒否する。
Ruby 側でも元のバイト区間とブロックの slice を照合する。パースの正しさや
元ファイルから行長の列を生成する処理自体はこの証明に含まない。

((A || B) && C) || D のように短絡分岐の合流先がさらに dup で始まる場合、
保存した真偽値を使って前方の分岐をたどる。途中で条件が合わなければ pop の
直後から右辺を評価する。GuardFusion.chainFusion は任意の有限長のこの連鎖で
次の命令位置と残りのスタックが一致することを示す。生成した各例については
decodeRaw が短絡分岐をまとめる前の命令を個別に検査する。
テストは順序を固定した4個の整数比較について、括弧の付け方5通りと演算子の
選び方8通りを組み合わせた計40通りを含む。後方への分岐は対象外。

GenBranchInput.check は整数の != を含む短絡条件も検査する。CRuby の opt_neq が
持つ == と != の呼出し情報を順序・フラグ・引数個数まで照合し、Lean で両辺の
整数が異なるかを判定する。branchCompilation の証明対象は各入力式の実行結果と
ローカル変数の状態であり、演算子を再定義した場合の挙動は含まない。

GenBranchInput.check は整数比較とその短絡条件に対する ! も扱う。opt_not がある
入力では、Lean の runFlags が比較結果を真偽値スタックに置き、dup、分岐、pop、
opt_not を命令順に実行する。スタックが空になった時点で整数式の実行に戻る。
flipFlag_correct は否定が先頭の真偽値だけを反転することを示す。
任意のオブジェクトへの ! や、マッチャー引数の全環境での否定の証明は対象外。

短絡条件を含む unless/else と if/elsif/else は入力式とマッチャー引数の両方で扱う。
unless は述語が真なら else 側を選ぶ。elsif はそれまでの条件が偽だった場合に限って
次の条件を評価する。各枝は単一の整数式で、最後の else は必須。暗黙の nil や
複数文の副作用を整数の結果として扱わない。変換結果は CRuby の実際の分岐命令と
照合し、offsetPreservation で任意の環境とスタックについて引数の意味保存を示す。

値を指定しない case では、各 when の整数比較を上から順に評価する。
カンマで区切った条件は左から順に試し、最初に真になった時点でその枝を選ぶ。
例えば when x == 0, 6 / x > 2 は x が 0 なら右側を評価しない。
GenGuardCase.lean.inc の lowerCase_correct と compileCase_correct は、
任意の有限な枝のリストで最初に成立した枝を選ぶ評価と、入れ子の分岐に
変換した結果が一致することを示す。各枝と必須の else は単一の整数式に限る。
case x のように === を呼ぶ形式やパターンマッチはこの変換の対象外。

GenBranchInput.check は短絡条件の中で真偽値を返す三項演算子、if/elsif/else、
unless/else を評価する。例えば (x == 0 ? x < 1 : 6 / x > 1) && x >= 0 では
x が 0 の場合に除算を実行しない。flagJump_correct は、比較結果を保持したまま
有効な前方の合流先へ進むことを示す。両枝とも比較に基づく条件が必要で、
整数の真偽変換や、この形式のマッチャー引数の全環境での証明は対象外。

GenBranchInput.check に compiled を渡した場合は、元の式を再コンパイルし、
branchAgreement で短絡分岐をまとめる前の命令列全体を比較する。例えば
x=0 で x==0 || 6/x>1 の右辺が評価されない場合でも 6 を 9 に変えれば拒否する。
ファイル名や開始行は比較せず、ラベル解決とオペランド変換を経た BranchOp を照合する。
branchCompilation は分岐をまとめる前の命令列も実行し、結果とローカル変数が
元の式の評価に一致することを検査する。この実行比較は各具体入力についてのもので、
両方の枝の任意入力での振る舞いや CRuby コンパイラ自体を証明するものではない。

### GEN-01/04/05.YARV.W439

    ruby tools/gen_spec_suite.rb --infer --preserve-arguments APP_ROOT NEW_OUTPUT_DIR [SEED]

W438 の整数式に、整数の <、<=、==、>=、> による if/else と三項演算子を追加した。
各枝は単一式で、入れ子や複数引数にも対応する。Lean の decode は比較の後の
branchif / branchunless と前方ジャンプをたどって両方の経路を構築する。
opcodeAgreementN は、その結果と式から生成したコードが一致することを示す。
compile_correct と list_correct は式と引数列について、任意のローカル変数表と
初期スタックで結果が保存されることを示す。argumentPreservationN は両者を
組み合わせる。選択されない枝もコードの一致を検査するが、評価するのは
選択された枝だけである。ゼロ除算と未初期化の読み出しは none として扱う。

対象は抽出した整数式と正規化済みの命令列であり、Ruby の動的ディスパッチ、
構文解析、命令の取り出し自体は証明範囲外。引数内の副作用と後方ジャンプには
対応しない。両経路の展開時に検査の上限を超えた場合も成功とはしない。

### GEN-01/04/05.YARV.W438

    ruby tools/gen_spec_suite.rb --infer --preserve-arguments APP_ROOT NEW_OUTPUT_DIR [SEED]

W437 の各実測値に対する照合に加えて、引数計算の意味保存を検査する。
Rails/GenArgumentPreservation.lean の emit_correct は整数式の構造帰納法により、
任意のローカル変数表、初期スタック、後続命令列に対する変換の正しさを示す。
args_correct は複数の引数を左から順に計算した結果がスタック上に残ることを示す。
未初期化の読み出しやゼロ除算は両モデルで none とする。

各例の opcodeAgreementN は抽出した命令列と Lean の変換結果の一致を検査する。
argumentPreservationN はその命令列と式の評価結果が任意の変数表とスタックで
一致することを示す。証明は argument_model_N 以下、結果は report.json の
argument_preservation に記録する。整数定数、ローカル変数、単項符号、
加減乗除、剰余を対象とする。引数なし、分岐や副作用のある引数は unknown。
Prism の解析、CRuby 命令の抽出、組み込み Integer の識別を前提とし、
任意の入力でマッチャーが真になることや CRuby 全体の正しさは主張しない。

### GEN-01/04/05.YARV.W437

`--infer` は expect の直後からマッチャー呼び出しまでの命令列を取り出す。
各例の先行文とマッチャー式を再コンパイルし、ローカル変数表、ジャンプ先を
命令位置に変換した引数計算、呼び出し名、引数の個数を照合する。
同じ整数になる式でも、命令の順序に差があれば unknown になる。

argumentCompilationN は controlSourceN の最終ローカル変数表を引き継ぎ、
引数の計算を runBranch で再生する。スタック上の結果を末尾の新しいスロットに
逆順で取り出し、元の変数表が保存され、全引数が実測値と一致することを検査する。
結果を取り出すために追加する store、push、leave は検査用の命令である。
例ごとに controlCompilationN、replay_matcherArgN_J、suiteExpectationN と
同じ証明ファイルで検査する。命令の抽出処理、ソース解析と動的ディスパッチは
証明範囲に含まれない。

### GEN-01/04/05.YARV.W436

    ruby tools/gen_spec_suite.rb --infer APP_ROOT NEW_OUTPUT_DIR [SEED]

W435 の引数再計算を --infer に統合した。RSpec 実行時に、例の実パスと
ブロックの開始・終了位置ごとに、to / not_to / to_not の呼び出し行、
マッチャー名、真偽の向き、入力と引数の値を記録する。例ごとに一致を確認し、
2回目の実行で得たマッチャー別の観測回数も照合する。
同じ入力に対する引数を別の例と入れ替えると、全体の出現回数が一致しても
unknown になる。suiteExpectationN は controlCompilationN と各引数の
replay_matcherArgN_J を使い、inferredUniversal から元の期待値を導く。

対象は RSpec::Matchers.define による一意な独自マッチャーと W435 の整数式。
RSpec の内部表現、観測処理、2回の実行間での環境の同一性は証明範囲外。

### GEN-01/04/05.YARV.W435

    require_relative "lib/rails_formal/gen_suite_arguments"
    result = RailsFormal::GenSuiteArguments.check(app_root, output_dir, seed: 42)

信頼できるアプリに対して W433 の実行観測と AI 一般化のための実行を行う。
各例で controlSourceN が返したローカル変数表からマッチャー引数の式を評価する。
Lean の #eval で得た整数は replay_matcherArgN_J で改めて証明し、
入力値と引数を組にしてマッチャー別に実測値と出現回数を照合する。
例ごとの配列は files 内の vectors、証明は suite_arguments_F.lean に記録する。

対象は整数リテラル、同じ例のローカル変数、単項符号、四則演算、剰余、
整数比較に基づく条件式。式中の代入や任意のメソッド呼び出しは対象外。
独立検査の proved は引数の照合に限る。--infer との統合は W436 を参照。

### GEN-01/04/05.YARV.W434

    ruby tools/gen_spec_suite.rb --infer APP_ROOT NEW_OUTPUT_DIR [SEED]

信頼できるアプリに対して RSpec を2回実行する。最初に W433 で入力値を証明し、
次にマッチャー本体の実測と AI による一般化を実行する。推論には既存の
OpenCode Go 経路を使う。入力とマッチャー引数の組をマッチャー別に集計し、
実測した組と出現回数まで一致することを要求する。実行順の一致は不要。

suite_law_F_M.lean はファイル F とマッチャー M の証明をまとめる。
suiteExpectationN は controlCompilationN が示す計算結果を inferredUniversal に
適用して、to なら true、not_to / to_not なら false を導く。
対象は W433 の整数入力と、一意に特定できる独自マッチャーの整数リテラル引数。
同名定義の曖昧さ、観測の欠落や余分な呼び出し、証明ファイルの不一致は
unknown。2回の実行が同一の外部状態を持つことや、動的ディスパッチ全体、
アプリ全体の正しさは証明しない。--infer を省略すると入力検査だけを行う。

### GEN-01/04/05.YARV.W433

    ruby tools/gen_spec_suite.rb APP_ROOT NEW_OUTPUT_DIR [SEED]

信頼できるアプリの spec/**/*_spec.rb を単一の RSpec 子プロセスでランダム順に
実行する。既定の seed は42、実行制限は30秒。実パスとブロックの開始・終了位置で
観測を分類し、ファイルの生バイト、呼び出し行、命令列を照合する。
同名ファイルや同じ行・列にある例も区別する。report.json にファイル別の結果と
実行順を記録し、各ファイルの Lean 証明は spec_input_N 以下に保存する。

対象は W431 の整数入力。controlCompilationN は各入力の計算と実測値の一致を示す。
全ファイルの入力の証明成功で終了コード0、空の集合、欠落、重複、実行失敗などは
unknown で1、Lean の依存不足による blocked は2。マッチャーの一般化やアプリ全体の
証明は含まない。RSpec 実行環境と観測処理は信頼する。

### GEN-01/04/05.YARV.W432

    require_relative "lib/rails_formal/gen_spec_observation"
    result = RailsFormal::GenSpecObservation.check(path, dir, root: app_root, seed: 42)

指定した spec ファイルをテスト環境の別プロセスで実行する。信頼できるテストだけに使う。
RSpec::Matchers#expect の呼び出し時に整数の実引数、呼び出し行、実行中の
example ブロックの開始・終了位置、ローカル表と命令列のハッシュを記録する。
ファイルの実パスと生バイトのハッシュを照合し、各対象ブロックに観測が
一つずつある場合に限ってソース順の inputs を W431 に渡す。execution_order には
実行順でブロック位置を記録する。重複、未実行、RSpec の失敗は unknown とする。

対象は W431 の単一ファイル内の例。RSpec の内部表現と CRuby の TracePoint に
依存し、実行順自体や任意のフックの正しさを証明しない。--expectations とは独立。

### GEN-01/04/05.YARV.W431

    require_relative "lib/rails_formal/gen_spec_input"
    src = "RSpec.describe('sum') { it { x=0; while x<3; x+=1; end; expect(x).to probe(3) } }"
    result = RailsFormal::GenSpecInput.check(src, dir, expected: [3])

対象は it / example / specify とその f 接頭辞付きの例で、最後の文が
expect(整数式).to / not_to / to_not のもの。expected にはソース順に
対応を確認したマッチャーの実引数を渡す。実行順がランダムな観測をそのまま
ソース順として扱えない。入力数の不一致や未対応の対象例は unknown とする。

Prism のブロック位置からファイル全体の CRuby 子命令列を一意に選び、
ローカル変数表と expect 呼び出し直前の計算を単独コンパイル結果と照合する。
行イベント、nop、受信者用の putself を除き、ラベルを命令位置に直す。
一致した計算について W430 の controlCompilationN で整数入力と状態を証明する。
この独立検査は matcher の真偽、例の登録や実行順、入力式の切り出しと
命令正規化自体を証明しない。--expectations の判定は変更しない。

### GEN-01/04/05.YARV.W430

    require_relative "lib/rails_formal/gen_loop_control"
    src = "x=0; y=0; while x<8; x+=1; next if x==2; break if x==5; y+=x; end; y"
    result = RailsFormal::GenLoopControl.check([src], dir, expected: [8])

引数なしの break と next を、前判定の while と until の本体で扱う。
seq430 は制御が移ると残りの文を実行しない。loop430 は内側のループで
break を消費し、next では更新後のローカル変数表で条件を再評価する。
命令列側は putnil と pop を別々に実行するため、break がジャンプして
ループの通常終了と同じ pop に合流する場合も扱える。
controlCompilationN は個別の入力で正常な整数結果と最終ローカル変数表の
一致を証明する。expected を指定すると実測値との一致も検査する。

条件検査は各ループ65回まで、命令列の再生は全体512ステップまで。
値付きの break / next、redo、例外による脱出、全入力の停止性は対象外。
この検査は --expectations から独立している。

### GEN-01/04/05.YARV.W429

    require_relative "lib/rails_formal/gen_loop_state"
    src = "x=0; y=0; while x<4; y+=x; x+=1; end; y"
    result = RailsFormal::GenLoopState.check([src], dir, expected: [6])

前判定の while と until を sourceLoop で評価し、CRuby の後方ジャンプを
runBranch で再生する。ラベルを挟まない putnil と pop の対を取り除いてから
ジャンプ先を計算する。loopCompilationN は正常な整数結果と全ローカル変数の
最終状態の一致を示す。expected 指定時は実測値とも比較する。

各ループの条件検査は最大65回（本体64回）、命令列は最大512命令、
再生は全体で512ステップまで。比較と直後の分岐は1ステップで扱う。
どちらかの上限を超えた場合は unknown。非停止を証明するものではない。
後判定ループ、break、next、任意の入力に対する停止性は対象外。

### GEN-01/04/05.YARV.W428

    require_relative "lib/rails_formal/gen_branch_state"
    src = "x=1; if x>0 then y=x; x+=2 else x=7 end; x"
    result = RailsFormal::GenBranchState.check([src], dir, expected: [3])

Prism から各文のローカル変数表と結果を更新する Lean 式を生成する。
if/elsif/else の両腕は同じ表から始め、選択した枝の表を後続の文に渡す。
未初期化のスロットは none のまま保持する。整数として読み出した場合や、
選択した枝でゼロ除算が起きた場合には正常な整数結果を証明できない。
stateCompilationN は正常終了、戻り値、全ローカル変数の最終状態を W427 の
runBranch と比較する。expected を指定すると呼び出し側の実測値とも照合する。

最大 128 文、分岐の深さ 32、512 命令の範囲で、整数比較、単純代入、
算術複合代入を扱う。単独の閉じた入力ごとの独立検査であり、未選択の経路、
構文解析、命令デコード、動的ディスパッチの正しさは証明しない。

### GEN-01/04/05.YARV.W427

    require_relative "lib/rails_formal/gen_branch_input"
    result = RailsFormal::GenBranchInput.check(["x=0; y=x==0 ? 3 : 7/x; y"], dir, expected: [3])

Prism の if/else と三項演算子を Lean の条件式に変換し、CRuby のラベルを
命令位置に変換して runBranch で再生する。整数の <、<=、>、>=、== と
直後の branchif / branchunless を一緒に実行し、選択した枝だけを評価する。
branchCompilationN は正常終了、戻り値と全ローカル変数の最終状態の一致、
指定時には expected の実測値との一致も示す。expected は呼び出し側が用意する。
解析対象のコードは検査中に実行しない。

対象は 128 文、512 命令以内のトップレベル整数代入と末尾式。分岐の各枝は
単一の式で、入れ子を許す。後方ジャンプや枝内の代入は未対応。
個別の閉じた入力に対する証明であり、未選択の枝の挙動、Prism と命令の
変換処理、Ruby の演算子の動的ディスパッチは証明範囲に含まれない。

### GEN-01/04/05.YARV.W426

    require_relative "lib/rails_formal/gen_local_input"
    result = RailsFormal::GenLocalInput.check(["x=2; y=x; x += 5; y-x"], dir)

単独のトップレベル整数プログラムを対象に、Prism から代入時点の値を保持する
Lean の let 列を生成する。別途 CRuby の getlocal_WC_0 と setlocal_WC_0 の
スロットをローカル表の添字に直し、dup と整数演算を含む命令列を runLocal で実行する。
localCompilationN は戻り値と全ローカル変数の最終値の一致を示す。
未初期化の読み出しは命令の取り込み時に拒否する。除算エラーは後続の代入で隠せない。
対象は 128 文、512 命令以内の直線的な代入、算術複合代入と末尾の式。
検査中にユーザーコードは実行しない。テストでは既知のプログラムを CRuby でも実行する。
構文解析と命令デコード、組み込み整数演算のディスパッチを前提とする。
外側のスコープ、制御分岐、任意の Ruby メソッドの意味保存は未証明。

### GEN-01/04/05.YARV.W425

    require_relative "lib/rails_formal/gen_input_bytecode"
    result = RailsFormal::GenInputBytecode.check(["7 / -3", "-(1 + 2) % 5"], dir)

単独でコンパイル可能な閉じた整数式ごとに、Prism 由来の式と CRuby の
命令列から生成したスタックプログラムを Lean で評価する。
inputCompilationN は両方が同じ抽出値 runtimeInputN を返すことを示す。
抽出値は Ruby の整数演算で算出し、検査対象のコード自体は実行しない。
対応範囲は整数定数、単項符号、加減乗除、剰余を含む直線的な最大 512 命令。
テストでのみ既知の入力を CRuby で実行して比較する。
Prism と命令デコーダ、組み込み整数演算のディスパッチを前提とする。
この独立検査は RSpec ブロック全体や CRuby コンパイラ全体の正しさを保証しない。

### GEN-01/04/05.YARV.W424

`GenSourceExpectations#arithmetic_source` は scan で収集した全期待値の入力式を
Prism ノードから再度たどり、Lean の Option Int に変換する。
`sourceInputN_J` は N 番目の期待値の J 番目の式が抽出値に一致することを示す。
除算と剰余には Int.fdiv と Int.fmod を使い、除数がゼロなら none を返す。
未解決の入力が一つでもある場合、または期待値がない場合は証明ソースを返さない。

    source = scan.arithmetic_source
    proof = source && RailsFormal::GenAudit.verify(dir, "inputs.lean", source)

--expectations は各マッチャーの証明ファイルに sourceInputN_J と sourceExpectationN の両方を生成する。入力式の再計算と期待値への含意がともに証明された場合のみ proved とする。
Prism の解析、名前解決、Ruby の演算子ディスパッチは証明の対象外。

### GEN-01/04/05.YARV.W423

`--expectations` は整数の単項符号、括弧、加減乗算、整数除算、剰余を
expect の実引数、マッチャー引数、let と subject で解決する。
負数の除算と剰余は Ruby の Integer に従う。ゼロ除算、複数文の括弧、
未対応の演算は unknown とする。入力ごとに深さ 96 未満、512 ノード以内、
Integer#bit_length が 4096 以下の範囲で探索する。
Lean の sourceExpectation は解決後の整数に対する含意を証明する。
Ruby の演算子の再定義や、式から整数への変換自体は証明範囲に含まない。

### GEN-01/04/05.YARV.W422

`--expectations` は describe/context 直下の let、let!、subject、subject! から、
整数リテラルまたは引数なしの参照一つで定義した値を解決する。
例の所属するグループから参照をたどるため、親の subject が使う let を子で上書きできる。
is_expected も個別の証明対象とし、循環、未定義、複数文の値は unknown とする。
この静的な抽出ではフックや動的なメソッド再定義による変更、遅延評価の副作用は証明しない。

### GEN-01/04/05.YARV.W421

    ruby tools/gen_nested_assign.rb --matcher-app --runtime --infer --expectations APP_ROOT NEW_OUTPUT_DIR
    ruby tools/gen_nested_assign.rb --matcher-app --infer-models --expectations APP_ROOT NEW_OUTPUT_DIR

--expectations は、直接の expect(整数).to matcher(整数, ...) を構文木から読み、
to は true、not_to と to_not は false として元の期待値を記録する。
source_expectations.sites にファイル名、行と列、ソースの SHA-256、入力、期待値を出力する。
推論済みの Lean ファイルのハッシュと対象モデルを確認し、各 sourceExpectation 定理で
inferredUniversal を使ってモデルの結果を一般化した式に書き換え、期待値との一致を証明する。
RSpec が例外を捕捉して終了コード0になっても、期待値との不一致は unknown になる。

対象は静的に発見した expect 呼び出しに限る。該当なし、同名定義、非整数入力、未対応の expect、
証明ファイルの欠落や不一致は成功にしない。マッチャー単位でまとめて検証するため、
一件でも不成立ならそのグループの証明は成立しない。is_expected、should、動的ディスパッチ、
到達可能性、Ruby 全体の意味保存は証明範囲に含まれない。

### GEN-01/04/05.YARV.W420

--infer-models は、両端が同じ真偽値の区間で最大2176組の隣接整数を調べる。
幅2176以下では左から順に、さらに広い場合は両端の各128組と中央を含む15か所の各128組を調べる。
連続する組では直前の評価結果を再利用する。変化を2回見つけた時点でその区間の探索を終える。
例えば入力回数だけ3を足して1500と比較する場合、499、500、501のうち500だけが真になる。
選択した区間や探索位置の外にある変化は見逃し得る。評価不能な点に遭遇した場合は unknown とする。
低水準 API boundary_samples は interior: true で拡張探索を有効にする。

### GEN-01/04/05.YARV.W419

--infer-models は両端が同じ真偽値でも、区間内部の隣接整数で結果が変わる点を探す。
異なる真偽値の区間を優先し、残りの予算で最大4区間を幅の大きい順に調べる。
幅256以下なら先頭から、より広い場合は左右それぞれ128組を対象に、区間ごとに最大2回の変化を記録する。
入力回数だけ7を加算した結果が147に等しい場合、20、21、22のうち21だけが真になる。
端点の値と観測値が異なる場合や評価が完了しない場合は unknown とする。
探索範囲外の変化を見逃す可能性があり、全入力の一致には引き続き inferredUniversal が必要になる。

### GEN-01/04/05.YARV.W418

--infer-models は他の入力を固定したときに真偽値が異なる二点を選び、
Lean の nestedModel を二分探索して真偽が切り替わる隣接整数を追加する。
例えば入力回数だけ7を加算して147以上かを判定する場合、20と21を追加できる。
最大8区間、各24段まで探索し、推論に使う例は合計96件以内とする。
探索結果は隣接する両端を再評価し、確認できなければ unknown とする。
同じ真偽値の二点の間にある変化や全ての境界を検出する保証はない。
停止性や全入力の一致を探索結果から推定せず、一般化の検証には inferredUniversal を使う。

### GEN-01/04/05.YARV.W417

--infer-models は比較結果を入力軸ごとに確定できる場合、while と until の後方分岐を追跡する。
各反復でローカル変数を更新し、ループ終了後の比較から入力候補を作る。
例えば 2500 を5回加算した場合、12499 と 12500 の両方を Lean モデルで評価する。
入力に依存して判定できない後方分岐ではその経路の探索を止め、各入力軸の探索は4096命令以内に制限する。
探索の打ち切りからループの停止性を結論しない。候補の全入力での一致は inferredUniversal で別途検証する。

### GEN-01/04/05.YARV.W416

--infer-models は前方分岐と短絡条件の両側について、スタックとローカル変数を経路別に追跡する。
合流後の比較でも、各経路で計算された一次式の境界を入力候補にする。
入力軸ごとに最大4096命令、保留経路64件で探索を制限し、後方ジャンプは追跡しない。
到達不能な経路も候補を提案し得るため、真偽値は必ず分岐を含む nestedModel 全体から得る。
この探索は分岐の到達可能性や網羅性を証明しない。

### GEN-01/04/05.YARV.W415

--infer-models では、先頭から最初の比較までの命令を各入力について一次式として追跡する。
他の入力をゼロに固定し、代入、再代入、加減算、定数倍から求めた境界をリテラルより優先する。
例えば k = 125 * 100 の後に k -= 7 とした場合、3 * x + k ≥ n の境界に隣接する整数を選ぶ。
対象は先頭16入力までで、分岐、非線形な積、過大な中間値などは計算を打ち切る。
境界値はサンプル選択の手がかりであり、真偽は Lean で評価し、一般化は inferredUniversal で検証する。

### GEN-01/04/05.YARV.W414

--infer-models は各 match ブロックの命令列から putobject に現れる整数の絶対値（2〜1000000）を
最大16個取り出し、model_input_hints に記録する。正負の値とその前後を各入力に割り当て、
既存の例と合わせて重複を除いた最大96点で nestedModel を評価する。
例えば x + 12500 ≥ n は以前の49点では常に真だが、追加した (-12501, 0) では偽になる。
定数は入力選択にだけ使う。全ての閾値を検出する保証はなく、一般化の判定には inferredUniversal を要する。

### GEN-01/04/05.YARV.W413

アプリの Ruby コードを実行せず、発見したマッチャーの整数モデルから一般化候補を推論する。

    ruby tools/gen_nested_assign.rb --matcher-app --infer-models APP_ROOT NEW_OUTPUT_DIR

RSpec で観測できた定義には実測を使い、未観測の定義だけモデルから例を作る場合は次を実行する。

    ruby tools/gen_nested_assign.rb --matcher-app --runtime --infer-models APP_ROOT NEW_OUTPUT_DIR

従来の --runtime --infer は観測済み定義のみを集計する。--infer-models は発見した全定義を集計し、
一つでも未証明なら成功にしない。実測は samples と law、モデル由来の例は model_samples と model_law に保存する。
generalization の observed と model_only は各経路で推論を試みた定義数を示す。
モデル由来の例は Lean の nestedModel を最大96入力で評価し、OpenCode Go に入力と真偽値を送る。
例の一致だけでは成功にせず inferredUniversal で全整数入力の一致を要求する。
未実行の候補が実際に定義・実行されることや、アプリ全体の性質は証明しない。

### GEN-01/04/05.YARV.W412

通常の .rb ファイルに直接定義された独自マッチャーも実行観測と推論の対象になる。

    ruby tools/gen_nested_assign.rb --matcher-app --runtime --infer APP_ROOT NEW_OUTPUT_DIR

RSpec が読み込むファイルの実パスと生バイトの SHA-256 を照合し、ブロック位置、命令列のダイジェスト、
キャプチャ名、マッチャー名を確認する。eval の文字列はファイルの観測と分離する。
未読のコピーや内容が変わったファイルには観測を付けない。観測できない行は execution が unknown のまま残る。
通常のファイルと `eval` のどちらも、呼び出しごとに記録を確保し、同じ Fiber で真偽値の返却を確認する。
例外などで返却を確認できない呼び出しが一つでも残れば、当該定義の観測は
`unknown`（`incomplete_returns`）とし、正常に返った分だけを推論に渡さない。
例外や Fiber の中断で観測が欠けた定義は、`--infer-models` でもモデル推論に切り替えない。
`compiled_only` はコンパイルを確認し、呼び出しを観測していない場合に限る。
observedReturn は個別の戻り値、inferredInstance は候補と観測例の一致、inferredUniversal は
整数モデル上での候補とマッチャーの一致を表す。未観測の定義、ファイル読み込みの原子性、Ruby 全体の意味保存は保証しない。

### GEN-01/04/05.YARV.W411

名前付き書式のハッシュに対する独立した文の store、delete、replace を分岐ごとに追跡する。
store と delete は静的なシンボルキーを扱い、replace はハッシュ全体を置き換える。
削除した必須キーを参照した場合や、動的キー、未知の値、ブロックを含む場合は unresolved_eval とする。
更新後のハッシュとメソッドの返り値は区別し、返り値を使う式にはこの規則を適用しない。
抽出したマッチャー本体の証明はハッシュ操作や動的ディスパッチの正しさを含まない。

### GEN-01/04/05.YARV.W410

同一スコープのローカル変数に保存したハッシュに対し、独立した文として実行される merge! と update を追跡する。
既存の merge の解析を再利用し、更新後の値を分岐ごとに記録する。先に merge で作ったコピーは変更しない。
戻り値を使う式、別名経由の更新、ブロック付き呼び出し、未知の変更を挟むケースは対象外。
この処理は候補発見用であり、Hash の実装やメソッド解決の意味保存は未証明。

### GEN-01/04/05.YARV.W409

名前付き書式の引数について、ブロックなしの Hash#merge とハッシュリテラル内の ** を再帰的に追跡する。
複数の引数や連鎖した merge は左から処理し、同じシンボルキーには最後の値を採用する。
引数が未解決の場合、破壊的な merge!、競合解決ブロック、安全呼び出しは対象外。
候補は最大16件、フィールド数とネストの深さはそれぞれ最大64に制限する。
証明範囲は抽出したマッチャー本体に限り、Hash の動的ディスパッチは未証明とする。

### GEN-01/04/05.YARV.W408

名前付き書式に使うハッシュを同一スコープのローカル変数から読み取れる。
ハッシュリテラルを代入した時点の値を分岐別に保存し、元の変数の再代入とハッシュ自体の再代入を区別する。
添字更新、replace、未知の呼び出しなどで追跡できなくなった場合は unresolved_eval とする。
候補抽出の対象は文字列と整数の値に限定し、ハッシュの一般的な可変性や実行可能性は証明しない。

### GEN-01/04/05.YARV.W407

--matcher-app の候補抽出は、文字列の % 演算とレシーバーなしの format / sprintf について、
シンボルキーのハッシュリテラルを使う名前付き書式を扱う。対応する指定は %{name}、%<name>s、%<name>d、%%。
同じキーは一度だけ解決し、既存の候補数と出力バイト数の上限を適用する。
キー不足、動的な値、ハッシュ展開、幅指定などを解決できない場合は unresolved_eval とする。
未実行の候補では生成されたマッチャー本体だけを証明し、実行と動的ディスパッチは未証明とする。

### GEN-01/04/05.YARV.W406

直線上の探索で反例が見つからない場合、一次式と多項式の境界付近から二つの入力を順に動かす。
最初の入力を整数境界付近に置き、次の入力を調整して対象の多項式が厳密にゼロになる点を最大96件検査する。
例として x = n² のとき、余分な条件 x ≤ 987654 を (988036, -994) が破る。
整数解を網羅する保証はない。反例の採用には引き続き inferredCounterexample の証明を要する。

### GEN-01/04/05.YARV.W405

複数の一次式が同じ観測点でゼロになる場合、整数の消去法でそれらの値を同時に保つ方向を求める。
既存の探索で反例が見つからなければ、3入力以上を動かす方向で最大96点を追加検査する。
例として x = 3n かつ n = m を保ったまま x² ≤ 999999 を破る点を探索できる。
探索は有限で、方向の任意の組み合わせや非線形制約の網羅性は保証しない。
inferredCounterexample の証明と再推論後の inferredUniversal の証明は別に検査する。

### GEN-01/04/05.YARV.W404

W403 の探索で反例が見つからない場合、候補に含まれる一次式がゼロになる観測点からも方向を作る。
係数 a, b の入力ペアを (b, −a) の最大公約数で正規化した方向に動かし、一次式の値を保つ。
境界上の観測点が1件でも利用できる。最大96点を追加で検査し、証明済みの反例だけを再推論に使う。
複数の独立した等式を同時に保つ方向の網羅性は保証しない。

### GEN-01/04/05.YARV.W403

W400〜402 の境界探索を既定経路に統合した。実行例は次のとおり。

    ruby tools/gen_nested_assign.rb --matcher-app --runtime --infer APP_ROOT NEW_OUTPUT_DIR

通常探索が no_witness のとき、一次式、二〜四次式、複数入力を動かす直線の順に、各段階で最大96点を調べる。
探索点を直接 Lean に渡し、inferredCounterexample が証明された場合に限り再推論に利用する。
結果の law.history にある boundary_search で境界探索による反例を確認できる。
反例が見つからない場合も inferredUniversal が未証明なら成功にはならない。
GenLawBoundary.refine も同じ処理を利用する。以下の W400〜402 は統合前の経緯を記録している。

### GEN-01/04/05.YARV.W402

GenLawBoundary.refine は単一入力の探索で反例が見つからない場合、同じ真偽値を返した観測点の組から探索方向を作る。
座標差を最大公約数で割り、複数入力を同時に動かす直線上で候補の各多項式を一変数に変換する。
たとえば x = 2n を保つ直線上で、余分な条件 x² ≤ 999999 を破る点を探せる。
方向の選択は有限のヒューリスティックであり、観測点の外での真偽は inferredCounterexample による証明を要する。
既定 CLI は変更しない。

### GEN-01/04/05.YARV.W401

GenLawBoundary.refine は一次式の探索で反例が見つからなければ、他の入力を固定して二〜四次式の境界を探す。
導関数の根を含む区間で分割し、整数演算による二分探索で符号の変化と整数の零点を求める。
探索の対象は有限個の入力の組み合わせに限る。探索アルゴリズム自体の完全性は未証明。
反例と再推論結果の検証には既存の Lean 定理を使う。既定 CLI は変更しない。

W400 の追加探索では、通常の境界探索で反例が見つからないとき、モデルの
nestedMatcherTranslation の命題に現れる整数定数とその前後の値を一つの入力に
固定し、候補の多項式が別の入力についてゼロになる位置と符号が変わる位置の近傍を調べる。
例えば v + 4 >= n が v = 38761 の場合だけ厳密な不等号になる実装では、
観測例から離れた (38761, 38765) が反例となる。
定数は探索の手掛かりに限る。追加探索の点数は最大96であり、見つからない場合は
unknown のままにする。inferredCounterexample を Lean で証明できた場合のみ
その入力とモデルの結果を再推論に渡す。実行観測の記録は書き換えない。

### GEN-01/04/05.YARV.W400

真側・偽側の比較式がそれぞれ短絡評価される場合、CRuby が共通の
`leave` または代入位置へ直接分岐する形も照合する。各枝の `dup`、
条件ジャンプ、`pop` と実際の終了ラベルを確認し、`nestedMatcherTranslation`
で整数述語と命令列モデルの結果の一致を証明する。枝の途中へ飛ぶ命令を
共通の終了として扱わない。
`a && (b ? c : d)` や `a || (b ? c : d)` の右辺が比較式を選ぶ場合も、
左辺から式全体の終了位置に飛ぶ命令と、右辺を評価する前の `pop` を確認する。
右辺の分岐先と終了命令は再帰的に照合する。
左辺が比較式を選ぶ `(a ? b : c) && d` と `(a ? b : c) || d` では、
両枝が `dup` の直前で合流し、続く条件ジャンプだけが右辺を飛ばして
式全体の終了位置へ進むことを確認する。
複数の条件式を短絡演算でつなぐ場合、途中の合流先も順にたどり、
各区間を再帰的に照合する。条件分岐を含む短絡式では、命令列から結果の式を導出した後、
Lean の `Eq.trans` と `Bool.and_assoc`、`Bool.or_assoc` で元の述語との一致を示す。
同じ演算子の括弧の位置は変えられるが、項の順序や演算子は変更しない。
分岐の深さ制限や未対応の命令列により証明できない場合は `unknown` とする。

W400 の反例を使って、等号条件の下でだけ線形候補のしきい値を変更する独立 API もある。

    require_relative "lib/rails_formal/gen_boundary_proposal"
    RailsFormal::GenBoundaryProposal.refine(text, samples, arity, dir, id)

初回の候補は既定で OpenCode Go が提案する。既存の反例探索が Lean で不一致を
証明したとき、モデルの翻訳定理から入力変数と整数定数の等号を探す。反例と一致する
等号が一つなら、その条件でだけ反例の正解に届く最小の整数分だけ切片を調整する。
候補を決める手掛かりとして使うため、定理の表記を認識できない場合や条件が曖昧な
場合は通常の候補生成に戻る。単一の反例では調整後の規則の正しさは分からない。
GenNestedLaw.check で全例の照合と inferredUniversal の証明を再実行する。
最初の修正にも反例が出た場合は、等号条件を固定し、係数が 1 または -1 の
別の入力を動かして Lean モデルの出力が切り替わる位置を探す。距離を倍にする探索と
二分探索は各22回までとする。モデルが単調とは仮定せず、見つかった境界は候補生成に
だけ使う。観測例または証明済み反例に合わない場合や、出力が切り替わらない場合は
通常の提案処理に戻る。探索点は観測例に追加しない。
同一の入力変数に対する異なる等号条件は互いに排他的なので、それぞれの切片を
保持し、条件値の順にまとめる。厳しくする条件には追加の制約を課し、緩める条件は
その値の場合だけ別のしきい値を許す。既存の最大3回の試行で初回の提案後に修正できる
条件は逐次修正では最大2つ。異なる変数の等号条件を組み合わせる場合は、翻訳定理での出現順を
候補生成の手掛かりとし、先の等号が成立しない場合に限って後の規則を使う。
観測例と証明済み反例に照合し、条件が重なる入力も含めて inferredUniversal を
証明できた場合だけ採用する。探索では、ほかの等号条件が成立していない入力から
優先して試す。出現順が実際の優先順位を表すとは限らず、探索は網羅的ではない。
再提案時はそれまでの切片の修正をリセットし、
元の観測例と証明済みの反例を新しい候補にも照合する。
等号条件が最大7件あるとき、最初の証明済み反例を契機に各条件の修正案をまとめて作る。
条件に使われない変数の係数が 1 または -1 で条件が2件以下なら、定数候補も逆向きの候補もない限り逐次修正を使う。
条件に使われない変数だけでスコアを動かせない場合、調べる条件の変数だけを固定する。
先行する条件に一致する点を探索直線上で求め、連続していてもまとめて飛ばす。
最終的な証明では条件の優先順位を含む述語を使い、交点も検証する。
自由に動かせる変数の非ゼロ係数の最大公約数を刻み幅とし、ベズーの等式から入力の移動量を求める。
切片を除いたスコアを到達可能な直前の値へ切り下げ、-1000001 で偽、1000000 以上で
最初に到達できる値で真なら二分探索する。上端が 1000000 を超える場合は同じ判定を与える
範囲で切片を下限の -1000000 に収める。結果は候補生成のみに使う。探索できない場合や
観測例に合わない場合は逐次修正に戻る。非単調な実装で正しい境界を発見できる保証はない。
スコアの増加に伴い真から偽へ変わる場合は、1000000 を厳密に超える最初の到達可能な
スコアまで探索する。最初に偽となるスコアを h とし、係数の符号を反転して切片に
min(h − 1, 1000000) を使う。元の不等式との包含関係を仮定せず、条件の優先順で分岐する。
両端とスコア 0、±10^15 の探索結果が一致する条件では、定数の真偽値を候補にする。
未探索の入力だけで結果が変わる場合もあるため、観測例との一致だけでは採用しない。
候補を再生成した場合も、その候補に対する最初の証明済み反例で一括探索を試す。
Ruby の true と false は、終端の putobject 命令を Lean の TestOp.flag に変換する。
testRun は空の整数スタックで最後の命令が flag の場合に限り、その真偽値を返す。
代入のない真偽値リテラルや、整数の比較から分岐してリテラルを返す式も対象になる。
ローカル変数に保存した真偽値は整数代入と区別し、保存した時点の値を nestedReload で読み出す。
if・elsif や入れ子の三項演算子の結果を保存する場合は、各分岐の jump が同じ代入先に合流することを深さ8まで確認する。
両方の分岐が整数比較を返す場合も、条件内の branchunless が偽側へ、branchif が
真側へ直接飛ぶ短絡式も扱う。各分岐で比較式、真偽値リテラル、elsif を再帰的に照合する。共有ラベルへ飛ぶ条件は最大8項とし、dup と pop を伴う
部分式は既存のスタック照合に渡す。条件と返り値を分けて nestedChoiceCorrect で証明する。
unless などの条件で (A && B && C) || D のように演算子が混在する場合、各部分式の証明で同じ演算子の結合則を適用する。
保存した真偽値は終端の if・elsif でも参照できる。比較後に整数変数を更新しても保存した判定は変わらない。
未実行の eval から翻訳した場合、model_law はモデルについての証明を表す。実際の呼び出しを
観測していないため execution は unknown のままとし、モデルの入力例は model_samples に記録する。
整数の 0 と 1 を真偽値に変換しない。Ruby 全体の truthiness はこの規則の対象外。

単一変数の一次式の等式は、両辺の差から整数解を求め、他の等号条件と交差させて
反例探索に使う。探索対象は翻訳定理中の最大256個の decide 式、深さ24以下、
解の絶対値100万以下に制限する。単一の直接の等号条件を持つマッチャーでは、
証明した反例がこの解に一致した場合、条件内の等式または不等式を提案できる。
探索結果だけで観測値を追加したり、全称命題を証明済みとしたりしない。
最大7件は候補の論理演算の子要素数が8以下という既存の制限に合わせたもの。
単一のマッチャーを含むスイートでは、対象の翻訳証明を text として
`provider = RailsFormal::GenBoundaryProposal.for_model(text)` を作り、
`RailsFormal::GenSuiteLaw.check(root, dir, seed: 400, &provider)` に渡せる。
候補と修正履歴を保持するため、マッチャーや検証実行をまたいで同じ provider を再利用しない。
候補の採否はスイートから生成した証明対象で検証する。Ruby の内部エンコーディングを
強制するとバイナリの Lean ソースの書き込みで変換に失敗し、unknown になる場合がある。
既定の CLI はこの独立 API をまだ呼ばない。

独立 API として lib/rails_formal/gen_law_boundary を読み込み、
RailsFormal::GenLawBoundary.refine(text, samples, arity, dir, id) を呼ぶ。
引数は GenNestedLaw.refine と同じで、既定の CLI 経路は変更しない。

初回の候補が観測例に合い、通常の探索で反例を得られない場合に追加探索する。
各比較式で他の入力を固定し、残る入力について一次式になる場合に整数境界の近傍を調べる。
探索用の点は観測例に含めず、inferredCounterexample で証明できた反例だけを再推論に渡す。
例として n = 1 かつ x² ≥ low に low ≥ -1 を追加した候補は (-3, 1, -2) で破れる。
探索は有限であり、反例がないことから一般化の正しさは結論しない。
成功には inferredInstance と inferredUniversal の検証を要する。

### GEN-01/04/05.YARV.W399

短絡条件や先行代入に含まれる非負のリテラル指数（0〜128）を、ソース側で乗算に展開する。
命令列側では pow を保持し、nestedMatcherTranslation で動的な指数の非負性と述語の一致を確認する。
条件判定の前に動的なべき乗が実行される場合は、この規則を適用しない。

### GEN-01/04/05.YARV.W398

整数の代入・再代入を含む独自マッチャーで、短絡条件と指数が参照する値を代入順に復元する。
nestedMatcherTranslation は、べき乗を実行する経路で指数が非負になること、およびモデルと述語の一致を証明する。
再代入前の値への条件だけでは現在の指数の非負性を示せない場合は unknown とする。

### GEN-01/04/05.YARV.W397

`--matcher` と `--matcher-app` は、短絡評価の最後の比較で、入力の加減乗算で計算した指数を扱う。例として `n >= -1 && x ** (n + 1) >= low`、`n < 1 || x ** (2 * n - 2) >= low`、`n >= m && x ** (n - m) >= m` がある。2変数の積では、両因子が非負または両因子が非正なら、積の非負性を Lean で証明できる。

nestedMatcherTranslation は指数の計算に到達する条件から、指数全体が負にならないことを証明する。等式で固定された入力を代入して計算した指数を使う場合は、その値と固定した入力の等式も証明する。命令列側では各整数演算の種類と呼び出し情報を照合し、powerRun で実際の指数を計算する。例えば `n >= -2` では n = −2 のとき n + 1 が負になるため、この条件だけでは受理しない。

対象は W396 と同じ単一式の整数モデルで、固定値に展開する指数は0から128まで。負の指数の有理数・例外、動的なメソッド再定義、計算資源の制約は含まない。test_computed_exponents_laws は、推論用の観測例だけでは等号と不等号を区別できない場合に備え、全整数入力での一致も検査する。

### GEN-01/04/05.YARV.W396

`--matcher` と `--matcher-app` は、整数入力を指数とする式を短絡評価の最後の比較で扱う。例えば `n >= 0 && x ** n >= low`、`n < 0 || n > 8 || (x + 1) ** n >= low`、`n >= 0 && m >= 0 && x ** n >= x ** m` が対象になる。指数には match の引数またはマッチャーの引数を使える。

nestedMatcherTranslation は各条件が実際の命令列と一致することを示し、評価を打ち切る経路と次の条件に進む経路に分ける。最後の比較に進む経路では、変数を指数に使うたびに非負性を証明する。指数が特定の非負整数に等しいときは、その等式を証明してから乗算に展開できる。基数が1のときも非負性を確認し、Int.one_pow を使って簡約する。指数を別の変数に差し替えた命令列や、負の指数が到達可能な条件には proved を返さない。

この経路は単一式で、同じ種類の && または || を最大7個使う場合を対象とする。無条件の負の指数は有理数や例外になり得るため対象外。入力に応じた指数の証明は数学的な整数モデルに関するもので、巨大な整数に対する CRuby の資源制約や浮動小数への移行、演算子の再定義を含まない。AI 候補の表現は従来どおり四次までの多項式と論理結合に限られる。

### GEN-01/04/05.YARV.W395

`--matcher` と `--matcher-app` はループ外の整数式でも `**` を扱う。例えば `match { |x| x ** 2 >= low }` のように直接比較する場合と、`z = (x + low) ** 3; z >= high` のようにローカル変数に保存する場合を検査できる。整数の代入、末尾の短絡評価や条件分岐にも対応する。

PowerExpansion は構文木上で整数リテラル、ローカル変数、括弧、加減乗算からなる基数を検査し、非負の整数リテラル指数のべき乗を乗算に展開する。命令列側は W394 の呼び出し情報と指数の検査を共有する。NestedAssign.powerMatch は代入を順番に実行してから比較の両辺を powerRun で評価する。nestedMatcherTranslation は得られた判定と構文木から生成した式の一致を示す。

指数の候補は0から128までで、式の大きさや証明資源の制約も受ける。指数が負数、変数、小数の場合は unknown とする。証明対象は整数演算のモデルであり、演算子の再定義やプログラム全体の動作は含まない。test_ordinary_power_laws は推論した二乗・三乗の二つの候補について、観測例への含意と全整数入力でのモデルとの一致を検査する。

### GEN-01/04/05.YARV.W394

`--matcher-app` と単体 API の `invariant_steps: :polynomial` は、入力依存の前判定ループで累積する式に `(i + c) ** 3` のような整数のべき乗を使える。単位増減するカウンターと累積変数を各回で1回ずつ更新する。指数は0から128までの整数リテラルを受理候補とし、既存の式のサイズ、係数の展開量、Lean の証明資源の制限も適用する。

Ruby の構文木側は基数を整数式として検査してから乗算に展開する。CRuby 3.4 の命令列側は `opt_send_without_block` のメソッド名、呼び出しフラグ、引数数、直前の整数リテラルを照合する。NestedAssign.powerRun はスタックから指数と基数を取り出し、負の指数では none を返す。powerValue_eq_pow は任意の整数の基数と自然数の指数で、反復乗算が Lean のべき乗に一致することを示す。更新後の状態を nestedPairExit と nestedMatcherTranslation で検証する。

対象は組み込みの整数演算である。再定義された演算子、変数や負数を指数とする場合、ループ外の一般のべき乗式、CRuby の資源上限や巨大整数演算での浮動小数への移行は証明範囲外。test_power_inferred_candidates は OpenCode Go が推測した更新前後の三乗和を、四次式が平方になることを使って独立に証明する。

### GEN-01/04/05.YARV.W393

`--matcher-app` と単体 API の `invariant_steps: :polynomial` では、単位増減する整数カウンターの多項式を累積できる。従来の `:quadratic` は二次式までを扱う。入力から決まる定数項・係数、加減算、乗算、カウンターの更新順序を扱い、累積値に依存する増分は拒否する。

三次以上の増分 f について、Ruby は各単項式の差分を最高次から順に消去し、有理数の分母の最小公倍数を取って整数係数の多項式 P と倍率 m を生成する。Lean が m ≠ 0 と任意の整数 i に対する P(i + d) − P(i) = m × f(i) を検査する。d はカウンターの増減幅である。NestedAssign.polynomialExit は反復回数に関する帰納法で、累積値の変化が (P(終了値) − P(初期値)) / m であることを証明する。生成した P の次数を改変すると差分の証明が成立しない。

この定理に次数の上限はない。実装では既存の式の大きさの制約に加え、積の係数展開と P の構築でそれぞれ 65,536 バイトを目安に展開を制限する。上限超過や証明の失敗は unknown とする。Ruby のべき乗命令そのものはこの変更に含まない。AI 候補の形式は従来どおり四次までであり、test_inferred_cube_sum_candidates では三乗和に対する二つの四次式を独立に証明する。

### GEN-01/04/05.YARV.W392

`--matcher-app` はカウンターの二次式の累積を検査する。単体 API は `invariant_steps: :quadratic` で有効にする。従来の `:series` では二次式を一次式と認めない。例えば `a += i * i` や `a -= (i + c) * (i - 1)` を扱える。入力 c は反復中に一定とする。

加減算と乗算を係数に分解し、カウンターを先に更新する場合は更新後の値を代入する。nestedPairExit では、任意のカウンターと累積値に対し、命令列が計算する増分が二次式に一致することを確認する。NestedAssign.sixSum は初期値と増減方向を含む総和の6倍を整数式で表す。NestedAssign.quadraticExit は、この式が各反復で増分の6倍だけ変化することから、pairRun の終了時の両変数を帰納法で証明する。

乗算で次数が2を超える式や累積値を読み取る増分は、この経路では unknown になる。OpenCode Go が推測した更新前後の平方和の三次式は test_square_sum_inferred_candidates に保存した。各観測例への含意と NestedAssign.squareSumFacts を使った独立の全称証明を区別し、自動全称証明が通らない場合の unknown は維持する。

### GEN-01/04/05.YARV.W391

`--matcher-app` と単体 API の `invariant_steps: :series` は、等差数列の各項がカウンターの一次式になる場合を扱う。例えば `a += 2 * i + c`、`a -= c - i`、`a += i * c` の c は入力ごとに変えてよい。反復中に c が一定であることが必要になる。

各回でカウンターを更新する順序と加減の符号を含めて増分を f(i) とする。f(0) を切片、f(1) − f(0) を傾きの候補とし、任意の i、累積値、入力について命令列の更新がこの一次式と一致することを nestedPairExit で証明する。0 と 1 で i に一致する i² も、この検査では一次式として受理されない。累積値を右辺から読む式は対象外とする。

NestedAssign.affineSeriesExit は、初期カウンター s、増減幅 d、反復回数 n に対し、累積値の変化が「傾き × (n × s + d × (n² − n) / 2) + n × 切片」になることを帰納法で証明する。カウンターの更新が先の場合はその影響を切片に含める。AI の候補に対する自動全称証明が unknown でも、保存した候補を seriesBounds と二乗のゼロでの値を使って独立に検証できる場合がある。

### GEN-01/04/05.YARV.W389

`--matcher-app` はカウンターを累積値に直接加減する前判定ループも調べる。単体 API では `invariant_steps: :series` を指定する。従来の `true` は反復中に一定の加減量だけを対象とする。

初期値 i、増減幅 d（1 または −1）、反復回数 n とする。カウンターを更新する前に加算する場合、累積値の増分は n × i + d × (n² − n) / 2 となる。更新後に加算する場合は i を i + d に置き換える。減算では増分の符号が反転する。NestedAssign.seriesExit は pairRun の反復回数に関する帰納法でこの式とカウンターの終了値を示す。nestedPairExit は命令列から得た判定と更新を任意のカウンター・累積値について照合する。更新順序を入れ替えた別の命令列ではこの照合が成立しない。

実行例に合う候補でも、自動証明で二次式を扱いきれなければ unknown となる。test_series_inferred_candidates_with_bounds は OpenCode Go が推測した2候補を保存し、NestedAssign.seriesBounds を明示的に使って candidateSeries を独立に証明する。自動判定の結果は書き換えない。カウンターを含む一般の式や累積値自体に依存する加減量は対象外。

### GEN-01/04/05.YARV.W388

`--matcher-app` は反復中に値が変わらない整数式を累積値に加減するループも検査する。単体の Ruby API では `GenNestedMatcher.check(source, dir, invariant_steps: true)` で有効にする。既存の単体 API の既定値と `--matcher` は W387 の範囲を維持する。

例えば `i = 0; while i < c; a += b; i += 1; end; a >= c` では、a の初期値を x とすると、c が正なら x + c * b >= c、それ以外は x >= c となる。加減する式を元の入力だけで表せることを確認し、各反復のカウンターと累積値を表す仮の引数は許さない。nestedPairExit は任意のカウンターと累積値で命令列の更新が一致することを要求する。nestedMatcherTranslation では反復の有無で場合分けし、減算は距離の符号を反転した積へ書き換えて Lean で等式を証明する。

`a += i` や `a += a` はこの証明の対象外。AI の候補が観測例に合致しても、境界の取り方や積の表現の違いで全称命題を証明できなければ unknown のままとする。

### GEN-01/04/05.YARV.W387

入力によって反復回数が変わる前判定ループで、カウンターと累積値を別々の整数ローカルに保持できる。例えば `i = 0; while i < low; a += 3; i += 1; end; a >= high` で a の初期値が x なら、終了時の判定は `x + 3 * [low, 0].max >= high` になる。

NestedAssign.pairRun は各回で判定と両方の更新を評価する。更新は命令列の順に実行し、途中で評価に失敗した場合や反復予算が不足した場合は none を返す。pairExit は境界までの距離の正の部分を反復回数として、両方の終了値を帰納法で証明する。nestedPairExit は初期状態、継続条件、更新、距離の減少を個別の命令列に照合し、nestedMatcherTranslation は終了後の比較まで検証する。

対象はカウンターの単位増減、累積値への整数リテラルの加減、両変数に依存しない境界、ループ直後の整数比較。更新順序はどちらでもよい。累積量が入力に依存する場合、累積値を境界に使う場合、終了性を確認できない場合はこの経路では unknown とする。

### GEN-01/04/05.YARV.W386

前判定ループで、整数カウンターが入力に依存する境界まで 1 ずつ増減する場合を扱う。例えば `a = x; while a < low; a += 1; end; a >= high` では、終了値が max(x, low) であることを証明する。減少する場合は min を使う。until は継続条件を反転して照合する。

NestedAssign.countRun は継続条件と更新を命令列から評価し、反復可能な回数を使い切っても条件が真なら none を返す。countUp と countDown は、境界までの距離以上の回数があれば終了値を返すことを帰納法で示す。nestedCounterExit は各命令列で初期値、任意のカウンター値での判定と更新、必要な回数を検証する。nestedMatcherTranslation は最終比較とソースから導いた判定の一致を証明する。

この経路には反復回数の固定上限を設けない。対象はカウンターに依存しない整数境界、単一の += 1 または -= 1、ループ直後の整数比較である。入力依存の複数変数更新や、単調に境界へ近づくことを確認できない場合は unknown とする。W384、W385 の定数回の展開には従来の上限を適用する。

### GEN-01/04/05.YARV.W385

`begin … end while` と `begin … end until` の後判定ループでは、CRuby の最初の jump が本体先頭、次の jump が条件判定を指すことを照合する。前判定では両方が条件判定を指す。例えば `i = 3; begin; a += b; i += 1; end while i < 3` は、最初に a と i を更新してから 1 回だけ判定して終了する。

各書き込みを nestedJoin{番号}Slot{番号}、各継続・終了判定を nestedLoopGuard{番号}、展開した経路の最終結果を nestedMatcherTranslation で照合する。W384 と同じ上限を適用する。入力に依存する反復回数、例外処理を含む begin、終了を確認できない反復は unknown とする。

### GEN-01/04/05.YARV.W384

前判定の while / until で、入力に依存せず継続条件を計算できる整数ループを扱う。例えば `i = 0; while i < 3; a += b; i += 1; end` は 3 回の継続と 1 回の終了を検証する。CRuby の入口、条件判定へのジャンプ、本体先頭への戻り先、分岐の向き、終了時のスタック操作を照合する。

nestedLoopGuard{番号} が各判定時点でソースの条件式と命令列の評価を同じ真偽値に照合し、nestedJoin{番号}Slot{番号} が実行した各書き込みの値を証明する。nestedMatcherTranslation は展開した経路の最終判定を証明する。0 回で終了する場合は本体の実行結果を主張しない。

本体は整数の直線的な代入に限る。条件の定数計算は絶対値のビット長 256 以下、経路上の書き込みは初期化等を含め 32 回まで、条件と書き込みの検証は合計 128 件まで。入力依存の継続条件、後判定ループ、上限超過は unknown とし、非停止の証明とは区別する。

### GEN-01/04/05.YARV.W383

整数ローカル変数の更新を含む連続した if、入れ子の if / unless、elsif、else の省略に対応する。Prism の分岐ごとに両経路へ後続の文をつなぎ、CRuby の前方ジャンプをたどる。たとえば `if a < b; a += c; end; if a > c; a -= b; end; a >= 0` の 2 番目の条件は、最初の分岐ごとの a で評価する。複数経路が同じラベルに合流しても各経路の状態を区別する。

nestedJoin{番号}Slot{変数番号} は経路を展開した後の各整数書き込みの直後に値を照合する。nestedMatcherTranslation は nestedChoiceCorrect を各分岐に適用して最終判定を証明する。展開後の分岐は最大 31 個、書き込みは経路ごとに 32 回、全経路を合わせた値の照合は 128 件まで。後方ジャンプ、重複ラベル、未照合の命令、上限超過は unknown とする。ループや外部への副作用は対象外。

### GEN-01/04/05.YARV.W382

整数比較を条件にした if / unless の両側で整数ローカル変数を更新し、合流後に共通の計算と比較を行う形を扱う。たとえば `if a < 0; a += b; else; a -= b; end; a >= c` では、Prism の構文木から条件と両経路の式を取り出す。CRuby 側では条件分岐、else の位置、jump の合流先、各経路の書き込み先と順番を照合する。

nestedJoin{経路番号}Slot{変数番号} は各経路で更新した変数の合流直後の整数値を証明する。後続の代入でその値が上書きされても検査する。nestedMatcherTranslation は両経路の共通処理後の判定とソース由来の式の一致を証明する。対象は分岐 1 個、明示的な else、両側に 1 個以上の整数代入、単純な比較条件と最終比較に限る。任意の制御フローや外部への副作用は含まない。

### GEN-01/04/05.YARV.W381

整数と真偽値のローカル代入を交互に実行できる。たとえば `before = a >= b; a += c; after = a >= b; before && after` では、before が更新前の整数を、after が更新後の整数を参照する。保存した真偽値には、その時点で実行済みの整数更新の数を記録する。同じスロットを整数で上書きした場合も、上書き前に別の変数へコピーした真偽値は保持する。

nestedUpdatesValid は全整数入力で整数更新が最後まで定義されることを示す。nestedMatcherTranslation は各読み出し時点のモデルとソースから抽出した式の一致を示す。対象は最大 32 個の代入文（真偽値の代入は最大 8 回）で、整数更新は直線的な加減乗算とコピーに限る。分岐内での整数更新や外部への副作用は対象外。

反例探索では従来の近傍候補の先頭 64 点を優先し、その後に観測入力の各成分を 2 倍した候補と残りの近傍候補を入れ、重複を除いて最大 96 点を調べる。範囲外判定に対する二次式の誤った一般化を回帰テストに加えた。探索が不発でも正しさを推定しない。

### GEN-01/04/05.YARV.W380

真偽値の判定に先立つ整数のローカル代入、再代入、+=、-=、*= を扱う。多重代入は省略できる。たとえば `score = x; score -= low; limit = high; limit *= 2; score >= limit` では命令列の順番で整数スロットを更新する。

NestedAssign.intRun は各右辺を整数スタックで計算し、updateInts は直前の局所変数を使って更新を順に適用する。matcherInts は最終状態から判定を行う。未初期化スロットの参照、範囲外の書き込み、スタックの過不足は none となる。nestedMatcherTranslation が対象の命令列とソース由来の式の一致を全整数入力で証明する。真偽値を保存した後の整数更新や、算術演算子の再定義はこのモデルの対象外。

### GEN-01/04/05.YARV.W379

多重代入後の真偽値の代入について、右辺を代入直前の変数の値で解釈してから、保存先の参照を新しい値に更新する。たとえば `old = ok; ok = ok && b < c` では old は更新前の値を保持する。条件式のガードと両分岐、短絡評価、別変数へのコピーでも同じ規則を使う。Lean の let は代入ごとに異なる名前を持つ。

最大 8 回の保存に対応する。最終結果から参照されない代入、真偽値の整数演算への流用、展開した証明手順が 512 を超える場合は unknown とする。nestedMatcherTranslation は個々の証明対象で命令列とソース由来の判定結果を照合し、任意の Ruby メソッドの副作用やコンパイラ全体の正しさは主張しない。

### GEN-01/04/05.YARV.W378

分岐で選んだ真偽値を保存した後、別の整数比較を評価してからその値を参照できる。たとえば `ok = a < 0 ? a >= b : a <= c; ordered = b <= c; (ordered && ok) || (a == 0 && ok)` では、Lean の let で保存値を一度ずつ定義し、2 か所の ok が同じ定義を参照する。nestedReloadCorrect は読み出しごとに同じスロットとの一致を要求する。

最初の分岐結果を含めて最大 8 個の異なるローカル変数に対応する。後続の代入は先に保存した真偽値に依存しない純粋な整数比較に限る。全保存値を末尾の短絡式で参照する必要がある。スロットの上書きや真偽値を整数として使う命令列は受理しない。

### GEN-01/04/05.YARV.W377

多重代入後に `ok = a < 0 ? a >= b : a <= c; ok && b < c` のように、合流した真偽値をローカル変数に保存して直後に読み出す形を扱う。条件分岐の転送先、通常経路の jump と保存直前の合流ラベル、保存先と読出元のスロットを照合する。最後の式は保存した値そのもの、またはその値から始まる短絡評価に対応する。

Lean の nestedChoiceCorrect で選択した真偽値について、nestedReloadCorrect で同じスロットからの即時読出しが値を保つことを証明する。読出しまでの別命令、保存値の複数回の参照、任意の状態更新や副作用の意味保存は対象外。

### GEN-01/04/05.YARV.W376

多重代入の後に置いた三項演算子、if、unless、elsif で、各分岐が整数比較の真偽値を返して leave で終了する形を扱う。分岐命令の向きと転送先を読み、通常経路の末尾が leave であることを確認する。入れ子は 8 段までとし、転送先がない場合やラベルの重複は拒否する。

Lean の nestedChoice は選んだ側だけを評価する。nestedChoiceCorrect によって、条件と両分岐を独立に照合したうえで、ソースから抽出した論理式との一致を nestedMatcherTranslation で証明する。分岐後に合流して代入や副作用を実行する一般の制御フローはこの証明の対象外。

### GEN-01/04/05.YARV.W375

W374 の短絡評価で、式の途中にある合流先にも対応した。たとえば `(a >= b && a <= c) || a == 0` では最初の比較が偽でも最後の等値比較を行う。分岐ごとに左辺・命令・転送先を記録し、対応するラベルで内側から条件を組み立てる。同じラベルを共有する分岐はまとめて閉じる。生成する Lean 証明は、この木の各節で nestedAndCorrect または nestedOrCorrect を適用する。

最大 8 個の純粋な整数比較を対象とする。分岐の交差、後方への転送、重複ラベル、空の右辺は拒否する。AI 候補との全称証明は真偽値の一致を扱い、副作用を伴う評価順序の同値性は保証しない。

### GEN-01/04/05.YARV.W374

多重代入後の整数比較を結ぶ `&&` と `||` について、CRuby の dup、branchunless または branchif、pop の並びと共通の終端ラベルを照合する。最大 8 個の比較を扱う。生成した Lean モデルは右辺の評価を遅延し、左辺で結果が確定したときは右辺を呼ばない。各比較は同一の局所変数に対する純粋な読み取り・整数演算に限る。途中のラベルへ飛ぶ分岐や右辺の副作用は対象外。

`nestedAndCorrect` と `nestedOrCorrect` を使い、命令列から構成したモデルがソース由来の述語と一致することを `nestedMatcherTranslation` で証明する。AI 候補は `{"and":[条件,条件]}` と `{"or":[条件,条件]}` を各 2〜8 子、深さ 3 まで組み合わせられる。全称証明と個別例の確認は W371 と同じ。

### GEN-01/04/05.YARV.W373

`--matcher-app --runtime --infer` は従来の線形しきい値に加え、整数多項式が 0 に等しい候補（eq）と 0 以上の候補（ge）を扱う。例として `{"eq":[[1,0],[-1,1,2]]}` は入力 0 が入力 1 と入力 2 の積に等しいことを表す。各項は係数と 0 始まりの変数番号列から成り、同じ番号を繰り返せる。係数は絶対値 100 万以下の整数、次数は 4 以下、項数は 1〜32 とする。変数番号と演算を検査してから Lean 式を生成する。

全称証明では積の順序や括弧の違いを交換則・結合則で処理する。任意の非線形整数式の判定は保証しない。観測値に一致しても全称証明がなければ proved にはしない。

### GEN-01/04/05.YARV.W372

`--matcher-app --runtime --infer` で観測例に一致した候補の全称証明が unknown の場合、重複を除いた整数入力を辞書順に並べ、各座標の ±1 を優先して最大 96 点を調べる。Lean の `inferredCounterexample` がモデルと候補の異なる返り値を証明した場合だけ、その入力とモデルの出力を追加して最大 2 回再推論する。元の RSpec 観測値は変更せず、以前の候補、反例、証明ファイルを law.history に残す。反例が見つからなくても全称証明がなければ unknown のままとする。

### GEN-01/04/05.YARV.W371

`ruby tools/gen_nested_assign.rb --matcher-app --runtime --infer APP_ROOT NEW_OUTPUT_DIR` は RSpec を実行し、W370 で照合できた eval 内のマッチャーについて、整数入力・捕捉値・真偽値の組を OpenCode Go に送信する。外部送信可能なデータを含む信頼済みアプリで使う。候補は定数項から始まる整数係数列（各絶対値は 100 万以下）で、線形式が 0 以上なら真とする。

`inferredInstanceN` は観測例との一致を、`inferredUniversal` は全整数引数について `nestedMatcherTranslation` のモデルとの一致を証明する。観測例だけに合う候補や観測がない場合は unknown。generalization は観測した対象に限り、未実行コードやアプリ全体の正しさは保証しない。

### GEN-01/04/05.YARV.W370

`--matcher-app --runtime` は、照合できた eval 内のマッチャーのブロック開始時に実引数と捕捉変数を取得し、Fiber ごとに呼び出しと戻りを対応付ける。整数の入力列と真偽値の組を samples に保存する。整数以外を含む入力列は null とし、整数モデルの証明を適用しない。

observation_check の証明ファイルでは nestedMatcherTranslation を各入力に適用し、observedReturnN でモデルの結果と観測した戻り値が一致することを示す。証明には実行前に生成した命令列モデルを使う。観測がない候補に実行時の証明を付けない。実行記録が真正であることや、全実行で同じメソッドが選択されることは証明しない。

### GEN-01/04/05.YARV.W369

`ruby tools/gen_nested_assign.rb --matcher-app --runtime APP_ROOT NEW_OUTPUT_DIR` は実際にアプリの RSpec を実行する。信頼できるテスト環境で使う。--runtime を省くと静的な候補の解析だけを行う。

CRuby の script_compiled から得た文字列の SHA-256、ブロック位置、命令列のダイジェスト、外側のローカル変数表を照合する。対応した命令列だけを対象に b_return を監視し、マッチャー名と matches? が一致したときの真偽値を returns に記録する。returned は真偽値の戻りを観測したこと、compiled_only はコンパイルを観測したが該当する真偽値を観測しなかったことを示す。観測なし、候補の重複、RSpec の失敗時は execution を unknown とする。

観測は文字列とブロック単位であり、呼び出し元の一意性、未観測の分岐が到達不能であること、実行時の全入力に対する意味保存は証明しない。候補ごとの Lean の status と実行時の execution は別々に記録する。

### GEN-01/04/05.YARV.W368

`--matcher-app` は、既存の GenSourceAudit が eval、class_eval、module_eval、instance_eval の文字列から抽出した候補も走査する。リテラル、分岐から得た複数候補、入れ子の候補をアプリコードの実行なしで解析し、候補ごとに W366 の nestedMatcherTranslation を生成する。eval_site に呼び出しの種類、位置、親ソースの SHA-256 を残し、sha256_source は候補文字列そのものに対して計算する。

判定式が proved でも execution と dispatch は unknown のままとする。実行時の binding や候補集合の網羅性は証明しない。未解決の呼び出し、列挙の打ち切り、構文エラーを errors に記録し、部分的な検出を全件成功とは扱わない。

### GEN-01/04/05.YARV.W367

`ruby tools/gen_nested_assign.rb --matcher-app APP_ROOT NEW_OUTPUT_DIR` は、アプリの Ruby ファイルから RSpec::Matchers.define の直接呼び出しを探し、W366 の証明を定義ごとに生成する。通常の監査と同様に vendor、tmp、node_modules、log、coverage 配下とルート外のファイルを除外する。アプリは実行しない。ファイル全体をコンパイルし、ブロックの開始・終了行と列で命令列を対応付ける。

report.json にはファイル、行、列、名前、元ファイルの生バイトの SHA-256、証明結果を記録する。対象が空、動的な名前、解析失敗、未対応の定義がある場合は全件成功としない。終了コード 0 は検出した定義が 1 件以上あり、全件でブロックの返り値を証明できた場合に限る。別名や動的生成を含む定義の完全な検出、実際の呼び出し先、アプリ全体の正しさは保証しない。通常の監査にはまだ統合していない。

### GEN-01/04/05.YARV.W366

`ruby tools/gen_nested_assign.rb --matcher SOURCE.rb NEW_OUTPUT_DIR` は、単独の RSpec::Matchers.define の match ブロックを対象とする。例えば `RSpec::Matchers.define(:probe) { |lo,hi| match { |x| a,(b,c)=x,[lo,hi]; a-b >= c*2 } }` を検査できる。

Prism から抽出した判定式と、ブロックの命令列を復号して Lean で評価した結果を比較する。getlocal_WC_0 と getlocal_WC_1 の参照先を区別し、多重代入後は空のスタックから加減乗算と整数比較を実行する。nestedMatcherTranslation は任意の整数入力と整数の捕捉値について返り値が一致することを示す。Ruby による命令の復号、演算子の再定義、RSpec の呼び出し経路、アプリ全体の意味保存は証明範囲外。通常の監査とは独立した CLI である。

### GEN-01/04/05.YARV.W365

`ruby tools/gen_nested_assign.rb SOURCE.rb NEW_OUTPUT_DIR` で、単一のメソッドに対する多重代入の変換を検査する。例は `def f(x,y,z); a,(b,c)=x,[y,z]; [a,b,c]; end`。入力は必須の整数引数、右辺はローカル変数の読み取りと明示した配列、最終式は読み取った値の配列に限定する。アプリのメソッドを実行せず、Prism から全ローカル変数と戻り値の式を構築する。

別に CRuby が生成した getlocal_WC_0、setlocal_WC_0、newarray、swap、opt_reverse、expandarray（フラグ 0、要素数一致）、leave を Lean の NestedAssign.run で実行する。生成する nested_translation.lean の nestedTranslation は、任意の整数引数に対してこのモデルの最終状態と戻り値が抽出式に一致することを示す。report.json に入力と証明の生バイトの SHA-256 を保存する。終了コード 0 はこの範囲での proved に限る。

Ruby 側の構文解析と命令の復号、実際の VM とモデルの対応、任意のプログラムに対するコンパイラの正しさは未証明。独立 CLI であり、マッチャーのブロック全体にはまだ適用していない。

### GEN-01/04/05.YARV.W364

独自マッチャーと satisfy の述語抽出で、`a, (b, c) = x, [y, z]` のような入れ子の多重代入を扱う。各階層で左辺と明示された配列の要素数が一致し、全体の代入先が重複しないローカル変数 2～32 個の場合に限る。すべての右辺を更新前の環境で解析し、未使用の要素も確認する。暗黙の to_ary、splat、捕捉変数の書き換え、未対応の副作用は除外する。

joint_realization で候補モデルと抽出した期待値の同時成立を検査する。入れ子を分配する CRuby 命令の意味保存とアプリ実装との同値性は未証明。

### GEN-01/04/05.YARV.W363

match と satisfy の述語抽出で、異なるローカル変数 2～32 個への多重代入を扱う。右辺に同じ数の式が明記されている場合、全式を代入前の環境で評価してから左辺をまとめて更新する。引数や捕捉変数の変更、分配先の重複、個数の不一致、入れ子の分配、splat は対象外。

2 変数を交換する独自マッチャーで rawTranslation0 による命令列の変換と joint_realization による期待値の同時成立を確認した。3 変数以上の述語抽出にこの命令列の証明を適用できるとは限らない。アプリ実装との同値性は未証明。

### GEN-01/04/05.YARV.W362

match と satisfy の述語抽出で、初期化済みの整数ローカル変数に対する +=、-=、*= を扱う。右辺は更新前の環境で評価し、更新後の式を後続の判定に使う。引数や捕捉変数の更新、未初期化の変数、整数以外の値、式展開の上限超過は除外する。

独自マッチャーの整数演算を含む例について、既存の rawTranslation0 で命令列の変換を検査し、実際の RSpec と比較した。joint_realization は候補モデルで各期待値が同時に成立することを示す。アプリ実装との同値性は未証明。

### GEN-01/04/05.YARV.W361

Ruby 3.4 以降で、Prism が ItParametersNode と ItLocalVariableReadNode と判別する satisfy の暗黙引数を、検査対象の整数として式に変換する。外側のローカル変数 it、it()、self.it は暗黙引数として扱わない。ローカル代入や末尾の next と組み合わせた場合も既存の述語解析を使う。

Ruby 3.4.13 と rspec-expectations 3.13.6 の実測では、入力 3 のとき satisfy の it は 3、独自マッチャーの match と match_when_negated の it は [3] だった。後者を同じ整数として変換することはできないため、引き続き未対応とする。joint_realization はモデル上での期待値の同時成立を示し、Ruby 実装との同値性までは示さない。

### GEN-01/04/05.YARV.W360

RSpec の match、match_when_negated、satisfy で末尾の next に単一の式が渡された場合、その式をブロックの返り値として抽出する。既存の式解析が扱える範囲に限定し、引数なし、複数値、splat、break、return、未対応の副作用を含む式は除外する。

直接比較を返すマッチャーでは、Ruby の実行結果と Lean の translationN、期待値の同時成立を示す joint_realization を照合した。ローカル変数への代入後に next を使う場合、述語の抽出は可能だが、CRuby が leave の後に出力する putnil と leave を含む命令列の変換は unknown のままとする。任意の Ruby コードとの意味保存は未証明。

### GEN-01/04/05.YARV.W359

`require "rails_formal/gen_trim_replay"` の後、`RailsFormal::GenTrimReplay.check(root, scan)` で GenSourceAudit の抽出結果をディスク上の Ruby ファイルから再現できるか確認する。scan には GenAudit と同じファイル集合を同じ順で読み込んだインスタンスを渡す。ファイル一覧と生バイトの SHA-256 を照合し、Prism で再解析する。メソッドのファイル名と開始・終了バイト位置をキーに、共有コンテキストや before の履歴を含む全行を比較する。再解析時にアプリコードを実行しない。

一致時の matched は抽出の再現性だけを示す。例が空、ファイル変更、解析失敗、行の不一致などは unknown とする。同じ抽出器の誤りや照合後の変更は検出できない。現時点では独立呼び出し用であり、通常の監査と AI 推論では自動実行されない。

### GEN-01/04/05.YARV.W358

各演算が完了するまでに発生した読み書きの件数を hook_clock に記録する。件数が c の演算は、0 始まりのイベント c より前にあり、参照できる読み取りは番号が c 未満のものに限る。同じ件数の演算同士は hook_operands の順で区別する。

Lean の trimOrderN は件数の単調性と上限、読み取りから演算、演算から後続の演算、値の生成から書き込みまでの順序を検査する。TrimHookLogic.orderedBound は各先頭要素が指定範囲内にあることを示す。依存関係は Ruby が抽出するため、記録全体と元の Ruby ソースの対応や、別スレッドとの実行順序は未証明。

### GEN-01/04/05.YARV.W357

before 内の演算の入力を評価順に hook_operands に保存する。各入力は読み取りイベント、先に完了した演算、または単純値を参照する。let の再利用時は最初の評価で得た参照を使う。短絡で省略した右辺は記録しない。複合代入では右辺の評価に先立って左辺を読み取る。

Lean の trimOperandsN は、参照先の値と各演算の入力を順序も含めて照合する。if と unless の述語には TrimHookLogic.truth を適用する。参照の解決は Ruby が行う。参照自体のソースとの対応や、演算と読み取りの間の時系列全体は未証明。

### GEN-01/04/05.YARV.W356

before の各書き込みに対応する値の出所を hook_sources に記録する。演算は hook_arithmetic、hook_logic、hook_conditions の該当する記録を位置で参照する。同じ演算が複数回現れても別々に扱う。インスタンス変数の直接コピーは直前の読み取りを参照し、それ以外の単純値は scalar として保存する。短絡代入で右辺が省略された場合、書き込みは発生しない。

Lean の trimWritesN は、参照先から得た値の列と hook_events の書き込み値の列が一致することを示す。参照の解決は Ruby 側で行う。各演算への入力の由来、scalar の正しさ、参照とソースコードの対応は未証明であり、記録全体を整合するように改変した場合の検出は保証しない。

### GEN-01/04/05.YARV.W355

before 内でのインスタンス変数の読み書きを順に hook_events に保存する。各要素は変数名、直前の値、新しい値の順で、直前の null は未設定、新しい値の null は読み取りを表す。Ruby の nil はタグ付きで区別する。短絡代入で右辺を省略したときは読み取りだけを記録する。

Lean の trimStoreN は空の状態から TrimHookLogic.replay で記録を再生し、各読み取りと書き込み前の値、最終状態 hook_final、直接引数に使った変数 hook_inputs の値を照合する。証明は抽出した記録に対するもの。Ruby ソースとの対応、右辺の計算結果と書き込みの対応、ヘルパーを経由した引数の由来は未証明。

### GEN-01/04/05.YARV.W354

RSpec の before で既に値が確定したインスタンス変数について、`||=` と `&&=` の右辺を Ruby と同じ条件で評価し、結果を後続の処理に引き継ぐ。Lean は各演算を `||` と `&&` に展開した記録について、右辺の有無と結果を検査する。代入先の同一性や変数の更新全体は証明していない。初期値が不明な場合や必要な右辺の解析に失敗した場合は候補を生成しない。

### GEN-01/04/05.YARV.W353

RSpec の before 内で明示した nil をタグ付きの値として記録する。Lean の TrimHookLogic.nilNotSkipped と rhsPresence により、nil と未評価の右辺を区別する。nil?、否定、等値・不等値、短絡評価を各記録について照合する。未初期化の変数と解析できない式は unknown のままにする。対象メソッドに nil を渡す例や、nil を期待する例は対象外とする。

### GEN-01/04/05.YARV.W352

before で整数と真偽値を対象に &&、and、||、or、!、not を扱う。論理積と論理和では左辺の真偽に従って必要なときだけ右辺を評価し、選択したオペランドの値をそのまま返す。例えば 0 || raise は0を返す。nil は未対応であり、必要な値を決定できないときはフックの結果を採用しない。
hook_logic は左辺、演算子、評価した右辺、結果を記録する。右辺を評価しない場合は null を使う。TrimHookLogic.rhsPresence は整数・真偽値のモデルで正常な遷移に右辺が存在する条件を証明する。trimLogicN_M で個別の遷移と戻り値を検算する。Ruby の副作用や評価順全体の意味保存は保証しない。

### GEN-01/04/05.YARV.W351

before 内の if、elsif、else、unless、後置条件、三項演算子で選択された文を解析する。整数比較は <、<=、>、>=、==、!= を扱い、条件に使う整数は0を含め真とする。未選択の枝は評価しない。条件を解決できない場合や選択した文が未対応の場合は、フックの変数値を期待値の抽出に使わない。
hook_conditions に比較と分岐の判定を記録する。trimConditionN_M は具体的な整数比較と真偽値の判定を Lean で検算する。計算・比較・分岐は合わせて最大128回。個別の判定の証明は、Ruby の条件式からの変換やフック全体の意味保存を保証しない。

### GEN-01/04/05.YARV.W350

before の右辺では整数の加減乗算と括弧、インスタンス変数への +=、-=、*= を扱う。例ごとにフックを先頭から解析し、参照した let の値を初回の計算時に保持する。式の深さは32まで、計算は128回まで、各整数の絶対値は256ビット以内に限る。未初期化の変数、真偽値の算術、未対応の演算を含む場合は計算値を採用しない。
hook_arithmetic に各計算の左辺、演算子、右辺、結果を記録し、trimHookN_M で各整数等式を検算する。trimExpectationN と同じ Lean ファイルで検査する。等式の検算は Ruby の演算子の再定義、フックの実行順、変数の参照関係の意味保存を証明するものではない。

### GEN-01/04/05.YARV.W349

before、before(:each)、before(:example) でインスタンス変数に代入した整数・真偽値を期待値の抽出に使う。フックは親から子へ、同じグループでは共有コンテキストを含め登録順に扱う。各例のグループで解決した let のリテラル値と、代入済みのインスタンス変数からのコピーを扱う。before_hooks は参照したフックのファイル、SHA-256、行番号を記録する。
フィルター付きのフック、before(:all)、around、動的な右辺などで値が確定しないときは親の変数値で代用しない。例内で直接インスタンス変数を書き換える場合もフックの値を採用しない。RSpec のフック実行や任意の副作用は証明していない。

### GEN-01/04/05.YARV.W348

shared_context と include_context を介して、別ファイルの let と subject を各例で解決する。コンテキストの本体は let、subject、include_context からなるものを対象とする。必須引数へ整数・真偽値を渡せる。入れ子の参照、子グループでの上書き、表から生成したグループ、共有例からの参照にも対応する。contexts に適用した定義と呼び出しのファイル、SHA-256、行番号を記録する。
同じスコープで重複したヘルパーは解決しない。参照先が不明、循環、引数不一致、フックを含む場合はそのグループを展開せず、親の値で代用しない。1グループあたり深さ16、展開256回まで。メタデータに基づく自動適用、フックの副作用、動的な登録順序は証明範囲外である。

### GEN-01/04/05.YARV.W347

共有例から別の共有例を呼ぶ際に、必須引数の値を参照先へ引き継ぐ。include_chain は外側から順に呼び出し元の path、sha256、line を記録する。include_path などは最初の呼び出し元、spec_path などは期待値を書いたファイルを示す。
同じ定義を別々の経路から利用する場合は各経路を残す。現在の経路内で同じ定義を再訪した場合、参照先を解決できない場合、または最初の呼び出しごとに深さ16・展開回数256のいずれかを超えた場合、その呼び出しで収集した行は破棄する。独立した例は残す。動的な登録、共有例内での共有例の定義、実行時のロード順は引き続き対象外。

### GEN-01/04/05.YARV.W346

shared_examples と shared_examples_for の定義を監査対象全体から集め、it_behaves_like、it_should_behave_like、include_examples から参照する。文字列とシンボルは別の名前として扱う。グループ内の定義をそのグループと子グループで優先し、同じスコープで重複する定義は採用しない。名前以外の引数は整数・真偽値のリテラルまたは W345 の表の値に限り、必須ブロック引数に順に渡す。
spec_path、spec_sha256、line は共有例の定義側の期待値を示す。include_path、include_sha256、include_line は呼び出し元を示す。再帰や多段の共有、呼び出し時のカスタマイズブロック、動的な引数は展開しない。ファイルのロード順、共有例による周囲のヘルパーの変更、実行時の登録と選択は証明していない。

### GEN-01/04/05.YARV.W345

RSpec グループ直下で配列の each から it や context を生成する形式と、例の直下で each から複数の期待値を検査する形式に対応する。例えば [[1,2],[3,4]].each { |x,y| it { expect(f(x)).to eq(y) } } は2行の期待値になる。iteration に配列内の0始まりの位置を記録する。行の値は整数と真偽値に限り、Prism のローカル変数参照に対応付ける。グループの let と subject は各例のスコープで解決する。
配列は1〜96行とし、各行が必須ブロック引数の個数に一致する場合に展開する。動的な要素、ローカル変数への書き込み、同名のブロック引数による隠蔽、入れ子の each、break などを含む表は展開しない。Array#each の再定義や実行順を証明するものではない。

### GEN-01/04/05.YARV.W344

RSpec の let と subject の本体が単一式なら、メソッド呼び出し、レシーバー、引数、期待値として参照をたどる。名前付き subject はその名前と subject の両方で参照でき、明示された subject に対する is_expected.to eq(...) も扱う。グループ内の宣言順に依存せず、継承した式内の参照は各例が属するグループの定義で解決する。
同一スコープでの重複、循環参照、複数文、引数付きブロック、let! や subject! に依存する値は採用しない。DSL を上書きしたヘルパーはその呼び出しの抽出を妨げる。抽出時に Ruby の式は実行しない。メモ化の実行順や副作用、フック、暗黙の subject は証明範囲外である。

### GEN-01/04/05.YARV.W343

クラス直下のインスタンスメソッドを、同名のクラスメソッドやトップレベルの定義と区別して登録する。RSpec.describe Billing::Charge 内の described_class.new.compute(1) と Billing::Charge.new().compute(1) は、どちらも Billing::Charge の def compute が一意なら対応付ける。
引数やブロック付きの new、任意のファクトリー、安全呼び出し、モジュールのインスタンスメソッドは対象外。new の再定義、初期化の成否、生成されたオブジェクトの状態、実行時のメソッド選択は証明していない。証明範囲は抽出したメソッドのモデルと期待値の関係に限る。

### GEN-01/04/05.YARV.W342

同じ監査対象にある複数の Ruby ファイルから、トップレベルのメソッドと class / module 直下の def self.name を登録し、RSpec の呼び出しと対応付ける。実装と例の読み込み順に依存しない。別ファイルから得た期待値には spec_path と spec_sha256 を記録する。
例えば app/ 内の Billing::Charge.compute は、spec/ 内の Billing::Charge.compute(...) または RSpec.describe Billing::Charge 内の described_class.compute(...) と照合できる。クラス名とメソッド名が同じ定義が複数ある場合は照合しない。裸の呼び出しはトップレベルの定義のみを候補にする。
これは構文上の対応である。定数の再代入、継承、動的なメソッド選択、RSpec の実行時設定は証明範囲外で、dispatch と whole_program は unknown のままにする。

### GEN-01/04/05.YARV.W341

gen_audit --app ROOT --out DIR --trim-provider opencode --trim-refinements 2 は、最初の提案に加え、対象ごとに最大2回の修正を依頼する。追加回数は0〜3で、既定は0。ローカルの --trim-candidate との併用はできない。
再依頼では、元の入力・期待値とともに、trimCounterexample で証明した入力、モデルの戻り値、誤った予測値を OpenCode に送信する。モデルで得た値を RSpec の原文由来の期待値には加えない。毎回元の例に対する trimInstanceN と全入力に対する trimGeneral を検査し、試行ごとに別ファイルに保存する。
trim_generalization.attempts に検査履歴、refinement_stop に停止理由を記録する。反例を証明できない場合、同じ候補や同じ反例が繰り返される場合、外部呼び出しが失敗した場合にも停止する。モデルが証明されても Ruby 全体の status は unknown とする。

### GEN-01/04/05.YARV.W340

trim_generalization.universal が unknown の場合、抽出例、整数の近傍、候補のしきい値とその前後、真偽値の反転から重複を除いて最大96入力を探索する。探索には生成済みの Lean モデルを用い、Ruby のユーザーコードは実行しない。
counterexample の status が proved の場合、trimCounterexample が同じ入力での trimReturn の値、trimPrediction の値、および両者の不一致を証明した。actual はモデルの値である。探索出力だけでは反例を認定しない。未発見・証明失敗は unknown、Lean を起動できない場合は blocked とし、探索結果から全称命題の成立を推論しない。

### GEN-01/04/05.YARV.W339

--trim-provider opencode と --trim-candidate は、整数のしきい値で多項式を切り替える候補も扱う。例えば {"piecewise":[{"lt":[0,2],"then":[[1,1],[3,0]],"else":[[2,1]]}]} は x < 2 なら x+3、それ以外なら 2*x を表す。
真偽値の組合せごとに木を1本指定する。lt は真偽値を除いた整数引数の0始まりの番号と、絶対値が256ビット以内の整数の組である。各葉は W338 の単項式リストとし、各経路の比較は8回まで、全体の節点数は葉を含めて255までとする。
trimInstanceN で各例を検査する。trimGeneral の証明では trimCorrespondence の場合分けを使い、分岐ごとにモデルが選択する命令列の結果を候補と照合する。例にない境界で食い違う場合は全入力での一致を認めない。証明が失敗しただけでは反例の存在は確定しない。

### GEN-01/04/05.YARV.W338

--trim-candidate と --trim-provider opencode は、一次式に加えて整数係数の多項式を扱う。例えば {"polynomial":[[[1,1,1]],[[1,2,0]]]} は引数 x, y, flag に対して false なら x*y、true なら x*x を表す。各分岐の配列要素は係数と各整数引数の指数を並べた単項式で、同じ分岐の単項式を加算する。
各分岐は1〜64項、各項は総次数16以下、指数は非負整数、係数の絶対値は256ビット以内とする。形式外の提案は Lean に渡さない。trimInstanceN と trimGeneral の証明範囲は W337 と同じで、式を表現できても Lean が証明できない場合は unknown とする。

### GEN-01/04/05.YARV.W337

W336 の例に対し、gen_audit に --trim-provider opencode を指定すると、入力値・等号か否か・期待値だけを外部に送り、真偽値の組合せごとに整数の一次式を提案させる。指定しなければこの送信は行わない。--trim-candidate FILE でローカルの JSON 係数表を各対象に適用することもできる。両オプションは併用できない。
係数表は真偽値引数の出現順で false を先とする辞書順に並べ、各行は定数項と整数引数順の係数からなる。例えば [[0,2],[3,1]] は false で 2*x、true で 3+x を表す。真偽値は最大5引数、各係数は絶対値が256ビット以内の整数に限る。

trim_generalization.examples は提案式を満たす任意の関数から各期待値を導く trimInstanceN を検査する。universal は対応する trimReturn が全入力でその式に一致することを trimGeneral で独立に検査する。例だけに合った式、証明探索の失敗、モデルが扱えない処理を全入力での成功と扱わない。いずれの証明も実行時の Ruby のメソッド選択やプログラム全体の正しさには及ばない。

### GEN-01/04/05.YARV.W336

同じファイルに一度だけ現れるトップレベルのメソッド定義と、RSpec.describe/context 内の it・specify・example 直下にある expect(f(...)).to eq(...) を構文で対応付ける。not_to と to_not も扱う。引数は整数（絶対値が256ビット以内）と真偽値、期待値は同じ範囲の整数に限る。
trim_expectations は、証明済みの trimReturn モデルに入力を適用し、例ごとに trimExpectationN を Lean で検査する。否定形でも戻り値が存在する必要がある。型や引数の個数が一致しない例は unknown とし、式や明示的なレシーバーを含む呼び出しは抽出しない。
model_status が proved でも、実行時のメソッド選択、マッチャーの再定義、例の実行、全入力への一般化は保証しない。dispatch と例全体の status は unknown のままにする。

### GEN-01/04/05.YARV.W335

trimReturn は元の命令列を復号して文字列を選び、対応する整数ブロックを実行し、結果の先頭にある整数を取り出す。trimReturnsInteger は trimExecuted を使い、対象モデルの全入力に対して戻り値が存在することを示す。特定の引数と期待値の一致は trimReturn に対する個別の等式で検証する。
実行記録だけから呼び出し元の引数と戻り値を自動で照合する処理は未実装。テストでは別途 Ruby を実行して戻り値を照合する。実行時のメソッド選択や Ruby 全体の意味保存は証明しない。

### GEN-01/04/05.YARV.W334

末尾の eval より前にある begin ... end と括弧による複数文のまとまりを、ローカル変数を共有する逐次実行として扱う。代入の右辺では先行する更新を順に反映し、最後の整数式を代入先の値とする。文として置かれたまとまりや入れ子にも同じ規則を適用する。
rescue、else、ensure を持つ begin はこの処理から除外する。証明範囲は元の命令列から復号したローカル変数の状態と選択された候補の実行であり、任意の例外処理や Ruby 全体の意味保存は含まない。

### GEN-01/04/05.YARV.W333

末尾の eval より前にある代入で、右辺の if、elsif、unless、比較対象のない case がローカル変数を更新してから整数式を返す場合を扱う。
各分岐では更新前の状態を複製し、代入を順に反映してから最後の式の値を代入先に束縛する。その後、各変数の値を分岐条件で統合する。元の命令列に対する trimPrefixState、trimDecodedPrefix、選択された候補の trimExecuted を検証する。
値を返す分岐には明示的な else が必要になる。片方の経路で初期値のない変数、外部への出力、モデル化していない副作用は対象外とする。

### GEN-01/04/05.YARV.W332

末尾の eval に先立つ整数代入の右辺で、if と elsif、unless、比較対象のない case が返す値を追跡する。各分岐に単一の整数式と明示的な else が必要になる。case は先に成立した when を優先する。
元の命令列からの復号と分岐後のローカル変数の値を trimDecodedPrefix、trimPrefixState で検証し、選択した候補の結果を trimExecuted で検証する。
値が nil になり得る分岐、複数文による副作用、比較対象付き case はこの経路で受理しない。実際の動的ディスパッチと Ruby 全体の意味保存は証明範囲外である。

### GEN-01/04/05.YARV.W331

末尾の eval に渡す文字列を strip で整えるメソッドで、実行前のローカル変数の +=、-=、*= を追跡する。分岐のない代入列と if、unless、比較対象のない case の分岐内で、直前の値から次の値を計算する。
Prism で対象の代入だけを展開し、元の CRuby 命令列を使って trimPrefixState と trimExecuted を証明する。分岐を含む場合は trimDecodedPrefix も確認する。未初期化の変数、対応外の演算や副作用は、この経路で証明しない。
検証範囲は整数モデルと選択された候補の実行に限る。実際のメソッド選択や Ruby プログラム全体の意味保存は含まない。

### GEN-01/04/05.YARV.W330

通常判定と明示的な否定判定で分岐順が逆になる場合も、matcherComplementN の証明で両方の条件を照合する。整数算術の omega が解けない目標には、分岐数を16に制限した grind を使う。
例えば通常側で x*x < n、否定側で x*x >= n を先に判定する場合、条件ごとに選ばれる式が互いの否定であることを、実引数 x と捕捉変数 n の全整数値について証明できる。
探索の上限は証明手続きだけに適用する。証明が通らなければ相補性は unknown のまま、従来の反例探索を行う。非線形算術全体の決定手続きではない。

### GEN-01/04/05.YARV.W329

比較式と範囲の端点に変数同士の積がある場合、実引数と捕捉変数のうち一つを残して他を固定する。加減算、符号反転、乗算から得た一変数の二次式は、判別式の整数平方根と整数除算を使って根と頂点の近くを調べる。一次式に簡約された場合も境界を調べる。
固定値にはゼロ、1、検証済みの観測入力、一次式から得た候補を使う。最大12組の固定値、512回の式変換、128組の追加候補に制限し、反例探索全体の上限は256組とする。
三次以上の項が残る式や扱えない演算はこの生成処理から除く。複数変数の非線形条件を網羅するものではない。反例の記録には従来通り matcherCounterexampleN の証明が必要になる。

### GEN-01/04/05.YARV.W328

複数の整数一次式の境界が交わる入力を、実行記録なしで探索する。例えば x+n=13 と x−n=5 の両方を満たす x=9、n=4 を求め、両方の命令列が同じ真偽値を返すことを matcherCounterexampleN で検証する。
係数の最大公約数を利用して整数解の集合を基底と一つの解で表し、条件を一つずつ追加する。整数解のない組や計算の大きさが上限を超える組は候補を返さない。
先頭の変数数＋1本までの組と、2～4本（変数数まで）の組を各12組まで試す。2本の先頭8組は左右の差を±1ずらした近傍も調べる。検証済みの観測入力を優先し、探索全体は最大256入力とする。
全経路や不等式の全解を列挙する保証はない。候補がない場合も相補性を証明したことにはならない。

### GEN-01/04/05.YARV.W327

未実行の整数マッチャーでも、通常判定と否定判定の比較式や範囲の端点から一次式を取り出し、左右の差が 0、−1、1 になる整数入力を探す。加減算、符号反転、整数リテラルによる乗算に対応する。複数の変数には拡張ユークリッドの互除法で整数解を一つ求める。
実行時の検証済み入力、一次式の境界、従来の定数候補の順に重複を除き、最大256組を検査する。一次式の係数と生成する各値は256ビット以内とする。
候補生成器の計算は証明に使わない。両方の命令列を具体的な値で評価し、matcherCounterexampleN が Lean で証明できた場合だけ反例を記録する。非線形項や複数の分岐条件の同時充足を網羅する探索ではない。

### GEN-01/04/05.YARV.W326

実行時に観測した整数入力のうち、対象のマッチャー本体に対応し、命令列と実行結果の一致を Lean で確認した組を反例探索で優先する。通常判定と否定判定のどちらからも入力を取得し、静的な候補と重複を除いて最大256組に絞る。
例えば通常判定が 2*x <= 5*n+7、否定判定が 2*x >= 5*n+7 のとき、観測した x = 6、n = 1 で両方とも真になる。一方しか実行していなくても、両方のモデル上の実行結果を matcherCounterexampleN で検証する。
未実行側の Ruby メソッドの動的な選択や挙動を観測したとは扱わない。

### GEN-01/04/05.YARV.W325

通常判定と否定判定が互いの否定であることを証明できない場合、モデル化した両方の命令列を同じ入力で評価する。0、1、−1、式中の整数とその前後から、全引数が同じ値の組と一つだけ値を変えた組を最大256組試す。
両方の結果が同じ真偽値になった候補は、独立した定理 matcherCounterexampleN で具体的な二つの実行結果を再検証する。証明が通った場合だけ complement_counterexample に inputs（実引数、続いて捕捉変数）、result（共通の真偽値）、certificate（証明ファイル）を記録する。
反例の証明が成功しても complement_check は unknown のままとする。探索で見つからなかった場合も相補性は保証されない。実際の RSpec のメソッド選択はこの定理の対象外である。

### GEN-01/04/05.YARV.W324

翻訳を最大32件ずつに分割するとき、境界の前後が同じ構文木ノードに属する独自マッチャーの本体なら、境界を一つ手前に移す。隣接する match と match_when_negated が同じ翻訳に入り、matcherComplementN を生成できる。
名前が同じでも別定義の本体はまとめない。元の順序とループの進行条件を独立に検証する区切りは維持する。離れた定義や動的に選択されるメソッドの対応付けは行わない。

### GEN-01/04/05.YARV.W323

同じ RSpec::Matchers.define の match と match_when_negated が同一の翻訳バッチにあり、それぞれの decision_check が proved の場合、matcherComplementN で両者の関係を検査する。
実引数と捕捉変数のすべての整数値について、否定側の命令列の実行結果が通常側の結果に GenBranch.rubyNot を適用した値と一致するとき、Lean の証明を complement_certificate に記録する。
例えば x < n と x >= n はこの関係を満たす。x < n と x > n では x = n が反例になる。RSpec では独自の否定条件も許されるため、この検査結果は個別の翻訳結果と分けて扱う。
証明できない場合の complement_check は unknown であり、反例の存在を意味しない。実行時のメソッド選択は別に検査する。

### GEN-01/04/05.YARV.W322

静的な述語、絶対値を含む述語、実行時の捕捉値を使う述語、捕捉値を一般化した述語の各経路で、17件目以降も検証する。
実行時に同じマッチャーと同じ捕捉値が繰り返された場合は一つの証明を共有する。捕捉値を変数にした証明はマッチャーの proof_index ごとに共有する。
各証明は独立して Lean に渡す。一つが unknown でも次を検証する。対象が増えるほど検証時間と証明ファイル数は増える。
この処理は各述語とモデル化した命令列の一致を個別に検査する。複数の述語の同時充足や、未観測の動的ディスパッチは保証しない。

### GEN-01/04/05.YARV.W321

独自マッチャーの decision_check は、翻訳済みの対象を16件ずつ分けて最後まで検証する。各組の先頭の proof_index をファイル名に使い、Lean が受理した組の各項目にだけ証明ファイルを記録する。
17件の回帰テストで、各定理が対応するファイルのみに存在することと、実際の RSpec の肯定・否定判定を確認する。
この変更は static_predicate_check、magnitude_check、動的なメソッド選択の検証範囲には影響しない。

### GEN-01/04/05.YARV.W319

整数範囲の判定を含む独自マッチャーについて、抽出済みの interval を GenBranch.covers に変換し、decisionPredicateN で命令列と述語の一致を証明する。
上下端には捕捉変数を使える。上端を含む範囲と含まない範囲、片側の端点がない範囲を区別する。両端のない式は受理しない。
証明の対象は既存の抽出器で翻訳できた整数式に限る。たとえば (lo...hi).cover?(x) && x.odd? は現時点で抽出できない。

### GEN-01/04/05.YARV.W318

独自マッチャーの match と match_when_negated から、整数の比較、絶対値、剰余、否定、入れ子の分岐を含む真偽述語を取り出す。
decisionPredicateN は実引数と捕捉した整数のすべての値について、モデル化した命令列の実行結果と述語の一致を translationN から証明する。
対象は木の大きさが256ノード以内、捕捉変数が32個以内の式で、W321 以降は対象全件を16件ずつ検査する。証明できない場合は decision_check を unknown に保つ。
RSpec の動的ディスパッチや任意の Ruby コードの意味保存は保証しない。

### GEN-01/04/05.YARV.W317

`trim_merge` は、比較対象のない `case` 文で整数の代入先と値を追跡する。同一の `when` に並ぶ条件は論理和で扱い、複数の節が真になる場合には先頭の節を優先する。どの節も成立しなければ `else` の状態を使い、`else` がなければ分岐前の値を引き継ぐ。初期値の定まらない変数、未対応の副作用、比較対象のある `case x` は対象外。証明は分岐と選択された整数ブロックのモデルに限る。

### GEN-01/04/05.YARV.W316

`trim_merge` は、末尾の `eval` に先立つ `unless` 文と後置 `unless` の整数代入を扱う。条件が偽なら本体、真なら `else` 側の更新を選ぶ。`else` がないときは更新前の値を引き継ぐ。初期値が定まらない場合や未対応の副作用を含む場合は証明を生成しない。元の YARV 命令列に対する `trimPrefixState` と選択した整数ブロックの `trimExecuted` が証明対象で、実行時の動的ディスパッチは含まない。

### GEN-01/04/05.YARV.W315

`trim_merge` は入れ子の `if` と `elsif` に対応する。先行条件が偽のときは、真の側の代入を引き継がずに次の条件を評価する。先頭の分岐に直接の代入がなくても、内側や後続の分岐で代入を探す。各経路の更新後の変数は元の YARV 命令列と照合する。対象は最大6分岐の整数モデルであり、初期値が定まらない変数や未対応の副作用があれば証明を生成しない。

### GEN-01/04/05.YARV.W314

`trim_merge` は、分岐内の整数代入を記述順に処理し、各ローカル変数の値を条件ごとに統合する。片側で代入がなければ、分岐に入る前の値または整数引数を使う。新しい変数の初期値が片側で決まらない場合や未対応の副作用がある場合は証明を生成しない。`trimDecodedPrefix` と `trimPrefixState` で元の命令列と更新後の状態を照合し、`trimExecuted` で選択された整数ブロックの戻り値とフレームを検査する。証明対象はモデルであり、実際の `Kernel#eval` の判定は `unknown` のままとする。

### GEN-01/04/05.YARV.W313

`trim_flow` は、連続する `if/else` 文で更新した整数を次の条件や末尾の `eval` で参照する場合を扱う。各分岐の両側が同じローカル変数への単一の代入である場合、ソース側で条件式に変換する。元の YARV 命令列は保持し、`trimPrefixState` と `trimExecuted` で更新後の状態と選択した整数ブロックの実行結果を照合する。証明の対象はモデルに限り、実際の動的ディスパッチは未証明のため `status` は `unknown` のままとする。

### GEN-01/04/05.YARV.W312

`trim_branch` は、整数比較や真偽値に応じて整数を代入する式を扱う。`trimDecodedPrefix` でデコード結果と前方分岐を含む命令列モデルを結び、`trimPrefixState` で更新後の変数とソース式の一致を示す。`trimExecuted` はその状態を使って選択された整数ブロックの実行を検査する。対象は両腕のある条件式と対応命令に限る。動的ディスパッチや実際の `Kernel#eval` は未証明で、成功時も `model_status` のみが `proved` となる。

### GEN-01/04/05.YARV.W311

`trim_prefix` は、末尾の `eval` に先立つ整数代入を対象とする。`trimPrefixState` はデコードした命令列を最初の `putself` まで実行し、代入後のローカル変数がソースから計算した値と一致することを示す。後続にローカル変数への書き込みがあれば拒否する。`trimExecuted` では代入された変数をその実行結果から読み、候補ごとの整数ブロックの戻り値とフレームを検査する。動的ディスパッチと実際の `Kernel#eval` は証明範囲外で、成功時も `model_status` のみが `proved` となる。

### GEN-01/04/05.YARV.W310

`trimExecuted` は W309 の命令列モデルが選ぶ文字列を使って、対応する整数ブロックの戻り値と実行後のフレームが候補ごとの式に一致することを証明する。分岐と本体が参照する同じ整数引数には共通の変数を使う。全候補の式がそろわない場合や、本体が呼び出し前に上書きされた引数を読む場合は証明を生成しない。証明成功時も `trim_execution.model_status` のみが `proved` となり、実際の `Kernel#eval` に対する `status` は `unknown` のままとする。

### GEN-01/04/05.YARV.W309

`trimCorrespondence` は、`pathsCover` が与える対応する経路の仮定から、候補ガードの選択、経路ごとの式と出力コードポイント列の一致、およびデコードしたバイトコードを `TrimVM.run` で実行した結果の一致を証明する。CRuby全体、動的ディスパッチ、eval本体の実行は証明範囲に含まれない。

### GEN-01/04/05.YARV.W307

trimSelected proves that the concrete boolean guard table selects exactly the observed candidate. It does not prove runtime dispatch. The status for `changed_dispatch` remains unknown. `trim_selection.guard_comparison` is reported separately.

### GEN-01/04/05.YARV.W306

trim_caller の観測では、再生成した W304・W305 証明書ハッシュと正規化メソッド ISeq ダイジェストの一致を確認する。ランタイムのディスパッチ、入力の真偽、全経路は証明しない。

### GEN-01/04/05.YARV.W305

`trim_decode` は、Lean 定理 `trimDecodeExact` により、具体的な YARV を `TrimDecode.decode` した結果が W304 の `trimOps` と一致することを、前方分岐のラベルオフセットとメソッドフラグ `flag` と引数数 `argc` を含めて確認する。シリアライズ、動的 dispatch、一般的なコンパイラ正当性は対象外とし、失敗時は `unknown` とする。

### GEN-01/04/05.YARV.W304

`trim_bytecode` は、Lean の `trimBytecodeN` に基づき、YARV の前方分岐を `TrimVM` にデコードした結果と W303 の経路出力が一致することを、最大128命令・6分岐の範囲で確認する。入力は整数と真偽値を必須とし、対応する文字列メソッドは明示する。Ruby の動的 dispatch とデコーダの正しさは証明しない。失敗時は `unknown` とする。

### GEN-01/04/05.YARV.W303

`trim_paths` は、Lean の `trimPathN` と `trimImpossibleN` に基づき、モデル化した各パスでコードポイント結果と排他的候補ガードが一致することを `pathsCover` で確認する。未対応のケースは `unknown` とする。CRuby バイトコードの証明、動的 dispatch、実行時の候補選択は主張しない。

### GEN-01/04/05.YARV.W302

`dynamic_compile` の `trim_observation` は、呼び出し元の正確なパス・ダイジェスト・行・ノードに対応する新しいチェーン証明書のダイジェストを確認し、候補が一つであること、および正規化後と生の命令が証明された eval スコープに一致することを扱う。観測結果は、分岐選択や Ruby のメソッド dispatch の証明ではない。

### GEN-01/04/05.YARV.W301

初期レシーバーから、オブジェクト同一性でつながる各 `trim` 操作を順にたどり、引数値を固定した具体的な候補までの流れを対象とする。Lean の `trimChainN` で各中間入力と結果を検査し、Ruby 側で候補の digest を照合する。Ruby コードの実行、メソッド dispatch、分岐選択は主張しない。

### GEN-01/04/05.YARV.W300

UTF-8 / US-ASCII 文字列候補に対する個々の具体的な trim 操作を、Lean の `trimStepN` と Unicode コードポイントで検査する。対象の操作列は最大128ステップ、各文字列は最大512バイト、合計最大16384バイトとする。終端出力の SHA-256 を重複を除いて順に並べ、候補リスト全体と照合する。AST の完全性、分岐選択、`String` dispatch は主張しない。

### GEN-01/04/05.YARV.W299

??????????? UTF-8 / US-ASCII 文字列候補について、`strip`、`lstrip`、`rstrip`、`chop`、`chomp`、`delete_prefix`、`delete_suffix` を対象にする。`chomp` の既定動作は通常の Ruby 改行区切り文字を仮定し、候補の再構成に関する `evalScope` のみを扱う。コードは実行せず、実行時の候補選択や `String` dispatch は証明しない。

### GEN-01/04/05.YARV.W298

`magnitude_check` で、`abs` と加算・減算・乗算・否定を含む整数 matcher の直接比較を Lean に翻訳し、全ての `x` とキャプチャ値0〜32を検証する。算術ノードは最大256件、証明は1チャンクにつき16件とし、通常の match と明示的な `match_when_negated` の両方を扱う。動的 dispatch や任意の Ruby の意味は証明せず、結果は `unsupported` または `unknown` とする。

### GEN-01/04/05.YARV.W297

`symbolic_transaction.guarded_laws` の `guardedRunLaws` は、安全な入力上で重み付き法則を検査し、安全でない入力には適用しない。`exampleInDomain` は元の例が実際に定義域内にあることを証明し、範囲外なら結果は `unknown` とする。対象は W290 の記号的データベース範囲に限られ、Rails との対応は主張しない。

### GEN-01/04/05.YARV.W296

`integer_guard` を監査する。W290 フラグメントのすべての記号的初期値、符号付き差分、および中間和について、Lean の `safeInputs` と、独立に定義した `safeProgram` の符号付き64ビット整数チェックとの一致を確認する。非線形演算も対象に含める。証明されるのは正確な条件付きガードであり、すべての入力が安全であることや、SQLite／Rails の意味論を示すものではない。

### GEN-01/04/05.YARV.W295

`sqlite_integer` を監査する。抽出した単一スレッドの成功済み DB 更新を、`INTEGER` 列を持つ SQLite インメモリ DB で独立に再生し、途中で最初に `REAL` へ昇格した場合は、最終値が整数範囲内に収まっていても `unknown` とする。観測結果を `observed` とするには、具体的な初期値、符号付き差分、およびすべての中間和について Lean の `sqliteIntegerBounds` を確認する。これは SQLite の意味論、Rails の bind 挙動、任意の初期値に対する境界を証明するものではない。

### GEN-01/04/05.YARV.W294

W290 の範囲で、個別に証明されたすべての提案への `runLaws` 実行後、`symbolic_transaction.law_basis` を監査する。重みと変更量を含む `run_laws.candidates` の元の候補列に対して厳密な有理数消去を行う。Lean の `basisIndependent` は選択された行間に非零整数係数の関係がないことを示し、`relationN` は各従属関係を検査する。インデックスは元の候補列におけるゼロ始まりの位置を指す。対象範囲はこの候補列に限り、候補列外まで網羅したとは主張しない。

### GEN-01/04/05.YARV.W293

W290 の範囲で、個別に証明されたすべての提案への `runLaws` 実行後、`symbolic_transaction.law_groups` を監査する。重みと変更量を符号付き最大公約数で正規化し、各グループを `run_laws.candidates` のゼロ始まりインデックスと符号付き係数で表す。`distinct_up_to_scaling` は線形独立性を意味しないため、候補をすべて保持して証明する。証明済み候補がない場合は `unknown` とする。棄却候補と Ruby との対応は対象外とする。

### GEN-01/04/05.YARV.W292

整数のトランザクション更新式における単項 `+` と `-` を扱う。単項 `+` は値をそのまま返し、単項 `-` は `0 - 値` に変換する。非線形な値の伝播は ActiveRecord SQLite の6入力でテストし、Lean の `runLaws` は任意の `Int` に対する保存則を検証した。SQL のオーバーフロー挙動と Ruby との対応は未証明。

### GEN-01/04/05.YARV.W291

W290 の範囲で、個別に証明されたすべての提案に対して Lean の `runLaws` を実行し、実行後 DB の重み付き和が初期値に変更量を加えた値と一致することをまとめて証明する。証明済み候補がない場合は `unknown` とする。棄却された候補や Ruby との対応は証明しない。

### GEN-01/04/05.YARV.W290

Lean の `allInitialStates` が、任意の初期整数に対する記号的更新列を `TraceWitness.run` で評価した最終 DB と、全属性式の値が一致することを証明する。`deltaExampleN` は各更新量を元の具体例とも照合する。単一スレッドで正常終了し、40 命令以内の場合に限る。上限超過や失敗は `unknown` とする。Ruby 意味保存は未証明。

### GEN-01/04/05.YARV.W289
transactionAgreement は抽出した初期値で単一スレッドのDB命令をLeanで実行する。
コミット後の全属性と記号式の値が一致し、取引・セーブポイントが残らないことを確認する。
実DBとの一致と、任意入力に対する抽出処理の意味保存は未証明。

### GEN-01/04/05.YARV.W288

SQLiteの整数INSERTをハッシュに変換し、RSpecのソース位置とSQLイベント列を照合する部品を追加。
テストでは実ログに作成行と位置のメタデータを補って検査。
自動収集と監査CLIへの接続は未実装。observed は個別実行の照合に限定。

### GEN-01/04/05.YARV.W287
`ruby tools/gen_audit.rb --app ROOT --out OUT` は、既定で `threads_N/proposal_prompt.txt` を生成するのみ。
`--transaction-provider opencode` を明示した場合に限り、整数例・式・IDを外部送信する。
`--transaction-candidates FILE` は `{"<id>":{"candidates":[{"weights":[1,1],"change":0}]}}` 形式の候補を再生する。
初期値から最終値への重み付き変化量を、Lean の `proposedN` で候補ごとに検査する。
業務要件や Ruby の意味保存は未証明。

### GEN-01/04/05.YARV.W286
更新差分の多項式係数から有理数の零空間を求め、変更属性の整数重み付き保存則の基底を候補として生成する。
Leanの`conservedN`で、各候補がすべての初期整数について成り立つかを同時に検査する。
候補は業務要件やRuby実装の意味保存を保証しない。

### GEN-01/04/05.YARV.W285
正常終了する単一取引列を対象とし、初期整数属性を変数として最終値を多項式で表す。
Leanの`formulaN`は任意の初期値に対する等式を示し、`exampleN`は元の期待値を特殊化して検証する。
抽出処理の意味保存は未証明とし、式が上限を超えた場合は`unknown`とする。

### GEN-01/04/05.YARV.W284
`create!`で整数属性を持つレコードを作成し、単一実行列でローカル変数と別レコードの最新属性を順に参照して更新量の整数式を具体化する。
通常のネストは同じ取引内、`requires_new: true`のみセーブポイントとして扱い、`increment!`・`decrement!`・`reload`後の最終値をRSpecの`eq`で確認する。任意メソッド、未定義参照は抽出せず、一般的な意味保存は未証明。

### GEN-01/04/05.YARV.W283

RSpec例から`create!`で整数属性を持つレコードを作成し、通常のネストは同じ取引内で実行し、`requires_new: true`のネストだけをセーブポイントとして扱う列を抽出する。`increment!`、`decrement!`、`reload`を経た後の最終値を期待値として、RSpecの`eq`で確認する。

モデルとRubyの対応はunknown。コールバック、別接続、動的な金額は未検証。

### GEN-01/04/05.YARV.W282
共有値の例外分岐とセーブポイントを含む未コミット更新のSQLiteロールバックを再現し、先行コミットが保持されることを確認する。
正常側は有限グラフ検証のみ。Railsソース抽出は未検証。

### GEN-01/04/05.YARV.W281
共有整数条件による例外、join伝播、Mutex解放、実行順で変化する正常終了と例外終了を検査する。
配送モデルへの拡張とRuby全体の意味保存は対象外。

### GEN-01/04/05.YARV.W280
Lean の reachableCoverage で、共有整数とスレッド別レジスタを含む有限モデルにおける循環待ちの網羅性を証明する。
`reachability_certificate.memory_branches` には各 branch_memory のワーカー番号、命令位置、共有セル名、
および分岐直前の整数値と次の命令位置の組を記録する。命令位置は 0 から数える。
`memoryBranch{worker}_{pc}Coverage` は到達可能な全状態の該当遷移が表に含まれることを、
`memoryBranch{worker}_{pc}Listed` は各行が検査対象の状態集合で実現し重複しないことを示す。
探索木の各リンクは、既に検査した親状態への逆向きの距離と実行ワーカーを記録する。
Lean の `replayTree_sound` と `allControlsReachable` は、初期状態から各状態への遷移を再検査し、
到達不能な状態群の混入を拒否する。`memoryBranch{worker}_{pc}Reachable` は表の各行に
対応する到達可能な状態が存在することを示す。実際のスレッドの実行順や配送順序は保証しない。
`snapshotsUsed` は、どの状態番号からも参照されない待機グラフの混入を拒否する。
`snapshotReachable` は各グラフに対応する到達可能な状態の存在を証明する。
`listedCycleReachable` は一覧に載った各循環待ちについて、それが成立する到達可能な状態を示す。
異なる循環待ちがすべて同時に成立するとは限らない。例えば、共有値によってワーカー 0 が
1 または 2 を待つ場合、0 と 1 の循環待ちと 0 と 2 の循環待ちは別々の実行で発生し得る。
`coverage_certificate.active_cycle_sets` は、同じ状態で成立する待機サイクルの組み合わせを
`cycles` の 0 始まりの添字で列挙する。内側の空配列はサイクルのない状態を表す。
`reachability_certificate` が `proved` のとき、`cycleSetReachableIff` が
列挙された組み合わせとモデルで到達可能な組み合わせの一致を保証する。
探索打ち切りは対象外。
Ruby 全体の意味保存は未証明。

### GEN-01/04/05.YARV.W279
制御されたRubyスレッドで共有整数の分岐を再評価し、履歴を復元して照合する。
逆順ロックで循環待ちに至る例を検証する。全スケジュール網羅の証明は含まない。

### GEN-01/04/05.YARV.W278
分岐のある共有整数の反例を Lean の `reachableWitness` で独立再生する。
`<` を `>=` に変更した反例は `unknown` とし、Ruby 全体の意味保存は未証明とする。

### GEN-01/04/05.YARV.W277
`branch_memory` は `if` / `unless` 分岐の評価時に、共有整数メモリ値とリテラル値を比較する。
分岐の結果によって合計値が異なる場合は、期待値を明示する必要がある。
証明の対象は探索したモデルグラフのみであり、独立したトレース再生や Ruby 全体の証明は含まない。

### GEN-01/04/05.YARV.W276
`if`/`unless` は整数インデックスの比較（`even?`、`odd?`、`zero?` を含む）で分岐し、各ワーカーのロック取得順を選択する。
循環待ちの witness は抽出モデルに限ったものであり、CRuby の挙動を示すものではない。

### GEN-01/04/05.YARV.W275

スレッド内の `+=` / `-=` は、共有変数への加算・減算として解析する。右辺は整数定数、ブロック引数、対応する `+`・`-`・`*` の式を扱い、`map` のブロック引数は 0 始まりの反復インデックスとする。例では `i` が `0` と `1` なので、増分値はそれぞれ `2` と `5`。初期値 `5` から最終値は `12` となる。

未使用のブロック引数、未対応の式は拒否する。このモデルが検証するのはスケジュール上の挙動であり、CRuby の実行意味論ではない。

### GEN-01/04/05.YARV.W274

「workers = n.times.map { Thread.new { ... } }」と「workers.each(&:join)」からスケジュール候補を抽出する。展開時点のスレッド数は最大8で、n は正の整数リテラルに限る。証明の対象は抽出したモデルであり、Ruby 実行との意味保存は未証明である。

### GEN-01/04/05.YARV.W273

静的スケジュール候補は、リテラルなスレッド配列に対する `each(&:join)` と `each { |t| t.value }` に限定し、追加の副作用またはタイムアウトがあれば候補を棄却する。実際の Ruby ディスパッチとの対応は `unknown` とする。

### GEN-01/04/05.YARV.W272
相関する置換式については、`substitutionImpossible` で各不在組合せが不可能であることを証明し、`pathsCover` で一致した経路が全経路を網羅することを証明する。到達可能な候補を除去した場合は `unknown` とする。

### GEN-01/04/05.YARV.W271

`sub` / `gsub` の receiver・pattern・replacement は、直前までの純粋な単一ローカル変数への代入を使った式に対応する。トレース検査前に経路の組み合わせを最大32通りまで展開し、副作用のある式と変数の再代入は拒否する。例の `template`、`token`、`operator` にはそれぞれ2通り、1通り、2通りの値があり、合計4経路を扱う。対応範囲はこの形式的なパターンに限り、Ruby全体を対象とはしない。

### GEN-01/04/05.YARV.W270
`substitution_paths` は、唯一の `eval` 呼び出しについて、レシーバーなし・リテラル文字列をレシーバーとする `sub` または `gsub` の形を要求し、置換文字列ごとの条件付きパスを生成します。`pathsCover` が生成したパスの網羅を、各 `substitutionPath` が対応する置換結果を示します。候補の順序を逆にしたケースは拒否されます。これは対象パターンの証明であり、YARV 全体の証明ではありません。

### GEN-01/04/05.YARV.W269

直接 eval の引数に対し、各文字列を ASCII・512 バイト以下、最大16行に制限する。候補ダイジェストに束縛し、`substitution_bytes` が証明するのは具体的なバイト列の書き換えのみであり、ガード、ディスパッチ、実行は証明しない。

### GEN-01/04/05.YARV.W268

`sub` と `gsub` は、正規表現を使わないリテラル文字列置換として、静的に候補値を限定し、候補数と結果サイズの上限内でのみ探索する。`eval` による実行やメソッドのディスパッチは `unknown` とし、この扱いは Ruby の置換一般を証明するものではない。

### GEN-01/04/05.YARV.W267

未観測の整数 matcher を `static_predicate_check` で静的検証する。1チャンクにつき最大16件で、実引数と0〜32の整数引数のみを対象とし、dispatch は `unknown`。Rubyファイルは実行せず、実行時に生成される定義も対象外で、翻訳モデルのみを検証する。

### GEN-01/04/05.YARV.W266

`match_when_negated` の検証では、`predicate_check` と `universal_check` を自動否定せず、実際の `does_not_match?` ブロックと直接比較する。整数モデルでは `x < n` と `x <= n` は `x = n` で異なるため、この境界値で差を検出する。

### GEN-01/04/05.YARV.W265
自動 `universal_check` は、翻訳モデルに限り、`predicate_check` とは独立して、整数の実引数すべてと、1〜32 個の独立した整数マッチャー引数を対象にします。マッチャー引数は記号的なキャプチャインデックスを使って扱い、引数の位置に基づき、1 チャンクあたり最大 16 定義を検証します。対象外の場合は `unknown` のままです。

### GEN-01/04/05.YARV.W264

整数ブロック本体の `matches?` について、`instance_check` が `proved` の場合に GenAudit の `--runtime` bridge で述語を自動検証し、マッチャー引数を観測値に固定し、すべての整数入力 `x` で述語と変換済み命令列の結果が一致することを検証する。翻訳チャンクごとに異なるグループは最大16件まで処理し、未対応形式または上限超過は `unknown` とする。`instance_check` と `predicate_check` は独立して記録し、CLI の成功だけでは述語の正しさを証明しない。意味論は `unknown` であり、Ruby 全般への主張は行わない。

### GEN-01/04/05.YARV.W263
手動呼び出しの任意 API が定理文を生成し、検証済み翻訳ファイル末尾への追記後に再検証します。固定された具体キャプチャ値に対し、整数 x 全体について主張し、AST は最大256ノードです。実ランタイムとの自動接続や抽出器の正しさは主張せず、失敗時は unknown とします。

### GEN-01/04/05.YARV.W261

test_resumed_plain_assignments では、通常の代入を含む再開後の具体的な結果が 24、26、11、例外、18 となることを確認する。resumeStep0 は nil positions が一致する場合に限って再利用し、それ以外は既存の分岐証明を使う。test_retained_fault_frame も確認する。チェーン全体の outcome_certificate は proved、chain status は unknown。

### GEN-01/04/05.YARV.W260 — 成功する定数除算と再開後の例外

ゼロでない整数リテラルによる除算と剰余の成功では、literal-step の要約が実行時の戻り値と
フレーム状態を保つ。`resumeStepN` は、任意の履歴と継続に対して成り立つ。要約の再利用には、
生の命令列、ソース、ローカル変数配置がすべて一致することを要する。変数除算は定数結果に
固定せず、記号的な分割を通じて扱う。

`test_resumed_successful_divisors` には eval 呼び出しが 5 回あり、4 回目で例外を起こし、
5 回目で再開後の回復を確認する。Lean 証明書では 2 回目の呼び出しを剰余から除算に変更する。

### GEN-01/04/05.YARV.W259 — 定数でゼロ除算が確定する eval の再開

整数リテラルで割るときは、ゼロかどうかをソースから判定し、Lean で実命令の結果と照合する。
最初の例外が定数で確定する場合、`resumeStepN` が任意の後続命令列と過去の結果について、
例外直前の変数状態を次の呼び出しに引き継ぐことを示す。同じソース、命令、ローカル変数の
配置を持つステップでは、元の命令の一致を確認してからこの定理を再利用する。
変数による除算は正常終了と例外の双方を検証する。

`ruby test/gen_eval_chain_test.rb -n /resumed_literal_divisors/` は同じ Binding で
7 回のゼロ除算後に 8 回目の eval を実行する。途中の剰余を除算に変更した証明は拒否する。
`resumedAgreement` の対象は観測した呼び出し順で、呼び出し元が常に再開する保証は含まない。

### GEN-01/04/05.YARV.W258 — eval 本体の div と modulo

W257 の整数メソッドを eval 本体にも適用する。床除算と剰余の計算には共通のモデルを使い、
実行時には元の命令位置と呼び出し名に従って TracePoint のメソッドと例外を照合する。
例えば `x.div(d)` のゼロ除算と、その後の `x.modulo(d - 1)` のゼロ除算を区別し、
例外前の代入を反映したフレームを `decodedEvalAgreement` の対象に含める。
同じ例外を送出する refinement は `changed_dispatch` とする。終了状態の証明だけで
全入力で正常終了すると判定することはない。

### GEN-01/04/05.YARV.W257 — rescue と ensure の整数メソッド

呼び出し元の例外ハンドラーで、整数の `div` と `modulo` を床除算と剰余に変換する。
Lean では元の命令名、メソッド名、フラグ 16、引数 1 個を照合する。
`sourceCallerAgreement` は eval の終了状態から、例外処理と後処理を経た戻り値と
フレームの一致を示す。通常の eval 本体の実行時照合にはこの変換を適用しない。
組み込みメソッドの再定義は証明範囲に含まない。

### GEN-01/04/05.YARV.W256 — 代入を挟む呼び出し元の除算

eval の前に分岐と代入があるとき、各経路のローカル変数を使って除数を再計算する。
`EvalUpdated.choose_eq` はテスト命令の結果が `some b` と一致し、各分岐の仮定の下で
対応する結果が一致する場合に、分岐全体の一致を導く。`shortCircuitAgreement` が
評価位置の列を、`writesAgreement` が最終フレームを照合する。

`y -= 1` の後に `y != 0 && x / y < 0` を評価する例を検証した。
更新前にしか y を検査しない例は初期値 y = 1 でゼロ除算になるため `unknown` とする。
この検証は整数の分岐条件に関するもので、例外発生後の処理は証明範囲に含まない。

### GEN-01/04/05.YARV.W255 — 計算式を除数とする分岐

文字列選択の条件で、除数もほかの整数式と同じ規則で再帰的に解析する。
比較と除数の両方の Prism ノード ID を照合し、同じ式が複数回現れるときも
各命令列を検査する。非ゼロ性の証明は同じ Lean 式ごとに共有する。
`skippedAtZeroN_i` では整数算術の推論により、例えば `y != z` が
`x / (y-z)` と `x.modulo(y-z)` の両方を保護することを示す。
`y + z != 0` に変更すると y = z = 2 でゼロ除算が起きるため証明できない。
自動証明が成立しない条件は `unknown` とする。

### GEN-01/04/05.YARV.W254 — 一つの比較に複数の除数がある場合

W253 の単一除数の制限を外し、比較位置 N ごとに異なるローカル変数を列挙する。
各除数 i の `skippedAtZeroN_i` はその値がゼロなら評価履歴に N が現れないことを示す。
`checkedAgreementN` は N を通った事実から各除数の非ゼロ性を導く。
例えば `y != 0 && z != 0 && x / y < x.modulo(z)` は両方の除数について証明できる。
z の検査を省くと x = 7、y = 2、z = 0 で例外が発生し、証明は `unknown` になる。
対象は eval の文字列選択で、式を除数とする場合や代入時の条件は含まない。

### GEN-01/04/05.YARV.W253 — 短絡評価で保護された変数除算

`eval` の文字列選択で、比較ごとに一つのローカル変数を除数として扱える。
`skippedAtZeroN` は除数がゼロのときに比較位置 N が条件の評価履歴に現れないことを示す。
`checkedAgreementN` はその位置を通る場合に非ゼロ性を導き、命令列の計算結果を照合する。
通らない位置の値は分岐表を構成するための仮の値で、実行された証拠には含めない。
`branchAgreement` では各条件の真偽の全組合せについて選択結果と評価履歴を照合する。

`y != 0 && x / y < 0` と `y.zero? || x.modulo(y) > 0` を検証した。
除算を先に実行する場合や他の変数を検査する場合など、ゼロ時の省略を証明できなければ
`unknown` を返す。呼び出し元の代入を制御する条件や複数の異なる変数で割る単一の比較は対象外。

### GEN-01/04/05.YARV.W240 補修 — 例外ハンドラーのフレーム照合

静的コンパイルとロード時のパス差を、例外テーブルの rescue と ensure の子命令列でも
再帰的に正規化する。例外処理の命令、定数、保護区間、遷移先は照合に残す。
対象は eval 呼び出し元の識別であり、ハンドラー全体の意味保存を証明するものではない。

### GEN-01/04/05.YARV.W252 — eval 分岐での整数の除算と剰余

除数が非ゼロの整数リテラルのとき、`/`、`div` は Lean の `Int.fdiv`、
`%`、`modulo` は `Int.fmod` に対応する。負の除数を含む 63 組で有理数の
床関数から期待値を計算し、CRuby と比較した。命令とソースの除数も照合する。
`EvalOperand.zeroDivisorStops` はゼロ除算時に後続命令によらず結果が
`none` となることを示す。CRuby の例外処理全体は対象外であり、除数がゼロまたは
変数のときは分岐選択を `unknown` とする。

### GEN-01/04/05.YARV.W251 — eval 分岐の符号と偶奇

整数式の `zero?`、`negative?`、`positive?`、`even?`、`odd?` を引数なしの
組み込み呼び出しとして照合する。代入後の判定には更新後のフレームを使う。
`EvalOperand.parityGuard` は任意の整数 x について、剰余を使う命令列が真を返す条件を
それぞれ x = 2k、x = 2k + 1 を満たす整数 k の存在と同値と示す。
この証明は CRuby のメソッド再定義や任意の eval 本体の意味を保証しない。

### GEN-01/04/05.YARV.W250 — eval 前の代入と整数比較の順序

呼び出し元で整数の `eql?` または `===` を条件に使うときは、両辺が単純な
ローカル変数でも命令位置ごとのフレームから値を読む。たとえば x = 0、y = 2 では
`x += y` の前に比較すると偽、後に比較すると真になる。両方の比較を一つの関数に
含めた例で、真偽の全 4 組について CRuby の返り値と Lean の更新後の状態を検査した。
`writesAgreement` と `stateAgreementN` は対応する整数演算と分岐の範囲に限る。

### GEN-01/04/05.YARV.W249 — eval の文字列を選ぶ整数比較

整数式の `eql?` と `===` について、Prism の呼び出しと CRuby の
`opt_send_without_block` のメソッド名、フラグ、引数個数を照合する。
`compiledSiteN` は復号した分岐が選ぶ文字列と条件の評価順序をソースに対応付ける。
未観測の文字列は `unobserved`、その実行証明は `unknown` として維持する。
メソッドの再定義や任意の動的コードの実行結果はこの定理の対象外である。

### GEN-01/04/05.YARV.W248 — 整数の eql? と ===

両辺が整数型で、組み込みメソッドの意味を仮定できる範囲で `eql?` と `===` を
等値比較に変換する。Lean 側では元のメソッド名、フラグ 16、引数 1 個を照合する。
独自マッチャーの本体と引数の分岐で検査した。CRuby では `1.eql?(1.0)` が偽で
`1 === 1.0` が真となるため、混合数値型にこの変換を適用しない。

### GEN-01/04/05.YARV.W247 — RSpec の引数での整数メソッド

独自マッチャーと標準の値比較で、整数の `div`、`modulo` と整数述語を引数の計算に使える。
負数の例では `(-7).div(3)` が −3、`(-7).modulo(-5)` が −2 になることを実行と照合した。
生成する `allExpectations` の対象は解析した期待値に限る。ゼロ除算と、証明内で
`modulo` を `div` に差し替えた負例は `unknown` となる。

### GEN-01/04/05.YARV.W246 — 独自マッチャーでの div と modulo

整数同士の `x.div(d)` と `x.modulo(d)` を床除算と床剰余に変換する。CRuby の呼び出し命令ではメソッド名、フラグ、引数の数を確認し、元の呼び出しを Lean でも独立に展開する。除数が実行時に決まる場合は、例外を含めて検査するモードでゼロ除算を扱う。負数で結果が異なることのある `remainder` は対象外。

検査は `ruby test/yarv_matcher_bridge_test.rb -n /integer_division_methods/` と `ruby test/yarv_spec_bridge_test.rb -n /integer_division_law/`。組み込みの整数演算を前提に、肯定・否定の両ブロックと候補式を照合する。

### GEN-01/04/05.YARV.W245 — 独自マッチャーの整数述語

整数式に対する引数なしの `zero?`、`negative?`、`positive?`、`even?`、`odd?` を扱う。Prism のソース式と CRuby の呼び出し命令を別々に変換し、Lean 側でも元のメソッド名・フラグ・引数の数に基づいて命令列を展開する。分岐先は展開後に解決する。

`signedParityLaws` は負数を含む全整数について、2 による床剰余が 0 または 1 になる条件と偶数・奇数の定義との同値性を示す。例えば `(actual - origin).odd?` に対して `(actual - origin) % 2 == 1` を候補として検証できる。対象は組み込みの整数演算を使うマッチャー本体であり、メソッドの再定義や RSpec の登録処理は保証しない。

### GEN-01/04/05.YARV.W244 — 同じ除数を繰り返し使う実行列

再開後の実行列を証明するとき、同じ経路で同じ整数式がゼロかどうかを再利用する。代入ごとに別の名前を付け、更新前の判定が更新後の除数に適用されないようにする。異なる経路の判定は共有しない。Lean の `resumedAgreement` では、前の判定と矛盾する分岐を `contradiction` で閉じる。同じ式内に同一の条件が複数あれば一度の分岐で書き換える。

検査は `ruby test/gen_eval_chain_test.rb -n /repeated_divisor/`。同じ除数で 7 回実行し、8 回目に除数を変更する。実行列の長さや解析の上限は据え置き、証明が閉じなければ unknown とする。

### GEN-01/04/05.YARV.W243 — 例外後に再開した Binding の実行列

同じ Binding で呼び出し側が例外後に次の eval を実行した場合、`eval_chains[].outcome_certificate` に終了状態の列を記録する。`EvalScope.runResumed` は前回の終了時のフレームで次の実命令を復号する。生成定理 `resumedAgreement` は、各回の戻り値またはゼロ除算と最後の変数状態がソース式の計算と一致することを、各除算・剰余の正常経路と例外経路に分けて示す。

対象は観測した呼び出し順を固定した場合で、任意の入力で呼び出し側が同じ順序で再開することは仮定の外にある。通常の連続実行の判定は unknown のまま残す。外部変更、未確認の演算、未対応の分岐、解析上限の超過があるときは証明済みとしない。検査は `ruby test/gen_eval_chain_test.rb`。

### GEN-01/04/05.YARV.W242 — 例外発生後の Binding の再利用

保存した明示的な Binding では、ゼロ除算が起きる前の更新と、その時点で未代入のローカル変数の位置が残る。実行時の例外・演算・変数の照合に成功した場合だけ、その時点を次回の比較に使う。次の呼び出しの `binding_continuous` は実行時に観測した整数の状態が直前と一致したかを示す。外部から書き換えた後でも、次の式を独立に検証できる。

変数表を引き継ぐには、正常終了の証明、または実行時の照合と終了状態の証明が必要になる。`bindingOutcomeAgreement` は復号した命令の実行後の Binding と、ソース式から求めた終了状態に `EvalScope.bindingExit` を適用した結果の一致を示す。未代入の変数は整数モデルで none と表す。例外をまたぐ列全体の正常終了は主張しない。検査は `ruby test/gen_eval_chain_test.rb -n /retained_fault_frame/`。

### GEN-01/04/05.YARV.W241 — 実行中のゼロ除算と例外時の変数の照合

組み込み整数演算の再実行で最初にゼロ除算となる命令までを追跡し、それまでの変数への書き込みを保存する。実行時には演算の呼び出し順、組み込みメソッド、TracePoint の raise イベント、例外のクラス、eval を抜けたときに観測できる変数を照合する。変数の値は子プロセスの外に出さない。

一致すると `exception_comparison` は `matched`、`fault_operation` は `floorDiv` または `floorMod` になる。独自実装への差し替えは `changed_dispatch` とする。例外の観測は正常終了の証明や Binding の連続実行の成功には数えない。暗黙の eval の内部だけで使った変数は実行後に照合できない。検査は `ruby test/gen_eval_scope_test.rb -n /observed_division/`。

### GEN-01/04/05.YARV.W240 — 実行時に取得した除算と剰余の終了状態

観測した整数式に除算や剰余がある場合、`eval_scope.outcome_certificate` で正常終了とゼロ除算の両方を検査する。`decodedEvalAgreement` は観測した命令の復号結果を、`evalOutcome` は正規化した命令の実行結果を、ソースから得た終了状態と照合する。除数がゼロの場合には、代入を実行する直前までのフレームを残す。

この証明は組み込み整数演算を使うモデルが対象。実行時の一致や全入力での正常終了を意味しない。呼び出し元の照合に失敗した場合は証明書を発行しない。検査は `ruby test/gen_eval_scope_test.rb -n /observed_division/`。

### GEN-01/04/05.YARV.W239 — 保存した Binding で追加された変数の引き継ぎ

同じ Binding を使う次の eval から、前の eval で追加した変数を参照できる。実行時に変数名の並びと値の更新を照合した後、Binding ごとに新しい変数表を先頭に置き、既存の変数の位置を追加分だけずらす。新しい名前がない回はフレームを増やさない。

`EvalScope.bindingOuterLookup` と `bindingNewLookup` は、追加後の既存フレームと新規フレームの位置を示す。`rawChainCorrect` と `chain_append` もこの規則で検証する。対象は保存した明示的な Binding の整数式で、暗黙の eval のローカル変数は引き続き呼び出し元へ持ち出さない。外部変更を検出した列は `state_gap` とする。

### GEN-01/04/05.YARV.W238 — 同じ Binding で観測した複数の eval の合成

`EvalScope.runRawChain` は各回の冒頭で、前回から引き継いだフレームの長さと今回のローカル変数数に基づいて命令を復号する。生成証明書の `decodedChainAgreement` は、全ステップの復号結果、各戻り値、最後の外側の変数状態を照合する。`rawChainCorrect` はこの結果から正規化済み命令列の `evalChain` を導く。

対象は同じ Binding で正常終了し、観測時に状態の連続性を確認できた整数式の列。Binding の識別子、実行順、外部変更の有無は実行時の観測に依存する。呼び出し間の外部変更や未対応命令を含む列は証明済みにしない。検査は `ruby test/gen_eval_chain_test.rb`。

### GEN-01/04/05.YARV.W237 — 実行時に観測した eval 命令の復号

CRuby がコンパイルした eval の命令とオペランドを構造化データで取得する。監査プロセスは型と個数を検査した後で Lean の入力を生成する。実行時の証明書でも `decodedEvalInstructions` と `decodedEvalAgreement` を検査する。正規化した命令だけが一致しても、元の命令から同じ結果を復号できなければ証明済みにはならない。

静的候補の `raw_instruction_comparison` は、行番号とイベントを除いた命令とオペランドの表現を SHA-256 で照合する。観測がなければ `unobserved`、証拠が欠ければ `unavailable`、すべて揃って一件でも異なれば `different`、全件一致なら `matched`。既存の `instruction_comparison` は正規化後の比較である。どちらの一致も、呼び出されたメソッドの実装やプログラム全体の正しさを単独では保証しない。

### GEN-01/04/05.YARV.W236 — eval 本体の命令列を Lean で復号

静的候補の合成ブロックから、Ruby 側の正規化を通す前の命令とオペランドを `rawEvalBody` に記録する。行番号とイベント情報は対象外。`EvalScope.decodeBody` は局所変数の深さとフレームごとのスロット範囲、メソッド名・引数の数・フラグ、スタックの過不足、末尾の leave を検査する。

`decodedEvalInstructions` は復号結果と Ruby 側の命令列の一致を示す。`decodedEvalAgreement` は復号した命令列を実行し、ソース式から生成した期待結果と照合する。例外を含む証明書では `runOutcome` を使う。実際の eval 実行との一致は別途 `instruction_comparison` で確認する。合成ブロックの証明だけでは、未実行分岐の実行時の振る舞いや CRuby コンパイラ全体の正しさを保証しない。

### GEN-01/04/05.YARV.W235 — eval 終了後の例外配送と文列の合成

生成証明書の `sourceCallerAgreement` は、復号した呼び出し元の実行結果と、`eval` の終了状態を受け取ってソース文列を直接評価した結果が一致することを示す。終了状態ごとに呼び出し元のフレームサイズを証明書内で確認する。利用者が新たに仮定を与える必要はない。

`EvalScope.exprFits` と `recoveryFits` は再度のゼロ除算でも変数の数が保たれることを示す。`finishCorrect` と `handleCorrect` は、非公開フレームの除去、ゼロ除算時だけの rescue 実行、ensure による状態更新と例外の優先順位を扱う。未定義の評価は none のまま残す。対象は対応済みの暗黙の eval と単一の ZeroDivisionError 節、任意の ensure 節の組み合わせに限る。例外クラスの動的解決や CRuby の例外配送機構自体の正しさは未証明。

### GEN-01/04/05.YARV.W234 — rescue と ensure の文列の意味保存

`discardExprCorrect` は途中の式で値を捨てても代入の効果と例外が残ることを示す。`lowerRecoveryCorrect` と `lowerCleanupCorrect` は、各文列の直接評価と命令列の実行結果が一致することを文列の長さに関する帰納法で証明する。rescue は末尾の式の値を返す。ensure の正常終了値は呼び出し元で破棄するため、モデル内では 0 に統一する。

生成する `decodedArmAgreement` は `decodedArmsCorrect` を使い、復号した rescue と通常・例外経路の両方の ensure を、同じ初期フレームから評価したソース文列と照合する。ハンドラがない場合と、評価が未定義になる場合は外側と内側の Option で区別する。対象は各文列に入ってからの実行であり、例外の配送や Ruby パーサー自体は証明範囲に含まない。

### GEN-01/04/05.YARV.W233 — 例外処理の式を命令列に変換する証明

`EvalScope.sourceExpr` は抽出済みの式を左から右に評価し、変数をソース順の添字で読み書きする。`localIndex` はこの添字と逆順の命令オペランドの対応を示す。`lowerExprCorrect` は式の構造に関する帰納法で、直接評価と変換した命令列が任意の後続命令、初期スタック、指定サイズの局所変数フレームで一致することを証明する。ゼロ除算時には、それ以前に行った代入も結果に含める。

証明書の `sourceExpressionsValid` は、抽出した rescue と ensure の全式について変数番号と演算の引数の数を検査する。`sourceExpressionAgreement` は各式に上記定理を適用する。対象は Prism から取り出した `ArmExpr` の式単位であり、Ruby のパースや例外ハンドラ全体の変換の正しさはこの定理の範囲外。

### GEN-01/04/05.YARV.W232 — 符号付き整数のビット演算

`eval` の整数式と呼び出し元の例外処理で `&`、`|`、`^` を扱う。CRuby の `opt_and`、`opt_or`、`opt_send_without_block` を、メソッド名、引数の数、フラグとともに照合する。最後の命令を単項演算と区別するため、XOR では引数をちょうど一つ要求する。

`EvalScope.signedBits` は整数を無限長の二の補数として読み、任意の二整数とビット位置について三演算の各ビットが対応する論理演算と一致することを示す。実行時の再現には既存の整数サイズ制限がある。`ruby test/gen_eval_static_test.rb -n /bitwise_/` で CRuby との比較、複合代入、未観測分岐、例外処理を検査する。

### GEN-01/04/05.YARV.W231 — 整数の絶対値と別名

`eval` の整数式と呼び出し元の例外処理で、引数のない `Integer#abs` と `Integer#magnitude` を扱う。CRuby の実装名はどちらも `abs` だが、命令と実行時の呼び出し名を区別する。実装が差し替わっていた場合は、結果が同じでも `changed_dispatch` とする。未観測の分岐はモデルの証明後も `unobserved` のまま残す。

`EvalScope.absoluteStep` は両命令のスタック遷移、`EvalScope.absoluteIncludes` は絶対値の抽象計算が具体的な結果を含むことを証明する。CRuby の組み込み実装自体の正しさは前提とする。

### GEN-01/04/05.YARV.W230 — 符号と積を通した非ゼロ性の保持

W229 の合流で得た非ゼロ性を単項の `+` と `-`、および両辺が非ゼロと分かる乗算で保持する。たとえば `k` が −3 または 2 なら `-k * (2 * +k)` は必ず非ゼロになる。一方、`k / 3` は整数除算でゼロになり得る。定数同士の計算結果が絶対値で 1024 ビットを超えるときは引き続き不明とする。

`EvalScope.keptIncludes`、`signIncludes`、`productIncludes` は各演算の抽象値が具体的な整数結果を含むことを示す。検査は `ruby test/gen_eval_static_test.rb -n /nonzero_product/`。

### GEN-01/04/05.YARV.W229 — 異なる非ゼロ整数の合流

例外が起きる位置によって除数が変わっても、すべての到達経路でゼロ以外だと分かれば、合流後にその変数を直接使う除算と剰余でゼロ除算を除外できる。値が一致する場合は定数を保持する。異なる非ゼロ値が合流した後に算術演算を適用すると、結果は不明に戻す。たとえば候補が −3 と 2 なら、2 を引いた結果はゼロになり得る。

Lean の `EvalScope.joinIncludes` は、どちらかの入力が表す整数を合流結果も含むことを証明する。対象は整数の抽象値の合流規則であり、CRuby 全体の意味保存は未証明。検査は `ruby test/gen_eval_static_test.rb -n /nonzero_join/`。

### GEN-01/04/05.YARV.W228 — 例外経路での定数の引き継ぎ

整数の直線式を扱う静的解析で、`eval` 内の各ゼロ除算候補から呼び出し元の変数だけを `rescue` に渡す。`ensure` には正常終了、例外処理の終了、再度の例外を含め、到達する全経路で一致する値だけを渡す。Ruby と Lean の両方で、値が異なる場合や不明な場合は除算の失敗を排除しない。

検査は `ruby test/gen_eval_static_test.rb -n /inherited_divisor/`。対象は既存の命令集合と例外ハンドラに限る。

### GEN-01/04/05.YARV.W227 — 変数と複合式を通した除数の追跡

Ruby と Lean がそれぞれスタックとローカル変数の値を追跡し、定数から計算した
除数でも到達可能な例外経路を判定する。変数はフレームの深さとスロット番号で識別し、
不明な値を代入した時点で以前の定数を破棄する。計算結果の絶対値が 2 の 1024 乗以上なら
不明として両経路を残す。この上限は定数の追跡だけに適用する。
本体、rescue、ensure の間では定数を引き継がず、初期化の有無だけを引き継ぐ。

### GEN-01/04/05.YARV.W226 — 定数の除数と例外経路の到達可能性

除算・剰余の直前に整数定数を積む場合、非ゼロならその地点では例外経路を作らず、
ゼロならそれ以降の代入と正常終了を除外する。Ruby と Lean がそれぞれ本体、
rescue、ensure の命令を調べる。例外が起こり得ない場合は rescue 内の読み出しを
要求しない。変数や式から得た除数では引き続き両経路を検査する。
literalDivisionStep と literalModuloStep は任意の整数、後続命令、フレーム、
残りのスタックについて、この二命令の実行結果を示す。

### GEN-01/04/05.YARV.W225 — 例外経路での代入と読み出し

直線的な整数演算では、最初の除算・剰余より前の代入は、どのゼロ除算でも残る。
rescue はその時点までの呼び出し元への代入を利用できる。ensure では正常終了と
例外経路の両方で代入済みの変数だけを利用し、rescue 内の再例外も考慮する。
Lean の handlerReadsInitialized は、生成した各命令列でこれらの条件を再検査する。
eval 専用の変数は呼び出し元の変数に数えない。除数が実際には非ゼロでも、
この検査では除算・剰余の各地点で例外が起こり得ると保守的に扱う。

### GEN-01/04/05.YARV.W224 — ハンドラーだけが読む引数と初期化状態

eval 本体の integer_inputs と、例外処理を含む caller_handlers.integer_inputs を分ける。
各ハンドラーで代入より先に読む変数は、Prism と CRuby のローカル変数表と
先頭の必須引数を照合した上で、呼び出し元の整数入力として扱う。
別のハンドラーや eval 内の代入が必ず実行されるとは仮定しない。
初期化を確認できない場合は uninitialized_handler_slot、引数表が一致しない場合は
handler_layout_mismatch とし、ハンドラーの source_status を unknown にする。
本体単独の証明はこれらの追加入力に依存しない。

### GEN-01/04/05.YARV.W223 — 例外処理のソースと命令列の対応

暗黙の eval を囲むメソッドの Prism 構文木から rescue と ensure の整数式を取り出す。
Lean が変数の位置と代入結果の扱いを決めて命令列を生成し、sourceHandlers で
W222 の復元結果と照合する。caller_handlers.source_status はこの照合を含む
証明の結果である。抽出だけが成功した場合は unknown とする。
対象は単一の ZeroDivisionError と直線的な整数式であり、Prism の解析、
構文木の直列化、定数・メソッドの解決は引き続き前提となる。

### GEN-01/04/05.YARV.W222 — Lean によるハンドラーの再構成

decodedHandlers は、呼び出し元から別途直列化した命令列と例外処理テーブルを
Lean で読み取り、Ruby 側の抽出結果と一致することを検査する。分岐ラベル、
retry の向き、演算の引数情報、スロット、スタックの深さ、通常時と例外時の
ensure の両方を照合する。callerOutcome は Lean の復元結果を使う。
直列化、元のソースと命令列の結び付け、定数解決、CRuby 自体は引き続き前提となる。

### GEN-01/04/05.YARV.W221 — 呼び出し元の例外処理テーブルの照合

メソッド本体が文字列リテラルを渡す暗黙の eval とその例外処理からなる場合、
caller_handlers に CRuby から抽出した直線的な整数演算の命令列を記録する。
ZeroDivisionError の単一 rescue と ensure を単独または併用できる。
Ruby 側で呼び出し位置、保護範囲、retry、復帰先、再送出、通常経路と例外経路の
後処理の一致を確認する。未対応の形は unknown として本体の証明と区別する。
Lean の callerAgreement は抽出した同一のハンドラーを eval 本体の両モデルに適用する。
抽出自体の正しさ、定数の再定義の不在、全入力での正常終了はこの定理の対象外。

### GEN-01/04/05.YARV.W220 — 暗黙の eval と呼び出し元の例外処理

暗黙の eval で W219 の証明を生成するとき、evalHandled は任意のモデル化済み
rescue・ensure 命令列との合成でもソースと命令の結果が一致することを示す。
eval 固有のフレームを外し、ZeroDivisionError のときだけ指定された rescue を実行する。
ensure が正常終了すれば保留中の値または例外を維持し、更新後の変数を返す。
ensure が失敗すればその例外を優先する。未定義の命令実行は none のままとする。
明示的な Binding は対象外。実際のハンドラーの抽出や catch table との対応は
この定理単独では保証しない。

### GEN-01/04/05.YARV.W219 — eval 本体のゼロ除算と例外時の状態

除算・剰余を含む候補には、正常終了の model_status と別に outcome_certificate を記録する。
Lean の evalOutcome は、対象の整数入力すべてについて、正常終了時の値とフレーム、
または最初の ZeroDivisionError で残るフレームを照合する。除数の評価中の書き込みは
反映し、失敗した複合代入と後続の処理は実行しない。壊れた命令列は none として区別する。
この証明は標準整数演算を使う候補のモデルに限る。呼び出し側の rescue、ensure や
実行時のメソッド解決は証明範囲外で、例外の証明を正常終了や実行済みの根拠に使わない。

### GEN-01/04/05.YARV.W218 — eval 本体の整数除算・剰余

整数の /、%、/=、%= を Int.fdiv と Int.fmod で扱う。負の除数も対象とする。
命令側は除数がゼロなら none を返す。evalScope は全入力での正常終了と
フレームの一致を要求するため、非ゼロ性を計算で確認できない式は証明済みにしない。
実際に観測した値が非ゼロでも、この条件を省略しない。ゼロ除算の例外伝播や
例外時の書き込みはこの正常終了の証明の対象外である。

### GEN-01/04/05.YARV.W217 — eval 本体の整数メソッドの実行記録

本体で観測したメソッド呼び出しを、正規化した命令列から得た順序と照合する。
整数レシーバー、実装元、呼び出し名、標準実装との一致を調べる。
再定義や refinement が値を変えなくても、呼び出しが異なれば changed_dispatch とし、
観測したフレームを証明済みにしない。戻り値や変数の不一致は従来の理由を優先する。
これは実行した経路の追加検査であり、未実行の経路でのメソッド解決は保証しない。

### GEN-01/04/05.YARV.W216 — eval 本体での整数演算と変数更新

静的に列挙した文字列の中で succ、next、pred、単項の正負演算とビット反転を扱う。
evalScope は標準の整数演算を前提に、正規化した命令列の戻り値と各フレームの
最終状態をソース式と照合する。succ と next は異なる命令として記録する。
実行記録のない候補は unobserved とし、実行時の比較は既存の整数範囲内に限る。
戻り値と変数の一致だけでは、本体中の再定義や副作用の不在は証明できない。

### GEN-01/04/05.YARV.W215 — eval の整数比較における単項の正負演算

候補の比較式で単項の +@ と -@ を区別し、元の演算順で Lean のスタック操作に変換する。
CRuby 3.4 では Numeric から継承した +@ と Integer の -@ を照合する。
整数のレシーバー、実装元、呼び出し時点のメソッドが一致する場合に限り実行記録を採用する。
同じ値を返す再定義は changed_dispatch として扱う。

### GEN-01/04/05.YARV.W214 — ビット反転を含む eval 候補の照合

候補の抽出、条件の分割、ソースと命令列の照合、実行時の選択記録で Integer#~ を扱う。
内部実装の呼び出しと再定義を区別し、同じ値を返す再定義も changed_dispatch とする。
候補の選択条件を証明できても、実行されていない候補の命令比較は unobserved のままとする。

### GEN-01/04/05.YARV.W213 — eval の文字列選択と整数のビット反転

整数比較の両辺でビット反転を扱う。ソース側では -x - 1 として表し、
命令側では引数なしの Integer#~ に対応する送信を照合してから negate と pred
に展開する。分岐先は展開前の命令数で追跡する。更新後の変数を読む条件も
対象とする。静的に列挙できる候補文字列と既定の整数演算を前提とする。

### GEN-01/04/05.YARV.W212 — 例外ブロックとハンドラーの整数式

ZeroDivisionError を期待するブロック、ループ、ensure と rescue の命令列で
W207 の演算を展開する。Lean は本体とハンドラーを別々に復元し、展開後の
保護範囲と再開位置、例外時に残る変数の値を照合する。ループは既存の
ステップ制限内で例外に達する場合を対象とする。任意の例外クラスは扱わない。

### GEN-01/04/05.YARV.W211 — 標準マッチャーとローカル変数の整数式

標準マッチャーの実際値、期待値、先行するローカル変数への代入で W207 の演算を扱う。
単項演算を含む引数は分岐の有無にかかわらず ProcPlan で表し、Lean で
元の命令列の展開、引数の評価結果、代入後の状態、スタックの保存を検査する。
整数以外のレシーバーへの単項算術演算や未対応の呼び出しは証明済みとしない。

### GEN-01/04/05.YARV.W210 — 独自マッチャーに渡す整数式

expect の実引数と独自マッチャーの引数で W207 の演算を扱う。
元の命令列を呼び出し位置で区切ってから各区間を展開する。
Bound の checked は各引数の値、引数順、任意の初期スタックと環境の保存を検査する。
対象は静的に復元できる整数式で、任意の Ruby メソッドは実行しない。

### GEN-01/04/05.YARV.W209 — クラス形式のマッチャーでの整数単項演算

整数引数と初期化済みフィールドを読むメソッドで W207 の演算を扱う。
Lean は originalMethod のフィールド参照を保ったまま呼び出しを展開し、
コンストラクターから復元した値を使って decodedMethod を検査する。
コンストラクター内の単項演算やメソッドの再定義は対象外。

### GEN-01/04/05.YARV.W208 — 分岐内の整数単項演算

整数の分岐式とキャプチャ付き独自マッチャーで W207 の演算を扱う。
Lean は元の呼び出し情報を照合し、演算を展開してから分岐先を解決する。
通常モードと outcomes モードで短絡評価を検査する。整数メソッドの再定義は対象外。

### GEN-01/04/05.YARV.W207 — 整数の単項演算と後続値

`YarvSourceBridge.analyze` の直線的な整数式で、`succ`、`next`、
`pred`、単項の `+`、`-`、`~` を扱う。Prism で受信側が整数と判定できる
場合に限る。CRuby の `opt_succ` と `opt_send_without_block` について
メソッド名、フラグ 16、引数 0 の組み合わせを検査する。Lean は生の
命令列から `decodeIntegerBlock` で算術命令列を構成し、ソースから得た
式のコンパイル結果と照合する。出力の instructions は展開後の命令列で、
証明内の rawBlock は展開前の呼び出し情報を保持する。

`unaryIntegerLaws` は単項マイナス、整数ビット反転、単項プラスの
算術展開を示す。対象は組み込みの整数演算を使うモデルである。
メソッドの再定義、任意の受信側、分岐内の単項呼び出し、CRuby の
実装自体の正しさはこの証明の範囲に含めない。

### GEN-01/04/05.YARV.W181 — 計算した添字と C long の境界

`compileIndex_returns` は配列式と整数の添字式が評価できる場合に、生成した
YARV モデルが負の添字と範囲外の nil を含めて `rubyIndex` と一致することを示す。
`compileNativeIndex_returns` は配列と計算済み添字がスタックに積まれることを証明し、
添字が生成環境の C long の範囲を外れるときに `runNativeIndex` が RangeError を
返すことを示す。幅は Ruby の `pack("l!")` から取得する。別の C long 幅の環境に
証明を移す場合は再生成が必要。任意オブジェクトの to_int は対象外。

### GEN-01/04/05.YARV.W180 — 配列構築の直線性と返却値

`compileArrayItems_straight` は任意の有限な ArrayItem の木について、配列構築時の
命令がすべて直線的に実行できることを示す。W179 の直線性の前提はこの定理で
導出する。`compileArrayItems_returns` は各要素の評価が成功する場合、
構築命令に leave を続けたプログラムが元の順序で同じ配列を返すことを示す。
空配列、定数配列の一括生成、動的な要素、入れ子を含む。対象は Lean 内の
ArrayItem から YARV モデルへの変換であり、Ruby ソースの構文解析は含まない。

### GEN-01/04/05.YARV.W179 — 配列構築から比較結果の返却まで

`intComparison_total` は有限整数列の各要素について復元済みの比較が値を返すことを示す。
`rawArrayScan_returns` は、命令列全体の復元結果が配列構築、比較、返却の順であり、
構築部分が直線的に実行でき、ソース式の評価が同じ順序の整数列になる場合に、
比較ブロックの走査と復元した YARV プログラムが同じ真偽値を返すことを示す。
生成する `rawProgram_agrees` でこれらの前提をマッチャーごとに検査する。
対象は正規化した命令列であり、CRuby のパーサや最適化全体は証明範囲に含まない。

### GEN-01/04/05.YARV.W178 — 比較ブロックの復元と実行の一致

`decodeRawTest` は正規化した命令列の末尾から、配列の量化メソッド、
比較演算子、左右の式を復元する。復元に成功する任意の命令列について、
`runRawTest_decode` は任意の整数引数と要素で比較結果の一致を示す。
`runRawScan_decode` は同じ結果を任意の有限整数リストの走査に拡張する。
生成する証明では両定理に実際の命令列を渡し、復元結果との一致を検査する。
配列を構築する前段の命令や CRuby コンパイラ自体の正しさはこの二定理の範囲外。

### GEN-01/04/05.YARV.W177 — 整数の不等比較

配列の比較ブロックで `!=` を扱う。CRuby 3.4 の `opt_neq` が持つ
`==` と `!=` の呼び出し情報を順序どおり Lean に渡す。両方のフラグと
引数数を検査し、片方だけの命令や順序が逆の命令は受理しない。
`[actual,other].none? { _1 != other }` から `actual == other` を検証する例は
組み込み整数の比較を前提とする。独自の等値演算子の意味は含まない。

### GEN-01/04/05.YARV.W176 — 配列の比較ブロックでの暗黙引数

CRuby 3.4 で `[actual,limit].all? { it <= limit }` と
`[actual,limit].all? { _1 <= limit }` を明示引数と同じ要素参照に変換する。
Prism で暗黙引数の種類を判定し、CRuby の命令列では引数数とローカル数が
ともに 1 であること、ローカル表と引数情報の組が対応していることを確認する。
暗黙の `it` は通常の名前付き変数と区別する。`_2` や複数引数、
追加のブロックローカルはこの変換の対象外とする。

### GEN-01/04/05.YARV.W175 — 配列要素を比較の両辺で参照する

整数配列の `all?`、`any?`、`none?`、`one?` で、比較の右辺だけに要素が現れる
`floor-1 < v` や、両辺に現れる `v-i < y-(v*2)` を読み取る。
左右の式を元の順序で復元し、同じブロック引数を参照するすべての箇所に
同じ要素を渡す。要素を参照しない条件と、復元した左右の式が同一の条件は
候補から除外する。一般の恒真・恒偽判定は行わない。

### GEN-01/04/05.YARV.W174 — 比較ブロック内の単項マイナス

配列の量化メソッドに渡す整数比較で、要素や捕捉した変数を含む式に
単項マイナスを使える。CRuby 3.4 の `opt_send_without_block` で
セレクタが `-@`、フラグが 16、引数が 0 個のとき、式を `0 - x` に復元する。
Lean の `runOperand_decode` と `runOperands_decode` は整数スタックで
符号を反転した結果と復元式の評価が一致することを示す。
組み込み Integer の演算を前提とし、演算子の再定義や任意のオブジェクトへの
動的ディスパッチはこの証明に含まれない。

### GEN-01/04/05.YARV.W168 — 比較ブロックのスタック実行と式評価の一致

runOperand は正規化した CRuby 命令を整数スタックで実行する。式の復元に
成功した任意の命令列について、runOperands_decode は実行後のスタックが
復元した各式を評価した値の列と等しいことを示す。初期スタックが空で
ない場合も含む。減算では先に取り出した値が右辺になる。

整数比較ブロックの証明書には次の定理を含める。

- rawComparison_agrees は、任意の整数引数と要素について、命令列の
  スタック実行と構文木から得た比較式が同じ結果になることを示す。
- rawScan_agrees は、任意の整数列について、両方の比較方法を同じ
  短絡評価規則で実行したとき、結果とブロックの呼び出し回数が一致することを示す。

対象は取り込み済みの比較ブロックである。CRuby のバイナリを読み取る
Ruby コード、組み込み演算子の再定義、一般のブロック配送は証明に含まない。

### GEN-01/04/05.YARV.W169 — 絶対値で選ぶ eval の文字列

整数の `abs` と `magnitude` を条件式の両辺で扱う。例えば
`eval(x.abs < (x+7).magnitude ? "x + 7" : "x - 2")` では、
符号を仮定せずに条件を式として保存し、選択されなかった候補も解析する。
EvalOperand.magnitude_lt は任意の整数 x と上限 t について、
絶対値が t 未満という条件が `-t < x && x < t` と同値であることを示す。

実行時には CRuby の組み込み実装と呼び出されたメソッドを照合する。
Ruby で再定義された abs が同じ値を返しても、その呼び出しを組み込みの
観測証拠として扱わない。未実行の分岐には静的な証明のみがあり、
実際の命令との比較は unobserved のまま残る。任意の動的な文字列生成や
アプリケーション全体の動作はこの証明の対象外。

### GEN-01/04/05.WAL.W170 — 複数行の重み付き整合性

`ruby tools/gen_wal.rb MODEL.json NEW_OUTPUT_DIR` の invariants には、
従来の行名の配列に加え、行名を符号付き整数の係数に対応させたオブジェクトを指定できる。
次の例では、在庫数が「箱数 × 3 ＋ ばらの個数」と一致することを検証する。

```json
{
  "db": {"stock": 20, "boxes": 4, "loose": 8},
  "invariants": [[{"stock": 1, "boxes": -3, "loose": -1}, 0]],
  "threads": [
    [["begin"], ["db_add", "boxes", 1], ["db_add", "loose", -3], ["commit"]],
    [["begin"], ["db_add", "boxes", -2], ["db_add", "loose", 6], ["commit"]],
    [["begin"], ["db_add", "boxes", 2], ["db_add", "loose", -6], ["commit"]]
  ],
  "guards": [["loose", ">=", 3], ["boxes", ">=", 2], ["loose", ">=", 6]],
  "bounds": {"boxes": [0, 20], "loose": [0, 20]}
}
```

係数はゼロ以外の符号付き64ビット整数、右辺は符号付き64ビット整数とする。
SQLite からコミットごとに行を読み出し、積和は Ruby と Lean の多倍長整数で計算する。
単純合計と全係数が1の重み付き合計の一致は total_unit_weights で証明する。

any_order_invariants は入力順に、各条件の証明状況を返す。各更新列が条件を
保ち、分岐の両側でも保存が成り立つ場合、invariantPrefix は許可された操作の
任意の有限列について、指定した初期状態から各コミット後の等式を証明する。
繰り返しやガードによるスキップも含む。証明できない条件は unknown とする。
この証明はトランザクション内の途中状態、SQLite の実装、整数の格納範囲、
行ごとの上下限の保証を含まない。格納範囲と上下限はそれぞれ
any_order_int64 と any_order_bounds で確認する。

### GEN-01/04/05.WAL.W171 — 複数行の等式から上下限を証明する

W170 の在庫例では、ばらの個数の下限は箱詰め前のガードから、上限は
箱を開ける操作の増加量から証明できる。箱を開ける取引を3件に増やすと、
増加量の単純合計による上限は 26 になる。この場合も箱数が非負であり、
在庫数が 20 で変わらず、在庫数 = 箱数 × 3 ＋ ばらの個数が保たれるため、
ばらの個数は 20 以下と分かる。

下限と上限を個別に計算し、全分岐で保たれる重み付き等式を使って
別の行の範囲を絞る。整数の下限は切り上げ、上限は切り捨てる。
複数の等式を順に利用できる。探索は行数と同じ回数まで繰り返し、
指定した上下限を前提として使わない。Lean の property_plan_order と
total_plan_order を使い、生成した safePlanRow 定理で根拠を再検証する。

any_order_bounds の対象は、指定された各取引を一度ずつ並べた任意の順序での
各コミット後の値である。取引の任意回数の反復、コミット前の一時的な値、
未証明の等式に依存する結論にはこの保証は及ばない。

### GEN-01/04/05.WAL.W173 — 未確認メッセージの配送順

差分配送（`outbox: "delta"`）の `attempts` には従来の文字列と `[rank, outcome]` を混在できる。
各試行で未確認の行を新しい順に並べ、0 始まりの位置を未確認件数で割った余りで選ぶ。
文字列は位置 0 に相当する。位置は 0 から 2⁶³−1、試行は 1〜64 件。
`drop` は未配送、`lost` は受信後に確認応答を紛失、`ok` は受信と確認を表す。
選択した版を `selected_revision` に記録し、空なら null とする。

Lean の `GenWal.ranked_converges` は固定済みの有限ログについて、ログ長以上の
`ok` があれば任意の選択順で未確認がなくなり、受信側の状態、適用版、効果数が
順次実行と一致することを示す。`GenWal.ranked_eventually` は任意の時点以後に
また `ok` がある場合の最終的な一致を示す。実ネットワークでの応答の発生は仮定であり、
未確認が残る実行は `unknown` とする。

### GEN-01/04/05.WAL.W172 — 取引を任意回数繰り返す場合の保証

同じ取引を何度でも選べる場合は、各取引を一度だけ数えた増減量の合計を
根拠に使えない。例えば残高 5 から 2 を引く取引と 2 を足す取引は、
どちらを先に実行しても残高が非負になる。一方、引く取引だけを3回選ぶと
残高は −1 になる。

W170 の在庫例では、箱詰めには必要なばらの個数、開封には必要な箱数が
あることをガードで確認する。これらの下限と在庫数の保存則から、繰り返し
回数を制限せずに、箱数とばらの個数の上下限を証明できる。

| レポートの項目 | 各取引の回数 | 検証する値 |
| --- | --- | --- |
| any_order_bounds | 各1回 | 各コミット後の指定範囲 |
| any_order_int64 | 各1回 | 取引途中を含む各書き込みの符号付き64ビット範囲 |
| repeated_bounds | 各0回以上 | 各コミット後の指定範囲 |
| repeated_int64 | 各0回以上 | 取引途中を含む各書き込みの符号付き64ビット範囲 |

property_plan_schedule と total_plan_schedule を使い、許可された操作だけから
なる任意の有限列について証明する。repeatedPrefix はその任意の接頭辞、
repeatedWrites はさらに次の取引の各書き込みまで扱う。必要な下限や上限を
導けない場合は unknown とする。コミット時に元の値に戻る更新でも、途中で
SQLite が整数を REAL に変換する可能性があるため、実DBとの対応には
関係する全行の repeated_int64 も確認する。対象はモデルに含めた整数行であり、
内部のリビジョン番号、配信回数、停止性はこの保証に含めない。
