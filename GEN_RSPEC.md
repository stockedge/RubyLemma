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
