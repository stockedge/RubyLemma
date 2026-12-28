今回は本実装。前提作業はGEN-01、GEN-02、GEN-04。統合済みの実成果物と準備済みテストを確認し、不足時は契約・fixture・負例までに留める。
E + G + L → P。既存SubsumesとApplicableを特殊化。各入力で前提を別証明し、∀ f, Candidate f → OriginalRSpec f を構成。元の対象ID一覧と定理型を生成器から独立に照合。訓練分だけを全件としない。
変更後は該当テスト、実Ruby/RSpec、該当Leanの lake env lean、差分と回帰を実行。証明は実際の生成物を独立に型・公理監査。単なるLean終了コードやJSONの自己申告では合格にしない。
必須の負例・境界：一件脱落、期待値反転、除外前提、別候補の証明差し替え、空の連言。

# [GEN-05] 一般化候補から元のRSpec全期待値への含意をLeanで証明する（#294 / GEN-05.W1）
このIssueのW1だけを担当。AGENTS.mdと gh issue view 95 --json body -q .body の共通作業プロトコルを読み、最初に git status --short、git rev-parse HEAD、git log -1 --oneline を記録。最新origin/mainと割り当て済み統合SHAの差を確認。自分でmerge、push、PR、Issue操作、他担当起動をしない。
既存の対応箇所をC1〜C3別に示し、未達分だけ扱う。関連テストの変更前baseline→独立期待値→再現負例→最小変更の順。テストは1件120秒、Leanは1モジュール300秒を目安に明示的に制限。時間切れは成功にしない。中立fixtureと記録応答のみ。外部AIへの追加送信、秘密情報や実務データの読み出し禁止。
検証器・共通schema・依存ロックは変更しない。sorry/admit/未承認axiom、前提強化、fixture決め打ち、テスト弱化禁止。依存不足blocked、baseline異常error、対象外unsupported、証明未決unknown。#95の証拠項目をローカルに保存。終了時にIssue/W、変更パス、コマンドとexit、件数/失敗、定理型・公理・限界、実ランタイム差分、反例、未達、次の作業を報告。未実行を明記。

参照候補は Rails/TestSubsumption.lean、test/cross_file_subsumption.lean、tools/spec_workflow.rb の cmd_subsumption。パス省略のRubyライブラリは lib/rails_formal/ 以下。baseline候補は ruby -Itest test/lean_test_subsumption_test.rb。リポジトリの依存管理と実在パスに合わせる。
編集範囲は 自担当専用の lib/rails_formal/gen05*、Rails/Gen05*、test/gen05*、test/fixtures/gen05/ のみ。新規パスは必要な場合の案。既存機能を呼び出し、重複実装しない。共有部の追加変更が必要ならパッチ案を報告する。

共通の受け渡し規約（論理名。既存schemaと実際の型・パス対応を優先）
E=期待値と元の全対象ID、出典、入力、型、前提、時点、極性、除外理由。G=グループとEへの逆引き、矛盾、訓練/評価区分。H=型付き候補、対象、定義域、前提、結論、参照ID、版。L=Hに対応するLeanのpre/relと定理型。P=適用と含意、全対象の照合結果。S=充足・厳密性・未観測証人。D=識別入力・予測・実測・再検査依頼。
各段階で入力版、由来、候補ID（候補生成後）、入出力ハッシュを結ぶ。勝手に新しい共通schemaを作らない。接続不一致は最小の失敗例を添えて返す。

## 登録済みIssue
## 目的
RailsのRSpecから推測した一般仕様が、元の期待値をすべて導くことをLeanで検証する。関連ロードマップは #50。

前提作業　GEN-01 #290、GEN-02 #291、GEN-04 #293
関連Issue　#12 #13

## GEN-05.W1
対象関数 f について ∀ f, Candidate f → OriginalRSpec f を生成し、各具体例への特殊化と前提の成立を証明する。

## 受け入れ条件
- [ ] GEN-05.C1　全対象IDと証明済み連言の対応を独立に検査する。期待値の反転、例の欠落、入力を除外する前提を成功扱いしない。
- [ ] GEN-05.C2　Lean kernelで命題型と公理を監査する。有限観測の一致、候補の充足可能性、実装の正しさは別判定にする。
- [ ] GEN-05.C3　#95 の共通作業プロトコルに従う。最新mainと既存実装を確認し、変更前テスト、独立した期待値と負例、変更後の回帰・差分検査を記録する。

## 完了報告
コミット、変更ファイル、実行コマンド、終了コード、件数、反例、Lean定理と証明範囲、実ランタイム比較、未達事項、次の作業IDを記載する。依存不足は blocked、証明未決は unknown とし、未実行・unsupported を成功に含めない。自動Closeは行わない。

上記Issueは受入条件。今回の範囲は冒頭の指示に限定する。
