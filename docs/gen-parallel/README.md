# GEN-01〜09 並列実装計画

対象は stockedge/lean-ruby-transpiler #290〜298 の各 GEN-0n.W1。調査基準は origin/main 2df34b6。作業中の 2506d89 は分岐しているため混ぜない。起動時に再fetchし、Issueや共通規約が変わっていれば添付内容を更新する。

## 完了依存 DAG

実線はIssue記載の直接依存。破線は同じW1内の準備成果の引き渡し。準備8件は開始時から独立に実行できる。PはPRや新規Wを意味しない。

```mermaid
flowchart LR
 A["01 抽出"] --> B["02 集約"] --> C["03 AI候補"] --> D["04 Lean変換"]
 A --> E["05 含意"]
 B --> E
 D --> E
 E --> F["06 厳密性"]
 C --> G["07 反例"]
 D --> G
 E --> H["08 CLI"]
 F --> H
 G --> H
 H --> I["09 独立評価"]
 P2[準備02] -.-> B
 P3[準備03] -.-> C
 P4[準備04] -.-> D
 P5[準備05] -.-> E
 P6[準備06] -.-> F
 P7[準備07] -.-> G
 P8[準備08] -.-> H
 P9[準備09] -.-> I
```

最長の依存列は01→02→03→04→05→06→08→09。04の後に05と07を同時起動し、05が通れば07の終了を待たず06へ進む。08は05・06・07が揃ってから。実時間では07の長さによって律速が変わる。

## 4枠の投入順

|枠|初回|空き次第|
|---|---|---|
|A|run-01|準備済みの02→03→04を優先し、次に05→06|
|B|prep-02|prep-03→prep-04。04受入後にrun-07|
|C|prep-09|独立評価表を固定。prep-08、その後は統合検査|
|D|prep-05|prep-06→prep-07。必要ならBの準備を引き取る|

全枠の同期は不要。準備済みで依存が通った本実装を優先し、準備と本実装を同一worktreeで同時に走らせない。枠が9つ使える場合はrun-01とprep-02〜09を同時投入できる。#95に従い依存未達時はinterface、fixture、負例だけ。完了扱いしない。準備は任意で、本実装だけ送る場合も独立期待値を先に作る。

## 起動方法

同じフォルダの17本は各々が単独で送れる全文。OpenCodeの新規セッションに1本だけ貼るか、以下をPowerShellで使う。既存ラッパーはW全体を実行するため準備指示と併用しない。モデル一覧で確認できた通常版は opencode-go/deepseek-v4.1-flash。1214固定のIDは未確認。厳密な版指定が必要ならプロバイダーの表示で照合してから起動する。Fast版に代替しない。

元のリポジトリで一度だけ実行。計画ファイルはworktree外の元パスから添付する。

```powershell
git fetch origin main
$env:GEN_PROMPTS = (Resolve-Path docs/gen-parallel).Path
$env:GEN_ROOT = (Get-Location).Path
$base = git rev-parse origin/main
git worktree add -b gen/integration ../gen-integration $base
foreach ($n in 1..9) {
  $id = '{0:D2}' -f $n
  git worktree add -b "gen/w$id" "../gen-w$id" $base
}
```

各ターミナルで元リポジトリから実行する例。番号とphaseを表に合わせる。実行前に #95 と対象Issueへの gh アクセス、Ruby・Lean依存、各worktreeの設定を確認。自動承認は付けない。

```powershell
$id = '02'
$phase = 'prep'
$p = (Resolve-Path "docs/gen-parallel/$phase-$id.md").Path
Set-Location "../gen-w$id"
opencode.cmd run --model opencode-go/deepseek-v4.1-flash --agent implementation --file $p "添付の冒頭に指定した範囲だけを実行してください。"
```

## 引き渡しと受入

1. 統合担当が各準備差分を確認し、担当ブランチに明示したファイルだけをコミットする。実装担当には09の独立評価用の正解を渡さない。段階名E/G/H/L/P/S/Dはプロンプト内の論理名。各出力担当が既存schema、呼出し、公開fixture、型、版、安定IDの対応を記録し、消費側と照合する。特に03と04で許可演算、Int/Bool、除算、例外を合わせる。
2. 統合担当だけが受入済みの変更を gen/integration に順に取り込む。各run直前に担当worktreeをcleanにし、git merge gen/integration で前提を取り込む。競合は統合担当が解消。準備は同一Wのローカルコミットに留め、1 Wにつき1 PR。並行する05と07は同じ04受入SHAから分岐できる。06は05受入SHAから開始。共有CLIは08のみが編集。Rails.leanなど共通登録が必要なら担当別パッチ案を統合担当が一本化する。
3. 受入はC1〜C3の実証、元IDと成果物、型・公理、反例、exitと件数を独立確認。実行ディレクトリ、DB、ポート、state、証拠出力を分離。blocked/error/unknown/unsupportedを後続の成功依存に使わない。変更された入力を参照した下流の証拠だけを無効化して再実行する。
4. 08で07の再提案を04〜06へ戻す。これは生成候補ごとの有限回の実行で、作業DAGには循環を追加しない。09は統合SHAのclean checkoutで評価。既存Rails/TestSubsumption.leanの保証は形式化済み期待値に限定される。抽出の忠実性、含意、充足、厳密性、実装一致、業務承認を分ける。自動Close・main直接pushはしない。

