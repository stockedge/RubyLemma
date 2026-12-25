# Orca で Gemini と DeepSeek を使う

Orca の Plain Shell で対象リポジトリのルートを開く。Node.js、agy、OpenCode 2 系が必要。
別の VM で使う場合は scripts/orca.cjs と opencode.jsonc、AGENTS.md を含む作業コピーを用意する。
agy login と OpenCode の /connect で各契約のアカウントにログインする。
agy models と opencode models で下記のモデルが見えることを確認する。

- Gemini の gemini-pro-orchestrator が計画、委譲、差分確認、受入判定を担当する。
- opencode-go/deepseek-v4.1-flash が implementation エージェントで作業する。
  1214 は提供元の配信版で、日付の固定はできない。
  Global リージョンへのコード送信が許可されている場合に使う。
  追加課金を避けるには事前に各契約の超過利用設定を確認する。

## 操作例

```sh
node scripts/orca.cjs start
node scripts/orca.cjs start "Issue #123 の W1 を調査し、変更前に計画を提示して"
node scripts/orca.cjs review "現在の差分を W1 の受入条件に照らして確認して"
node scripts/orca.cjs worker "ファイルを変更せずテストの配置を調査して"
node scripts/orca.cjs smoke
```

start と review は対話式。smoke は Gemini に Worker の起動を依頼する疎通試験で、
期待値は 11371。権限確認で止まる環境では start で同じ依頼を行い、コマンドを確認して承認する。
各呼び出しは契約枠を消費する。Worker は呼び出し元のディレクトリで動く。
別 worktree ではそのルートから元の scripts/orca.cjs を絶対パスで呼べる。
未コミットの変更は新規 worktree に引き継がれない。
権限は既存設定に従い、レビュー専用や変更範囲の指示はプロンプトによる制約。
