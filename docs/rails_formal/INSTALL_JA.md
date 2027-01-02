# RailsFormal 診断CLI 導入・オフライン運用・更新・復旧ガイド (Issue #212)

本書は #198 の静的な読み取り専用診断処理 (`RailsFormal::ReadOnlyInventory`) を、
単独 CLI 配布物としてビルド・検証・オフライン導入・更新・ロールバック・復旧する手順を
日本語で記録する。実際の公開・アップロードは本作業に含めない。

## 1. 配布物の仕様と同梱物 (OPS4.C1)

- 配布形式: 自己完結ディレクトリ + `manifest.json` + `SHA256SUMS` + 決定的 POSIX tar
  (`<output>.tar` / `<output>.tar.sha256`)。Gem 公開は行わない単独 CLI 配布である。
- 対応OS (Supported OS): Linux / macOS / Windows。
- Ruby: `>= 3.2` (CI 実績: 3.4.13 / 4.0.10)。Ruby 処理系自体は同梱せず別途必要。
- 依存の固定版 (Dependencies):
  - `prism` 1.9.0 (必須、事前取得済み gem。実行時ネットワーク取得なし)
  - `rbs` 4.1.3 (任意、事前取得済み gem。欠損時は RBS を `unparsed` として保持)
  - `psych` (Ruby 標準ライブラリ、必須)
  - `git` (任意のホストツール。読み取り専用の HEAD / status のみ)
- 必要容量 (Disk): `manifest.json` の `contents.total_bytes` と
  `contents.required_disk_bytes` に記録する。展開後の容量は `SHA256SUMS` 検証前に確認できる。
- 同梱物 (Bundled): `payload/bin/rails_formal_diagnose.rb`、
  `payload/lib/rails_formal/gap_212_distribution.rb`、
  `payload/lib/rails_formal/checkout_git.rb`、
  `payload/lib/rails_formal/read_only_inventory.rb`、`payload/lib/rails_formal/offline_guard.rb`、
  `payload/LICENSE`、日英ドキュメント、`payload/VERSION`。
- 同梱しないもの: 開発 checkout、対象 Rails プロジェクト、DB、Lean toolchain、`.git`、
  アップロード/公開処理。
- `manifest.json` には対象 commit、版 (`1.0.0`=v1 / `2.0.0`=v2)、対応OS、Ruby 要件、
  依存固定版、全同梱ファイルの SHA-256 と容量、別途必要処理系を記録する。

## 2. オフライン導入とネットワーク遮断 (OPS4.C2)

- インストールは空のディレクトリに対して行い、開発 checkout を参照しない。
- インストール前に `verify` が `manifest.json`、`SHA256SUMS`、全同梱ファイルの
  SHA-256、対応OS、Ruby 版、必須依存を検証する。欠損依存・破損配布物・未対応版は成功にしない。
- ネットワーク遮断 (Offline): 診断サブプロセスは環境変数
  `RAILS_FORMAL_OFFLINE=1`、`DISABLE_NETWORK=1`、`NETWORK_ALLOWED=0`、
  `HTTP_PROXY`/`HTTPS_PROXY`/`ALL_PROXY=http://127.0.0.1:9`、`NO_PROXY=` を設定し、
  `OfflineGuard` が `TCPSocket`/`UDPSocket`/`Socket.tcp`/`Socket.udp`/`Socket.getaddrinfo`
  を拒否する。外部送信は行わない。

## 3. 外部中立 Rails プロジェクトの読み取り専用診断 (OPS4.C2)

- 診断は 1 コマンドで実行でき、対象の Ruby コードを読み込まず、DB を開かず、
  書き込みも行わない。
- 実行前後にプロジェクト内全ファイル (`.git` を除く通常ファイル) の一覧・容量・SHA-256、
  Git の HEAD / status、DB ファイルの SHA-256 を取得し、不変であることを検証する。
- JSON (`--format json`) は機械可読結果、`--format text` と `human_explanation` は
  人間向け説明を出力する。

## 4. バージョンアップ・ロールバック・破損更新の自動復旧 (OPS4.C3)

- v1 (`1.0.0`) 導入後に v2 (`2.0.0`) へ `upgrade` すると、旧版の証拠は
  `invalidated` (`invalidation_reason=version_changed`) となり、設定 (`config`) は保持される。
- `rollback --version v1` で v2 から v1 に戻すと v2 の証拠は失効し、v1 の旧証拠も
  自動的に有効化されない。復旧後に `diagnose` を再実行して再検証証拠を記録する。
- 破損した更新パッケージ (Corrupt package) を `upgrade` に渡した場合、検証段階で失敗し、
  既存版のディレクトリと状態は変更されず自動復旧 (Recovery) される。
  `upgrade` は `recovered_after_failed_update` を返し終了コード 1 とする。
  `verify-install` と再 `diagnose` で既存版が利用可能であることを確認する。
- 既存版を失わないため、更新は staging ディレクトリで検証してから置換する。

## 5. #198 参照結果との判定一致と改ざん検出 (OPS4.C4)

- `diagnose-dev` は #198 の `RailsFormal::ReadOnlyInventory` を同じ入力に実行する参照結果、
  `diagnose` は導入済み配布物のバンドルスクリプトから実行した結果である。
- `compare` は実行メタデータ (tool_origin、package_version、manifest、パス、時刻) を除いた
  判定 (`verdict` / `verdict_digest`) を比較し、一致時は `matched`、差分時は `mismatched` と
  差分理由を説明する。
- 意図的な改ざん (Tamper): 対象ファイル変更による入力差分、配布物出力の改ざん、
  `verdict_digest` の不整合はいずれも `mismatched` として検出し成功扱いしない。

## 6. 制約・反例 (Limitations / Counterexamples)

- 診断は静的読み取り専用インベントリであり、実行時挙動やアプリ全体の等価性を証明しない。
- 欠損依存、破損配布物、未対応版、対象内への出力指定、秘密情報/シンボリックリンクを含む対象は拒否される。
- ネットワーク遮断は環境変数と Ruby ソケットフックによるプロセス内制御であり、
  OS レベルのファイアウォールではない。
- 反例 fixture: 破損 tar (`digest_mismatch`)、欠損依存 (`missing_dependency`)、
  未対応 Ruby (`unsupported_ruby`)、改ざん対象ファイル (`verdicts_differ`)。
- 実際の公開・外部アップロードは実施しない。証拠は中立 fixture のみで記録する。

## 7. 実行可能なコマンド手順 (日英共通)

以下は `$WORK` を作業ディレクトリ、`$TARGET` を外部の中立 Rails プロジェクトとして実行する。
`# expect_exit=1` は破損更新が自動復旧されつつ失敗終了コード 1 を返すことを示す。

```rf212-commands
ruby tools/gap_212_distribution.rb build --output "$WORK/dist/v1" --version v1
ruby tools/gap_212_distribution.rb verify --package "$WORK/dist/v1.tar"
ruby tools/gap_212_distribution.rb install --package "$WORK/dist/v1.tar" --install-root "$WORK/install" --offline
ruby tools/gap_212_distribution.rb verify-install --install-root "$WORK/install"
ruby tools/gap_212_distribution.rb diagnose-dev --target "$TARGET" --output "$WORK/dev-report.json" --repository neutral_doc_app
ruby tools/gap_212_distribution.rb diagnose --install-root "$WORK/install" --target "$TARGET" --output "$WORK/v1-report.json" --repository neutral_doc_app --offline
ruby tools/gap_212_distribution.rb compare --reference "$WORK/dev-report.json" --candidate "$WORK/v1-report.json"
ruby tools/gap_212_distribution.rb build --output "$WORK/dist/v2" --version v2
ruby -e "File.binwrite(ARGV[1], File.binread(ARGV[0])[0, 32])" "$WORK/dist/v2.tar" "$WORK/corrupt-v2.tar"
ruby tools/gap_212_distribution.rb upgrade --package "$WORK/corrupt-v2.tar" --install-root "$WORK/install" --offline # expect_exit=1
ruby tools/gap_212_distribution.rb verify-install --install-root "$WORK/install"
ruby tools/gap_212_distribution.rb diagnose --install-root "$WORK/install" --target "$TARGET" --output "$WORK/recovered-report.json" --repository neutral_doc_app --offline
ruby tools/gap_212_distribution.rb upgrade --package "$WORK/dist/v2.tar" --install-root "$WORK/install" --offline
ruby tools/gap_212_distribution.rb diagnose --install-root "$WORK/install" --target "$TARGET" --output "$WORK/v2-report.json" --repository neutral_doc_app --offline
ruby tools/gap_212_distribution.rb compare --reference "$WORK/dev-report.json" --candidate "$WORK/v2-report.json"
ruby tools/gap_212_distribution.rb rollback --install-root "$WORK/install" --version v1
ruby tools/gap_212_distribution.rb verify-install --install-root "$WORK/install"
ruby tools/gap_212_distribution.rb diagnose --install-root "$WORK/install" --target "$TARGET" --output "$WORK/v1-restored-report.json" --repository neutral_doc_app --offline
ruby tools/gap_212_distribution.rb compare --reference "$WORK/dev-report.json" --candidate "$WORK/v1-restored-report.json"
```

## 8. 終了コードと証跡

- 終了コード: `0` 成功、`1` 検証拒否/比較不一致/破損更新の自動復旧、`2` 入力・引数エラー、
  `3` 読み取り専用ポリシー拒否、`124` タイムアウト。
- CI では日英両文書のコマンドブロックを `verify-docs` で実行し、各コマンドの終了コードを検証する。
- 証跡は `rails_formal/evidence/gap_212_evidence.json` に commit、版、コマンド、exit、
  入力/出力 SHA-256、未実行状態、制約、TCB を機械可読に記録する。
