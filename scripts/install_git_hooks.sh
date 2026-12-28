#!/usr/bin/env bash
# リポジトリ管理下の .githooks を有効にする (clone ごとに 1 回実行する)。
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
git -C "$repo_root" config core.hooksPath .githooks
echo "core.hooksPath = .githooks (pre-push で scripts/check_publish_safety.sh を実行する)"
