#!/usr/bin/env bash
# 公開前に「コミット/公開され得るファイル」へ社内由来の情報が混入していないか検査する。
# 対象: 追跡ファイル + 未追跡かつ .gitignore されていないファイル (= `git add -A` で入るもの)、
#       コミット履歴の author/committer メールアドレス。
# --revision REV を付けると、作業ツリーではなく REV のツリーと REV の祖先履歴を検査する
# (pre-push フックが「実際に push されるもの」を検査するために使う)。
# 出力は file:line と規則名のみ。一致した本文は出さない (検査ログ自体を漏洩源にしない)。
# 使い方: scripts/check_publish_safety.sh [--revision REV] [repo_root]    違反があれば exit 1
set -euo pipefail

revision=""
if [[ "${1:-}" == "--revision" ]]; then
  [[ -n "${2:-}" ]] || { echo "--revision requires a value" >&2; exit 2; }
  revision="$2"
  shift 2
fi

repo_root="$(cd "${1:-$(dirname "${BASH_SOURCE[0]}")/..}" && pwd)"
cd "$repo_root"
if [[ -n "$revision" ]]; then
  git rev-parse --verify --quiet "${revision}^{commit}" >/dev/null || { echo "unknown revision: $revision" >&2; exit 2; }
fi

# 各パターンは [x] 形式の括弧を挟み、このスクリプト自身の文面にはマッチしないようにしている。
# 規則名<TAB>ERE。大文字小文字は区別しない。
case_insensitive_rules=(
  $'company-name\t[s]mart[h]r'
  $'company-name\t[k]ufu'
  $'product-name\t(^|[^[:alnum:]_])[h]anica([^[:alnum:]_]|$)'
  $'personal-email\t[i]ssei[.]mori'
  $'private-repository\truby-lean-[p]rivate'
  $'private-doc\t[p]rivate_[a-z0-9_]*\\.md'
)
# 大文字小文字を区別する規則 (絶対パスは Users が大文字の macOS ホームのみ狙う)。
case_sensitive_rules=(
  $'home-path\t/[U]sers/[A-Za-z0-9._-]+/'
)
# 一時ディレクトリの絶対パスは実行ログの記述として正当に出るため、失敗ではなく警告に留める。
# ただし private checkout 名などが混ざり得るので、目視確認の入口として毎回出す。
warning_rules=(
  $'host-temp-path\t/[p]rivate/(tmp|var)/'
  $'host-temp-path\t/[v]ar/folders/'
)
# 追跡/コミットされると困るファイル名 (basename の glob)。
forbidden_file_globs=('PRIVATE_*' '.slop-*.json' '*.sqlite3' '*.sqlite3-wal' '*.sqlite3-shm' '.env' '.env.*' '*.pem' '*.key')
forbidden_email_pattern='@[s]mart[h]r|[s]mart[h]r[.]co'

violation_count=0
warning_count=0

report_violation() {
  echo "VIOLATION $1"
  violation_count=$((violation_count + 1))
}

report_warning() {
  echo "WARNING $1"
  warning_count=$((warning_count + 1))
}

list_pattern_matches() {
  local grep_case_flag="$1" pattern="$2"
  if [[ -n "$revision" ]]; then
    # 出力は `REV:path:line:本文`。先頭の REV を落として path:line だけにする。
    git grep -I -n $grep_case_flag -E -e "$pattern" "$revision" -- . 2>/dev/null | cut -d: -f2,3 || true
  else
    git grep -I -n $grep_case_flag -E --untracked --exclude-standard -e "$pattern" -- . 2>/dev/null | cut -d: -f1,2 || true
  fi
}

list_publishable_files() {
  if [[ -n "$revision" ]]; then git ls-tree -r --name-only "$revision"; else git ls-files -co --exclude-standard; fi
}

scan_content() {
  local grep_case_flag="$1" reporter="$2"; shift 2
  local rule
  for rule in "$@"; do
    local rule_name="${rule%%$'\t'*}" pattern="${rule#*$'\t'}"
    # -I: バイナリは対象外 / --untracked --exclude-standard: 未追跡かつ非 ignore も含める
    while IFS=: read -r path line_number _; do
      [[ -n "$path" ]] && "$reporter" "$rule_name $path:$line_number"
    done < <(list_pattern_matches "$grep_case_flag" "$pattern")
  done
}

scan_content "-i" report_violation "${case_insensitive_rules[@]}"
scan_content "" report_violation "${case_sensitive_rules[@]}"
scan_content "" report_warning "${warning_rules[@]}"

while IFS= read -r path; do
  base="${path##*/}"
  for glob in "${forbidden_file_globs[@]}"; do
    # shellcheck disable=SC2254 # glob を意図的にパターンとして使う
    case "$base" in $glob) report_violation "forbidden-file $path"; break ;; esac
  done
done < <(list_publishable_files)

history_scope="${revision:---all}"
if git rev-parse --verify --quiet HEAD >/dev/null; then
  while IFS= read -r commit_line; do
    report_violation "history-email $commit_line"
  done < <(git log "$history_scope" --format='%h %ae %ce' | grep -iE "$forbidden_email_pattern" | cut -d' ' -f1 | sort -u || true)
fi

if (( violation_count > 0 )); then
  echo "publish safety check FAILED: ${violation_count} violation(s)" >&2
  exit 1
fi
echo "publish safety check passed (${warning_count} warning(s))"
