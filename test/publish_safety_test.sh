#!/usr/bin/env bash
# scripts/check_publish_safety.sh が、混入を検出し、無関係なファイルでは誤検出しないことを固定する。
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
checker="$repo_root/scripts/check_publish_safety.sh"
sandbox="$(mktemp -d)"
trap 'rm -rf "$sandbox"' EXIT

# このテスト自身に禁止語を書かないよう、実行時に連結して作る。
company_name="smart""hr"
home_path="/Us""ers/someone/work"
private_doc_name="PRIVATE""_NOTES.md"

new_repository() {
  local directory="$sandbox/$1"
  mkdir -p "$directory"
  git -C "$directory" init --quiet
  git -C "$directory" config user.name tester
  git -C "$directory" config user.email tester@example.com
  echo "$directory"
}

assert_passes() {
  "$checker" "$1" >/dev/null || { echo "FAIL: expected pass: $2" >&2; exit 1; }
}

assert_fails_with() {
  local output
  if output="$("$checker" "$1" 2>&1)"; then echo "FAIL: expected failure: $3" >&2; exit 1; fi
  [[ "$output" == *"$2"* ]] || { echo "FAIL: missing '$2' for $3: $output" >&2; exit 1; }
  # 一致した本文は出力しない
  [[ "$output" != *"$company_name"* ]] || { echo "FAIL: output leaked matched text for $3" >&2; exit 1; }
}

clean="$(new_repository clean)"
echo "puts 1" > "$clean/a.rb"
assert_passes "$clean" "clean tree"

company="$(new_repository company)"
echo "# owner: $company_name" > "$company/a.md"
assert_fails_with "$company" "company-name a.md:1" "company name in untracked file"

home="$(new_repository home)"
echo "path=$home_path" > "$home/a.txt"
git -C "$home" add a.txt
assert_fails_with "$home" "home-path a.txt:1" "home path in tracked file"

ignored="$(new_repository ignored)"
echo "ignored.md" > "$ignored/.gitignore"
echo "$company_name" > "$ignored/ignored.md"
git -C "$ignored" add .gitignore
assert_passes "$ignored" "ignored file is not publishable"

forbidden_name="$(new_repository forbidden_name)"
echo "x" > "$forbidden_name/$private_doc_name"
assert_fails_with "$forbidden_name" "forbidden-file $private_doc_name" "forbidden file name"

history="$(new_repository history)"
echo "x" > "$history/a.txt"
git -C "$history" add a.txt
git -C "$history" -c user.email="dev@${company_name}.co.jp" commit --quiet -m init
assert_fails_with "$history" "history-email" "company email in history"

temp_path="$(new_repository temp_path)"
echo "log=/priv""ate/tmp/build" > "$temp_path/a.md"
output="$("$checker" "$temp_path")" || { echo "FAIL: temp path must only warn" >&2; exit 1; }
[[ "$output" == *"WARNING host-temp-path a.md:1"* ]] || { echo "FAIL: missing temp path warning" >&2; exit 1; }

# --revision は作業ツリーではなく指定コミットを見る。
revision_repo="$(new_repository revision)"
echo "puts 1" > "$revision_repo/a.rb"
git -C "$revision_repo" add a.rb
git -C "$revision_repo" commit --quiet -m clean
echo "# owner: $company_name" > "$revision_repo/a.rb"
"$checker" --revision HEAD "$revision_repo" >/dev/null || { echo "FAIL: --revision must ignore the dirty working tree" >&2; exit 1; }
assert_fails_with "$revision_repo" "company-name a.rb:1" "dirty working tree is still checked without --revision"
git -C "$revision_repo" commit --quiet -am leak
if "$checker" --revision HEAD "$revision_repo" >/dev/null 2>&1; then echo "FAIL: --revision must see committed leak" >&2; exit 1; fi
"$checker" --revision HEAD~1 "$revision_repo" >/dev/null || { echo "FAIL: --revision HEAD~1 must be clean" >&2; exit 1; }

# pre-push フックは、違反を含むコミットの push を止め、検査済みのコミットは通す。
hook_repo="$(new_repository hook)"
mkdir -p "$hook_repo/scripts" "$hook_repo/.githooks"
cp "$checker" "$hook_repo/scripts/"
cp "$repo_root/.githooks/pre-push" "$hook_repo/.githooks/"
git -C "$hook_repo" config core.hooksPath .githooks
git init --quiet --bare "$sandbox/hook_remote.git"
git -C "$hook_repo" remote add origin "$sandbox/hook_remote.git"
echo "puts 1" > "$hook_repo/a.rb"
git -C "$hook_repo" add -A
git -C "$hook_repo" commit --quiet -m clean
git -C "$hook_repo" push --quiet origin HEAD:refs/heads/main 2>/dev/null || { echo "FAIL: clean push must pass the hook" >&2; exit 1; }
echo "# owner: $company_name" > "$hook_repo/a.rb"
git -C "$hook_repo" commit --quiet -am leak
if git -C "$hook_repo" push --quiet origin HEAD:refs/heads/main 2>/dev/null; then echo "FAIL: leaking push must be blocked" >&2; exit 1; fi
[[ "$(git -C "$sandbox/hook_remote.git" rev-parse refs/heads/main)" != "$(git -C "$hook_repo" rev-parse HEAD)" ]] || { echo "FAIL: leaking commit reached the remote" >&2; exit 1; }
git -C "$hook_repo" push --quiet --no-verify origin HEAD:refs/heads/main 2>/dev/null || { echo "FAIL: --no-verify must bypass" >&2; exit 1; }

echo "publish safety checker tests passed"
