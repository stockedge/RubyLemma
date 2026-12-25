#!/bin/sh
# Run from repository root on Linux with a verified local package directory.
set -eu
packages=$(realpath "${ML50_COBOL_PACKAGES:?provide the directory of pinned debs}")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
while read -r digest file; do
    printf '%s  %s\n' "$digest" "$packages/$file" | sha256sum -c --quiet -
    dpkg-deb -x "$packages/$file" "$work"
done < adapters/ml50/cobol/packages.sha256
export LD_LIBRARY_PATH="$work/usr/lib/x86_64-linux-gnu"
export COB_CONFIG_DIR="$work/usr/share/gnucobol/config"
export COB_COPY_DIR="$work/usr/share/gnucobol/copy"
export COB_CFLAGS=-O2 C_INCLUDE_PATH="$work/usr/include/x86_64-linux-gnu"
export LC_ALL=C
test "$("$work/usr/bin/cobc" -dumpversion)" = 3.2.0
"$work/usr/bin/cobc" -free -std=default -Wall -Werror -x -I "$work/usr/include" \
    -L "$LD_LIBRARY_PATH" -o "$work/invoice" test/fixtures/ml50/cobol128/invoice.cob
printf '%s\n' +000000 +000010 -000010 +095237 +095238 -095238 +095239 -999999 '       ' | "$work/invoice" > "$work/output"
diff -u - "$work/output" <<'EXPECTED'
+000.00 0 +000.00 0
+000.10 0 +000.11 0
-000.10 0 -000.11 0
+999.98 0 +999.99 0
+999.99 0 +007.77 1
-999.99 0 +007.77 1
+007.77 1 +007.77 1
+007.77 1 +007.77 1
EXPECTED
