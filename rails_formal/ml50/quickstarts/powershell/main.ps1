$value = (6 * 7) - 0
if ($value -eq 42) {
    Write-Output "ML50_OK"
} else {
    Write-Output "ML50_BAD"
    exit 1
}
