$ErrorActionPreference = 'Stop'
if ($PSVersionTable.PSVersion.ToString() -ne '7.6.9') { throw 'Requires PowerShell 7.6.9' }
$domain = @(
    $null
    foreach ($value in @($null, 'stop', '-2', '010', $false, $true, 0, 9, [int]::MaxValue, [int]::MinValue)) {
        [pscustomobject]@{ Amount = $value }
    }
)
if ($domain.Count -ne 11) { throw 'bad domain' }
foreach ($a in $domain) {
    foreach ($b in $domain) {
        foreach ($c in $domain) {
            $all = @(Measure-Batch -Rows @($a,$b,$c) 2>&1)
            $r = $all[-1]
            if ($r -isnot [pscustomobject] -or $null -eq $r.Passed) { throw 'invalid result' }
            for ($j=0; $j -lt $all.Count-1; $j++) {
                if ($all[$j] -isnot [System.Management.Automation.ErrorRecord] -or
                    $all[$j].FullyQualifiedErrorId.Split(',')[0] -ne 'MissingAmount') {
                    throw 'unexpected pipeline output'
                }
            }
            "$($r.Seen) $($r.Missing) $($r.Used) $($r.Sum) $($all.Count-1) $($r.State) $([int]$r.Passed)"
        }
    }
}
