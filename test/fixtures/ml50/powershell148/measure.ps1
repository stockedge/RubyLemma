function Measure-Batch {
    param([object[]]$Rows)
    $seen = 0
    $missing = 0
    $used = 0
    $sum = 0L
    $state = 'ok'
    try {
        $Rows | ForEach-Object {
            $seen += 1
            if ($null -eq $_) {
                $missing += 1
            } elseif ($_.Amount -is [string] -and $_.Amount -eq 'stop') {
                throw 'halt'
            } elseif ($null -eq $_.Amount) {
                Write-Error -Message 'missing amount' -ErrorId MissingAmount -ErrorAction Continue
            } else {
                $sum += [int]$_.Amount
                $used += 1
            }
        }
    } catch {
        if ($_.Exception.Message -ne 'halt') { throw }
        $state = 'halt'
    }
    [pscustomobject]@{
        Seen = $seen
        Missing = $missing
        Used = $used
        Sum = $sum
        State = $state
        Passed = ($state -eq 'ok' -and $sum -ge 10)
    }
}
