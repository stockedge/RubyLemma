$ErrorActionPreference = 'Stop'
$text = [Console]::In.ReadToEnd().Replace("`r`n", "`n")
$tokens = $null
$errors = $null
$tree = [System.Management.Automation.Language.Parser]::ParseInput($text, [ref]$tokens, [ref]$errors)
if ($errors.Count -ne 0) { throw 'parse error' }
$guards = $tree.FindAll({
    param($node)
    $node -is [System.Management.Automation.Language.BinaryExpressionAst] -and
        $node.Operator -eq [System.Management.Automation.Language.TokenKind]::Ige
}, $true)
if ($guards.Count -ne 1) { throw 'expected one threshold' }
$value = $guards[0].Right
if ($value -isnot [System.Management.Automation.Language.ConstantExpressionAst] -or
    $value.StaticType -ne [int] -or $value.Extent.Text -cnotmatch '^(0|[1-9][0-9]{0,3})$') {
    throw 'expected bounded integer literal'
}
[pscustomobject]@{
    limit = $value.Value
    first = $value.Extent.StartOffset
    last = $value.Extent.EndOffset
    line = $value.Extent.StartLineNumber
    version = $PSVersionTable.PSVersion.ToString()
} | ConvertTo-Json -Compress
