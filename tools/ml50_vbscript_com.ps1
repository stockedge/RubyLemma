$ErrorActionPreference = 'Stop'
$sc = New-Object -ComObject MSScriptControl.ScriptControl
$sc.Language = 'VBScript'
$sc.AllowUI = $false
$sc.AddCode([Console]::In.ReadToEnd())
$sc.Eval('Observe()')
