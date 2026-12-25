<#
.SYNOPSIS
  GitHub Issue と Issue #95 の共通作業プロトコルを取得し、OpenCode (DeepSeek V4.1 Flash) で指定した W 番号を実行するラッパー。

.EXAMPLE
  powershell -ExecutionPolicy Bypass -File scripts/run_opencode_issue.ps1 -Issue 86 -WorkId W86.1 -DryRun
  powershell -ExecutionPolicy Bypass -File scripts/run_opencode_issue.ps1 -Issue 86 -WorkId W86.1
  powershell -ExecutionPolicy Bypass -File scripts/run_opencode_issue.ps1 -Issue 119 -WorkId W119.1 -Auto
#>
[CmdletBinding()]
param(
  [Parameter(Mandatory = $true)]
  [int]$Issue,

  [Parameter(Mandatory = $true)]
  [string]$WorkId,

  [string]$Repo = "stockedge/RubyLemma",
  [int]$PolicyIssue = 95,
  [string]$Model = "opencode-go/deepseek-v4.1-flash",
  [string]$Agent = "implementation",
  [switch]$Auto,
  [switch]$ReadOnlyPlan,
  [switch]$DryRun
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"

# Windows PowerShell 5.1 で日本語 Issue 本文が文字化けしないように UTF-8 を強制
$utf8NoBom = New-Object System.Text.UTF8Encoding($false)
[Console]::InputEncoding  = $utf8NoBom
[Console]::OutputEncoding = $utf8NoBom
$OutputEncoding           = $utf8NoBom

function Resolve-OpenCodeBinary {
  $cmd = Get-Command opencode.cmd -ErrorAction SilentlyContinue
  if ($cmd) {
    $exe = Join-Path (Split-Path $cmd.Source -Parent) "node_modules\@opencode\cli\bin\opencode.exe"
    if (Test-Path $exe) {
      return $exe
    }
    return $cmd.Source
  }
  $bin = Get-Command opencode -ErrorAction SilentlyContinue
  if ($bin) {
    return $bin.Source
  }
  throw "opencode CLI が見つかりません。PATH を確認してください。"
}

function Get-IssueMarkdown {
  param(
    [int]$Number,
    [string]$Repository
  )
  $json = gh issue view $Number --repo $Repository --json number,title,url,body | Out-String
  if ($LASTEXITCODE -ne 0) {
    throw "gh issue view #$Number に失敗しました (exit=$LASTEXITCODE)"
  }
  $obj = $json | ConvertFrom-Json
  return "# Issue #$($obj.number): $($obj.title)`nURL: $($obj.url)`n`n$($obj.body)"
}

$opencodeBin = Resolve-OpenCodeBinary
$policyMd = Get-IssueMarkdown -Number $PolicyIssue -Repository $Repo
$issueMd  = Get-IssueMarkdown -Number $Issue -Repository $Repo

$tempDir = Join-Path ([System.IO.Path]::GetTempPath()) ("opencode-issue-" + $Issue + "-" + [guid]::NewGuid().ToString("N").Substring(0, 8))
New-Item -ItemType Directory -Path $tempDir -Force | Out-Null

$policyFile = Join-Path $tempDir ("issue-" + $PolicyIssue + "-policy.md")
$issueFile  = Join-Path $tempDir ("issue-" + $Issue + ".md")

[System.IO.File]::WriteAllText($policyFile, $policyMd, $utf8NoBom)
[System.IO.File]::WriteAllText($issueFile,  $issueMd,  $utf8NoBom)

$extraInstruction = ""
if ($ReadOnlyPlan) {
  $extraInstruction = "`n【重要・スモークテスト制約】今回は動作確認のため、ファイルの編集・作成・git commit は一切行わず、対象ファイルの現状確認と $WorkId の実行計画・検証コマンドの提示のみを行ってください。"
}

$prompt = @"
Issue #$Issue の $WorkId のみを実施してください。

添付した共通作業プロトコル (Issue #$PolicyIssue) と Issue #$Issue 本文、およびリポジトリルートの AGENTS.md に従ってください。
既存の受け入れ条件を弱化しないこと。
Issue を Close しないこと。
main へ直接 push しないこと。$extraInstruction
"@

$title = "Issue #$Issue $WorkId"
$argsList = @(
  "run",
  "--model", $Model,
  "--agent", $Agent,
  "--title", $title,
  "--file", $policyFile,
  "--file", $issueFile
)
if ($Auto) {
  $argsList += "--auto"
}

try {
  if ($DryRun) {
    Write-Host "=== DryRun ===" -ForegroundColor Cyan
    Write-Host "Binary : $opencodeBin"
    Write-Host "Model  : $Model"
    Write-Host "Agent  : $Agent"
    Write-Host "Auto   : $($Auto.IsPresent)"
    Write-Host "Policy : $policyFile ($($policyMd.Length) chars)"
    Write-Host "Issue  : $issueFile ($($issueMd.Length) chars)"
    Write-Host "`n--- Prompt ---`n$prompt"
    exit 0
  }

  Write-Host "Running OpenCode ($Model / agent=$Agent) for Issue #$Issue $WorkId ..." -ForegroundColor Green
  $prompt | & $opencodeBin @argsList
  exit $LASTEXITCODE
}
finally {
  if (Test-Path $tempDir) {
    Remove-Item -Path $tempDir -Recurse -Force -ErrorAction SilentlyContinue
  }
}
