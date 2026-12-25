#Requires -Version 7.0
# Run the native contract ledger with isolated Windows x64 toolchains.
# Requires Git, Lean/Elan, curl.exe, tar.exe and 7-Zip.
param(
    [string]$SevenZip = "$env:ProgramFiles\7-Zip\7z.exe",
    [switch]$TestSuite
)
$ErrorActionPreference = 'Stop'
$root = Split-Path $PSScriptRoot -Parent
$cache = Join-Path $root '.lake\ml50-win93'
New-Item -ItemType Directory -Path $cache -Force | Out-Null

function Get-ML50Archive([string]$Url, [string]$Hash) {
    $name = Split-Path $Url -Leaf
    $path = Join-Path $cache $name
    if (!(Test-Path -LiteralPath $path)) {
        $part = "$path.$PID.part"
        curl.exe --proto '=https' --proto-redir '=https' --fail --location --silent --show-error --retry 2 --max-time 300 --output $part $Url
        if ($LASTEXITCODE) { throw "Download failed for $name" }
        $file = $part
    } else {
        $file = $path
    }
    $algorithm = if ($Hash.Length -eq 128) { 'SHA512' } else { 'SHA256' }
    if ((Get-FileHash -LiteralPath $file -Algorithm $algorithm).Hash -ne $Hash) {
        throw "Digest mismatch for $name"
    }
    if ($file -ne $path) { Move-Item -LiteralPath $file -Destination $path }
    return $path
}

function Expand-ML50Archive([string]$File, [string]$Directory) {
    $dest = Join-Path $cache $Directory
    New-Item -ItemType Directory -Path $dest -Force | Out-Null
    if ($File.EndsWith('.7z')) {
        & $SevenZip x -y "-o$dest" $File | Out-Null
    } else {
        tar.exe -xf $File -C $dest
    }
    if ($LASTEXITCODE) { throw "Extraction failed for $File" }
}

if (!(Test-Path -LiteralPath $SevenZip)) { throw 'Set -SevenZip to the path of 7z.exe' }
# Digests from RubyInstaller release assets, Python Sigstore messageDigest,
# go.dev/dl, Node SHASUMS256 and npm dist.integrity respectively.
$ruby = Get-ML50Archive 'https://github.com/oneclick/rubyinstaller2/releases/download/RubyInstaller-3.4.5-1/rubyinstaller-3.4.5-1-x64.7z' '61634b204f808deec191a6819e4c25c7b3005d84537b24c4fbe7c604aeece89f'
$python = Get-ML50Archive 'https://www.python.org/ftp/python/3.13.0/python-3.13.0-embed-amd64.zip' '01c32d0737432240adcf0bbc1d32327f0976d3a1e1427774bc8febc8f1c03111'
$go = Get-ML50Archive 'https://dl.google.com/go/go1.24.0.windows-amd64.zip' '96b7280979205813759ee6947be7e3bb497da85c482711116c00522e3bb41ff1'
$node = Get-ML50Archive 'https://nodejs.org/dist/v24.0.0/win-x64/node.exe' 'ade7ce4d4ff97447aa4fdcf2ae9e9094cbfaca0b135475cac621349bc2d335ab'
$ts = Get-ML50Archive 'https://registry.npmjs.org/typescript/-/typescript-5.9.2.tgz' '0960735d0adcfea3a4862770d4ecc14d0b9845b7f2c435c93152755cdc141c644e566b9a7a2126dceb25a59d5157de9ded228a8d92ab489bb7fadff1970dd1f4'
Expand-ML50Archive $ruby 'ruby'
Expand-ML50Archive $python 'python'
Expand-ML50Archive $go 'sdk'
Expand-ML50Archive $ts 'ts'

$rubyBin = Join-Path $cache 'ruby\rubyinstaller-3.4.5-1-x64\bin'
$settings = @{
    PATH = "$rubyBin;$env:PATH"
    PYTHON_BIN = Join-Path $cache 'python\python.exe'
    GO_BIN = Join-Path $cache 'sdk\go\bin\go.exe'
    NODE_BIN = $node
    ML50_TSC_JS = Join-Path $cache 'ts\package\lib\tsc.js'
    ML50_REQUIRE_CI_PINS = '1'
    GEM_PATH = $null
    GEM_HOME = $null
    RUBYLIB = $null
}
$saved = @{}
function Set-ML50Environment([string]$Name, $Value) {
    if ($null -eq $Value) {
        # RubyGems distinguishes an absent GEM_PATH from an empty one.
        Remove-Item -LiteralPath "Env:$Name" -ErrorAction SilentlyContinue
    } else {
        [Environment]::SetEnvironmentVariable($Name, $Value)
    }
}
Push-Location $root
try {
    foreach ($key in $settings.Keys) {
        $saved[$key] = [Environment]::GetEnvironmentVariable($key)
        Set-ML50Environment $key $settings[$key]
    }
    if ($TestSuite) {
        $tests = 'contract_ledger', 'execution', 'contract_inputs', 'evidence', 'release', 'inventory', 'ci'
        $requires = $tests | ForEach-Object { "-rml50_${_}_test" }
        & "$rubyBin\ruby.exe" -Itest @requires -e 'exit' -- --seed 92
    } else {
        & "$rubyBin\ruby.exe" tools/ml50_contract_ledger.rb
    }
    exit $LASTEXITCODE
} finally {
    foreach ($key in $saved.Keys) {
        Set-ML50Environment $key $saved[$key]
    }
    Pop-Location
}
