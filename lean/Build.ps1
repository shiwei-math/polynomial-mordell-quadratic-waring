# Rebuild the declared dependency chains in sequence on a memory-constrained Windows host.
# Run from PowerShell with Lean 4.34.1. This version of Lake has no -j option.
[CmdletBinding()]
param([string] $ElanHome = $env:ELAN_HOME)
if (-not $ElanHome) { $ElanHome = Join-Path $HOME '.elan' }
$ErrorActionPreference = 'Stop'
$env:ELAN_HOME = $ElanHome
$env:PATH = (Join-Path $ElanHome 'bin') + ';' + $env:PATH
$env:LEAN_NUM_THREADS = '4'
$env:MATHLIB_CACHE_DIR = Join-Path $PSScriptRoot '.cache'
$env:TEMP = Join-Path $PSScriptRoot '.tmp'
$env:TMP = $env:TEMP
[Console]::OutputEncoding = [Text.UTF8Encoding]::new($false)
Set-Location -LiteralPath $PSScriptRoot
New-Item -ItemType Directory -Force -Path '.cache','.tmp','audit' | Out-Null

$utf8 = [Text.UTF8Encoding]::new($false)
$statusFile = Join-Path $PSScriptRoot 'audit/status.log'
[IO.File]::WriteAllText($statusFile, '', $utf8)
function Write-CheckStatus {
  param([string] $Message)
  [IO.File]::AppendAllText($statusFile, $Message + [Environment]::NewLine, $utf8)
  Write-Output $Message
}

function Test-ProjectSources {
  $sources = @(Get-Item -LiteralPath 'MordellWaring.lean') +
    @(Get-ChildItem -LiteralPath 'MordellWaring' -Recurse -File -Filter '*.lean')
  $pattern = '\b(sorry|admit|axiom|unsafe|implemented_by|ofReduceBool|trustCompiler|native_decide)\b'
  foreach ($source in $sources) {
    if ([IO.File]::ReadAllText($source.FullName) -cmatch $pattern) {
      throw "Forbidden token detected in $($source.Name)"
    }
  }
  Write-CheckStatus "Passed source scan for $($sources.Count) Lean files."
}

function Test-FrozenStatements {
  $digest = (Get-FileHash -LiteralPath 'MordellWaring/Spec.lean' -Algorithm SHA256).Hash.ToLowerInvariant()
  $lock = (Get-Content -LiteralPath 'SPEC.lock' -Raw).Trim()
  if ($lock -cne "$digest  MordellWaring/Spec.lean") { throw 'Spec digest mismatch' }
  if ($digest -cne '037f4ca23b71d54d773c02d66b0fa5d8afb93a2e072d83bdf77b37d85ae9581f') {
    throw 'Spec differs from the initially frozen version'
  }
  Write-CheckStatus "Spec SHA-256 $digest"
}

function Invoke-RecordedLake {
  param([string] $Arguments, [string] $LogName)
  $procInfo = [Diagnostics.ProcessStartInfo]::new()
  $procInfo.FileName = (Get-Command lake.exe).Source
  $procInfo.WorkingDirectory = $PSScriptRoot
  $procInfo.Arguments = $Arguments
  $procInfo.UseShellExecute = $false
  $procInfo.CreateNoWindow = $true
  $procInfo.RedirectStandardOutput = $true
  $procInfo.RedirectStandardError = $true
  $procInfo.StandardOutputEncoding = [Text.Encoding]::UTF8
  $procInfo.StandardErrorEncoding = [Text.Encoding]::UTF8
  Write-Output "lake $Arguments"
  $p = [Diagnostics.Process]::Start($procInfo)
  $outText = $p.StandardOutput.ReadToEndAsync()
  $errText = $p.StandardError.ReadToEndAsync()
  $p.WaitForExit()
  $code = $p.ExitCode
  $log = $outText.Result + $errText.Result
  $p.Dispose()
  $path = Join-Path (Join-Path $PSScriptRoot 'audit') "$LogName.log"
  [IO.File]::WriteAllText($path, $log, [Text.UTF8Encoding]::new($false))
  if ($LogName -ne 'public-axioms') { Write-Output $log.TrimEnd() }
  Write-CheckStatus "exit $code | lake $Arguments"
  if ($code -ne 0) { throw "lake $Arguments exited $code" }
  if ($log -match '(?im)(^|\s)(warning|error)(\s|\[|:)') { throw "Diagnostic in $LogName" }
}

function Test-PinnedDependencies {
  $packageRoot = (Resolve-Path -LiteralPath '.lake/packages').Path
  $packages = (Get-Content -LiteralPath 'lake-manifest.json' -Raw -Encoding UTF8 | ConvertFrom-Json).packages
  $results = @()
  foreach ($package in $packages) {
    $dir = Join-Path $packageRoot $package.name
    $head = (git -C $dir rev-parse HEAD).Trim()
    if ($LASTEXITCODE -ne 0 -or $head -cne $package.rev) { throw "Revision mismatch for $($package.name)" }
    if ($package.name -ceq 'mathlib' -and $head -cne 'd13f23b723b8a846827a245b89c10fc7d3f11612') {
      throw 'Unexpected Mathlib revision'
    }
    git -C $dir diff --no-ext-diff --quiet HEAD --
    if ($LASTEXITCODE -ne 0) { throw "Tracked differences for $($package.name)" }
    $results += "$($package.name) $head | tracked files clean"
  }
  if ($packages.name -cnotcontains 'mathlib') { throw 'Mathlib missing from manifest' }
  [IO.File]::WriteAllLines((Join-Path $PSScriptRoot 'audit/dependencies.log'), [string[]]$results, $utf8)
  Write-CheckStatus "Passed revision and tracked file checks for $($results.Count) dependencies."
}

function Test-PublicTheorems {
  # The sources use one namespace and one declaration header per theorem.
  $publicNames = @(Get-ChildItem -LiteralPath 'MordellWaring' -File -Filter '*.lean' |
    Sort-Object Name | ForEach-Object {
      foreach ($line in (Get-Content -LiteralPath $_.FullName -Encoding UTF8)) {
        if ($line -cmatch '^(?:@\[[^\]]+\]\s+)?(?:theorem|lemma)\s+([^\s:{(\[]+)') {
          "MordellWaring.$($Matches[1])"
        }
      }
    })
  if ($publicNames.Count -lt 4) { throw 'Could not identify public theorems' }
  $commands = @('import MordellWaring.Main', '') + @($publicNames | ForEach-Object { "#print axioms $_" })
  $src = Join-Path $PSScriptRoot '.tmp/CheckPublic.lean'
  [IO.File]::WriteAllLines($src, [string[]]$commands, $utf8)
  Invoke-RecordedLake 'env lean .tmp/CheckPublic.lean' 'public-axioms'
  $output = @(Get-Content -LiteralPath 'audit/public-axioms.log' -Encoding UTF8 |
    Where-Object { $_.Trim() })
  if ($output.Count -ne $publicNames.Count) { throw 'Incomplete public axiom report' }
  for ($i = 0; $i -lt $publicNames.Count; $i++) {
    $name = $publicNames[$i]
    $line = $output[$i]
    if ($line -ceq "'$name' does not depend on any axioms") { continue }
    $head = "'$name' depends on axioms: ["
    if (!$line.StartsWith($head) -or !$line.EndsWith(']')) { throw "Invalid report for $name" }
    $deps = $line.Substring($head.Length, $line.Length - $head.Length - 1)
    foreach ($dep in $deps.Split(',')) {
      if (@('propext','Classical.choice','Quot.sound') -cnotcontains $dep.Trim()) {
        throw "Unexpected dependency $dep for $name"
      }
    }
  }
  Write-CheckStatus "Passed dependency checks for $($publicNames.Count) public theorem declarations."
}

Test-FrozenStatements
Test-ProjectSources
Write-CheckStatus "Local .lake/build present at startup: $(Test-Path -LiteralPath '.lake/build')"
Write-CheckStatus (lean --version)
Write-CheckStatus (lake --version)
Write-CheckStatus "LEAN_NUM_THREADS=$env:LEAN_NUM_THREADS"
Invoke-RecordedLake 'exe cache get' 'cache'
Test-PinnedDependencies
# At most one chain with unbuilt dependencies per invocation.
foreach ($name in @('RadixFourSquares','Active','CubeBound','Assembly','Record',
  'Parameters','Embedding','Singular','Thresholds','Orders','ParameterFormulas','OrderForms','Projection')) {
  Invoke-RecordedLake "build +MordellWaring.$name" "build-$name"
}
Invoke-RecordedLake 'build' 'build'
Invoke-RecordedLake 'env lean MordellWaring/CheckAxioms.lean' 'axioms'
$lines = @(Get-Content -LiteralPath 'audit/axioms.log' -Encoding UTF8 | Where-Object { $_.Trim() })
$names = @(Get-Content -LiteralPath 'MordellWaring/CheckAxioms.lean' -Encoding UTF8 |
  Where-Object { $_ -match '^#print axioms ' } | ForEach-Object { $_.Substring(14).Trim() })
foreach ($name in @('mordell_waring_poly','short_dual_primitive_embedding',
  'large_minimum_and_scaling_embedding','order_pythagoras_poly')) {
  if ($names -cnotcontains "MordellWaring.$name") { throw "Missing axiom check for $name" }
}
if ($lines.Count -ne $names.Count) { throw 'Missing axiom output' }
foreach ($name in $names) {
  if ($lines -cnotcontains "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]") {
    throw "Unexpected dependencies for $name"
  }
}
Test-PublicTheorems
Invoke-RecordedLake 'env leanchecker MordellWaring.Main' 'leanchecker-main'
# A single target with --fresh replays its full imported environment from scratch.
$env:LEAN_NUM_THREADS = '1'
Write-CheckStatus "LEAN_NUM_THREADS=$env:LEAN_NUM_THREADS"
Invoke-RecordedLake 'env leanchecker -v --fresh MordellWaring.Main' 'leanchecker-fresh'
$env:LEAN_NUM_THREADS = '4'
Test-ProjectSources
Test-FrozenStatements
Write-CheckStatus "Passed $($names.Count) axiom checks and both replay commands."
