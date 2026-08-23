# build.ps1 — quiet `lake build`. (HHL-Lean)
#
# Lake replays Mathlib's cached build logs on every run, which floods the console
# with hundreds of `docPrime` linter warnings about *Mathlib's* source files. None
# of them concern this project and none can be fixed from here.
#
# This script runs the build and hides only those Mathlib-package messages.
# Everything from QSVT/ — errors, warnings, `sorry` reports — passes through.
#
#   .\build.ps1          quiet build
#   .\build.ps1 -All     unfiltered (shows every Mathlib warning)
#   .\build.ps1 -Verify  build, then run Verify.lean's axiom check
#
param(
    [switch]$All,
    [switch]$Verify
)

$ErrorActionPreference = 'Continue'

Write-Host "Building HHL..." -ForegroundColor Cyan
$out = & lake build 2>&1 | ForEach-Object { $_.ToString() }
$code = $LASTEXITCODE

if ($All) {
    $out
} else {
    $out | Where-Object {
        ($_ -notmatch '\.lake[\\/]packages') -and
        ($_ -notmatch 'Replayed') -and
        ($_ -notmatch 'missing a doc-string') -and
        ($_ -notmatch 'Declarations whose name ends') -and
        ($_ -notmatch 'this linter can be disabled') -and
        ($_ -notmatch '^\s*$')
    }
}

if ($code -eq 0) {
    Write-Host "`nBuild OK." -ForegroundColor Green
} else {
    Write-Host "`nBuild FAILED (exit $code)." -ForegroundColor Red
    exit $code
}

if ($Verify) {
    Write-Host "`n--- Axiom check (Verify.lean) ---" -ForegroundColor Cyan
    Write-Host "PASS = only propext / Classical.choice / Quot.sound + documented [HHL-AXIOM]s"
    Write-Host "FAIL = the token 'sorryAx' appears anywhere`n"
    & lake env lean Verify.lean
}
