# Checks the 419 original modules only. See docs/verification.md for all 3,114 proof modules.
# Run in PowerShell. Use -Setup on a new Windows machine with Git and Elan.
param([switch]$Setup, [switch]$Fresh, [switch]$Examples)
$ErrorActionPreference = 'Stop'
$root = $PSScriptRoot
$lib = Join-Path $root '.mathlib'
$tag = 'v4.37.0'
$rev = 'b19a33db3379b26e9dd8e640ee93c4f0548fca0a'
$localHome = Join-Path $root '.elan'
$saveHome = $env:ELAN_HOME
$saveTools = $env:PATH
$saveLean = $env:LEAN_PATH
function Assert-ProcessSuccess ([string]$step) {
    if ($LASTEXITCODE -ne 0) { throw "$step failed (exit $LASTEXITCODE)" }
}
Push-Location $root
try {
    if ($Setup -and !(Test-Path "$localHome\bin\elan.exe") -and !(Get-Command elan -ErrorAction SilentlyContinue)) {
        $init = Get-Command elan-init.exe -ErrorAction SilentlyContinue
        if (!$init) { throw 'Install Lean.Elan via WinGet and reopen PowerShell to find elan-init.exe.' }
        $env:ELAN_HOME = $localHome
        & $init.Source -y --no-modify-path --default-toolchain none
        Assert-ProcessSuccess 'Elan initialization'
    }
    if (Test-Path "$localHome\bin\elan.exe") {
        $env:ELAN_HOME = $localHome
        $env:PATH = "$localHome\bin;$env:PATH"
    }
    if ($Setup) {
        if (!(Test-Path $lib)) {
            git clone --depth 1 --branch $tag https://github.com/leanprover-community/mathlib4.git $lib
            Assert-ProcessSuccess 'mathlib clone'
        }
        if ((git -C $lib rev-parse HEAD) -ne $rev) { throw 'Unexpected mathlib revision.' }
        Push-Location $lib
        try {
            $imports = Get-ChildItem -LiteralPath $root -Filter 'Torus*.lean' |
                Select-String -Pattern '^import (Mathlib\.[A-Za-z0-9_.]+)$' |
                ForEach-Object { $_.Matches[0].Groups[1].Value.Replace('.', '/') + '.lean' } |
                Sort-Object -Unique
            lake exe cache get @imports
            Assert-ProcessSuccess 'mathlib cache'
        } finally { Pop-Location }
    }
    if (!(Test-Path "$lib\.lake\build\lib\lean\Mathlib")) { throw 'Run verify.ps1 -Setup first.' }
    $build = Join-Path $root '.proof'
    if ($Fresh) { $build = Join-Path $build 'replay' }
    New-Item -ItemType Directory -Force -Path $build | Out-Null
    $deps = Get-ChildItem "$lib\.lake\packages" -Directory | ForEach-Object { "$($_.FullName)\.lake\build\lib\lean" }
    $env:LEAN_PATH = (@($build, "$lib\.lake\build\lib\lean") + @($deps)) -join ';'
    $modules = @(
        'TorusBase', 'TorusDigits', 'TorusCRT', 'TorusProduct',
        'TorusSets', 'TorusPeriod', 'TorusSaturation', 'Torus',
        'TorusLeast', 'TorusExactArithmetic', 'TorusLabels', 'TorusPlaneLine',
        'TorusArc', 'TorusSlice', 'TorusRows', 'TorusPlane',
        'TorusTransition', 'TorusInterp', 'TorusResidual', 'TorusExternal',
        'TorusTangents', 'TorusChart', 'TorusOverlap', 'TorusExact',
        'TorusRelations', 'TorusPivot', 'TorusKernel', 'TorusSpan',
        'TorusMinors', 'TorusShear', 'TorusLayers', 'TorusDirections',
        'TorusAmplify', 'TorusFloor', 'TorusSieve', 'TorusCount',
        'TorusFormula', 'TorusClosed', 'TorusAll', 'TorusSqGraph',
        'TorusSqCount', 'TorusSqLines', 'TorusSquares', 'TorusSqFactors',
        'TorusTreeField', 'TorusTreePlane', 'TorusTreeDigits', 'TorusTreeWeight',
        'TorusTreeUnit', 'TorusTreeParent', 'TorusTreeRays', 'TorusTreeBudget',
        'TorusTreeDescent', 'TorusTreeSelect', 'TorusSevenBlock', 'TorusSevenLift',
        'TorusSevenGraph', 'TorusSeven', 'TorusOddPowers', 'TorusSupplement',
        'TorusCubeField', 'TorusCubeConic', 'TorusCubeHoles', 'TorusCubeArc',
        'TorusCubeDesign', 'TorusCubeDigits', 'TorusCubeHead', 'TorusCubeBlock',
        'TorusCubeCode', 'TorusCubeLift', 'TorusCubeGraph', 'TorusPrimeCubes',
        'TorusCubeAll', 'TorusTransferRows', 'TorusTransferProduct', 'TorusTransfer',
        'TorusPeriodBounds', 'TorusCoprimePeriods', 'TorusTransferAll', 'TorusSmallBlock',
        'TorusSmallLift', 'TorusSmallGraph', 'TorusShortCubes', 'TorusShortAll',
        'TorusPowerSlope', 'TorusPowerRows', 'TorusPowerLabels', 'TorusPowerThreshold',
        'TorusPowerPrime', 'TorusPowerCases', 'TorusPowerAll', 'TorusRepeatSlice',
        'TorusRepeatDigit', 'TorusRepeatTilt', 'TorusRepeatRows', 'TorusRepeatInduct',
        'TorusRepeatThreshold', 'TorusRepeatPrime', 'TorusRepeatCases', 'TorusRepeatAll',
        'TorusAverage', 'TorusAverageDigit', 'TorusWideRows', 'TorusWideInduct',
        'TorusWideThreshold', 'TorusWidePrime', 'TorusWideCases', 'TorusWideAll',
        'TorusFiveConcentration', 'TorusFiveBeams', 'TorusFiveMajor', 'TorusFivePeakDigit',
        'TorusFiveBinaryCert', 'TorusFiveBinary10', 'TorusFiveBinary14', 'TorusFiveBinary22',
        'TorusFiveBinary26', 'TorusLinearDigit', 'TorusFiveBinaryBound', 'TorusFiveBinaryFour',
        'TorusFiveBinaryBridge', 'TorusFiveBinaryScan', 'TorusFiveBinaryGroups', 'TorusFiveBinaryCover',
        'TorusFiveBinaryHom', 'TorusFiveBinaryNorm', 'TorusFiveBinaryBasis', 'TorusFiveBinaryShapes',
        'TorusFiveBinarySquare', 'TorusFiveBinaryLeast', 'TorusFiveBinaryPartition', 'TorusFiveBinaryLock',
        'TorusFiveBinaryLabels', 'TorusFiveBinaryShared', 'TorusFiveBinaryCouple', 'TorusFiveBinaryVectors',
        'TorusFiveBinaryParam', 'TorusFiveBinaryCompare', 'TorusFiveBinaryShift', 'TorusFiveBinaryRebase',
        'TorusFiveBinaryTest', 'TorusFiveBinarySound', 'TorusFiveBinaryModel', 'TorusFiveBinaryIncidence',
        'TorusFiveDigitFacts', 'TorusFiveDigitWalk', 'TorusFiveDigitRules', 'TorusFiveDigitBack',
        'TorusFiveDigitScale', 'TorusFiveDigitTogether', 'TorusFiveDigitPrivate', 'TorusFiveDigitTurn',
        'TorusFiveDigitEnd', 'TorusFiveBinaryP11', 'TorusFiveBinaryH11', 'TorusFiveBinaryP13',
        'TorusFiveBinaryH13', 'TorusFiveBinaryExact', 'TorusFiveSixLift', 'TorusFiveSixNo',
        'TorusFiveSixUpper', 'TorusFiveSixFinal', 'TorusFiveDigitWidth', 'TorusFiveDigitP17',
        'TorusFiveDigitH17', 'TorusFiveDigitP19', 'TorusFiveDigitH19', 'TorusFiveTwiceSmall',
        'TorusFiveDigitP23', 'TorusFiveDigitH23', 'TorusFiveTwice', 'TorusFiveRepeatRows',
        'TorusFiveRepeatFixed', 'TorusFiveRepeatMerge', 'TorusLinearRows', 'TorusLinearInduct',
        'TorusLinearThreshold', 'TorusLinearPrime', 'TorusLinearCases', 'TorusLinearAll',
        'TorusPencilSeries', 'TorusPencilMissing', 'TorusPencilLocal', 'TorusPencilPrimitive',
        'TorusPencilPiece', 'TorusPencilSlopes', 'TorusPencilTree', 'TorusPencilHeight',
        'TorusPencilCritical', 'TorusPencilLock', 'TorusPencilSecond', 'TorusPencilReduction',
        'TorusPencilAll', 'TorusPencilCriterion', 'TorusPencilDirection', 'TorusPencilFinite',
        'TorusPencilTestAll', 'TorusFiveSlopes', 'TorusFiveTranslate', 'TorusFiveProduct',
        'TorusFiveProjection', 'TorusFiveSix', 'TorusFivePatterns', 'TorusFiveColumns',
        'TorusFiveView', 'TorusFiveShadow', 'TorusFiveRules', 'TorusFiveBuckets',
        'TorusFiveFinal', 'TorusFiveLayer', 'TorusFiveCore', 'TorusFiveOutside',
        'TorusFiveLane', 'TorusFiveMeet', 'TorusFiveExclude', 'TorusFiveTrio',
        'TorusFiveSupport', 'TorusFiveMixture', 'TorusFiveGroups', 'TorusFiveAssemble',
        'TorusFivePairs', 'TorusFiveCommon', 'TorusFiveMarked', 'TorusFiveAll',
        'TorusFiveBalanced', 'TorusFiveSigns', 'TorusFiveAlternatives', 'TorusFiveReindex',
        'TorusFiveNoModel', 'TorusFiveUniform', 'TorusFiveDetLine', 'TorusFiveUniformTable',
        'TorusFiveSigned', 'TorusFiveLocalLine', 'TorusFiveCurve', 'TorusFiveSeven',
        'TorusFiveBalancedAll', 'TorusFiveProfile', 'TorusFiveLineTests', 'TorusFiveShape',
        'TorusFiveForm', 'TorusFiveRebase', 'TorusFiveSolvedRows', 'TorusFiveZone',
        'TorusFiveRealized', 'TorusFiveNormalize', 'TorusFiveProfileAll', 'TorusFiveReach',
        'TorusFiveFibers', 'TorusFiveSymmetry', 'TorusFiveBand', 'TorusFiveSubcounts',
        'TorusFiveEncoding', 'TorusFiveAgree', 'TorusFiveNoSmall', 'TorusFiveRange',
        'TorusFiveTripleBound', 'TorusFiveForce', 'TorusFiveTerminal', 'TorusFiveVaries',
        'TorusFiveVariesAll', 'TorusFiveTest', 'TorusFiveCheck3', 'TorusFiveCheck4',
        'TorusFiveCheck5', 'TorusFiveChoices', 'TorusFiveSparseLine', 'TorusFiveSound',
        'TorusFivePaint', 'TorusFiveAnchor', 'TorusFiveIdentical', 'TorusFiveMeasure',
        'TorusFiveExternal', 'TorusFiveLocked', 'TorusFiveStack', 'TorusFiveStackLimit',
        'TorusFiveNoPartner', 'TorusFivePrefix', 'TorusFiveDrift', 'TorusFiveDriftAll',
        'TorusFiveExceptional', 'TorusFiveSlots', 'TorusFiveNoPattern', 'TorusFivePartial',
        'TorusFiveSlice', 'TorusFiveNarrow', 'TorusFiveSeen', 'TorusFiveExposure',
        'TorusFiveCell', 'TorusFiveFreedom', 'TorusFivePeers', 'TorusFiveAvailable',
        'TorusFiveUpper', 'TorusFiveTriangle', 'TorusFiveNoPeers', 'TorusFivePeerAll',
        'TorusFiveRowPrefix', 'TorusFiveStable', 'TorusFiveApart', 'TorusFiveHigher',
        'TorusFiveAngle', 'TorusFiveOuterBound', 'TorusFiveAvoids', 'TorusFiveLarge',
        'TorusFiveSeparate', 'TorusFiveCopy', 'TorusFiveFlat', 'TorusFiveFlatAll',
        'TorusFiveRigid', 'TorusFiveSpread', 'TorusFivePacked', 'TorusFiveDensity',
        'TorusFiveDense', 'TorusFiveCluster', 'TorusFiveInside', 'TorusFiveJoined',
        'TorusFiveOther', 'TorusFivePairBound', 'TorusFiveComing', 'TorusFiveLimited',
        'TorusFiveBins', 'TorusFiveThreeTwo', 'TorusFiveConstantRows', 'TorusFiveDensityAll',
        'TorusFiveBoard', 'TorusFiveFixed', 'TorusFiveRaise', 'TorusFiveChild',
        'TorusFiveActive', 'TorusFiveFullLine', 'TorusFiveAligned', 'TorusFiveMacro',
        'TorusFiveShare', 'TorusFiveUniqueSlope', 'TorusFiveNoShare', 'TorusFiveInclination',
        'TorusFiveSmall', 'TorusFiveGrid', 'TorusFiveGridView', 'TorusFiveGridUniform',
        'TorusFiveGridCurve', 'TorusFiveGridForms', 'TorusFiveNoActive', 'TorusFiveBlock25',
        'TorusFiveBlockAll', 'TorusFiveEvery', 'TorusFiveWhole', 'TorusFiveBinary',
        'TorusFiveTight', 'TorusFiveMajority', 'TorusFiveSlants', 'TorusFiveWeighted',
        'TorusFiveFourth', 'TorusFiveFifth', 'TorusFiveLate', 'TorusFiveReachable',
        'TorusFiveMajorityAll', 'TorusFiveWitness', 'TorusFiveForbids', 'TorusFiveTwoSeen',
        'TorusFiveSplit', 'TorusFiveChoice', 'TorusFiveNoMany', 'TorusFiveReady',
        'TorusFiveTeam', 'TorusFiveAlong', 'TorusFiveOffers', 'TorusFiveNoFour',
        'TorusFiveFlat25', 'TorusFiveFlat25All', 'TorusFiveSheet', 'TorusFiveFan',
        'TorusFiveExclusive', 'TorusFiveComplete', 'TorusFivePrivateRow', 'TorusFiveIsolated',
        'TorusFiveOneRay', 'TorusFiveNoFull', 'TorusFiveParallel', 'TorusFiveFourLimit',
        'TorusFiveRoom', 'TorusFiveCenter', 'TorusFiveTotal', 'TorusFiveBag',
        'TorusFiveTwoSlants', 'TorusFivePackets', 'TorusFiveMassLevels', 'TorusFiveMassArc',
        'TorusFiveBucketMass', 'TorusFiveEleven', 'TorusFiveLargePair', 'TorusFiveMassAll',
        'TorusFiveLastBound', 'TorusFiveReserved', 'TorusFiveUnused', 'TorusFiveFew',
        'TorusFiveSharedFew', 'TorusFiveDouble', 'TorusFiveScan', 'TorusFiveScan3',
        'TorusFiveScan4', 'TorusFiveDecode', 'TorusFiveDecodePattern', 'TorusFiveRecount',
        'TorusFiveSucceeds', 'TorusFiveExact', 'TorusFivePrimeCubes', 'TorusFiveCubeAll',
        'TorusFiveCubeProduct', 'TorusFiveHeights', 'TorusFiveRestrictions', 'TorusFiveMinimum',
        'TorusFivePrefixing', 'TorusFiveGrowth', 'TorusFivePowerStep', 'TorusFiveTwiceAll',
        'TorusFiveRepeatRange', 'TorusFivePeakWidths', 'TorusResults'
    )
    lean --version
    Assert-ProcessSuccess 'Lean version check'
    if ($Examples) {
        if (!(Test-Path "$build\TorusResults.olean")) {
            throw 'Run verify.ps1 without -Examples to compile the proofs first. Use the same -Fresh setting.'
        }
        lean -DwarningAsError=true 'graph-work/evaluate.lean'
        Assert-ProcessSuccess 'Evaluating examples'
        return
    }
    foreach ($module in $modules) {
        Write-Output "Checking $module"
        lean -DwarningAsError=true -o "$build\$module.olean" "$module.lean"
        Assert-ProcessSuccess $module
    }
    $prefix = lean --print-prefix
    Assert-ProcessSuccess 'Locating kernel checker'
    if ($Fresh) {
        & "$prefix\bin\leanchecker.exe" --fresh -v TorusResults
    } else {
        # Bound the number of copies of mathlib loaded concurrently.
        for ($i = 0; $i -lt $modules.Count; $i += 4) {
            $batch = $modules[$i..([Math]::Min($i + 3, $modules.Count - 1))]
            & "$prefix\bin\leanchecker.exe" -v @batch
            Assert-ProcessSuccess 'Kernel replay'
        }
    }
    Assert-ProcessSuccess 'Kernel replay'
    Write-Output "All $($modules.Count) modules passed."
} finally {
    $env:ELAN_HOME = $saveHome
    $env:PATH = $saveTools
    $env:LEAN_PATH = $saveLean
    Pop-Location
}
