#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p=$PWD
d=$(mktemp -d)
mods="Certificate Shape Jets Pull AtMinimum Line Belt PoleJets JetSmall JetThin JetLower JetWide Pieces JetTop0 JetTop1 JetTop2 JetTop3 JetTop4 JetElim Eliminate Event Flat EdgeCross BorderSigns DoubleInflection FarCubic FarSigns FarGrow FarBound Residual Variation FrontGain HalfGain FullGain BeltMatrix BeltIntegral Bounds Barrier Cap Threshold Inverse Family Ends Volume Profile Exist Cost Objective Optimum SupportCap SingleBelt GapTest Complement OneBelt Trim TrimTest FirstPeak ConeTest BeltReduction GreenSplit GreenSmooth Face ConePole PoleLine Clamped FatouBound RadiusCone RadialLoad Trial TrialBound SlopeLimit FirstVariation RadiusRatios SubRadius EndLimits CompactRadius RadiusContinuity RadiusExistence PenExist PenPositive PenScale AllVolumes StationaryMass NoCollapse LimitTests StationaryClosed LowLevel Branch BranchResult ImplicitSlope LevelTangent JetDeriv PoleDiff PairDiff CriticalData UniqueEvent GoodWide NearAxis GapData CapCont GapSides CapSheet Onset Island NoShrink Intact Unbroken CapConcave CapsSolved AllProfiles TiltSign TiltScale TiltUnique TiltKernel TiltClip TiltMoment TiltWings TiltFreeze TiltStable TiltDensity TiltOrder TiltRadial TiltSummit TwoCaps TiltReduction NoZeroLine TiltPeak TiltMiddle TiltForbidden TiltBlock TiltChord TiltEdges TiltPulse TiltMinimum RootGeometry StationGap StationLine StationSummit StationWings StationLocation RadiusSolution Sections Chords SectionWidths BrunnPlane SolidRadius Revolve DiskIntegral DiskBest BodySlices Rearrange PhysicalGravity PC91424"
cp submission/*.lean "$d/"
cd "$d"
export LEAN_PATH=".:$LEAN_PATH"
lean --version
for m in $mods; do
  echo "Compiling $m"
  lean -j2 -s65536 -o "$m.olean" "$m.lean"
done
mapfile -t deps < <(awk '/^import Mathlib\./ {print $2}' *.lean|tr -d '\r'|sort -u)
lean -s65536 --run "$p/RecheckAll.lean" "${deps[@]}" -- $mods
