module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimFixedKappaCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RankOneTerminalBounded
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimThreeDimensionalBounded.FixedKappaCompactness

@[expose] public section

open DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature.DimensionThree

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

section General

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance threeDimBoundedTopology : TopologicalSpace F.M := F.topology
local instance threeDimBoundedCharted : ChartedSpace H F.M := F.charted
local instance threeDimBoundedSmooth : IsManifold I ∞ F.M := F.smooth
local instance threeDimBoundedT2 : T2Space F.M := F.t2
local instance threeDimBoundedSigma : SigmaCompactSpace F.M := F.sigmaCompact

attribute [local instance] terminalTrichotomyInhabited
  terminalTrichotomyLocallyPathConnected
  terminalTrichotomySemilocallySimplyConnected

theorem KLim.rankOne_branch {kappa : ℝ} (hK : KLim (I := I) kappa F)
    (hdim : Module.finrank ℝ E = 3) :
    ∀ _P : TerminalSurfaceProduct (I := I) (F.S.base.metric 0),
      BddAbove (Set.range (F.S.scalar 0)) :=
  fun P => hK.rankOne_terminal_scalar_bddAbove hdim P

theorem KLim.three_terminal_scalar_bddAbove {kappa : ℝ}
    (hK : KLim (I := I) kappa F) (hdim : Module.finrank ℝ E = 3) :
    BddAbove (Set.range (F.S.scalar 0)) :=
  KLim.three_terminal_scalar_bddAbove_of_rankOne F hK hdim
    (hK.rankOne_branch F hdim)

theorem KLim.scalar_bounded {kappa : ℝ}
    (hK : KLim (I := I) kappa F) (hdim : Module.finrank ℝ E = 3) :
    ∃ C : ℝ, PointedFlowScalarBounded (I := I) F C :=
  KLim.scalar_bounded_of_rankOne F hK hdim (hK.rankOne_branch F hdim)

theorem KLim.isAncientKappaSolution {kappa : ℝ}
    (hK : KLim (I := I) kappa F) (hdim : Module.finrank ℝ E = 3) :
    IsAncientKappaSolution (I := I) kappa F :=
  KLim.isAncientKappaSolution_of_rankOne F hK hdim (hK.rankOne_branch F hdim)

end General

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
