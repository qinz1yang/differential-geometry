module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalRankKernelPersistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalCurvatureTrichotomy
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Topology.Algebra.Module.LocallyConvex
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.UniformSpace.Pi

@[expose] public section

open DifferentialGeometry.Geometry.Curvature.DimensionThree

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe uHF

variable {H : Type uHF} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{0, 0, uHF} (I := I) D)

local instance terminalRankSplittingTopology : TopologicalSpace F.M := F.topology
local instance terminalRankSplittingCharted : ChartedSpace H F.M := F.charted
local instance terminalRankSplittingSmooth : IsManifold I ∞ F.M := F.smooth
local instance terminalRankSplittingC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance terminalRankSplittingT2 : T2Space F.M := F.t2
local instance terminalRankSplittingSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance terminalRankSplittingInhabited : Inhabited F.M := ⟨F.basepoint⟩

local instance terminalRankSplittingLocallyPathConnected :
    LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M

local instance terminalRankSplittingSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

abbrev terminalCurvatureOperatorImageRank (F : PointedFlowData.{0, 0, uHF} (I := I) D)
    (x : F.M) : ℕ :=
  Module.finrank ℝ (curvatureOperatorImageAt (I := I) (F.S.base.metric 0) x
    ⟨metricRm04 (I := I) (F.S.base.metric 0) x,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (F.S.base.metric 0) x⟩)

def TerminalNullPlaneRankNeTwo : Prop :=
  ∀ (x : F.M) (a b : TangentSpace I x),
    0 < (F.S.base.metric 0).inner x a a * (F.S.base.metric 0).inner x b b -
        ((F.S.base.metric 0).inner x a b) ^ 2 →
      metricRm04StandardAt (I := I) (M := F.M) (F.S.base.metric 0) x a b b a = 0 →
        terminalCurvatureOperatorImageRank (I := I) F x ≠ 2

def TerminalNullPlaneRankSplitting : Prop :=
  ∀ (x : F.M) (a b : TangentSpace I x),
    0 < (F.S.base.metric 0).inner x a a * (F.S.base.metric 0).inner x b b -
        ((F.S.base.metric 0).inner x a b) ^ 2 →
      metricRm04StandardAt (I := I) (M := F.M) (F.S.base.metric 0) x a b b a = 0 →
        terminalCurvatureOperatorImageRank (I := I) F x ≠ 2 →
          (∀ y : F.M, F.rmNormSq (I := I) 0 y = 0) ∨
            Nonempty (TerminalSurfaceProduct (I := I) (F.S.base.metric 0))

theorem terminalNullPlaneSplitting_of_rankNeTwo_and_rankSplitting
    (hne : TerminalNullPlaneRankNeTwo (I := I) F)
    (hspl : TerminalNullPlaneRankSplitting (I := I) F) :
    TerminalNullPlaneSplitting (I := I) F :=
  fun x a b hgram hnull => hspl x a b hgram hnull (hne x a b hgram hnull)

theorem klim_terminal_curvature_trichotomy_of_rankNeTwo_and_rankSplitting
    (hne : TerminalNullPlaneRankNeTwo (I := I) F)
    (hspl : TerminalNullPlaneRankSplitting (I := I) F)
    {kappa : ℝ} (hK : KLim (I := I) kappa F) :
    DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I)
        (F.S.base.metric 0) ∨
      (∀ x : F.M, F.rmNormSq (I := I) 0 x = 0) ∨
      Nonempty (TerminalSurfaceProduct (I := I) (F.S.base.metric 0)) :=
  klim_terminal_curvature_trichotomy_of_nullPlaneSplitting (I := I) F
    (terminalNullPlaneSplitting_of_rankNeTwo_and_rankSplitting (I := I) F hne hspl)
    hK (by simp [DifferentialGeometry.Topology.Morse.MorseModel])


end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
