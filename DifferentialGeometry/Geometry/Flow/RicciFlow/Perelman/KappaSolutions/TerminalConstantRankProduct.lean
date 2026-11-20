module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalCurvatureTrichotomy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalRankKernelPersistence
public import DifferentialGeometry.Topology.Morse.NormalForm.Local
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Module.LocallyConvex
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.UniformSpace.Pi

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section TerminalConstantRankReaction

open scoped _root_.Manifold ContDiff

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree

universe uH

variable {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{0, 0, uH} (I := I) D)

local instance terminalConstantRankReactionTopology : TopologicalSpace F.M := F.topology
local instance terminalConstantRankReactionCharted : ChartedSpace H F.M := F.charted
local instance terminalConstantRankReactionSmooth : IsManifold I ∞ F.M := F.smooth
local instance terminalConstantRankReactionC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance terminalConstantRankReactionT2 : T2Space F.M := F.t2
local instance terminalConstantRankReactionSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance terminalConstantRankReactionInhabited : Inhabited F.M := ⟨F.basepoint⟩

abbrev terminalRmSub (x : F.M) :
    algebraicCurvatureTensorSubmodule (I := I) (M := F.M) x :=
  ⟨metricRm04 (I := I) (F.S.base.metric 0) x,
    metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (F.S.base.metric 0) x⟩

omit [I.Boundaryless] in
theorem curvatureOperatorEndomorphismAt_inner_nonneg_of_kLim {kappa : ℝ}
    (hK : KLim (I := I) kappa F) :
    ∀ x : F.M, ∀ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      0 ≤ (twoFormMetricData (I := I) (F.S.base.metric 0) x).inner
        (curvatureOperatorEndomorphismAt (I := I) (F.S.base.metric 0) x
          (terminalRmSub F x) a) a := by
  intro x a
  exact curvatureOperatorEndomorphismAt_inner_nonneg_of_mem_nonnegativeCone
    (I := I) (M := F.M) DifferentialGeometry.Topology.Morse.finrank_morseModel_three (F.S.base.metric 0) x
    (terminalRmSub F x) (terminal_mem_nonnegativeCone F hK x) a

theorem curvatureOperatorImageAt_finrank_ne_two_of_constantRankParallelKernel
    (hker : TerminalConstantRankParallelKernel (I := I) F) :
    ∀ x : F.M, Module.finrank ℝ
      (curvatureOperatorImageAt (I := I) (F.S.base.metric 0) x
        (terminalRmSub F x)) ≠ 2 := by
  obtain ⟨q, hq, hconst, _⟩ := hker
  have hq2 : q ≠ 2 := by rcases hq with h | h | h <;> omega
  intro x
  change Module.finrank ℝ
    (curvatureOperatorImageAt (I := I) (F.S.base.metric 0) x
      ⟨metricRm04 (I := I) (F.S.base.metric 0) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I)
          (F.S.base.metric 0) x⟩) ≠ 2
  rw [hconst x]
  exact hq2

omit [I.Boundaryless] in
theorem curvatureOperatorReactionEndomorphism3_eq_zero_of_mem_ker_of_finrank_image_ne_two
    (hne : ∀ x : F.M, Module.finrank ℝ
      (curvatureOperatorImageAt (I := I) (F.S.base.metric 0) x
        (terminalRmSub F x)) ≠ 2) :
    ∀ x : F.M, ∀ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      curvatureOperatorEndomorphismAt (I := I) (F.S.base.metric 0) x
          (terminalRmSub F x) a = 0 →
        curvatureOperatorReactionEndomorphism3
          (curvatureOperatorEndomorphismAt (I := I) (F.S.base.metric 0) x
            (terminalRmSub F x)).toLinearMap a = 0 := by
  intro x a ha
  have hdimx : Module.finrank ℝ (TangentSpace I x) = 3 :=
    (show Module.finrank ℝ (TangentSpace I x) =
      Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) from rfl).trans
      DifferentialGeometry.Topology.Morse.finrank_morseModel_three
  have htwo : Module.finrank ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) = 3 := by
    rw [ContinuousAlternatingMap.finrank_continuousAlternatingMap, hdimx]
    norm_num
  have hrank : Module.finrank ℝ
      ((curvatureOperatorEndomorphismAt (I := I) (F.S.base.metric 0) x
        (terminalRmSub F x)).toLinearMap.range) ≠ 2 := by
    rw [← curvatureOperatorImageAt_eq_range]
    exact hne x
  exact curvatureOperatorReactionEndomorphism3_eq_zero_of_mem_ker_of_finrank_range_ne_two
    htwo _ hrank ha

theorem curvatureOperatorReactionEndomorphism3_eq_zero_of_mem_ker_of_constantRankParallelKernel
    (hker : TerminalConstantRankParallelKernel (I := I) F) :
    ∀ x : F.M, ∀ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      curvatureOperatorEndomorphismAt (I := I) (F.S.base.metric 0) x
          (terminalRmSub F x) a = 0 →
        curvatureOperatorReactionEndomorphism3
          (curvatureOperatorEndomorphismAt (I := I) (F.S.base.metric 0) x
            (terminalRmSub F x)).toLinearMap a = 0 :=
  curvatureOperatorReactionEndomorphism3_eq_zero_of_mem_ker_of_finrank_image_ne_two F
    (curvatureOperatorImageAt_finrank_ne_two_of_constantRankParallelKernel F hker)

theorem terminalConstantRank_derivedData_hypotheses_of_kLim {kappa : ℝ}
    (hK : KLim (I := I) kappa F)
    (hker : TerminalConstantRankParallelKernel (I := I) F) :
    (∀ x : F.M, ∀ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
        0 ≤ (twoFormMetricData (I := I) (F.S.base.metric 0) x).inner
          (curvatureOperatorEndomorphismAt (I := I) (F.S.base.metric 0) x
            (terminalRmSub F x) a) a) ∧
      (∀ x : F.M, ∀ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
        curvatureOperatorEndomorphismAt (I := I) (F.S.base.metric 0) x
            (terminalRmSub F x) a = 0 →
          curvatureOperatorReactionEndomorphism3
            (curvatureOperatorEndomorphismAt (I := I) (F.S.base.metric 0) x
              (terminalRmSub F x)).toLinearMap a = 0) ∧
      (∀ x y : F.M, Module.finrank ℝ
          (curvatureOperatorImageAt (I := I) (F.S.base.metric 0) x
            (terminalRmSub F x)) =
          Module.finrank ℝ
            (curvatureOperatorImageAt (I := I) (F.S.base.metric 0) y
              (terminalRmSub F y))) ∧
      DifferentialGeometry.Geometry.Connection.IsParallelContinuousAlternatingSubmoduleFamily
        (F.S.base.metric 0)
        (fun x => curvatureOperatorKernelAt (I := I) (F.S.base.metric 0) x
          (terminalRmSub F x)) := by
  have hann :=
    curvatureOperatorReactionEndomorphism3_eq_zero_of_mem_ker_of_constantRankParallelKernel F hker
  obtain ⟨q, _hq, hconst, hpar⟩ := hker
  exact ⟨curvatureOperatorEndomorphismAt_inner_nonneg_of_kLim F hK, hann,
    fun x y => by rw [hconst x, hconst y], hpar⟩

end TerminalConstantRankReaction

section CurvatureRank

open DifferentialGeometry.Geometry.Curvature.DimensionThree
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

end CurvatureRank

section TerminalConstantRankProduct

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff

variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{0, 0, 0} (I := I) D)

local instance terminalConstantRankProductTopology : TopologicalSpace F.M := F.topology
local instance terminalConstantRankProductCharted : ChartedSpace H F.M := F.charted
local instance terminalConstantRankProductSmooth : IsManifold I ∞ F.M := F.smooth
local instance terminalConstantRankProductT2 : T2Space F.M := F.t2
local instance terminalConstantRankProductSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance terminalConstantRankProductInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance terminalConstantRankProductLocallyPathConnected :
    LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance terminalConstantRankProductSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

omit [I.Boundaryless] in
private theorem terminalTangentFinrank_aux (x : F.M) :
    Module.finrank ℝ (TangentSpace I x) = 3 :=
  (show Module.finrank ℝ (TangentSpace I x) =
    Module.finrank ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) from rfl).trans
    DifferentialGeometry.Topology.Morse.finrank_morseModel_three

theorem terminalGlobalAlternative_of_terminalConstantRankParallelKernel
    [ConnectedSpace F.M] {kappa : ℝ}
    (hK : KLim (I := I) kappa F)
    (hker : TerminalConstantRankParallelKernel (I := I) F) :
    DifferentialGeometry.RicciFlow.DimensionThree.CurvatureTimeSliceGlobalAlternative
      (I := I) (M := F.M) (F.S.base.metric 0) := by
  obtain ⟨hnonneg, hnull, hrank, hkernel⟩ :=
    terminalConstantRank_derivedData_hypotheses_of_kLim F hK hker
  have hcomplete : RiemannianMetricComplete (I := I) (F.S.base.metric 0) :=
    ⟨hK.complete 0 (by simpa only [hK.carrier_eq, Set.mem_Iic] using le_rfl)⟩
  exact DifferentialGeometry.RicciFlow.DimensionThree.curvature_time_slice_global_trichotomy_of_derived_data
    (I := I) (M := F.M) (F.S.base.metric 0) hcomplete hnonneg hnull hrank hkernel

theorem terminalNullPlaneRankNeTwo_of_terminalConstantRankParallelKernel
    (hker : TerminalConstantRankParallelKernel (I := I) F) :
    TerminalNullPlaneRankNeTwo (I := I) F := by
  obtain ⟨q, hq, hconst, _⟩ := hker
  have hq2 : q ≠ 2 := by rcases hq with h | h | h <;> omega
  intro x a b _ _ h2
  exact hq2 (hconst x ▸ h2)

end TerminalConstantRankProduct

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
