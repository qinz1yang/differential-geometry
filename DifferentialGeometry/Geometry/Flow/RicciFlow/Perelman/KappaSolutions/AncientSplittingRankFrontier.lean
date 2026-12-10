module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.AncientCurvatureRank
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.ClosedKernel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplittingNegativeTime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalCurvatureTrichotomy
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.LocallyConvex
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

open DifferentialGeometry.Geometry.Curvature.DimensionThree

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe u uE uH

section AncientSplitting

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance ancientSplittingRankFrontierTopology : TopologicalSpace F.M := F.topology
local instance ancientSplittingRankFrontierCharted : ChartedSpace H F.M := F.charted
local instance ancientSplittingRankFrontierSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientSplittingRankFrontierC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance ancientSplittingRankFrontierC2 : IsManifold I 2 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance ancientSplittingRankFrontierT2 : T2Space F.M := F.t2
local instance ancientSplittingRankFrontierSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance ancientSplittingRankFrontierTangentT2 :
    T2Space (TangentBundle I F.M) := F.t2TangentBundle
local instance ancientSplittingRankFrontierInhabited : Inhabited F.M := ⟨F.basepoint⟩

local instance ancientSplittingRankFrontierLocallyPathConnected :
    LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M

local instance ancientSplittingRankFrontierSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

def ancientCurvatureOperatorImageRank (t : ℝ) (x : F.M) : ℕ :=
  Module.finrank ℝ
    (curvatureOperatorImageAt (I := I) (F.S.metric t) x
      ⟨metricRm04At (I := I) (F.S.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule
          (I := I) (F.S.metric t) x⟩)

def AncientCurvatureOperatorConstantRank (q : ℕ) : Prop :=
  ∀ t : ℝ, t ≤ 0 → ∀ x : F.M, ancientCurvatureOperatorImageRank (I := I) F t x = q

def AncientCurvatureOperatorKernelParallel : Prop :=
  ∀ t : ℝ, t ≤ 0 →
    IsParallelContinuousAlternatingSubmoduleFamily (F.S.metric t)
      (fun x : F.M =>
        curvatureOperatorKernelAt (I := I) (F.S.metric t) x
          ⟨metricRm04At (I := I) (F.S.metric t) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (I := I) (F.S.metric t) x⟩)

def AncientCurvatureOperatorConstantRankParallelKernel : Prop :=
  ∃ q : ℕ, (q = 0 ∨ q = 1) ∧
    AncientCurvatureOperatorConstantRank (I := I) F q ∧
    AncientCurvatureOperatorKernelParallel (I := I) F

def AncientNullPlaneSplittingFrontier : Prop :=
  AncientCurvatureOperatorConstantRankParallelKernel (I := I) F ∧
    NegativeTimeUniversalCoverSplitting (I := I) F

theorem ancientCurvatureOperatorConstantRankParallelKernel_of_terminal_null_plane
    (hdim : Module.finrank ℝ E = 3)
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → MetricComplete (I := I) (F.atTime t))
    (hbounded : ∀ a b : ℝ, a < b → b ≤ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b, ∀ x : F.M,
        F.rmNormSq (I := I) t x ≤ C)
    (hnotFlat : PointedFlowNotFlat (I := I) F)
    (x₀ : F.M) (v w : TangentSpace I x₀)
    (hplane : 0 < (F.S.metric 0).inner x₀ v v * (F.S.metric 0).inner x₀ w w -
      ((F.S.metric 0).inner x₀ v w) ^ 2)
    (hnull : metricRm04StandardAt (F.S.metric 0) x₀ v w w v = 0) :
    AncientCurvatureOperatorConstantRankParallelKernel F := by
  let _ : ConnectedSpace F.M := hconnected
  have hnonflat : ∃ t ≤ (0 : ℝ), ∃ x : F.M, metricRm04At (F.S.metric t) x ≠ 0 := by
    obtain ⟨t, ht, x, hx⟩ := hnotFlat
    refine ⟨t, ht, x, ?_⟩
    intro hz
    apply hx
    exact (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_eq_zero_iff _ x 4 _).mpr hz
  have hcomp (t : ℝ) (ht : t ≤ 0) : RiemannianMetricComplete (F.S.metric t) :=
    ⟨hcomplete t ht⟩
  have hcar : Set.Iic (0 : ℝ) ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := fun _ ht => ht
  have hreg : Set.Iio (0 : ℝ) ⊆ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.regular := fun _ ht => ht
  have hcone (t : ℝ) (ht : t ≤ 0) (x : F.M) :
      metricAlgebraicCurvatureTensorAt (F.S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) :=
    curvatureOperator_nonnegative_of_complete_ancient F.S F.isSolution
      (fun _ hr => hcar (hr.trans ht))
      (fun _ hr => hreg (hr.trans_le ht))
      (fun r hr => hcomp r (hr.trans ht)) hdim x
  refine ⟨1, Or.inr rfl, ?_, ?_⟩
  · intro t ht x
    exact curvatureOperatorImageAt_finrank_eq_one_of_complete_ancient_nonflat_null_plane
      F.S F.isSolution hdim hcar hreg hcomp hbounded hnonflat
      le_rfl x₀ v w hplane hnull ht x
  · intro t ht
    exact curvatureOperatorKernelAt_parallel_at_right_endpoint F.S F.isSolution hdim
      (a := t - 1) (t := t) (by linarith)
      (fun _ hr => hcar (hr.2.trans ht))
      (fun _ hr => hreg (hr.2.trans_le ht))
      (fun r hr => hcone r (hr.2.trans ht))

open DifferentialGeometry.Geometry.Curvature.DimensionThree in
omit [I.Boundaryless] in
theorem scalar_pos_at_zero_of_constantRank_one
    (hdim : Module.finrank ℝ E = 3)
    (hcurvature : ∀ t : ℝ, t ≤ 0 →
      PointedFlowNonnegativeCurvatureOperator (I := I) F t)
    (hrank : AncientCurvatureOperatorConstantRank (I := I) F 1) :
    ∀ x : F.M, 0 < F.S.scalar 0 x := by
  intro x
  have hcone : metricAlgebraicCurvatureTensorAt (I := I) (M := F.M)
      (F.S.metric 0) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
    apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
    intro n c v w
    have h := hcurvature 0 le_rfl x n c v w
    simpa only [algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt,
      tensor04StandardAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] using h
  exact metricScalarAt_pos_of_mem_nonnegativeCone_of_curvatureOperator_rank_one
    (I := I) hdim (F.S.metric 0) x hcone (hrank 0 le_rfl x)

theorem ancient_fixed_universal_cover_product_of_null_plane_of_frontier
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → MetricComplete (I := I) (F.atTime t))
    (hfrontier : AncientNullPlaneSplittingFrontier (I := I) F) :
    let _ : ConnectedSpace F.M := hconnected
    ∃ G : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} (I := 𝓡 2) DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
      let _ : TopologicalSpace G.M := G.topology
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
      let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
      let _ : IsManifold (𝓡 2) 1 G.M :=
        IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
      let _ : T2Space G.M := G.t2
      let _ : SigmaCompactSpace G.M := G.sigmaCompact
      ConnectedSpace G.M ∧ SimplyConnectedSpace G.M ∧
      (∀ t : ℝ, t ≤ 0 → MetricComplete (I := 𝓡 2) (G.atTime t)) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) ∧
      ∃ Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M,
        ∀ (t : ℝ), t ≤ 0 → ∀ (y : G.M) (s : ℝ)
          (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
          (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Phi (y, s))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
              (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
            (G.S.metric t).inner y v w + a * c :=
  ancient_fixed_universal_cover_product_of_negative_time_splitting F hconnected hcomplete
    hfrontier.2

open DifferentialGeometry.Geometry.Curvature.DimensionTwo in
theorem nonempty_terminalSurfaceProduct_of_frontier
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → MetricComplete (I := I) (F.atTime t))
    (hfrontier : AncientNullPlaneSplittingFrontier (I := I) F) :
    Nonempty (TerminalSurfaceProduct (I := I) (F.S.metric 0)) := by
  let _ : ConnectedSpace F.M := hconnected
  obtain ⟨G, hG⟩ :=
    ancient_fixed_universal_cover_product_of_null_plane_of_frontier F hconnected hcomplete
      hfrontier
  let _ : TopologicalSpace G.M := G.topology
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
  let _ : IsManifold (𝓡 2) ∞ G.M := G.smooth
  let _ : IsManifold (𝓡 2) 1 G.M :=
    IsManifold.of_le (I := 𝓡 2) (M := G.M) (n := ∞) (by decide)
  let _ : T2Space G.M := G.t2
  let _ : SigmaCompactSpace G.M := G.sigmaCompact
  obtain ⟨hconnG, -, hcompleteG, hscalarG, Phi, hprod⟩ := hG
  have hdim2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  refine ⟨{
    S := G.M
    topology := G.topology
    charted := G.charted
    smooth := G.smooth
    t2 := G.t2
    sigmaCompact := G.sigmaCompact
    connected := hconnG
    h := G.S.metric 0
    Phi := Phi
    product := fun y s v w a c => hprod 0 le_rfl y s v w a c
    complete := ⟨hcompleteG 0 le_rfl⟩
    positive :=
      hasPositiveSectionalCurvature_of_forall_metricScalarAt_pos_of_finrank_eq_two
        (G.S.metric 0) hdim2 (fun y => hscalarG 0 le_rfl y) }⟩

theorem terminalNullPlaneSplitting_of_frontier
    (hconnected : ConnectedSpace F.M)
    (hcomplete : ∀ t : ℝ, t ≤ 0 → MetricComplete (I := I) (F.atTime t))
    (hfrontier : AncientNullPlaneSplittingFrontier (I := I) F) :
    TerminalNullPlaneSplitting (I := I) F :=
  fun _ _ _ _ _ =>
    Or.inr (nonempty_terminalSurfaceProduct_of_frontier F hconnected hcomplete hfrontier)

end AncientSplitting


end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
