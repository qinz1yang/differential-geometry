module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceCopy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardClosedLimitCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.JointRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.BufferedReference
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

open DifferentialGeometry.Analysis.TimeInterval

@[expose] public section

noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Metric.Coordinates
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow

section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem solutionOn_closed_of_joint_gram
    {a b : ℝ} (hab : a < b) (g : ℝ → SmoothRiemannianMetric I M)
    (hgram : ∀ (q : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) q p.2 i j)
        (Icc a b ×ˢ (trivializationAt E (TangentSpace I) q).baseSet))
    (hpde : ∀ t ∈ Ioo a b, ∀ (q : M) (v w : TangentSpace I q),
      HasDerivAt (fun s => (g s).inner q v w) (-2 * ricciTensor (g t) q v w) t) :
    IsSolutionOn ({ metric := g } :
      SolutionBasic.SolutionFamily (I := I) (M := M)) (RealTimeInterval.closed a b hab.le) := by
  apply isSolutionOn_of_joint_metric (RealTimeInterval.closed a b hab.le)
    (uniqueDiffOn_Icc hab) g
    (Family.metricCLMSection_jointContMDiffOn_of_chartGram_on g (Icc a b) hgram)
  intro t ht q v w
  exact (hpde t ht q v w).hasDerivWithinAt

end

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3 := EuclideanSpace ℝ (Fin 3)
private abbrev C := Metric.sphere (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3) 1 × ℝ
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private local instance : ConnectedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q := by
  let : ConnectedSpace (Metric.sphere (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3) 1) :=
    Subtype.connectedSpace (isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3])) (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3) zero_le_one)
  exact cylinderReferenceCopy.equiv.toHomeomorph.connectedSpace_iff.mp inferInstance

private theorem shrinkingCylinder_curvature_bound {b : ℝ} (hb : b < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, t ≤ b → ∀ x : C,
      normSq0S (shrinkingCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3) t) x 4
        (metricRm04At (shrinkingCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3) t) x) ≤ K := by
  let g := roundMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3) (n := 2)
  obtain ⟨B, hB, hbound⟩ := DifferentialGeometry.Geometry.Metric.Tensor.exists_pos_bound_norm_on_compact g
    (metricRm04 g) (isCompact_univ)
  let A := 2 * (1 - b)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨(A⁻¹) ^ 2 * B ^ 2, mul_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
  intro t ht x
  have ht1 : t < 1 := ht.trans_lt hb
  let c := 2 * (1 - t)
  have hc : 0 < c := by dsimp [c]; positivity
  have hAc : A ≤ c := by dsimp [A, c]; linarith
  have hmetric : shrinkingCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3) t = cylinderMetric (scaleMetric c hc g) := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [shrinkingCylinderMetric_inner ht1, cylinderMetric_inner]
    exact congrArg (fun z : ℝ => z + v.2 * w.2)
      (scaleMetric_inner c hc g y.1
        (v.1 : TangentSpace (𝓡 2) y.1) (w.1 : TangentSpace (𝓡 2) y.1)).symm
  rw [hmetric]
  change normSq0S ((scaleMetric c hc g).prod (euclideanMetric (E := ℝ))) x 4
    (metricRm04At ((scaleMetric c hc g).prod (euclideanMetric (E := ℝ))) x) ≤ _
  rw [normSq0S_metricRm04At_productReal]
  have hscale : normSq0S (scaleMetric c hc g) x.1 4 (metricRm04At (scaleMetric c hc g) x.1) =
      (c⁻¹) ^ 2 * normSq0S g x.1 4 (metricRm04At g x.1) := by
    simp only [← metricRm04_apply]
    rw [metricRm_scale, TensorInner.Tensor0S.normSq0S_smul, TensorInner.Tensor0S.normSq0S_scale]
    field_simp
  rw [hscale]
  have hrm : normSq0S g x.1 4 (metricRm04At g x.1) ≤ B ^ 2 := by
    have h := hbound x.1 (mem_univ _)
    have hn := normSq0S_nonneg g x.1 4 (metricRm04At g x.1)
    rw [metricRm04_apply] at h
    exact (Real.sqrt_le_iff.mp h).2
  have hi : c⁻¹ ≤ A⁻¹ := inv_anti₀ hA hAc
  have hisq : (c⁻¹) ^ 2 ≤ (A⁻¹) ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hc.le) hi 2
  exact mul_le_mul hisq hrm (normSq0S_nonneg _ _ _ _) (sq_nonneg _)

private theorem cylinder_limit_eq_shrinking_of_closed_solution
    {τ : ℝ} (hτ : 0 < τ) (g : ℝ → SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q)
    (hgram : ∀ (q : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) q p.2 i j)
        (Icc 0 τ ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3 (TangentSpace (𝓡 3)) q).baseSet))
    (hpde : ∀ t ∈ Ioo 0 τ, ∀ (q : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q) (v w : TangentSpace (𝓡 3) q),
      HasDerivAt (fun s => (g s).inner q v w) (-2 * ricciTensor (g t) q v w) t)
    (hzero : g 0 = cylinderReferenceMetric)
    (hcurv : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 τ, ∀ q : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q,
      normSq0S (g t) q 4 (metricRm04 (g t) q) ≤ K) :
    ∀ t ∈ Icc 0 τ, t < 1 →
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t) cylinderReferenceCopy.equiv =
        shrinkingCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3) t := by
  let S₁ : SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q) :=
    { metric := g }
  have hS₁ : IsSolutionOn S₁ (RealTimeInterval.closed 0 τ hτ.le) := solutionOn_closed_of_joint_gram hτ g hgram hpde
  let S₂c : SolutionBasic.SolutionFamily (I := IC) (M := C) :=
    { metric := shrinkingCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3) }
  have hS₂c : IsSolutionOn S₂c (RealTimeInterval.closedOpen (-1) 1 (by norm_num)) := shrinkingCylinderMetric_isSolutionOn_interval
    (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3) (by norm_num : (-1 : ℝ) < 1) le_rfl
  let S₂ := S₂c.pullback cylinderReferenceCopy.equiv.symm
  have hS₂ : IsSolutionOn S₂ (RealTimeInterval.closedOpen (-1) 1 (by norm_num)) := hS₂c.pullback S₂c cylinderReferenceCopy.equiv.symm
  obtain ⟨R₁, hR₁, hRm₁⟩ := hcurv
  intro t ht ht1
  by_cases ht0 : t = 0
  · subst t
    rw [hzero, pullback_cylinderReferenceMetric, shrinkingCylinderMetric_zero]
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  obtain ⟨R₂, hR₂, hRm₂⟩ := shrinkingCylinder_curvature_bound ht1
  have hcomplete₂ : RiemannianMetricComplete (S₂.metric (-1)) :=
    RiemannianMetricComplete.pullbackCross (shrinkingCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3) (-1))
      cylinderReferenceCopy.equiv.symm
      (shrinkingCylinderMetric_complete (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3) (-1))
  have heq : ∀ s ∈ Icc 0 t, S₁.metric s = S₂.metric s := by
    refine forward_unique_on_closed_slab_of_complete_bounded_curvature_of_buffered_reference
      S₁ S₂ hS₁ hS₂ (a₀ := -1) (a := 0) (b := t) (by norm_num) htpos
      ?_ ?_ ?_ ?_ hcomplete₂ hR₁ hR₂ ?_ ?_ ?_
    · intro s hs
      exact ⟨hs.1, hs.2.trans ht.2⟩
    · intro s hs
      exact ⟨hs.1, hs.2.trans_lt ht1⟩
    · intro s hs
      exact ⟨hs.1, hs.2.trans_le ht.2⟩
    · intro s hs
      exact ⟨hs.1, hs.2.trans ht1⟩
    · intro s hs q
      exact hRm₁ s ⟨hs.1, hs.2.trans ht.2⟩ q
    · intro s hs q
      change normSq0S (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
        (shrinkingCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3) s) cylinderReferenceCopy.equiv.symm) q 4
        (metricRm04At (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          (shrinkingCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3) s) cylinderReferenceCopy.equiv.symm) q) ≤ R₂
      rw [Convergence.Naturality.riemannNormSq_cross]
      exact hRm₂ s hs.2 _
    · change g 0 = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (shrinkingCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3) 0)
          cylinderReferenceCopy.equiv.symm
      rw [hzero, shrinkingCylinderMetric_zero]
      rfl
  have h := congrArg (fun G => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross G cylinderReferenceCopy.equiv)
    (heq t ⟨htpos.le, le_rfl⟩)
  change DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t) cylinderReferenceCopy.equiv =
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (shrinkingCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3) t) cylinderReferenceCopy.equiv.symm)
      cylinderReferenceCopy.equiv at h
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans, Diffeomorph.self_trans_symm,
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl] at h
  exact h

local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.instTopologicalSpaceMEuclideanSpaceRealFinOfNatNatCylinderPointedReference : TopologicalSpace cylinderPointedReference.M := cylinderPointedReference.topology
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.instChartedSpaceMEuclideanSpaceRealFinOfNatNatCylinderPointedReference : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3 cylinderPointedReference.M := cylinderPointedReference.charted
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.instT2SpaceMEuclideanSpaceRealFinOfNatNatCylinderPointedReference : T2Space cylinderPointedReference.M := cylinderPointedReference.t2
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.instIsManifoldMEuclideanSpaceRealFinOfNatNatCylinderPointedReference : IsManifold (𝓡 3) ∞ cylinderPointedReference.M := cylinderPointedReference.smooth
private local instance : SigmaCompactSpace cylinderPointedReference.M := cylinderPointedReference.sigmaCompact

theorem standard_cylinder_closed_limit_eq_shrinking
    {τ : ℝ} {hτ : 0 < τ} {hlt : ENNReal.ofReal τ < uniformStandardLifetime}
    {S : ℕ → StandardSolution} {x : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3} {φ : ℕ → ℕ}
    (Φ : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps (standardClosedPointedFlowSequence τ hτ hlt S x)
      cylinderPointedReference φ)
    (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (hinit : ∀ j, sourceMetric Φ j 0 =
      sourceMetricRestriction Φ cylinderReferenceMetric j)
    (bf : BumpFamily Φ)
    (co : FlowMetricConvergenceData Φ cylinderReferenceMetric bf hsrc 0 τ)
    (hzero : co.gInf 0 = cylinderReferenceMetric)
    (hgram : ∀ (q : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          (co.gInf p.1) q p.2 i j)
        (Icc 0 τ ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3 (TangentSpace (𝓡 3)) q).baseSet))
    (hpde : ∀ t ∈ Ioo 0 τ, ∀ (q : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CylinderReferenceInitialCharts.Q) (v w : TangentSpace (𝓡 3) q),
      HasDerivAt (fun s => (co.gInf s).inner q v w)
        (-2 * ricciTensor (co.gInf t) q v w) t) :
    ∀ t ∈ Icc 0 τ, t < 1 →
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (co.gInf t) cylinderReferenceCopy.equiv =
        shrinkingCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification.E3) t := by
  apply cylinder_limit_eq_shrinking_of_closed_solution hτ co.gInf hgram hpde hzero
  exact standard_closed_limit_curvature_bound Φ hsrc htgt hinit bf co

end DifferentialGeometry.RicciFlow
