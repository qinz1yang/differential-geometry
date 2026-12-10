module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.UniversalCover
public import DifferentialGeometry.Geometry.Curvature.RicciNonnegativeConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.UniversalCover
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.AncientCurvatureRank
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.CylinderPreservation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.GlobalCurvatureSurface
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.LocallyConvex
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed

public section

noncomputable section

open Bundle Set
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private theorem rank_le_one_on_closed_past [SimplyConnectedSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hdim : Module.finrank ℝ E = 3) {T a : ℝ} (ha : a < T)
    (hcarrier : Iic T ⊆ D.carrier) (hregular : Iio T ⊆ D.regular)
    (hcomplete : ∀ t ≤ T, RiemannianMetricComplete (S.metric t))
    (hbound : ∀ u v : ℝ, u < v → v ≤ T →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc u v, ∀ x : M,
        normSq0S (S.metric t) x 4 (metricRm04At (S.metric t) x) ≤ C)
    (hpast : ∀ t ≤ a, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.metric t) x)) = 1) :
    ∀ t ≤ T, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.metric t) x)) ≤ 1 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let D₀ := Analysis.TimeInterval.RealTimeInterval.infiniteClosed a a le_rfl
  let U := S
  have hU : IsSolutionOn U D₀ := isSolutionOn_timeRestrict hS
    (fun r hr => hcarrier (hr.trans ha.le)) (fun r hr => hregular (hr.trans ha))
  obtain ⟨N, _htop, _hcs, _hmanifold, _ht2, _hσ, G, Phi, _hconn, _, _, _, _, hp⟩ :=
    exists_positive_surface_global_product_on_closed_past_of_curvatureOperatorImage_rank_eq_one
      (show a ≤ a from le_rfl) U hU hdim
      (fun t ht => hcomplete t (ht.trans ha.le)) hpast
  let V := S.pullback Phi
  have hV : IsSolutionOn V D := hS.pullback S Phi
  have hdim3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    rw [Module.finrank_prod]; simp
  have hcomp (r : ℝ) (hr : r ≤ T) : RiemannianMetricComplete (V.metric r) :=
    riemannianMetricComplete_pullbackMetricCross (hcomplete r hr) Phi
  have hRic (r : ℝ) (hr : r ≤ T) (x : N × ℝ) (v : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x) :
      0 ≤ ricciTensor (V.metric r) x v v :=
    ricciTensor_nonnegative_of_curvatureOperator_nonnegative _ x
      (curvatureOperator_nonnegative_of_complete_ancient V hV
        (fun q hq => hcarrier (hq.trans hr)) (fun q hq => hregular (hq.trans_le hr))
        (fun q hq => hcomp q (hq.trans hr)) hdim3 x) v
  have hinit : V.metric a = cylinderMetric (G.metric a) := by
    change DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric a) Phi = _
    rw [show DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric a) Phi =
      (G.metric a).prod (euclideanMetric (E := ℝ)) from hp a le_rfl]
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [SmoothRiemannianMetric.prod_inner, cylinderMetric_inner]
    change _ + inner ℝ (v.2 : ℝ) (w.2 : ℝ) = _
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hnegative (t : ℝ) (ht : t < T) (x : M) :
      Module.finrank ℝ (curvatureOperatorImageAt (S.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.metric t) x)) ≤ 1 := by
    by_cases hta : t ≤ a
    · exact (hpast t hta x).le
    have hat : a < t := lt_of_not_ge hta
    have hcurv : ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Icc (a - 1) t, ∀ y,
        normSq0S (V.metric r) y 4 (V.rm04 r y) ≤ K := by
      obtain ⟨K, hK, hKbound⟩ := hbound (a - 1) t (by linarith) ht.le
      refine ⟨K, hK, fun r hr y => ?_⟩
      change normSq0S (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric r) Phi) y 4
        (metricRm04At (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric r) Phi) y) ≤ K
      rw [riemannNormSq_cross]
      exact hKbound r hr (Phi y)
    have hr := curvatureOperatorImageAt_finrank_le_one_of_initial_cylinder V hV
      (a₀ := a - 1) (by linarith) hat
      (fun r hr => hcarrier (hr.2.trans ht.le))
      (fun r hr => hregular (hr.2.trans_lt ht))
      (hcomp (a - 1) (by linarith)) hcurv
      (fun r hr => hRic r (hr.2.trans ht.le)) (by simp) (G.metric a) hinit
      t ⟨hat.le, le_rfl⟩ (Phi.symm x)
    have heq : Module.finrank ℝ (curvatureOperatorImageAt (V.metric t) (Phi.symm x)
        (metricAlgebraicCurvatureTensorAt (V.metric t) (Phi.symm x))) =
        Module.finrank ℝ (curvatureOperatorImageAt (S.metric t) x
          (metricAlgebraicCurvatureTensorAt (S.metric t) x)) := by
      unfold metricAlgebraicCurvatureTensorAt
      rw [← metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank _ _ hdim3,
        ← metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank _ _ hdim]
      change DimensionThree.metricCurvatureOperatorRankAt
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) Phi) (Phi.symm x) hdim3 = _
      rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_localPullMetric,
        DimensionThree.metricCurvatureOperatorRankAt_localPull _ _ _ _ hdim3 hdim]
      simp only [Phi.apply_symm_apply]
    exact heq ▸ hr
  intro t ht x
  have hclosed := isClosed_curvatureOperatorImageAt_finrank_le_on_closed_set S hS hdim x 1
    isClosed_Iic hcarrier
  apply (hclosed.closure_subset ?_).1
  have hsub : Iio T ⊆ {r : ℝ | Module.finrank ℝ
      (curvatureOperatorImageAt (S.metric r) x
        ⟨metricRm04At (S.metric r) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric r) x⟩) ≤ 1} ∩ Iic T :=
    fun r hr => ⟨hnegative r hr x, (show r < T from hr).le⟩
  apply closure_mono hsub
  rw [closure_Iio]
  exact ht

open DifferentialGeometry.Topology.Covering in
theorem curvatureOperatorImageAt_finrank_eq_one_of_complete_ancient_rank_one
    [ConnectedSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hdim : Module.finrank ℝ E = 3) {T : ℝ}
    (hcarrier : Iic T ⊆ D.carrier) (hregular : Iio T ⊆ D.regular)
    (hcomplete : ∀ t ≤ T, RiemannianMetricComplete (S.metric t))
    (hbound : ∀ u v : ℝ, u < v → v ≤ T →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc u v, ∀ x : M,
        normSq0S (S.metric t) x 4 (metricRm04At (S.metric t) x) ≤ C)
    {s : ℝ} (hs : s ≤ T) (x₀ : M)
    (hrank : Module.finrank ℝ (curvatureOperatorImageAt (S.metric s) x₀
      (metricAlgebraicCurvatureTensorAt (S.metric s) x₀)) = 1) :
    ∀ t ≤ T, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.metric t) x)) = 1 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hnonflat : ∃ t ≤ T, ∃ x : M, metricRm04At (S.metric t) x ≠ 0 := by
    refine ⟨s, hs, x₀, ?_⟩
    intro hz
    have hzero := (DimensionThree.metricCurvatureOperatorRankAt_eq_zero_iff
      (S.metric s) x₀ hdim).mpr hz
    rw [metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank
      (S.metric s) x₀ hdim] at hzero
    exact zero_ne_one (hzero.symm.trans hrank)
  have hpositive (t : ℝ) (ht : t ≤ T) (x : M) : 0 < Module.finrank ℝ
      (curvatureOperatorImageAt (S.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.metric t) x)) :=
    curvatureOperatorImageAt_finrank_pos_of_complete_ancient_nonflat
      S hS hdim hcarrier hregular hcomplete hbound hnonflat ht x
  have hR (r : ℝ) (hr : r ≤ T) (x : M) :
      metricAlgebraicCurvatureTensorAt (S.metric r) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) :=
    curvatureOperator_nonnegative_of_complete_ancient S hS
      (fun q hq => hcarrier (hq.trans hr)) (fun q hq => hregular (hq.trans_le hr))
      (fun q hq => hcomplete q (hq.trans hr)) hdim x
  have hpast (t : ℝ) (ht : t ≤ s - 1) (x : M) :
      Module.finrank ℝ (curvatureOperatorImageAt (S.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.metric t) x)) = 1 := by
    have hts : t < s := by linarith
    have hle := curvatureOperatorImageAt_finrank_le_at_later_time_on_closed_interval
      S hS hdim (a := t - 1) (by linarith) hts
      (fun r hr => hcarrier (hr.2.trans hs))
      (fun r hr => hregular (hr.2.trans_le hs))
      (fun r hr => hR r (hr.2.trans hs)) x x₀
    have hpos := hpositive t (hts.le.trans hs) x
    have hleOne := hle.trans_eq hrank
    exact Nat.le_antisymm hleOne hpos
  let _ : Inhabited M := ⟨x₀⟩
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let _ : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let _ : SemilocallySimplyConnectedSpace M :=
    manifold_semilocallySimplyConnectedSpace (I := I) (M := M)
  let _ : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let U := S.universalCover
  have hU : IsSolutionOn U D := hS.universalCover S
  have hcomp (t : ℝ) (ht : t ≤ T) : RiemannianMetricComplete (U.metric t) :=
    S.universalCover_complete t (hcomplete t ht)
  have hbounded (u v : ℝ) (huv : u < v) (hv : v ≤ T) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc u v, ∀ x : UniversalCover M,
        normSq0S (U.metric t) x 4 (metricRm04At (U.metric t) x) ≤ C := by
    obtain ⟨C, hC, hb⟩ := hbound u v huv hv
    refine ⟨C, hC, fun t ht x => ?_⟩
    change normSq0S (UniversalCover.liftedMetric (S.metric t)) x 4
      (metricRm04At (UniversalCover.liftedMetric (S.metric t)) x) ≤ C
    rw [UniversalCover.normSq0S_metricRm04At_liftedMetric]
    exact hb t ht (UniversalCover.proj x)
  have hupper := rank_le_one_on_closed_past U hU hdim (a := s - 1) (by linarith)
    hcarrier hregular hcomp hbounded (fun t ht x =>
      (UniversalCover.curvatureOperatorImageAt_finrank_liftedMetric
        (S.metric t) x hdim).trans (hpast t ht (UniversalCover.proj x)))
  intro t ht x
  let y : UniversalCover M := ⟨x, ⟦PathConnectedSpace.somePath x₀ x⟧⟩
  have hy := hupper t ht y
  have heq := UniversalCover.curvatureOperatorImageAt_finrank_liftedMetric
    (S.metric t) y hdim
  have hle : Module.finrank ℝ (curvatureOperatorImageAt (S.metric t) x
      (metricAlgebraicCurvatureTensorAt (S.metric t) x)) ≤ 1 := heq ▸ hy
  have hpos := hpositive t ht x
  omega

end DifferentialGeometry.RicciFlow
