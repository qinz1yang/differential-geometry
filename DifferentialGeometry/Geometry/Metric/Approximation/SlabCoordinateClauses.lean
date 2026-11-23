module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.GromovHausdorff
public import Mathlib.Topology.UniformSpace.Dini
public import DifferentialGeometry.Geometry.Comparison.Geodesic.DistanceBound
public import DifferentialGeometry.Geometry.Comparison.Toponogov.EscapingRadialArms
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.LocalToGlobal
public import DifferentialGeometry.Geometry.Metric.L2Product
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingEnclosure
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingDerivative
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import DifferentialGeometry.Geometry.Comparison.Soul.EmbeddedSliceManifold
public import DifferentialGeometry.Geometry.Metric.BallConnected

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.MetricGeometry

section Metric

variable {X : Type*} [MetricSpace X] {Y : Type*} [MetricSpace Y]

theorem isProperMap_slabCoord {η : X → ℝ} (hη : Continuous η) {p : X} {L a r : ℝ}
    (hr : r < L) (hcpt : IsCompact (closedBall p r))
    (hencl : ∀ x ∈ ball p L, |η x| < a → dist x p ≤ r) :
    IsProperMap (fun x : {x // x ∈ ball p L ∧ |η x| < a} =>
      (⟨η x, abs_lt.mp x.2.2⟩ : Ioo (-a) a)) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨(hη.comp continuous_subtype_val).subtype_mk _, fun K hK => ?_⟩
  rw [Subtype.isCompact_iff]
  have hK' : IsCompact ((Subtype.val : Ioo (-a) a → ℝ) '' K) := hK.image continuous_subtype_val
  have heq : (Subtype.val : {x // x ∈ ball p L ∧ |η x| < a} → X) ''
      ((fun x : {x // x ∈ ball p L ∧ |η x| < a} =>
        (⟨η x, abs_lt.mp x.2.2⟩ : Ioo (-a) a)) ⁻¹' K) =
      closedBall p r ∩ η ⁻¹' ((Subtype.val : Ioo (-a) a → ℝ) '' K) := by
    ext y
    constructor
    · rintro ⟨⟨y, hy⟩, hyK, rfl⟩
      exact ⟨mem_closedBall.mpr (hencl y hy.1 hy.2), ⟨_, hyK, rfl⟩⟩
    · rintro ⟨hyr, ⟨k, hk, hky⟩⟩
      have hya : |η y| < a := by rw [← hky]; exact abs_lt.mpr k.2
      have hyL : y ∈ ball p L := mem_ball.mpr ((mem_closedBall.mp hyr).trans_lt hr)
      refine ⟨⟨y, hyL, hya⟩, ?_, rfl⟩
      change (⟨η y, abs_lt.mp hya⟩ : Ioo (-a) a) ∈ K
      have hk' : (⟨η y, abs_lt.mp hya⟩ : Ioo (-a) a) = k := Subtype.ext hky.symm
      rw [hk']
      exact hk
  rw [heq]
  exact hcpt.inter_right (hK'.isClosed.preimage hη)

end Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem Icc_subset_image_ball_of_rankOne (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β L c e : ℝ}
    (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β) {η : M → ℝ} (hηc : Continuous η)
    (hval : ∀ x ∈ ball p L, |η x - (α.toFun x).fst| < e) (hc : 0 ≤ c) (hcL : c + 3 * β < L)
    (hcβ : c + β < β⁻¹) :
    Icc (-(c - 2 * β - e)) (c - 2 * β - e) ⊆ η '' ball p L := by
  have hβ0 := α.error_pos
  have hpt : ∀ c' : ℝ, |c'| = c → ∃ x ∈ ball p L, |(α.toFun x).fst - c'| < 2 * β := by
    intro c' hc'
    set y : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (c', y₀) with hy
    have hyq : dist y (WithLp.toLp 2 ((0 : ℝ), y₀)) < β⁻¹ - β := by
      have h := DifferentialGeometry.Geometry.dist_withLp_le_sqrt (u := y) (v := WithLp.toLp 2 ((0 : ℝ), y₀)) (c := c) (D := 0)
        (by simp [hy, hc']) (by simp [hy])
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hc] at h
      linarith
    obtain ⟨x, hxβ, hyx⟩ := α.coverage_witness y hyq
    have hrad := (abs_le.mp (α.radial_error x hxβ)).1
    have h1 := dist_triangle (α.toFun x) y (WithLp.toLp 2 ((0 : ℝ), y₀))
    have h2 : dist y (WithLp.toLp 2 ((0 : ℝ), y₀)) ≤ c := by
      have h := DifferentialGeometry.Geometry.dist_withLp_le_sqrt (u := y) (v := WithLp.toLp 2 ((0 : ℝ), y₀)) (c := c) (D := 0)
        (by simp [hy, hc']) (by simp [hy])
      rwa [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hc] at h
    have hfst : |(α.toFun x).fst - y.fst| ≤ dist (α.toFun x) y :=
      by simpa only [Real.dist_eq] using WithLp.dist_fst_le (α.toFun x) y
    have hyfst : y.fst = c' := by simp [hy]
    rw [hyfst] at hfst
    refine ⟨x, mem_ball.mpr ?_, hfst.trans_lt ?_⟩
    · rw [dist_comm] at hyx
      linarith
    · rw [dist_comm]; exact hyx
  obtain ⟨xp, hxp, hxpc⟩ := hpt c (abs_of_nonneg hc)
  obtain ⟨xm, hxm, hxmc⟩ := hpt (-c) (by rw [abs_neg, abs_of_nonneg hc])
  have hpre := (DifferentialGeometry.Geometry.isPreconnected_ball_of_complete g hEnorm p L).image η
    hηc.continuousOn
  have hsub := hpre.Icc_subset (mem_image_of_mem η hxm) (mem_image_of_mem η hxp)
  refine (Icc_subset_Icc ?_ ?_).trans hsub
  · have := (abs_lt.mp (hval xm hxm)).2
    have := (abs_lt.mp hxmc).2
    linarith
  · have := (abs_lt.mp (hval xp hxp)).1
    have := (abs_lt.mp hxpc).1
    linarith

end DifferentialGeometry.MetricGeometry
