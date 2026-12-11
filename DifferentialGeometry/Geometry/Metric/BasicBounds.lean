module

public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond

public section

noncomputable section

open Set Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

theorem SmoothRiemannianMetric.exists_sqrt_inner_le_of_compact
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] (g : SmoothRiemannianMetric I M)
    {V : (y : M) → TangentSpace I y}
    (hV : ContMDiff I I.tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle I M))) :
    ∃ C : ℝ, ∀ y, Real.sqrt (g.inner y (V y) (V y)) ≤ C := by
  have happ : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun m : M => (⟨m, g.inner m (V m) (V m)⟩ : TotalSpace ℝ (Bundle.Trivial M ℝ))) :=
    ContMDiff.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ) (b := id) g.contMDiff hV hV
  have hc : Continuous fun m : M => g.inner m (V m) (V m) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hpx := happ x
    rw [Bundle.contMDiffAt_totalSpace_iff] at hpx
    exact hpx.2.continuousAt
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Real.continuous_sqrt.comp hc).continuousOn
  exact ⟨C, fun y => (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    (hC y (mem_univ y)))⟩

namespace Geometry.Metric

theorem gram_pos_of_sub_smul_ne_zero {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (g : SmoothRiemannianMetric I M)
    (x : M) {u w : TangentSpace I x} (hu : u ≠ 0) (hw : ∀ t : ℝ, w - t • u ≠ 0) :
    0 < g.inner x u u * g.inner x w w - g.inner x u w ^ 2 := by
  have ha : 0 < g.inner x u u := g.pos x u hu
  set t : ℝ := g.inner x u w / g.inner x u u with ht
  have hy : 0 < g.inner x (w - t • u) (w - t • u) := g.pos x _ (hw t)
  have hsymm : g.inner x w u = g.inner x u w := g.symm x w u
  have hexp : g.inner x (w - t • u) (w - t • u) =
      g.inner x w w - 2 * t * g.inner x u w + t ^ 2 * g.inner x u u := by
    simp only [map_sub, map_smul, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hsymm]
    ring
  have hkey : g.inner x u u * g.inner x (w - t • u) (w - t • u) =
      g.inner x u u * g.inner x w w - g.inner x u w ^ 2 := by
    rw [hexp, ht]
    field_simp
    ring
  rw [← hkey]
  exact mul_pos ha hy

section MetricNorm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem abs_inner_sub_inner_le_of_inner_ge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g)
    {y : M} {U W : TangentSpace I y} {c : ℝ}
    (hU : g.inner y U U = 1) (hW : g.inner y W W = 1) (hc : 1 - c ≤ g.inner y U W)
    (X : TangentSpace I y) :
    |g.inner y U X - g.inner y W X| ≤ Real.sqrt (2 * c) * Real.sqrt (g.inner y X X) := by
  have hnorm (Z : TangentSpace I y) : ‖Z‖ = Real.sqrt (g.inner y Z Z) := by
    rw [norm_eq_sqrt_real_inner, hEnorm.inner_eq]
  have hsq : ‖U - W‖ ^ 2 ≤ 2 * c := by
    rw [norm_sub_sq_real, hnorm, hnorm, hU, hW, Real.sqrt_one, hEnorm.inner_eq]
    linarith
  have hUW : ‖U - W‖ ≤ Real.sqrt (2 * c) := Real.le_sqrt_of_sq_le hsq
  have hdiff : g.inner y U X - g.inner y W X = inner ℝ (U - W) X := by
    rw [inner_sub_left, hEnorm.inner_eq, hEnorm.inner_eq]
  rw [hdiff, ← hnorm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hUW (norm_nonneg X))

end MetricNorm

end Geometry.Metric

end DifferentialGeometry
