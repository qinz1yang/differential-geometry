import DifferentialGeometry.Geometry.Comparison.FiniteMetric.MinimizingDirections
import DifferentialGeometry.Geometry.Geodesic.FiniteMetric.Homogeneity

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

theorem expMap_injective_on_ray {r : ℕ∞} (hr : 1 ≤ r)
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    {x : N} {u u' : TangentSpace I x} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s ∈ Icc 0 δ, G.expMap (⟨x, s • u⟩ : TangentBundle I N) =
      G.expMap (⟨x, s • u'⟩ : TangentBundle I N)) :
    u = u' := by
  obtain ⟨a, rfl⟩ : ∃ a : E, a = u := ⟨u, rfl⟩
  obtain ⟨a', rfl⟩ : ∃ a' : E, a' = u' := ⟨u', rfl⟩
  by_contra hne
  have hd : 0 < ‖a - a'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set ε := ‖a - a'‖ / 4 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨W, hW, δ₁, hδ₁, hexp₁⟩ :=
    ContMDiffRiemannianMetric.exists_nhds_chart_geodesicFlow_expansion G hr
      (⟨x, a⟩ : TangentBundle I N) hε0
  obtain ⟨W', hW', δ₂, hδ₂, hexp₂⟩ :=
    ContMDiffRiemannianMetric.exists_nhds_chart_geodesicFlow_expansion G hr
      (⟨x, a'⟩ : TangentBundle I N) hε0
  set s := min δ (min δ₁ δ₂) with hs
  have hs0 : 0 < s := lt_min hδ (lt_min hδ₁ hδ₂)
  have hs1 : s ∈ Icc (0 : ℝ) δ₁ := ⟨hs0.le, (min_le_right _ _).trans (min_le_left _ _)⟩
  have hs2 : s ∈ Icc (0 : ℝ) δ₂ := ⟨hs0.le, (min_le_right _ _).trans (min_le_right _ _)⟩
  have hsδ : s ∈ Icc (0 : ℝ) δ := ⟨hs0.le, min_le_left _ _⟩
  obtain ⟨hdom₁, -, hb₁⟩ := hexp₁ _ (mem_of_mem_nhds hW) s hs1
  obtain ⟨hdom₂, -, hb₂⟩ := hexp₂ _ (mem_of_mem_nhds hW') s hs2
  have hr₁ : (trivializationAt E (TangentSpace I) x (⟨x, a⟩ : TangentBundle I N)).2 = a :=
    ContMDiffRiemannianMetric.trivializationAt_mk_self_snd x a
  have hr₂ : (trivializationAt E (TangentSpace I) x (⟨x, a'⟩ : TangentBundle I N)).2 = a' :=
    ContMDiffRiemannianMetric.trivializationAt_mk_self_snd x a'
  have he₁ := (G.expMap_smul_eq_proj_geodesicFlow hr x a s hdom₁).symm
  have he₂ := (G.expMap_smul_eq_proj_geodesicFlow hr x a' s hdom₂).symm
  change ‖extChartAt I x (G.geodesicFlow (⟨x, a⟩ : TangentBundle I N) s).proj - extChartAt I x x -
    s • (trivializationAt E (TangentSpace I) x (⟨x, a⟩ : TangentBundle I N)).2‖ ≤ ε * s at hb₁
  change ‖extChartAt I x (G.geodesicFlow (⟨x, a'⟩ : TangentBundle I N) s).proj - extChartAt I x x -
    s • (trivializationAt E (TangentSpace I) x (⟨x, a'⟩ : TangentBundle I N)).2‖ ≤ ε * s at hb₂
  rw [hr₁, he₁, h s hsδ] at hb₁
  rw [hr₂, he₂] at hb₂
  set A := extChartAt I x (G.expMap (⟨x, s • a'⟩ : TangentBundle I N)) with hA
  have hkey : ‖s • a - s • a'‖ ≤ ε * s + ε * s := by
    have heq : s • a - s • a' = (A - extChartAt I x x - s • a') - (A - extChartAt I x x - s • a) := by
      abel
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add hb₂ hb₁)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs0] at hkey
  nlinarith

end DifferentialGeometry.Geometry.Riemannian.Exponential
