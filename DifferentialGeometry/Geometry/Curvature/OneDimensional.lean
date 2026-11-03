module

public import DifferentialGeometry.Geometry.Curve.Frenet

@[expose] public section

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry

private theorem eq_zero_of_inner_eq_zero_of_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {p : M} (hE : Module.finrank ℝ (TangentSpace I p) = 1)
    (g : SmoothRiemannianMetric I M) {v w : TangentSpace I p}
    (hvw : g.inner p v w = 0) (hw : w ≠ 0) : v = 0 := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) w hw).mp hE v
  have h1 : g.inner p v w = c * g.inner p w w := by
    rw [← hc, ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul]
  have hpos : 0 < g.inner p w w := g.pos p w hw
  have h2 : c = 0 := by
    have h3 : c * g.inner p w w = 0 := by rw [← h1, hvw]
    exact (mul_eq_zero.mp h3).resolve_right (ne_of_gt hpos)
  rw [← hc, h2, zero_smul]

theorem curvatureVector_eq_zero_of_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless]
    (hE : Module.finrank ℝ E = 1) (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hi : ∀ x : ℝ, mfderiv 𝓘(ℝ, ℝ) I γ x (1 : ℝ) ≠ 0) (x : ℝ) :
    Curve.curvatureVector g γ x = 0 := by
  refine eq_zero_of_inner_eq_zero_of_finrank_eq_one (I := I) ?_ g
    (Curve.inner_curvatureVector_unitTangent (g := g) hγ hi x).2.1 ?_
  · exact hE
  · intro h0
    have h1 := (Curve.inner_curvatureVector_unitTangent (g := g) hγ hi x).1
    rw [h0] at h1
    simp at h1

end DifferentialGeometry.Geometry.Curvature
