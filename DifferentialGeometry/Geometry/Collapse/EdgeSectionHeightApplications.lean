import Mathlib.Topology.Instances.NNReal.Lemmas
import DifferentialGeometry.Geometry.Collapse.EdgeSectionHeight
import DifferentialGeometry.Geometry.Metric.Approximation.EndpointModel

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped NNReal

namespace DifferentialGeometry.Geometry.Collapse

def halfPlaneChart (x : WithLp 2 (ℝ × ℝ≥0)) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (x.fst, (x.snd : ℝ))

theorem dist_halfPlaneChart (x y : WithLp 2 (ℝ × ℝ≥0)) :
    dist (halfPlaneChart x) (halfPlaneChart y) = dist x y := by
  rw [dist_withLp_two_prod, dist_withLp_two_prod]
  simp only [halfPlaneChart, WithLp.toLp_fst, WithLp.toLp_snd]
  rfl

theorem halfPlane_exists_edgeSectionHeight_approximate_isometry {Δ τ : ℝ} (hΔ : 1 ≤ Δ) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 1000) :
    ∃ e : ℝ≥0 → ℝ, e 0 = 0 ∧
      (∀ w ∈ closedBall (0 : ℝ≥0) (10 * Δ), ∀ w' ∈ closedBall (0 : ℝ≥0) (10 * Δ),
        |dist (e w) (e w') - dist w w'| ≤ 20 * τ * Δ) ∧
      ∀ s ∈ Icc (0 : ℝ) (10 * Δ), ∃ w ∈ closedBall (0 : ℝ≥0) (10 * Δ),
        |e w - s| ≤ 20 * τ * Δ := by
  have hΔ0 : 0 < Δ := by linarith
  set N := WithLp 2 (ℝ × ℝ≥0)
  set q : N := WithLp.toLp 2 ((0 : ℝ), (0 : ℝ≥0))
  have hQq : halfPlaneChart q = 0 := by
    simp only [halfPlaneChart, q, WithLp.toLp_fst, WithLp.toLp_snd, NNReal.coe_zero]
    rfl
  obtain ⟨e, he0, -, hdis, hden, -⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_endpoint_model_of_metric_approximation
      (M := fun _ : ℕ => N)
      (fun _ => id) q
      (fun R ε hε => Eventually.of_forall fun _ x _ y _ => by simpa using hε)
      (fun R ε hε => Eventually.of_forall fun _ y hy =>
        ⟨y, ball_subset_ball (by linarith) hy, by simpa using hε⟩)
      (IsometryEquiv.refl N) rfl hΔ hτ hτ1 (fun _ => halfPlaneChart) (fun _ => hQq)
      (fun _ x _ y _ => by
        rw [dist_halfPlaneChart, sub_self, abs_zero]
        positivity)
      (fun _ x _ => by
        simp only [halfPlaneChart, WithLp.toLp_snd]
        exact x.snd.2)
      (fun _ z hz1 hz2 => by
        refine ⟨WithLp.toLp 2 (z.fst, ⟨z.snd, hz2.1⟩), ?_, ?_⟩
        · change dist _ q < 200 * Δ
          rw [← dist_halfPlaneChart, hQq,
            dist_withLp_two_prod]
          simp only [halfPlaneChart, WithLp.toLp_fst, WithLp.toLp_snd]
          change Real.sqrt (dist z.fst (0 : ℝ) ^ 2 + dist z.snd (0 : ℝ) ^ 2) < 200 * Δ
          rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, sq_abs, sq_abs,
            Real.sqrt_lt' (by positivity)]
          have h1 := abs_le.mp hz1
          nlinarith [hz2.1, hz2.2]
        · have hz : halfPlaneChart (WithLp.toLp 2 (z.fst, ⟨z.snd, hz2.1⟩)) = z := rfl
          rw [hz, dist_self]
          positivity)
      (Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun _ x _ => by
        change dist (x : N).fst (x : N).fst < ε
        rw [dist_self]
        exact hε)
  exact ⟨e, he0, hdis, hden⟩

end DifferentialGeometry.Geometry.Collapse
