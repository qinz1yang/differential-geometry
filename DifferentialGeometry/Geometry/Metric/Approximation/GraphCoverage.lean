module

public import DifferentialGeometry.Analysis.Calculus.GraphCoverage

@[expose] public section

set_option autoImplicit false
open Set Metric

namespace DifferentialGeometry.MetricGeometry

variable {M E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem hausdorffDist_coordinate_graph_coverage_le (F : M → H) (η : M → E) (D : Set M)
    (Φ : E → H) (P : H →L[ℝ] E) (hP : ∀ z, ‖P z‖ ≤ ‖z‖) (hgraph : ∀ u, P (Φ u) = u)
    (X : Set H) (x : H) (hx : x ∈ X) {R B e : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hreg : ∀ u ∈ closedBall (P x) R, ContDiffAt ℝ 2 Φ u)
    (hsecond : ∀ u ∈ closedBall (P x) R, ‖iteratedFDeriv ℝ 2 Φ u‖ ≤ B)
    (hlocal : ∀ y ∈ X ∩ closedBall x R, ∃ q ∈ D, F q = y ∧ P y = η q)
    (happrox : ∀ q ∈ D, dist (F q) (Φ (η q)) ≤ e)
    (hcover : ∀ u ∈ closedBall (P x) R, ∃ q ∈ D, η q = u ∧ F q ∈ X) :
    hausdorffDist (X ∩ closedBall x R)
      ((fun v => x + fderiv ℝ Φ (P x) v) '' (univ : Set E) ∩ closedBall x R) ≤
        3 * (2 * e + B * R ^ 2 / 2) := by
  refine hausdorffDist_graph_tangent_closedBall_le Φ P hP hgraph X x hx hR hB he hreg hsecond
    ?_ ?_
  · intro y hy
    obtain ⟨q, hq, rfl, hPq⟩ := hlocal y hy
    rw [hPq]
    exact happrox q hq
  · intro u hu
    obtain ⟨q, hq, rfl, hX⟩ := hcover u hu
    exact ⟨F q, hX, happrox q hq⟩

end DifferentialGeometry.MetricGeometry
