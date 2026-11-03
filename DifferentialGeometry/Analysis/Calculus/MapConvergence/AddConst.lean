module

public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace DifferentialGeometry
namespace CheegerGromovCompactness

theorem MapCPConvergenceOn.add_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} {p : ℕ} {Φ : ℕ → E → F}
    {Φinf : E → F} (h : MapCPConvergenceOn K p Φ Φinf) (hΦ : ∀ j, ContDiff ℝ (p : ℕ∞) (Φ j))
    (hΦinf : ContDiff ℝ (p : ℕ∞) Φinf) {c : ℕ → F} (hc : Tendsto c atTop (𝓝 0)) :
    MapCPConvergenceOn K p (fun j y => Φ j y + c j) Φinf := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨k1, hk1⟩ := eventually_atTop.mp (hc.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  refine ⟨max k0 k1, fun k hk r hr x hx => ?_⟩
  have h0 := hk0 k (le_of_max_le_left hk) r hr x hx
  have hck : ‖c k‖ < ε / 2 := by simpa using hk1 k (le_of_max_le_right hk)
  have hfun : (fun y => Φ k y + c k - Φinf y) =
      (fun y => Φ k y - Φinf y) + fun _ => c k := by
    funext y
    simp only [Pi.add_apply]
    abel
  unfold mapDerivNorm at h0 ⊢
  rw [hfun]
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · rw [norm_iteratedFDeriv_zero] at h0 ⊢
    calc ‖Φ k x - Φinf x + c k‖ ≤ ‖Φ k x - Φinf x‖ + ‖c k‖ := norm_add_le _ _
      _ ≤ ε := by linarith
  · have hdiff : ContDiffAt ℝ r (fun y => Φ k y - Φinf y) x :=
      (((hΦ k).sub hΦinf).of_le (by exact_mod_cast hr)).contDiffAt
    rw [iteratedFDeriv_add_apply hdiff contDiffAt_const, iteratedFDeriv_const_of_ne hr0.ne',
      Pi.zero_apply, add_zero]
    linarith

end CheegerGromovCompactness
end DifferentialGeometry
