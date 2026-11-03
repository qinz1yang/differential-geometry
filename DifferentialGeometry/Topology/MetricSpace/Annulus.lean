module

public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Topology

theorem isConnected_annulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrank : 1 < Module.rank ℝ E) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsConnected {p : E | a < ‖p‖ ∧ ‖p‖ < b} := by
  have hS := isConnected_sphere hrank (0 : E) zero_le_one
  have hI : IsConnected (Ioo a b) := isConnected_Ioo hab
  have himg : {p : E | a < ‖p‖ ∧ ‖p‖ < b} =
      (fun q : E × ℝ => q.2 • q.1) '' (sphere 0 1 ×ˢ Ioo a b) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      have hp : ‖p‖ ≠ 0 := by linarith
      refine ⟨(‖p‖⁻¹ • p, ‖p‖), ⟨?_, h1, h2⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp]
      · simp only
        rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
    · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      simp only [mem_ofPred_eq, norm_smul, hu, mul_one, Real.norm_eq_abs,
        abs_of_pos (ha.trans hs.1)]
      exact hs
  rw [himg]
  exact (hS.prod hI).image _ (by fun_prop)

end DifferentialGeometry.Topology
