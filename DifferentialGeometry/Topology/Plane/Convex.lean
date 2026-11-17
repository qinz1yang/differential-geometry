module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set

namespace DifferentialGeometry.Topology

theorem isPathConnected_diff_singleton {K : Set ℂ} (hK : Convex ℝ K) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : Metric.sphere c r ⊆ K) : IsPathConnected (K \ {c}) := by
  have hSP : IsPathConnected (Metric.sphere c r) :=
    isPathConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) c hr.le
  have hSK : Metric.sphere c r ⊆ K \ {c} := fun z hz => ⟨hS hz, fun h => by
    rw [Set.mem_singleton_iff] at h
    rw [h, Metric.mem_sphere, dist_self] at hz
    exact hr.ne' hz.symm⟩
  obtain ⟨b, hb⟩ := hSP.nonempty
  refine ⟨b, hSK hb, fun y hy => ?_⟩
  have hyc : y - c ≠ 0 := sub_ne_zero.2 hy.2
  have hn : 0 < ‖y - c‖ := norm_pos_iff.2 hyc
  set p : ℂ := c + ((r / ‖y - c‖ : ℝ) : ℂ) * (y - c) with hp_def
  have hp : p ∈ Metric.sphere c r := by
    rw [Metric.mem_sphere, dist_eq_norm, hp_def, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr.le hn.le), div_mul_cancel₀ _ hn.ne']
  refine ((hSP.joinedIn b hb p hp).mono hSK).trans ⟨Path.segment p y, fun t => ?_⟩
  have ht : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := t.2
  change AffineMap.lineMap p y (t : ℝ) ∈ K \ {c}
  refine ⟨hK.lineMap_mem (hS hp) hy.1 ht, fun h => ?_⟩
  rw [Set.mem_singleton_iff, AffineMap.lineMap_apply_module'] at h
  have hl : 0 < (1 - (t : ℝ)) * (r / ‖y - c‖) + t := by
    have hq : 0 < r / ‖y - c‖ := div_pos hr hn
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hq.le]
  have h2 : ((((1 - (t : ℝ)) * (r / ‖y - c‖) + t : ℝ) : ℂ)) * (y - c) = 0 := by
    rw [← sub_eq_zero.2 h, hp_def]
    simp only [Complex.real_smul]
    push_cast
    ring
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hl.ne' (Complex.ofReal_eq_zero.1 h3)
  · exact hyc h3

end DifferentialGeometry.Topology
