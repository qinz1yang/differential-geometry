module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.Complex

theorem not_isBounded_ray {u : ℂ} (hu : u ≠ 0) :
    ¬ Bornology.IsBounded ((fun t : ℝ => (t : ℂ) * u) '' Set.Ici 1) := by
  rw [isBounded_iff_forall_norm_le]
  rintro ⟨C, hC⟩
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  set t : ℝ := max 1 ((|C| + 1) / ‖u‖)
  have ht := hC ((t : ℂ) * u) ⟨t, Set.mem_Ici.2 (le_max_left _ _), rfl⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at ht
  have h1 : (|C| + 1) / ‖u‖ ≤ t := le_max_right _ _
  rw [div_le_iff₀ hn] at h1
  linarith [le_abs_self C]

theorem isPreconnected_ray (u : ℂ) :
    IsPreconnected ((fun t : ℝ => (t : ℂ) * u) '' Set.Ici 1) :=
  isPreconnected_Ici.image _ (by fun_prop)

theorem norm_mem_ray_ge {u v : ℂ}
    (hv : v ∈ (fun t : ℝ => (t : ℂ) * u) '' Set.Ici 1) : ‖u‖ ≤ ‖v‖ := by
  obtain ⟨t, ht, rfl⟩ := hv
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [Set.mem_Ici.1 ht])]
  nlinarith [norm_nonneg u, Set.mem_Ici.1 ht]

end DifferentialGeometry.Analysis.Complex
