module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

open Set Metric
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_uniform_normSq_le_inner_of_isCompact {K V : Type*}
    [TopologicalSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    {s : Set K} (hs : IsCompact s) (g : K → V →L[ℝ] V →L[ℝ] ℝ)
    (hcont : ContinuousOn (fun p : K × V => g p.1 p.2 p.2) (s ×ˢ Set.univ))
    (hpos : ∀ b ∈ s, ∀ v : V, v ≠ 0 → 0 < g b v v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ s, ∀ v : V, ‖v‖ ^ 2 ≤ C * g b v v := by
  classical
  have : ProperSpace V := FiniteDimensional.proper_real V
  set Q : K × V → ℝ := fun p => g p.1 p.2 p.2 with hQ_def
  have hQcont : ContinuousOn Q (s ×ˢ sphere (0 : V) 1) :=
    hcont.mono fun p hp => ⟨hp.1, mem_univ _⟩
  have hnormalized {v : V} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hvpos]
    field_simp
  by_cases hne : (s ×ˢ sphere (0 : V) 1).Nonempty
  · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
      (hs.prod (isCompact_sphere (0 : V) 1)).exists_isMinOn hne hQcont
    have hp₀_ne : p₀.2 ≠ 0 := by
      intro h
      have hnorm : ‖p₀.2‖ = 1 := by
        simpa [mem_sphere, dist_zero_right] using hp₀_mem.2
      rw [h, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hp₀_pos : 0 < Q p₀ := hpos p₀.1 hp₀_mem.1 p₀.2 hp₀_ne
    refine ⟨(Q p₀)⁻¹, le_of_lt (inv_pos.mpr hp₀_pos), ?_⟩
    intro b hb v
    by_cases hv : v = 0
    · subst hv
      simp [Q]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v' : V := ‖v‖⁻¹ • v
      have hv'_norm : ‖v'‖ = 1 := hnormalized hv
      have hv'_mem : v' ∈ sphere (0 : V) 1 := by
        rw [mem_sphere, dist_zero_right]
        exact hv'_norm
      have hmin : Q p₀ ≤ Q (b, v') := hp₀_min ⟨hb, hv'_mem⟩
      have hQ' : Q (b, v') = (‖v‖⁻¹ * ‖v‖⁻¹) * Q (b, v) := by
        simp [Q, v', map_smul, mul_assoc]
      have hle : Q p₀ ≤ (‖v‖⁻¹ * ‖v‖⁻¹) * Q (b, v) := by
        rwa [hQ'] at hmin
      have hsqpos : 0 < ‖v‖ ^ 2 := by positivity
      have hmul : Q p₀ * ‖v‖ ^ 2 ≤ Q (b, v) := by
        have h := mul_le_mul_of_nonneg_right hle (le_of_lt hsqpos)
        have hscaled :
            ((‖v‖⁻¹ * ‖v‖⁻¹) * Q (b, v)) * ‖v‖ ^ 2 = Q (b, v) := by
          rw [show ‖v‖ ^ 2 = ‖v‖ * ‖v‖ from by ring]
          field_simp [ne_of_gt hvpos]
        rwa [hscaled] at h
      calc
        ‖v‖ ^ 2 = (Q p₀ * ‖v‖ ^ 2) / Q p₀ := by
          field_simp [ne_of_gt hp₀_pos]
        _ ≤ Q (b, v) / Q p₀ := (div_le_div_iff_of_pos_right hp₀_pos).mpr hmul
        _ = (Q p₀)⁻¹ * Q (b, v) := by rw [div_eq_inv_mul]
  · refine ⟨1, zero_le_one, ?_⟩
    intro b hb v
    have hv0 : v = 0 := by
      by_contra hv
      have hv'_norm : ‖‖v‖⁻¹ • v‖ = 1 := hnormalized hv
      exact hne ⟨(b, ‖v‖⁻¹ • v), ⟨hb, by
        rw [mem_sphere, dist_zero_right]
        exact hv'_norm⟩⟩
    subst hv0
    simp

end DifferentialGeometry.Topology
