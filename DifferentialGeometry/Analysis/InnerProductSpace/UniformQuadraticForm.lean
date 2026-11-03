module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry
namespace Analysis

variable {X V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem exists_uniform_quadratic_form_bounds_of_compact
    {K : Set X} (hK : IsCompact K)
    {Q : X → V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hQ : ContinuousOn (fun p : X × V => Q p.1 p.2 p.2)
      (K ×ˢ (Set.univ : Set V)))
    (hpos : ∀ x ∈ K, ∀ ξ : V, ξ ≠ 0 → 0 < Q x ξ ξ) :
    ∃ lam C : ℝ, 0 < lam ∧ 0 ≤ C ∧
      ∀ x ∈ K, ∀ ξ : V,
        lam * ‖ξ‖ ^ 2 ≤ Q x ξ ξ ∧ Q x ξ ξ ≤ C * ‖ξ‖ ^ 2 := by
  classical
  have hquad_smul : ∀ (x : X) (c : ℝ) (ξ : V),
      Q x (c • ξ) (c • ξ) = c ^ 2 * Q x ξ ξ := by
    intro x c ξ
    have h₁ : (Q x) (c • ξ) = c • (Q x) ξ := map_smul (Q x) c ξ
    rw [h₁, LinearMap.smul_apply, map_smul, smul_eq_mul]
    ring
  by_cases hKne : K.Nonempty
  · let S : Set V := Metric.sphere (0 : V) 1
    have hS : IsCompact S := isCompact_sphere _ _
    by_cases hSne : S.Nonempty
    · have hKprod : IsCompact (K ×ˢ S) := hK.prod hS
      have hne : (K ×ˢ S).Nonempty := hKne.prod hSne
      have hcont : ContinuousOn (fun p : X × V => Q p.1 p.2 p.2) (K ×ˢ S) :=
        hQ.mono (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
      obtain ⟨pmin, hpmin, hmin⟩ := hKprod.exists_isMinOn hne hcont
      obtain ⟨pmax, hpmax, hmax⟩ := hKprod.exists_isMaxOn hne hcont
      have hpmin_ne : pmin.2 ≠ 0 := by
        intro hzero
        have hmem := hpmin.2
        change pmin.2 ∈ Metric.sphere (0 : V) 1 at hmem
        rw [Metric.mem_sphere, dist_zero_right, hzero] at hmem
        norm_num at hmem
      have hpmax_ne : pmax.2 ≠ 0 := by
        intro hzero
        have hmem := hpmax.2
        change pmax.2 ∈ Metric.sphere (0 : V) 1 at hmem
        rw [Metric.mem_sphere, dist_zero_right, hzero] at hmem
        norm_num at hmem
      have hminpos : 0 < Q pmin.1 pmin.2 pmin.2 :=
        hpos pmin.1 hpmin.1 pmin.2 hpmin_ne
      have hmaxnonneg : 0 ≤ Q pmax.1 pmax.2 pmax.2 :=
        le_of_lt (hpos pmax.1 hpmax.1 pmax.2 hpmax_ne)
      refine ⟨Q pmin.1 pmin.2 pmin.2, Q pmax.1 pmax.2 pmax.2,
        hminpos, hmaxnonneg, ?_⟩
      intro x hx ξ
      constructor
      · by_cases hξ : ξ = 0
        · subst ξ
          simp
        · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
          let η : V := ‖ξ‖⁻¹ • ξ
          have hη : η ∈ S := by
            change η ∈ Metric.sphere (0 : V) 1
            rw [Metric.mem_sphere, dist_zero_right]
            dsimp only [η]
            rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hξpos]
            field_simp
          have hle : Q pmin.1 pmin.2 pmin.2 ≤ Q x η η :=
            (isMinOn_iff.mp hmin) (x, η) ⟨hx, hη⟩
          have hscale : Q x ξ ξ = ‖ξ‖ ^ 2 * Q x η η := by
            have h := hquad_smul x ‖ξ‖ η
            dsimp only [η] at h ⊢
            rw [smul_smul, mul_inv_cancel₀ hξpos.ne', one_smul] at h
            exact h
          calc
            Q pmin.1 pmin.2 pmin.2 * ‖ξ‖ ^ 2
                ≤ Q x η η * ‖ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hle (sq_nonneg _)
            _ = Q x ξ ξ := by rw [hscale]; ring
      · by_cases hξ : ξ = 0
        · subst ξ
          simp
        · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
          let η : V := ‖ξ‖⁻¹ • ξ
          have hη : η ∈ S := by
            change η ∈ Metric.sphere (0 : V) 1
            rw [Metric.mem_sphere, dist_zero_right]
            dsimp only [η]
            rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hξpos]
            field_simp
          have hle : Q x η η ≤ Q pmax.1 pmax.2 pmax.2 :=
            (isMaxOn_iff.mp hmax) (x, η) ⟨hx, hη⟩
          have hscale : Q x ξ ξ = ‖ξ‖ ^ 2 * Q x η η := by
            have h := hquad_smul x ‖ξ‖ η
            dsimp only [η] at h ⊢
            rw [smul_smul, mul_inv_cancel₀ hξpos.ne', one_smul] at h
            exact h
          calc
            Q x ξ ξ = ‖ξ‖ ^ 2 * Q x η η := hscale
            _ ≤ ‖ξ‖ ^ 2 * Q pmax.1 pmax.2 pmax.2 :=
              mul_le_mul_of_nonneg_left hle (sq_nonneg _)
            _ = Q pmax.1 pmax.2 pmax.2 * ‖ξ‖ ^ 2 := by ring
    · refine ⟨1, 0, one_pos, le_rfl, ?_⟩
      intro x hx ξ
      have hξ : ξ = 0 := by
        by_contra hne
        have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hne
        have hmem : (‖ξ‖⁻¹ • ξ) ∈ S := by
          change (‖ξ‖⁻¹ • ξ) ∈ Metric.sphere (0 : V) 1
          rw [Metric.mem_sphere, dist_zero_right]
          rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hξpos]
          field_simp
        exact hSne ⟨_, hmem⟩
      subst ξ
      simp
  · refine ⟨1, 0, one_pos, le_rfl, ?_⟩
    intro x hx
    exact absurd ⟨x, hx⟩ hKne

end Analysis
end DifferentialGeometry

end
