import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Tactic

noncomputable section

namespace AffineIsometryEquiv

private theorem linear_eq_zero_of_uniform_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →ₗ[ℝ] F) (B : ℝ) (hB : ∀ x : E, ‖L x‖ ≤ B) : L = 0 := by
  ext x
  by_contra hx
  have hp : 0 < ‖L x‖ := norm_pos_iff.mpr hx
  obtain ⟨k, hk⟩ := exists_nat_gt (B / ‖L x‖)
  have h := hB ((k : ℝ) • x)
  rw [map_smul, norm_smul, Real.norm_natCast] at h
  exact (not_lt_of_ge h) ((div_lt_iff₀ hp).mp hk)

theorem eq_add_of_bounded_displacement {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : E ≃ᵃⁱ[ℝ] E) (B : ℝ)
    (hB : ∀ x : E, dist (u x) x ≤ B) : ∀ x : E, u x = x + u 0 := by
  let L : E →ₗ[ℝ] E :=
    u.linearIsometryEquiv.toLinearEquiv.toLinearMap - LinearMap.id
  have hL : L = 0 := linear_eq_zero_of_uniform_bound L (B + ‖u 0‖) (fun x => by
    have he : L x = (u x - x) - u 0 := by
      change u.linearIsometryEquiv x - x = _
      rw [show u x = u.linearIsometryEquiv x + u 0 from by
        simpa only [vadd_eq_add, add_zero] using u.map_vadd (0 : E) x]
      abel
    rw [he]
    exact (norm_sub_le _ _).trans
      (add_le_add (by simpa only [dist_eq_norm] using hB x) le_rfl))
  intro x
  have he : u.linearIsometryEquiv x = x := sub_eq_zero.mp (LinearMap.congr_fun hL x)
  rw [show u x = u.linearIsometryEquiv x + u 0 from by
    simpa only [vadd_eq_add, add_zero] using u.map_vadd (0 : E) x, he]

end AffineIsometryEquiv

namespace DifferentialGeometry.AffineCrystallographic

private theorem affine_eq_linear_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : E ≃ᵃⁱ[ℝ] E) (x : E) :
    u x = u.linearIsometryEquiv x + u 0 := by
  simpa only [vadd_eq_add, add_zero] using u.map_vadd (0 : E) x

theorem exists_common_fixed_point_of_finite_range {G E : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : G →* (E ≃ᵃⁱ[ℝ] E)) [Finite θ.range] :
    ∃ b : E, ∀ g : G, θ g b = b := by
  classical
  let : Fintype θ.range := Fintype.ofFinite _
  let N : ℝ := Fintype.card θ.range
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let S : E := ∑ h : θ.range, (h : E ≃ᵃⁱ[ℝ] E) 0
  refine ⟨N⁻¹ • S, fun g => ?_⟩
  let a : θ.range := ⟨θ g, ⟨g, rfl⟩⟩
  have hperm : (∑ h : θ.range, θ g ((h : E ≃ᵃⁱ[ℝ] E) 0)) = S := by
    change (∑ h : θ.range, ((a * h : θ.range) : E ≃ᵃⁱ[ℝ] E) 0) = S
    exact Equiv.sum_comp (Equiv.mulLeft a)
      (fun h : θ.range => (h : E ≃ᵃⁱ[ℝ] E) 0)
  have hsum : (θ g).linearIsometryEquiv S + N • θ g 0 = S := by
    calc
      _ = ∑ h : θ.range, θ g ((h : E ≃ᵃⁱ[ℝ] E) 0) := by
        change (θ g).linearIsometryEquiv
              (∑ h : θ.range, (h : E ≃ᵃⁱ[ℝ] E) 0) +
            (Fintype.card θ.range : ℝ) • θ g 0 =
          ∑ h : θ.range, θ g ((h : E ≃ᵃⁱ[ℝ] E) 0)
        rw [show (∑ h : θ.range, θ g ((h : E ≃ᵃⁱ[ℝ] E) 0)) =
            ∑ h : θ.range,
              ((θ g).linearIsometryEquiv ((h : E ≃ᵃⁱ[ℝ] E) 0) + θ g 0) from
          Finset.sum_congr rfl (fun h _ => affine_eq_linear_add (θ g) _)]
        simp only [map_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Nat.cast_smul_eq_nsmul]
      _ = S := hperm
  rw [affine_eq_linear_add, map_smul]
  calc
    N⁻¹ • (θ g).linearIsometryEquiv S + θ g 0 =
        N⁻¹ • ((θ g).linearIsometryEquiv S + N • θ g 0) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hN, one_smul]
    _ = N⁻¹ • S := by rw [hsum]

end DifferentialGeometry.AffineCrystallographic
