module

public import DifferentialGeometry.Geometry.Collapse.BoundaryEarlyStaged
public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterOver
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCollarScaleTolerances

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter

namespace DifferentialGeometry.Geometry.Collapse

def bdryRdRequest (c2 : ℝ) : BoundaryLateRequests :=
  { BoundaryLateRequests.trivial with
    rd := fun _ _ _ _ _ _ => 1 / (40000000 * (|c2| + 1))
    rd_pos := fun _ _ _ _ _ _ =>
      one_div_pos.2 (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (abs_nonneg c2) zero_lt_one)) }

def bdryRowRequests (Cρ : ℝ) : LocalChartFamilyCollarScaleToleranceBounds :=
  { LocalChartFamilyCollarScaleToleranceBounds.trivial with
    Λ := fun p => 1 / (2 * 10 ^ 6 * (|Cρ| + 1) * (|p.Δ| + 1))
    Λ_pos := fun p =>
      one_div_pos.2 (mul_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (abs_nonneg Cρ) zero_lt_one))
        (add_pos_of_nonneg_of_pos (abs_nonneg p.Δ) zero_lt_one)) }

namespace BoundaryRegisterOver

variable {Θ : BoundaryParameterThresholds} {E : BoundaryEarlyOver Θ} {V : ℝ}
  (R : BoundaryRegisterOver E V)

theorem rd_lt_ten_thousandth : R.rd < 1 / 10000 := by
  have h : boundaryPhysicalBound (10 ^ 6 * E.Δ) E.c₃ R.Hd E.ϑ ≤ 1 / 10 ^ 4 := by
    unfold boundaryPhysicalBound
    exact (min_le_right _ _).trans (min_le_left _ _)
  exact R.rd_phys.trans_le (h.trans (by norm_num : (1 : ℝ) / 10 ^ 4 ≤ 1 / 10000))

theorem rd_mul_lt : 20 * (E.c₃ + 1) * R.rd < 1 / 1000000 := by
  have hc : 0 < 20 * (E.c₃ + 1) :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos E.c₃_nonneg zero_lt_one)
  have h : boundaryPhysicalBound (10 ^ 6 * E.Δ) E.c₃ R.Hd E.ϑ ≤
      1 / 10 ^ 6 / (20 * (E.c₃ + 1)) := by
    unfold boundaryPhysicalBound
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have h2 := R.rd_phys.trans_le h
  rw [lt_div_iff₀ hc] at h2
  have e : (1 : ℝ) / 10 ^ 6 = 1 / 1000000 := by norm_num
  rw [e] at h2
  rw [mul_comm (20 * (E.c₃ + 1)) R.rd]
  exact h2

theorem rd_mul_lt_of_le {c2 : ℝ} (hc : c2 ≤ E.c₃) : 20 * (c2 + 1) * R.rd < 1 / 1000000 := by
  have hmono : 20 * (c2 + 1) * R.rd ≤ 20 * (E.c₃ + 1) * R.rd :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hc le_rfl) (by norm_num : (0 : ℝ) ≤ 20)) R.rd_pos.le
  exact lt_of_le_of_lt hmono R.rd_mul_lt

theorem rd_mul_lt_of_request {c2 : ℝ} {V' δ : ℝ}
    (h : R.rd ≤ (bdryRdRequest c2).rd V' δ R.Lmax R.βd R.εN R.Hd) :
    20 * (c2 + 1) * R.rd < 1 / 1000000 := by
  have h' : R.rd ≤ 1 / (40000000 * (|c2| + 1)) := h
  have hX : 0 < 40000000 * (|c2| + 1) :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (abs_nonneg c2) zero_lt_one)
  have h2 : R.rd * (40000000 * (|c2| + 1)) ≤ 1 := (le_div_iff₀ hX).mp h'
  have hmono : 20 * (c2 + 1) * R.rd ≤ 20 * (|c2| + 1) * R.rd :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (le_abs_self c2) le_rfl)
        (by norm_num : (0 : ℝ) ≤ 20)) R.rd_pos.le
  have hbound : 20 * (|c2| + 1) * R.rd ≤ 1 / 2000000 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2000000)]
    have h20 : 20 * (|c2| + 1) * R.rd * 2000000 = R.rd * (40000000 * (|c2| + 1)) := by ring
    rwa [h20]
  exact lt_of_le_of_lt hmono (hbound.trans_lt (by norm_num : (1 : ℝ) / 2000000 < 1 / 1000000))

end BoundaryRegisterOver

theorem hC_of_request {Cρ : ℝ} {P : LocalChartFamilyParameters}
    (hM : (bdryRowRequests Cρ).toStagedRequests.Meets P) : Cρ * P.Λ * P.Δ < 1 / 1000000 := by
  have h : P.Λ ≤ 1 / (2 * 10 ^ 6 * (|Cρ| + 1) * (|P.Δ| + 1)) := hM.Λ_le
  have hΔ : 0 < P.Δ := (by norm_num : (0 : ℝ) < 1000000).trans P.Δ_gt6
  have hΛ := P.Λ_pos
  have ha : 0 < |Cρ| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg Cρ) zero_lt_one
  rw [abs_of_pos hΔ] at h
  have hX : 0 < 2 * 10 ^ 6 * (|Cρ| + 1) * (P.Δ + 1) :=
    mul_pos (mul_pos (by norm_num) ha) (add_pos_of_nonneg_of_pos hΔ.le zero_lt_one)
  have h3 : (|Cρ| + 1) * P.Λ * (P.Δ + 1) ≤ 1 / (2 * 10 ^ 6) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2 * 10 ^ 6)]
    have h3' : P.Λ * (2 * 10 ^ 6 * (|Cρ| + 1) * (P.Δ + 1)) ≤ 1 := (le_div_iff₀ hX).mp h
    have h20 : (|Cρ| + 1) * P.Λ * (P.Δ + 1) * (2 * 10 ^ 6)
        = P.Λ * (2 * 10 ^ 6 * (|Cρ| + 1) * (P.Δ + 1)) := by ring
    rwa [h20]
  have h2 : (|Cρ| + 1) * P.Λ * P.Δ < (|Cρ| + 1) * P.Λ * (P.Δ + 1) :=
    mul_lt_mul_of_pos_left (lt_add_one P.Δ) (mul_pos ha hΛ)
  have h1 : Cρ * P.Λ * P.Δ ≤ (|Cρ| + 1) * P.Λ * P.Δ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        ((le_abs_self Cρ).trans (le_add_of_nonneg_right zero_le_one)) hΛ.le) hΔ.le
  exact h1.trans_lt (h2.trans_le (h3.trans_lt (by norm_num : (1 : ℝ) / (2 * 10 ^ 6) < 1 / 1000000)).le)

theorem hC_of_early_request {Θ : BoundaryParameterThresholds}
    (E : BoundaryEarlyOver Θ) {Cρ : ℝ} {P : LocalChartFamilyParameters}
    (hEP : E.toBoundaryEarlyParams = P.toBdryParams)
    (hM : (bdryRowRequests Cρ).toStagedRequests.Meets P) : Cρ * E.Λ * E.Δ < 1 / 1000000 := by
  have eΛ : E.Λ = P.Λ := congrArg (fun q : BoundaryEarlyParams => q.Λ) hEP
  have eΔ : E.Δ = P.Δ := congrArg (fun q : BoundaryEarlyParams => q.Δ) hEP
  rw [eΛ, eΔ]
  exact hC_of_request hM

theorem e_lt_milli_of_prefix {Θ : BoundaryParameterThresholds}
    (E : BoundaryEarlyOver Θ) {P : LocalChartFamilyParameters}
    (hEP : E.toBoundaryEarlyParams = P.toBdryParams) : E.e < 1 / 1000 := by
  have ee : E.e = P.e := congrArg (fun q : BoundaryEarlyParams => q.e) hEP
  rw [ee]
  exact P.e_lt3

namespace BoundaryEarlyOver

variable {Θ : BoundaryParameterThresholds} (E : BoundaryEarlyOver Θ)

theorem beta_two_lt_one_and_gamma_bounds : E.β 2 < 1 ∧ 0 ≤ E.γ ∧ E.γ ≤ 3 / 4 := by
  refine ⟨?_, E.γ_pos.le, ?_⟩
  · rw [E.β_two]
    exact E.β₂_lt.trans (by norm_num : (1 : ℝ) / 100 < 1)
  · exact E.γ_lt.le.trans (by norm_num : (1 : ℝ) / 10 ≤ 3 / 4)

theorem edgeParent_numerics :
    0 ≤ E.ε ∧ E.ε < 1 ∧ 0 < E.γc ∧ E.γc ≤ 1 / 100 ∧ E.βc ≤ 1 / 100000 := by
  exact ⟨E.ε_pos.le, E.ε_lt.trans (by norm_num : (1 : ℝ) / 100 < 1), E.γc_pos, E.γc_lt.le,
    ((E.βc_lt.trans (div_lt_div_of_pos_right E.γc_lt (by norm_num : (0 : ℝ) < 1000))).trans_le
      (by norm_num : (1 / 100 : ℝ) / 1000 ≤ 1 / 100000)).le⟩

theorem εr_lt_half : E.εr < 1 / 2 := by
  have h := Θ.epsilonRUpperBound_lt E.toBdryParamsZero
  unfold BoundaryEarlyOver.εr
  exact h.trans (by norm_num : (1 : ℝ) / 4 < 1 / 2)

end BoundaryEarlyOver

end DifferentialGeometry.Geometry.Collapse
