import DifferentialGeometry.Geometry.Collapse.BoundaryEarlyWithChoiceBSTD2

set_option autoImplicit false

noncomputable section

open Set Function Filter

namespace DifferentialGeometry.Geometry.Collapse

def bdryRdRequest_RNUM (c2 : ℝ) : BoundaryLateRequests_BSTD1 :=
  { BoundaryLateRequests_BSTD1.trivial with
    rd := fun _ _ _ _ _ _ => 1 / (40000000 * (|c2| + 1))
    rd_pos := fun _ _ _ _ _ _ =>
      one_div_pos.2 (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (abs_nonneg c2) zero_lt_one)) }

def bdryRowRequests_RNUM (Cρ : ℝ) : C14StagedRequestsSTG :=
  { C14StagedRequestsSTG.trivial with
    Λ := fun p => 1 / (2 * 10 ^ 6 * (|Cρ| + 1) * (|p.Δ| + 1))
    Λ_pos := fun p =>
      one_div_pos.2 (mul_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (abs_nonneg Cρ) zero_lt_one))
        (add_pos_of_nonneg_of_pos (abs_nonneg p.Δ) zero_lt_one)) }

namespace BoundaryRegisterOver_BSTD1

variable {Θ : BoundaryProducerThresholds_BSTD1} {E : BoundaryEarlyOver_BSTD1 Θ} {V : ℝ}
  (R : BoundaryRegisterOver_BSTD1 E V)

theorem rd_lt_ten_thousandth_RNUM : R.rd < 1 / 10000 := by
  have h : boundaryPhysicalBound (10 ^ 6 * E.Δ) E.c₃ R.Hd E.ϑ ≤ 1 / 10 ^ 4 := by
    unfold boundaryPhysicalBound
    exact (min_le_right _ _).trans (min_le_left _ _)
  exact R.rd_phys.trans_le (h.trans (by norm_num : (1 : ℝ) / 10 ^ 4 ≤ 1 / 10000))

theorem rd_mul_lt_RNUM : 20 * (E.c₃ + 1) * R.rd < 1 / 1000000 := by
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

theorem rd_mul_lt_of_le_RNUM {c2 : ℝ} (hc : c2 ≤ E.c₃) : 20 * (c2 + 1) * R.rd < 1 / 1000000 := by
  have hmono : 20 * (c2 + 1) * R.rd ≤ 20 * (E.c₃ + 1) * R.rd :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hc le_rfl) (by norm_num : (0 : ℝ) ≤ 20)) R.rd_pos.le
  exact lt_of_le_of_lt hmono R.rd_mul_lt_RNUM

theorem rd_mul_lt_of_request_RNUM {c2 : ℝ} {V' δ : ℝ}
    (h : R.rd ≤ (bdryRdRequest_RNUM c2).rd V' δ R.Lmax R.βd R.εN R.Hd) :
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

end BoundaryRegisterOver_BSTD1

theorem hC_of_request_RNUM {Cρ : ℝ} {P : C14PreFinal}
    (hM : (bdryRowRequests_RNUM Cρ).toC14.Meets P) : Cρ * P.Λ * P.Δ < 1 / 1000000 := by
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

theorem hC_of_early_request_RNUM {Θ : BoundaryProducerThresholds_BSTD1}
    (E : BoundaryEarlyOver_BSTD1 Θ) {Cρ : ℝ} {P : C14PreFinal}
    (hEP : E.toBoundaryEarlyParams_BSTD1 = P.toBdryParams_BSTD1)
    (hM : (bdryRowRequests_RNUM Cρ).toC14.Meets P) : Cρ * E.Λ * E.Δ < 1 / 1000000 := by
  have eΛ : E.Λ = P.Λ := congrArg (fun q : BoundaryEarlyParams_BSTD1 => q.Λ) hEP
  have eΔ : E.Δ = P.Δ := congrArg (fun q : BoundaryEarlyParams_BSTD1 => q.Δ) hEP
  rw [eΛ, eΔ]
  exact hC_of_request_RNUM hM

theorem e_lt_milli_of_prefix_RNUM {Θ : BoundaryProducerThresholds_BSTD1}
    (E : BoundaryEarlyOver_BSTD1 Θ) {P : C14PreFinal}
    (hEP : E.toBoundaryEarlyParams_BSTD1 = P.toBdryParams_BSTD1) : E.e < 1 / 1000 := by
  have ee : E.e = P.e := congrArg (fun q : BoundaryEarlyParams_BSTD1 => q.e) hEP
  rw [ee]
  exact P.e_lt3

theorem exists_boundaryEarlyWithChoice_rows_RNUM (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) {Ch : Type}
    (egOf : Ch → Fin 3 → ℝ) (c : Ch) (χ : BoundaryChainThresholds_BSTD2) (heg : χ.eg = egOf c)
    {θ νBA : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1 / 100) (hθχ : θ ≤ χ.ϑ₀) (hν : 0 < νBA)
    (hν1 : νBA < 1 / 1000000) (hν3 : 3 * νBA ≤ threeSplittingExclusionThreshold.{0, 0})
    (Cρ : ℝ) :
    ∃ EW : BoundaryEarlyWithChoice_BSTD2 K hK A hA egOf, EW.choice = c ∧ EW.χ = χ ∧ EW.θ = θ ∧
      EW.νBA = νBA ∧ EW.early.e < 1 / 1000 ∧ Cρ * EW.early.Λ * EW.early.Δ < 1 / 1000000 := by
  refine (exists_boundaryEarlyWithChoice_of_BSTD2 K hK A hA egOf c χ heg hθ hθ1 hθχ
    hν hν1 hν3 (bdryRowRequests_RNUM Cρ)).imp ?_
  intro EW hEW
  rcases hEW with ⟨hc, hχ, hθ', hν', P, hM, hEP⟩
  refine ⟨hc, hχ, hθ', hν', ?_, ?_⟩
  · exact e_lt_milli_of_prefix_RNUM EW.early.toBoundaryEarlyOver_BSTD1 hEP
  · exact hC_of_early_request_RNUM EW.early.toBoundaryEarlyOver_BSTD1 hEP hM

namespace BoundaryEarlyOver_BSTD1

variable {Θ : BoundaryProducerThresholds_BSTD1} (E : BoundaryEarlyOver_BSTD1 Θ)

theorem f1_numerics_RNUM : E.β 2 < 1 ∧ 0 ≤ E.γ ∧ E.γ ≤ 3 / 4 := by
  refine ⟨?_, E.γ_pos.le, ?_⟩
  · rw [E.β_two]
    exact E.β₂_lt.trans (by norm_num : (1 : ℝ) / 100 < 1)
  · exact E.γ_lt.le.trans (by norm_num : (1 : ℝ) / 10 ≤ 3 / 4)

theorem edgeParent_numerics_RNUM :
    0 ≤ E.ε ∧ E.ε < 1 ∧ 0 < E.γc ∧ E.γc ≤ 1 / 100 ∧ E.βc ≤ 1 / 100000 := by
  exact ⟨E.ε_pos.le, E.ε_lt.trans (by norm_num : (1 : ℝ) / 100 < 1), E.γc_pos, E.γc_lt.le,
    ((E.βc_lt.trans (div_lt_div_of_pos_right E.γc_lt (by norm_num : (0 : ℝ) < 1000))).trans_le
      (by norm_num : (1 / 100 : ℝ) / 1000 ≤ 1 / 100000)).le⟩

theorem εr_lt_half_RNUM : E.εr < 1 / 2 := by
  have h := Θ.ER_lt E.toBdryParamsZero_BSTD1
  unfold BoundaryEarlyOver_BSTD1.εr
  exact h.trans (by norm_num : (1 : ℝ) / 4 < 1 / 2)

end BoundaryEarlyOver_BSTD1

theorem exists_boundaryRegister_rowPremises_RNUM {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} (EW : BoundaryEarlyWithChoice_BSTD2 K hK A hA egOf)
    (Sq : BoundaryStandingSequence_BSTD1 K A
      (bdryThresholdsBA_BSTD2 K hK A hA EW.θ EW.νBA).δStar) (c2 : ℝ) :
    EW.θ < 1 / 100 ∧ ∃ V : ℝ, ∃ R : BoundaryRegisterOverXBA_BSTD2 EW.early V,
      0 < R.rd ∧ R.rd < 1 / 10000 ∧ 20 * (c2 + 1) * R.rd < 1 / 1000000 ∧
      ∃ n₀ : ℕ, ∀ m, n₀ ≤ m → BoundaryMemberOutputXBA_BSTD2 Sq m R ∧
        1000 * boundaryCounterexampleRatio Sq.δ₀ (m + 1) ^ 2 <
          EW.early.w / (2 * (1 + 2 * EW.early.Λ⁻¹) ^ 3) * min (1 / 2) (R.rd / 4) ^ 2 := by
  obtain ⟨V, -, R, -, -, -, -, hrd, n₀, hR⟩ :=
    exists_boundarySequenceAssignmentWC_req_BSTD2 EW Sq (bdryRdRequest_RNUM c2)
  refine ⟨EW.θ_lt, V, R, R.rd_pos, R.toBoundaryRegisterOver_BSTD1.rd_lt_ten_thousandth_RNUM,
    R.toBoundaryRegisterOver_BSTD1.rd_mul_lt_of_request_RNUM hrd, n₀, ?_⟩
  intro m hm
  exact ⟨hR m hm, (hR m hm).1.1.2⟩

end DifferentialGeometry.Geometry.Collapse
