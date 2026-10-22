import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterOverBSTD1
import DifferentialGeometry.Geometry.Collapse.BoundaryStagedRequestsBSTG

set_option autoImplicit false

noncomputable section

open Set Function Filter

namespace DifferentialGeometry.Geometry.Collapse

attribute [local instance] BoundaryStandingSequence_BSTD1.conn

def BoundaryMemberOutput_BSTD1 {Θ : BoundaryProducerThresholds_BSTD1} {K : ℕ} {A : ℝ → ℝ}
    {E : BoundaryEarlyOver_BSTD1 Θ} {V : ℝ} (S : BoundaryStandingSequence_BSTD1 K A Θ.δStar)
    (n : ℕ) (R : BoundaryRegisterOver_BSTD1 E V) : Prop :=
  BoundaryPacketsOutBFRZ_BSTD1 (S.W n) (S.g n) K A (boundaryCounterexampleRatio S.δ₀ (n + 1))
      (S.B n) ((n + 1 : ℕ) : ℝ) E.Λ E.w E.β E.Δ E.σs E.σc E.μ E.b E.s E.b' E.s' E.ε E.γc E.βc
      R.Lmax E.τ E.γ R.δlocal E.εr E.e E.T V E.vs E.ζ E.Λz R.βd R.εN ∧
    1000 * boundaryCounterexampleRatio S.δ₀ (n + 1) ^ 2 <
      E.w / (2 * (1 + 2 * E.Λ⁻¹) ^ 3) * min (1 / 2) (R.rd / 4) ^ 2

theorem BoundaryMemberOutput_BSTD1.premise_cusp_BSTD1 {Θ : BoundaryProducerThresholds_BSTD1}
    {K : ℕ} {A : ℝ → ℝ} {E : BoundaryEarlyOver_BSTD1 Θ} {V : ℝ}
    {S : BoundaryStandingSequence_BSTD1 K A Θ.δStar} {n : ℕ} {R : BoundaryRegisterOver_BSTD1 E V}
    (h : BoundaryMemberOutput_BSTD1 S n R) :
    1000 * boundaryCounterexampleRatio S.δ₀ (n + 1) ^ 2 < E.w / (2 * (1 + 2 * E.Λ⁻¹) ^ 3) *
      min (1 / 2) (cuspPhysicalScale_BCUSP1 R.βd (10 ^ 6 * E.Δ) R.Hd E.ϑmin E.c₃ / 4) ^ 2 := by
  have hw' : 0 ≤ E.w / (2 * (1 + 2 * E.Λ⁻¹) ^ 3) := by
    have := E.w_pos
    have := E.Λ_pos
    positivity
  exact bdry_premise_mono_BSTG hw' R.rd_pos.le R.rd_le_cusp h.2

theorem boundarySequenceAssignment_of_register_BSTD1 {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w}
    (E : BoundaryEarlyChoices_BSTD1 K hK A hA)
    (S : BoundaryStandingSequence_BSTD1 K A (bdryThresholds_BSTD1 K hK A hA).δStar) :
    ∃ V : ℝ, E.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < E.δ' ∧
      ∀ R : BoundaryRegisterOver_BSTD1 E V, R.δlocal = δ →
        ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Nonempty (BoundaryMemberOutput_BSTD1 S n R) := by
  obtain ⟨V, hTV, δ, hδ, hδδ', hev⟩ := bdry_early_continuation_BSTD1 E S
  refine ⟨V, hTV, δ, hδ, hδδ', fun R hR => ?_⟩
  subst hR
  have hw' : 0 < E.w / (2 * (1 + 2 * E.Λ⁻¹) ^ 3) := by
    have := E.w_pos
    have := E.Λ_pos
    positivity
  have hX : 0 < E.w / (2 * (1 + 2 * E.Λ⁻¹) ^ 3) * min (1 / 2) (R.rd / 4) ^ 2 := by
    have : 0 < min (1 / 2 : ℝ) (R.rd / 4) := lt_min (by norm_num) (by linarith [R.rd_pos])
    positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((hev R.Lmax R.Lmax_pos R.βd R.εN R.βd_pos
    R.εN_pos).and (eventually_bdry_ratio_sq_lt_BSTG S.δ₀_pos hX))
  exact ⟨n₀, fun n hn => ⟨hn₀ n hn⟩⟩

theorem exists_boundarySequenceAssignment_req_BSTD1 {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w}
    (E : BoundaryEarlyChoices_BSTD1 K hK A hA)
    (S : BoundaryStandingSequence_BSTD1 K A (bdryThresholds_BSTD1 K hK A hA).δStar)
    (Rq : BoundaryLateRequests_BSTD1) :
    ∃ V : ℝ, E.T ≤ V ∧ ∃ R : BoundaryRegisterOver_BSTD1 E V,
      Rq.Lmax V R.δlocal ≤ R.Lmax ∧ R.βd ≤ Rq.βd V R.δlocal R.Lmax ∧
      R.εN = Rq.εN V R.δlocal R.Lmax ∧ Rq.H V R.δlocal R.Lmax R.βd R.εN ≤ R.Hd ∧
      R.rd ≤ Rq.rd V R.δlocal R.Lmax R.βd R.εN R.Hd ∧
      ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Nonempty (BoundaryMemberOutput_BSTD1 S n R) := by
  obtain ⟨V, hTV, δ, hδ, hδδ', hR⟩ := boundarySequenceAssignment_of_register_BSTD1 E S
  obtain ⟨R, hRδ, h1, h2, h3, h4, h5⟩ := exists_boundaryRegisterOver_BSTD1 E V δ hδ hδδ' Rq
  subst hRδ
  exact ⟨V, hTV, R, h1, h2, h3, h4, h5, hR R rfl⟩

theorem exists_boundarySequenceAssignment_BSTD1 {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w}
    (E : BoundaryEarlyChoices_BSTD1 K hK A hA)
    (S : BoundaryStandingSequence_BSTD1 K A (bdryThresholds_BSTD1 K hK A hA).δStar) :
    ∃ V : ℝ, ∃ R : BoundaryRegisterOver_BSTD1 E V, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      Nonempty (BoundaryMemberOutput_BSTD1 S n R) := by
  obtain ⟨V, -, R, -, -, -, -, -, hR⟩ :=
    exists_boundarySequenceAssignment_req_BSTD1 E S BoundaryLateRequests_BSTD1.trivial
  exact ⟨V, R, hR⟩

end DifferentialGeometry.Geometry.Collapse
