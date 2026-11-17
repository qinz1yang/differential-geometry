module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ClosedTermCeiling

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem coarseFine_le (Γ : ClosedBirthConstants) :
    p6CoarseC.{u} (p6FineEta Γ.epsilon) ≤
      firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ := by
  have h1 := one_le_p6CoarseC.{u} (p6FineEta Γ.epsilon)
  have h2 := two_mul_fine_le.{u} Γ
  have h3 : p6CoarseC.{u} (p6FineEta Γ.epsilon) ≤
      max (p6CoarseC.{u} (p6FineEta Γ.epsilon)) 9 := le_max_left _ _
  linarith

theorem nine_le (Γ : ClosedBirthConstants) :
    (9 : ℝ) ≤ firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ := by
  have h1 := one_le_p6CoarseC.{u} (p6FineEta Γ.epsilon)
  have h2 := two_mul_fine_le.{u} Γ
  have h3 : (9 : ℝ) ≤ max (p6CoarseC.{u} (p6FineEta Γ.epsilon)) 9 := le_max_right _ _
  have h4 : p6CoarseC.{u} (p6FineEta Γ.epsilon) ≤
      max (p6CoarseC.{u} (p6FineEta Γ.epsilon)) 9 := le_max_left _ _
  linarith

theorem max_fine_le (Γ : ClosedBirthConstants) :
    max (p6CoarseC.{u} (p6FineEta Γ.epsilon)) 9 ≤
      firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ :=
  max_le (coarseFine_le Γ) (nine_le Γ)

theorem surgeryFirstCeiling_le_firstCeiling (Γ : ClosedBirthConstants) :
    surgeryFirstCeiling.{u} Γ ≤ firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ :=
  first_ceiling_le_first_closed_term_ceiling _ Γ

theorem coarseFine_le_secondCeiling (Γ : ClosedBirthConstants) :
    p6CoarseC.{u} (p6FineEta Γ.epsilon) ≤
      secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ := by
  have h1 := one_le_p6CoarseC.{u} (p6FineEta Γ.epsilon)
  have h2 := thousand_mul_fine_le.{u} Γ
  linarith

theorem surgerySecondCeiling_le_secondCeiling (Γ : ClosedBirthConstants) :
    surgerySecondCeiling.{u} Γ ≤ secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ :=
  second_ceiling_le_second_closed_term_ceiling _ Γ

theorem coarseTime_le (Γ : ClosedBirthConstants) :
    (p6CoarseC.{u} Γ.epsilon).toNNReal ≤
      (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ).toNNReal :=
  Real.toNNReal_le_toNNReal (DifferentialGeometry.RicciFlow.LongTime.coarseCanonicalConstant_le_firstClosedTermCeiling_at_standard Γ)

theorem coarseFineTime_le (Γ : ClosedBirthConstants) :
    (p6CoarseC.{u} (p6FineEta Γ.epsilon)).toNNReal ≤
      (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ).toNNReal :=
  Real.toNNReal_le_toNNReal (coarseFine_le Γ)

theorem coarseTime_le_secondCeiling (Γ : ClosedBirthConstants) :
    (p6CoarseC.{u} Γ.epsilon).toNNReal ≤
      (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ).toNNReal :=
  Real.toNNReal_le_toNNReal (DifferentialGeometry.RicciFlow.LongTime.coarseCanonicalConstant_le_secondClosedTermCeiling_at_standard Γ)

theorem coarseFineTime_le_secondCeiling (Γ : ClosedBirthConstants) :
    (p6CoarseC.{u} (p6FineEta Γ.epsilon)).toNNReal ≤
      (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ).toNNReal :=
  Real.toNNReal_le_toNNReal (coarseFine_le_secondCeiling Γ)

theorem fineEta_mem (Γ : ClosedBirthConstants) :
    0 < p6FineEta Γ.epsilon ∧ p6FineEta Γ.epsilon < 1 / 11 :=
  ⟨p6FineEta_pos Γ.epsilon_pos,
    (p6FineEta_le Γ.epsilon).trans_lt (by linarith [(epsilon_mem Γ).2])⟩

theorem thirteenK_mul_fineEta_le (ε : ℝ) :
    13000 * p6FineEta ε ≤ Geometry.Neck.neckModelTolerance (ε / 2) := by
  have h : p6FineEta ε ≤ Geometry.Neck.neckModelTolerance (ε / 2) / 13000 :=
    (min_le_right _ _).trans (min_le_left _ _)
  linarith

theorem smallEta_le_backgroundJetSmallness (ε : ℝ) :
    p6FineEta ε ≤ Geometry.Metric.backgroundJetSmallness ThreeSpace ⌈ε⁻¹⌉₊ :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem fineEta_lt_neckTol {ε : ℝ} (hε : 0 < ε) :
    p6FineEta ε < Geometry.Neck.neckModelTolerance (ε / 2) := by
  have h1 := thirteenK_mul_fineEta_le ε
  have h2 := p6FineEta_pos hε
  linarith

theorem one_le_fineC (ε : ℝ) : 1 ≤ p6FineC.{u} ε :=
  (one_le_p6CoarseC.{u} _).trans (le_max_left _ _)

theorem coarseFine_le_fineC (ε : ℝ) :
    p6CoarseC.{u} (p6FineEta ε) ≤ p6FineC.{u} ε :=
  le_max_left _ _

theorem capFine_le_fineC (ε : ℝ) :
    p6CapCs.{u} (p6FineEta ε) ≤ p6FineC.{u} ε :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem capCollar_le_fineC (ε : ℝ) :
    capCollarCs.{u} ε ≤ p6FineC.{u} ε :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem two_mul_max_smallEtaCeiling_add_sqrt_le_firstClosedTermCeiling (Γ : ClosedBirthConstants) :
    2 * (max (p6FineC.{u} Γ.epsilon) 9 + Real.sqrt (p6FineC.{u} Γ.epsilon)) ≤
      firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ :=
  le_trans (two_mul_max_smallEtaCeiling_add_sqrt_le_firstStandardAdditionalCeiling.{u} Γ) (X_le firstStandardAdditionalCeiling.{u} Γ)

theorem max_smallEtaCeiling_add_sqrt_le_firstClosedTermCeiling (Γ : ClosedBirthConstants) :
    max (p6FineC.{u} Γ.epsilon) 9 + Real.sqrt (p6FineC.{u} Γ.epsilon) ≤
      firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ := by
  have h := two_mul_max_smallEtaCeiling_add_sqrt_le_firstClosedTermCeiling.{u} Γ
  have h9 : (9 : ℝ) ≤ max (p6FineC.{u} Γ.epsilon) 9 := le_max_right _ _
  have hs := Real.sqrt_nonneg (p6FineC.{u} Γ.epsilon)
  linarith

theorem fineC_le (Γ : ClosedBirthConstants) :
    p6FineC.{u} Γ.epsilon ≤ firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ := by
  have h := max_smallEtaCeiling_add_sqrt_le_firstClosedTermCeiling.{u} Γ
  have hm : p6FineC.{u} Γ.epsilon ≤ max (p6FineC.{u} Γ.epsilon) 9 := le_max_left _ _
  have hs := Real.sqrt_nonneg (p6FineC.{u} Γ.epsilon)
  linarith

theorem sqrt_fineC_le (Γ : ClosedBirthConstants) :
    Real.sqrt (p6FineC.{u} Γ.epsilon) ≤ firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ := by
  have h := max_smallEtaCeiling_add_sqrt_le_firstClosedTermCeiling.{u} Γ
  have h9 : (9 : ℝ) ≤ max (p6FineC.{u} Γ.epsilon) 9 := le_max_right _ _
  linarith

theorem capFine_le (Γ : ClosedBirthConstants) :
    p6CapCs.{u} (p6FineEta Γ.epsilon) ≤ firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ :=
  (capFine_le_fineC.{u} _).trans (fineC_le Γ)

theorem cap_collar_constant_le_first_ceiling (Γ : ClosedBirthConstants) :
    capCollarCs.{u} Γ.epsilon ≤ firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ :=
  (capCollar_le_fineC.{u} _).trans (fineC_le Γ)

theorem p6FineC_mul_le_secondClosedTermCeiling (Γ : ClosedBirthConstants) :
    1200000 * p6FineC.{u} Γ.epsilon ≤ secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ :=
  le_trans (smallEtaCeiling_mul_le_secondStandardAdditionalCeiling.{u} Γ) (additional_term_le_second_closed_term_ceiling secondStandardAdditionalCeiling.{u} Γ)

theorem thousand_mul_fineCX_le (Γ : ClosedBirthConstants) :
    1000 * (1200 * p6FineC.{u} Γ.epsilon) ≤ secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ := by
  have h := p6FineC_mul_le_secondClosedTermCeiling.{u} Γ
  linarith

theorem fineConstant_le_secondCeiling (Γ : ClosedBirthConstants) :
    p6FineC.{u} Γ.epsilon ≤ secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ := by
  have h := p6FineC_mul_le_secondClosedTermCeiling.{u} Γ
  have h1 := one_le_fineC.{u} Γ.epsilon
  linarith

theorem capFineConstant_le_secondCeiling (Γ : ClosedBirthConstants) :
    p6CapCs.{u} (p6FineEta Γ.epsilon) ≤ secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ :=
  (capFine_le_fineC.{u} _).trans (fineConstant_le_secondCeiling Γ)

theorem capCollarCeiling_le_secondCeiling (Γ : ClosedBirthConstants) :
    capCollarCs.{u} Γ.epsilon ≤ secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ :=
  (capCollar_le_fineC.{u} _).trans (fineConstant_le_secondCeiling Γ)

end DifferentialGeometry.RicciFlow.LongTime
