import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6CeilingC11GT6
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6RerunEvent8P6R8
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6FineMarginImproveP6ST4
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HcenProducerP6HE

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem coarse_le_C1P6_C11CL2 (Γ : ClosedBirthConstants) :
    p6CoarseC_C11GT6.{u} Γ.epsilon ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ :=
  coarse_le_C1P6std_C11GT6 Γ

theorem coarseFine_le_C1P6_C11CL2 (Γ : ClosedBirthConstants) :
    p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon) ≤
      C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ := by
  have h1 := one_le_p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)
  have h2 := two_mul_fine_le_C1P6std_C11GT6.{u} Γ
  have h3 : p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon) ≤
      max (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)) 9 := le_max_left _ _
  linarith

theorem two_mul_fine_le_C1P6_C11CL2 (Γ : ClosedBirthConstants) :
    2 * max (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)) 9 ≤
      C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ :=
  two_mul_fine_le_C1P6std_C11GT6 Γ

theorem nine_le_C1P6_C11CL2 (Γ : ClosedBirthConstants) :
    (9 : ℝ) ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ := by
  have h1 := one_le_p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)
  have h2 := two_mul_fine_le_C1P6std_C11GT6.{u} Γ
  have h3 : (9 : ℝ) ≤ max (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)) 9 := le_max_right _ _
  have h4 : p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon) ≤
      max (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)) 9 := le_max_left _ _
  linarith

theorem max_fine_le_C1P6_C11CL2 (Γ : ClosedBirthConstants) :
    max (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)) 9 ≤
      C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ :=
  max_le (coarseFine_le_C1P6_C11CL2 Γ) (nine_le_C1P6_C11CL2 Γ)

theorem capCs_le_C1P6_C11CL2 (Γ : ClosedBirthConstants) :
    p6CapCs_C11GT6.{u} Γ.epsilon ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ :=
  capCs_le_C1P6std_C11GT6 Γ

theorem C1ceil_le_C1P6_C11CL2 (Γ : ClosedBirthConstants) :
    C1ceil_C11SC.{u} Γ ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ :=
  C1ceil_le_C1P6_C11GT6 _ Γ

theorem coarse_le_C2P6_C11CL2 (Γ : ClosedBirthConstants) :
    p6CoarseC_C11GT6.{u} Γ.epsilon ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ :=
  coarse_le_C2P6std_C11GT6 Γ

theorem coarseFine_le_C2P6_C11CL2 (Γ : ClosedBirthConstants) :
    p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon) ≤
      C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ := by
  have h1 := one_le_p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)
  have h2 := thousand_mul_fine_le_C2P6std_C11GT6.{u} Γ
  linarith

theorem thousand_mul_fine_le_C2P6_C11CL2 (Γ : ClosedBirthConstants) :
    1000 * p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon) ≤
      C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ :=
  thousand_mul_fine_le_C2P6std_C11GT6 Γ

theorem capCs_le_C2P6_C11CL2 (Γ : ClosedBirthConstants) :
    p6CapCs_C11GT6.{u} Γ.epsilon ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ :=
  capCs_le_C2P6std_C11GT6 Γ

theorem C2ceil_le_C2P6_C11CL2 (Γ : ClosedBirthConstants) :
    C2ceil_C11SC.{u} Γ ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ :=
  C2ceil_le_C2P6_C11GT6 _ Γ

theorem coarseTime_le_C1P6_C11CL2 (Γ : ClosedBirthConstants) :
    (p6CoarseC_C11GT6.{u} Γ.epsilon).toNNReal ≤
      (C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ).toNNReal :=
  Real.toNNReal_le_toNNReal (coarse_le_C1P6_C11CL2 Γ)

theorem coarseFineTime_le_C1P6_C11CL2 (Γ : ClosedBirthConstants) :
    (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)).toNNReal ≤
      (C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ).toNNReal :=
  Real.toNNReal_le_toNNReal (coarseFine_le_C1P6_C11CL2 Γ)

theorem coarseTime_le_C2P6_C11CL2 (Γ : ClosedBirthConstants) :
    (p6CoarseC_C11GT6.{u} Γ.epsilon).toNNReal ≤
      (C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ).toNNReal :=
  Real.toNNReal_le_toNNReal (coarse_le_C2P6_C11CL2 Γ)

theorem coarseFineTime_le_C2P6_C11CL2 (Γ : ClosedBirthConstants) :
    (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)).toNNReal ≤
      (C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ).toNNReal :=
  Real.toNNReal_le_toNNReal (coarseFine_le_C2P6_C11CL2 Γ)

theorem fineEta_mem_C11CL2 (Γ : ClosedBirthConstants) :
    0 < p6FineEta_C11GT6 Γ.epsilon ∧ p6FineEta_C11GT6 Γ.epsilon < 1 / 11 :=
  ⟨p6FineEta_pos_C11GT6 Γ.epsilon_pos,
    (p6FineEta_le_C11GT6 Γ.epsilon).trans_lt (by linarith [(epsilon_mem_C11GT6 Γ).2])⟩

theorem thirteenK_mul_fineEta_le_C11CL3 (ε : ℝ) :
    13000 * p6FineEta_C11GT6 ε ≤ neckModelTolerance (ε / 2) := by
  have h : p6FineEta_C11GT6 ε ≤ neckModelTolerance (ε / 2) / 13000 :=
    (min_le_right _ _).trans (min_le_left _ _)
  linarith

theorem fineEta_le_bJS_C11CL3 (ε : ℝ) :
    p6FineEta_C11GT6 ε ≤ backgroundJetSmallness ThreeSpace ⌈ε⁻¹⌉₊ :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem fineEta_lt_neckTol_C11CL3 {ε : ℝ} (hε : 0 < ε) :
    p6FineEta_C11GT6 ε < neckModelTolerance (ε / 2) := by
  have h1 := thirteenK_mul_fineEta_le_C11CL3 ε
  have h2 := p6FineEta_pos_C11GT6 hε
  linarith

theorem one_le_fineC_C11CL3 (ε : ℝ) : 1 ≤ p6FineC_C11GT6.{u} ε :=
  (one_le_p6CoarseC_C11GT6.{u} _).trans (le_max_left _ _)

theorem coarseFine_le_fineC_C11CL3 (ε : ℝ) :
    p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 ε) ≤ p6FineC_C11GT6.{u} ε :=
  le_max_left _ _

theorem capFine_le_fineC_C11CL3 (ε : ℝ) :
    p6CapCs_C11GT6.{u} (p6FineEta_C11GT6 ε) ≤ p6FineC_C11GT6.{u} ε :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem capCollar_le_fineC_C11CL3 (ε : ℝ) :
    capCollarCs_P6HE.{u} ε ≤ p6FineC_C11GT6.{u} ε :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem two_mul_fineCX_le_C1P6_C11CL3 (Γ : ClosedBirthConstants) :
    2 * (max (p6FineC_C11GT6.{u} Γ.epsilon) 9 + Real.sqrt (p6FineC_C11GT6.{u} Γ.epsilon)) ≤
      C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ :=
  le_trans (two_mul_fine_le_p6X1std_C11G7.{u} Γ) (X_le_C1P6_C11GT6 p6X1std_C11GT6.{u} Γ)

theorem fineCX_le_C1P6_C11CL3 (Γ : ClosedBirthConstants) :
    max (p6FineC_C11GT6.{u} Γ.epsilon) 9 + Real.sqrt (p6FineC_C11GT6.{u} Γ.epsilon) ≤
      C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ := by
  have h := two_mul_fineCX_le_C1P6_C11CL3.{u} Γ
  have h9 : (9 : ℝ) ≤ max (p6FineC_C11GT6.{u} Γ.epsilon) 9 := le_max_right _ _
  have hs := Real.sqrt_nonneg (p6FineC_C11GT6.{u} Γ.epsilon)
  linarith

theorem fineC_le_C1P6_C11CL3 (Γ : ClosedBirthConstants) :
    p6FineC_C11GT6.{u} Γ.epsilon ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ := by
  have h := fineCX_le_C1P6_C11CL3.{u} Γ
  have hm : p6FineC_C11GT6.{u} Γ.epsilon ≤ max (p6FineC_C11GT6.{u} Γ.epsilon) 9 := le_max_left _ _
  have hs := Real.sqrt_nonneg (p6FineC_C11GT6.{u} Γ.epsilon)
  linarith

theorem sqrt_fineC_le_C1P6_C11CL3 (Γ : ClosedBirthConstants) :
    Real.sqrt (p6FineC_C11GT6.{u} Γ.epsilon) ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ := by
  have h := fineCX_le_C1P6_C11CL3.{u} Γ
  have h9 : (9 : ℝ) ≤ max (p6FineC_C11GT6.{u} Γ.epsilon) 9 := le_max_right _ _
  linarith

theorem capFine_le_C1P6_C11CL3 (Γ : ClosedBirthConstants) :
    p6CapCs_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon) ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ :=
  (capFine_le_fineC_C11CL3.{u} _).trans (fineC_le_C1P6_C11CL3 Γ)

theorem capCollar_le_C1P6_C11CL3 (Γ : ClosedBirthConstants) :
    capCollarCs_P6HE.{u} Γ.epsilon ≤ C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ :=
  (capCollar_le_fineC_C11CL3.{u} _).trans (fineC_le_C1P6_C11CL3 Γ)

theorem mul1200k_fineC_le_C2P6_C11CL3 (Γ : ClosedBirthConstants) :
    1200000 * p6FineC_C11GT6.{u} Γ.epsilon ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ :=
  le_trans (mul1200k_fine_le_p6X2std_C11G7.{u} Γ) (X_le_C2P6_C11GT6 p6X2std_C11GT6.{u} Γ)

theorem thousand_mul_fineCX_le_C2P6_C11CL3 (Γ : ClosedBirthConstants) :
    1000 * (1200 * p6FineC_C11GT6.{u} Γ.epsilon) ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ := by
  have h := mul1200k_fineC_le_C2P6_C11CL3.{u} Γ
  linarith

theorem fineC_le_C2P6_C11CL3 (Γ : ClosedBirthConstants) :
    p6FineC_C11GT6.{u} Γ.epsilon ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ := by
  have h := mul1200k_fineC_le_C2P6_C11CL3.{u} Γ
  have h1 := one_le_fineC_C11CL3.{u} Γ.epsilon
  linarith

theorem capFine_le_C2P6_C11CL3 (Γ : ClosedBirthConstants) :
    p6CapCs_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon) ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ :=
  (capFine_le_fineC_C11CL3.{u} _).trans (fineC_le_C2P6_C11CL3 Γ)

theorem capCollar_le_C2P6_C11CL3 (Γ : ClosedBirthConstants) :
    capCollarCs_P6HE.{u} Γ.epsilon ≤ C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ :=
  (capCollar_le_fineC_C11CL3.{u} _).trans (fineC_le_C2P6_C11CL3 Γ)

end DifferentialGeometry.RicciFlow.LongTime
