module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace DifferentialGeometry.Analysis

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def radialStretch (φ : ℝ → ℝ) (r : ℝ) (p : E × F) : E × F :=
  (p.1, Real.sqrt (φ (‖p.1‖ ^ 2) / (‖p.1‖ ^ 2 + r ^ 2)) • p.2)

def radialStretchInv (φ : ℝ → ℝ) (r : ℝ) (p : E × F) : E × F :=
  (p.1, Real.sqrt ((‖p.1‖ ^ 2 + r ^ 2) / φ (‖p.1‖ ^ 2)) • p.2)

omit [InnerProductSpace ℝ E] in
@[simp]
theorem radialStretch_fst (φ : ℝ → ℝ) (r : ℝ) (p : E × F) :
    (radialStretch φ r p).1 = p.1 := rfl

omit [InnerProductSpace ℝ E] in
@[simp]
theorem radialStretch_snd (φ : ℝ → ℝ) (r : ℝ) (p : E × F) :
    (radialStretch φ r p).2 =
      Real.sqrt (φ (‖p.1‖ ^ 2) / (‖p.1‖ ^ 2 + r ^ 2)) • p.2 := rfl

omit [InnerProductSpace ℝ E] in
@[simp]
theorem radialStretchInv_fst (φ : ℝ → ℝ) (r : ℝ) (p : E × F) :
    (radialStretchInv φ r p).1 = p.1 := rfl

omit [InnerProductSpace ℝ E] in
@[simp]
theorem radialStretchInv_snd (φ : ℝ → ℝ) (r : ℝ) (p : E × F) :
    (radialStretchInv φ r p).2 =
      Real.sqrt ((‖p.1‖ ^ 2 + r ^ 2) / φ (‖p.1‖ ^ 2)) • p.2 := rfl

omit [InnerProductSpace ℝ E] in
theorem radialStretch_left_inverse {φ : ℝ → ℝ} {r : ℝ} (hφ : ∀ x, 0 < φ x) (hr : r ≠ 0)
    (p : E × F) :
    radialStretchInv φ r (radialStretch φ r p) = p := by
  obtain ⟨a, b⟩ := p
  have hden : 0 < ‖a‖ ^ 2 + r ^ 2 := by nlinarith [sq_nonneg ‖a‖, sq_pos_of_ne_zero hr]
  have hA : 0 ≤ φ (‖a‖ ^ 2) / (‖a‖ ^ 2 + r ^ 2) :=
    le_of_lt (div_pos (hφ _) hden)
  have hB : 0 ≤ (‖a‖ ^ 2 + r ^ 2) / φ (‖a‖ ^ 2) :=
    le_of_lt (div_pos hden (hφ _))
  have hprod : φ (‖a‖ ^ 2) / (‖a‖ ^ 2 + r ^ 2) * ((‖a‖ ^ 2 + r ^ 2) / φ (‖a‖ ^ 2)) = 1 := by
    field_simp [ne_of_gt (hφ _), ne_of_gt hden]
  have hsqrt : Real.sqrt ((‖a‖ ^ 2 + r ^ 2) / φ (‖a‖ ^ 2)) *
      Real.sqrt (φ (‖a‖ ^ 2) / (‖a‖ ^ 2 + r ^ 2)) = 1 := by
    rw [← Real.sqrt_mul hB, show (‖a‖ ^ 2 + r ^ 2) / φ (‖a‖ ^ 2) *
      (φ (‖a‖ ^ 2) / (‖a‖ ^ 2 + r ^ 2)) = 1 from by
        rw [mul_comm, hprod], Real.sqrt_one]
  ext
  · rfl
  · simp only [radialStretchInv_snd, radialStretch_snd, radialStretch_fst]
    rw [smul_smul, hsqrt, one_smul]

omit [InnerProductSpace ℝ E] in
theorem radialStretch_right_inverse {φ : ℝ → ℝ} {r : ℝ} (hφ : ∀ x, 0 < φ x) (hr : r ≠ 0)
    (p : E × F) :
    radialStretch φ r (radialStretchInv φ r p) = p := by
  obtain ⟨a, b⟩ := p
  have hden : 0 < ‖a‖ ^ 2 + r ^ 2 := by nlinarith [sq_nonneg ‖a‖, sq_pos_of_ne_zero hr]
  have hA : 0 ≤ φ (‖a‖ ^ 2) / (‖a‖ ^ 2 + r ^ 2) :=
    le_of_lt (div_pos (hφ _) hden)
  have hprod : φ (‖a‖ ^ 2) / (‖a‖ ^ 2 + r ^ 2) * ((‖a‖ ^ 2 + r ^ 2) / φ (‖a‖ ^ 2)) = 1 := by
    field_simp [ne_of_gt (hφ _), ne_of_gt hden]
  have hsqrt : Real.sqrt (φ (‖a‖ ^ 2) / (‖a‖ ^ 2 + r ^ 2)) *
      Real.sqrt ((‖a‖ ^ 2 + r ^ 2) / φ (‖a‖ ^ 2)) = 1 := by
    rw [← Real.sqrt_mul hA, hprod, Real.sqrt_one]
  ext
  · rfl
  · simp only [radialStretch_snd, radialStretchInv_snd, radialStretchInv_fst]
    rw [smul_smul, hsqrt, one_smul]

omit [InnerProductSpace ℝ E] in
theorem radialStretch_snd_norm_sq {φ : ℝ → ℝ} {r : ℝ} (hφ : ∀ x, 0 < φ x) (hr : r ≠ 0)
    (p : E × F) :
    ‖(radialStretch φ r p).2‖ ^ 2 =
      φ (‖p.1‖ ^ 2) / (‖p.1‖ ^ 2 + r ^ 2) * ‖p.2‖ ^ 2 := by
  have hden : 0 < ‖p.1‖ ^ 2 + r ^ 2 := by nlinarith [sq_nonneg ‖p.1‖, sq_pos_of_ne_zero hr]
  have hA : 0 ≤ φ (‖p.1‖ ^ 2) / (‖p.1‖ ^ 2 + r ^ 2) := le_of_lt (div_pos (hφ _) hden)
  rw [radialStretch_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt hA]

omit [InnerProductSpace ℝ E] in
theorem radialStretchInv_snd_norm_sq {φ : ℝ → ℝ} {r : ℝ} (hφ : ∀ x, 0 < φ x) (hr : r ≠ 0)
    (p : E × F) :
    ‖(radialStretchInv φ r p).2‖ ^ 2 =
      (‖p.1‖ ^ 2 + r ^ 2) / φ (‖p.1‖ ^ 2) * ‖p.2‖ ^ 2 := by
  have hden : 0 < ‖p.1‖ ^ 2 + r ^ 2 := by nlinarith [sq_nonneg ‖p.1‖, sq_pos_of_ne_zero hr]
  have hA : 0 ≤ (‖p.1‖ ^ 2 + r ^ 2) / φ (‖p.1‖ ^ 2) := le_of_lt (div_pos hden (hφ _))
  rw [radialStretchInv_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt hA]

theorem contDiff_radialStretch {φ : ℝ → ℝ} {r : ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hpos : ∀ x, 0 < φ x) (hr : r ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (radialStretch (E := E) (F := F) φ r) ∧
      ContDiff ℝ (⊤ : ℕ∞) (radialStretchInv (E := E) (F := F) φ r) := by
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × F => ‖p.1‖ ^ 2) := by
    have h : ContDiff ℝ (⊤ : ℕ∞) (fun x : E => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
    exact h.comp contDiff_fst
  have hcap : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × F => φ (‖p.1‖ ^ 2)) := hφ.comp hsq
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × F => ‖p.1‖ ^ 2 + r ^ 2) :=
    hsq.add contDiff_const
  have hdenpos : ∀ p : E × F, 0 < ‖p.1‖ ^ 2 + r ^ 2 := fun p => by
    nlinarith [sq_nonneg ‖p.1‖, sq_pos_of_ne_zero hr]
  have hquot : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : E × F => φ (‖p.1‖ ^ 2) / (‖p.1‖ ^ 2 + r ^ 2)) :=
    hcap.div hden fun p => ne_of_gt (hdenpos p)
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : E × F => Real.sqrt (φ (‖p.1‖ ^ 2) / (‖p.1‖ ^ 2 + r ^ 2))) :=
    hquot.sqrt fun p => ne_of_gt (div_pos (hpos _) (hdenpos p))
  have hquot' : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : E × F => (‖p.1‖ ^ 2 + r ^ 2) / φ (‖p.1‖ ^ 2)) :=
    hden.div hcap fun p => ne_of_gt (hpos _)
  have hsqrt' : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : E × F => Real.sqrt ((‖p.1‖ ^ 2 + r ^ 2) / φ (‖p.1‖ ^ 2))) :=
    hquot'.sqrt fun p => ne_of_gt (div_pos (hdenpos p) (hpos _))
  exact ⟨contDiff_fst.prodMk (hsqrt.smul contDiff_snd),
    contDiff_fst.prodMk (hsqrt'.smul contDiff_snd)⟩

omit [InnerProductSpace ℝ E] in
theorem radialStretch_image_region {φ : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0) (hφ : ∀ x, 0 < φ x) :
    radialStretch φ r '' {p : E × F | ‖p.2‖ ^ 2 ≤ ‖p.1‖ ^ 2 + r ^ 2} =
      {p : E × F | ‖p.2‖ ^ 2 ≤ φ (‖p.1‖ ^ 2)} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hden : 0 < ‖q.1‖ ^ 2 + r ^ 2 := by nlinarith [sq_nonneg ‖q.1‖, sq_pos_of_ne_zero hr]
    have hA : 0 ≤ φ (‖q.1‖ ^ 2) / (‖q.1‖ ^ 2 + r ^ 2) := le_of_lt (div_pos (hφ _) hden)
    have hsq : ‖(radialStretch φ r q).2‖ ^ 2 =
        φ (‖q.1‖ ^ 2) / (‖q.1‖ ^ 2 + r ^ 2) * ‖q.2‖ ^ 2 :=
      radialStretch_snd_norm_sq hφ hr q
    have hmul : φ (‖q.1‖ ^ 2) / (‖q.1‖ ^ 2 + r ^ 2) * ‖q.2‖ ^ 2 ≤
        φ (‖q.1‖ ^ 2) / (‖q.1‖ ^ 2 + r ^ 2) * (‖q.1‖ ^ 2 + r ^ 2) := by
      refine mul_le_mul_of_nonneg_left hq hA
    have hcancel : φ (‖q.1‖ ^ 2) / (‖q.1‖ ^ 2 + r ^ 2) * (‖q.1‖ ^ 2 + r ^ 2) =
        φ (‖q.1‖ ^ 2) := by
      field_simp [ne_of_gt (hφ _), ne_of_gt hden]
    change ‖(radialStretch φ r q).2‖ ^ 2 ≤ φ (‖q.1‖ ^ 2)
    rw [hsq]
    exact hmul.trans_eq hcancel
  · intro hp
    refine ⟨radialStretchInv φ r p, ?_, radialStretch_right_inverse hφ hr p⟩
    have hden : 0 < ‖p.1‖ ^ 2 + r ^ 2 := by nlinarith [sq_nonneg ‖p.1‖, sq_pos_of_ne_zero hr]
    have hA : 0 ≤ (‖p.1‖ ^ 2 + r ^ 2) / φ (‖p.1‖ ^ 2) := le_of_lt (div_pos hden (hφ _))
    have hsq : ‖(radialStretchInv φ r p).2‖ ^ 2 =
        (‖p.1‖ ^ 2 + r ^ 2) / φ (‖p.1‖ ^ 2) * ‖p.2‖ ^ 2 :=
      radialStretchInv_snd_norm_sq hφ hr p
    have hmul : (‖p.1‖ ^ 2 + r ^ 2) / φ (‖p.1‖ ^ 2) * ‖p.2‖ ^ 2 ≤
        (‖p.1‖ ^ 2 + r ^ 2) / φ (‖p.1‖ ^ 2) * φ (‖p.1‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left hp hA
    have hcancel : (‖p.1‖ ^ 2 + r ^ 2) / φ (‖p.1‖ ^ 2) * φ (‖p.1‖ ^ 2) =
        ‖p.1‖ ^ 2 + r ^ 2 := by
      field_simp [ne_of_gt (hφ _), ne_of_gt hden]
    change ‖(radialStretchInv φ r p).2‖ ^ 2 ≤ ‖p.1‖ ^ 2 + r ^ 2
    rw [hsq]
    exact hmul.trans_eq hcancel

end

end DifferentialGeometry.Analysis
