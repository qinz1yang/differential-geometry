module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}

local instance : MeasurableSpace (EuclideanSpace ℝ (Fin d)) :=
  WithLp.measurableSpace 2 ((i : Fin d) → ℝ)

private theorem fderiv_spatial_cutoff_mul
    {d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : Differentiable ℝ η) (hφ : Differentiable ℝ φ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z => η z.2 * φ z) p (1, 0) = η p.2 * fderiv ℝ φ p (1, 0) := by
  have h := (((hη p.2).hasFDerivAt).comp p hasFDerivAt_snd).mul ((hφ p).hasFDerivAt)
  change fderiv ℝ (η ∘ Prod.snd * φ) p (1, 0) = _
  rw [h.fderiv]
  simp

theorem integral_cutoff_weak_equation
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {a b : ℝ}
    (hΩ : IsOpen Ω) {ν : Measure (ℝ × EuclideanSpace ℝ (Fin d))}
    {r W C : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hr : ContDiffOn ℝ (⊤ : ℕ∞) r (Ioo a b ×ˢ Ω))
    (hrne : ∀ p ∈ Ioo a b ×ˢ Ω, r p ≠ 0)
    (hC : LocallyIntegrable (fun p => η p.2 * C p) ν)
    (hQ : ∀ j, LocallyIntegrable (fun p => (η p.2 / r p) * P j p) ν)
    (hB : ∀ j, LocallyIntegrable (fun p => P j p * fderiv ℝ
      (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)) ν)
    (hweak : ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, W p * fderiv ℝ φ p (1, 0) ∂ν) =
        (∑ j, ∫ p, P j p * fderiv ℝ (fun z => φ z / r z) p
          (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, C p * φ p ∂ν)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ Ω) :
    (∫ p, η p.2 * W p * fderiv ℝ φ p (1, 0) ∂ν) =
      (∑ j, ∫ p, ((η p.2 / r p) * P j p) * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
      ∫ p, (η p.2 * C p - ∑ j, P j p * fderiv ℝ (fun z => η z.2 / r z) p
        (0, EuclideanSpace.single j 1)) * φ p ∂ν := by
  classical
  let f := fun z : ℝ × EuclideanSpace ℝ (Fin d) => η z.2 / r z
  have hfs : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioo a b ×ˢ Ω) :=
    (hη.comp contDiff_snd).contDiffOn.div hr hrne
  have hd (p : ℝ × EuclideanSpace ℝ (Fin d)) (j) :
      fderiv ℝ (fun z => η z.2 * φ z / r z) p (0, EuclideanSpace.single j 1) =
        f p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) +
          fderiv ℝ f p (0, EuclideanSpace.single j 1) * φ p := by
    have heq : (fun z => η z.2 * φ z / r z) = fun z => f z * φ z := by
      funext z
      dsimp [f]
      ring
    rw [heq]
    by_cases hp : p ∈ tsupport φ
    · have hf := (hfs.contDiffAt ((isOpen_Ioo.prod hΩ).mem_nhds (hφs hp))).differentiableAt (by simp)
      change fderiv ℝ (f * φ) p (0, EuclideanSpace.single j 1) = _
      rw [(hf.hasFDerivAt.mul ((hφ.differentiable (by simp)) p).hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    · have he := image_eq_zero_of_notMem_tsupport hp
      have heφ : fderiv ℝ φ p = 0 := fderiv_of_notMem_tsupport ℝ hp
      have hp' : p ∉ tsupport (fun z => f z * φ z) := fun h => hp (tsupport_mul_subset_right h)
      rw [fderiv_of_notMem_tsupport ℝ hp', he, heφ]
      simp
  have hmain (j) : Integrable (fun p => (f p * P j p) * fderiv ℝ φ p (0, EuclideanSpace.single j 1)) ν :=
    (hQ j).integrable_smul_right_of_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφc.fderiv_apply ℝ (0, EuclideanSpace.single j 1))
  have herr (j) : Integrable (fun p => (P j p * fderiv ℝ f p (0, EuclideanSpace.single j 1)) * φ p) ν :=
    (hB j).integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have hc : Integrable (fun p => (η p.2 * C p) * φ p) ν :=
    hC.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have heach (j) : (∫ p, P j p * fderiv ℝ (fun z => η z.2 * φ z / r z) p
      (0, EuclideanSpace.single j 1) ∂ν) =
      (∫ p, (f p * P j p) * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) +
      ∫ p, (P j p * fderiv ℝ f p (0, EuclideanSpace.single j 1)) * φ p ∂ν := by
    rw [← integral_add (hmain j) (herr j)]
    apply integral_congr_ae
    filter_upwards with p
    rw [hd]
    ring
  have hw := hweak (fun z => η z.2 * φ z) ((hη.comp contDiff_snd).mul hφ)
    hφc.mul_left (tsupport_mul_subset_right.trans hφs)
  have hleft : (∫ p, W p * fderiv ℝ (fun z => η z.2 * φ z) p (1, 0) ∂ν) =
      ∫ p, η p.2 * W p * fderiv ℝ φ p (1, 0) ∂ν := by
    apply integral_congr_ae
    filter_upwards with p
    rw [fderiv_spatial_cutoff_mul (hη.differentiable (by simp)) (hφ.differentiable (by simp))]
    ring
  have hsource : (∫ p, C p * (η p.2 * φ p) ∂ν) = ∫ p, (η p.2 * C p) * φ p ∂ν := by
    apply integral_congr_ae
    filter_upwards with p
    ring
  have hs : (∫ p, (η p.2 * C p - ∑ j, P j p * fderiv ℝ f p
      (0, EuclideanSpace.single j 1)) * φ p ∂ν) =
      (∫ p, (η p.2 * C p) * φ p ∂ν) - ∑ j, ∫ p, (P j p * fderiv ℝ f p
      (0, EuclideanSpace.single j 1)) * φ p ∂ν := by
    simp_rw [sub_mul, Finset.sum_mul]
    rw [integral_sub hc (integrable_finsetSum _ (fun j _ => herr j)), integral_finsetSum _ (fun j _ => herr j)]
  rw [hleft, hsource] at hw
  simp_rw [heach, Finset.sum_add_distrib] at hw
  rw [hs]
  linarith

end DifferentialGeometry.Analysis.Sobolev
