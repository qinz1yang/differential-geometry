module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.Instances.Real

@[expose] public section



set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff
namespace DifferentialGeometry.Analysis.Calculus

def stretchCorrection (s : ℝ) : ℝ := Real.smoothTransition (4 * (s - 1/8))

def stretchH (s : ℝ) : ℝ := s + stretchCorrection s / 2

theorem contDiff_stretchH : ContDiff ℝ ∞ stretchH := by
  unfold stretchH stretchCorrection
  exact contDiff_id.add (((Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const 2)

theorem stretchH_of_le {s : ℝ} (hs : s ≤ 1 / 8) : stretchH s = s := by
  unfold stretchH stretchCorrection
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

theorem stretchH_of_ge {s : ℝ} (hs : 3 / 8 ≤ s) : stretchH s = s + 1/2 := by
  unfold stretchH stretchCorrection
  rw [Real.smoothTransition.one_of_one_le (by linarith)]

theorem stretchH_zero : stretchH 0 = 0 := stretchH_of_le (by norm_num)

theorem stretchH_half : stretchH (1/2) = 1 := by
  rw [stretchH_of_ge (by norm_num)]; norm_num

theorem strictMono_stretchH : StrictMono stretchH := by
  intro s t hst
  have h := Real.smoothTransition.monotone (show 4 * (s - 1/8) ≤ 4 * (t - 1/8) by linarith)
  unfold stretchH stretchCorrection
  linarith

theorem hasDerivAt_stretchH (s : ℝ) :
    HasDerivAt stretchH
      (1 + (deriv Real.smoothTransition (4 * (s - 1/8)) * 4) / 2) s := by
  have h1 : HasDerivAt (fun s : ℝ => 4 * (s - 1/8)) 4 s := by
    simpa using ((hasDerivAt_id s).sub_const (1/8 : ℝ)).const_mul (4 : ℝ)
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (4 * (s - 1/8)))
      (4 * (s - 1/8)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  exact (hasDerivAt_id s).add ((h2.comp s h1).div_const 2)

theorem stretchH_deriv_ne_zero (s : ℝ) :
    1 + (deriv Real.smoothTransition (4 * (s - 1/8)) * 4) / 2 ≠ 0 := by
  have h : 0 ≤ deriv Real.smoothTransition (4 * (s - 1/8)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  exact ne_of_gt (by linarith)

theorem surjective_stretchH : Surjective stretchH := by
  refine contDiff_stretchH.continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono (fun s => ?_) tendsto_id
    have h := Real.smoothTransition.nonneg (4 * (s - 1/8))
    change s ≤ s + stretchCorrection s / 2
    unfold stretchCorrection; linarith
  · refine tendsto_atBot_mono (fun s => ?_) (tendsto_atBot_add_const_right _ (1/2 : ℝ) tendsto_id)
    have h := Real.smoothTransition.le_one (4 * (s - 1/8))
    change s + stretchCorrection s / 2 ≤ id s + 1/2
    unfold stretchCorrection; simp only [id]; linarith

def stretchHIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective stretchH strictMono_stretchH surjective_stretchH

theorem stretchHIso_apply (s : ℝ) : stretchHIso s = stretchH s := rfl

theorem contDiff_stretchHIso_symm : ContDiff ℝ ∞ stretchHIso.symm :=
  Homeomorph.contDiff_symm_deriv stretchHIso.toHomeomorph stretchH_deriv_ne_zero
    hasDerivAt_stretchH contDiff_stretchH

def collarStretch (u : ℝ) : ℝ := 1 - stretchHIso.symm (1 - u)

def collarStretchSymm (v : ℝ) : ℝ := 1 - stretchH (1 - v)

theorem contDiff_psi : ContDiff ℝ ∞ collarStretch :=
  contDiff_const.sub (contDiff_stretchHIso_symm.comp (contDiff_const.sub contDiff_id))

theorem contDiff_rho : ContDiff ℝ ∞ collarStretchSymm :=
  contDiff_const.sub (contDiff_stretchH.comp (contDiff_const.sub contDiff_id))

theorem rho_psi (u : ℝ) : collarStretchSymm (collarStretch u) = u := by
  unfold collarStretchSymm collarStretch
  have : 1 - (1 - stretchHIso.symm (1 - u)) = stretchHIso.symm (1 - u) := by ring
  rw [this, ← stretchHIso_apply, OrderIso.apply_symm_apply]; ring

theorem psi_rho (v : ℝ) : collarStretch (collarStretchSymm v) = v := by
  unfold collarStretchSymm collarStretch
  have : 1 - (1 - stretchH (1 - v)) = stretchH (1 - v) := by ring
  rw [this, ← stretchHIso_apply, OrderIso.symm_apply_apply]; ring

theorem strictMono_psi : StrictMono collarStretch := by
  intro a b hab
  unfold collarStretch
  have := stretchHIso.symm.strictMono (show 1 - b < 1 - a by linarith)
  linarith

theorem strictMono_rho : StrictMono collarStretchSymm := by
  intro a b hab
  unfold collarStretchSymm
  have := strictMono_stretchH (show 1 - b < 1 - a by linarith)
  linarith

theorem psi_zero : collarStretch 0 = 1/2 := by
  have : collarStretchSymm (1/2) = 0 := by unfold collarStretchSymm; rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, stretchH_half]; norm_num
  rw [← this, psi_rho]

theorem rho_half : collarStretchSymm (1/2) = 0 := by
  unfold collarStretchSymm; rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, stretchH_half]; norm_num

theorem rho_of_ge {v : ℝ} (hv : 7 / 8 ≤ v) : collarStretchSymm v = v := by
  unfold collarStretchSymm; rw [stretchH_of_le (by linarith)]; ring

theorem psi_of_ge {u : ℝ} (hu : 7 / 8 ≤ u) : collarStretch u = u := by
  have := rho_of_ge hu
  calc collarStretch u = collarStretch (collarStretchSymm u) := by rw [this]
    _ = u := psi_rho u

theorem rho_one : collarStretchSymm 1 = 1 := rho_of_ge (by norm_num)

theorem half_le_psi {u : ℝ} (hu : 0 ≤ u) : 1/2 ≤ collarStretch u := by
  rw [← psi_zero]; exact strictMono_psi.monotone hu

theorem psi_lt_one {u : ℝ} (hu : u < 1) : collarStretch u < 1 := by
  have h := strictMono_psi hu
  rwa [psi_of_ge (show (7:ℝ)/8 ≤ 1 by norm_num)] at h

theorem rho_nonneg {v : ℝ} (hv : 1 / 2 ≤ v) : 0 ≤ collarStretchSymm v := by
  rw [← rho_half]; exact strictMono_rho.monotone hv

theorem rho_lt_one {v : ℝ} (hv : v < 1) : collarStretchSymm v < 1 := by
  have h := strictMono_rho hv
  rwa [rho_one] at h

theorem hasDerivAt_rho (v : ℝ) :
    HasDerivAt collarStretchSymm (1 + (deriv Real.smoothTransition (4 * ((1 - v) - 1/8)) * 4) / 2) v := by
  have h1 := hasDerivAt_stretchH (1 - v)
  have h2 : HasDerivAt (fun v : ℝ => 1 - v) (-1) v := by simpa using (hasDerivAt_id v).const_sub 1
  have h3 := (h1.comp v h2).const_sub 1
  have e : (1 + (deriv Real.smoothTransition (4 * ((1 - v) - 1/8)) * 4) / 2) =
      -((1 + deriv Real.smoothTransition (4 * (1 - v - 1 / 8)) * 4 / 2) * -1) := by ring
  rw [e]
  exact h3

theorem deriv_rho_pos (v : ℝ) : 0 < deriv collarStretchSymm v := by
  rw [(hasDerivAt_rho v).deriv]
  have h : 0 ≤ deriv Real.smoothTransition (4 * ((1 - v) - 1/8)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  linarith

end DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Analysis.Calculus

theorem rho_neg_half : collarStretchSymm (-1/2) = -1 := by
  unfold collarStretchSymm
  rw [show (1:ℝ) - (-1/2) = 3/2 by norm_num, stretchH_of_ge (by norm_num)]; norm_num

theorem psi_neg_one : collarStretch (-1) = -1/2 := by
  have := psi_rho (-1/2)
  rwa [rho_neg_half] at this

theorem rho_zero : collarStretchSymm 0 = -1/2 := by
  unfold collarStretchSymm
  rw [show (1:ℝ) - 0 = 1 by norm_num, show stretchH 1 = 3/2 by
    rw [stretchH_of_ge (by norm_num)]; norm_num]; norm_num

theorem neg_one_lt_collarStretchSymm {s : ℝ} (hs : 0 ≤ s) : -1 < collarStretchSymm s := by
  have := strictMono_rho.monotone hs
  rw [rho_zero] at this; linarith

theorem neg_collarStretchSymm_neg_lt_one {s : ℝ} (hs : s ≤ 0) : -collarStretchSymm (-s) < 1 := by
  have := neg_one_lt_collarStretchSymm (show 0 ≤ -s by linarith)
  linarith

theorem neg_one_lt_neg_collarStretchSymm_neg {s : ℝ} (hs : -1 < s) :
    -1 < -collarStretchSymm (-s) := by
  have := rho_lt_one (show -s < 1 by linarith)
  linarith

end DifferentialGeometry.Analysis.Calculus
