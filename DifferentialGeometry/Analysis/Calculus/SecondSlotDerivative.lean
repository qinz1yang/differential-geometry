module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def secondSlotFDeriv (Q : E × E → ℝ) (z : E × E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun b => Q (z.1, b)) z.2

def secondSlotFDerivFDeriv (Q : E × E → ℝ) (z : E × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fun b => fderiv ℝ (fun b' => Q (z.1, b')) b) z.2

theorem hasDerivAt_secondSlotFDeriv_apply {Q : E × E → ℝ} {a : E} {Z : ℝ → E × E}
    {Z' : E × E} {t : ℝ} (hQ : ContDiffAt ℝ 2 Q (a, (Z t).1)) (hZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun s => Q (a, (Z s).1)) (secondSlotFDeriv Q (a, (Z t).1) Z'.1) t := by
  have hq : ContDiffAt ℝ 2 (fun b => Q (a, b)) (Z t).1 :=
    hQ.comp (Z t).1 (contDiffAt_const.prodMk contDiffAt_id)
  have hqd : HasFDerivAt (fun b => Q (a, b)) (fderiv ℝ (fun b => Q (a, b)) (Z t).1)
      (Z t).1 :=
    (hq.differentiableAt (by norm_num)).hasFDerivAt
  have h1 : HasDerivAt (fun s => (Z s).1) Z'.1 t :=
    (hasFDerivAt_fst (p := Z t)).comp_hasDerivAt t hZ
  exact hqd.comp_hasDerivAt t h1

theorem hasDerivAt_secondSlotFDeriv_comp {Q : E × E → ℝ} {a : E} {Z : ℝ → E × E}
    {Z' : E × E} {t : ℝ} (hQ : ContDiffAt ℝ 2 Q (a, (Z t).1)) (hZ : HasDerivAt Z Z' t)
    (hZ1 : Z'.1 = (Z t).2) :
    HasDerivAt (fun s => secondSlotFDeriv Q (a, (Z s).1) (Z s).2)
      (secondSlotFDerivFDeriv Q (a, (Z t).1) (Z t).2 (Z t).2 +
        secondSlotFDeriv Q (a, (Z t).1) Z'.2) t := by
  have hq : ContDiffAt ℝ 2 (fun b => Q (a, b)) (Z t).1 :=
    hQ.comp (Z t).1 (contDiffAt_const.prodMk contDiffAt_id)
  have hq1 : ContDiffAt ℝ 1 (fderiv ℝ (fun b => Q (a, b))) (Z t).1 :=
    hq.fderiv_right (by norm_num)
  have hqd : HasFDerivAt (fderiv ℝ (fun b => Q (a, b)))
      (fderiv ℝ (fderiv ℝ (fun b => Q (a, b))) (Z t).1) (Z t).1 :=
    (hq1.differentiableAt (by norm_num)).hasFDerivAt
  have h1 : HasDerivAt (fun s => (Z s).1) Z'.1 t :=
    (hasFDerivAt_fst (p := Z t)).comp_hasDerivAt t hZ
  have h2 : HasDerivAt (fun s => (Z s).2) Z'.2 t :=
    (hasFDerivAt_snd (p := Z t)).comp_hasDerivAt t hZ
  have hc := hqd.comp_hasDerivAt t h1
  rw [hZ1] at hc
  exact hc.clm_apply h2

end Calculus
end Analysis
end DifferentialGeometry
