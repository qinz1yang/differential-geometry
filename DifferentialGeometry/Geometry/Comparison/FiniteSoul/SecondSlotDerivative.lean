module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import DifferentialGeometry.Analysis.Calculus.SecondSlotDerivative

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def secondSlotDeriv (Q : E × E → ℝ) (z : E × E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun b => Q (z.1, b)) z.2

def secondSlotDeriv2 (Q : E × E → ℝ) (z : E × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fun b => fderiv ℝ (fun b' => Q (z.1, b')) b) z.2

theorem contDiffAt_secondSlotDeriv {Q : E × E → ℝ} {z : E × E} (hQ : ContDiffAt ℝ 2 Q z) :
    ContDiffAt ℝ 1 (secondSlotDeriv Q) z := by
  have hm : ContDiffAt ℝ 2 (fun p : (E × E) × E => (p.1.1, p.2)) (z, z.2) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd |>.contDiffAt
  have hf : ContDiffAt ℝ 2 (Function.uncurry fun (y : E × E) (b : E) => Q (y.1, b)) (z, z.2) := by
    have h : ContDiffAt ℝ 2 Q ((z, z.2).1.1, (z, z.2).2) := hQ
    exact h.comp (z, z.2) hm
  exact ContDiffAt.fderiv (g := Prod.snd) hf contDiffAt_snd (by norm_num)

theorem continuousAt_secondSlotDeriv {Q : E × E → ℝ} {z : E × E} (hQ : ContDiffAt ℝ 2 Q z) :
    ContinuousAt (secondSlotDeriv Q) z :=
  (contDiffAt_secondSlotDeriv hQ).continuousAt

theorem continuousAt_secondSlotDeriv2 {Q : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    (hQ : ContDiffOn ℝ 2 Q U) {z : E × E} (hz : z ∈ U) :
    ContinuousAt (secondSlotDeriv2 Q) z := by
  have hQz : ContDiffAt ℝ 2 Q z := hQ.contDiffAt (hU.mem_nhds hz)
  have hm : ContDiffAt ℝ 1 (fun p : (E × E) × E => (p.1.1, p.2)) (z, z.2) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd |>.contDiffAt
  have hD1 : ContDiffAt ℝ 1 (secondSlotDeriv Q) ((z, z.2).1.1, (z, z.2).2) :=
    contDiffAt_secondSlotDeriv hQz
  have hf' := hD1.comp (z, z.2) hm
  have hf : ContDiffAt ℝ 1
      (Function.uncurry fun (y : E × E) (b : E) => fderiv ℝ (fun b' => Q (y.1, b')) b)
      (z, z.2) := hf'
  exact (ContDiffAt.fderiv (m := 0) (g := Prod.snd) hf contDiffAt_snd (by norm_num)).continuousAt

theorem hasDerivAt_comp_secondSlot {Q : E × E → ℝ} {a : E} {Z : ℝ → E × E} {Z' : E × E} {t : ℝ}
    (hQ : ContDiffAt ℝ 2 Q (a, (Z t).1)) (hZ : HasDerivAt Z Z' t) (hZ1 : Z'.1 = (Z t).2) :
    HasDerivAt (fun s => Q (a, (Z s).1)) (secondSlotDeriv Q (a, (Z t).1) (Z t).2) t := by
  have h := DifferentialGeometry.Analysis.Calculus.hasDerivAt_secondSlotFDeriv_apply
    (Q := Q) (a := a) (Z := Z) (Z' := Z') (t := t) hQ hZ
  rw [hZ1] at h
  simpa only [secondSlotDeriv, DifferentialGeometry.Analysis.Calculus.secondSlotFDeriv] using h

theorem hasDerivAt_secondSlotDeriv_comp {Q : E × E → ℝ} {a : E} {Z : ℝ → E × E} {Z' : E × E}
    {t : ℝ} (hQ : ContDiffAt ℝ 2 Q (a, (Z t).1)) (hZ : HasDerivAt Z Z' t)
    (hZ1 : Z'.1 = (Z t).2) :
    HasDerivAt (fun s => secondSlotDeriv Q (a, (Z s).1) (Z s).2)
      (secondSlotDeriv2 Q (a, (Z t).1) (Z t).2 (Z t).2 +
        secondSlotDeriv Q (a, (Z t).1) Z'.2) t := by
  have h := DifferentialGeometry.Analysis.Calculus.hasDerivAt_secondSlotFDeriv_comp
    (Q := Q) (a := a) (Z := Z) (Z' := Z') (t := t) hQ hZ hZ1
  simpa only [secondSlotDeriv, secondSlotDeriv2,
    DifferentialGeometry.Analysis.Calculus.secondSlotFDeriv,
    DifferentialGeometry.Analysis.Calculus.secondSlotFDerivFDeriv] using h

end DifferentialGeometry.Geometry.FiniteSoul
