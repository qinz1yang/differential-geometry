module

public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

noncomputable section

open Set
open scoped Topology

namespace DifferentialGeometry
namespace Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem injective_fderiv_prod_mk_fst {g : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p) :
    Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => (q.1, g q)) p) ↔
      fderiv ℝ g p (0, 1) ≠ 0 := by
  have hD : fderiv ℝ (fun q : ℝ × ℝ => (q.1, g q)) p =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g p) :=
    (hasFDerivAt_fst.prodMk hg.hasFDerivAt).fderiv
  constructor
  · intro hinj hzero
    have hL : (fderiv ℝ (fun q : ℝ × ℝ => (q.1, g q)) p) (0 : ℝ × ℝ) =
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1, g q)) p) (0, 1) := by
      rw [hD]
      simp [hzero]
    have hEq : (0 : ℝ × ℝ) = (0, 1) := hinj hL
    have hbad : (1 : ℝ) = 0 := by simpa using congrArg Prod.snd hEq
    norm_num at hbad
  · intro hne u v huv
    have h0 : ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g p)) (u - v) = 0 := by
      rw [← hD]
      rw [map_sub, huv, sub_self]
    have hfirst : (u - v).1 = 0 := by
      simpa using congrArg Prod.fst h0
    have hsnd : fderiv ℝ g p (u - v) = 0 := by
      simpa using congrArg Prod.snd h0
    have hunit : u - v = (u.2 - v.2) • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp [hfirst]
    have hsm : (u.2 - v.2) • fderiv ℝ g p (0, 1) = 0 := by
      rw [← map_smul, ← hunit, hsnd]
    have hsecond : u.2 = v.2 := by
      have := (smul_eq_zero.mp hsm).resolve_right hne
      linarith
    exact sub_eq_zero.mp (Prod.ext hfirst (sub_eq_zero.mpr hsecond))

end Analysis
end DifferentialGeometry
