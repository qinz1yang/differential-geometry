module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

theorem integral_exp_mul_deriv_eq
    (lam t : ℝ) {f f' : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : Continuous f') :
    -lam * (∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * f s) + f t =
      Real.exp (-lam * t) * f 0 +
        ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * f' s := by
  have hfcont : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  let g : ℝ → ℝ := fun s => Real.exp (-lam * (t - s)) * f s
  let g' : ℝ → ℝ := fun s =>
    lam * Real.exp (-lam * (t - s)) * f s +
      Real.exp (-lam * (t - s)) * f' s
  have hg : ∀ s, HasDerivAt g (g' s) s := by
    intro s
    have hlin : HasDerivAt (fun q : ℝ => -lam * (t - q)) lam s := by
      convert! ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-lam) using 1
      ring
    have hexp := hlin.exp
    convert! hexp.mul (hf s) using 1
    ring
  have hexpcont : Continuous (fun s : ℝ => Real.exp (-lam * (t - s))) := by
    fun_prop
  have hleft : Continuous
      (fun s : ℝ => lam * (Real.exp (-lam * (t - s)) * f s)) :=
    (hexpcont.mul hfcont).const_mul lam
  have hright : Continuous
      (fun s : ℝ => Real.exp (-lam * (t - s)) * f' s) :=
    hexpcont.mul hf'
  have hg' : Continuous g' := by
    unfold g'
    exact (hleft.add hright).congr fun s => by
      change lam * (Real.exp (-lam * (t - s)) * f s) +
          Real.exp (-lam * (t - s)) * f' s = _
      ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hg s) (hg'.intervalIntegrable 0 t)
  have hsplit :
      (∫ s in (0 : ℝ)..t, g' s) =
        lam * (∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * f s) +
          ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * f' s := by
    rw [show g' = fun s : ℝ =>
        lam * (Real.exp (-lam * (t - s)) * f s) +
          Real.exp (-lam * (t - s)) * f' s from by
      funext s
      simp only [g']
      ring]
    rw [intervalIntegral.integral_add
      (hleft.intervalIntegrable 0 t) (hright.intervalIntegrable 0 t),
      intervalIntegral.integral_const_mul]
  rw [hsplit] at hftc
  simp only [g] at hftc
  have hg_t : Real.exp (-lam * (t - t)) * f t = f t := by simp
  have hg_zero : Real.exp (-lam * (t - 0)) * f 0 = Real.exp (-lam * t) * f 0 := by
    ring_nf
  rw [hg_t, hg_zero] at hftc
  linarith only [hftc]

end Calculus
end Analysis
end DifferentialGeometry

end
