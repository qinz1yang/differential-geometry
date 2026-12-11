module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public section

section

open Set MeasureTheory Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Integration.IntervalIntegral

theorem hasDerivWithinAt_of_integral_equation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T : ℝ} (f q : ℝ → X)
    (hq : ContinuousOn q (Icc 0 T))
    (hint : ∀ t ∈ Icc 0 T, IntervalIntegrable q volume 0 t ∧
      f t = f 0 + ∫ s in 0..t, q s) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt f (q t) (Icc 0 T) t := by
  intro t ht
  let _ : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hm : StronglyMeasurableAtFilter q (𝓝[Icc 0 T] t) volume :=
    ⟨Icc 0 T, self_mem_nhdsWithin, hq.aestronglyMeasurable measurableSet_Icc⟩
  have hd : HasDerivWithinAt (fun z => f 0 + ∫ s in 0..z, q s) (q t) (Icc 0 T) t :=
    (intervalIntegral.integral_hasDerivWithinAt_right (hint t ht).1 hm (hq t ht)).const_add _
  exact hd.congr (fun s hs => (hint s hs).2) (hint t ht).2

theorem hasDerivWithinAt_of_joint_integral_equation
    {X Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {T : ℝ} (f q : ℝ → X → Y) (f₀ : X → Y)
    (hinit : ∀ x, f 0 x = f₀ x)
    (hq : ContinuousOn (Function.uncurry q) (Icc 0 T ×ˢ univ))
    (hint : ∀ x t, t ∈ Icc 0 T → IntervalIntegrable (fun s => q s x) volume 0 t ∧
      f t x = f₀ x + ∫ s in 0..t, q s x) :
    ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => f s x) (q t x) (Icc 0 T) t := by
  intro t ht x
  have hslice : ContinuousOn (fun s => q s x) (Icc 0 T) :=
    hq.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨hs, mem_univ _⟩)
  apply hasDerivWithinAt_of_integral_equation (fun s => f s x) (fun s => q s x) hslice _ t ht
  intro s hs
  obtain ⟨hi, heq⟩ := hint x s hs
  refine ⟨hi, ?_⟩
  rw [hinit]
  exact heq

end DifferentialGeometry.Analysis.Integration.IntervalIntegral
