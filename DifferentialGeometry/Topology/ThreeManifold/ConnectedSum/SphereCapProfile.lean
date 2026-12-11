module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import DifferentialGeometry.Analysis.Calculus.IntervalIntegralMonotonicity

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.ConnectedSum

def capWeight (ρ : ℝ) : ℝ := Real.smoothTransition (4 * (ρ - 3 / 2))

def capDensity (ρ : ℝ) : ℝ :=
  (1 - capWeight ρ) * (2 - ρ)⁻¹ + capWeight ρ * ρ⁻¹

def capRadius (ρ : ℝ) : ℝ := Real.exp (-(∫ s in (1 : ℝ)..ρ, capDensity s))

lemma capWeight_of_le {ρ : ℝ} (h : ρ ≤ 3 / 2) : capWeight ρ = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  linarith

lemma capWeight_of_le' {ρ : ℝ} (h : 7 / 4 ≤ ρ) : capWeight ρ = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith

lemma capWeight_nonneg (ρ : ℝ) : 0 ≤ capWeight ρ := Real.smoothTransition.nonneg _

lemma capWeight_le_one (ρ : ℝ) : capWeight ρ ≤ 1 := Real.smoothTransition.le_one _

lemma capWeight_lt_one {ρ : ℝ} (h : ρ < 7 / 4) : capWeight ρ < 1 := by
  apply Real.smoothTransition.lt_one_of_lt_one
  linarith

lemma capWeight_contDiff : ContDiff ℝ ∞ capWeight :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

lemma capDensity_of_le {ρ : ℝ} (h : ρ ≤ 3 / 2) : capDensity ρ = (2 - ρ)⁻¹ := by
  rw [capDensity, capWeight_of_le h]; ring

lemma capDensity_of_le' {ρ : ℝ} (h : 7 / 4 ≤ ρ) : capDensity ρ = ρ⁻¹ := by
  rw [capDensity, capWeight_of_le' h]; ring

lemma capDensity_pos' (ρ : ℝ) : 0 < capDensity ρ := by
  rcases lt_or_ge ρ (3 / 2) with h₁ | h₁
  · rw [capDensity_of_le (le_of_lt h₁)]
    exact inv_pos.mpr (by linarith)
  rcases lt_or_ge ρ (7 / 4) with h₂ | h₂
  · have hw : capWeight ρ < 1 := capWeight_lt_one h₂
    have hw0 : 0 ≤ capWeight ρ := capWeight_nonneg ρ
    have h2ρ : 0 < 2 - ρ := by linarith
    have h1' : (1 - capWeight ρ) * (2 - ρ)⁻¹ > 0 := mul_pos (by linarith) (inv_pos.mpr h2ρ)
    have h2' : 0 ≤ capWeight ρ * ρ⁻¹ := mul_nonneg hw0 (inv_nonneg.mpr (by linarith))
    rw [capDensity]
    linarith
  · rw [capDensity_of_le' h₂]
    exact inv_pos.mpr (by linarith)

lemma capRadius_one : capRadius 1 = 1 := by
  rw [capRadius, intervalIntegral.integral_same, neg_zero, Real.exp_zero]

lemma capRadius_pos (ρ : ℝ) : 0 < capRadius ρ := by
  rw [capRadius]; exact Real.exp_pos _

lemma capRadius_of_le {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ 3 / 2) : capRadius ρ = 2 - ρ := by
  have hcongr : (∫ s in (1 : ℝ)..ρ, capDensity s) = ∫ s in (1 : ℝ)..ρ, (2 - s)⁻¹ := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc (1 : ℝ) ρ := by simpa [uIcc_of_le h1] using hs
    exact capDensity_of_le (by linarith [hs'.2])
  have hderiv : ∀ s ∈ uIcc (1 : ℝ) ρ,
      HasDerivAt ((-Real.log) ∘ (fun x : ℝ => (2:ℝ) - x)) ((2 - s)⁻¹) s := by
    intro s hs
    have hs' : s ∈ Icc (1 : ℝ) ρ := by simpa [uIcc_of_le h1] using hs
    have h0 : (2 - s) ≠ 0 := by linarith [hs'.2]
    have h1' : HasDerivAt (fun x : ℝ => (2:ℝ) - x) (-1) s := (hasDerivAt_id s).const_sub 2
    exact ((Real.hasDerivAt_log h0).comp s h1').neg.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun s : ℝ => (2 - s)⁻¹) volume 1 ρ := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀
    · fun_prop
    · intro s hs
      have hs' : s ∈ Icc (1 : ℝ) ρ := by simpa [uIcc_of_le h1] using hs
      linarith [hs'.2]
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [capRadius, hcongr, hval]
  simp only [Function.comp_apply, Pi.neg_apply]
  have hlog : Real.log (2 - 1) = 0 := by norm_num
  rw [hlog]
  have harg : -(-Real.log (2 - ρ) - -0) = Real.log (2 - ρ) := by ring
  rw [harg, Real.exp_log]
  linarith

lemma contDiffOn_capDensity : ContDiffOn ℝ ∞ capDensity (Ioi 0) := by
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  rcases lt_or_ge x 2 with hx2 | hx2
  · have hxmem : x ∈ Iio ((x + 2) / 2) := by change x < (x + 2) / 2; linarith
    refine ⟨Iio ((x + 2) / 2), isOpen_Iio, hxmem, ?_⟩
    change ContDiffOn ℝ ∞ (fun y : ℝ => (1 - capWeight y) * (2 - y)⁻¹ + capWeight y * y⁻¹)
      (Ioi 0 ∩ Iio ((x + 2) / 2))
    refine ContDiffOn.add ?_ ?_
    · refine ContDiffOn.mul ?_ ?_
      · exact contDiffOn_const.sub capWeight_contDiff.contDiffOn
      · refine ContDiffOn.inv ?_ ?_
        · fun_prop
        · intro y hy
          have hy2 : y < (x + 2) / 2 := hy.2
          linarith
    · refine ContDiffOn.mul capWeight_contDiff.contDiffOn ?_
      refine ContDiffOn.inv ?_ ?_
      · fun_prop
      · intro y hy
        have hy1 : (0 : ℝ) < y := hy.1
        linarith
  · have hxmem : x ∈ Ioi (7 / 4 : ℝ) := by change (7 : ℝ) / 4 < x; linarith
    refine ⟨Ioi (7 / 4 : ℝ), isOpen_Ioi, hxmem, ?_⟩
    have hcongr : ∀ y ∈ Ioi (0 : ℝ) ∩ Ioi (7 / 4 : ℝ), capDensity y = y⁻¹ := fun y hy =>
      capDensity_of_le' (le_of_lt hy.2)
    refine ContDiffOn.congr ?_ hcongr
    exact contDiffOn_id.inv (fun y hy => by
      have hy2 : (7 : ℝ) / 4 < y := hy.2
      have hpos : (0 : ℝ) < y := by linarith
      exact ne_of_gt hpos)

lemma capRadius_strictAntiOn : StrictAntiOn capRadius (Ici 1) := by
  have h := (DifferentialGeometry.Analysis.strictAntiOn_exp_neg_intervalIntegral
    (f := capDensity) (a := 1)
    (contDiffOn_capDensity.continuousOn.mono (fun y hy => by
      have hy' : (1 : ℝ) ≤ y := hy
      change (0 : ℝ) < y
      linarith))
    (fun y _ => capDensity_pos' y)).1
  exact h

lemma capRadius_le_one {ρ : ℝ} (h : 1 ≤ ρ) : capRadius ρ ≤ 1 := by
  have h := (DifferentialGeometry.Analysis.strictAntiOn_exp_neg_intervalIntegral
    (f := capDensity) (a := 1)
    (contDiffOn_capDensity.continuousOn.mono (fun y hy => by
      have hy' : (1 : ℝ) ≤ y := hy
      change (0 : ℝ) < y
      linarith))
    (fun y _ => capDensity_pos' y)).2 h
  exact h.2

lemma capRadius_lt_one {ρ : ℝ} (h : 1 < ρ) : capRadius ρ < 1 := by
  have h1 : capRadius ρ < capRadius 1 := capRadius_strictAntiOn (le_refl (1 : ℝ)) (le_of_lt h) h
  rwa [capRadius_one] at h1

lemma capRadius_injOn : InjOn capRadius (Ici 1) := capRadius_strictAntiOn.injOn

end DifferentialGeometry.Topology.ThreeManifold.ConnectedSum
