module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.LeastEigenvalue
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open Bundle _root_.DifferentialGeometry.Tensor0SBundle
open Filter Set
open scoped Manifold ContDiff _root_.Topology

namespace Perelman

structure AdmissiblePinchingFunction (Phi : Real → Real) : Prop where
  contDiff : ContDiff Real 1 Phi
  pos : ∀ s : Real, 0 < Phi s
  mono : Monotone Phi
  quotientAntitoneOn : AntitoneOn (fun s : Real => Phi s / s) (Set.Ioi 0)
  quotientTendsto : Tendsto (fun s : Real => Phi s / s) atTop (nhds 0)

def rescalePinchingFunction (Q : Real) (Phi : Real → Real) : Real → Real :=
  fun u => Q⁻¹ * Phi (Q * u)

theorem rescalePinchingFunction_div {Q : Real} (hQ : 0 < Q) (Phi : Real → Real)
    {u : Real} (hu : 0 < u) :
    rescalePinchingFunction Q Phi u / u = Phi (Q * u) / (Q * u) := by
  unfold rescalePinchingFunction
  field_simp

theorem AdmissiblePinchingFunction.rescale {Phi : Real → Real}
    (hPhi : AdmissiblePinchingFunction Phi) {Q : Real} (hQ : 0 < Q) :
    AdmissiblePinchingFunction (rescalePinchingFunction Q Phi) where
  contDiff := by
    unfold rescalePinchingFunction
    exact ContDiff.mul contDiff_const
      (ContDiff.comp hPhi.contDiff (ContDiff.mul contDiff_const contDiff_id))
  pos := fun u => mul_pos (inv_pos.mpr hQ) (hPhi.pos _)
  mono := by
    intro a b hab
    unfold rescalePinchingFunction
    have hle : Phi (Q * a) ≤ Phi (Q * b) := hPhi.mono (by nlinarith)
    have hinv : (0 : Real) ≤ Q⁻¹ := le_of_lt (inv_pos.mpr hQ)
    exact mul_le_mul_of_nonneg_left hle hinv
  quotientAntitoneOn := by
    intro a ha b hb hab
    have ha' : (0 : Real) < a := ha
    have hb' : (0 : Real) < b := hb
    dsimp only
    rw [rescalePinchingFunction_div hQ Phi ha', rescalePinchingFunction_div hQ Phi hb']
    exact hPhi.quotientAntitoneOn (by simpa using mul_pos hQ ha')
      (by simpa using mul_pos hQ hb') (by nlinarith)
  quotientTendsto := by
    have hmul : Tendsto (fun u : Real => Q * u) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hQ tendsto_id
    have hcomp : Tendsto (fun u : Real => Phi (Q * u) / (Q * u)) atTop (nhds 0) :=
      hPhi.quotientTendsto.comp hmul
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : Real)] with u hu
    exact (rescalePinchingFunction_div hQ Phi hu).symm

theorem AdmissiblePinchingFunction.rescale_le {Phi : ℝ → ℝ}
    (hPhi : AdmissiblePinchingFunction Phi) {Q : ℝ} (hQ : 1 ≤ Q) (u : ℝ) :
    rescalePinchingFunction Q Phi u ≤ Phi u := by
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  by_cases hu : 0 < u
  · have huQ : u ≤ Q * u := by nlinarith
    have hquot := hPhi.quotientAntitoneOn hu (mul_pos hQpos hu) huQ
    dsimp only at hquot
    rw [← rescalePinchingFunction_div hQpos Phi hu] at hquot
    exact (div_le_div_iff_of_pos_right hu).mp hquot
  · have hum : u ≤ 0 := le_of_not_gt hu
    have hQu : Q * u ≤ u := by nlinarith
    have hle : Phi (Q * u) ≤ Phi u := hPhi.mono hQu
    have hInv : Q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ
    calc
      rescalePinchingFunction Q Phi u = Q⁻¹ * Phi (Q * u) := rfl
      _ ≤ Q⁻¹ * Phi u := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hQpos.le)
      _ ≤ Phi u := by nlinarith [hPhi.pos u]

theorem exists_forall_rescalePinchingFunction_le {Phi : Real → Real}
    (hPhi : AdmissiblePinchingFunction Phi) {eps B : Real} (heps : 0 < eps) :
    ∃ Q0 : Real, 0 < Q0 ∧ ∀ Q : Real, Q0 ≤ Q → ∀ u : Real, u ∈ Set.Icc (0 : Real) B →
      rescalePinchingFunction Q Phi u ≤ eps := by
  have hB : (0 : Real) < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hPhi.quotientTendsto (eps / max B 1) (by positivity)
  refine ⟨max 1 (max N 1 / max B 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro Q hQ0 u hu
  have hQ1 : (1 : Real) ≤ Q := le_trans (le_max_left _ _) hQ0
  have hQpos : (0 : Real) < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hQB : N ≤ Q * max B 1 := by
    have h1 : max N 1 / max B 1 ≤ Q := le_trans (le_max_right _ _) hQ0
    have h2 : max N 1 ≤ Q * max B 1 := by
      rw [div_le_iff₀ hB] at h1
      linarith
    exact le_trans (le_max_left N 1) h2
  have hQBpos : (0 : Real) < Q * max B 1 := mul_pos hQpos hB
  have hdist := hN (Q * max B 1) hQB
  rw [Real.dist_eq, sub_zero] at hdist
  have hquot : Phi (Q * max B 1) / (Q * max B 1) < eps / max B 1 :=
    lt_of_abs_lt hdist
  have hle : Phi (Q * u) ≤ Phi (Q * max B 1) := by
    refine hPhi.mono ?_
    have hub : u ≤ max B 1 := le_trans hu.2 (le_max_left B 1)
    nlinarith
  have h1 : Phi (Q * max B 1) < eps / max B 1 * (Q * max B 1) := (div_lt_iff₀ hQBpos).mp hquot
  have h2 : eps / max B 1 * (Q * max B 1) = eps * Q := by
    field_simp
  rw [h2] at h1
  unfold rescalePinchingFunction
  rw [inv_mul_eq_div, div_le_iff₀ hQpos]
  linarith

end Perelman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

namespace Perelman

section Rescaling

variable [IsManifold I 1 M]

end Rescaling

end Perelman

end DifferentialGeometry.RicciFlow
