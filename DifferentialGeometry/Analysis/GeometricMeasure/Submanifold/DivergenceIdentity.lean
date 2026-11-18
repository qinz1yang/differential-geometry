/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Submanifold.TangentSpace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Algebra.Module.Determinant
@[expose] public section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace DifferentialGeometry.Analysis.GeometricMeasure.Submanifold
open DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula
local notation "Rn" n:max => EuclideanSpace ℝ (Fin n)
noncomputable section

private noncomputable def tangentSpaceT {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (y : E) : Submodule ℝ E :=
  Submodule.span ℝ {v : E | ∃ γ : ℝ → E, ContDiffOn ℝ 1 γ (Ioo (-1) 1) ∧
    MapsTo γ (Ioo (-1) 1) M ∧ γ 0 = y ∧ HasDerivAt γ v 0}

private noncomputable def tangentProjectionT {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : Set E) (y : E) : E →L[ℝ] E :=
  (tangentSpaceT M y).starProjection

private noncomputable def normalPartT {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (y v : E) : E :=
  v - tangentProjectionT M y v

private noncomputable def tangentFrameT {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (y : E) :
    Fin (Module.finrank ℝ (tangentSpaceT M y)) → E :=
  fun i ↦ ((stdOrthonormalBasis ℝ (tangentSpaceT M y)) i : E)

private noncomputable def tangentialDivergenceT {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : Set E) (X : E → E) (y : E) : ℝ :=
  ∑ i, inner ℝ (tangentFrameT M y i) (fderiv ℝ X y (tangentFrameT M y i))

private noncomputable def secondFundamentalFormT {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : Set E) (y τ η : E) : E :=
  fderivWithin ℝ (tangentProjectionT M) M y τ η

private noncomputable def meanCurvatureT {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (y : E) : E :=
  ∑ i, secondFundamentalFormT M y (tangentFrameT M y i) (tangentFrameT M y i)

private theorem tangentSpace_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Set E} {y : E} (hy : y ∈ M) :
    tangentSpaceT M y =
      _root_.DifferentialGeometry.Analysis.GeometricMeasure.Submanifold.tangentSpace M y hy := rfl

private theorem tangentProjection_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Set E} {y : E} (hy : y ∈ M) :
    tangentProjectionT M y =
      _root_.DifferentialGeometry.Analysis.GeometricMeasure.Submanifold.tangentProjection M y hy := rfl

private theorem areaJacobian_eq_normDet {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (ψ : E → F) (x : E) :
    areaJacobian ψ x = (fderiv ℝ ψ x).normDet := rfl

private theorem areaJacobian_sq_eq_det_adjoint_comp {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (ψ : E → F) (x : E) :
    areaJacobian ψ x ^ 2 =
      (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x).det := by
  rw [areaJacobian_eq_normDet]
  have h := ContinuousLinearMap.normDet_sq (fderiv ℝ ψ x)
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using h

private theorem areaJacobian_eq_sqrt_det_adjoint_comp {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (ψ : E → F) (x : E) :
    areaJacobian ψ x =
      Real.sqrt ((ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x).det) := by
  rw [areaJacobian_eq_normDet]
  have h := ContinuousLinearMap.normDet_sq (fderiv ℝ ψ x)
  rw [show ((ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x).det) =
      ((fderiv ℝ ψ x).toLinearMap.normDet) ^ 2 by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using h.symm]
  exact (Real.sqrt_sq (fderiv ℝ ψ x).toLinearMap.normDet_nonneg).symm

noncomputable def normalPart {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (y : E) (hy : y ∈ M) (v : E) : E :=
  v - tangentProjection M y hy v

noncomputable def tangentFrame {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (y : E) (hy : y ∈ M) :
    Fin (Module.finrank ℝ (tangentSpace M y hy)) → E :=
  fun i ↦ ((stdOrthonormalBasis ℝ (tangentSpace M y hy)) i : E)

noncomputable def tangentialDivergence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : Set E) (X : E → E) (y : E)
    (hy : y ∈ M) : ℝ :=
  ∑ i, inner ℝ (tangentFrame M y hy i) (fderiv ℝ X y (tangentFrame M y hy i))

noncomputable def secondFundamentalForm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : Set E) (y : E) (_hy : y ∈ M) (τ η : E) : E := by
  classical
  exact fderivWithin ℝ (fun z ↦ if h : z ∈ M then tangentProjection M z h else 0) M y τ η

noncomputable def meanCurvature {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (y : E) (hy : y ∈ M) : E :=
  ∑ i, secondFundamentalForm M y hy (tangentFrame M y hy i) (tangentFrame M y hy i)

private theorem tangentProjection_eq_tangentProjectionT {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Set E} {y : E} (hy : y ∈ M) :
    tangentProjection M y hy = tangentProjectionT M y := rfl

private theorem normalPart_eq_normalPartT {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Set E} {y : E} (hy : y ∈ M) (v : E) :
    normalPart M y hy v = normalPartT M y v := rfl

private theorem tangentFrame_eq_tangentFrameT {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Set E} {y : E} (hy : y ∈ M) :
    tangentFrame M y hy = tangentFrameT M y := rfl

private theorem tangentialDivergence_eq_tangentialDivergenceT {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Set E} {y : E} (hy : y ∈ M) (X : E → E) :
    tangentialDivergence M X y hy = tangentialDivergenceT M X y := rfl

private theorem secondFundamentalForm_eq_secondFundamentalFormT {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Set E} {y : E} (hy : y ∈ M) (τ η : E) :
    secondFundamentalForm M y hy τ η = secondFundamentalFormT M y τ η := by
  classical
  have h : ∀ z ∈ M, (fun w : E ↦ if h : w ∈ M then tangentProjection M w h else 0) z
      = tangentProjectionT M z := by
    intro z hz
    beta_reduce
    simp only [dite_eq_left hz]
    exact tangentProjection_eq_tangentProjectionT hz
  rw [secondFundamentalForm, secondFundamentalFormT,
    fderivWithin_congr h (h y hy)]

private theorem meanCurvature_eq_meanCurvatureT {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Set E} {y : E} (hy : y ∈ M) :
    meanCurvature M y hy = meanCurvatureT M y := by
  simp only [meanCurvature, meanCurvatureT, secondFundamentalForm_eq_secondFundamentalFormT hy,
    tangentFrame_eq_tangentFrameT hy]
  rfl

noncomputable def initialVelocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : ℝ → E → E) (x : E) : E :=
  deriv (fun t ↦ φ t x) 0

noncomputable def initialAcceleration {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : ℝ → E → E) (x : E) : E :=
  deriv (fun t ↦ deriv (fun s ↦ φ s x) t) 0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def secondVariationIntegrand (M : Set E) (φ : ℝ → E → E) (y : E) (hy : y ∈ M) : ℝ :=
  let X := initialVelocity φ
  let τ := tangentFrame M y hy
  tangentialDivergence M (initialAcceleration φ) y hy + tangentialDivergence M X y hy ^ 2 +
    ∑ i, ‖normalPart M y hy (fderiv ℝ X y (τ i))‖ ^ 2 -
    ∑ i, ∑ j, inner ℝ (τ i) (fderiv ℝ X y (τ j)) * inner ℝ (τ j) (fderiv ℝ X y (τ i))

noncomputable def stableSecondVariationIntegrand (M : Set E) (φ : ℝ → E → E) (y : E)
    (hy : y ∈ M) : ℝ :=
  let X := initialVelocity φ
  let τ := tangentFrame M y hy
  ∑ i, ‖normalPart M y hy (fderiv ℝ X y (τ i))‖ ^ 2 -
    ∑ i, ∑ j, inner ℝ (X y) (secondFundamentalForm M y hy (τ i) (τ j)) ^ 2

private noncomputable def secondVariationIntegrandT (M : Set E) (φ : ℝ → E → E) (y : E) : ℝ :=
  let X := initialVelocity φ
  let τ := tangentFrameT M y
  tangentialDivergenceT M (initialAcceleration φ) y + tangentialDivergenceT M X y ^ 2 +
    ∑ i, ‖normalPartT M y (fderiv ℝ X y (τ i))‖ ^ 2 -
    ∑ i, ∑ j, inner ℝ (τ i) (fderiv ℝ X y (τ j)) * inner ℝ (τ j) (fderiv ℝ X y (τ i))

private noncomputable def stableSecondVariationIntegrandT (M : Set E) (φ : ℝ → E → E) (y : E) : ℝ :=
  let X := initialVelocity φ
  let τ := tangentFrameT M y
  ∑ i, ‖normalPartT M y (fderiv ℝ X y (τ i))‖ ^ 2 -
    ∑ i, ∑ j, inner ℝ (X y) (secondFundamentalFormT M y (τ i) (τ j)) ^ 2

omit [MeasurableSpace E] [BorelSpace E] in
private theorem secondVariationIntegrand_eq_secondVariationIntegrandT {M : Set E} {φ : ℝ → E → E} {y : E}
    (hy : y ∈ M) : secondVariationIntegrand M φ y hy = secondVariationIntegrandT M φ y := rfl

omit [MeasurableSpace E] [BorelSpace E] in
private theorem stableSecondVariationIntegrand_eq_stableSecondVariationIntegrandT {M : Set E}
    {φ : ℝ → E → E} {y : E} (hy : y ∈ M) :
    stableSecondVariationIntegrand M φ y hy = stableSecondVariationIntegrandT M φ y := by
  simp only [stableSecondVariationIntegrand, stableSecondVariationIntegrandT,
    secondFundamentalForm_eq_secondFundamentalFormT hy, normalPart_eq_normalPartT hy,
    tangentFrame_eq_tangentFrameT hy]
  rfl

end
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
private theorem euclidean_setIntegral_trace_fderiv_eq_zero : ∀ (n : ℕ) (V Q : Set (Rn n)) (w : Rn n → Rn n), IsOpen V → IsCompact Q → Q ⊆ V → ContDiffOn ℝ 1 w V → (∀ x ∈ V, x ∉ Q → w x = 0) → ∫ x in V, LinearMap.trace ℝ (Rn n) (fderiv ℝ w x).toLinearMap = 0 := by
  intro n V Q w hV hQ hQV hw hw0
  let W : Rn n → Rn n := V.indicator w
  have hWV : ∀ x ∈ V, W =ᶠ[𝓝 x] w := fun x hx ↦
    Filter.eventuallyEq_of_mem (hV.mem_nhds hx) fun y hy ↦ indicator_of_mem hy w
  have hWQ : ∀ x ∉ Q, W =ᶠ[𝓝 x] fun _ ↦ 0 := fun x hx ↦
    Filter.eventuallyEq_of_mem (hQ.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦ by
      by_cases hyV : y ∈ V
      · simp [W, hyV, hw0 y hyV hy]
      · simp [W, hyV]
  have hWc : ContDiff ℝ 1 W := contDiff_iff_contDiffAt.2 fun x ↦ by
    by_cases hx : x ∈ V
    · exact (hw.contDiffAt (hV.mem_nhds hx)).congr_of_eventuallyEq (hWV x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (hWQ x fun hxQ ↦ hx (hQV hxQ))
  have hWs : HasCompactSupport W := HasCompactSupport.intro hQ fun x hx ↦ (hWQ x hx).self_of_nhds
  have hDV : ∀ x ∈ V, fderiv ℝ W x = fderiv ℝ w x := fun x hx ↦ (hWV x hx).fderiv_eq
  have hDQ : ∀ x ∉ Q, fderiv ℝ W x = 0 := fun x hx ↦ by
    rw [(hWQ x hx).fderiv_eq]
    simp
  have h6a : ∫ x in V, LinearMap.trace ℝ (Rn n) (fderiv ℝ w x).toLinearMap
      = ∫ x in V, LinearMap.trace ℝ (Rn n) (fderiv ℝ W x).toLinearMap :=
    setIntegral_congr_fun hV.measurableSet fun x hx ↦ by rw [hDV x hx]
  have h6b : ∫ x in V, LinearMap.trace ℝ (Rn n) (fderiv ℝ W x).toLinearMap
      = ∫ x, LinearMap.trace ℝ (Rn n) (fderiv ℝ W x).toLinearMap :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hDQ x fun hxQ ↦ hx (hQV hxQ)]
      simp
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h8 : ∀ x, LinearMap.trace ℝ (Rn n) (fderiv ℝ W x).toLinearMap
      = ∑ i, inner ℝ (b i) (fderiv ℝ W x (b i)) := fun x ↦ by
    rw [LinearMap.trace_eq_sum_inner _ b]
    rfl
  have h9 : ∀ i, Integrable (fun x ↦ inner ℝ (b i) (fderiv ℝ W x (b i))) := fun i ↦
    Continuous.integrable_of_hasCompactSupport
      (continuous_const.inner ((hWc.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      ((hWs.fderiv_apply ℝ (b i)).comp_left (g := fun y : Rn n ↦ inner ℝ (b i) y)
        (inner_zero_right _))
  have h10 : ∀ i, ∫ x, inner ℝ (b i) (fderiv ℝ W x (b i)) = 0 := fun i ↦ by
    let g : Rn n → ℝ := fun y ↦ inner ℝ (b i) (W y)
    have hgc : ContDiff ℝ 1 g := (innerSL ℝ (b i)).contDiff.comp hWc
    have hgs : HasCompactSupport g :=
      hWs.comp_left (g := fun y : Rn n ↦ inner ℝ (b i) y) (inner_zero_right _)
    obtain ⟨L, hL⟩ := hgc.lipschitzWith_of_hasCompactSupport hgs one_ne_zero
    have hibp := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume)
      (LipschitzWith.const (α := Rn n) (1 : ℝ)) hL hgs (b i)
    have hd : ∀ x, lineDeriv ℝ g x (-b i) = -inner ℝ (b i) (fderiv ℝ W x (b i)) := fun x ↦ by
      have hx : HasFDerivAt g ((innerSL ℝ (b i)).comp (fderiv ℝ W x)) x :=
        (innerSL ℝ (b i)).hasFDerivAt.comp x ((hWc.differentiable one_ne_zero) x).hasFDerivAt
      rw [hx.differentiableAt.lineDeriv_eq_fderiv, hx.fderiv]
      simp
    have h0 : ∀ x, lineDeriv ℝ (fun _ : Rn n ↦ (1 : ℝ)) x (b i) = 0 := fun x ↦ by
      simp [lineDeriv]
    simp only [h0, zero_mul, integral_zero, hd, mul_one, integral_neg] at hibp
    exact neg_eq_zero.1 hibp.symm
  rw [h6a, h6b]
  simp_rw [h8]
  rw [integral_finsetSum _ fun i _ ↦ h9 i]
  exact Finset.sum_eq_zero fun i _ ↦ h10 i
private theorem chart_setIntegral_eq_zero_of_trace_fderiv_eq : ∀ (n N : ℕ) (r : ℕ∞) (M : Set (Rn N)) (V : Set (Rn n)) (W K : Set (Rn N)) (ψ : Rn n → Rn N) (g : Rn N → ℝ) (w : Rn n → Rn n), 1 ≤ r → IsLocalParametrization r M V W ψ → MeasurableSet M → IsCompact K → K ⊆ W → (∀ y ∈ M, y ∉ K → g y = 0) → ContDiffOn ℝ 1 w V → (∀ x ∈ V, ψ x ∉ K → w x = 0) → (∀ x ∈ V, LinearMap.trace ℝ (Rn n) (fderiv ℝ w x).toLinearMap = areaJacobian ψ x * g (ψ x)) → ∫ y in M, g y ∂μHE[n] = 0 := by
  classical
  have area : ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
      [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      (s : Set E) (Φ : E → F), MeasurableSet s → (∀ x ∈ s, DifferentiableAt ℝ Φ x) →
      (∀ x ∈ s, Function.Injective (fderiv ℝ Φ x)) → InjOn Φ s → ∀ h : F → ℝ,
      ∫ y in Φ '' s, h y ∂μHE[Module.finrank ℝ E] =
        ∫ x in s, (fderiv ℝ Φ x).toLinearMap.normDet * h (Φ x) := by
    intro E F _ _ _ _ _ _ _ _ _ _ s Φ hs hΦ hregΦ hinjΦ h
    have hcontJ : Continuous (fun L : E →L[ℝ] F ↦ L.toLinearMap.normDet) := by
      have heq : (fun L : E →L[ℝ] F ↦ L.toLinearMap.normDet) =
          fun L ↦ Real.sqrt ((L.adjoint ∘L L).det) := by
        funext L
        rw [← L.normDet_sq]
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using
          (Real.sqrt_sq L.toLinearMap.normDet_nonneg).symm
      rw [heq]
      exact Real.continuous_sqrt.comp
        (ContinuousLinearMap.continuous_det.comp
          (Continuous.clm_comp ContinuousLinearMap.adjoint.continuous continuous_id))
    have himage_le : ∀ (φ γ : E → F) (t : Set E) (K : ℝ≥0), InjOn γ t →
        (∀ x ∈ t, ∀ y ∈ t, dist (φ x) (φ y) ≤ K * dist (γ x) (γ y)) →
        μHE[Module.finrank ℝ E] (φ '' t) ≤
          (K : ℝ≥0∞) ^ Module.finrank ℝ E * μHE[Module.finrank ℝ E] (γ '' t) := by
      intro φ γ t K hγ hφγ
      have hh : LipschitzOnWith K (φ ∘ Function.invFunOn γ t) (γ '' t) := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        simpa only [Function.comp_apply, hγ.leftInvOn_invFunOn hx,
          hγ.leftInvOn_invFunOn hy] using hφγ x hx y hy
      have himage : (φ ∘ Function.invFunOn γ t) '' (γ '' t) = φ '' t := by
        rw [image_comp, hγ.invFunOn_image Subset.rfl]
      simpa only [himage] using
        LipschitzOnWith.euclideanHausdorffMeasure_image_le (Module.finrank ℝ E) hh
    have happrox_upper : ∀ (φ : E → F) (L : E →L[ℝ] F) (t : Set E) (δ K : ℝ≥0),
        ApproximatesLinearOn φ L t δ → AntilipschitzWith K L →
        μHE[Module.finrank ℝ E] (φ '' t) ≤ ((1 + δ * K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E *
          (ENNReal.ofReal L.toLinearMap.normDet * volume t) := by
      intro φ L t δ K hf hL
      rw [← L.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume]
      apply himage_le φ L t _ hL.injective.injOn
      intro x hx y hy
      have hb : ‖x - y‖ ≤ K * ‖L x - L y‖ := by
        simpa only [dist_eq_norm] using hL.le_mul_dist x y
      have herror : ‖φ x - φ y - (L x - L y)‖ ≤ (δ : ℝ) * K * ‖L x - L y‖ := by
        calc
          _ ≤ δ * ‖x - y‖ := by simpa only [map_sub] using hf x hx y hy
          _ ≤ δ * (K * ‖L x - L y‖) := mul_le_mul_of_nonneg_left hb δ.2
          _ = _ := by ring
      simp only [dist_eq_norm, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul]
      calc
        ‖φ x - φ y‖ ≤ ‖φ x - φ y - (L x - L y)‖ + ‖L x - L y‖ := norm_le_norm_sub_add _ _
        _ ≤ (δ : ℝ) * K * ‖L x - L y‖ + ‖L x - L y‖ := add_le_add herror le_rfl
        _ = (1 + (δ : ℝ) * K) * ‖L x - L y‖ := by ring
    have happrox_lower : ∀ (φ : E → F) (L : E →L[ℝ] F) (t : Set E) (δ K : ℝ≥0),
        ApproximatesLinearOn φ L t δ → AntilipschitzWith K L → δ * K < 1 →
        ENNReal.ofReal L.toLinearMap.normDet * volume t ≤
          (((1 - δ * K)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E *
            μHE[Module.finrank ℝ E] (φ '' t) := by
      intro φ L t δ K hf hL hδ
      have hδR : (δ : ℝ) * K < 1 := hδ
      have hdist : ∀ x ∈ t, ∀ y ∈ t, dist (L x) (L y) ≤
          ((1 - δ * K)⁻¹ : ℝ≥0) * dist (φ x) (φ y) := by
        intro x hx y hy
        have hb : ‖x - y‖ ≤ K * ‖L x - L y‖ := by
          simpa only [dist_eq_norm] using hL.le_mul_dist x y
        have herror : ‖φ x - φ y - (L x - L y)‖ ≤ (δ : ℝ) * K * ‖L x - L y‖ := by
          calc
            _ ≤ δ * ‖x - y‖ := by simpa only [map_sub] using hf x hx y hy
            _ ≤ δ * (K * ‖L x - L y‖) := mul_le_mul_of_nonneg_left hb δ.2
            _ = _ := by ring
        have htriangle : ‖L x - L y‖ ≤ ‖φ x - φ y‖ + ‖φ x - φ y - (L x - L y)‖ := by
          simpa only [norm_sub_rev, add_comm] using
            (norm_le_norm_sub_add (L x - L y) (φ x - φ y))
        simp only [dist_eq_norm, NNReal.coe_inv, NNReal.coe_sub hδ.le, NNReal.coe_one,
          NNReal.coe_mul, inv_mul_eq_div]
        apply (le_div_iff₀ (sub_pos.mpr hδR)).mpr
        nlinarith
      have hφinj : InjOn φ t := by
        intro x hx y hy hxy
        apply hL.injective
        apply dist_le_zero.mp
        simpa only [hxy, dist_self, mul_zero] using hdist x hx y hy
      rw [← L.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume]
      exact himage_le L φ t _ hφinj hdist
    have hradius : ∀ L : E →L[ℝ] F, Function.Injective L → ∀ q : ℝ≥0, 1 < q →
        ∃ δ : ℝ≥0, 0 < δ ∧
          (∀ B : E →L[ℝ] F, ‖B - L‖ ≤ δ →
            ENNReal.ofReal B.toLinearMap.normDet ≤ q * ENNReal.ofReal L.toLinearMap.normDet ∧
            ENNReal.ofReal L.toLinearMap.normDet ≤ q * ENNReal.ofReal B.toLinearMap.normDet) ∧
          (∀ (t : Set E) (φ : E → F), ApproximatesLinearOn φ L t δ →
            μHE[Module.finrank ℝ E] (φ '' t) ≤
                q * (ENNReal.ofReal L.toLinearMap.normDet * volume t) ∧
              ENNReal.ofReal L.toLinearMap.normDet * volume t ≤
                q * μHE[Module.finrank ℝ E] (φ '' t)) := by
      intro L hL q hq
      obtain ⟨δ₀, hδ₀, harea⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (t : Set E) (φ : E → F),
          ApproximatesLinearOn φ L t δ →
          μHE[Module.finrank ℝ E] (φ '' t) ≤
              q * (ENNReal.ofReal L.toLinearMap.normDet * volume t) ∧
            ENNReal.ofReal L.toLinearMap.normDet * volume t ≤
              q * μHE[Module.finrank ℝ E] (φ '' t) := by
        obtain ⟨K, _, hK⟩ :=
          L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hL)
        have hsmall : ∀ᶠ δ : ℝ≥0 in 𝓝 0, δ * K < 1 :=
          (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const (by simp)
        have hupper : ∀ᶠ δ : ℝ≥0 in 𝓝 0, (1 + δ * K) ^ Module.finrank ℝ E < q :=
          ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow _).eventually_lt
            continuousAt_const (by simpa using hq)
        have hlower : ∀ᶠ δ : ℝ≥0 in 𝓝 0, ((1 - δ * K)⁻¹) ^ Module.finrank ℝ E < q := by
          apply ContinuousAt.eventually_lt _ continuousAt_const (by simpa using hq)
          apply ContinuousAt.pow
          apply ContinuousAt.inv₀
          · exact continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
          · simp
        have hevent : ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, 0 < δ ∧ δ * K < 1 ∧
            (1 + δ * K) ^ Module.finrank ℝ E < q ∧ ((1 - δ * K)⁻¹) ^ Module.finrank ℝ E < q := by
          filter_upwards [self_mem_nhdsWithin, hsmall.filter_mono nhdsWithin_le_nhds,
            hupper.filter_mono nhdsWithin_le_nhds, hlower.filter_mono nhdsWithin_le_nhds]
            with δ hδ hsmall hupper hlower
          exact ⟨hδ, hsmall, hupper, hlower⟩
        obtain ⟨δ, hδ, hδsmall, hδupper, hδlower⟩ := hevent.exists
        refine ⟨δ, hδ, fun t φ hf ↦ ⟨?_, ?_⟩⟩
        · refine (happrox_upper φ L t δ K hf hK).trans ?_
          gcongr
          exact_mod_cast hδupper.le
        · refine (happrox_lower φ L t δ K hf hK hδsmall).trans ?_
          gcongr
          exact_mod_cast hδlower.le
      have hJ : 0 < L.toLinearMap.normDet := by
        apply lt_of_le_of_ne L.toLinearMap.normDet_nonneg
        exact Ne.symm ((L.toLinearMap.normDet_ne_zero_tfae.out 5 1).mp hL)
      have hqR : (1 : ℝ) < q := hq
      have hmul : L.toLinearMap.normDet < (q : ℝ) * L.toLinearMap.normDet := by nlinarith
      have hnear : ∀ᶠ B : E →L[ℝ] F in 𝓝 L,
          B.toLinearMap.normDet < (q : ℝ) * L.toLinearMap.normDet ∧
            L.toLinearMap.normDet < (q : ℝ) * B.toLinearMap.normDet :=
        (hcontJ.continuousAt.eventually_lt continuousAt_const hmul).and
          (continuousAt_const.eventually_lt (continuousAt_const.mul hcontJ.continuousAt) hmul)
      obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp hnear
      let δ₁ : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
      refine ⟨min δ₀ δ₁, lt_min hδ₀ (half_pos hε), ?_, ?_⟩
      · intro B hB
        have hdist : dist B L < ε := by
          rw [dist_eq_norm]
          exact hB.trans_lt (lt_of_le_of_lt (by exact_mod_cast min_le_right δ₀ δ₁)
            (half_lt_self hε))
        obtain ⟨hupper, hlower⟩ := hnear hdist
        constructor
        · simpa only [ENNReal.ofReal_mul (NNReal.coe_nonneg q), ENNReal.ofReal_coe_nnreal] using
            ENNReal.ofReal_le_ofReal hupper.le
        · simpa only [ENNReal.ofReal_mul (NNReal.coe_nonneg q), ENNReal.ofReal_coe_nnreal] using
            ENNReal.ofReal_le_ofReal hlower.le
      · intro t φ hf
        exact harea t φ (hf.mono_num (min_le_left _ _))
    have hderiv_ctrl : ∀ (t : Set E) (A : E →L[ℝ] F) (δ : ℝ≥0), ApproximatesLinearOn Φ A t δ →
        MeasurableSet t → (∀ x ∈ t, HasFDerivWithinAt Φ (fderiv ℝ Φ x) t x) →
        ∀ᵐ x ∂(volume : Measure E).restrict t, ‖fderiv ℝ Φ x - A‖₊ ≤ δ := by
      intro t A δ hf ht hf'
      open scoped Pointwise in
      filter_upwards [Besicovitch.ae_tendsto_measure_inter_div (volume : Measure E) t,
        ae_restrict_mem ht]
      intro x hx xt
      apply ContinuousLinearMap.opNorm_le_bound _ δ.2 fun z ↦ ?_
      suffices H : ∀ ε, 0 < ε →
          ‖(fderiv ℝ Φ x - A) z‖ ≤ (δ + ε) * (‖z‖ + ε) + ‖fderiv ℝ Φ x - A‖ * ε by
        have : Tendsto (fun ε : ℝ ↦ ((δ : ℝ) + ε) * (‖z‖ + ε) + ‖fderiv ℝ Φ x - A‖ * ε)
            (𝓝[>] 0) (𝓝 ((δ + 0) * (‖z‖ + 0) + ‖fderiv ℝ Φ x - A‖ * 0)) :=
          Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
        simp only [add_zero, mul_zero] at this
        apply le_of_tendsto_of_tendsto tendsto_const_nhds this
        filter_upwards [self_mem_nhdsWithin]
        exact H
      intro ε εpos
      have B₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ), (t ∩ ({x} + r • closedBall z ε)).Nonempty :=
        Measure.eventually_nonempty_inter_smul_of_density_one volume t x hx _
          measurableSet_closedBall (measure_closedBall_pos volume z εpos).ne'
      obtain ⟨ρ, ρpos, hρ⟩ : ∃ ρ > 0,
          ball x ρ ∩ t ⊆ {y : E | ‖Φ y - Φ x - (fderiv ℝ Φ x) (y - x)‖ ≤ ε * ‖y - x‖} :=
        mem_nhdsWithin_iff.1 ((hf' x xt).isLittleO.bound εpos)
      have B₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ), {x} + r • closedBall z ε ⊆ ball x ρ := by
        apply nhdsWithin_le_nhds
        exact eventually_singleton_add_smul_subset isBounded_closedBall (ball_mem_nhds x ρpos)
      obtain ⟨r, ⟨y, ⟨yt, hy⟩⟩, rρ, rpos⟩ : ∃ r : ℝ, (t ∩ ({x} + r • closedBall z ε)).Nonempty ∧
          {x} + r • closedBall z ε ⊆ ball x ρ ∧ 0 < r :=
        (B₁.and (B₂.and self_mem_nhdsWithin)).exists
      obtain ⟨a, az, ya⟩ : ∃ a, a ∈ closedBall z ε ∧ y = x + r • a := by
        simp only [mem_smul_set, image_add_left, mem_preimage, singleton_add] at hy
        rcases hy with ⟨a, az, ha⟩
        exact ⟨a, az, by simp only [ha, add_neg_cancel_left]⟩
      have norm_a : ‖a‖ ≤ ‖z‖ + ε :=
        calc
          ‖a‖ = ‖z + (a - z)‖ := by simp only [add_sub_cancel]
          _ ≤ ‖z‖ + ‖a - z‖ := norm_add_le _ _
          _ ≤ ‖z‖ + ε := by grw [mem_closedBall_iff_norm.1 az]
      have I : r * ‖(fderiv ℝ Φ x - A) a‖ ≤ r * (δ + ε) * (‖z‖ + ε) :=
        calc
          r * ‖(fderiv ℝ Φ x - A) a‖ = ‖(fderiv ℝ Φ x - A) (r • a)‖ := by
            simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg rpos.le]
          _ = ‖Φ y - Φ x - A (y - x) - (Φ y - Φ x - (fderiv ℝ Φ x) (y - x))‖ := by
            simp only [ya, add_sub_cancel_left, sub_sub_sub_cancel_left, FunLike.coe_sub,
              Pi.sub_apply, map_smul, smul_sub]
          _ ≤ ‖Φ y - Φ x - A (y - x)‖ + ‖Φ y - Φ x - (fderiv ℝ Φ x) (y - x)‖ :=
            norm_sub_le _ _
          _ ≤ δ * ‖y - x‖ + ε * ‖y - x‖ := add_le_add (hf _ yt _ xt) (hρ ⟨rρ hy, yt⟩)
          _ = r * (δ + ε) * ‖a‖ := by
            simp only [ya, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg rpos.le]
            ring
          _ ≤ r * (δ + ε) * (‖z‖ + ε) := by gcongr
      calc
        ‖(fderiv ℝ Φ x - A) z‖ = ‖(fderiv ℝ Φ x - A) a + (fderiv ℝ Φ x - A) (z - a)‖ := by
          congr 1
          simp only [FunLike.coe_sub, map_sub, Pi.sub_apply]
          abel
        _ ≤ ‖(fderiv ℝ Φ x - A) a‖ + ‖(fderiv ℝ Φ x - A) (z - a)‖ := norm_add_le _ _
        _ ≤ (δ + ε) * (‖z‖ + ε) + ‖fderiv ℝ Φ x - A‖ * ‖z - a‖ := by
          apply add_le_add
          · rw [mul_assoc] at I
            exact (mul_le_mul_iff_right₀ rpos).1 I
          · apply ContinuousLinearMap.le_opNorm
        _ ≤ (δ + ε) * (‖z‖ + ε) + ‖fderiv ℝ Φ x - A‖ * ε := by
          rw [mem_closedBall_iff_norm'] at az
          gcongr
    have hcore : ∀ B : Set E, MeasurableSet B → B ⊆ s →
        μHE[Module.finrank ℝ E] (Φ '' B) =
          ∫⁻ x in B, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet := by
      intro B hB hBs
      have hf' : ∀ x ∈ B, HasFDerivWithinAt Φ (fderiv ℝ Φ x) B x := fun x hx ↦
        (hΦ x (hBs hx)).hasFDerivAt.hasFDerivWithinAt
      have hinjB : InjOn Φ B := hinjΦ.mono hBs
      have hcomp : ∀ q : ℝ≥0, 1 < q →
          μHE[Module.finrank ℝ E] (Φ '' B) ≤
              (q : ℝ≥0∞) ^ 2 * ∫⁻ x in B, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet ∧
            (∫⁻ x in B, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet) ≤
              (q : ℝ≥0∞) ^ 2 * μHE[Module.finrank ℝ E] (Φ '' B) := by
        intro q hq
        rcases eq_empty_or_nonempty B with rfl | hBne
        · simp
        have hchoice : ∀ L : E →L[ℝ] F, ∃ δ : ℝ≥0, 0 < δ ∧ (Function.Injective L →
            (∀ C : E →L[ℝ] F, ‖C - L‖ ≤ δ →
              ENNReal.ofReal C.toLinearMap.normDet ≤ q * ENNReal.ofReal L.toLinearMap.normDet ∧
              ENNReal.ofReal L.toLinearMap.normDet ≤ q * ENNReal.ofReal C.toLinearMap.normDet) ∧
            (∀ (t : Set E) (φ : E → F), ApproximatesLinearOn φ L t δ →
              μHE[Module.finrank ℝ E] (φ '' t) ≤
                  q * (ENNReal.ofReal L.toLinearMap.normDet * volume t) ∧
                ENNReal.ofReal L.toLinearMap.normDet * volume t ≤
                  q * μHE[Module.finrank ℝ E] (φ '' t))) := by
          intro L
          by_cases hL : Function.Injective L
          · obtain ⟨δ, hδ, hJ, harea⟩ := hradius L hL q hq
            exact ⟨δ, hδ, fun _ ↦ ⟨hJ, harea⟩⟩
          · exact ⟨1, zero_lt_one, fun h ↦ (hL h).elim⟩
        choose δ hδpos hδ using hchoice
        obtain ⟨t, L, hdisj, ht, hcover, happrox, hactual⟩ :=
          exists_partition_approximatesLinearOn_of_hasFDerivWithinAt Φ B (fderiv ℝ Φ) hf' δ
            (fun L ↦ (hδpos L).ne')
        have hLreg (i : ℕ) : Function.Injective (L i) := by
          obtain ⟨x, hx, hL⟩ := hactual hBne i
          rw [hL]
          exact hregΦ x (hBs hx)
        have hseq : B = ⋃ i, B ∩ t i := by
          rw [← inter_iUnion]
          exact Subset.antisymm (subset_inter Subset.rfl hcover) inter_subset_left
        have hsumimage : μHE[Module.finrank ℝ E] (Φ '' B) =
            ∑' i, μHE[Module.finrank ℝ E] (Φ '' (B ∩ t i)) := by
          conv_lhs => rw [hseq, image_iUnion]
          apply measure_iUnion
          · intro i j hij
            exact Disjoint.image (Disjoint.mono inter_subset_right inter_subset_right (hdisj hij))
              hinjB inter_subset_left inter_subset_left
          · intro i
            apply (hB.inter (ht i)).image_of_continuousOn_injOn
            · exact fun x hx ↦ (hf' x hx.1).continuousWithinAt.mono inter_subset_left
            · exact hinjB.mono inter_subset_left
        have hsumintegral : (∫⁻ x in B, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet) =
            ∑' i, ∫⁻ x in B ∩ t i, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet := by
          conv_lhs => rw [hseq]
          exact lintegral_iUnion (fun i ↦ hB.inter (ht i))
            (pairwise_disjoint_mono hdisj (fun _ ↦ inter_subset_right)) _
        have hpiece (i : ℕ) :
            μHE[Module.finrank ℝ E] (Φ '' (B ∩ t i)) ≤ (q : ℝ≥0∞) ^ 2 *
                ∫⁻ x in B ∩ t i, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet ∧
              (∫⁻ x in B ∩ t i, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet) ≤
                (q : ℝ≥0∞) ^ 2 * μHE[Module.finrank ℝ E] (Φ '' (B ∩ t i)) := by
          have hJ := (hδ (L i) (hLreg i)).1
          obtain ⟨harea_upper, harea_lower⟩ := (hδ (L i) (hLreg i)).2 (B ∩ t i) Φ (happrox i)
          have hderiv := hderiv_ctrl (B ∩ t i) (L i) (δ (L i)) (happrox i) (hB.inter (ht i))
            (fun x hx ↦ (hf' x hx.1).mono inter_subset_left)
          have hJupper :
              (∫⁻ x in B ∩ t i, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet) ≤
                q * (ENNReal.ofReal (L i).toLinearMap.normDet * volume (B ∩ t i)) := by
            calc
              _ ≤ ∫⁻ _ in B ∩ t i, (q : ℝ≥0∞) * ENNReal.ofReal (L i).toLinearMap.normDet := by
                apply lintegral_mono_ae
                filter_upwards [hderiv] with x hx
                exact (hJ (fderiv ℝ Φ x) hx).1
              _ = _ := by rw [setLIntegral_const, mul_assoc]
          have hJlower : ENNReal.ofReal (L i).toLinearMap.normDet * volume (B ∩ t i) ≤
              q * ∫⁻ x in B ∩ t i, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet := by
            calc
              _ = ∫⁻ _ in B ∩ t i, ENNReal.ofReal (L i).toLinearMap.normDet :=
                (setLIntegral_const _ _).symm
              _ ≤ ∫⁻ x in B ∩ t i,
                  (q : ℝ≥0∞) * ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet := by
                apply lintegral_mono_ae
                filter_upwards [hderiv] with x hx
                exact (hJ (fderiv ℝ Φ x) hx).2
              _ = _ := lintegral_const_mul' _ _ ENNReal.coe_ne_top
          constructor
          · calc
              _ ≤ q * (ENNReal.ofReal (L i).toLinearMap.normDet * volume (B ∩ t i)) :=
                harea_upper
              _ ≤ q * (q * ∫⁻ x in B ∩ t i,
                  ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet) := by gcongr
              _ = _ := by rw [pow_two, mul_assoc]
          · calc
              _ ≤ q * (ENNReal.ofReal (L i).toLinearMap.normDet * volume (B ∩ t i)) := hJupper
              _ ≤ q * (q * μHE[Module.finrank ℝ E] (Φ '' (B ∩ t i))) := by gcongr
              _ = _ := by rw [pow_two, mul_assoc]
        rw [hsumimage, hsumintegral]
        constructor
        · calc
            _ ≤ ∑' i, (q : ℝ≥0∞) ^ 2 *
                ∫⁻ x in B ∩ t i, ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet :=
              ENNReal.tsum_le_tsum (fun i ↦ (hpiece i).1)
            _ = _ := ENNReal.tsum_mul_left
        · calc
            _ ≤ ∑' i, (q : ℝ≥0∞) ^ 2 * μHE[Module.finrank ℝ E] (Φ '' (B ∩ t i)) :=
              ENNReal.tsum_le_tsum (fun i ↦ (hpiece i).2)
            _ = _ := ENNReal.tsum_mul_left
      have hlimit (a : ℝ≥0∞) :
          Tendsto (fun q : ℝ≥0 ↦ (q : ℝ≥0∞) ^ 2 * a) (𝓝[>] 1) (𝓝 a) := by
        have hcoe : Tendsto (fun q : ℝ≥0 ↦ (q : ℝ≥0∞)) (𝓝[>] 1) (𝓝 1) :=
          (ENNReal.tendsto_coe.2 tendsto_id).mono_left nhdsWithin_le_nhds
        simpa only [one_pow, one_mul] using
          ENNReal.Tendsto.mul_const (ENNReal.Tendsto.pow (n := 2) hcoe) (Or.inl (by simp))
      apply le_antisymm
      · apply ge_of_tendsto (hlimit _)
        filter_upwards [self_mem_nhdsWithin] with q hq
        exact (hcomp q hq).1
      · apply ge_of_tendsto (hlimit _)
        filter_upwards [self_mem_nhdsWithin] with q hq
        exact (hcomp q hq).2
    have hcont : ContinuousOn Φ s := fun x hx ↦ (hΦ x hx).continuousAt.continuousWithinAt
    have hemb : MeasurableEmbedding (s.domRestrict Φ) := hcont.measurableEmbedding hs hinjΦ
    have hsub := MeasurableEmbedding.subtype_coe hs
    have hJmeas : Measurable (fun x : E ↦ (fderiv ℝ Φ x).toLinearMap.normDet) :=
      hcontJ.measurable.comp (measurable_fderiv ℝ Φ)
    have hmap : Measure.map (s.domRestrict Φ)
        (((volume : Measure E).withDensity
          (fun x ↦ ENNReal.ofReal (fderiv ℝ Φ x).toLinearMap.normDet)).comap
            (Subtype.val : s → E)) = (μHE[Module.finrank ℝ E] : Measure F).restrict (Φ '' s) := by
      ext u hu
      rw [Measure.map_apply hemb.measurable hu, hsub.comap_apply]
      have hBm : MeasurableSet (Subtype.val '' ((s.domRestrict Φ) ⁻¹' u)) :=
        hsub.measurableSet_image' (hemb.measurable hu)
      have hBs : Subtype.val '' ((s.domRestrict Φ) ⁻¹' u) ⊆ s := by
        rintro x ⟨v, _, rfl⟩
        exact v.property
      rw [withDensity_apply _ hBm, ← hcore _ hBm hBs, Measure.restrict_apply hu]
      congr 1
      ext y
      constructor
      · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨hv, ⟨v, v.property, rfl⟩⟩
      · rintro ⟨hy, x, hx, rfl⟩
        exact ⟨x, ⟨⟨x, hx⟩, hy, rfl⟩, rfl⟩
    rw [← hmap, hemb.integral_map]
    change (∫ x : s, (fun x : E ↦ h (Φ x)) x ∂
      (((volume : Measure E).withDensity
        (fun x ↦ (((fderiv ℝ Φ x).toLinearMap.normDet.toNNReal : ℝ≥0) : ℝ≥0∞))).comap
          (Subtype.val : s → E))) = _
    rw [integral_subtype_comap hs (fun x : E ↦ h (Φ x)),
      setIntegral_withDensity_eq_setIntegral_smul₀ hJmeas.real_toNNReal.aemeasurable _ hs]
    refine setIntegral_congr_fun hs ?_
    intro x _
    change ((fderiv ℝ Φ x).toLinearMap.normDet.toNNReal : ℝ≥0) • h (Φ x) =
      (fderiv ℝ Φ x).toLinearMap.normDet * h (Φ x)
    rw [NNReal.smul_def, Real.coe_toNNReal _ (fderiv ℝ Φ x).toLinearMap.normDet_nonneg, smul_eq_mul]
  intro n N r M V W K ψ g w hr hψ hM hK hKW hgK hw hwK htrace
  have hV : IsOpen V := hψ.isOpen_source
  have hQ : IsCompact (V ∩ ψ ⁻¹' K) := hψ.isCompact_source_inter_preimage K hK hKW
  have hwQ : ∀ x ∈ V, x ∉ V ∩ ψ ⁻¹' K → w x = 0 := fun x hx hxQ ↦
    hwK x hx fun hxK ↦ hxQ ⟨hx, hxK⟩
  have himage : ψ '' V = W ∩ M := hψ.image_eq
  have hrestrict : ∫ y in M, g y ∂μHE[n] = ∫ y in ψ '' V, g y ∂μHE[n] := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hM ?_ ?_
    · rw [himage]
      exact inter_subset_right
    · rintro y ⟨hyM, hyV⟩
      refine hgK y hyM fun hyK ↦ hyV ?_
      rw [himage]
      exact ⟨hKW hyK, hyM⟩
  have hdiff : ∀ x ∈ V, DifferentiableAt ℝ ψ x := fun x hx ↦
    (hψ.contDiffOn.differentiableOn
      (by exact_mod_cast (ne_of_gt (lt_of_lt_of_le (show (0 : ℕ∞) < 1 by simp) hr))) x
      hx).differentiableAt (hV.mem_nhds hx)
  have key := area (Rn n) (Rn N) V ψ hV.measurableSet hdiff
    (fun x hx ↦ hψ.injective_fderiv hx) hψ.injOn g
  rw [finrank_euclideanSpace_fin] at key
  rw [hrestrict, key]
  calc ∫ x in V, (fderiv ℝ ψ x).toLinearMap.normDet * g (ψ x)
      = ∫ x in V, LinearMap.trace ℝ (Rn n) (fderiv ℝ w x).toLinearMap := by
        refine setIntegral_congr_fun hV.measurableSet ?_
        intro x hx
        change (fderiv ℝ ψ x).toLinearMap.normDet * g (ψ x) =
          LinearMap.trace ℝ (Rn n) (fderiv ℝ w x).toLinearMap
        rw [htrace x hx, areaJacobian_eq_normDet]
    _ = 0 := euclidean_setIntegral_trace_fderiv_eq_zero n V (V ∩ ψ ⁻¹' K) w hV hQ
        inter_subset_left hw hwQ
private theorem exists_finite_contDiff_partition_near_compact : ∀ (N : ℕ) (C : Set (Rn N)) (P : Set (Rn N) → Prop), IsCompact C → (∀ y ∈ C, ∃ U : Set (Rn N), IsOpen U ∧ y ∈ U ∧ P U) → ∃ (p : ℕ) (ζ : Fin p → Rn N → ℝ) (O : Set (Rn N)), IsOpen O ∧ C ⊆ O ∧ (∀ z ∈ O, ∑ q, ζ q z = 1) ∧ ∀ q, ContDiff ℝ 1 (ζ q) ∧ HasCompactSupport (ζ q) ∧ ∃ U : Set (Rn N), P U ∧ tsupport (ζ q) ⊆ U := by
  intro N C P hC hP
  have hrad : ∀ y ∈ C, ∃ ε > 0, ∃ U : Set (Rn N), P U ∧ ball y ε ⊆ U := fun y hy ↦ by
    obtain ⟨U, hUo, hyU, hPU⟩ := hP y hy
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hUo y hyU
    exact ⟨ε, hε, U, hPU, hεU⟩
  choose! ε hε U hPU hεU using hrad
  obtain ⟨p, c, hcC, hCc⟩ : ∃ (p : ℕ) (c : Fin p → Rn N), (∀ q, c q ∈ C) ∧
      C ⊆ ⋃ q, ball (c q) (ε (c q) / 4) := by
    obtain ⟨T, hTC, hCT⟩ := hC.elim_nhds_subcover (fun y ↦ ball y (ε y / 4))
      fun y hy ↦ ball_mem_nhds y (by linarith [hε y hy])
    refine ⟨T.card, fun q ↦ T.equivFin.symm q, fun q ↦ hTC _ (T.equivFin.symm q).2, fun z hz ↦ ?_⟩
    obtain ⟨y, hyT, hzy⟩ := mem_iUnion₂.1 (hCT hz)
    exact mem_iUnion.2 ⟨T.equivFin ⟨y, hyT⟩, by simpa using hzy⟩
  have hεc : ∀ q, 0 < ε (c q) := fun q ↦ hε _ (hcC q)
  let β : ∀ q, ContDiffBump (c q) := fun q ↦
    ⟨ε (c q) / 4, ε (c q) / 2, by linarith [hεc q], by linarith [hεc q]⟩
  refine ⟨p, fun q x ↦ β q x * ∏ l ∈ Finset.univ with l < q, (1 - β l x),
    ⋃ q, ball (c q) (ε (c q) / 4), isOpen_iUnion fun q ↦ isOpen_ball, hCc, fun z hz ↦ ?_,
    fun q ↦ ⟨?_, ?_, U (c q), hPU _ (hcC q), ?_⟩⟩
  · obtain ⟨q₀, hzq₀⟩ := mem_iUnion.1 hz
    have h1 : β q₀ z = 1 := (β q₀).one_of_mem_closedBall (ball_subset_closedBall hzq₀)
    have h0 : ∏ q, (1 - β q z) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ q₀) (sub_eq_zero.2 h1.symm)
    have key := Finset.prod_one_sub_ordered Finset.univ fun q ↦ β q z
    rw [h0, eq_comm, sub_eq_zero] at key
    exact key.symm
  · exact (β q).contDiff.mul (contDiff_prod fun l _ ↦ contDiff_const.sub (β l).contDiff)
  · exact (β q).hasCompactSupport.mul_right
  · calc tsupport (fun x ↦ β q x * ∏ l ∈ Finset.univ with l < q, (1 - β l x))
        ⊆ tsupport (β q) := tsupport_mul_subset_left
      _ = closedBall (c q) (ε (c q) / 2) := (β q).tsupport_eq
      _ ⊆ ball (c q) (ε (c q)) := closedBall_subset_ball (by linarith [hεc q])
      _ ⊆ U (c q) := hεU _ (hcC q)
private theorem tangentialDivergence_meanCurvature_integrableOn : ∀ (n N : ℕ) (M F : Set (Rn N)) (Y : Rn N → Rn N), MeasurableSet M → ContinuousOn (tangentProjectionT M) M → ContinuousOn (meanCurvatureT M) M → (∀ C ⊆ M, IsCompact C → μHE[n] C < ⊤) → ContDiff ℝ 1 Y → IsClosed F → (∀ x ∉ F, Y x = 0) → IsCompact (M ∩ F) → IntegrableOn (tangentialDivergenceT M Y) M μHE[n] ∧ IntegrableOn (fun y ↦ inner ℝ (Y y) (meanCurvatureT M y)) M μHE[n] := by
  intro n N M F Y hM hP hH hfin hY hF hYF hMF
  have key : ∀ f : Rn N → ℝ, ContinuousOn f M → (∀ y ∈ M, y ∉ F → f y = 0) →
      IntegrableOn f M μHE[n] := by
    intro f hf hf0
    have hfMF : ContinuousOn f (M ∩ F) := hf.mono inter_subset_left
    have hmeas : MeasurableSet (M ∩ F) := hM.inter hF.measurableSet
    obtain ⟨C, hC⟩ := hMF.exists_bound_of_continuousOn hfMF
    have hint : IntegrableOn f (M ∩ F) μHE[n] :=
      IntegrableOn.of_bound (hfin _ inter_subset_left hMF) (hfMF.aestronglyMeasurable hmeas) C
        ((ae_restrict_iff' hmeas).2 (Eventually.of_forall hC))
    exact hint.of_forall_sdiff_eq_zero hM fun y hy ↦ hf0 y hy.1 fun hyF ↦ hy.2 ⟨hy.1, hyF⟩
  have hD0 : ∀ y ∉ F, fderiv ℝ Y y = 0 := by
    intro y hy
    have hY0 : Y =ᶠ[𝓝 y] fun _ ↦ 0 :=
      eventually_of_mem (hF.isOpen_compl.mem_nhds hy) fun x hx ↦ hYF x hx
    rw [hY0.fderiv_eq]
    simp
  have htr : ∀ y, tangentialDivergenceT M Y y = LinearMap.trace ℝ (Rn N)
      ((fderiv ℝ Y y ∘L tangentProjectionT M y : Rn N →L[ℝ] Rn N) : Rn N →ₗ[ℝ] Rn N) := by
    intro y
    set T := tangentSpaceT M y
    have hPT : ((fderiv ℝ Y y ∘L tangentProjectionT M y : Rn N →L[ℝ] Rn N) : Rn N →ₗ[ℝ] Rn N) =
        ((fderiv ℝ Y y : Rn N →ₗ[ℝ] Rn N) ∘ₗ T.subtype) ∘ₗ
          (T.orthogonalProjectionOnto : Rn N →ₗ[ℝ] T) := rfl
    rw [hPT, LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ T)]
    simp [tangentialDivergenceT, tangentFrameT, T]
  have hdiv : ContinuousOn (tangentialDivergenceT M Y) M := by
    have htrc : Continuous fun A : Rn N →L[ℝ] Rn N ↦
        LinearMap.trace ℝ (Rn N) (A : Rn N →ₗ[ℝ] Rn N) :=
      ((LinearMap.trace ℝ (Rn N)).comp
        (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
    exact (htrc.comp_continuousOn
      ((hY.continuous_fderiv one_ne_zero).continuousOn.clm_comp hP)).congr fun y _ ↦ htr y
  refine ⟨key _ hdiv fun y _ hy ↦ ?_, key _ (hY.continuous.continuousOn.inner hH) fun y _ hy ↦ ?_⟩
  · simp [tangentialDivergenceT, hD0 y hy]
  · simp [hYF y hy]
private theorem tangentialDivergence_add_inner_eq_sum_partition : ∀ (N p : ℕ) (M S O : Set (Rn N)) (Y : Rn N → Rn N) (ζ : Fin p → Rn N → ℝ), ContDiff ℝ 1 Y → (∀ q, ContDiff ℝ 1 (ζ q)) → IsClosed S → (∀ x ∉ S, Y x = 0) → IsOpen O → M ∩ S ⊆ O → (∀ z ∈ O, ∑ q, ζ q z = 1) → ∀ y ∈ M, tangentialDivergenceT M Y y + inner ℝ (Y y) (meanCurvatureT M y) = ∑ q, (tangentialDivergenceT M (fun z ↦ ζ q z • Y z) y + inner ℝ (ζ q y • Y y) (meanCurvatureT M y)) := by
  intro N p M S O Y ζ hY hζ hS hYS hO hMSO hsum y hy
  have hloc : Y =ᶠ[𝓝 y] fun z ↦ ∑ q, ζ q z • Y z := by
    by_cases hyS : y ∈ S
    · filter_upwards [hO.mem_nhds (hMSO ⟨hy, hyS⟩)] with z hz
      rw [← Finset.sum_smul, hsum z hz, one_smul]
    · filter_upwards [hS.isOpen_compl.mem_nhds hyS] with z hz
      simp [hYS z hz]
  have hD : fderiv ℝ Y y = ∑ q, fderiv ℝ (fun z ↦ ζ q z • Y z) y := by
    rw [hloc.fderiv_eq, fderiv_fun_sum fun q _ ↦
      (((hζ q).fun_smul hY).differentiable one_ne_zero).differentiableAt]
  have hdiv : tangentialDivergenceT M Y y =
      ∑ q, tangentialDivergenceT M (fun z ↦ ζ q z • Y z) y := by
    simp only [tangentialDivergenceT, hD, _root_.sum_apply, inner_sum]
    exact Finset.sum_comm
  have hval : Y y = ∑ q, ζ q y • Y y := hloc.eq_of_nhds
  have hinner : inner ℝ (Y y) (meanCurvatureT M y) =
      ∑ q, inner ℝ (ζ q y • Y y) (meanCurvatureT M y) := by
    rw [← sum_inner, ← hval]
  rw [Finset.sum_add_distrib, hdiv, hinner]
theorem isEuclideanSubmanifold_hausdorff_finite_pos : ∀ (n N : ℕ) (r : ℕ∞) (M : Set (Rn N)), IsEuclideanSubmanifold (E := Rn n) r M → (∀ C ⊆ M, IsCompact C → μHE[n] C < ⊤) ∧ ∀ y ∈ M, ∀ O : Set (Rn N), IsOpen O → y ∈ O → 0 < μHE[n] (M ∩ O) := by
  intro n N r M hM
  have hr : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast hM.1
  refine ⟨fun C hCM hC => ?_, fun y hyM O hO hyO => ?_⟩
  · refine hC.measure_lt_top_of_nhdsWithin fun y hy => ?_
    obtain ⟨V, W, ψ, hyW, hψ⟩ := hM.2 y (hCM hy)
    obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.mp hψ.isOpen_target y hyW
    have hC'W : C ∩ closedBall y (ρ / 2) ⊆ W := fun z hz =>
      hρW (closedBall_subset_ball (by linarith) hz.2)
    have hQ : IsCompact (V ∩ ψ ⁻¹' (C ∩ closedBall y (ρ / 2))) :=
      hψ.isCompact_source_inter_preimage _ (hC.inter_right isClosed_closedBall) hC'W
    have himg : C ∩ closedBall y (ρ / 2) ⊆ ψ '' (V ∩ ψ ⁻¹' (C ∩ closedBall y (ρ / 2))) := by
      intro z hz
      have hz' : z ∈ W ∩ M := ⟨hC'W hz, hCM hz.1⟩
      rw [← hψ.image_eq] at hz'
      obtain ⟨x, hxV, rfl⟩ := hz'
      exact ⟨x, ⟨hxV, hz⟩, rfl⟩
    refine ⟨C ∩ closedBall y (ρ / 2), inter_mem_nhdsWithin C (closedBall_mem_nhds y (by positivity)),
      (measure_mono himg).trans_lt ?_⟩
    refine hQ.induction_on (p := fun s => μHE[n] (ψ '' s) < ⊤) (by simp) ?_ ?_ ?_
    · intro s t hst ht
      exact (measure_mono (image_mono hst)).trans_lt ht
    · intro s t hs ht
      rw [image_union]
      exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hs, ht⟩)
    · intro x hx
      have hψx : ContDiffAt ℝ 1 ψ x :=
        (hψ.contDiffOn.contDiffAt (hψ.isOpen_source.mem_nhds hx.1)).of_le hr
      obtain ⟨K, t, ht, hK⟩ := hψx.exists_lipschitzOnWith
      refine ⟨t ∩ ball x 1, mem_nhdsWithin_of_mem_nhds (inter_mem ht (ball_mem_nhds x one_pos)), ?_⟩
      calc μHE[n] (ψ '' (t ∩ ball x 1)) ≤ (K : ℝ≥0∞) ^ n * μHE[n] (t ∩ ball x 1) :=
            LipschitzOnWith.euclideanHausdorffMeasure_image_le n (hK.mono inter_subset_left)
        _ < ⊤ := by
            refine ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ?_
            rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
            exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  · obtain ⟨V, W, ψ, hyW, hψ⟩ := hM.2 y hyM
    have hy : y ∈ ψ '' V := by rw [hψ.image_eq]; exact ⟨hyW, hyM⟩
    obtain ⟨x₀, hx₀V, rfl⟩ := hy
    have hV' : IsOpen (V ∩ ψ ⁻¹' (O ∩ W)) :=
      hψ.contDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen_source (hO.inter hψ.isOpen_target)
    have hx₀ : x₀ ∈ V ∩ ψ ⁻¹' (O ∩ W) := ⟨hx₀V, hyO, hyW⟩
    have himg : ψ '' (V ∩ ψ ⁻¹' (O ∩ W)) ⊆ M ∩ O := by
      rintro _ ⟨x, ⟨hxV, hxO, -⟩, rfl⟩
      have h : ψ x ∈ W ∩ M := hψ.image_eq ▸ mem_image_of_mem ψ hxV
      exact ⟨h.2, hxO⟩
    refine lt_of_lt_of_le ?_ (measure_mono himg)
    obtain ⟨g, hg⟩ := (fderiv ℝ ψ x₀).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (hψ.injective_fderiv hx₀V))
    set P : Rn N →L[ℝ] Rn n := LinearMap.toContinuousLinearMap g with hP
    have hPL : P.comp (fderiv ℝ ψ x₀) = ((ContinuousLinearEquiv.refl ℝ (Rn n) : Rn n ≃L[ℝ] Rn n) :
        Rn n →L[ℝ] Rn n) := by
      refine ContinuousLinearMap.ext fun v => ?_
      simpa [hP] using LinearMap.congr_fun hg v
    have hPψ : HasStrictFDerivAt (fun x => P (ψ x))
        ((ContinuousLinearEquiv.refl ℝ (Rn n) : Rn n ≃L[ℝ] Rn n) : Rn n →L[ℝ] Rn n) x₀ := by
      rw [← hPL]
      exact P.hasStrictFDerivAt.comp x₀
        ((hψ.contDiffOn.contDiffAt (hψ.isOpen_source.mem_nhds hx₀V)).hasStrictFDerivAt
          (lt_of_lt_of_le zero_lt_one hr).ne')
    have hnhds : P '' (ψ '' (V ∩ ψ ⁻¹' (O ∩ W))) ∈ 𝓝 (P (ψ x₀)) := by
      rw [image_image, ← hPψ.map_nhds_eq_of_equiv]
      exact image_mem_map (hV'.mem_nhds hx₀)
    have hpos : 0 < μHE[n] (P '' (ψ '' (V ∩ ψ ⁻¹' (O ∩ W)))) := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
      exact Measure.measure_pos_of_mem_nhds _ hnhds
    have hle := LipschitzOnWith.euclideanHausdorffMeasure_image_le n
      (P.lipschitzWith.lipschitzOnWith (s := ψ '' (V ∩ ψ ⁻¹' (O ∩ W))))
    refine pos_iff_ne_zero.2 fun h0 => hpos.ne' ?_
    rw [h0, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
private theorem gram_operator_isUnit_of_injective : ∀ (n N : ℕ) (A : Rn n →L[ℝ] Rn N), Function.Injective A → IsUnit (ContinuousLinearMap.adjoint A ∘L A) := by
  intro n N A hA
  have hker : ∀ w : Rn n, (ContinuousLinearMap.adjoint A ∘L A) w = 0 → w = 0 := by
    intro w hw
    have h : inner ℝ (A w) (A w) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact (congrArg (inner ℝ w) hw).trans (inner_zero_right w)
    exact hA ((inner_self_eq_zero.mp h).trans (map_zero A).symm)
  have hinj : Function.Injective (ContinuousLinearMap.adjoint A ∘L A) := fun u v huv ↦
    sub_eq_zero.mp (hker _ (by rw [map_sub, huv, sub_self]))
  let e : Rn n ≃L[ℝ] Rn n :=
    (LinearEquiv.ofInjectiveEndo (ContinuousLinearMap.adjoint A ∘L A : Rn n →ₗ[ℝ] Rn n)
      hinj).toContinuousLinearEquiv
  exact ⟨e.toUnit, ContinuousLinearMap.ext fun v ↦ rfl⟩
private theorem second_fundamental_form_symm_normal_of_chart_formula : ∀ (n N : ℕ) (M : Set (Rn N)), IsEuclideanSubmanifold (E := Rn n) 2 M → (∀ (V : Set (Rn n)) (W : Set (Rn N)) (ψ : Rn n → Rn N), IsLocalParametrization 2 M V W ψ → ∀ x ∈ V, tangentSpaceT M (ψ x) = LinearMap.range (fderiv ℝ ψ x).toLinearMap) → (∀ (V : Set (Rn n)) (W : Set (Rn N)) (ψ : Rn n → Rn N), IsLocalParametrization 2 M V W ψ → ∀ x ∈ V, ∀ a b : Rn n, secondFundamentalFormT M (ψ x) (fderiv ℝ ψ x a) (fderiv ℝ ψ x b) = normalPartT M (ψ x) (fderiv ℝ (fderiv ℝ ψ) x a b)) → ∀ y ∈ M, ∀ τ ∈ tangentSpaceT M y, ∀ η ∈ tangentSpaceT M y, secondFundamentalFormT M y τ η = secondFundamentalFormT M y η τ ∧ ∀ v ∈ tangentSpaceT M y, inner ℝ (secondFundamentalFormT M y τ η) v = 0 := by
  intro n N M hM hR hC y hy τ hτ η hη
  obtain ⟨V, W, ψ, hyW, hψ⟩ := hM.exists_localParametrization hy
  obtain ⟨x, hx, rfl⟩ : y ∈ ψ '' V := by
    rw [hψ.image_eq]
    exact ⟨hyW, hy⟩
  rw [hR V W ψ hψ x hx] at hτ hη
  obtain ⟨a, rfl⟩ := hτ
  obtain ⟨b, rfl⟩ := hη
  simp only [ContinuousLinearMap.coe_coe]
  have hψ2 : ContDiffAt ℝ 2 ψ x := hψ.contDiffOn.contDiffAt (hψ.isOpen_source.mem_nhds hx)
  have hS : fderiv ℝ (fderiv ℝ ψ) x a b = fderiv ℝ (fderiv ℝ ψ) x b a :=
    (ContDiffAt.isSymmSndFDerivAt hψ2 (by norm_num)).eq a b
  rw [hC V W ψ hψ x hx a b, hC V W ψ hψ x hx b a, hS]
  exact ⟨rfl, fun v hv ↦ Submodule.inner_left_of_mem_orthogonal hv
    (Submodule.sub_starProjection_mem_orthogonal _)⟩
private theorem inner_fderiv_normal_field_eq_neg_second_fundamental_form : ∀ (n N : ℕ) (M : Set (Rn N)), IsEuclideanSubmanifold (E := Rn n) 2 M → (∀ (V : Set (Rn n)) (W : Set (Rn N)) (ψ : Rn n → Rn N), IsLocalParametrization 2 M V W ψ → ∀ x ∈ V, tangentSpaceT M (ψ x) = LinearMap.range (fderiv ℝ ψ x).toLinearMap) → (∀ (V : Set (Rn n)) (W : Set (Rn N)) (ψ : Rn n → Rn N), IsLocalParametrization 2 M V W ψ → ∀ x ∈ V, ∀ a b : Rn n, secondFundamentalFormT M (ψ x) (fderiv ℝ ψ x a) (fderiv ℝ ψ x b) = normalPartT M (ψ x) (fderiv ℝ (fderiv ℝ ψ) x a b)) → ∀ (Y : Rn N → Rn N) (y : Rn N), y ∈ M → DifferentiableAt ℝ Y y → (∀ z ∈ M, ∀ v ∈ tangentSpaceT M z, inner ℝ (Y z) v = 0) → ∀ τ ∈ tangentSpaceT M y, ∀ η ∈ tangentSpaceT M y, inner ℝ η (fderiv ℝ Y y τ) = -inner ℝ (Y y) (secondFundamentalFormT M y τ η) := by
  intro n N M hM hR hC Y y hy hY hnorm τ hτ η hη
  obtain ⟨V, W, ψ, hyW, hrep⟩ := hM.2 y hy
  obtain ⟨x, hxV, rfl⟩ : y ∈ ψ '' V := hrep.image_eq ▸ ⟨hyW, hy⟩
  rw [hR V W ψ hrep x hxV] at hτ hη
  obtain ⟨a, rfl⟩ := hτ
  obtain ⟨b, rfl⟩ := hη
  simp only [ContinuousLinearMap.coe_coe]
  have hV : IsOpen V := hrep.isOpen_source
  have hψ2 : ContDiffAt ℝ 2 ψ x := hrep.contDiffOn.contDiffAt (hV.mem_nhds hxV)
  have hψ : HasFDerivAt ψ (fderiv ℝ ψ x) x := (hψ2.differentiableAt (by norm_num)).hasFDerivAt
  have hDψ : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) x) x :=
    ((hψ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hg := hDψ.clm_apply (hasFDerivAt_const b x)
  have hYψ := hY.hasFDerivAt.comp x hψ
  have hf0 : HasFDerivAt (fun x' => inner ℝ ((Y ∘ ψ) x') (fderiv ℝ ψ x' b))
      (0 : Rn n →L[ℝ] ℝ) x := by
    refine (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hxV] with x' hx'
    have hmem : ψ x' ∈ M := (hrep.image_eq ▸ mem_image_of_mem ψ hx').2
    exact hnorm _ hmem _ (by rw [hR V W ψ hrep x' hx']; exact ⟨b, rfl⟩)
  have h4 : inner ℝ (Y (ψ x)) (fderiv ℝ (fderiv ℝ ψ) x a b) +
      inner ℝ (fderiv ℝ Y (ψ x) (fderiv ℝ ψ x a)) (fderiv ℝ ψ x b) = 0 := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, Function.comp_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply, zero_apply] using
      DFunLike.congr_fun ((hYψ.inner ℝ hg).unique hf0) a
  have h5 : inner ℝ (Y (ψ x)) (tangentProjectionT M (ψ x) (fderiv ℝ (fderiv ℝ ψ) x a b)) = 0 := by
    refine hnorm _ hy _ ?_
    rw [tangentProjection_of_mem hy, tangentSpace_of_mem hy]
    exact Submodule.starProjection_apply_mem _ _
  rw [hC V W ψ hrep x hxV a b, normalPartT, inner_sub_right, h5, sub_zero]
  have h6 := real_inner_comm (fderiv ℝ ψ x b) (fderiv ℝ Y (ψ x) (fderiv ℝ ψ x a))
  linarith
private theorem mean_curvature_eq_normalPart_gram_trace : ∀ (n N : ℕ) (M : Set (Rn N)) (y : Rn N) (A : Rn n →L[ℝ] Rn N) (S : Rn n →L[ℝ] Rn n →L[ℝ] Rn N), Function.Injective A → tangentSpaceT M y = LinearMap.range A.toLinearMap → (∀ a b : Rn n, secondFundamentalFormT M y (A a) (A b) = normalPartT M y (S a b)) → meanCurvatureT M y = normalPartT M y (∑ k : Fin n, ∑ l : Fin n, inner ℝ (EuclideanSpace.single k (1 : ℝ)) (Ring.inverse (ContinuousLinearMap.adjoint A ∘L A) (EuclideanSpace.single l (1 : ℝ))) • S (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ))) := by
  intro n N M y A S hA hT hB
  set G : Rn n →L[ℝ] Rn n := ContinuousLinearMap.adjoint A ∘L A
  have hGGi : ∀ v : Rn n, G (Ring.inverse G v) = v := fun v ↦ by
    rw [← mul_apply_eq_comp,
      Ring.mul_inverse_cancel _ (gram_operator_isUnit_of_injective n N A hA),
      one_apply_eq_self]
  have hGinner : ∀ u w : Rn n, inner ℝ (G u) w = inner ℝ (A u) (A w) := fun u w ↦
    ContinuousLinearMap.adjoint_inner_left A w (A u)
  have hτ : ∀ i, ∃ a : Rn n, A a = tangentFrameT M y i := fun i ↦ by
    have hi : tangentFrameT M y i ∈ tangentSpaceT M y :=
      ((stdOrthonormalBasis ℝ (tangentSpaceT M y)) i).2
    rw [hT] at hi
    exact LinearMap.mem_range.mp hi
  choose a ha using hτ
  have hnp : ∀ v, normalPartT M y v =
      (ContinuousLinearMap.id ℝ (Rn N) - tangentProjectionT M y) v := fun v ↦ rfl
  have hH : meanCurvatureT M y = normalPartT M y (∑ i, S (a i) (a i)) := by
    rw [hnp, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ha i, hB, hnp]
  rw [hH]
  congr 1
  have hcoord : ∀ k i, inner ℝ (EuclideanSpace.single k (1 : ℝ)) (a i) =
      inner ℝ (A (Ring.inverse G (EuclideanSpace.single k (1 : ℝ)))) (tangentFrameT M y i) := by
    intro k i
    rw [← ha i, ← hGinner, hGGi]
  have hmem : ∀ v, A v ∈ tangentSpaceT M y := fun v ↦ by
    rw [hT]
    exact LinearMap.mem_range_self _ v
  have hgram : ∀ k l, ∑ i, inner ℝ (EuclideanSpace.single k (1 : ℝ)) (a i) *
      inner ℝ (EuclideanSpace.single l (1 : ℝ)) (a i) =
      inner ℝ (EuclideanSpace.single k (1 : ℝ))
        (Ring.inverse G (EuclideanSpace.single l (1 : ℝ))) := by
    intro k l
    have hP := (stdOrthonormalBasis ℝ (tangentSpaceT M y)).sum_inner_mul_inner
      ⟨_, hmem (Ring.inverse G (EuclideanSpace.single k (1 : ℝ)))⟩
      ⟨_, hmem (Ring.inverse G (EuclideanSpace.single l (1 : ℝ)))⟩
    simp only [Submodule.coe_inner] at hP
    rw [← hGGi (EuclideanSpace.single k (1 : ℝ)), hGinner, ← hP]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hGGi, hcoord k i, hcoord l i,
      real_inner_comm (tangentFrameT M y i) (A (Ring.inverse G (EuclideanSpace.single l (1 : ℝ))))]
    rfl
  have hexp : ∀ v : Rn n, S v v = ∑ k : Fin n, ∑ l : Fin n,
      (inner ℝ (EuclideanSpace.single k (1 : ℝ)) v *
        inner ℝ (EuclideanSpace.single l (1 : ℝ)) v) •
        S (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) := by
    intro v
    have hv : ∑ k : Fin n, inner ℝ (EuclideanSpace.single k (1 : ℝ)) v •
        EuclideanSpace.single k (1 : ℝ) = v := by
      simpa only [EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v
    conv_lhs => rw [← hv]
    simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm]
  calc ∑ i, S (a i) (a i)
      = ∑ i, ∑ k : Fin n, ∑ l : Fin n, (inner ℝ (EuclideanSpace.single k (1 : ℝ)) (a i) *
          inner ℝ (EuclideanSpace.single l (1 : ℝ)) (a i)) •
            S (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) :=
        Finset.sum_congr rfl fun i _ ↦ hexp (a i)
    _ = ∑ k : Fin n, ∑ l : Fin n, (∑ i, inner ℝ (EuclideanSpace.single k (1 : ℝ)) (a i) *
          inner ℝ (EuclideanSpace.single l (1 : ℝ)) (a i)) •
            S (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) := by
        simp only [Finset.sum_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    _ = _ := by simp only [hgram]
private theorem mean_curvature_comp_chart_continuousOn : ∀ (n N : ℕ) (M : Set (Rn N)) (V : Set (Rn n)) (W : Set (Rn N)) (ψ : Rn n → Rn N), IsLocalParametrization 2 M V W ψ → ContinuousOn (tangentProjectionT M) M → (∀ x ∈ V, tangentSpaceT M (ψ x) = LinearMap.range (fderiv ℝ ψ x).toLinearMap) → (∀ x ∈ V, ∀ a b : Rn n, secondFundamentalFormT M (ψ x) (fderiv ℝ ψ x a) (fderiv ℝ ψ x b) = normalPartT M (ψ x) (fderiv ℝ (fderiv ℝ ψ) x a b)) → ContinuousOn (fun x ↦ meanCurvatureT M (ψ x)) V := by
  intro n N M V W ψ hψ hP htan hsff
  have hV : IsOpen V := hψ.isOpen_source
  have hA : ContinuousOn (fderiv ℝ ψ) V :=
    hψ.contDiffOn.continuousOn_fderiv_of_isOpen hV (by norm_num)
  have hS : ContinuousOn (fderiv ℝ (fderiv ℝ ψ)) V :=
    (hψ.contDiffOn.fderiv_of_isOpen hV (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hV
      le_rfl
  have hG : ContinuousOn (fun x ↦ ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x) V :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Rn n) (F := Rn N)).continuous.comp_continuousOn
      hA).clm_comp hA
  have hGinv : ContinuousOn
      (fun x ↦ Ring.inverse (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x)) V := by
    intro x hx
    have hu := gram_operator_isUnit_of_injective n N (fderiv ℝ ψ x)
      (hψ.injective_fderiv hx)
    have hinv := NormedRing.inverse_continuousAt hu.unit
    rw [hu.unit_spec] at hinv
    exact ContinuousAt.comp_continuousWithinAt
      (f := fun x ↦ ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x) hinv (hG x hx)
  have hw : ContinuousOn (fun x ↦ ∑ k : Fin n, ∑ l : Fin n,
      inner ℝ (EuclideanSpace.single k (1 : ℝ))
          (Ring.inverse (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x)
            (EuclideanSpace.single l (1 : ℝ))) •
        fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single k (1 : ℝ))
          (EuclideanSpace.single l (1 : ℝ))) V :=
    continuousOn_finsetSum _ fun k _ ↦ continuousOn_finsetSum _ fun l _ ↦
      (continuousOn_const.inner (hGinv.clm_apply continuousOn_const)).fun_smul
        ((hS.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hmaps : MapsTo ψ V M := fun x hx ↦ (hψ.image_eq ▸ mem_image_of_mem ψ hx).2
  have hPψ : ContinuousOn (fun x ↦ tangentProjectionT M (ψ x)) V :=
    hP.comp hψ.contDiffOn.continuousOn hmaps
  refine (hw.sub (hPψ.clm_apply hw)).congr fun x hx ↦ ?_
  exact mean_curvature_eq_normalPart_gram_trace n N M (ψ x) (fderiv ℝ ψ x)
    (fderiv ℝ (fderiv ℝ ψ) x) (hψ.injective_fderiv hx) (htan x hx) (hsff x hx)
private theorem continuousOn_of_continuousOn_comp_localParametrization : ∀ (n N : ℕ) (r : ℕ∞) (M : Set (Rn N)) (X : Type) [TopologicalSpace X] (F : Rn N → X), IsEuclideanSubmanifold (E := Rn n) r M → (∀ (V : Set (Rn n)) (W : Set (Rn N)) (ψ : Rn n → Rn N), IsLocalParametrization r M V W ψ → ContinuousOn (fun x ↦ F (ψ x)) V) → ContinuousOn F M := by
  intro n N r M X _ F hM hF y₀ hy₀
  obtain ⟨V, W, ψ, hy₀W, hψ⟩ := hM.2 y₀ hy₀
  obtain ⟨x₀, hx₀V, rfl⟩ : y₀ ∈ ψ '' V := by
    rw [hψ.image_eq]
    exact ⟨hy₀W, hy₀⟩
  rw [ContinuousWithinAt, Filter.tendsto_def]
  intro O hO
  have hFψ : ContinuousAt (fun x ↦ F (ψ x)) x₀ :=
    (hF V W ψ hψ x₀ hx₀V).continuousAt (hψ.isOpen_source.mem_nhds hx₀V)
  obtain ⟨U₀, hU₀O, hU₀, hx₀U₀⟩ := _root_.mem_nhds_iff.mp (hFψ.preimage_mem_nhds hO)
  obtain ⟨ε, hε, hQW⟩ := nhds_basis_closedBall.mem_iff.mp (hψ.isOpen_target.mem_nhds hy₀W)
  have hK : IsCompact (V ∩ ψ ⁻¹' closedBall (ψ x₀) ε) :=
    hψ.isCompact_source_inter_preimage _ (isCompact_closedBall _ _) hQW
  have hC : IsClosed (ψ '' ((V ∩ ψ ⁻¹' closedBall (ψ x₀) ε) \ U₀)) :=
    ((hK.diff hU₀).image_of_continuousOn
      (hψ.contDiffOn.continuousOn.mono fun _ hx ↦ hx.1.1)).isClosed
  have hx₀C : ψ x₀ ∉ ψ '' ((V ∩ ψ ⁻¹' closedBall (ψ x₀) ε) \ U₀) := by
    rintro ⟨x, ⟨⟨hxV, -⟩, hxU₀⟩, hx⟩
    exact hxU₀ (hψ.injOn hxV hx₀V hx ▸ hx₀U₀)
  refine mem_nhdsWithin.mpr ⟨ball (ψ x₀) ε \ ψ '' ((V ∩ ψ ⁻¹' closedBall (ψ x₀) ε) \ U₀),
    isOpen_ball.sdiff hC, ⟨mem_ball_self hε, hx₀C⟩, ?_⟩
  rintro z ⟨⟨hzB, hzC⟩, hzM⟩
  obtain ⟨x, hxV, rfl⟩ : z ∈ ψ '' V := by
    rw [hψ.image_eq]
    exact ⟨hQW (ball_subset_closedBall hzB), hzM⟩
  have hxU₀ : x ∈ U₀ := by
    by_contra hxU₀
    exact hzC ⟨x, ⟨⟨hxV, ball_subset_closedBall hzB⟩, hxU₀⟩, rfl⟩
  exact hU₀O hxU₀
private theorem adjoint_comp_fderiv_contDiffOn_fderiv_eq_add : ∀ (n N : ℕ) (V : Set (Rn n)) (ψ : Rn n → Rn N), IsOpen V → ContDiffOn ℝ 2 ψ V → ContDiffOn ℝ 1 (fun x ↦ ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x) V ∧ ∀ x ∈ V, ∀ v : Rn n, fderiv ℝ (fun x ↦ ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x) x v = ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ (fderiv ℝ ψ) x v + ContinuousLinearMap.adjoint (fderiv ℝ (fderiv ℝ ψ) x v) ∘L fderiv ℝ ψ x := by
  intro n N V ψ hV hψ
  let adjR : (Rn n →L[ℝ] Rn N) →L[ℝ] (Rn N →L[ℝ] Rn n) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Rn n) (F := Rn N)).toContinuousLinearEquiv.toContinuousLinearMap
  have hA : ContDiffOn ℝ 1 (fderiv ℝ ψ) V := hψ.fderiv_of_isOpen hV (by norm_num)
  have hAd : ContDiffOn ℝ 1 (fun x ↦ ContinuousLinearMap.adjoint (fderiv ℝ ψ x)) V :=
    adjR.contDiff.comp_contDiffOn hA
  refine ⟨hAd.clm_comp hA, fun x hx v ↦ ?_⟩
  have hAx : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) x) x :=
    ((hA.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hx)).hasFDerivAt
  have hAdx : HasFDerivAt (fun x ↦ ContinuousLinearMap.adjoint (fderiv ℝ ψ x))
      (adjR ∘L fderiv ℝ (fderiv ℝ ψ) x) x :=
    adjR.hasFDerivAt.comp x hAx
  rw [(hAdx.clm_comp hAx).fderiv]
  rfl
private theorem trace_comp_adjoint_comp_swap_of_symm : ∀ (n N : ℕ) (A S : Rn n →L[ℝ] Rn N) (P : Rn n →L[ℝ] Rn n), (∀ v w : Rn n, inner ℝ (P v) w = inner ℝ v (P w)) → LinearMap.trace ℝ (Rn n) (P ∘L ContinuousLinearMap.adjoint S ∘L A).toLinearMap = LinearMap.trace ℝ (Rn n) (P ∘L ContinuousLinearMap.adjoint A ∘L S).toLinearMap := by
  intro n N A S P hP
  have hcyc : LinearMap.trace ℝ (Rn n) (P ∘L ContinuousLinearMap.adjoint A ∘L S).toLinearMap =
      LinearMap.trace ℝ (Rn n)
        ((ContinuousLinearMap.adjoint A ∘L S).toLinearMap ∘ₗ P.toLinearMap) :=
    LinearMap.trace_comp_comm' (ContinuousLinearMap.adjoint A ∘L S).toLinearMap P.toLinearMap
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  rw [hcyc, LinearMap.trace_eq_sum_inner _ e, LinearMap.trace_eq_sum_inner _ e]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  calc inner ℝ (e l) ((P ∘L ContinuousLinearMap.adjoint S ∘L A).toLinearMap (e l))
      = inner ℝ (e l) (P (ContinuousLinearMap.adjoint S (A (e l)))) := rfl
    _ = inner ℝ (P (e l)) (ContinuousLinearMap.adjoint S (A (e l))) := (hP _ _).symm
    _ = inner ℝ (S (P (e l))) (A (e l)) := ContinuousLinearMap.adjoint_inner_right S _ _
    _ = inner ℝ (ContinuousLinearMap.adjoint A (S (P (e l)))) (e l) :=
      (ContinuousLinearMap.adjoint_inner_left A _ _).symm
    _ = inner ℝ (e l) (ContinuousLinearMap.adjoint A (S (P (e l)))) := real_inner_comm _ _
    _ = inner ℝ (e l)
        (((ContinuousLinearMap.adjoint A ∘L S).toLinearMap ∘ₗ P.toLinearMap) (e l)) := rfl
private theorem gram_inverse_range_starProjection : ∀ (n N : ℕ) (K : Submodule ℝ (Rn N)) (A : Rn n →L[ℝ] Rn N), Function.Injective A → K = LinearMap.range A.toLinearMap → IsUnit (ContinuousLinearMap.adjoint A ∘L A) ∧ (∀ v w : Rn n, inner ℝ (Ring.inverse (ContinuousLinearMap.adjoint A ∘L A) v) w = inner ℝ v (Ring.inverse (ContinuousLinearMap.adjoint A ∘L A) w)) ∧ K.starProjection = A ∘L Ring.inverse (ContinuousLinearMap.adjoint A ∘L A) ∘L ContinuousLinearMap.adjoint A := by
  intro n N K A hA hK
  subst hK
  set G := ContinuousLinearMap.adjoint A ∘L A
  have hGinj : Function.Injective G := (ContinuousLinearMap.adjoint_comp_self_injective_iff A).2 hA
  have hunit : IsUnit G := by
    let e : Rn n ≃L[ℝ] Rn n :=
      (LinearEquiv.ofInjectiveEndo (G : Rn n →ₗ[ℝ] Rn n) hGinj).toContinuousLinearEquiv
    exact ⟨e.toUnit, by ext x; rfl⟩
  have hGG : ∀ x, G (Ring.inverse G x) = x := fun x => by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel G hunit, one_apply_eq_self]
  have hl : ∀ x y, inner ℝ (G x) y = inner ℝ (A x) (A y) := fun x y =>
    ContinuousLinearMap.adjoint_inner_left A y (A x)
  have hr : ∀ x y, inner ℝ x (G y) = inner ℝ (A x) (A y) := fun x y =>
    ContinuousLinearMap.adjoint_inner_right A x (A y)
  refine ⟨hunit, fun v w => ?_, ?_⟩
  · calc inner ℝ (Ring.inverse G v) w = inner ℝ (Ring.inverse G v) (G (Ring.inverse G w)) := by
          rw [hGG]
      _ = inner ℝ (G (Ring.inverse G v)) (Ring.inverse G w) := by rw [hl, hr]
      _ = inner ℝ v (Ring.inverse G w) := by rw [hGG]
  · ext1 z
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self _ _) ?_
    rintro _ ⟨c, rfl⟩
    rw [ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.adjoint_inner_left, map_sub]
    have h : ContinuousLinearMap.adjoint A ((A ∘L Ring.inverse G ∘L ContinuousLinearMap.adjoint A) z) =
        ContinuousLinearMap.adjoint A z := hGG _
    rw [h, sub_self, inner_zero_left]
private theorem chart_tangentialDivergence_eq_gram_trace : ∀ (n N : ℕ) (M : Set (Rn N)) (y : Rn N) (A : Rn n →L[ℝ] Rn N) (Y : Rn N → Rn N), Function.Injective A → tangentSpaceT M y = LinearMap.range A.toLinearMap → tangentialDivergenceT M Y y = LinearMap.trace ℝ (Rn n) (Ring.inverse (ContinuousLinearMap.adjoint A ∘L A) ∘L ContinuousLinearMap.adjoint A ∘L fderiv ℝ Y y ∘L A).toLinearMap := by
  intro n N M y A Y hA hT
  have hdiv : tangentialDivergenceT M Y y = LinearMap.trace ℝ (Rn N)
      (fderiv ℝ Y y ∘L (tangentSpaceT M y).starProjection).toLinearMap := by
    have hsum : LinearMap.trace ℝ (tangentSpaceT M y)
        ((tangentSpaceT M y).orthogonalProjectionOnto.toLinearMap ∘ₗ
          ((fderiv ℝ Y y).toLinearMap ∘ₗ (tangentSpaceT M y).subtype)) =
        tangentialDivergenceT M Y y := by
      unfold tangentialDivergenceT
      rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ (tangentSpaceT M y))]
      exact Finset.sum_congr rfl fun i _ ↦
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
    rw [← hsum]
    exact LinearMap.trace_comp_comm' _ _
  rw [hdiv, (gram_inverse_range_starProjection n N _ A hA hT).2.2]
  exact LinearMap.trace_comp_comm'
    (Ring.inverse (ContinuousLinearMap.adjoint A ∘L A) ∘L ContinuousLinearMap.adjoint A).toLinearMap
    (fderiv ℝ Y y ∘L A).toLinearMap
private theorem chart_meanCurvature_eq_normalPart_gram_sum : ∀ (n N : ℕ) (M : Set (Rn N)) (y : Rn N) (A : Rn n →L[ℝ] Rn N) (S : Rn n →L[ℝ] Rn n →L[ℝ] Rn N), Function.Injective A → tangentSpaceT M y = LinearMap.range A.toLinearMap → (∀ a b : Rn n, secondFundamentalFormT M y (A a) (A b) = normalPartT M y (S a b)) → meanCurvatureT M y = normalPartT M y (∑ l : Fin n, S (EuclideanSpace.single l 1) (Ring.inverse (ContinuousLinearMap.adjoint A ∘L A) (EuclideanSpace.single l 1))) := by
  intro n N M y A S hA hT hB
  have hG := (gram_inverse_range_starProjection n N (tangentSpaceT M y) A hA hT).1
  have hGG : ∀ w : Rn n, ContinuousLinearMap.adjoint A
      (A (Ring.inverse (ContinuousLinearMap.adjoint A ∘L A) w)) = w :=
    fun w ↦ DFunLike.congr_fun (Ring.mul_inverse_cancel _ hG) w
  have hpre : ∀ i, ∃ a : Rn n, A a = tangentFrameT M y i := fun i ↦ by
    have hi : tangentFrameT M y i ∈ tangentSpaceT M y :=
      (stdOrthonormalBasis ℝ (tangentSpaceT M y) i).2
    rw [hT] at hi
    exact LinearMap.mem_range.1 hi
  choose a ha using hpre
  have hH : meanCurvatureT M y = normalPartT M y (∑ i, S (a i) (a i)) := by
    have hnp : normalPartT M y (∑ i, S (a i) (a i)) = ∑ i, normalPartT M y (S (a i) (a i)) := by
      simp only [normalPartT, map_sum, Finset.sum_sub_distrib]
    rw [hnp, meanCurvatureT]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ha i, hB]
  have hrep : ∀ c : Rn n, ∑ i, inner ℝ (A (a i)) (A c) • a i = c := by
    intro c
    apply hA
    have hc : A c ∈ tangentSpaceT M y := by
      rw [hT]
      exact LinearMap.mem_range_self A.toLinearMap c
    have h := congrArg Subtype.val
      ((stdOrthonormalBasis ℝ (tangentSpaceT M y)).sum_repr' ⟨A c, hc⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at h
    rw [map_sum]
    simp only [map_smul, ha]
    exact h
  have hGinv : ∀ l : Fin n, Ring.inverse (ContinuousLinearMap.adjoint A ∘L A)
      (EuclideanSpace.single l 1) = ∑ i, inner ℝ (a i) (EuclideanSpace.single l 1) • a i := by
    intro l
    refine (hrep _).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [← ContinuousLinearMap.adjoint_inner_right A (a i), hGG]
  have hexp : ∀ v : Rn n,
      ∑ l : Fin n, inner ℝ v (EuclideanSpace.single l 1) • EuclideanSpace.single l (1 : ℝ) = v := by
    intro v
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply, real_inner_comm]
  have hS : ∑ l : Fin n, S (EuclideanSpace.single l 1)
      (Ring.inverse (ContinuousLinearMap.adjoint A ∘L A) (EuclideanSpace.single l 1)) =
      ∑ i, S (a i) (a i) := by
    simp only [hGinv, map_sum, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ l : Fin n, inner ℝ (a i) (EuclideanSpace.single l 1) • S (EuclideanSpace.single l 1) (a i)
        = S (∑ l : Fin n, inner ℝ (a i) (EuclideanSpace.single l 1) •
            EuclideanSpace.single l (1 : ℝ)) (a i) := by
          simp only [map_sum, map_smul, sum_apply, smul_apply]
      _ = S (a i) (a i) := by rw [hexp]
  rw [hH, hS]
private theorem contDiff_rn_continuousLinearMap_det : ∀ (n : ℕ) (k : WithTop ℕ∞), ContDiff ℝ k (fun T : Rn n →L[ℝ] Rn n ↦ T.det) := by
  intro n k
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have h : (fun T : Rn n →L[ℝ] Rn n ↦ T.det) = fun T ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (T (EuclideanSpace.single i (1 : ℝ))).ofLp (σ i) := by
    funext T
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
  rw [h]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
  exact ((EuclideanSpace.proj (σ i)).comp
    (ContinuousLinearMap.apply ℝ (Rn n) (EuclideanSpace.single i (1 : ℝ)))).contDiff
private theorem hasDerivAt_rn_det_one_add_smul_trace : ∀ (n : ℕ) (K : Rn n →L[ℝ] Rn n), HasDerivAt (fun t : ℝ ↦ (1 + t • K).det) (LinearMap.trace ℝ (Rn n) K.toLinearMap) 0 := by
  intro n K
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin n) (Fin n) ℝ, LinearMap.toMatrix b b K.toLinearMap = A :=
    ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ,
      (1 + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C).det.divX.divX = p := ⟨_, rfl⟩
  have hexp : ∀ t : ℝ, (1 + t • K).det = 1 + A.trace * t + p.eval t * t ^ 2 := fun t ↦ by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_one, map_add, map_smul,
      LinearMap.toMatrix_one, hA, Matrix.det_one_add_smul, hp]
  have hlin : HasDerivAt (fun t : ℝ ↦ A.trace * t) A.trace 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul A.trace
  have hquad : HasDerivAt (fun t : ℝ ↦ p.eval t * t ^ 2) 0 0 := by
    simpa using (p.hasDerivAt 0).fun_mul (hasDerivAt_pow 2 (0 : ℝ))
  have hg := (hlin.const_add 1).fun_add hquad
  rw [add_zero] at hg
  rw [LinearMap.trace_eq_matrix_trace ℝ b, hA]
  exact hg.congr_of_eventuallyEq (Filter.Eventually.of_forall hexp)
private theorem continuousLinearMap_det_contDiff_fderiv_eq_mul_trace : ∀ n : ℕ, ContDiff ℝ 1 (fun T : Rn n →L[ℝ] Rn n ↦ T.det) ∧ ∀ T H : Rn n →L[ℝ] Rn n, IsUnit T → fderiv ℝ (fun T : Rn n →L[ℝ] Rn n ↦ T.det) T H = T.det * LinearMap.trace ℝ (Rn n) (Ring.inverse T ∘L H).toLinearMap := by
  intro n
  have hC1 : ContDiff ℝ 1 (fun T : Rn n →L[ℝ] Rn n ↦ T.det) :=
    contDiff_rn_continuousLinearMap_det n 1
  refine ⟨hC1, fun T H hT ↦ ?_⟩
  have hTK : T * (Ring.inverse T ∘L H) = H := by
    rw [← ContinuousLinearMap.mul_def, ← mul_assoc, Ring.mul_inverse_cancel T hT, one_mul]
  have hfac : ∀ t : ℝ, T * (1 + t • (Ring.inverse T ∘L H)) = T + t • H := fun t ↦ by
    rw [mul_add, mul_one, ContinuousLinearMap.mul_def T, ContinuousLinearMap.comp_smul,
      ← ContinuousLinearMap.mul_def, hTK]
  have hline : HasDerivAt (fun t : ℝ ↦ (T + t • H).det)
      (T.det * LinearMap.trace ℝ (Rn n) (Ring.inverse T ∘L H).toLinearMap) 0 := by
    have hmul : (fun t : ℝ ↦ (T + t • H).det) =
        fun t ↦ T.det * (1 + t • (Ring.inverse T ∘L H)).det :=
      funext fun t ↦ by rw [← hfac t]; exact LinearMap.det_comp _ _
    rw [hmul]
    exact (hasDerivAt_rn_det_one_add_smul_trace n (Ring.inverse T ∘L H)).const_mul T.det
  have hγ : HasDerivAt (fun t : ℝ ↦ T + t • H) H 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add T
  have hchain := ((hC1.differentiable one_ne_zero) T).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ
    (show T = T + (0 : ℝ) • H by rw [zero_smul ℝ H, add_zero])
  exact hchain.unique hline
private theorem areaJacobian_contDiffOn_fderiv_eq_gram_trace : ∀ (n N : ℕ) (V : Set (Rn n)) (ψ : Rn n → Rn N), IsOpen V → ContDiffOn ℝ 2 ψ V → (∀ x ∈ V, Function.Injective (fderiv ℝ ψ x)) → ContDiffOn ℝ 1 (areaJacobian ψ) V ∧ ∀ x ∈ V, ∀ v : Rn n, fderiv ℝ (areaJacobian ψ) x v = areaJacobian ψ x * LinearMap.trace ℝ (Rn n) (Ring.inverse (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x) ∘L ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ (fderiv ℝ ψ) x v).toLinearMap := by
  intro n N V ψ hV hψ hinj
  obtain ⟨hGC, hGD⟩ := adjoint_comp_fderiv_contDiffOn_fderiv_eq_add n N V ψ hV hψ
  obtain ⟨hdetC, hdetD⟩ := continuousLinearMap_det_contDiff_fderiv_eq_mul_trace n
  have hJ : areaJacobian ψ = fun x ↦
      Real.sqrt (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x).det :=
    funext fun x ↦ areaJacobian_eq_sqrt_det_adjoint_comp ψ x
  have hJ0 : ∀ x ∈ V, areaJacobian ψ x ≠ 0 := fun x hx ↦ by
    rw [areaJacobian_eq_normDet]
    exact ((fderiv ℝ ψ x).toLinearMap.normDet_ne_zero_tfae.out 1 5).2 (hinj x hx)
  have hd0 : ∀ x ∈ V, (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x).det ≠ 0 :=
    fun x hx ↦ areaJacobian_sq_eq_det_adjoint_comp ψ x ▸ pow_ne_zero 2 (hJ0 x hx)
  refine ⟨?_, fun x hx v ↦ ?_⟩
  · rw [hJ]
    exact (hdetC.comp_contDiffOn hGC).sqrt hd0
  · have hGx := ((hGC.differentiableOn one_ne_zero x hx).differentiableAt
      (hV.mem_nhds hx)).hasFDerivAt
    have hdetx := ((hdetC.differentiable one_ne_zero)
      (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x)).hasFDerivAt
    have hc := hdetx.comp x hGx
    have hJx : HasFDerivAt (fun y ↦
        Real.sqrt (ContinuousLinearMap.adjoint (fderiv ℝ ψ y) ∘L fderiv ℝ ψ y).det) _ x :=
      hc.sqrt (hd0 x hx)
    rw [← hJ] at hJx
    obtain ⟨hunit, hsymm, -⟩ := gram_inverse_range_starProjection n N
      (LinearMap.range (fderiv ℝ ψ x).toLinearMap) (fderiv ℝ ψ x) (hinj x hx) rfl
    rw [hJx.fderiv, smul_apply, ContinuousLinearMap.comp_apply, hGD x hx v, hdetD _ _ hunit,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.toLinearMap_add, map_add,
      trace_comp_adjoint_comp_swap_of_symm n N (fderiv ℝ ψ x)
        (fderiv ℝ (fderiv ℝ ψ) x v) _ hsymm, Function.comp_apply,
      ← areaJacobian_eq_sqrt_det_adjoint_comp ψ x,
      ← areaJacobian_sq_eq_det_adjoint_comp ψ x, smul_eq_mul]
    field_simp [hJ0 x hx]
    ring
private theorem chart_tangential_coefficient_contDiffOn : ∀ (n N : ℕ) (V : Set (Rn n)) (ψ : Rn n → Rn N) (u : Rn n → Rn N), IsOpen V → ContDiffOn ℝ 2 ψ V → (∀ x ∈ V, Function.Injective (fderiv ℝ ψ x)) → ContDiffOn ℝ 1 u V → ContDiffOn ℝ 1 (fun x ↦ Ring.inverse (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x) (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) (u x))) V := by
  intro n N V ψ u hV hψ hinj hu
  have hA : ContDiffOn ℝ 1 (fderiv ℝ ψ) V := hψ.fderiv_of_isOpen hV (by norm_num)
  have hAs : ContDiffOn ℝ 1 (fun x ↦ ContinuousLinearMap.adjoint (fderiv ℝ ψ x)) V := by
    let adjR : (Rn n →L[ℝ] Rn N) →L[ℝ] Rn N →L[ℝ] Rn n :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Rn n) (F := Rn N)).toContinuousLinearEquiv
        |>.toContinuousLinearMap
    exact adjR.contDiff.comp_contDiffOn hA
  have hG : ContDiffOn ℝ 1 (fun x ↦ ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x) V :=
    hAs.clm_comp hA
  have hGi : ContDiffOn ℝ 1
      (fun x ↦ Ring.inverse (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x)) V := by
    intro x hx
    obtain ⟨U, hU⟩ := (gram_inverse_range_starProjection n N
      (LinearMap.range (fderiv ℝ ψ x).toLinearMap) (fderiv ℝ ψ x) (hinj x hx) rfl).1
    have hinv : ContDiffAt ℝ 1 Ring.inverse
        (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x) :=
      hU ▸ contDiffAt_ringInverse ℝ U
    exact (hinv.comp x (hG.contDiffAt (hV.mem_nhds hx))).contDiffWithinAt
  exact hGi.clm_apply (hAs.clm_apply hu)
private theorem chart_tangential_coefficient_trace_identity : ∀ (n N : ℕ) (V : Set (Rn n)) (ψ : Rn n → Rn N) (u : Rn n → Rn N), IsOpen V → ContDiffOn ℝ 2 ψ V → (∀ x ∈ V, Function.Injective (fderiv ℝ ψ x)) → ContDiffOn ℝ 1 u V → let a : Rn n → Rn n := fun x ↦ Ring.inverse (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x) (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) (u x)); ∀ x ∈ V, LinearMap.trace ℝ (Rn n) (fderiv ℝ a x).toLinearMap + LinearMap.trace ℝ (Rn n) (Ring.inverse (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x) ∘L ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ (fderiv ℝ ψ) x (a x)).toLinearMap = LinearMap.trace ℝ (Rn n) (Ring.inverse (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x) ∘L ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ u x).toLinearMap + inner ℝ (u x - fderiv ℝ ψ x (a x)) (∑ l : Fin n, fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single l 1) (Ring.inverse (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x) (EuclideanSpace.single l 1))) := by
  intro n N V ψ u hV hψ hinj hu a x hx
  have hxV : V ∈ 𝓝 x := hV.mem_nhds hx
  have hA : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) x) x :=
    (((hψ.fderiv_of_isOpen hV (m := 1) (by norm_num)).contDiffAt hxV).differentiableAt
      one_ne_zero).hasFDerivAt
  have hu' : HasFDerivAt u (fderiv ℝ u x) x :=
    ((hu.contDiffAt hxV).differentiableAt one_ne_zero).hasFDerivAt
  have ha' : HasFDerivAt a (fderiv ℝ a x) x :=
    (((chart_tangential_coefficient_contDiffOn n N V ψ u hV hψ hinj hu).contDiffAt
      hxV).differentiableAt one_ne_zero).hasFDerivAt
  have hS := (ContDiffAt.isSymmSndFDerivAt (hψ.contDiffAt (hV.mem_nhds hx)) (by norm_num)).eq
  have hGG : ∀ y ∈ V, ∀ w : Rn n, ContinuousLinearMap.adjoint (fderiv ℝ ψ y) (fderiv ℝ ψ y
      (Ring.inverse (ContinuousLinearMap.adjoint (fderiv ℝ ψ y) ∘L fderiv ℝ ψ y) w)) = w :=
    fun y hy w ↦ congrArg (fun T : Rn n →L[ℝ] Rn n ↦ T w) (Ring.mul_inverse_cancel _
      (gram_inverse_range_starProjection n N _ (fderiv ℝ ψ y) (hinj y hy) rfl).1)
  have hGa : ∀ y ∈ V, ContinuousLinearMap.adjoint (fderiv ℝ ψ y) (fderiv ℝ ψ y (a y)) =
      ContinuousLinearMap.adjoint (fderiv ℝ ψ y) (u y) := fun y hy ↦ hGG y hy _
  have hkey : ∀ c v : Rn n, inner ℝ (fderiv ℝ ψ x c) (fderiv ℝ u x v -
      (fderiv ℝ ψ x (fderiv ℝ a x v) + fderiv ℝ (fderiv ℝ ψ) x v (a x))) +
      inner ℝ (fderiv ℝ (fderiv ℝ ψ) x v c) (u x - fderiv ℝ ψ x (a x)) = 0 := by
    intro c v
    have hF := (hA.clm_apply (hasFDerivAt_const c x)).inner ℝ (hu'.sub (hA.clm_apply ha'))
    have hF0 : HasFDerivAt (fun y ↦ inner ℝ (fderiv ℝ ψ y c) (u y - fderiv ℝ ψ y (a y)))
        (0 : Rn n →L[ℝ] ℝ) x := by
      refine (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
      filter_upwards [hxV] with y hy
      rw [← ContinuousLinearMap.adjoint_inner_right, map_sub, hGa y hy, sub_self,
        inner_zero_right]
    have h := congrArg (fun L : Rn n →L[ℝ] ℝ ↦ L v) (hF.unique hF0)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, add_apply, sub_apply, Pi.sub_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add] using h
  obtain ⟨-, hsym, -⟩ :=
    gram_inverse_range_starProjection n N _ (fderiv ℝ ψ x) (hinj x hx) rfl
  have hterm : ∀ e : Rn n, inner ℝ e (fderiv ℝ a x e) + inner ℝ e ((Ring.inverse
      (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x) ∘L
      ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ (fderiv ℝ ψ) x (a x)) e) =
      inner ℝ e ((Ring.inverse (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x) ∘L
        ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ u x) e) +
      inner ℝ (u x - fderiv ℝ ψ x (a x)) (fderiv ℝ (fderiv ℝ ψ) x e (Ring.inverse
        (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x) e)) := by
    intro e
    have hk :=
      hkey (Ring.inverse (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x) e) e
    rw [inner_sub_right (fderiv ℝ ψ x _), inner_add_right (fderiv ℝ ψ x _), hS e (a x),
      ← ContinuousLinearMap.adjoint_inner_left (fderiv ℝ ψ x) (fderiv ℝ a x e), hGG x hx,
      real_inner_comm (u x - fderiv ℝ ψ x (a x))] at hk
    simp only [ContinuousLinearMap.comp_apply]
    rw [← hsym e, ← hsym e, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right]
    linarith
  have htr : ∀ T : Rn n →L[ℝ] Rn n, LinearMap.trace ℝ (Rn n) T.toLinearMap =
      ∑ l : Fin n, inner ℝ (EuclideanSpace.single l (1 : ℝ) : Rn n)
        (T (EuclideanSpace.single l 1)) := by
    intro T
    rw [LinearMap.trace_eq_sum_inner T.toLinearMap (EuclideanSpace.basisFun (Fin n) ℝ)]
    simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe]
  rw [htr, htr, htr, inner_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ hterm _
private theorem differentiableAt_range_starProjection : ∀ (n N : ℕ) (A : Rn n →L[ℝ] Rn N), Function.Injective A → DifferentiableAt ℝ (fun B : Rn n →L[ℝ] Rn N ↦ (LinearMap.range B.toLinearMap).starProjection) A := by
  intro n N A hA
  let adj : (Rn n →L[ℝ] Rn N) →L[ℝ] (Rn N →L[ℝ] Rn n) :=
    { toFun := fun B ↦ ContinuousLinearMap.adjoint B
      map_add' := fun B C ↦ by simp
      map_smul' := fun c B ↦ by simp
      cont := ContinuousLinearMap.adjoint.continuous }
  have hadj : ∀ B, adj B = ContinuousLinearMap.adjoint B := fun _ ↦ rfl
  let G : (Rn n →L[ℝ] Rn N) → (Rn n →L[ℝ] Rn n) := fun B ↦ (adj B).comp B
  have hGA : IsUnit (G A) := by
    have hinj : Function.Injective (G A) :=
      (ContinuousLinearMap.adjoint_comp_self_injective_iff A).2 hA
    exact ContinuousLinearMap.isUnit_iff_bijective.2
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have hS : ∀ᶠ B in 𝓝 A, IsUnit (G B) :=
    (adj.continuous.clm_comp continuous_id).continuousAt.eventually (Units.isOpen.mem_nhds hGA)
  have hformula : ∀ B : Rn n →L[ℝ] Rn N, IsUnit (G B) →
      (LinearMap.range B.toLinearMap).starProjection =
        B.comp ((Ring.inverse (G B)).comp (adj B)) := by
    intro B hB
    have hcancel : ∀ w, adj B (B (Ring.inverse (G B) (adj B w))) = adj B w := fun w ↦ by
      simpa [G] using
        congrArg (fun T : Rn n →L[ℝ] Rn n ↦ T (adj B w)) (Ring.mul_inverse_cancel _ hB)
    ext1 w
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self _ _) ?_
    rintro u ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.adjoint_inner_left]
    simp only [ContinuousLinearMap.comp_apply, map_sub]
    rw [← hadj, hcancel, sub_self, inner_zero_left]
  have hdiff : DifferentiableAt ℝ
      (fun B : Rn n →L[ℝ] Rn N ↦ B.comp ((Ring.inverse (G B)).comp (adj B))) A :=
    differentiableAt_id.clm_comp
      (((adj.differentiableAt.clm_comp differentiableAt_id).inverse hGA).clm_comp
        adj.differentiableAt)
  exact hdiff.congr_of_eventuallyEq (hS.mono fun B hB ↦ hformula B hB)
private theorem exists_local_leftInverse_of_injective_fderiv : ∀ (n N : ℕ) (ψ : Rn n → Rn N) (x₀ : Rn n), ContDiffAt ℝ 1 ψ x₀ → Function.Injective (fderiv ℝ ψ x₀) → ∃ g : Rn N → Rn n, DifferentiableAt ℝ g (ψ x₀) ∧ ∀ᶠ x in 𝓝 x₀, g (ψ x) = x := by
  intro n N ψ x₀ hψ hinj
  obtain ⟨L₀, hL₀⟩ := (fderiv ℝ ψ x₀).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let L : Rn N →L[ℝ] Rn n := LinearMap.toContinuousLinearMap L₀
  have hLA : L.comp (fderiv ℝ ψ x₀) = (ContinuousLinearEquiv.refl ℝ (Rn n) : Rn n →L[ℝ] Rn n) := by
    ext1 v
    exact LinearMap.congr_fun hL₀ v
  have hh : HasStrictFDerivAt (fun x ↦ L (ψ x))
      ((ContinuousLinearEquiv.refl ℝ (Rn n) : Rn n ≃L[ℝ] Rn n) : Rn n →L[ℝ] Rn n) x₀ := by
    rw [← hLA]
    exact L.hasStrictFDerivAt.comp x₀ (hψ.hasStrictFDerivAt one_ne_zero)
  refine ⟨fun y ↦ hh.localInverse _ _ _ (L y), ?_, ?_⟩
  · exact hh.to_localInverse.differentiableAt.comp (ψ x₀) L.differentiableAt
  · exact hh.eventually_left_inverse
private theorem exists_local_extension_tangentProjection : ∀ (n N : ℕ) (M : Set (Rn N)) (V : Set (Rn n)) (W : Set (Rn N)) (ψ : Rn n → Rn N), IsLocalParametrization 2 M V W ψ → (∀ x ∈ V, tangentSpaceT M (ψ x) = LinearMap.range (fderiv ℝ ψ x).toLinearMap) → ∀ x₀ ∈ V, ∃ Q : Rn N → (Rn N →L[ℝ] Rn N), DifferentiableAt ℝ Q (ψ x₀) ∧ tangentProjectionT M =ᶠ[𝓝[M] ψ x₀] Q ∧ ∀ᶠ x in 𝓝 x₀, Q (ψ x) = (LinearMap.range (fderiv ℝ ψ x).toLinearMap).starProjection := by
  intro n N M V W ψ hrep hT x₀ hx₀
  have h2 : ContDiffAt ℝ 2 ψ x₀ := hrep.contDiffOn.contDiffAt (hrep.isOpen_source.mem_nhds hx₀)
  have h1 : ContDiffAt ℝ 1 ψ x₀ := h2.of_le (by norm_num)
  have hA : DifferentiableAt ℝ (fderiv ℝ ψ) x₀ :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hinj : Function.Injective (fderiv ℝ ψ x₀) := hrep.injective_fderiv hx₀
  obtain ⟨g, hg, hgψ⟩ := exists_local_leftInverse_of_injective_fderiv n N ψ x₀ h1 hinj
  obtain ⟨U, hUg, hUo, hxU⟩ := _root_.eventually_nhds_iff.mp hgψ
  have hgx₀ : g (ψ x₀) = x₀ := hUg x₀ hxU
  have hy₀W : ψ x₀ ∈ W := by
    have h : ψ x₀ ∈ ψ '' V := ⟨x₀, hx₀, rfl⟩
    rw [hrep.image_eq] at h
    exact h.1
  obtain ⟨K, hKn, hKW, hK⟩ := local_compact_nhds (hrep.isOpen_target.mem_nhds hy₀W)
  have hcl : IsClosed (ψ '' ((V ∩ ψ ⁻¹' K) \ U)) :=
    (((hrep.isCompact_source_inter_preimage K hK hKW).diff hUo).image_of_continuousOn
      (hrep.contDiffOn.continuousOn.mono fun x hx ↦ hx.1.1)).isClosed
  have hy₀C : ψ x₀ ∉ ψ '' ((V ∩ ψ ⁻¹' K) \ U) := by
    rintro ⟨x, ⟨⟨hxV, -⟩, hxU'⟩, hx⟩
    rw [hrep.injOn hxV hx₀ hx] at hxU'
    exact hxU' hxU
  have hloc : ∀ᶠ z in 𝓝 (ψ x₀), z ∈ M → ∃ x ∈ U ∩ V, ψ x = z := by
    filter_upwards [hKn, hcl.isOpen_compl.mem_nhds hy₀C] with z hzK hzC hzM
    have hz : z ∈ ψ '' V := by rw [hrep.image_eq]; exact ⟨hKW hzK, hzM⟩
    obtain ⟨x, hxV, rfl⟩ := hz
    refine ⟨x, ⟨?_, hxV⟩, rfl⟩
    by_contra hxU'
    exact hzC ⟨x, ⟨⟨hxV, hzK⟩, hxU'⟩, rfl⟩
  let Pr : (Rn n →L[ℝ] Rn N) → (Rn N →L[ℝ] Rn N) :=
    fun B ↦ (LinearMap.range B.toLinearMap).starProjection
  refine ⟨fun z ↦ Pr (fderiv ℝ ψ (g z)), ?_, ?_, ?_⟩
  · have hPr : DifferentiableAt ℝ Pr (fderiv ℝ ψ (g (ψ x₀))) := by
      rw [hgx₀]; exact differentiableAt_range_starProjection n N _ hinj
    have hAg : DifferentiableAt ℝ (fderiv ℝ ψ) (g (ψ x₀)) := by rw [hgx₀]; exact hA
    exact hPr.comp (ψ x₀) (hAg.comp (ψ x₀) hg)
  · have key : ∀ K K' : Submodule ℝ (Rn N), K = K' → K.starProjection = K'.starProjection := by
      rintro K K' rfl; rfl
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [hloc] with z hz hzM
    obtain ⟨x, ⟨hxU', hxV⟩, rfl⟩ := hz hzM
    change (tangentSpaceT M (ψ x)).starProjection = Pr (fderiv ℝ ψ (g (ψ x)))
    rw [hUg x hxU']
    exact key _ _ (hT x hxV)
  · filter_upwards [hUo.mem_nhds hxU] with x hx
    show Pr (fderiv ℝ ψ (g (ψ x))) = _
    rw [hUg x hx]
private theorem fderiv_tangentProjection_eq_fderiv_fderiv_sub : ∀ (n N : ℕ) (ψ : Rn n → Rn N) (Q : Rn N → (Rn N →L[ℝ] Rn N)) (x₀ : Rn n), DifferentiableAt ℝ ψ x₀ → DifferentiableAt ℝ (fderiv ℝ ψ) x₀ → DifferentiableAt ℝ Q (ψ x₀) → (∀ᶠ x in 𝓝 x₀, ∀ v : Rn n, Q (ψ x) (fderiv ℝ ψ x v) = fderiv ℝ ψ x v) → ∀ a b : Rn n, fderiv ℝ Q (ψ x₀) (fderiv ℝ ψ x₀ a) (fderiv ℝ ψ x₀ b) = fderiv ℝ (fderiv ℝ ψ) x₀ a b - Q (ψ x₀) (fderiv ℝ (fderiv ℝ ψ) x₀ a b) := by
  intro n N ψ Q x₀ hψ hDψ hQ hfix a b
  have hc : HasFDerivAt (fun x ↦ Q (ψ x)) ((fderiv ℝ Q (ψ x₀)).comp (fderiv ℝ ψ x₀)) x₀ :=
    hQ.hasFDerivAt.comp x₀ hψ.hasFDerivAt
  have hu : HasFDerivAt (fun x ↦ fderiv ℝ ψ x b)
      ((fderiv ℝ ψ x₀).comp (0 : Rn n →L[ℝ] Rn n) + (fderiv ℝ (fderiv ℝ ψ) x₀).flip b) x₀ :=
    hDψ.hasFDerivAt.clm_apply (hasFDerivAt_const b x₀)
  have hG := hc.clm_apply hu
  have hGu : (fun x ↦ Q (ψ x) (fderiv ℝ ψ x b)) =ᶠ[𝓝 x₀] fun x ↦ fderiv ℝ ψ x b :=
    hfix.mono fun x hx ↦ hx b
  have h := congrArg (fun L ↦ L a) (hG.unique (hu.congr_of_eventuallyEq hGu))
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, zero_apply, map_zero,
    ContinuousLinearMap.flip_apply, zero_add] at h
  rw [eq_sub_iff_add_eq, add_comm]
  exact h
private theorem fderivWithin_tangentProjection_comp : ∀ (n N : ℕ) (M : Set (Rn N)) (V : Set (Rn n)) (ψ : Rn n → Rn N) (f g : Rn N → (Rn N →L[ℝ] Rn N)) (x₀ : Rn n), V ∈ 𝓝 x₀ → ψ '' V ⊆ M → DifferentiableAt ℝ ψ x₀ → DifferentiableAt ℝ g (ψ x₀) → f =ᶠ[𝓝[M] ψ x₀] g → ∀ a : Rn n, fderivWithin ℝ f M (ψ x₀) (fderiv ℝ ψ x₀ a) = fderiv ℝ g (ψ x₀) (fderiv ℝ ψ x₀ a) := by
  intro n N M V ψ f g x₀ hV hψV hψ hg hfg a
  have hmem : ψ x₀ ∈ M := hψV (mem_image_of_mem ψ (mem_of_mem_nhds hV))
  have hf : HasFDerivWithinAt f (fderiv ℝ g (ψ x₀)) M (ψ x₀) :=
    hg.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hfg (hfg.eq_of_nhdsWithin hmem)
  have hcone : fderiv ℝ ψ x₀ a ∈ tangentConeAt ℝ M (ψ x₀) := by
    refine tangentConeAt_mono hψV
      ((hψ.hasFDerivAt.hasFDerivWithinAt (s := V)).mapsTo_tangent_cone ?_)
    rw [tangentConeAt_of_mem_nhds hV]
    exact mem_univ a
  exact hf.differentiableWithinAt.hasFDerivWithinAt.unique_on hf hcone
private theorem tangent_basics :
    (∀ (n N : ℕ) (r : ℕ∞) (M : Set (Rn N)) (V : Set (Rn n)) (W : Set (Rn N))
      (ψ : Rn n → Rn N), 1 ≤ r → IsLocalParametrization r M V W ψ → ∀ x ∈ V,
        tangentSpaceT M (ψ x) = LinearMap.range (fderiv ℝ ψ x).toLinearMap) ∧
    (∀ (n N : ℕ) (r : ℕ∞) (M : Set (Rn N)), IsEuclideanSubmanifold (E := Rn n) r M →
      MeasurableSet M ∧ ContinuousOn (tangentProjectionT M) M) := by
  refine ⟨?_, ?_⟩
  · intro n N r M V W ψ hr hψ x hx
    have hy : ψ x ∈ M := (hψ.image_eq ▸ mem_image_of_mem ψ hx).2
    rw [tangentSpace_of_mem hy]
    exact IsLocalParametrization.tangentSpace_eq_range_fderiv hr hψ hx hy
  · intro n N r M hM
    refine ⟨IsEuclideanSubmanifold.measurableSet hM, (continuousOn_iff_continuous_domRestrict).2 ?_⟩
    exact (IsEuclideanSubmanifold.tangentProjection_continuous hM).congr
      (fun y ↦ (tangentProjection_of_mem y.2).symm)

private theorem second_fundamental_form_chart_formula : ∀ (n N : ℕ) (M : Set (Rn N)) (V : Set (Rn n)) (W : Set (Rn N)) (ψ : Rn n → Rn N), IsLocalParametrization 2 M V W ψ → ∀ x ∈ V, ∀ a b : Rn n, secondFundamentalFormT M (ψ x) (fderiv ℝ ψ x a) (fderiv ℝ ψ x b) = normalPartT M (ψ x) (fderiv ℝ (fderiv ℝ ψ) x a b) := by
  have hTH := tangent_basics
  intro n N M V W ψ hψ x₀ hx₀ a b
  have hT : ∀ x ∈ V, tangentSpaceT M (ψ x) = LinearMap.range (fderiv ℝ ψ x).toLinearMap :=
    hTH.1 n N 2 M V W ψ (by norm_num) hψ
  obtain ⟨Q, hQ, hPQ, hQψ⟩ :=
    exists_local_extension_tangentProjection n N M V W ψ hψ hT x₀ hx₀
  have hV : V ∈ 𝓝 x₀ := hψ.isOpen_source.mem_nhds hx₀
  have hψ2 := hψ.contDiffOn.contDiffAt hV
  have hψ1 : DifferentiableAt ℝ ψ x₀ := hψ2.differentiableAt (by norm_num)
  have hDψ : DifferentiableAt ℝ (fderiv ℝ ψ) x₀ :=
    (hψ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hψV : ψ '' V ⊆ M := hψ.image_eq ▸ inter_subset_right
  have hP₀ : tangentProjectionT M (ψ x₀) = Q (ψ x₀) :=
    hPQ.eq_of_nhdsWithin (hψV (mem_image_of_mem ψ hx₀))
  have hfix : ∀ᶠ x in 𝓝 x₀, ∀ v : Rn n, Q (ψ x) (fderiv ℝ ψ x v) = fderiv ℝ ψ x v :=
    hQψ.mono fun x hx v ↦ by
      rw [hx]
      exact Submodule.starProjection_eq_self_iff.2 (LinearMap.mem_range_self _ v)
  rw [secondFundamentalFormT, normalPartT,
    fderivWithin_tangentProjection_comp n N M V ψ (tangentProjectionT M) Q x₀ hV hψV hψ1
      hQ hPQ a,
    fderiv_tangentProjection_eq_fderiv_fderiv_sub n N ψ Q x₀ hψ1 hDψ hQ hfix a b, hP₀]
private theorem second_fundamental_form_coreT : ∀ (n N : ℕ) (M : Set (Rn N)), IsEuclideanSubmanifold (E := Rn n) 2 M → (∀ y ∈ M, ∀ τ ∈ tangentSpaceT M y, ∀ η ∈ tangentSpaceT M y, secondFundamentalFormT M y τ η = secondFundamentalFormT M y η τ ∧ ∀ v ∈ tangentSpaceT M y, inner ℝ (secondFundamentalFormT M y τ η) v = 0) ∧ ContinuousOn (meanCurvatureT M) M ∧ ∀ (Y : Rn N → Rn N) (y : Rn N), y ∈ M → DifferentiableAt ℝ Y y → (∀ z ∈ M, ∀ v ∈ tangentSpaceT M z, inner ℝ (Y z) v = 0) → ∀ τ ∈ tangentSpaceT M y, ∀ η ∈ tangentSpaceT M y, inner ℝ η (fderiv ℝ Y y τ) = -inner ℝ (Y y) (secondFundamentalFormT M y τ η) := by
  have hTH := tangent_basics
  intro n N M hM
  have hR : ∀ (V : Set (Rn n)) (W : Set (Rn N)) (ψ : Rn n → Rn N),
      IsLocalParametrization 2 M V W ψ →
        ∀ x ∈ V, tangentSpaceT M (ψ x) = LinearMap.range (fderiv ℝ ψ x).toLinearMap :=
    fun V W ψ hψ ↦ hTH.1 n N 2 M V W ψ (by norm_num) hψ
  have hC : ∀ (V : Set (Rn n)) (W : Set (Rn N)) (ψ : Rn n → Rn N),
      IsLocalParametrization 2 M V W ψ → ∀ x ∈ V, ∀ a b : Rn n,
        secondFundamentalFormT M (ψ x) (fderiv ℝ ψ x a) (fderiv ℝ ψ x b) =
          normalPartT M (ψ x) (fderiv ℝ (fderiv ℝ ψ) x a b) :=
    fun V W ψ hψ ↦ second_fundamental_form_chart_formula n N M V W ψ hψ
  refine ⟨second_fundamental_form_symm_normal_of_chart_formula n N M hM hR hC, ?_,
    inner_fderiv_normal_field_eq_neg_second_fundamental_form n N M hM hR hC⟩
  exact continuousOn_of_continuousOn_comp_localParametrization n N 2 M (Rn N)
    (meanCurvatureT M) hM fun V W ψ hψ ↦
      mean_curvature_comp_chart_continuousOn n N M V W ψ hψ (hTH.2 n N 2 M hM).2
        (hR V W ψ hψ) (hC V W ψ hψ)
private theorem chart_divergence_density_formula : ∀ (n N : ℕ) (M : Set (Rn N)) (V : Set (Rn n)) (W : Set (Rn N)) (ψ : Rn n → Rn N) (Y : Rn N → Rn N), IsLocalParametrization 2 M V W ψ → ContDiff ℝ 1 Y → ∃ w : Rn n → Rn n, ContDiffOn ℝ 1 w V ∧ (∀ x ∈ V, Y (ψ x) = 0 → w x = 0) ∧ ∀ x ∈ V, LinearMap.trace ℝ (Rn n) (fderiv ℝ w x).toLinearMap = areaJacobian ψ x * (tangentialDivergenceT M Y (ψ x) + inner ℝ (Y (ψ x)) (meanCurvatureT M (ψ x))) := by
  have hTH := tangent_basics
  intro n N M V W ψ Y hψ hY
  have hV : IsOpen V := hψ.isOpen_source
  have hψ2 : ContDiffOn ℝ 2 ψ V := hψ.contDiffOn
  have hinj : ∀ x ∈ V, Function.Injective (fderiv ℝ ψ x) := fun x hx ↦ hψ.injective_fderiv hx
  have hu : ContDiffOn ℝ 1 (fun x ↦ Y (ψ x)) V := hY.comp_contDiffOn (hψ2.of_le (by norm_num))
  obtain ⟨hJ, hDJ⟩ :=
    areaJacobian_contDiffOn_fderiv_eq_gram_trace n N V ψ hV hψ2 hinj
  have ha := chart_tangential_coefficient_contDiffOn n N V ψ _ hV hψ2 hinj hu
  refine ⟨fun x ↦ areaJacobian ψ x • Ring.inverse
      (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) ∘L fderiv ℝ ψ x)
      (ContinuousLinearMap.adjoint (fderiv ℝ ψ x) (Y (ψ x))), hJ.smul ha,
    fun x _ h0 ↦ by simp only [h0, map_zero, smul_zero], fun x hx ↦ ?_⟩
  have hxV : V ∈ 𝓝 x := hV.mem_nhds hx
  have hT : tangentSpaceT M (ψ x) = LinearMap.range (fderiv ℝ ψ x).toLinearMap :=
    hTH.1 n N 2 M V W ψ (by norm_num) hψ x hx
  have hsr (f : Rn n →L[ℝ] ℝ) (v : Rn n) :
      LinearMap.trace ℝ (Rn n) (f.smulRight v).toLinearMap = f v :=
    LinearMap.trace_smulRight f.toLinearMap v
  rw [fderiv_fun_smul (hJ.contDiffAt hxV).differentiableAt_one
      (ha.contDiffAt hxV).differentiableAt_one, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, smul_eq_mul, hsr, hDJ x hx]
  have hcore :=
    chart_tangential_coefficient_trace_identity n N V ψ _ hV hψ2 hinj hu x hx
  dsimp only at hcore
  rw [fderiv_fun_comp x (hY.differentiable one_ne_zero _)
    ((hψ2.contDiffAt hxV).differentiableAt (by norm_num)), inner_sub_left] at hcore
  have hP := (gram_inverse_range_starProjection n N (tangentSpaceT M (ψ x))
    (fderiv ℝ ψ x) (hinj x hx) hT).2.2
  rw [chart_tangentialDivergence_eq_gram_trace n N M (ψ x) (fderiv ℝ ψ x) Y
      (hinj x hx) hT,
    chart_meanCurvature_eq_normalPart_gram_sum n N M (ψ x) (fderiv ℝ ψ x)
      (fderiv ℝ (fderiv ℝ ψ) x) (hinj x hx) hT
      (second_fundamental_form_chart_formula n N M V W ψ hψ x hx),
    normalPartT, tangentProjectionT, inner_sub_right,
    ← Submodule.inner_starProjection_left_eq_right, hP, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  linear_combination areaJacobian ψ x * hcore
private theorem submanifold_divergence_identity_compactT : ∀ (n N : ℕ) (M S : Set (Rn N)) (Y : Rn N → Rn N), IsEuclideanSubmanifold (E := Rn n) 2 M → ContDiff ℝ 1 Y → IsClosed S → (∀ x ∉ S, Y x = 0) → IsCompact (M ∩ S) → IntegrableOn (tangentialDivergenceT M Y) M μHE[n] ∧ IntegrableOn (fun y ↦ inner ℝ (Y y) (meanCurvatureT M y)) M μHE[n] ∧ ∫ y in M, tangentialDivergenceT M Y y ∂μHE[n] = -∫ y in M, inner ℝ (Y y) (meanCurvatureT M y) ∂μHE[n] := by
  have hTH := tangent_basics
  intro n N M S Y hM hY hS hYS hMS
  obtain ⟨hMmeas, hP⟩ := hTH.2 n N 2 M hM
  have hH : ContinuousOn (meanCurvatureT M) M :=
    (second_fundamental_form_coreT n N M hM).2.1
  have hfin : ∀ C ⊆ M, IsCompact C → μHE[n] C < ⊤ :=
    (isEuclideanSubmanifold_hausdorff_finite_pos n N 2 M hM).1
  obtain ⟨hdiv, hinner⟩ := tangentialDivergence_meanCurvature_integrableOn n N M S Y
    hMmeas hP hH hfin hY hS hYS hMS
  refine ⟨hdiv, hinner, ?_⟩
  obtain ⟨p, ζ, O, hO, hMSO, hζsum, hζ⟩ := exists_finite_contDiff_partition_near_compact
    N (M ∩ S) (fun U ↦ ∃ (V : Set (Rn n)) (ψ : Rn n → Rn N),
      IsLocalParametrization 2 M V U ψ) hMS fun y hy ↦ by
    obtain ⟨V, W, ψ, hyW, hψ⟩ := hM.2 y hy.1
    exact ⟨W, hψ.isOpen_target, hyW, V, ψ, hψ⟩
  have hloc : ∀ q, IntegrableOn (fun y ↦ tangentialDivergenceT M (fun z ↦ ζ q z • Y z) y +
        inner ℝ (ζ q y • Y y) (meanCurvatureT M y)) M μHE[n] ∧
      ∫ y in M, (tangentialDivergenceT M (fun z ↦ ζ q z • Y z) y +
        inner ℝ (ζ q y • Y y) (meanCurvatureT M y)) ∂μHE[n] = 0 := by
    intro q
    obtain ⟨hζq, hζK, U, ⟨V, ψ, hψ⟩, hKU⟩ := hζ q
    have hK : IsCompact (tsupport (ζ q)) := hζK.isCompact
    have hYq : ContDiff ℝ 1 (fun z ↦ ζ q z • Y z) := hζq.smul hY
    have hvan : ∀ y ∉ tsupport (ζ q), (fun z ↦ ζ q z • Y z) =ᶠ[𝓝 y] 0 := fun y hy ↦ by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp only [hz, Pi.zero_apply, zero_smul]
    have hYq0 : ∀ y ∉ tsupport (ζ q), ζ q y • Y y = 0 := fun y hy ↦ (hvan y hy).eq_of_nhds
    have hMK : IsCompact (M ∩ tsupport (ζ q)) := by
      have himg : ψ '' (V ∩ ψ ⁻¹' tsupport (ζ q)) = M ∩ tsupport (ζ q) := by
        ext z
        constructor
        · rintro ⟨x, ⟨hxV, hxK⟩, rfl⟩
          have h : ψ x ∈ U ∩ M := hψ.image_eq ▸ mem_image_of_mem ψ hxV
          exact ⟨h.2, hxK⟩
        · rintro ⟨hzM, hzK⟩
          have h : z ∈ ψ '' V := by
            rw [hψ.image_eq]
            exact ⟨hKU hzK, hzM⟩
          obtain ⟨x, hxV, rfl⟩ := h
          exact ⟨x, ⟨hxV, hzK⟩, rfl⟩
      rw [← himg]
      exact (hψ.isCompact_source_inter_preimage _ hK hKU).image_of_continuousOn
        (hψ.contDiffOn.continuousOn.mono inter_subset_left)
    obtain ⟨hdq, hiq⟩ := tangentialDivergence_meanCurvature_integrableOn n N M
      (tsupport (ζ q)) (fun z ↦ ζ q z • Y z) hMmeas hP hH hfin hYq (isClosed_tsupport _) hYq0 hMK
    refine ⟨hdq.add hiq, ?_⟩
    obtain ⟨w, hw, hw0, htr⟩ := chart_divergence_density_formula n N M V U ψ
      (fun z ↦ ζ q z • Y z) hψ hYq
    refine chart_setIntegral_eq_zero_of_trace_fderiv_eq n N 2 M V U (tsupport (ζ q)) ψ
      (fun y ↦ tangentialDivergenceT M (fun z ↦ ζ q z • Y z) y +
        inner ℝ (ζ q y • Y y) (meanCurvatureT M y)) w one_le_two hψ hMmeas hK hKU
      (fun y _ hy ↦ ?_) hw (fun x hx hxK ↦ hw0 x hx (hYq0 _ hxK)) htr
    have hD : fderiv ℝ (fun z ↦ ζ q z • Y z) y = 0 := by
      rw [(hvan y hy).fderiv_eq, fderiv_zero, Pi.zero_apply]
    simp only [tangentialDivergenceT, hD, zero_apply, inner_zero_right,
      Finset.sum_const_zero, hYq0 y hy, inner_zero_left, add_zero]
  have hsum := tangentialDivergence_add_inner_eq_sum_partition N p M S O Y ζ hY
    (fun q ↦ (hζ q).1) hS hYS hO hMSO hζsum
  rw [eq_neg_iff_add_eq_zero, ← integral_add hdiv hinner, setIntegral_congr_fun hMmeas hsum,
    integral_finsetSum _ fun q _ ↦ (hloc q).1]
  exact Finset.sum_eq_zero fun q _ ↦ (hloc q).2

theorem secondFundamentalForm_symm {n N : ℕ} {M : Set (Rn N)}
    (hM : IsEuclideanSubmanifold (E := Rn n) 2 M) :
    ∀ (y : Rn N) (hy : y ∈ M) (τ η : Rn N), τ ∈ tangentSpace M y hy → η ∈ tangentSpace M y hy →
      secondFundamentalForm M y hy τ η = secondFundamentalForm M y hy η τ ∧
        ∀ v ∈ tangentSpace M y hy, inner ℝ (secondFundamentalForm M y hy τ η) v = 0 := by
  intro y hy τ η hτ hη
  have h := (second_fundamental_form_coreT n N M hM).1 y hy
  rw [← tangentSpace_of_mem hy] at hτ hη
  have h' := h τ hτ η hη
  simpa only [secondFundamentalForm_eq_secondFundamentalFormT hy, ← tangentSpace_of_mem hy] using h'

theorem continuous_meanCurvature {n N : ℕ} {M : Set (Rn N)}
    (hM : IsEuclideanSubmanifold (E := Rn n) 2 M) :
    Continuous (fun y : M ↦ meanCurvature M y.1 y.2) := by
  have h := (second_fundamental_form_coreT n N M hM).2.1
  rw [continuousOn_iff_continuous_domRestrict] at h
  exact h.congr (fun y ↦ (meanCurvature_eq_meanCurvatureT y.2).symm)

theorem inner_fderiv_normalField_eq_neg_secondFundamentalForm {n N : ℕ} {M : Set (Rn N)}
    (hM : IsEuclideanSubmanifold (E := Rn n) 2 M) :
    ∀ (Y : Rn N → Rn N) (y : Rn N) (hy : y ∈ M), DifferentiableAt ℝ Y y →
      (∀ z (hz : z ∈ M) (v : Rn N), v ∈ tangentSpace M z hz → inner ℝ (Y z) v = 0) →
      ∀ τ ∈ tangentSpace M y hy, ∀ η ∈ tangentSpace M y hy,
        inner ℝ η (fderiv ℝ Y y τ) = -inner ℝ (Y y) (secondFundamentalForm M y hy τ η) := by
  intro Y y hy hY hYtan τ hτ η hη
  have h := (second_fundamental_form_coreT n N M hM).2.2 Y y hy hY
    (fun z hz v hv ↦ hYtan z hz v (by rwa [tangentSpace_of_mem hz] at hv)) τ
    (by rwa [← tangentSpace_of_mem hy] at hτ) η (by rwa [← tangentSpace_of_mem hy] at hη)
  simpa only [secondFundamentalForm_eq_secondFundamentalFormT hy] using h

theorem submanifold_divergence_identity_compact :
    ∀ (n N : ℕ) (M S : Set (Rn N)) (Y : Rn N → Rn N), IsEuclideanSubmanifold (E := Rn n) 2 M →
      ContDiff ℝ 1 Y → IsClosed S → (∀ x ∉ S, Y x = 0) → IsCompact (M ∩ S) →
      Integrable (fun y : M ↦ tangentialDivergence M Y y.1 y.2) (μHE[n].comap Subtype.val) ∧
      Integrable (fun y : M ↦ inner ℝ (Y y.1) (meanCurvature M y.1 y.2))
        (μHE[n].comap Subtype.val) ∧
      ∫ y : M, tangentialDivergence M Y y.1 y.2 ∂(μHE[n].comap Subtype.val) =
        -∫ y : M, inner ℝ (Y y.1) (meanCurvature M y.1 y.2) ∂(μHE[n].comap Subtype.val) := by
  intro n N M S Y hM hY hS hYS hMS
  have hMmeas : MeasurableSet M := IsEuclideanSubmanifold.measurableSet hM
  obtain ⟨hdiv, hinner, hval⟩ := submanifold_divergence_identity_compactT n N M S Y hM hY hS hYS hMS
  have hdiv' : Integrable (fun y : M ↦ tangentialDivergence M Y y.1 y.2)
      (μHE[n].comap Subtype.val) :=
    ((integrableOn_iff_comap_subtypeVal hMmeas).1 hdiv).congr
      (Eventually.of_forall fun y ↦ (tangentialDivergence_eq_tangentialDivergenceT y.2 Y).symm)
  have hinner' : Integrable (fun y : M ↦ inner ℝ (Y y.1) (meanCurvature M y.1 y.2))
      (μHE[n].comap Subtype.val) :=
    ((integrableOn_iff_comap_subtypeVal hMmeas).1 hinner).congr
      (Eventually.of_forall fun y ↦ by
        rw [Function.comp_apply, (meanCurvature_eq_meanCurvatureT y.2).symm])
  refine ⟨hdiv', hinner', ?_⟩
  have h1a : (fun y : M ↦ tangentialDivergence M Y y.1 y.2) =
      (fun y : M ↦ tangentialDivergenceT M Y y.1) := by
    funext y
    exact tangentialDivergence_eq_tangentialDivergenceT y.2 Y
  have h1 : ∫ y : M, tangentialDivergence M Y y.1 y.2 ∂(μHE[n].comap Subtype.val) =
      ∫ y in M, tangentialDivergenceT M Y y ∂μHE[n] := by
    rw [integral_congr_ae (Eventually.of_forall (fun y : M ↦ congrFun h1a y)),
      integral_subtype_comap hMmeas (f := fun z ↦ tangentialDivergenceT M Y z)]
  have h2a : (fun y : M ↦ inner ℝ (Y y.1) (meanCurvature M y.1 y.2)) =
      (fun y : M ↦ inner ℝ (Y y.1) (meanCurvatureT M y.1)) := by
    funext y
    rw [(meanCurvature_eq_meanCurvatureT y.2).symm]
  have h2 : ∫ y : M, inner ℝ (Y y.1) (meanCurvature M y.1 y.2) ∂(μHE[n].comap Subtype.val) =
      ∫ y in M, inner ℝ (Y y) (meanCurvatureT M y) ∂μHE[n] := by
    rw [integral_congr_ae (Eventually.of_forall (fun y : M ↦ congrFun h2a y)),
      integral_subtype_comap hMmeas (f := fun z ↦ inner ℝ (Y z) (meanCurvatureT M z))]
  rw [h1, h2]
  exact hval

end DifferentialGeometry.Analysis.GeometricMeasure.Submanifold
