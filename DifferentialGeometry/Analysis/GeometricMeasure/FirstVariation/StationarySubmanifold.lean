/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Submanifold.DivergenceIdentity
public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.SubmanifoldVariation
@[expose] public section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation
open DifferentialGeometry.Analysis.GeometricMeasure.Submanifold
local notation "Rn" n:max => EuclideanSpace ℝ (Fin n)

private noncomputable def tangentSpaceOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (y : E) : Submodule ℝ E :=
  Submodule.span ℝ {v : E | ∃ γ : ℝ → E, ContDiffOn ℝ 1 γ (Ioo (-1) 1) ∧
    MapsTo γ (Ioo (-1) 1) M ∧ γ 0 = y ∧ HasDerivAt γ v 0}

private theorem tangentSpaceOn_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Set E} {y : E} (hy : y ∈ M) :
    tangentSpaceOn M y = tangentSpace M y hy := rfl

private noncomputable def tangentProjectionOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : Set E) (y : E) : E →L[ℝ] E :=
  (tangentSpaceOn M y).starProjection

private theorem tangentProjectionOn_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Set E} {y : E} (hy : y ∈ M) :
    tangentProjectionOn M y = tangentProjection M y hy := rfl

private theorem tangentProjectionOn_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (y : E) :
    tangentProjectionOn M y = (tangentSpaceOn M y).starProjection := rfl

private noncomputable def normalPartOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (y v : E) : E :=
  v - tangentProjectionOn M y v

private theorem normalPartOn_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Set E} {y : E} (hy : y ∈ M) (v : E) :
    normalPartOn M y v = normalPart M y hy v := rfl

private noncomputable def tangentFrameOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (y : E) :
    Fin (Module.finrank ℝ (tangentSpaceOn M y)) → E :=
  fun i ↦ ((stdOrthonormalBasis ℝ (tangentSpaceOn M y)) i : E)

private noncomputable def tangentialDivergenceOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : Set E) (X : E → E) (y : E) : ℝ :=
  ∑ i, inner ℝ (tangentFrameOn M y i) (fderiv ℝ X y (tangentFrameOn M y i))

private theorem tangentialDivergenceOn_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Set E} {y : E} (hy : y ∈ M)
    (X : E → E) : tangentialDivergenceOn M X y = tangentialDivergence M X y hy := rfl

private noncomputable def secondFundamentalFormOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : Set E) (y τ η : E) : E :=
  fderivWithin ℝ (tangentProjectionOn M) M y τ η

private theorem secondFundamentalFormOn_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Set E} {y : E} (hy : y ∈ M) (τ η : E) :
    secondFundamentalFormOn M y τ η = secondFundamentalForm M y hy τ η := by
  classical
  have h : ∀ z ∈ M, tangentProjectionOn M z =
      (fun w : E ↦ if h : w ∈ M then tangentProjection M w h else 0) z := by
    intro z hz
    change tangentProjectionOn M z = (if h : z ∈ M then tangentProjection M z h else 0)
    rw [dite_eq_left hz]
    exact tangentProjectionOn_of_mem hz
  rw [secondFundamentalFormOn, secondFundamentalForm,
    fderivWithin_congr h (h y hy)]

private noncomputable def meanCurvatureOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : Set E) (y : E) : E :=
  ∑ i, secondFundamentalFormOn M y (tangentFrameOn M y i) (tangentFrameOn M y i)

private theorem meanCurvatureOn_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Set E} {y : E} (hy : y ∈ M) :
    meanCurvatureOn M y = meanCurvature M y hy := by
  simp only [meanCurvatureOn, meanCurvature, secondFundamentalFormOn_of_mem hy,
    tangentFrameOn, tangentSpaceOn_of_mem hy]
  rfl

private noncomputable def secondVariationIntegrandOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : Set E) (φ : ℝ → E → E) (y : E) : ℝ :=
  let X := initialVelocity φ
  let τ := tangentFrameOn M y
  tangentialDivergenceOn M (initialAcceleration φ) y + tangentialDivergenceOn M X y ^ 2 +
    ∑ i, ‖normalPartOn M y (fderiv ℝ X y (τ i))‖ ^ 2 -
    ∑ i, ∑ j, inner ℝ (τ i) (fderiv ℝ X y (τ j)) * inner ℝ (τ j) (fderiv ℝ X y (τ i))

private theorem secondVariationIntegrandOn_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Set E} {φ : ℝ → E → E} {y : E}
    (hy : y ∈ M) : secondVariationIntegrandOn M φ y = secondVariationIntegrand M φ y hy := by
  simp only [secondVariationIntegrandOn, secondVariationIntegrand,
    tangentialDivergenceOn_of_mem hy, normalPartOn_of_mem hy,
    tangentFrameOn, tangentSpaceOn_of_mem hy]
  rfl

private noncomputable def stableSecondVariationIntegrandOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : Set E) (φ : ℝ → E → E) (y : E) : ℝ :=
  let X := initialVelocity φ
  let τ := tangentFrameOn M y
  ∑ i, ‖normalPartOn M y (fderiv ℝ X y (τ i))‖ ^ 2 -
    ∑ i, ∑ j, inner ℝ (X y) (secondFundamentalFormOn M y (τ i) (τ j)) ^ 2

private theorem stableSecondVariationIntegrandOn_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Set E} {φ : ℝ → E → E} {y : E}
    (hy : y ∈ M) :
    stableSecondVariationIntegrandOn M φ y = stableSecondVariationIntegrand M φ y hy := by
  simp only [stableSecondVariationIntegrandOn, stableSecondVariationIntegrand,
    normalPartOn_of_mem hy, secondFundamentalFormOn_of_mem hy,
    tangentFrameOn, tangentSpaceOn_of_mem hy]
  rfl

private theorem continuousOn_tangentProjectionOn {n N : ℕ} {r : ℕ∞} {M : Set (Rn N)}
    (hM : IsEuclideanSubmanifold (E := Rn n) r M) : ContinuousOn (tangentProjectionOn M) M :=
  (continuousOn_iff_continuous_domRestrict).2
    ((IsEuclideanSubmanifold.tangentProjection_continuous hM).congr
      (fun y ↦ (tangentProjectionOn_of_mem y.2).symm))

private theorem integral_tangentialDivergence_subtype {n N : ℕ} {M : Set (Rn N)}
    (hM : MeasurableSet M) (X : Rn N → Rn N) :
    ∫ y : M, tangentialDivergence M X y.1 y.2 ∂(μHE[n].comap Subtype.val) =
      ∫ y in M, tangentialDivergenceOn M X y ∂μHE[n] := by
  have h1a : (fun y : M ↦ tangentialDivergence M X y.1 y.2) =
      (fun y : M ↦ tangentialDivergenceOn M X y.1) := by
    funext y
    exact (tangentialDivergenceOn_of_mem y.2 X).symm
  rw [integral_congr_ae (Eventually.of_forall (fun y : M ↦ congrFun h1a y)),
    integral_subtype_comap hM (f := fun z ↦ tangentialDivergenceOn M X z)]

private theorem integral_meanCurvature_subtype {n N : ℕ} {M : Set (Rn N)}
    (hM : MeasurableSet M) (Y : Rn N → Rn N) :
    ∫ y : M, inner ℝ (Y y.1) (meanCurvature M y.1 y.2) ∂(μHE[n].comap Subtype.val) =
      ∫ y in M, inner ℝ (Y y) (meanCurvatureOn M y) ∂μHE[n] := by
  have h1a : (fun y : M ↦ inner ℝ (Y y.1) (meanCurvature M y.1 y.2)) =
      (fun y : M ↦ inner ℝ (Y y.1) (meanCurvatureOn M y.1)) := by
    funext y
    rw [(meanCurvatureOn_of_mem y.2).symm]
  rw [integral_congr_ae (Eventually.of_forall (fun y : M ↦ congrFun h1a y)),
    integral_subtype_comap hM (f := fun z ↦ inner ℝ (Y z) (meanCurvatureOn M z))]

private theorem integral_secondVariationIntegrand_subtype {n N : ℕ} {M : Set (Rn N)}
    (hM : MeasurableSet M) (φ : ℝ → Rn N → Rn N) :
    ∫ y : M, secondVariationIntegrand M φ y.1 y.2 ∂(μHE[n].comap Subtype.val) =
      ∫ y in M, secondVariationIntegrandOn M φ y ∂μHE[n] := by
  have h1a : (fun y : M ↦ secondVariationIntegrand M φ y.1 y.2) =
      (fun y : M ↦ secondVariationIntegrandOn M φ y.1) := by
    funext y
    exact (secondVariationIntegrandOn_of_mem y.2).symm
  rw [integral_congr_ae (Eventually.of_forall (fun y : M ↦ congrFun h1a y)),
    integral_subtype_comap hM (f := fun z ↦ secondVariationIntegrandOn M φ z)]

def IsStationaryIn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (n : ℕ) (M U : Set E) : Prop :=
  (∀ K, IsCompact K → K ⊆ U → μHE[n] (M ∩ K) < ⊤) ∧
    ∀ (K : Set E) (φ : ℝ → E → E), IsAdmissibleDeformation 2 U K φ →
      (∀ᶠ t in 𝓝 (0 : ℝ), deformedArea n M K φ t < ⊤) →
      HasDerivAt (fun t => (deformedArea n M K φ t).toReal) 0 0

private theorem integral_stableSecondVariationIntegrand_subtype {n N : ℕ} {M : Set (Rn N)}
    (hM : MeasurableSet M) (φ : ℝ → Rn N → Rn N) :
    ∫ y : M, stableSecondVariationIntegrand M φ y.1 y.2 ∂(μHE[n].comap Subtype.val) =
      ∫ y in M, stableSecondVariationIntegrandOn M φ y ∂μHE[n] := by
  have h1a : (fun y : M ↦ stableSecondVariationIntegrand M φ y.1 y.2) =
      (fun y : M ↦ stableSecondVariationIntegrandOn M φ y.1) := by
    funext y
    exact (stableSecondVariationIntegrandOn_of_mem y.2).symm
  rw [integral_congr_ae (Eventually.of_forall (fun y : M ↦ congrFun h1a y)),
    integral_subtype_comap hM (f := fun z ↦ stableSecondVariationIntegrandOn M φ z)]

private theorem continuousOn_meanCurvatureOn {n N : ℕ} {M : Set (Rn N)}
    (hM : IsEuclideanSubmanifold (E := Rn n) 2 M) : ContinuousOn (meanCurvatureOn M) M :=
  (continuousOn_iff_continuous_domRestrict).2
    ((continuous_meanCurvature hM).congr (fun y ↦ (meanCurvatureOn_of_mem y.2).symm))

private theorem stable_second_variation_integrand_integrableOn : ∀ (n N : ℕ) (M K : Set (EuclideanSpace ℝ (Fin N))) (φ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), MeasurableSet M → ContinuousOn (tangentProjectionOn M) M → ContDiff ℝ 1 (initialVelocity φ) → IsClosed K → (∀ x ∉ K, initialVelocity φ x = 0) → IsCompact (M ∩ K) → μHE[n] (M ∩ K) < ⊤ → (∀ y ∈ M, ∀ τ ∈ tangentSpaceOn M y, ∀ η ∈ tangentSpaceOn M y, inner ℝ η (fderiv ℝ (initialVelocity φ) y τ) = -inner ℝ (initialVelocity φ y) (secondFundamentalFormOn M y τ η)) → (∀ y ∈ M, y ∉ K → stableSecondVariationIntegrandOn M φ y = 0) ∧ IntegrableOn (stableSecondVariationIntegrandOn M φ) M μHE[n] := by
  intro n N M K φ hM hP hX hK hXK hMK hfin hB
  have hD0 : ∀ y, y ∉ K → fderiv ℝ (initialVelocity φ) y = 0 := by
    intro y hy
    have hev : initialVelocity φ =ᶠ[𝓝 y] fun _ => (0 : EuclideanSpace ℝ (Fin N)) := by
      filter_upwards [hK.isOpen_compl.mem_nhds hy] with x hx using hXK x hx
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hS0 : ∀ y ∈ M, y ∉ K → stableSecondVariationIntegrandOn M φ y = 0 := by
    intro y _ hy
    simp [stableSecondVariationIntegrandOn, normalPartOn, hD0 y hy, hXK y hy]
  refine ⟨hS0, ?_⟩
  have htr : ∀ (y : EuclideanSpace ℝ (Fin N)) (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)),
      ∑ i, inner ℝ (tangentFrameOn M y i) (L (tangentFrameOn M y i)) =
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (L ∘L tangentProjectionOn M y).toLinearMap := by
    intro y L
    have hLP : (L ∘L tangentProjectionOn M y).toLinearMap =
        (L.toLinearMap ∘ₗ (tangentSpaceOn M y).subtype) ∘ₗ
          (tangentSpaceOn M y).orthogonalProjectionOnto.toLinearMap := rfl
    rw [hLP, LinearMap.trace_comp_comm',
      LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ (tangentSpaceOn M y))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
      Submodule.coe_subtype, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    rfl
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun y =>
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) ((ContinuousLinearMap.adjoint (fderiv ℝ (initialVelocity φ) y) ∘L
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) - tangentProjectionOn M y) ∘L
          fderiv ℝ (initialVelocity φ) y) ∘L tangentProjectionOn M y).toLinearMap -
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) ((ContinuousLinearMap.adjoint (fderiv ℝ (initialVelocity φ) y) ∘L
        tangentProjectionOn M y ∘L fderiv ℝ (initialVelocity φ) y) ∘L
          tangentProjectionOn M y).toLinearMap
  have hSF : ∀ y ∈ M, stableSecondVariationIntegrandOn M φ y = F y := by
    intro y hy
    have horth : ∀ v : EuclideanSpace ℝ (Fin N),
        inner ℝ (v - tangentProjectionOn M y v) (tangentProjectionOn M y v) = 0 := fun v =>
      Submodule.starProjection_inner_eq_zero v _
        (Submodule.starProjection_apply_mem (tangentSpaceOn M y) v)
    have h1 : ∀ i, ‖normalPartOn M y (fderiv ℝ (initialVelocity φ) y (tangentFrameOn M y i))‖ ^ 2 =
        inner ℝ (tangentFrameOn M y i)
          ((ContinuousLinearMap.adjoint (fderiv ℝ (initialVelocity φ) y) ∘L
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) - tangentProjectionOn M y) ∘L
              fderiv ℝ (initialVelocity φ) y) (tangentFrameOn M y i)) := by
      intro i
      set v := fderiv ℝ (initialVelocity φ) y (tangentFrameOn M y i)
      set P := tangentProjectionOn M y
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, normalPartOn,
        ← real_inner_self_eq_norm_sq]
      have e1 : inner ℝ (v - P v) (v - P v) = inner ℝ v (v - P v) - inner ℝ (P v) (v - P v) :=
        inner_sub_left _ _ _
      have e2 : inner ℝ (P v) (v - P v) = inner ℝ (v - P v) (P v) := real_inner_comm _ _
      rw [e1, e2, horth v, sub_zero]
    have h2 : ∀ i, ∑ j, inner ℝ (initialVelocity φ y)
          (secondFundamentalFormOn M y (tangentFrameOn M y i) (tangentFrameOn M y j)) ^ 2 =
        inner ℝ (tangentFrameOn M y i)
          ((ContinuousLinearMap.adjoint (fderiv ℝ (initialVelocity φ) y) ∘L
            tangentProjectionOn M y ∘L fderiv ℝ (initialVelocity φ) y) (tangentFrameOn M y i)) := by
      intro i
      set b := stdOrthonormalBasis ℝ (tangentSpaceOn M y)
      set v := fderiv ℝ (initialVelocity φ) y (tangentFrameOn M y i)
      have hsq : ∀ j, inner ℝ (initialVelocity φ y)
          (secondFundamentalFormOn M y (tangentFrameOn M y i) (tangentFrameOn M y j)) ^ 2 =
          inner ℝ (b j) ((tangentSpaceOn M y).orthogonalProjectionOnto v) ^ 2 := by
        intro j
        have h := hB y hy (tangentFrameOn M y i) (b i).2 (tangentFrameOn M y j) (b j).2
        rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
        change _ = inner ℝ (tangentFrameOn M y j)
          (fderiv ℝ (initialVelocity φ) y (tangentFrameOn M y i)) ^ 2
        rw [h, neg_sq]
      rw [Finset.sum_congr rfl fun j _ => hsq j, OrthonormalBasis.sum_sq_inner_right,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.comp_apply]
      have hn : ‖(tangentSpaceOn M y).orthogonalProjectionOnto v‖ = ‖tangentProjectionOn M y v‖ := rfl
      have e1 := horth v
      rw [inner_sub_left] at e1
      rw [hn, ← real_inner_self_eq_norm_sq]
      linarith
    change ∑ i, ‖normalPartOn M y (fderiv ℝ (initialVelocity φ) y (tangentFrameOn M y i))‖ ^ 2 -
        ∑ i, ∑ j, inner ℝ (initialVelocity φ y)
          (secondFundamentalFormOn M y (tangentFrameOn M y i) (tangentFrameOn M y j)) ^ 2 = F y
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun i _ => h2 i, htr, htr]
  have hDc : Continuous (fderiv ℝ (initialVelocity φ)) := hX.continuous_fderiv one_ne_zero
  have hDadj : Continuous fun y => ContinuousLinearMap.adjoint (fderiv ℝ (initialVelocity φ) y) :=
    (ContinuousLinearMap.adjoint : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ≃ₗᵢ⋆[ℝ] (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))).continuous.comp hDc
  have htrc : Continuous fun A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) => LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) A.toLinearMap :=
    (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) ∘ₗ ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional
  have hIP : ContinuousOn (fun y => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) - tangentProjectionOn M y) M :=
    continuousOn_const.sub hP
  have hFc : ContinuousOn F M :=
    (htrc.comp_continuousOn
        ((hDadj.continuousOn.clm_comp (hIP.clm_comp hDc.continuousOn)).clm_comp hP)).sub
      (htrc.comp_continuousOn
        ((hDadj.continuousOn.clm_comp (hP.clm_comp hDc.continuousOn)).clm_comp hP))
  have hSm : AEStronglyMeasurable (stableSecondVariationIntegrandOn M φ) (μHE[n].restrict M) := by
    refine (hFc.aestronglyMeasurable hM).congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' hM]
    exact Filter.Eventually.of_forall fun y hy => (hSF y hy).symm
  obtain ⟨C, hC⟩ := hMK.exists_bound_of_continuousOn (hFc.mono inter_subset_left)
  have hKm : MeasurableSet K := hK.measurableSet
  have hint : IntegrableOn (stableSecondVariationIntegrandOn M φ) (K ∩ M) μHE[n] := by
    have hKfin : (μHE[n].restrict M) K ≠ ⊤ := by
      rw [Measure.restrict_apply hKm, inter_comm]
      exact hfin.ne
    have hbdd : ∀ᵐ y ∂((μHE[n].restrict M).restrict K),
        ‖stableSecondVariationIntegrandOn M φ y‖ ≤ C := by
      rw [Measure.restrict_restrict hKm, ae_restrict_iff' (hKm.inter hM)]
      exact Filter.Eventually.of_forall fun y hy => hSF y hy.2 ▸ hC y ⟨hy.2, hy.1⟩
    have h := Measure.integrableOn_of_bounded hKfin hSm hbdd
    rwa [IntegrableOn, Measure.restrict_restrict hKm] at h
  exact hint.of_forall_sdiff_eq_zero hM fun y hy => hS0 y hy.1 fun hyK => hy.2 ⟨hyK, hy.1⟩
private theorem second_variation_integrand_eq_div_accel_add_stable : ∀ (N : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))) (φ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin N)), (∀ τ ∈ tangentSpaceOn M y, ∀ η ∈ tangentSpaceOn M y, secondFundamentalFormOn M y τ η = secondFundamentalFormOn M y η τ) → (∀ τ ∈ tangentSpaceOn M y, ∀ η ∈ tangentSpaceOn M y, inner ℝ η (fderiv ℝ (initialVelocity φ) y τ) = -inner ℝ (initialVelocity φ y) (secondFundamentalFormOn M y τ η)) → inner ℝ (initialVelocity φ y) (meanCurvatureOn M y) = 0 → secondVariationIntegrandOn M φ y = tangentialDivergenceOn M (initialAcceleration φ) y + stableSecondVariationIntegrandOn M φ y := by
  intro N M φ y hS hN hH
  have hmem : ∀ i, tangentFrameOn M y i ∈ tangentSpaceOn M y := fun i ↦
    ((stdOrthonormalBasis ℝ (tangentSpaceOn M y)) i).2
  have hdiv : tangentialDivergenceOn M (initialVelocity φ) y = 0 := by
    have h : tangentialDivergenceOn M (initialVelocity φ) y =
        -inner ℝ (initialVelocity φ y) (meanCurvatureOn M y) := by
      rw [tangentialDivergenceOn, meanCurvatureOn, inner_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hN _ (hmem i) _ (hmem i)
    rw [h, hH, neg_zero]
  have hcross : ∀ i j,
      inner ℝ (tangentFrameOn M y i) (fderiv ℝ (initialVelocity φ) y (tangentFrameOn M y j)) *
        inner ℝ (tangentFrameOn M y j) (fderiv ℝ (initialVelocity φ) y (tangentFrameOn M y i)) =
      inner ℝ (initialVelocity φ y)
        (secondFundamentalFormOn M y (tangentFrameOn M y i) (tangentFrameOn M y j)) ^ 2 := by
    intro i j
    rw [hN _ (hmem j) _ (hmem i), hN _ (hmem i) _ (hmem j), hS _ (hmem j) _ (hmem i)]
    ring
  simp only [secondVariationIntegrandOn, stableSecondVariationIntegrandOn, hdiv, hcross]
  ring
private theorem deformation_velocity_acceleration_regularity : (∀ (N : ℕ) (U K : Set (EuclideanSpace ℝ (Fin N))) (φ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsAdmissibleDeformation 2 U K φ → ContDiff ℝ 1 (initialVelocity φ) ∧ ∀ x ∉ K, initialVelocity φ x = 0) ∧ ∀ (N : ℕ) (U K : Set (EuclideanSpace ℝ (Fin N))) (φ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsAdmissibleDeformation 3 U K φ → ContDiff ℝ 2 (initialVelocity φ) ∧ ContDiff ℝ 1 (initialAcceleration φ) ∧ ∀ x ∉ K, initialVelocity φ x = 0 ∧ initialAcceleration φ x = 0 := by
  have key : ∀ (N : ℕ) (r : ℕ∞) (U K : Set (EuclideanSpace ℝ (Fin N))) (φ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      IsAdmissibleDeformation r U K φ →
      (∀ x ∉ K, initialVelocity φ x = 0 ∧ initialAcceleration φ x = 0) ∧
      (∀ k : ℕ, ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) →
        ContDiff ℝ k (initialVelocity φ)) ∧
      (∀ k : ℕ, ((k + 2 : ℕ) : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) →
        ContDiff ℝ k (initialAcceleration φ)) := by
    intro N r U K φ hφ
    obtain ⟨hU, hK, hKU, hC, -, hfix, -⟩ := hφ
    set Φ : ℝ × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun p ↦ φ p.1 p.2
    set O : Set (ℝ × EuclideanSpace ℝ (Fin N)) := Ioo (-1 : ℝ) 1 ×ˢ U
    have hO : IsOpen O := isOpen_Ioo.prod hU
    have hIoo0 : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    have htime : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin N)), DifferentiableAt ℝ Φ (t, x) →
        HasDerivAt (fun s ↦ φ s x) (fderiv ℝ Φ (t, x) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N)))) t := by
      intro t x h
      exact h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    have hderiv_off : ∀ x ∉ K, ∀ t ∈ Ioo (-1 : ℝ) 1, deriv (fun s ↦ φ s x) t = 0 := by
      intro x hx t ht
      have : (fun s ↦ φ s x) =ᶠ[𝓝 t] fun _ ↦ x := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact hfix s hs x hx
      rw [this.deriv_eq, deriv_const]
    have hvan : ∀ x ∉ K, initialVelocity φ x = 0 ∧ initialAcceleration φ x = 0 := by
      intro x hx
      refine ⟨hderiv_off x hx 0 (by norm_num), ?_⟩
      have : (fun t ↦ deriv (fun s ↦ φ s x) t) =ᶠ[𝓝 0] fun _ ↦ (0 : EuclideanSpace ℝ (Fin N)) := by
        filter_upwards [hIoo0] with t ht
        exact hderiv_off x hx t ht
      unfold initialAcceleration
      rw [this.deriv_eq, deriv_const]
    have glue : ∀ (k : ℕ) (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), ContDiffOn ℝ k F U → (∀ x ∉ K, F x = 0) →
        ContDiff ℝ k F := by
      intro k F hF hF0
      refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
      by_cases hx : x ∈ U
      · exact hF.contDiffAt (hU.mem_nhds hx)
      · have hxK : x ∉ K := fun h ↦ hx (hKU h)
        have : F =ᶠ[𝓝 x] fun _ ↦ (0 : EuclideanSpace ℝ (Fin N)) := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
          exact hF0 y hy
        exact contDiffAt_const.congr_of_eventuallyEq this
    have hj : ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin N) ↦ ((0 : ℝ), x)) U :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    have hjmaps : MapsTo (fun x : EuclideanSpace ℝ (Fin N) ↦ ((0 : ℝ), x)) U O := fun x hx ↦
      ⟨⟨by norm_num, by norm_num⟩, hx⟩
    refine ⟨hvan, ?_, ?_⟩
    · intro k hk
      have hD : ContDiffOn ℝ k (fderiv ℝ Φ) O := hC.fderiv_of_isOpen hO (by exact_mod_cast hk)
      have hg : ContDiffOn ℝ k (fun p ↦ fderiv ℝ Φ p ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N)))) O :=
        hD.clm_apply contDiffOn_const
      have hXU : ContDiffOn ℝ k
          (fun x : EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ Φ ((0 : ℝ), x) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N)))) U :=
        hg.comp (hj.of_le le_top) hjmaps
      refine glue k _ (hXU.congr fun x hx ↦ ?_) (fun x hx ↦ (hvan x hx).1)
      have hdiff : DifferentiableAt ℝ Φ ((0 : ℝ), x) :=
        (hC.contDiffAt (hO.mem_nhds (hjmaps hx))).differentiableAt (by
          intro h; rw [h] at hk; exact absurd hk (by norm_num))
      exact (htime 0 x hdiff).deriv
    · intro k hk
      have hD1 : ContDiffOn ℝ (k + 1 : ℕ) (fderiv ℝ Φ) O :=
        hC.fderiv_of_isOpen hO (le_of_eq_of_le (by push_cast; ring) hk)
      have hD2 : ContDiffOn ℝ k (fderiv ℝ (fderiv ℝ Φ)) O :=
        hD1.fderiv_of_isOpen hO (by push_cast; exact le_rfl)
      have hg : ContDiffOn ℝ k
          (fun p ↦ fderiv ℝ (fderiv ℝ Φ) p ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N))) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N)))) O :=
        (hD2.clm_apply contDiffOn_const).clm_apply contDiffOn_const
      have hZU : ContDiffOn ℝ k (fun x : EuclideanSpace ℝ (Fin N) ↦
          fderiv ℝ (fderiv ℝ Φ) ((0 : ℝ), x) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N))) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N)))) U :=
        hg.comp (hj.of_le le_top) hjmaps
      refine glue k _ (hZU.congr fun x hx ↦ ?_) (fun x hx ↦ (hvan x hx).2)
      have hdiffΦ : ∀ t ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ Φ (t, x) := by
        intro t ht
        exact (hC.contDiffAt (hO.mem_nhds ⟨ht, hx⟩)).differentiableAt (by
          intro h; rw [h] at hk; exact absurd hk (by norm_num))
      have hEq : (fun t ↦ deriv (fun s ↦ φ s x) t) =ᶠ[𝓝 0]
          fun t ↦ fderiv ℝ Φ (t, x) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N))) := by
        filter_upwards [hIoo0] with t ht
        exact (htime t x (hdiffΦ t ht)).deriv
      have hdiffD : DifferentiableAt ℝ (fderiv ℝ Φ) ((0 : ℝ), x) :=
        (hD1.contDiffAt (hO.mem_nhds (hjmaps hx))).differentiableAt (by simp)
      have hgd : HasFDerivAt (fun p ↦ fderiv ℝ Φ p ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N))))
          ((fderiv ℝ (fderiv ℝ Φ) ((0 : ℝ), x)).flip ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N)))) ((0 : ℝ), x) := by
        simpa using hdiffD.hasFDerivAt.clm_apply
          (hasFDerivAt_const ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N))) ((0 : ℝ), x))
      have hcomp := hgd.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 x))
      unfold initialAcceleration
      rw [hEq.deriv_eq]
      exact hcomp.deriv
  refine ⟨fun N U K φ hφ ↦ ?_, fun N U K φ hφ ↦ ?_⟩
  · obtain ⟨hvan, hX, -⟩ := key N 2 U K φ hφ
    exact ⟨hX 1 (by norm_num), fun x hx ↦ (hvan x hx).1⟩
  · obtain ⟨hvan, hX, hZ⟩ := key N 3 U K φ hφ
    exact ⟨hX 2 (by norm_num), hZ 1 (by norm_num), hvan⟩
private theorem isEuclideanSubmanifold_exists_closedBall_isCompact_inter : ∀ (n N : ℕ) (r : ℕ∞) (M : Set (EuclideanSpace ℝ (Fin N))), IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) r M → ∀ y ∈ M, ∀ O : Set (EuclideanSpace ℝ (Fin N)), IsOpen O → y ∈ O → ∃ ρ : ℝ, 0 < ρ ∧ closedBall y ρ ⊆ O ∧ IsCompact (M ∩ closedBall y ρ) := by
  intro n N r M hM y hy O hO hyO
  obtain ⟨V, W, ψ, hyW, hψ⟩ := hM.2 y hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hO.inter hψ.isOpen_target) y ⟨hyO, hyW⟩
  have hsub : closedBall y (ε / 2) ⊆ O ∩ W :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  refine ⟨ε / 2, half_pos hε, hsub.trans inter_subset_left, ?_⟩
  have himage : M ∩ closedBall y (ε / 2) = ψ '' (V ∩ ψ ⁻¹' closedBall y (ε / 2)) := by
    ext z
    constructor
    · rintro ⟨hzM, hzB⟩
      have hz : z ∈ ψ '' V := by
        rw [hψ.image_eq]
        exact ⟨(hsub hzB).2, hzM⟩
      obtain ⟨x, hxV, rfl⟩ := hz
      exact ⟨x, ⟨hxV, hzB⟩, rfl⟩
    · rintro ⟨x, ⟨hxV, hxB⟩, rfl⟩
      have hx : ψ x ∈ W ∩ M := by
        rw [← hψ.image_eq]
        exact mem_image_of_mem ψ hxV
      exact ⟨hx.2, hxB⟩
  rw [himage]
  exact (hψ.isCompact_source_inter_preimage _ (isCompact_closedBall y (ε / 2))
    (hsub.trans inter_subset_right)).image_of_continuousOn
    (hψ.contDiffOn.continuousOn.mono inter_subset_left)
private theorem vector_field_eq_zero_of_integral_inner_test_fields : ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (M U : Set (EuclideanSpace ℝ (Fin N))) (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), MeasurableSet M → IsOpen U → ContinuousOn F M → (∀ y ∈ M, ∀ O : Set (EuclideanSpace ℝ (Fin N)), IsOpen O → y ∈ O → 0 < μ (M ∩ O)) → (∀ y ∈ M, ∀ O : Set (EuclideanSpace ℝ (Fin N)), IsOpen O → y ∈ O → ∃ ρ : ℝ, 0 < ρ ∧ closedBall y ρ ⊆ O ∧ IsCompact (M ∩ closedBall y ρ)) → (∀ Y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), ContDiff ℝ 2 Y → HasCompactSupport Y → tsupport Y ⊆ U → IsCompact (M ∩ tsupport Y) → IntegrableOn (fun y ↦ inner ℝ (Y y) (F y)) M μ ∧ ∫ y in M, inner ℝ (Y y) (F y) ∂μ = 0) → ∀ y ∈ M ∩ U, F y = 0 := by
  intro N μ M U F hM hU hF hP hL hT y₀ hy₀
  by_contra hne
  have he : 0 < ‖F y₀‖ := norm_pos_iff.2 hne
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuousOn_iff.1 hF y₀ hy₀.1 (‖F y₀‖ / 2) (half_pos he)
  obtain ⟨ρ, hρ, hρU, hρK⟩ :=
    hL y₀ hy₀.1 (U ∩ ball y₀ δ) (hU.inter isOpen_ball) ⟨hy₀.2, mem_ball_self hδ⟩
  have hkey : ∀ y ∈ M, dist y y₀ ≤ ρ → ‖F y₀‖ ^ 2 / 2 < inner ℝ (F y₀) (F y) := by
    intro y hyM hyρ
    have h1 : ‖F y - F y₀‖ < ‖F y₀‖ / 2 := by
      rw [← dist_eq_norm]
      exact hδF y hyM (mem_ball.1 (hρU (mem_closedBall.2 hyρ)).2)
    have h2 : inner ℝ (F y₀) (F y) = ‖F y₀‖ ^ 2 + inner ℝ (F y₀) (F y - F y₀) := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    have h3 : -(‖F y₀‖ * ‖F y - F y₀‖) ≤ inner ℝ (F y₀) (F y - F y₀) :=
      (abs_le.1 (abs_real_inner_le_norm (F y₀) (F y - F y₀))).1
    have h4 : ‖F y₀‖ * ‖F y - F y₀‖ < ‖F y₀‖ * (‖F y₀‖ / 2) := mul_lt_mul_of_pos_left h1 he
    nlinarith
  let ζ : ContDiffBump y₀ := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  let Y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦ ζ x • F y₀
  have hYc : ContDiff ℝ 2 Y := ζ.contDiff.smul contDiff_const
  have hYs : HasCompactSupport Y := ζ.hasCompactSupport.smul_right
  have hYt : tsupport Y ⊆ closedBall y₀ ρ :=
    (tsupport_smul_subset_left (fun x ↦ ζ x) fun _ ↦ F y₀).trans ζ.tsupport_eq.subset
  have hYU : tsupport Y ⊆ U := fun x hx ↦ (hρU (hYt hx)).1
  have hYK : IsCompact (M ∩ tsupport Y) := by
    have h : M ∩ tsupport Y = M ∩ closedBall y₀ ρ ∩ tsupport Y := by
      ext x
      exact ⟨fun hx ↦ ⟨⟨hx.1, hYt hx.2⟩, hx.2⟩, fun hx ↦ ⟨hx.1.1, hx.2⟩⟩
    rw [h]
    exact hρK.inter_right (isClosed_tsupport Y)
  obtain ⟨hint, hzero⟩ := hT Y hYc hYs hYU hYK
  have hf : ∀ y, inner ℝ (Y y) (F y) = ζ y * inner ℝ (F y₀) (F y) := fun y ↦
    real_inner_smul_left _ _ _
  have hnn : 0 ≤ᵐ[μ.restrict M] fun y ↦ inner ℝ (Y y) (F y) := by
    refine ae_restrict_of_forall_mem hM fun y hyM ↦ ?_
    change 0 ≤ inner ℝ (Y y) (F y)
    rw [hf]
    by_cases hyρ : dist y y₀ ≤ ρ
    · exact mul_nonneg ζ.nonneg ((half_pos (pow_pos he 2)).le.trans (hkey y hyM hyρ).le)
    · rw [ζ.zero_of_le_dist (not_le.1 hyρ).le, zero_mul]
  have hpos : 0 < μ (Function.support (fun y ↦ inner ℝ (Y y) (F y)) ∩ M) := by
    have hsub : M ∩ ball y₀ (ρ / 2) ⊆ Function.support (fun y ↦ inner ℝ (Y y) (F y)) ∩ M := by
      rintro y ⟨hyM, hyB⟩
      refine ⟨?_, hyM⟩
      rw [Function.mem_support, hf, ζ.one_of_mem_closedBall (ball_subset_closedBall hyB), one_mul]
      have hyρ : dist y y₀ ≤ ρ := (mem_ball.1 hyB).le.trans (half_le_self hρ.le)
      exact ((half_pos (pow_pos he 2)).trans (hkey y hyM hyρ)).ne'
    exact (hP y₀ hy₀.1 (ball y₀ (ρ / 2)) isOpen_ball (mem_ball_self (half_pos hρ))).trans_le
      (measure_mono hsub)
  have hint_pos := (setIntegral_pos_iff_support_of_nonneg_ae hnn hint).2 hpos
  rw [hzero] at hint_pos
  exact lt_irrefl 0 hint_pos
private theorem scaled_field_deformation_is_admissible : ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (Y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), IsOpen U → ContDiff ℝ 2 Y → HasCompactSupport Y → tsupport Y ⊆ U → ∃ c : ℝ, 0 < c ∧ IsAdmissibleDeformation 2 U (tsupport Y) (fun t x ↦ x + (c * t) • Y x) ∧ ∀ x, initialVelocity (fun t x ↦ x + (c * t) • Y x) x = c • Y x := by
  intro N U Y hU hY hYc hYU
  obtain ⟨L, hL⟩ := hY.lipschitzWith_of_hasCompactSupport hYc two_ne_zero
  set c : ℝ := 1 / ((L : ℝ) + 1) with hc_def
  have hc : 0 < c := by positivity
  have hcL : c * L < 1 := by
    rw [hc_def, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  have key : ∀ s : ℝ, |s| < c → ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), LipschitzWith L g →
      Function.Bijective (fun x ↦ x + s • g x) := by
    intro s hs g hg
    have hκ : ‖s‖₊ * L < 1 := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one]
      calc |s| * L ≤ c * L := mul_le_mul_of_nonneg_right hs.le L.2
        _ < 1 := hcL
    have hA : ApproximatesLinearOn (fun x ↦ x + s • g x)
        ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) univ
        (‖s‖₊ * L) := by
      intro x _ y _
      have h1 : x + s • g x - (y + s • g y) -
          ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) (x - y) =
          s • (g x - g y) := by
        simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply, smul_sub]
        abel
      rw [h1, norm_smul, NNReal.coe_mul, coe_nnnorm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hg.norm_sub_le x y) (norm_nonneg s)
    have hA' : Subsingleton (EuclideanSpace ℝ (Fin N)) ∨ ‖s‖₊ * L <
        ‖(((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N)).symm : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N)) :
          EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖₊⁻¹ := by
      rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin N)) with h | h
      · exact Or.inl h
      · right
        rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
          ContinuousLinearMap.nnnorm_id, inv_one]
        exact hκ
    exact ⟨injOn_univ.mp (hA.injOn hA'), hA.surjective hA'⟩
  refine ⟨c, hc, ⟨hU, hYc, hYU, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have h2 : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ p.2 + (c * p.1) • Y p.2) :=
      contDiff_snd.add ((contDiff_const.mul contDiff_fst).smul (hY.comp contDiff_snd))
    exact h2.contDiffOn
  · intro x _
    simp
  · intro t _ x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  · intro t ht
    have hs : |c * t| < c := by
      have ht' : |t| < 1 := abs_lt.mpr ⟨ht.1, ht.2⟩
      rw [abs_mul, abs_of_pos hc]
      calc c * |t| < c * 1 := mul_lt_mul_of_pos_left ht' hc
        _ = c := mul_one c
    have hbij := key (c * t) hs Y hL
    have hfix : ∀ x, x ∉ tsupport Y → x + (c * t) • Y x = x := fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]
    refine ⟨⟨?_, hbij.1.injOn, ?_⟩, ?_⟩
    · intro x hx
      by_cases h : x + (c * t) • Y x ∈ tsupport Y
      · exact hYU h
      · have hx' : x + (c * t) • Y x = x := hbij.1 (hfix _ h)
        change x + (c * t) • Y x ∈ U
        rw [hx']
        exact hx
    · intro z hz
      obtain ⟨x, rfl⟩ := hbij.2 z
      by_cases h : x ∈ tsupport Y
      · exact ⟨x, hYU h, rfl⟩
      · refine ⟨x, ?_, rfl⟩
        have hzx := hfix x h
        simp only at hz
        rw [hzx] at hz
        exact hz
    · intro x _
      have hd : HasFDerivAt (fun y ↦ y + (c * t) • Y y)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) + (c * t) • fderiv ℝ Y x) x :=
        (hasFDerivAt_id x).add
          (((hY.differentiable two_ne_zero) x).hasFDerivAt.const_smul (c * t))
      have hDL : LipschitzWith L (fderiv ℝ Y x) :=
        (fderiv ℝ Y x).lipschitzWith.weaken (norm_fderiv_le_of_lipschitz ℝ hL)
      change Function.Bijective (fderiv ℝ (fun y ↦ y + (c * t) • Y y) x)
      rw [hd.fderiv]
      convert key (c * t) hs (fderiv ℝ Y x) hDL using 1
      ext v
      simp
  · intro x
    have h : HasDerivAt (fun t : ℝ ↦ x + (c * t) • Y x) (c • Y x) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul c).smul_const (Y x)).const_add x
    exact h.deriv
private theorem stationary_meanCurvature_eq_zero_core : ∀ (n ℓ : ℕ) (M U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 2 M → IsOpen U → IsStationaryIn n M U → ∀ y ∈ M ∩ U, meanCurvatureOn M y = 0 := by
  intro n ℓ M U hM hU hS y hy
  have hM1 : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 1 M := by
    refine ⟨le_rfl, fun z hz ↦ ?_⟩
    obtain ⟨V, W, ψ, hzW, hψ⟩ := hM.2 z hz
    exact ⟨V, W, ψ, hzW, hψ.1, hψ.2.1, hψ.2.2.1.of_le (by norm_num), hψ.2.2.2⟩
  refine vector_field_eq_zero_of_integral_inner_test_fields (n + ℓ) μHE[n] M U
    (meanCurvatureOn M) (IsEuclideanSubmanifold.measurableSet hM) hU
    (continuousOn_meanCurvatureOn hM)
    (isEuclideanSubmanifold_hausdorff_finite_pos n (n + ℓ) 2 M hM).2
    (isEuclideanSubmanifold_exists_closedBall_isCompact_inter n (n + ℓ) 2 M hM) ?_ y hy
  intro Y hY hYc hYU hYK
  obtain ⟨c, hc, hφ, hvel⟩ :=
    scaled_field_deformation_is_admissible (n + ℓ) U Y hU hY hYc hYU
  have hdiv0 : ∫ z in M, tangentialDivergenceOn M (fun x ↦ c • Y x) z ∂μHE[n] = 0 := by
    have hfinS : ∀ K', IsCompact K' → K' ⊆ U → μHE[n] (K' ∩ M) < ⊤ :=
      fun K' hK' hK'U ↦ by rw [inter_comm]; exact hS.1 K' hK' hK'U
    have harea := deformedArea_lt_top_of_isAdmissible hfinS hφ
    have hfv := first_variation_deformedArea n ℓ M U (tsupport Y) (fun t x ↦ x + (c * t) • Y x) hM1 hU ⟨y, hy.2, hy.1⟩
      hfinS hφ harea
    rw [show initialVelocity (fun t x ↦ x + (c * t) • Y x) = fun x ↦ c • Y x from funext hvel]
      at hfv
    rw [integral_tangentialDivergence_subtype (IsEuclideanSubmanifold.measurableSet hM)
      (fun x ↦ c • Y x)] at hfv
    exact hfv.unique (hS.2 _ _ hφ harea)
  obtain ⟨-, hint, hdiv⟩ := submanifold_divergence_identity_compact n (n + ℓ) M
    (tsupport Y) (fun x ↦ c • Y x) hM ((hY.of_le (by norm_num)).const_smul c)
    (isClosed_tsupport Y) (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]) hYK
  have hMmeas : MeasurableSet M := IsEuclideanSubmanifold.measurableSet hM
  have hint : IntegrableOn (fun z ↦ inner ℝ (c • Y z) (meanCurvatureOn M z)) M μHE[n] := by
    rw [integrableOn_iff_comap_subtypeVal hMmeas]
    exact hint.congr (Eventually.of_forall fun y ↦ by
      simp only [Function.comp_apply]
      exact congrArg (fun w ↦ inner ℝ (c • Y y.1) w) (meanCurvatureOn_of_mem y.2).symm)
  have hdiv : ∫ z in M, tangentialDivergenceOn M (fun x ↦ c • Y x) z ∂μHE[n] =
      -∫ z in M, inner ℝ (c • Y z) (meanCurvatureOn M z) ∂μHE[n] := by
    rw [← integral_tangentialDivergence_subtype hMmeas (fun x ↦ c • Y x),
      ← integral_meanCurvature_subtype hMmeas (fun z ↦ c • Y z)]
    exact hdiv
  have hcY : ∀ z, inner ℝ (c • Y z) (meanCurvatureOn M z) = c * inner ℝ (Y z) (meanCurvatureOn M z) :=
    fun z ↦ real_inner_smul_left _ _ _
  simp only [hcY] at hint hdiv
  rw [hdiv0, integral_const_mul] at hdiv
  refine ⟨?_, ?_⟩
  · have h : IntegrableOn (fun z ↦ c⁻¹ * (c * inner ℝ (Y z) (meanCurvatureOn M z))) M μHE[n] :=
      hint.const_mul c⁻¹
    simpa only [inv_mul_cancel_left₀ hc.ne'] using h
  · exact (mul_eq_zero.1 (neg_eq_zero.1 hdiv.symm)).resolve_left hc.ne'
private theorem isStationaryIn_of_meanCurvature_eq_zero_core : ∀ (n ℓ : ℕ) (M U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 2 M → IsOpen U → IsCompact (closure U ∩ M) → (∀ y ∈ M ∩ U, meanCurvatureOn M y = 0) → IsStationaryIn n M U := by
  intro n ℓ M U hM hU hcpt hH
  have hMK : ∀ K, IsCompact K → K ⊆ U → IsCompact (M ∩ K) := by
    intro K hK hKU
    have hEq : M ∩ K = (closure U ∩ M) ∩ K :=
      Subset.antisymm (fun y hy ↦ ⟨⟨subset_closure (hKU hy.2), hy.1⟩, hy.2⟩)
        fun y hy ↦ ⟨hy.1.2, hy.2⟩
    rw [hEq]
    exact hcpt.inter_right hK.isClosed
  have hfin : ∀ K, IsCompact K → K ⊆ U → μHE[n] (M ∩ K) < ⊤ := fun K hK hKU ↦
    (isEuclideanSubmanifold_hausdorff_finite_pos n (n + ℓ) 2 M hM).1 _ inter_subset_left
      (hMK K hK hKU)
  refine ⟨hfin, fun K φ hφ harea ↦ ?_⟩
  have hK : IsCompact K := hφ.2.1
  have hKU : K ⊆ U := hφ.2.2.1
  rcases (U ∩ M).eq_empty_or_nonempty with hUM₀ | hUMne
  · have hMK₀ : M ∩ K = ∅ := eq_empty_iff_forall_notMem.2 fun y hy ↦
      eq_empty_iff_forall_notMem.1 hUM₀ y ⟨hKU hy.2, hy.1⟩
    have hconst : (fun t => (deformedArea n M K φ t).toReal) = fun _ ↦ 0 := funext fun t ↦ by
      simp [deformedArea, hMK₀]
    rw [hconst]
    exact hasDerivAt_const _ _
  · have hM₁ : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 1 M := by
      refine ⟨le_rfl, fun y hy ↦ ?_⟩
      obtain ⟨V, W, ψ, hyW, hV, hW, hψ, hrest⟩ := hM.2 y hy
      exact ⟨V, W, ψ, hyW, hV, hW, hψ.of_le (by norm_num), hrest⟩
    have hderiv := first_variation_deformedArea n ℓ M U K φ hM₁ hU hUMne
      (fun K' hK' hK'U ↦ by rw [inter_comm]; exact hfin K' hK' hK'U) hφ harea
    rw [integral_tangentialDivergence_subtype (IsEuclideanSubmanifold.measurableSet hM) (initialVelocity φ)]
      at hderiv
    obtain ⟨hX, hX₀⟩ :=
      deformation_velocity_acceleration_regularity.1 (n + ℓ) U K φ hφ
    obtain ⟨-, -, hdiv⟩ := submanifold_divergence_identity_compact n (n + ℓ) M K
      (initialVelocity φ) hM hX hK.isClosed hX₀ (hMK K hK hKU)
    have hdiv' : ∫ y in M, tangentialDivergenceOn M (initialVelocity φ) y ∂μHE[n] =
        -∫ y in M, inner ℝ (initialVelocity φ y) (meanCurvatureOn M y) ∂μHE[n] := by
      rw [← integral_tangentialDivergence_subtype (IsEuclideanSubmanifold.measurableSet hM) (initialVelocity φ),
        ← integral_meanCurvature_subtype (IsEuclideanSubmanifold.measurableSet hM) (initialVelocity φ)]
      exact hdiv
    have hXH : ∫ y in M, inner ℝ (initialVelocity φ y) (meanCurvatureOn M y) ∂μHE[n] = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      by_cases hyU : y ∈ U
      · rw [hH y ⟨hy, hyU⟩, inner_zero_right]
      · rw [hX₀ y fun hyK ↦ hyU (hKU hyK), inner_zero_left]
    rwa [hdiv', hXH, neg_zero] at hderiv
private theorem second_variation_eq_stable_core (n ℓ : ℕ) (M U K : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
    (φ : ℝ → EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)))
    (hM : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 2 M) (hU : IsOpen U)
    (hMU : (closure M \ M) ∩ U = ∅) (hstat : IsStationaryIn n M U)
    (hφ : IsAdmissibleDeformation 3 U K φ)
    (hXn : ∀ y ∈ M, ∀ v ∈ tangentSpaceOn M y, inner ℝ (initialVelocity φ y) v = 0) :
    (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (fun t => (deformedArea n M K φ t).toReal) t) ∧
      HasDerivAt (deriv (fun t => (deformedArea n M K φ t).toReal))
        (∫ y in M, stableSecondVariationIntegrandOn M φ y ∂μHE[n]) 0 := by
  have hKc : IsCompact K := hφ.2.1
  have hKU : K ⊆ U := hφ.2.2.1
  obtain ⟨hX, hZ, hXZ⟩ :=
    deformation_velocity_acceleration_regularity.2 (n + ℓ) U K φ hφ
  have hMK : IsCompact (M ∩ K) := by
    have hEq : M ∩ K = K ∩ closure M := by
      ext y
      refine ⟨fun hy ↦ ⟨hy.2, subset_closure hy.1⟩, fun hy ↦ ⟨?_, hy.1⟩⟩
      by_contra hyM
      have hy' : y ∈ (closure M \ M) ∩ U := ⟨⟨hy.2, hyM⟩, hKU hy.1⟩
      rw [hMU] at hy'
      exact hy'
    rw [hEq]
    exact hKc.inter_right isClosed_closure
  have hfin : μHE[n] (M ∩ K) < ⊤ := hstat.1 K hKc hKU
  have hMm : MeasurableSet M := IsEuclideanSubmanifold.measurableSet hM
  have hH : ∀ y ∈ M ∩ U, meanCurvatureOn M y = 0 := fun y hy ↦
    stationary_meanCurvature_eq_zero_core n ℓ M U hM hU hstat y hy
  have hcases : ∀ y ∈ M, meanCurvatureOn M y = 0 ∨
      (initialVelocity φ y = 0 ∧ initialAcceleration φ y = 0) := fun y hy ↦
    (em (y ∈ U)).imp (fun hyU ↦ hH y ⟨hy, hyU⟩) fun hyU ↦ hXZ y fun hyK ↦ hyU (hKU hyK)
  have hB : ∀ y ∈ M, ∀ τ ∈ tangentSpaceOn M y, ∀ η ∈ tangentSpaceOn M y,
      secondFundamentalFormOn M y τ η = secondFundamentalFormOn M y η τ := by
    intro y hy τ hτ η hη
    have hτ' : τ ∈ tangentSpace M y hy := by rwa [tangentSpaceOn_of_mem hy] at hτ
    have hη' : η ∈ tangentSpace M y hy := by rwa [tangentSpaceOn_of_mem hy] at hη
    have h := (secondFundamentalForm_symm hM y hy τ η hτ' hη').1
    rwa [secondFundamentalFormOn_of_mem hy, secondFundamentalFormOn_of_mem hy]
  have hN : ∀ y ∈ M, ∀ τ ∈ tangentSpaceOn M y, ∀ η ∈ tangentSpaceOn M y,
      inner ℝ η (fderiv ℝ (initialVelocity φ) y τ) =
        -inner ℝ (initialVelocity φ y) (secondFundamentalFormOn M y τ η) := by
    intro y hy τ hτ η hη
    have hτ' : τ ∈ tangentSpace M y hy := by rwa [tangentSpaceOn_of_mem hy] at hτ
    have hη' : η ∈ tangentSpace M y hy := by rwa [tangentSpaceOn_of_mem hy] at hη
    have hXn' : ∀ z (hz : z ∈ M) (v : Rn (n + ℓ)), v ∈ tangentSpace M z hz →
        inner ℝ (initialVelocity φ z) v = 0 := fun z hz v hv ↦
      hXn z hz v (by rwa [← tangentSpaceOn_of_mem hz] at hv)
    have h := inner_fderiv_normalField_eq_neg_secondFundamentalForm hM (initialVelocity φ) y hy
      (hX.differentiable (by norm_num) y) hXn' τ hτ' η hη'
    rwa [← secondFundamentalFormOn_of_mem hy] at h
  obtain ⟨hdivZ, -, hdivZ_eq⟩ := submanifold_divergence_identity_compact n
    (n + ℓ) M K (initialAcceleration φ) hM hZ hKc.isClosed (fun x hx ↦ (hXZ x hx).2) hMK
  have hdivZ_eq' : ∫ y in M, tangentialDivergenceOn M (initialAcceleration φ) y ∂μHE[n] =
      -∫ y in M, inner ℝ (initialAcceleration φ y) (meanCurvatureOn M y) ∂μHE[n] := by
    rw [← integral_tangentialDivergence_subtype hMm (initialAcceleration φ),
      ← integral_meanCurvature_subtype hMm (initialAcceleration φ)]
    exact hdivZ_eq
  have hZH : ∀ y ∈ M, inner ℝ (initialAcceleration φ y) (meanCurvatureOn M y) = 0 := by
    intro y hy
    rcases hcases y hy with h | h
    · rw [h, inner_zero_right]
    · rw [h.2, inner_zero_left]
  have hdivZ0 : ∫ y in M, tangentialDivergenceOn M (initialAcceleration φ) y ∂μHE[n] = 0 := by
    rw [hdivZ_eq', setIntegral_eq_zero_of_forall_eq_zero hZH, neg_zero]
  have hXH : ∀ y ∈ M, inner ℝ (initialVelocity φ y) (meanCurvatureOn M y) = 0 := by
    intro y hy
    rcases hcases y hy with h | h
    · rw [h, inner_zero_right]
    · rw [h.1, inner_zero_left]
  have hpt : ∀ y ∈ M, secondVariationIntegrandOn M φ y =
      tangentialDivergenceOn M (initialAcceleration φ) y + stableSecondVariationIntegrandOn M φ y :=
    fun y hy ↦ second_variation_integrand_eq_div_accel_add_stable (n + ℓ) M φ y
      (hB y hy) (hN y hy) (hXH y hy)
  have hP : ContinuousOn (tangentProjectionOn M) M := continuousOn_tangentProjectionOn hM
  obtain ⟨hS0, hS⟩ := stable_second_variation_integrand_integrableOn n (n + ℓ) M K φ
    hMm hP (hX.of_le (by norm_num)) hKc.isClosed (fun x hx ↦ (hXZ x hx).1) hMK hfin hN
  have hdivZ' : IntegrableOn (fun y ↦ tangentialDivergenceOn M (initialAcceleration φ) y) M μHE[n] := by
    rw [integrableOn_iff_comap_subtypeVal hMm]
    exact hdivZ.congr (Eventually.of_forall fun y ↦ by
      simp only [Function.comp_apply]
      exact (tangentialDivergenceOn_of_mem y.2 (initialAcceleration φ)).symm)
  have hint : ∫ y in M, secondVariationIntegrandOn M φ y ∂μHE[n] =
      ∫ y in M, stableSecondVariationIntegrandOn M φ y ∂μHE[n] := by
    rw [setIntegral_congr_fun hMm hpt, integral_add hdivZ' hS, hdivZ0, zero_add]
  by_cases hUM : (U ∩ M).Nonempty
  · have hM1 : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 1 M := by
      refine ⟨le_rfl, fun y hy ↦ ?_⟩
      obtain ⟨V, W, ψ, hyW, hV, hW, hψ, hinj, himg, hprop, hD⟩ := hM.2 y hy
      exact ⟨V, W, ψ, hyW, hV, hW, hψ.of_le (by norm_num), hinj, himg, hprop, hD⟩
    have hfin' : ∀ K', IsCompact K' → K' ⊆ U → μHE[n] (K' ∩ M) < ⊤ := by
      intro K' hK' hK'U
      rw [inter_comm]
      exact hstat.1 K' hK' hK'U
    have hφ2 : IsAdmissibleDeformation 2 U K φ := by
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hφ
      exact ⟨h₁, h₂, h₃, h₄.of_le (by norm_num), h₅, h₆, h₇⟩
    have harea : ∀ᶠ t in 𝓝 (0 : ℝ), deformedArea n M K φ t < ⊤ :=
      deformedArea_lt_top_of_isAdmissible hfin' hφ2
    obtain ⟨hdiff, hderiv⟩ := second_variation_deformedArea n ℓ M U K φ hM1 hU hUM hfin' hφ harea
    rw [← hint, ← integral_secondVariationIntegrand_subtype hMm]
    exact ⟨hdiff, hderiv⟩
  · have hMK0 : M ∩ K = ∅ := eq_empty_of_subset_empty fun y hy ↦ hUM ⟨y, hKU hy.2, hy.1⟩
    have hA : (fun t => (deformedArea n M K φ t).toReal) = fun _ ↦ 0 := by
      funext t
      simp [deformedArea, hMK0]
    have hS00 : ∫ y in M, stableSecondVariationIntegrandOn M φ y ∂μHE[n] = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ hS0 y hy fun hyK ↦ hUM ⟨y, hKU hyK, hy⟩
    rw [hA, hS00, deriv_const']
    exact ⟨Eventually.of_forall fun t ↦ differentiableAt_const _, hasDerivAt_const _ _⟩
private theorem isStationaryIn_iff_meanCurvature_eq_zero_core (n ℓ : ℕ) (M U : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
    (hM : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 2 M) (hU : IsOpen U)
    (hcpt : IsCompact (closure U ∩ M)) :
    IsStationaryIn n M U ↔ ∀ y ∈ M ∩ U, meanCurvatureOn M y = 0 :=
  ⟨stationary_meanCurvature_eq_zero_core n ℓ M U hM hU,
    isStationaryIn_of_meanCurvature_eq_zero_core n ℓ M U hM hU hcpt⟩


theorem IsStationaryIn.meanCurvature_eq_zero :
    ∀ (n ℓ : ℕ) (M U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))),
      IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 2 M → IsOpen U →
      IsStationaryIn n M U → ∀ (y : EuclideanSpace ℝ (Fin (n + ℓ))) (hy : y ∈ M ∩ U),
        meanCurvature M y hy.1 = 0 := by
  intro n ℓ M U hM hU hS y hy
  rw [← meanCurvatureOn_of_mem hy.1]
  exact stationary_meanCurvature_eq_zero_core n ℓ M U hM hU hS y hy

theorem isStationaryIn_of_meanCurvature_eq_zero :
    ∀ (n ℓ : ℕ) (M U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))),
      IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 2 M → IsOpen U →
      IsCompact (closure U ∩ M) →
      (∀ (y : EuclideanSpace ℝ (Fin (n + ℓ))) (hy : y ∈ M ∩ U), meanCurvature M y hy.1 = 0) →
      IsStationaryIn n M U := by
  intro n ℓ M U hM hU hcpt hH
  exact isStationaryIn_of_meanCurvature_eq_zero_core n ℓ M U hM hU hcpt
    (fun y hy ↦ by rw [meanCurvatureOn_of_mem hy.1]; exact hH y hy)

theorem IsStationaryIn.second_variation_eq_stable (n ℓ : ℕ) (M U K : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
    (φ : ℝ → EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)))
    (hM : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 2 M) (hU : IsOpen U)
    (hMU : (closure M \ M) ∩ U = ∅) (hstat : IsStationaryIn n M U)
    (hφ : IsAdmissibleDeformation 3 U K φ)
    (hXn : ∀ (y : EuclideanSpace ℝ (Fin (n + ℓ))) (hy : y ∈ M) (v : EuclideanSpace ℝ (Fin (n + ℓ))),
      v ∈ tangentSpace M y hy → inner ℝ (initialVelocity φ y) v = 0) :
    (∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (fun t => (deformedArea n M K φ t).toReal) t) ∧
      HasDerivAt (deriv (fun t => (deformedArea n M K φ t).toReal))
        (∫ y : M, stableSecondVariationIntegrand M φ y.1 y.2 ∂(μHE[n].comap Subtype.val)) 0 := by
  have hXn' : ∀ y ∈ M, ∀ v ∈ tangentSpaceOn M y, inner ℝ (initialVelocity φ y) v = 0 :=
    fun y hy v hv ↦ hXn y hy v (by rwa [tangentSpaceOn_of_mem hy] at hv)
  have hmain := second_variation_eq_stable_core n ℓ M U K φ hM hU hMU hstat hφ hXn'
  rw [← integral_stableSecondVariationIntegrand_subtype (IsEuclideanSubmanifold.measurableSet hM)]
    at hmain
  exact hmain

theorem isStationaryIn_iff_meanCurvature_eq_zero (n ℓ : ℕ) (M U : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
    (hM : IsEuclideanSubmanifold (E := EuclideanSpace ℝ (Fin n)) 2 M) (hU : IsOpen U)
    (hcpt : IsCompact (closure U ∩ M)) :
    IsStationaryIn n M U ↔
      ∀ (y : EuclideanSpace ℝ (Fin (n + ℓ))) (hy : y ∈ M ∩ U), meanCurvature M y hy.1 = 0 :=
  ⟨IsStationaryIn.meanCurvature_eq_zero n ℓ M U hM hU,
    isStationaryIn_of_meanCurvature_eq_zero n ℓ M U hM hU hcpt⟩

end DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation
