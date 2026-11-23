/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.CoareaPieces
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Lipschitz
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Weighted
public import DifferentialGeometry.Analysis.GeometricMeasure.Covering.SymmetricVitali
public import DifferentialGeometry.Analysis.GeometricMeasure.Density.Differentiation
public import DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.DeformationIntegral
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.LipschitzPieces
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.General
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.PieceWeightedBlowup
public import DifferentialGeometry.Analysis.InnerProductSpace.NormDetSmooth
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

section PieceAreaVariation

open Filter Function MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Topology CompactlySupported

namespace DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation

open DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
open DifferentialGeometry.Analysis.GeometricMeasure.Varifold
open DifferentialGeometry.Analysis.GeometricMeasure.Varifold.RectifiableVarifold

noncomputable section

variable {n ℓ : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem det_tangential_gram_eq (N k : ℕ) (P : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (b : OrthonormalBasis (Fin k) ℝ P)
    (Λ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    Matrix.det (Matrix.of fun i j : Fin N ↦
        inner ℝ (Λ (P.starProjection (EuclideanSpace.single i (1 : ℝ))))
          (Λ (P.starProjection (EuclideanSpace.single j (1 : ℝ)))) +
        inner ℝ (EuclideanSpace.single i (1 : ℝ) - P.starProjection (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single j (1 : ℝ) - P.starProjection (EuclideanSpace.single j (1 : ℝ)))) =
      Matrix.det (Matrix.of fun a c : Fin k ↦ inner ℝ (Λ (b a)) (Λ (b c))) := by
  set B : Matrix (Fin N) (Fin k) ℝ :=
    Matrix.of fun i a ↦ inner ℝ (EuclideanSpace.single i (1 : ℝ)) (b a : EuclideanSpace ℝ (Fin N))
  set G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a c ↦ inner ℝ (Λ (b a)) (Λ (b c))
  have hBl : ∀ i a, inner ℝ (EuclideanSpace.single i (1 : ℝ)) (b a : EuclideanSpace ℝ (Fin N)) =
      B i a := fun _ _ ↦ rfl
  have hBr : ∀ i a, inner ℝ (b a : EuclideanSpace ℝ (Fin N)) (EuclideanSpace.single i (1 : ℝ)) =
      B i a := fun _ _ ↦ real_inner_comm _ _
  have hG : ∀ a c, inner ℝ (Λ (b a)) (Λ (b c)) = G a c := fun _ _ ↦ rfl
  have hp : ∀ i, P.starProjection (EuclideanSpace.single i (1 : ℝ)) =
      ∑ a, B i a • (b a : EuclideanSpace ℝ (Fin N)) := fun i ↦ by
    rw [b.starProjection_eq_sum_rankOne, sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [InnerProductSpace.rankOne_apply, hBr]
  have hb : ∀ a c, inner ℝ (b a : EuclideanSpace ℝ (Fin N)) (b c : EuclideanSpace ℝ (Fin N)) =
      if a = c then (1 : ℝ) else 0 := fun a c ↦ by
    rw [← Submodule.coe_inner]
    exact orthonormal_iff_ite.mp b.orthonormal a c
  have he : ∀ i j, inner ℝ (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin N)) = if i = j then (1 : ℝ) else 0 :=
    orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single
  have hBB : B.transpose * B = 1 := by
    ext a c
    rw [Matrix.mul_apply, Matrix.one_apply, ← hb,
      ← (EuclideanSpace.basisFun (Fin N) ℝ).sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [EuclideanSpace.basisFun_apply, hBr, hBl]; rfl
  have hS : (Matrix.of fun i j : Fin N ↦
      inner ℝ (Λ (P.starProjection (EuclideanSpace.single i (1 : ℝ))))
        (Λ (P.starProjection (EuclideanSpace.single j (1 : ℝ)))) +
      inner ℝ (EuclideanSpace.single i (1 : ℝ) - P.starProjection (EuclideanSpace.single i (1 : ℝ)))
        (EuclideanSpace.single j (1 : ℝ) - P.starProjection (EuclideanSpace.single j (1 : ℝ)))) =
      1 + B * (G * B.transpose - B.transpose) := by
    ext i j
    rw [Matrix.of_apply, hp i, hp j]
    simp only [map_sum, map_smul, inner_sum, sum_inner, real_inner_smul_left,
      real_inner_smul_right, inner_sub_left, inner_sub_right, hb, he, hBl, hBr, hG,
      Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.transpose_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, sub_self, Finset.sum_const_zero, sub_zero, mul_sub, Finset.mul_sum,
      Finset.sum_sub_distrib]
    have hswap : ∑ c, ∑ a, B j c * (B i a * G a c) = ∑ a, ∑ c, B i a * (G a c * B j c) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hswap]
    ring
  rw [hS, Matrix.det_one_add_mul_comm, Matrix.sub_mul, Matrix.mul_assoc, hBB, Matrix.mul_one,
    add_sub_cancel]

private theorem lintegral_tangentialJacobian_toMeasure
    {M : Set E} {θ : E → ℝ} {P : E → Grassmannian n E}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule)
    (f : E → E) {K : Set E} (hK : MeasurableSet K) :
    ∫⁻ p in Prod.fst ⁻¹' K, ENNReal.ofReal (tangentialJacobian f p)
        ∂(ofTangentField hM hθ hPm hPt).toMeasure =
      ∫⁻ x in M ∩ K, ENNReal.ofReal (θ x) * ENNReal.ofReal (tangentialJacobian f (x, P x))
        ∂μHE[n] := by
  set ν := (μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x)) with hν
  have hAm : MeasurableSet (Prod.fst ⁻¹' K : Set (E × Grassmannian n E)) :=
    hK.preimage measurable_fst
  have hφ : AEMeasurable (fun x : E ↦ ((x, P x) : E × Grassmannian n E)) ν :=
    (measurable_id (α := E)).aemeasurable.prodMk hPm
  have hto : (ofTangentField hM hθ hPm hPt).toMeasure =
      ν.map (fun x : E ↦ ((x, P x) : E × Grassmannian n E)) := rfl
  have htJ : Measurable (fun p : E × Grassmannian n E ↦ ENNReal.ofReal (tangentialJacobian f p)) :=
    ENNReal.measurable_ofReal.comp (measurable_tangentialJacobian f)
  have hmap : ∫⁻ p in (Prod.fst ⁻¹' K : Set (E × Grassmannian n E)),
        ENNReal.ofReal (tangentialJacobian f p)
        ∂(ν.map (fun x : E ↦ ((x, P x) : E × Grassmannian n E))) =
      ∫⁻ x in K, ENNReal.ofReal (tangentialJacobian f (x, P x)) ∂ν := by
    rw [← lintegral_indicator hAm,
      lintegral_map' (μ := ν) (g := fun x : E ↦ ((x, P x) : E × Grassmannian n E))
        (f := (Prod.fst ⁻¹' K : Set (E × Grassmannian n E)).indicator
          (fun p ↦ ENNReal.ofReal (tangentialJacobian f p)))
        (htJ.indicator hAm).aemeasurable hφ]
    have hiff : (fun a : E ↦ (Prod.fst ⁻¹' K : Set (E × Grassmannian n E)).indicator
          (fun p ↦ ENNReal.ofReal (tangentialJacobian f p)) (a, P a)) =
        (fun a : E ↦ K.indicator (fun x ↦ ENNReal.ofReal (tangentialJacobian f (x, P x))) a) := by
      funext x
      by_cases hx : x ∈ K <;> simp [Set.indicator, hx]
    rw [hiff, lintegral_indicator hK]
  rw [hto, hmap]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀
    (μ := μHE[n].restrict M) (s := K) (f := fun x ↦ ENNReal.ofReal (θ x))
    (ENNReal.measurable_ofReal.comp_aemeasurable hθ.aemeasurable.restrict)
    (fun x ↦ ENNReal.ofReal (tangentialJacobian f (x, P x))) hK
    (Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
  rw [Measure.restrict_restrict₀ hK.nullMeasurableSet, Set.inter_comm]
  simp only [Pi.mul_apply]

theorem RectifiableVarifold.imageMass_eq_lintegral_tangentialJacobian
    {M : Set E} {θ : E → ℝ} {P : E → Grassmannian n E}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule)
    (f : E → E) {K : Set E} (hK : MeasurableSet K) :
    ∫⁻ p in Prod.fst ⁻¹' K, ENNReal.ofReal (tangentialJacobian f p)
        ∂(ofTangentField hM hθ hPm hPt).toMeasure =
      ∫⁻ x in M ∩ K, ENNReal.ofReal (θ x) * ENNReal.ofReal (tangentialJacobian f (x, P x))
        ∂μHE[n] :=
  lintegral_tangentialJacobian_toMeasure hM hθ hPm hPt f hK

theorem ofReal_normDet_domRestrict_eq_ofReal_sqrt_det_gram (N : ℕ)
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (b : OrthonormalBasis (Fin (Module.finrank ℝ P)) ℝ P)
    (Λ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    ENNReal.ofReal ((Λ.toLinearMap.domRestrict P).normDet) =
      ENNReal.ofReal (Real.sqrt (Matrix.det (Matrix.of fun i j : Fin N ↦
        inner ℝ (Λ (P.starProjection (EuclideanSpace.single i (1 : ℝ))))
          (Λ (P.starProjection (EuclideanSpace.single j (1 : ℝ)))) +
        inner ℝ (EuclideanSpace.single i (1 : ℝ) - P.starProjection (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single j (1 : ℝ) - P.starProjection (EuclideanSpace.single j (1 : ℝ)))))) := by
  rw [det_tangential_gram_eq N (Module.finrank ℝ P) P b Λ]
  rw [show (Λ.toLinearMap.domRestrict P) = Λ.toLinearMap.comp P.subtype from rfl]
  rw [DifferentialGeometry.Analysis.InnerProductSpace.normDet_comp_subtype_eq_sqrt_det_gram
    (S := P) (A := Λ) (b := b)]
  simp only [Matrix.gram, LinearMap.comp_apply, Submodule.coe_subtype]
  rfl

theorem ofReal_tangentialJacobian_eq_ofReal_sqrt_det_gram (N k : ℕ)
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (P : Grassmannian k (EuclideanSpace ℝ (Fin N)))
    (b : OrthonormalBasis (Fin (Module.finrank ℝ P.toSubmodule)) ℝ P.toSubmodule) :
    ENNReal.ofReal (tangentialJacobian f (y, P)) =
      ENNReal.ofReal (Real.sqrt (Matrix.det (Matrix.of fun i j : Fin N ↦
        inner ℝ ((fderiv ℝ f y) (P.starProjection (EuclideanSpace.single i (1 : ℝ))))
          ((fderiv ℝ f y) (P.starProjection (EuclideanSpace.single j (1 : ℝ)))) +
        inner ℝ (EuclideanSpace.single i (1 : ℝ) - P.starProjection (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single j (1 : ℝ) - P.starProjection (EuclideanSpace.single j (1 : ℝ)))))) := by
  rw [tangentialJacobian_eq_normDet]
  exact ofReal_normDet_domRestrict_eq_ofReal_sqrt_det_gram N P.toSubmodule b (fderiv ℝ f y)

theorem setLIntegral_image_eq_tangential_gram
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ))}
    {f : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))}
    {A : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {w : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞}
    (hC : MeasurableSet C) {KF : NNReal} (hF : LipschitzWith KF F)
    (hFd : ∀ v ∈ C, DifferentiableAt ℝ F v) (hFinj : Set.InjOn F C)
    {Kf : NNReal} (hf : LipschitzWith Kf f) (hfinj : Set.InjOn f A)
    (hfd : ∀ y ∈ A, DifferentiableAt ℝ f y) (hA : MeasurableSet A) (hAC : A ⊆ F '' C)
    (hP : ∀ v ∈ C, F v ∈ A →
      P (F v) = LinearMap.range (fderiv ℝ F v).toLinearMap) :
    ∫⁻ y in f '' A, w y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) =
      ∫⁻ y in A, ENNReal.ofReal
        (((fderiv ℝ f y).toLinearMap.domRestrict (P y)).normDet) * w (f y)
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) := by
  set B : Set (EuclideanSpace ℝ (Fin n)) := C ∩ F ⁻¹' A with hB
  have hBm : MeasurableSet B := hC.inter (hA.preimage hF.continuous.measurable)
  have hFB : F '' B = A := by
    ext y
    constructor
    · rintro ⟨v, ⟨-, hvy⟩, rfl⟩
      exact hvy
    · intro hy
      obtain ⟨v, hv, rfl⟩ := hAC hy
      exact ⟨v, ⟨hv, hy⟩, rfl⟩
  have himg : f '' A = (fun v => f (F v)) '' B := by
    conv_lhs => rw [← hFB]
    rw [Set.image_image]
  have hinjB : Set.InjOn (fun v => f (F v)) B := fun v hv w hw hvw =>
    hFinj hv.1 hw.1 (hfinj (hFB ▸ (Set.mem_image_of_mem F hv)) (hFB ▸ (Set.mem_image_of_mem F hw)) hvw)
  have hlipB : LipschitzWith (KF * Kf) (fun v => f (F v)) := by
    have h := hf.comp hF
    rw [mul_comm] at h
    exact h
  have hAF := weighted_area_formula_lipschitz_injOn (f := fun v => f (F v)) hlipB hBm hinjB
    (fun y => w y)
  rw [finrank_euclideanSpace_fin] at hAF
  rw [himg, hAF]
  have hAF' := weighted_area_formula_lipschitz_injOn (f := F) hF hBm (hFinj.mono inter_subset_left)
    (fun y => ENNReal.ofReal (((fderiv ℝ f y).toLinearMap.domRestrict (P y)).normDet) * w (f y))
  rw [finrank_euclideanSpace_fin] at hAF'
  rw [← hFB, hAF']
  refine setLIntegral_congr_fun hBm ?_
  intro v hv
  obtain ⟨hvC, hvA⟩ := hv
  have hchain : fderiv ℝ (fun v => f (F v)) v =
      (fderiv ℝ f (F v)).comp (fderiv ℝ F v) := by
    have h1 : HasFDerivAt F (fderiv ℝ F v) v := (hFd v hvC).hasFDerivAt
    have h2 : HasFDerivAt f (fderiv ℝ f (F v)) (F v) := (hfd (F v) hvA).hasFDerivAt
    exact (h2.comp v h1).fderiv
  have hmult2 := LinearMap.normDet_comp (fderiv ℝ F v).toLinearMap
    (fderiv ℝ f (F v)).toLinearMap
  have hcomp_eq : ((fderiv ℝ f (F v) ∘SL fderiv ℝ F v) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) =
      (fderiv ℝ f (F v)).toLinearMap.comp (fderiv ℝ F v).toLinearMap := rfl
  have hsub : ((fderiv ℝ f (F v)).toLinearMap.domRestrict (P (F v))).normDet =
      ((fderiv ℝ f (F v)).toLinearMap.domRestrict
        (LinearMap.range (fderiv ℝ F v).toLinearMap)).normDet := by
    rw [hP v hvC hvA]
  simp only [areaJacobian]
  rw [hchain, hcomp_eq, hmult2, hsub]
  rw [ENNReal.ofReal_mul (LinearMap.normDet_nonneg _)]
  ring

theorem RectifiableVarifold.imageMeasure_apply_eq_setIntegral
    {M : Set E} {θ : E → ℝ} {P : E → Grassmannian n E}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule)
    {f : E → E} (hf : Measurable f) {K : Set E} (hK : MeasurableSet K) :
    (ofTangentField hM hθ hPm hPt).imageMeasure f (K ×ˢ (univ : Set (Grassmannian n E))) =
      ∫⁻ x in M ∩ f ⁻¹' K,
        ENNReal.ofReal (θ x) * ENNReal.ofReal (tangentialJacobian f (x, P x)) ∂μHE[n] := by
  rw [RectifiableVarifold.imageMeasure_apply (ofTangentField hM hθ hPm hPt) f hf
    (hK.prod MeasurableSet.univ)]
  have hpre : imageMap f ⁻¹' (K ×ˢ (univ : Set (Grassmannian n E))) =
      Prod.fst ⁻¹' (f ⁻¹' K) := by
    ext p
    simp [imageMap]
  rw [hpre]
  exact imageMass_eq_lintegral_tangentialJacobian hM hθ hPm hPt f (hK.preimage hf)

private theorem RectifiableVarifold.imageMeasure_mass_eq_integral
    {M : Set E} {θ : E → ℝ} {P : E → Grassmannian n E}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule)
    {f : E → E} (hf : Measurable f) :
    (ofTangentField hM hθ hPm hPt).imageMeasure f univ =
      ∫⁻ x in M,
        ENNReal.ofReal (θ x) * ENNReal.ofReal (tangentialJacobian f (x, P x)) ∂μHE[n] := by
  rw [RectifiableVarifold.imageMeasure_mass (ofTangentField hM hθ hPm hPt) f hf]
  simpa only [Set.preimage_univ, Set.inter_univ, setLIntegral_univ] using
    (imageMass_eq_lintegral_tangentialJacobian hM hθ hPm hPt f MeasurableSet.univ)

end

theorem setLIntegral_image_eq_of_pieces : ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (f : X → X) (Z : Set X) (D : ℕ → Set X) (u g : X → ℝ≥0∞), Function.Injective f → (∀ Y : Set X, μ Y = 0 → μ (f '' Y) = 0) → (∀ Y : Set X, NullMeasurableSet Y μ → NullMeasurableSet (f '' Y) μ) → NullMeasurableSet Z μ → (∀ i, MeasurableSet (D i)) → Pairwise (fun i j ↦ Disjoint (D i) (D j)) → μ (Z \ ⋃ i, D i) = 0 → (∀ i, ∫⁻ y in f '' (Z ∩ D i), u y ∂μ = ∫⁻ x in Z ∩ D i, g x ∂μ) → ∫⁻ y in f '' Z, u y ∂μ = ∫⁻ x in Z, g x ∂μ := by
  intro X _ μ f Z D u g hf hnull hnm hZ hD hdisj hrem hpiece
  have hrem' : Z \ ⋃ i, (Z ∩ D i) = Z \ ⋃ i, D i := by
    rw [← Set.inter_iUnion, Set.sdiff_self_inter]
  have hsub : ⋃ i, (Z ∩ D i) ⊆ Z := Set.iUnion_subset fun i ↦ Set.inter_subset_left
  have hZae : Z =ᵐ[μ] ⋃ i, (Z ∩ D i) := by
    refine ae_eq_set.2 ⟨by rw [hrem']; exact hrem, ?_⟩
    rw [Set.sdiff_eq_empty.2 hsub]
    exact measure_empty
  have hfZae : f '' Z =ᵐ[μ] ⋃ i, f '' (Z ∩ D i) := by
    rw [← Set.image_iUnion]
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · rw [← Set.image_sdiff hf, hrem']
      exact hnull _ hrem
    · rw [Set.sdiff_eq_empty.2 (Set.image_mono hsub)]
      exact measure_empty
  have hm : ∀ i, NullMeasurableSet (Z ∩ D i) μ := fun i ↦ hZ.inter (hD i).nullMeasurableSet
  have hd : ∀ i j, i ≠ j → Disjoint (Z ∩ D i) (Z ∩ D j) := fun i j hij ↦
    (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right
  calc ∫⁻ y in f '' Z, u y ∂μ = ∫⁻ y in ⋃ i, f '' (Z ∩ D i), u y ∂μ := setLIntegral_congr hfZae
    _ = ∑' i, ∫⁻ y in f '' (Z ∩ D i), u y ∂μ :=
        lintegral_iUnion₀ (fun i ↦ hnm _ (hm i))
          (fun i j hij ↦ (Set.disjoint_image_of_injective hf (hd i j hij)).aedisjoint) u
    _ = ∑' i, ∫⁻ x in Z ∩ D i, g x ∂μ := tsum_congr hpiece
    _ = ∫⁻ x in ⋃ i, (Z ∩ D i), g x ∂μ :=
        (lintegral_iUnion₀ hm (fun i j hij ↦ (hd i j hij).aedisjoint) g).symm
    _ = ∫⁻ x in Z, g x ∂μ := setLIntegral_congr hZae.symm

end DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation

end PieceAreaVariation

section TangentSpace

open Filter Function MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Topology CompactlySupported

namespace DifferentialGeometry.Analysis.GeometricMeasure.Varifold

open DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis.GeometricMeasure.Covering
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
open DifferentialGeometry.Analysis.GeometricMeasure.Varifold.RectifiableVarifold

noncomputable section

variable {n ℓ : ℕ}

private theorem plane_closedBall_measure (n ℓ : ℕ) (hn : 0 < n)
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (s : ℝ)
    (hP : Module.finrank ℝ P = n) (hs : 0 ≤ s) :
    ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (P : Set _))
        (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) s) =
      ENNReal.ofReal (euclideanUnitBallVolume n * s ^ n) := by
  have hrange : Set.range (P.subtypeₗᵢ : P → EuclideanSpace ℝ (Fin (n + ℓ))) = (P : Set _) := by
    ext x
    simp
  have hpre : (P.subtypeₗᵢ : P → EuclideanSpace ℝ (Fin (n + ℓ))) ⁻¹' closedBall 0 s =
      closedBall (0 : P) s := by
    ext x
    simp [mem_closedBall, dist_eq_norm]
  have h1 : ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (P : Set _))
      (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) s) =
      (μHE[n] : Measure P) (closedBall (0 : P) s) := by
    rw [← hrange, ← P.subtypeₗᵢ.isometry.map_euclideanHausdorffMeasure,
      Measure.map_apply P.subtypeₗᵢ.continuous.measurable measurableSet_closedBall, hpre]
  have h2 : (μHE[n] : Measure P) (closedBall (0 : P) s) =
      (volume : Measure P) (closedBall (0 : P) s) := by
    rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := P),
      show (μHE[Module.finrank ℝ P] : Measure P) = (μHE[n] : Measure P) from by rw [hP]]
  have h3 : (volume : Measure P) (closedBall (0 : P) s) =
      ENNReal.ofReal (euclideanUnitBallVolume n * s ^ n) := by
    have hPn : 0 < Module.finrank ℝ P := by rw [hP]; exact hn
    let _ : Nontrivial P := Module.nontrivial_of_finrank_pos hPn
    rw [Measure.addHaar_closedBall (μ := (volume : Measure P)) (0 : P) hs, hP]
    have hunit : (volume : Measure P) (ball (0 : P) 1) =
        ENNReal.ofReal (euclideanUnitBallVolume n) := by
      rw [InnerProductSpace.volume_ball, hP]
      simp [euclideanUnitBallVolume]
    rw [hunit, ← ENNReal.ofReal_mul (pow_nonneg hs n)]
    congr 1
    ring
  rw [h1, h2, h3]

private theorem blowup_cutoff_closedBall_bounds (n ℓ : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (x : EuclideanSpace ℝ (Fin (n + ℓ)))
    (f : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ)) (t : ℝ)
    (hμ : IsFiniteMeasureOnCompacts μ) (ht : 0 < t) :
    ((∀ y : EuclideanSpace ℝ (Fin (n + ℓ)), f y ≤ 1) →
        (∀ y : EuclideanSpace ℝ (Fin (n + ℓ)), 1 < ‖y‖ → f y ≤ 0) →
        ∫ y, f (t⁻¹ • (y - x)) ∂μ ≤ μ.real (closedBall x t)) ∧
      ((∀ y : EuclideanSpace ℝ (Fin (n + ℓ)), 0 ≤ f y) →
        (∀ y : EuclideanSpace ℝ (Fin (n + ℓ)), ‖y‖ ≤ 1 → 1 ≤ f y) →
        μ.real (closedBall x t) ≤ ∫ y, f (t⁻¹ • (y - x)) ∂μ) := by
  let _ := hμ
  let η : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₜ EuclideanSpace ℝ (Fin (n + ℓ)) :=
    (Homeomorph.subRight x).trans (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht.ne'))
  have hF : Integrable (fun y ↦ f (t⁻¹ • (y - x))) μ :=
    ((map_continuous f).comp η.continuous).integrable_of_hasCompactSupport
      (f.hasCompactSupport.comp_homeomorph η)
  have hB : MeasurableSet (closedBall x t) := measurableSet_closedBall
  have hI : Integrable ((closedBall x t).indicator (1 : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ)) μ :=
    (integrable_indicator_iff hB).2 (integrableOn_const measure_closedBall_lt_top.ne)
  rw [← integral_indicator_one hB]
  have hmem : ∀ y, ‖t⁻¹ • (y - x)‖ ≤ 1 ↔ y ∈ closedBall x t := fun y ↦ by
    rw [mem_closedBall, dist_eq_norm, norm_smul_of_nonneg (inv_nonneg.2 ht.le),
      inv_mul_le_iff₀ ht, mul_one]
  refine ⟨fun hle hout ↦ integral_mono hF hI fun y ↦ ?_,
    fun hnn hin ↦ integral_mono hI hF fun y ↦ ?_⟩
  · by_cases hy : y ∈ closedBall x t
    · rw [indicator_of_mem hy]
      exact hle _
    · rw [indicator_of_notMem hy]
      exact hout _ (not_le.1 fun h ↦ hy ((hmem y).1 h))
  · by_cases hy : y ∈ closedBall x t
    · rw [indicator_of_mem hy]
      exact hin _ ((hmem y).2 hy)
    · rw [indicator_of_notMem hy]
      exact hnn _

private theorem unit_ball_plane_cutoff_approx (n ℓ : ℕ) (hn : 0 < n)
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (hP : Module.finrank ℝ P = n) :
    (∀ a : ℝ, a < euclideanUnitBallVolume n →
      ∃ g : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ),
        (∀ y, g y ≤ 1) ∧ (∀ y, 1 < ‖y‖ → g y ≤ 0) ∧
          a < ∫ y in (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), g y ∂μHE[n]) ∧
    (∀ b : ℝ, euclideanUnitBallVolume n < b →
      ∃ h : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ),
        (∀ y, 0 ≤ h y) ∧ (∀ y, ‖y‖ ≤ 1 → 1 ≤ h y) ∧
          ∫ y in (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), h y ∂μHE[n] < b) := by
  set ν : Measure (EuclideanSpace ℝ (Fin (n + ℓ))) :=
    (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (P : Set _)
  have hω : 0 ≤ euclideanUnitBallVolume n := (euclideanUnitBallVolume_pos n).le
  have hfin : IsFiniteMeasureOnCompacts ν := by
    refine ⟨fun K hK ↦ ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    calc ν K ≤ ν (closedBall 0 (max R 0)) :=
          measure_mono (hR.trans (closedBall_subset_closedBall (le_max_left R 0)))
      _ = ENNReal.ofReal (euclideanUnitBallVolume n * max R 0 ^ n) :=
          plane_closedBall_measure n ℓ hn P _ hP (le_max_right R 0)
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hball : ∀ s : ℝ, 0 ≤ s →
      Integrable ((closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) s).indicator
        (1 : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ)) ν ∧
        ∫ y, (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) s).indicator
          (1 : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) y ∂ν = euclideanUnitBallVolume n * s ^ n := by
    intro s hs
    have hs' := plane_closedBall_measure n ℓ hn P s hP hs
    refine ⟨(integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (by rw [hs']; exact ENNReal.ofReal_ne_top)), ?_⟩
    rw [integral_indicator_one measurableSet_closedBall, measureReal_def, hs',
      ENNReal.toReal_ofReal (mul_nonneg hω (pow_nonneg hs n))]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hlim : Tendsto (fun δ : ℝ ↦ euclideanUnitBallVolume n * (1 - δ) ^ n)
        (𝓝[>] 0) (𝓝 (euclideanUnitBallVolume n)) := by
      have h0 : Tendsto (fun δ : ℝ ↦ euclideanUnitBallVolume n * (1 - δ) ^ n)
          (𝓝 0) (𝓝 (euclideanUnitBallVolume n * (1 - 0) ^ n)) :=
        (by fun_prop : Continuous fun δ : ℝ ↦ euclideanUnitBallVolume n * (1 - δ) ^ n).tendsto 0
      rw [sub_zero, one_pow, mul_one] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδa, hδ⟩ := ((hlim.eventually_const_lt ha).and (Ioo_mem_nhdsGT one_pos)).exists
    set φ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ :=
      fun y ↦ min 1 (max 0 ((1 - ‖y‖) / δ)) with hφ
    have hφ0 : ∀ y : EuclideanSpace ℝ (Fin (n + ℓ)), 1 < ‖y‖ → φ y = 0 := by
      intro y hy
      have : (1 - ‖y‖) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ.1
      simp only [hφ, max_eq_left this.le, min_eq_right zero_le_one]
    have hφs : HasCompactSupport φ :=
      HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) 1) fun y hy ↦
        hφ0 y (by simpa [mem_closedBall, dist_zero_right] using hy)
    let g : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ) := ⟨⟨φ, by fun_prop⟩, hφs⟩
    have hg : ∀ y, g y = φ y := fun y ↦ rfl
    have hle : (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (1 - δ)).indicator
        (1 : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) ≤ g := by
      intro y
      by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (1 - δ)
      · rw [Set.indicator_of_mem hy, Pi.one_apply, hg]
        have hy' : ‖y‖ ≤ 1 - δ := by simpa [mem_closedBall, dist_zero_right] using hy
        have h1 : 1 ≤ (1 - ‖y‖) / δ := by
          rw [le_div_iff₀ hδ.1]
          linarith
        simp only [hφ, max_eq_right (zero_le_one.trans h1), min_eq_left h1, le_refl]
      · rw [Set.indicator_of_notMem hy, hg]
        exact le_min zero_le_one (le_max_left _ _)
    have hδ1 : 0 ≤ 1 - δ := by linarith [hδ.2]
    refine ⟨g, fun y ↦ ?_, fun y hy ↦ ?_, ?_⟩
    · rw [hg]
      exact min_le_left _ _
    · rw [hg, hφ0 y hy]
    · calc a < euclideanUnitBallVolume n * (1 - δ) ^ n := hδa
        _ = ∫ y, (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (1 - δ)).indicator 1 y ∂ν :=
            (hball _ hδ1).2.symm
        _ ≤ ∫ y, g y ∂ν := integral_mono (hball _ hδ1).1 g.integrable hle
  · have hlim : Tendsto (fun δ : ℝ ↦ euclideanUnitBallVolume n * (1 + δ) ^ n)
        (𝓝[>] 0) (𝓝 (euclideanUnitBallVolume n)) := by
      have h0 : Tendsto (fun δ : ℝ ↦ euclideanUnitBallVolume n * (1 + δ) ^ n)
          (𝓝 0) (𝓝 (euclideanUnitBallVolume n * (1 + 0) ^ n)) :=
        (by fun_prop : Continuous fun δ : ℝ ↦ euclideanUnitBallVolume n * (1 + δ) ^ n).tendsto 0
      rw [add_zero, one_pow, mul_one] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδb, hδ⟩ := ((hlim.eventually_lt_const hb).and (Ioo_mem_nhdsGT one_pos)).exists
    set φ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ :=
      fun y ↦ min 1 (max 0 ((1 + δ - ‖y‖) / δ)) with hφ
    have hφ0 : ∀ y : EuclideanSpace ℝ (Fin (n + ℓ)), 1 + δ < ‖y‖ → φ y = 0 := by
      intro y hy
      have : (1 + δ - ‖y‖) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ.1
      simp only [hφ, max_eq_left this.le, min_eq_right zero_le_one]
    have hφs : HasCompactSupport φ :=
      HasCompactSupport.intro
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (1 + δ)) fun y hy ↦
        hφ0 y (by simpa [mem_closedBall, dist_zero_right] using hy)
    let h : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ) := ⟨⟨φ, by fun_prop⟩, hφs⟩
    have hh : ∀ y, h y = φ y := fun y ↦ rfl
    have hle : (h : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) ≤
        (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (1 + δ)).indicator 1 := by
      intro y
      by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (1 + δ)
      · rw [Set.indicator_of_mem hy, Pi.one_apply, hh]
        exact min_le_left _ _
      · rw [Set.indicator_of_notMem hy, hh,
          hφ0 y (by simpa [mem_closedBall, dist_zero_right] using hy)]
    have hδ1 : 0 ≤ 1 + δ := by linarith [hδ.1]
    refine ⟨h, fun y ↦ ?_, fun y hy ↦ ?_, ?_⟩
    · rw [hh]
      exact le_min zero_le_one (le_max_left _ _)
    · rw [hh]
      have h1 : 1 ≤ (1 + δ - ‖y‖) / δ := by
        rw [le_div_iff₀ hδ.1]
        linarith
      simp only [hφ, max_eq_right (zero_le_one.trans h1), min_eq_left h1, le_refl]
    · calc ∫ y, h y ∂ν ≤
            ∫ y, (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (1 + δ)).indicator 1 y ∂ν :=
            integral_mono h.integrable (hball _ hδ1).1 hle
        _ = euclideanUnitBallVolume n * (1 + δ) ^ n := (hball _ hδ1).2
        _ < b := hδb

private theorem blowup_closedBall_density (n ℓ : ℕ) (hn : 0 < n)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (x : EuclideanSpace ℝ (Fin (n + ℓ)))
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (c : ℝ)
    (hμ : IsFiniteMeasureOnCompacts μ) (hP : Module.finrank ℝ P = n) (hc : 0 < c)
    (hlim : ∀ f : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ),
      Tendsto (fun t : ℝ ↦ (t ^ n)⁻¹ * ∫ y, f (t⁻¹ • (y - x)) ∂μ) (𝓝[>] 0)
        (𝓝 (c * ∫ y in (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), f y ∂μHE[n]))) :
    Tendsto (fun ρ : ℝ ↦ μ.real (closedBall x ρ) / (euclideanUnitBallVolume n * ρ ^ n))
      (𝓝[>] 0) (𝓝 c) := by
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  have hL : Tendsto (fun t : ℝ ↦ (t ^ n)⁻¹ * μ.real (closedBall x t)) (𝓝[>] 0)
      (𝓝 (c * euclideanUnitBallVolume n)) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨g, hg1, hg0, hgP⟩ := (unit_ball_plane_cutoff_approx n ℓ hn P hP).1
        (a / c) ((div_lt_iff₀ hc).2 (by rwa [mul_comm]))
      rw [div_lt_iff₀ hc, mul_comm] at hgP
      filter_upwards [(hlim g).eventually (lt_mem_nhds hgP), self_mem_nhdsWithin]
        with t ht (ht0 : 0 < t)
      exact ht.trans_le (mul_le_mul_of_nonneg_left
        ((blowup_cutoff_closedBall_bounds n ℓ μ x g t hμ ht0).1 hg1 hg0)
        (inv_nonneg.2 (pow_nonneg ht0.le n)))
    · obtain ⟨h, hh0, hh1, hhP⟩ := (unit_ball_plane_cutoff_approx n ℓ hn P hP).2
        (b / c) ((lt_div_iff₀ hc).2 (by rwa [mul_comm]))
      rw [lt_div_iff₀ hc, mul_comm] at hhP
      filter_upwards [(hlim h).eventually (gt_mem_nhds hhP), self_mem_nhdsWithin]
        with t ht (ht0 : 0 < t)
      exact (mul_le_mul_of_nonneg_left
        ((blowup_cutoff_closedBall_bounds n ℓ μ x h t hμ ht0).2 hh0 hh1)
        (inv_nonneg.2 (pow_nonneg ht0.le n))).trans_lt ht
  have hdiv := hL.div_const (euclideanUnitBallVolume n)
  rw [mul_div_cancel_right₀ c hω.ne'] at hdiv
  exact hdiv.congr fun ρ ↦ by ring

theorem RectifiableVarifold.isFiniteMeasureOnCompacts_weight
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n) :
    IsFiniteMeasureOnCompacts V.weight := by
  refine ⟨fun K hK => ?_⟩
  rw [RectifiableVarifold.weight, Measure.map_apply measurable_fst hK.measurableSet]
  have hpre : Prod.fst ⁻¹' K =
      K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))) := by
    ext p
    simp
  rw [hpre]
  exact (hK.prod isCompact_univ).measure_lt_top

theorem RectifiableVarifold.exists_ae_finrank_tangentSpace
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n) :
    ∃ (M : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
      (P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))),
      V.HasAETangentPlane M P ∧
        ∀ᵐ x ∂V.weight, Module.finrank ℝ (P x).toSubmodule = n := by
  obtain ⟨M, P, hM, hP⟩ := V.exists_hasAETangentPlane
  exact ⟨M, P, hP, Filter.Eventually.of_forall fun _ => (P _).finrank_eq⟩

theorem RectifiableVarifold.aestronglyMeasurable_starProjection_tangentSpace
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n)
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hP : V.HasAETangentPlane M P) :
    AEStronglyMeasurable (fun x => (P x).starProjection) V.weight := by
  obtain ⟨g, hg, hPg⟩ := hP.1
  refine ⟨fun x => (g x).starProjection, ?_, ?_⟩
  · have h : StronglyMeasurable (fun x => Grassmannian.starProjection (g x)) :=
      (Grassmannian.continuous_starProjection.measurable.comp hg).stronglyMeasurable
    simpa only [Grassmannian.starProjection] using h
  · filter_upwards [hPg] with x hx
    rw [hx]

theorem RectifiableVarifold.exists_aestronglyMeasurable_starProjection_tangentSpace
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n) :
    ∃ (M : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
      (P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))),
      V.HasAETangentPlane M P ∧
        AEStronglyMeasurable (fun x => (P x).starProjection) V.weight := by
  obtain ⟨M, P, hM, hP⟩ := V.exists_hasAETangentPlane
  exact ⟨M, P, hP, V.aestronglyMeasurable_starProjection_tangentSpace hP⟩

theorem RectifiableVarifold.firstVariationFormula
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n)
    (F : ℝ × EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)))
    (hF : ContDiffOn ℝ 2 F (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (n + ℓ))))))
    (hzero : ∀ x, F (0, x) = x)
    (K : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (hK : IsCompact K)
    (hfU : ∀ t ∈ Ioo (-1 : ℝ) 1,
      MapsTo (fun x => F (t, x)) univ univ)
    (hinj : ∀ t ∈ Ioo (-1 : ℝ) 1, InjOn (fun x => F (t, x)) univ)
    (hfix : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x, x ∉ K → F (t, x) = x) :
    HasDerivAt
      (fun t : ℝ => (V.imageMeasure (fun x => F (t, x))
        (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))))).toReal)
      (∫ z : EuclideanSpace ℝ (Fin (n + ℓ)) × Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
        tangentialDivergence (initialVelocity F) z.1 z.2 ∂V.toMeasure) 0 :=
  V.toVarifold.hasDerivAt_mass_pushforward_of_velocity F hF (fun x _ => hzero x) K hK (subset_univ K)
    hfU hinj (fun t ht x _ hx => hfix t ht x hx) (initialVelocity F)
    (fun x _ => (initialVelocity_eq_deriv F x
      ((contDiffAt_deformation hF isOpen_univ (by norm_num) (mem_univ x)).differentiableAt
        (by norm_num))).symm)

private theorem blowUp_integral_eventuallyEq_weight
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule)
    (x : EuclideanSpace ℝ (Fin (n + ℓ))) (f : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ)) :
    (fun r : ℝ => ∫ y in blowUp x r '' M,
        f y * θ (x + r • y) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))) =ᶠ[𝓝[>] 0]
      (fun r : ℝ => (r ^ n)⁻¹ * ∫ y,
        f (r⁻¹ • (y - x)) ∂(ofTangentField hM hθ hPm hPt).weight) := by
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [blowup_set_integral_image (n + ℓ) n x r M (fun y => f y * θ (x + r • y)) hr]
  congr 1
  rw [integral_ofTangentField_weight hM hθ hPm hPt (fun z => f (r⁻¹ • (z - x)))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hz : x + r • (r⁻¹ • (z - x)) = z := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  simp only [blowUp, hz, mul_comm]

theorem hasWeightedApproximateTangentSpaceAt_of_tendsto
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {Q : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))} {x : EuclideanSpace ℝ (Fin (n + ℓ))}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule)
    (hrank : Module.finrank ℝ Q = n)
    (hlim : ∀ f : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ),
      Tendsto (fun t : ℝ => (t ^ n)⁻¹ * ∫ y,
        f (t⁻¹ • (y - x)) ∂(ofTangentField hM hθ hPm hPt).weight) (𝓝[>] 0)
        (𝓝 (θ x * ∫ y in (Q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), f y ∂μHE[n]))) :
    HasWeightedApproximateTangentSpaceAt n M θ x Q :=
  ⟨hrank, fun f => (hlim f).congr' (blowUp_integral_eventuallyEq_weight hM hθ hPm hPt x f).symm⟩

theorem hasWeightedApproximateTangentSpaceAt_iff_tendsto
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {Q : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))} {x : EuclideanSpace ℝ (Fin (n + ℓ))}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule) :
    HasWeightedApproximateTangentSpaceAt n M θ x Q ↔
      Module.finrank ℝ Q = n ∧ ∀ f : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ),
        Tendsto (fun t : ℝ => (t ^ n)⁻¹ * ∫ y,
          f (t⁻¹ • (y - x)) ∂(ofTangentField hM hθ hPm hPt).weight) (𝓝[>] 0)
          (𝓝 (θ x * ∫ y in (Q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), f y ∂μHE[n])) :=
  ⟨fun h => ⟨h.1, fun f => (h.2 f).congr' (blowUp_integral_eventuallyEq_weight hM hθ hPm hPt x f)⟩,
    fun h => hasWeightedApproximateTangentSpaceAt_of_tendsto hM hθ hPm hPt h.1 h.2⟩

private theorem ae_exists_weighted_tangent
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule)
    (hn : 0 < n) :
    ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      ∃! Q : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))),
        HasWeightedApproximateTangentSpaceAt n M θ x Q := by
  obtain ⟨N₀, C, F, hN₀m, hN₀null, hcover, hpiece⟩ :=
    hM.exists_compact_lipschitz_piece_cover (ℓ := ℓ)
  have hon : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      x ∈ M ∧ ∃ i, x ∈ F i '' C i := by
    filter_upwards [ae_restrict_mem₀ hθ.nullMeasurableSet,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hN₀null)] with x hxM hxN₀
    exact ⟨hxM, mem_iUnion.1 ((hcover hxM).resolve_left hxN₀)⟩
  have hblow : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      ∀ i, ∀ w ∈ C i, F i w = x → ∀ f : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ),
        Tendsto (fun t : ℝ => (t ^ n)⁻¹ * ∫ y,
          f (t⁻¹ • (y - x)) ∂(ofTangentField hM hθ hPm hPt).weight) (𝓝[>] 0)
          (𝓝 (θ x * ∫ y in (LinearMap.range (fderiv ℝ (F i) w).toLinearMap :
            Set (EuclideanSpace ℝ (Fin (n + ℓ)))), f y ∂μHE[n])) :=
    ae_all_iff.2 fun i => RectifiableVarifold.ae_tendsto_rescaled_weight_piece
      hM hθ hPm hPt (C i) (F i) hn (hpiece i)
  filter_upwards [hon, hblow] with x hxon hx
  obtain ⟨hxM, i, w, hw, hFw⟩ := hxon
  refine ⟨LinearMap.range (fderiv ℝ (F i) w).toLinearMap, ?_, ?_⟩
  · refine hasWeightedApproximateTangentSpaceAt_of_tendsto hM hθ hPm hPt ?_
      (fun f => hx i w hw hFw f)
    exact (LinearMap.finrank_range_of_inj (f := (fderiv ℝ (F i) w).toLinearMap)
      ((hpiece i).2.2.1 w hw).2).trans finrank_euclideanSpace_fin
  · intro Q hQ
    exact (HasWeightedApproximateTangentSpaceAt.unique (hθ.positive hxM).ne'
      (hasWeightedApproximateTangentSpaceAt_of_tendsto hM hθ hPm hPt
        ((LinearMap.finrank_range_of_inj (f := (fderiv ℝ (F i) w).toLinearMap)
          ((hpiece i).2.2.1 w hw).2).trans finrank_euclideanSpace_fin)
        (fun f => hx i w hw hFw f)) hQ).symm

private theorem RectifiableVarifold.hasDerivAt_areaFormula_mass
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n)
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule)
    (hV : V = ofTangentField hM hθ hPm hPt)
    (F : ℝ × EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)))
    (hF : ContDiffOn ℝ 2 F (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (n + ℓ))))))
    (hzero : ∀ x, F (0, x) = x)
    (K : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (hK : IsCompact K)
    (hfU : ∀ t ∈ Ioo (-1 : ℝ) 1, MapsTo (fun x => F (t, x)) univ univ)
    (hinj : ∀ t ∈ Ioo (-1 : ℝ) 1, InjOn (fun x => F (t, x)) univ)
    (hfix : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x, x ∉ K → F (t, x) = x) :
    HasDerivAt
      (fun t : ℝ => (∫⁻ x in M ∩ (fun x => F (t, x)) ⁻¹' K,
        ENNReal.ofReal (θ x) *
          ENNReal.ofReal (tangentialJacobian (fun x => F (t, x)) (x, P x)) ∂μHE[n]).toReal)
      (∫ z : EuclideanSpace ℝ (Fin (n + ℓ)) × Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
        tangentialDivergence (initialVelocity F) z.1 z.2 ∂V.toMeasure) 0 := by
  have h := V.firstVariationFormula F hF hzero K hK hfU hinj hfix
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
    with t ht
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin (n + ℓ)) => F (t, x)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hmem : Ioo (-1 : ℝ) 1 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ∈ 𝓝 (t, x) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Ioo_mem_nhds ht.1 ht.2) univ_mem
    exact (hF.contDiffAt hmem).continuousAt.comp
      (by fun_prop : ContinuousAt (fun x : EuclideanSpace ℝ (Fin (n + ℓ)) => (t, x)) x)
  rw [hV, DifferentialGeometry.Analysis.GeometricMeasure.FirstVariation.RectifiableVarifold.imageMeasure_apply_eq_setIntegral
    hM hθ hPm hPt hcont.measurable hK.measurableSet]

private theorem hasCompactSupport_initialVelocity
    {F : ℝ × EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))}
    {K : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {ε : ℝ}
    (hε : 0 < ε) (hK : IsCompact K)
    (hF : ContDiffOn ℝ 2 F (Ioo (-ε) ε ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (n + ℓ))))))
    (hfix : ∀ t ∈ Ioo (-ε) ε, ∀ x, x ∉ K → F (t, x) = x) :
    HasCompactSupport (initialVelocity F) := by
  refine HasCompactSupport.intro hK ?_
  intro x hxK
  have hconst : (fun t : ℝ => F (t, x)) =ᶠ[𝓝 0] fun _ => x := by
    filter_upwards [Ioo_mem_nhds (by linarith : (-ε : ℝ) < 0) (by linarith : (0 : ℝ) < ε)]
      with t ht
    exact hfix t ht x hxK
  have hdiff : DifferentiableAt ℝ F (0, x) :=
    (hF.contDiffAt (by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Ioo_mem_nhds (by linarith) (by linarith)) univ_mem)).differentiableAt
      (by norm_num)
  have h0 : initialVelocity F x = 0 := by
    rw [initialVelocity_eq_deriv F x hdiff, hconst.deriv_eq]
    simp
  exact h0

theorem RectifiableVarifold.hasDerivAt_imageMeasure_mass_of_compactVariation
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n)
    {F : ℝ × EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))}
    {ε : ℝ} {K : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hε : 0 < ε) (hK : IsCompact K)
    (hF : ContDiffOn ℝ 2 F (Ioo (-ε) ε ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (n + ℓ))))))
    (hzero : ∀ x, F (0, x) = x)
    (hfix : ∀ t ∈ Ioo (-ε) ε, ∀ x, x ∉ K → F (t, x) = x)
    (hinj : ∀ t ∈ Ioo (-ε) ε, InjOn (fun x => F (t, x)) univ) :
    HasDerivAt
      (fun t : ℝ => (V.imageMeasure (fun x => F (t, x))
        (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))))).toReal)
      (V.toVarifold.firstVariation (initialVelocity F)) 0 := by
  set d : ℝ := ε / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hdne : d ≠ 0 := hd0.ne'
  set G : ℝ × EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)) :=
    fun p => F (d * p.1, p.2) with hG
  have hmem : ∀ t ∈ Ioo (-1 : ℝ) 1, d * t ∈ Ioo (-ε) ε := by
    intro t ht
    have hεd : ε = 2 * d := by rw [hd]; ring
    constructor <;> nlinarith [ht.1, ht.2, hd0, hεd]
  have hG2 : ContDiffOn ℝ 2 G (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) := by
    have hlin : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin (n + ℓ)) => (d * p.1, p.2)) := by
      fun_prop
    refine hF.comp hlin.contDiffOn ?_
    rintro ⟨t, x⟩ ⟨ht, -⟩
    exact ⟨hmem t ht, mem_univ x⟩
  have hmain := V.firstVariationFormula G hG2 (fun x => by simp [hG, hzero x]) K hK
    (fun t _ x _ => mem_univ x) (fun t ht => hinj (d * t) (hmem t ht))
    (fun t ht x hx => hfix (d * t) (hmem t ht) x hx)
  have hFd : ∀ x, DifferentiableAt ℝ F (0, x) := by
    intro x
    exact (hF.contDiffAt (by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Ioo_mem_nhds (by linarith) (by linarith)) univ_mem)).differentiableAt
      (by norm_num)
  have hvel : initialVelocity G = fun x => d • initialVelocity F x := by
    funext x
    have hGd : DifferentiableAt ℝ G (0, x) :=
      (hG2.contDiffAt (by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod (Ioo_mem_nhds (by norm_num) (by norm_num)) univ_mem)).differentiableAt
        (by norm_num)
    rw [initialVelocity_eq_deriv G x hGd, initialVelocity_eq_deriv F x (hFd x)]
    have hslice : DifferentiableAt ℝ (fun s : ℝ => F (s, x)) 0 :=
      (hFd x).comp 0 (differentiableAt_id.prodMk (differentiableAt_const x))
    have h1 : HasDerivAt (fun t : ℝ => F (d * t, x))
        (d • deriv (fun s : ℝ => F (s, x)) 0) 0 := by
      have hh : HasDerivAt (fun t : ℝ => d * id t) (d * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_mul d
      have hg : HasDerivAt (fun s : ℝ => F (s, x))
          (deriv (fun s : ℝ => F (s, x)) 0) (d * id 0) := by
        simpa using hslice.hasDerivAt
      simpa [Function.comp_def, id_eq] using hg.scomp 0 hh
    have h2 := h1.deriv
    simp only [hG]
    rw [h2]
  have hcont : ContDiff ℝ 1 (initialVelocity F) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact contDiffAt_initialVelocity F x (hF.contDiffAt (by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Ioo_mem_nhds (by linarith) (by linarith)) univ_mem))
  have hFV : V.toVarifold.firstVariation (initialVelocity G)
      = d * V.toVarifold.firstVariation (initialVelocity F) := by
    rw [hvel]
    exact firstVariation_const_smul _ d hcont
  have hcomp : HasDerivAt
      ((fun s : ℝ => (V.imageMeasure (fun x => F (s, x))
        (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))))).toReal) ∘
        (fun t : ℝ => d * t))
      (d * V.toVarifold.firstVariation (initialVelocity F)) 0 := by
    rw [← hFV]
    exact hmain
  have hh : HasDerivAt (fun t : ℝ => d⁻¹ * t) (d⁻¹ * 1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_mul (d⁻¹)
  have hcomp' : HasDerivAt
      ((fun s : ℝ => (V.imageMeasure (fun x => F (s, x))
        (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))))).toReal) ∘
        (fun t : ℝ => d * t))
      (d * V.toVarifold.firstVariation (initialVelocity F)) (d⁻¹ * id 0) := by
    simpa using hcomp
  have hfinal := hcomp'.comp 0 hh
  have hfun : (((fun s : ℝ => (V.imageMeasure (fun x => F (s, x))
        (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))))).toReal) ∘
        (fun t : ℝ => d * t)) ∘ (fun t : ℝ => d⁻¹ * t))
      = fun s : ℝ => (V.imageMeasure (fun x => F (s, x))
        (K ×ˢ (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))))).toReal := by
    funext t
    simp only [Function.comp_apply]
    congr 1
    rw [← mul_assoc, mul_inv_cancel₀ hdne, one_mul]
  have hderiv : (d * V.toVarifold.firstVariation (initialVelocity F)) * (d⁻¹ * 1)
      = V.toVarifold.firstVariation (initialVelocity F) := by
    rw [mul_one, mul_assoc, mul_comm (V.toVarifold.firstVariation (initialVelocity F)) d⁻¹,
      ← mul_assoc, mul_inv_cancel₀ hdne, one_mul]
  rw [hfun, hderiv] at hfinal
  exact hfinal

theorem RectifiableVarifold.weight_tendsto_density
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule)
    (hn : 0 < n) :
    ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      Tendsto (fun r : ℝ =>
        (ofTangentField hM hθ hPm hPt).weight.real (closedBall x r) /
          (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (θ x)) := by
  obtain ⟨N₀, C, F, hN₀m, hN₀null, hcover, hpiece⟩ :=
    hM.exists_compact_lipschitz_piece_cover (ℓ := ℓ)
  have hon : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      x ∈ M ∧ ∃ i, x ∈ F i '' C i := by
    filter_upwards [ae_restrict_mem₀ hθ.nullMeasurableSet,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hN₀null)] with x hxM hxN₀
    exact ⟨hxM, mem_iUnion.1 ((hcover hxM).resolve_left hxN₀)⟩
  have hblow : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      ∀ i, ∀ w ∈ C i, F i w = x → ∀ f : C_c(EuclideanSpace ℝ (Fin (n + ℓ)), ℝ),
        Tendsto (fun t : ℝ => (t ^ n)⁻¹ * ∫ y,
          f (t⁻¹ • (y - x)) ∂(ofTangentField hM hθ hPm hPt).weight) (𝓝[>] 0)
          (𝓝 (θ x * ∫ y in (LinearMap.range (fderiv ℝ (F i) w).toLinearMap :
            Set (EuclideanSpace ℝ (Fin (n + ℓ)))), f y ∂μHE[n])) :=
    ae_all_iff.2 fun i => RectifiableVarifold.ae_tendsto_rescaled_weight_piece
      hM hθ hPm hPt (C i) (F i) hn (hpiece i)
  filter_upwards [hon, hblow, ae_restrict_mem₀ hθ.nullMeasurableSet] with x hxon hx hxM
  obtain ⟨-, i, w, hw, hFw⟩ := hxon
  have hP : Module.finrank ℝ (LinearMap.range (fderiv ℝ (F i) w).toLinearMap) = n :=
    (LinearMap.finrank_range_of_inj (f := (fderiv ℝ (F i) w).toLinearMap)
      ((hpiece i).2.2.1 w hw).2).trans finrank_euclideanSpace_fin
  exact blowup_closedBall_density n ℓ hn _ x _ (θ x)
    (RectifiableVarifold.isFiniteMeasureOnCompacts_weight _) hP (hθ.positive hxM)
    (fun f => hx i w hw hFw f)

theorem RectifiableVarifold.approxTangentAE
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule)
    (hn : 0 < n) :
    ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      (∃! Q : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))),
        HasWeightedApproximateTangentSpaceAt n M θ x Q) ∧
      Tendsto (fun r : ℝ =>
        (ofTangentField hM hθ hPm hPt).weight.real (closedBall x r) /
          (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (θ x)) := by
  filter_upwards [ae_exists_weighted_tangent hM hθ hPm hPt hn,
    RectifiableVarifold.weight_tendsto_density hM hθ hPm hPt hn] with x h1 h2
  exact ⟨h1, h2⟩

private theorem isApproxTangentAt_of_hasWeightedApproximateTangentSpaceAt
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {x : EuclideanSpace ℝ (Fin (n + ℓ))} {Q : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule)
    (hx : x ∈ M) (h : HasWeightedApproximateTangentSpaceAt n M θ x Q.toSubmodule) :
    (ofTangentField hM hθ hPm hPt).toVarifold.isApproxTangentAt x Q :=
  ⟨θ x, hθ.positive hx, ((hasWeightedApproximateTangentSpaceAt_iff_tendsto hM hθ hPm hPt).1 h).2⟩

private theorem ae_exists_isApproxTangentAt
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule)
    (hn : 0 < n) :
    ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
        (ofTangentField hM hθ hPm hPt).toVarifold.isApproxTangentAt x T ∧
          HasWeightedApproximateTangentSpaceAt n M θ x T.toSubmodule := by
  filter_upwards [ae_exists_weighted_tangent hM hθ hPm hPt hn,
    ae_restrict_mem₀ hθ.nullMeasurableSet] with x hx hxM
  obtain ⟨Q, hQ, -⟩ := hx
  exact ⟨⟨Q, hQ.1⟩,
    isApproxTangentAt_of_hasWeightedApproximateTangentSpaceAt hM hθ hPm hPt hxM hQ, hQ⟩

theorem RectifiableVarifold.ae_hasWeightedApproximateTangentSpaceAt_iff_isApproxTangentAt
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule)
    (hn : 0 < n) :
    ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      ∀ Q : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
        HasWeightedApproximateTangentSpaceAt n M θ x Q.toSubmodule ↔
          (ofTangentField hM hθ hPm hPt).toVarifold.isApproxTangentAt x Q := by
  filter_upwards [ae_exists_isApproxTangentAt hM hθ hPm hPt hn,
    ae_restrict_mem₀ hθ.nullMeasurableSet] with x hx hxM Q
  obtain ⟨T, hT, hTw⟩ := hx
  refine ⟨isApproxTangentAt_of_hasWeightedApproximateTangentSpaceAt hM hθ hPm hPt hxM,
    fun hQ => ?_⟩
  rw [hQ.unique hT]
  exact hTw

theorem RectifiableVarifold.ae_existsUnique_isApproxTangentAt
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M),
      HasApproximateTangentSpaceAt n M x (P x).toSubmodule)
    (hn : 0 < n) :
    ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      (∃! Q : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
        (ofTangentField hM hθ hPm hPt).toVarifold.isApproxTangentAt x Q) ∧
      (∃ h : ∃ Q, (ofTangentField hM hθ hPm hPt).toVarifold.isApproxTangentAt x Q,
        HasWeightedApproximateTangentSpaceAt n M θ x
          ((ofTangentField hM hθ hPm hPt).toVarifold.approxTangentAt x h).toSubmodule) ∧
      Tendsto (fun r : ℝ =>
        (ofTangentField hM hθ hPm hPt).weight.real (closedBall x r) /
          (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (θ x)) := by
  filter_upwards [ae_exists_isApproxTangentAt hM hθ hPm hPt hn,
    RectifiableVarifold.weight_tendsto_density hM hθ hPm hPt hn] with x hx hd
  obtain ⟨T, hT, hTw⟩ := hx
  have hex : ∃ Q, (ofTangentField hM hθ hPm hPt).toVarifold.isApproxTangentAt x Q := ⟨T, hT⟩
  have heq : (ofTangentField hM hθ hPm hPt).toVarifold.approxTangentAt x hex = T :=
    (Classical.choose_spec hex).unique hT
  refine ⟨⟨T, hT, fun Q hQ => hQ.unique hT⟩, ⟨hex, ?_⟩, hd⟩
  rw [heq]
  exact hTw

theorem RectifiableVarifold.ae_finrank_approxTangentAt
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n) (hn : 0 < n) :
    ∀ᵐ x ∂V.weight, ∃ h : ∃ Q, V.toVarifold.isApproxTangentAt x Q,
      Module.finrank ℝ (V.toVarifold.approxTangentAt x h).toSubmodule = n := by
  obtain ⟨M, θ, P, hM, hθ, hPm, hPt, hV⟩ := V.isRectifiable
  obtain rfl : V = ofTangentField hM hθ hPm hPt := RectifiableVarifold.ext hV
  have hac : (ofTangentField hM hθ hPm hPt).weight ≪
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M := by
    rw [ofTangentField_weight hM hθ hPm hPt]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le (ae_exists_isApproxTangentAt hM hθ hPm hPt hn)] with x hx
  obtain ⟨T, hT, -⟩ := hx
  exact ⟨⟨T, hT⟩, Grassmannian.finrank_eq _⟩

end

end DifferentialGeometry.Analysis.GeometricMeasure.Varifold

end TangentSpace
