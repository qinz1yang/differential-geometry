/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Lipschitz
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Weighted
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.General
public import DifferentialGeometry.Analysis.InnerProductSpace.NormDetSmooth
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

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
