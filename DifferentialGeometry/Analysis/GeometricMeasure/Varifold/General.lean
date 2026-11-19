/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open Filter Function MeasureTheory Module Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Varifold
namespace Grassmannian

def normalProjection (S : Grassmannian n E) : E →L[ℝ] E :=
  S.toSubmoduleᗮ.starProjection

end Grassmannian
end Varifold

def isRelCompactOpenIn (W U : Set E) : Prop :=
  IsOpen W ∧ IsCompact (closure W) ∧ closure W ⊆ U

@[ext]
structure Varifold (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (U : Set E) where
  isOpen_domain : IsOpen U
  toMeasure : Measure (E × Grassmannian n E)
  supported : toMeasure (Uᶜ ×ˢ (Set.univ : Set (Grassmannian n E))) = 0
  finite_on_compact : ∀ K : Set E, IsCompact K → K ⊆ U →
    toMeasure (K ×ˢ (Set.univ : Set (Grassmannian n E))) ≠ ∞

namespace Varifold

variable {U W : Set E}

def domainMeasure (V : Varifold n U) :
    Measure (U ×ˢ (univ : Set (Grassmannian n E))) :=
  V.toMeasure.comap Subtype.val

theorem domainMeasure_apply (V : Varifold n U)
    (A : Set (U ×ˢ (univ : Set (Grassmannian n E)))) :
    V.domainMeasure A = V.toMeasure (Subtype.val '' A) :=
  (MeasurableEmbedding.subtype_coe
    (V.isOpen_domain.measurableSet.prod MeasurableSet.univ)).comap_apply _ _

instance domainMeasure.instIsLocallyFiniteMeasure (V : Varifold n U) :
    IsLocallyFiniteMeasure V.domainMeasure := by
  let : LocallyCompactSpace (U ×ˢ (univ : Set (Grassmannian n E))) :=
    (V.isOpen_domain.prod isOpen_univ).locallyCompactSpace
  constructor
  intro z
  obtain ⟨C, hCcompact, hCnhds⟩ := exists_compact_mem_nhds z
  let K : Set E := (fun w : U ×ˢ (univ : Set (Grassmannian n E)) ↦
    w.1.1) '' C
  have hKcompact : IsCompact K :=
    hCcompact.image (continuous_fst.comp continuous_subtype_val)
  have hKU : K ⊆ U := by rintro _ ⟨w, _, rfl⟩; exact w.2.1
  refine ⟨C, hCnhds, ?_⟩
  rw [V.domainMeasure_apply]
  apply (measure_mono ?_).trans_lt
    (lt_top_iff_ne_top.2 (V.finite_on_compact K hKcompact hKU))
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨⟨w, hw, rfl⟩, Set.mem_univ _⟩

instance domainMeasure.instRegular (V : Varifold n U) :
    Measure.Regular V.domainMeasure := by
  let : LocallyCompactSpace (U ×ˢ (univ : Set (Grassmannian n E))) :=
    (V.isOpen_domain.prod isOpen_univ).locallyCompactSpace
  let := domainMeasure.instIsLocallyFiniteMeasure V
  infer_instance

theorem map_domainMeasure (V : Varifold n U) :
    V.domainMeasure.map Subtype.val = V.toMeasure := by
  rw [domainMeasure, map_comap_subtype_coe
    (V.isOpen_domain.measurableSet.prod MeasurableSet.univ)]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  have hcomp : {z : E × Grassmannian n E | ¬z ∈ U ×ˢ univ} =
      Uᶜ ×ˢ univ := by ext z; simp
  rw [hcomp]
  exact V.supported

instance toMeasure.instSigmaFinite (V : Varifold n U) : SigmaFinite V.toMeasure := by
  let : LocallyCompactSpace (U ×ˢ (univ : Set (Grassmannian n E))) :=
    (V.isOpen_domain.prod isOpen_univ).locallyCompactSpace
  let := domainMeasure.instIsLocallyFiniteMeasure V
  rw [← V.map_domainMeasure]
  exact (MeasurableEmbedding.subtype_coe
    (V.isOpen_domain.measurableSet.prod MeasurableSet.univ)).sigmaFinite_map

def ofDomainMeasure (hU : IsOpen U)
    (μ : Measure (U ×ˢ (univ : Set (Grassmannian n E))))
    [IsLocallyFiniteMeasure μ] : Varifold n U where
  isOpen_domain := hU
  toMeasure := μ.map Subtype.val
  supported := by
    rw [Measure.map_apply measurable_subtype_coe
      (hU.measurableSet.compl.prod MeasurableSet.univ)]
    have hempty : Subtype.val ⁻¹' (Uᶜ ×ˢ (univ : Set (Grassmannian n E))) =
        (∅ : Set (U ×ˢ (univ : Set (Grassmannian n E)))) := by
      ext z
      simp [z.2.1]
    rw [hempty, measure_empty]
  finite_on_compact := by
    intro K hK hKU
    rw [Measure.map_apply measurable_subtype_coe
      (hK.measurableSet.prod MeasurableSet.univ)]
    apply IsCompact.measure_ne_top
    apply Topology.IsInducing.subtypeVal.isCompact_preimage'
      (hK.prod isCompact_univ)
    rw [Subtype.range_val]
    exact prod_mono hKU Subset.rfl

@[simp] theorem domainMeasure_ofDomainMeasure (hU : IsOpen U)
    (μ : Measure (U ×ˢ (univ : Set (Grassmannian n E))))
    [IsLocallyFiniteMeasure μ] :
    (ofDomainMeasure hU μ).domainMeasure = μ := by
  exact (MeasurableEmbedding.subtype_coe
    (hU.measurableSet.prod MeasurableSet.univ)).comap_map _

theorem ae_mem_domain (V : Varifold n U) :
    ∀ᵐ z ∂V.toMeasure, z ∈ U ×ˢ (univ : Set (Grassmannian n E)) := by
  rw [ae_iff]
  have hcomp : {z : E × Grassmannian n E | ¬z ∈ U ×ˢ univ} =
      Uᶜ ×ˢ univ := by ext z; simp
  rw [hcomp]
  exact V.supported

def weight (V : Varifold n U) : Measure E :=
  V.toMeasure.map Prod.fst

def massOn (V : Varifold n U) (A : Set E) : ℝ≥0∞ :=
  V.weight A

theorem weight_apply (V : Varifold n U) {A : Set E} (hA : MeasurableSet A) :
    V.weight A = V.toMeasure (A ×ˢ (Set.univ : Set (Grassmannian n E))) := by
  rw [weight, MeasureTheory.Measure.map_apply measurable_fst hA]
  congr 1
  ext z
  simp

theorem massOn_eq (V : Varifold n U) {A : Set E} (hA : MeasurableSet A) :
    V.massOn A = V.toMeasure (A ×ˢ (Set.univ : Set (Grassmannian n E))) :=
  V.weight_apply hA

theorem weight_finite_on_compact (V : Varifold n U) (K : Set E)
    (hK : IsCompact K) (hKU : K ⊆ U) : V.weight K ≠ ∞ := by
  rw [V.weight_apply hK.measurableSet]
  exact V.finite_on_compact K hK hKU

def domainWeight (V : Varifold n U) : Measure U :=
  V.weight.comap Subtype.val

theorem domainWeight_apply (V : Varifold n U) (A : Set U) :
    V.domainWeight A = V.weight (Subtype.val '' A) :=
  (MeasurableEmbedding.subtype_coe V.isOpen_domain.measurableSet).comap_apply _ _

instance domainWeight.instIsLocallyFiniteMeasure (V : Varifold n U) :
    IsLocallyFiniteMeasure V.domainWeight := by
  let : LocallyCompactSpace U := V.isOpen_domain.locallyCompactSpace
  constructor
  intro x
  obtain ⟨K, hKcompact, hKnhds⟩ := exists_compact_mem_nhds x
  refine ⟨K, hKnhds, ?_⟩
  rw [V.domainWeight_apply]
  exact lt_top_iff_ne_top.2 (V.weight_finite_on_compact _
    (hKcompact.image continuous_subtype_val) (by rintro _ ⟨y, _, rfl⟩; exact y.2))

instance domainWeight.instRegular (V : Varifold n U) :
    Measure.Regular V.domainWeight := by
  let : LocallyCompactSpace U := V.isOpen_domain.locallyCompactSpace
  let := domainWeight.instIsLocallyFiniteMeasure V
  infer_instance

theorem map_domainWeight (V : Varifold n U) :
    V.domainWeight.map Subtype.val = V.weight := by
  rw [domainWeight, map_comap_subtype_coe V.isOpen_domain.measurableSet]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change V.weight Uᶜ = 0
  rw [V.weight_apply V.isOpen_domain.measurableSet.compl]
  exact V.supported

instance weight.instSigmaFinite (V : Varifold n U) : SigmaFinite V.weight := by
  let := domainWeight.instIsLocallyFiniteMeasure V
  rw [← V.map_domainWeight]
  exact (MeasurableEmbedding.subtype_coe V.isOpen_domain.measurableSet).sigmaFinite_map

def domainProjection : (U ×ˢ (univ : Set (Grassmannian n E))) → U :=
  fun z ↦ ⟨z.1.1, z.2.1⟩

theorem domainWeight_eq_map_domainMeasure (V : Varifold n U) :
    V.domainWeight = V.domainMeasure.map domainProjection := by
  apply Measure.ext
  intro A hA
  have hp : Measurable (domainProjection (n := n) (U := U)) :=
    (measurable_fst.comp measurable_subtype_coe).subtype_mk
  rw [Measure.map_apply hp hA, V.domainMeasure_apply, V.domainWeight_apply,
    V.weight_apply ((MeasurableEmbedding.subtype_coe
      V.isOpen_domain.measurableSet).measurableSet_image.mpr hA)]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨x, hx, hxz⟩, _⟩
    exact ⟨⟨(x.1, z.2), x.2, mem_univ _⟩, hx, Prod.ext hxz rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨domainProjection y, hy, rfl⟩, mem_univ _⟩

theorem massOn_domain_eq (V : Varifold n U) :
    V.massOn U = V.domainMeasure univ := by
  rw [V.massOn_eq V.isOpen_domain.measurableSet, V.domainMeasure_apply]
  rw [image_univ, Subtype.range_val]

def supportInDomain (V : Varifold n U) : Set E :=
  U ∩ V.weight.support

def isLocallyIntegrableMultiplicityOn (n : ℕ) (U M : Set E) (θ : E → ℝ) : Prop :=
  M ⊆ U ∧ NullMeasurableSet M (μHE[n] : Measure E) ∧ (∀ x ∈ M, 0 < θ x) ∧
    AEMeasurable θ ((μHE[n] : Measure E).restrict M) ∧
    ∀ K : Set E, IsCompact K → K ⊆ U → IntegrableOn θ (M ∩ K) μHE[n]

def isVarifoldOf (V : Varifold n U) (M : Set E) (θ : E → ℝ) : Prop :=
  Rectifiable.CountablyRectifiable n M ∧
    isLocallyIntegrableMultiplicityOn n U M θ ∧
    ∃ P : E → Grassmannian n E,
      AEMeasurable P
        (((μHE[n] : Measure E).restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))) ∧
      (∀ᵐ x ∂((μHE[n] : Measure E).restrict M),
        Rectifiable.HasWeightedApproximateTangentSpaceAt n M θ x (P x).toSubmodule) ∧
      V.toMeasure = (((μHE[n] : Measure E).restrict M).withDensity
        (fun x ↦ ENNReal.ofReal (θ x))).map (fun x ↦ (x, P x))

def isRectifiable (V : Varifold n U) : Prop :=
  ∃ M θ, V.isVarifoldOf M θ

def isIntegral (V : Varifold n U) : Prop :=
  ∃ M θ, V.isVarifoldOf M θ ∧
    ∀ᵐ x ∂((μHE[n] : Measure E).restrict M), ∃ k : ℕ, θ x = k

open scoped CompactlySupported in
def isApproxTangentAt (V : Varifold n U) (x : E) (P : Grassmannian n E) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ f : C_c(E, ℝ),
    Tendsto (fun t : ℝ ↦ (t ^ n)⁻¹ * ∫ y, f (t⁻¹ • (y - x)) ∂V.weight) (𝓝[>] 0)
      (𝓝 (c * ∫ y in (P.toSubmodule : Set E), f y ∂μHE[n]))

theorem isApproxTangentAt.unique {V : Varifold n U} {x : E} {P Q : Grassmannian n E}
    (hP : V.isApproxTangentAt x P) (hQ : V.isApproxTangentAt x Q) : P = Q := by
  obtain ⟨c, hc, hPlim⟩ := hP
  obtain ⟨c', hc', hQlim⟩ := hQ
  let := Rectifiable.regular_euclideanHausdorffMeasure_restrict_submodule P.finrank_eq
  let := Rectifiable.regular_euclideanHausdorffMeasure_restrict_submodule Q.finrank_eq
  have hmeas : ENNReal.ofReal c • (μHE[n] : Measure E).restrict (P.toSubmodule : Set E) =
      ENNReal.ofReal c' • (μHE[n] : Measure E).restrict (Q.toSubmodule : Set E) := by
    let : (ENNReal.ofReal c • (μHE[n] : Measure E).restrict (P.toSubmodule : Set E)).Regular :=
      .smul ENNReal.ofReal_ne_top
    let : (ENNReal.ofReal c' • (μHE[n] : Measure E).restrict (Q.toSubmodule : Set E)).Regular :=
      .smul ENNReal.ofReal_ne_top
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hc.le,
      ENNReal.toReal_ofReal hc'.le, smul_eq_mul, smul_eq_mul]
    exact tendsto_nhds_unique (hPlim f) (hQlim f)
  have hsupp (a : ℝ≥0∞) (μ : Measure E) (ha : a ≠ 0) : (a • μ).support = μ.support :=
    Measure.smul_absolutelyContinuous.support_mono.antisymm
      (Measure.absolutelyContinuous_smul ha).support_mono
  apply Grassmannian.ext
  apply SetLike.ext'
  calc (P.toSubmodule : Set E)
      = ((μHE[n] : Measure E).restrict (P.toSubmodule : Set E)).support :=
        (Rectifiable.support_euclideanHausdorffMeasure_restrict_submodule P.finrank_eq).symm
    _ = (ENNReal.ofReal c • (μHE[n] : Measure E).restrict (P.toSubmodule : Set E)).support :=
        (hsupp _ _ (ENNReal.ofReal_pos.2 hc).ne').symm
    _ = (ENNReal.ofReal c' • (μHE[n] : Measure E).restrict (Q.toSubmodule : Set E)).support := by
        rw [hmeas]
    _ = ((μHE[n] : Measure E).restrict (Q.toSubmodule : Set E)).support :=
        hsupp _ _ (ENNReal.ofReal_pos.2 hc').ne'
    _ = (Q.toSubmodule : Set E) :=
        Rectifiable.support_euclideanHausdorffMeasure_restrict_submodule Q.finrank_eq

def approxTangentAt (V : Varifold n U) (x : E) (hx : ∃ P, V.isApproxTangentAt x P) :
    Grassmannian n E :=
  Classical.choose hx

end Varifold

namespace Varifold

namespace RectifiableVarifold

variable (V : RectifiableVarifold (E := E) n)

def toVarifold : Varifold n (univ : Set E) where
  isOpen_domain := isOpen_univ
  toMeasure := V.toMeasure
  supported := by simp
  finite_on_compact K hK _ := (hK.prod isCompact_univ).measure_lt_top.ne

theorem toVarifold_toMeasure : V.toVarifold.toMeasure = V.toMeasure := rfl

theorem toVarifold_weight : V.toVarifold.weight = V.weight := rfl

def restrictOpen {U : Set E} (hU : IsOpen U) : Varifold n U where
  isOpen_domain := hU
  toMeasure := V.toMeasure.restrict (U ×ˢ univ)
  supported := by
    rw [Measure.restrict_apply (hU.measurableSet.compl.prod MeasurableSet.univ)]
    have hdisj : (Uᶜ ×ˢ (univ : Set (Grassmannian n E))) ∩ (U ×ˢ univ) = ∅ := by
      ext z
      simp
    rw [hdisj, measure_empty]
  finite_on_compact K hK _ :=
    ne_top_of_le_ne_top (hK.prod isCompact_univ).measure_lt_top.ne (Measure.restrict_le_self _)

end RectifiableVarifold

end Varifold

namespace Varifold

variable {U W : Set E}

private def gramProjOperator
    (L : E →L[ℝ] E) (π : E →L[ℝ] E) : E →L[ℝ] E :=
  π.comp (L.adjoint.comp (L.comp π)) + (ContinuousLinearMap.id ℝ E - π)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_gramProjOperator :
    Continuous (fun p : (E →L[ℝ] E) × Grassmannian n E ↦
      gramProjOperator p.1 p.2.starProjection) := by
  have hπ : Continuous (fun p : (E →L[ℝ] E) × Grassmannian n E ↦
      p.2.starProjection) :=
    Grassmannian.continuous_starProjection.comp continuous_snd
  have hadj : Continuous (fun p : (E →L[ℝ] E) × Grassmannian n E ↦
      p.1.adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp continuous_fst
  have hLp : Continuous (fun p : (E →L[ℝ] E) × Grassmannian n E ↦
      p.1 * p.2.starProjection) :=
    continuous_fst.mul hπ
  have hcomp : Continuous (fun p : (E →L[ℝ] E) × Grassmannian n E ↦
      p.2.starProjection * (p.1.adjoint * (p.1 * p.2.starProjection))) :=
    hπ.mul (hadj.mul hLp)
  exact hcomp.add (continuous_const.sub hπ)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem normDet_comp_subtype_sq_eq_det
    (L : E →L[ℝ] E) (S : Submodule ℝ E) :
    ((L.toLinearMap.comp S.subtype).normDet) ^ 2 =
      (gramProjOperator L S.starProjection).toLinearMap.det := by
  let e := Submodule.prodEquivOfIsCompl S Sᗮ S.isCompl_orthogonal
  let L_S : S →ₗ[ℝ] E := L.toLinearMap.comp S.subtype
  let A : S →ₗ[ℝ] S := L_S.adjoint.comp L_S
  have he :
      e.symm.toLinearMap.comp
          ((gramProjOperator L S.starProjection).toLinearMap.comp e.toLinearMap) =
        LinearMap.prodMap A LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    have hx : S.starProjection (x : E) = (x : E) :=
      S.starProjection_eq_self_iff.mpr x.property
    have hy : S.starProjection (y : E) = 0 :=
      S.starProjection_apply_eq_zero_iff.mpr y.property
    have hxy : S.starProjection ((x : E) + y) = x := by
      simp [map_add, hx, hy]
    have hsub : ((x : E) + y) - S.starProjection ((x : E) + y) = y := by
      rw [hxy, add_sub_cancel_left]
    have hproj : S.starProjection (L.adjoint (L (x : E))) = ((A x : S) : E) := by
      have hmem : ((A x : S) : E) ∈ S := (A x).property
      refine S.eq_starProjection_of_mem_of_inner_eq_zero (u := L.adjoint (L (x : E)))
        hmem fun z hz ↦ ?_
      rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
      have hzz :
          ⟪((A x : S) : E), z⟫_ℝ = ⟪L (x : E), L z⟫_ℝ := by
        change ⟪(A x : S), (⟨z, hz⟩ : S)⟫_ℝ = ⟪L_S x, L_S ⟨z, hz⟩⟫_ℝ
        dsimp only [A, LinearMap.comp_apply]
        rw [LinearMap.adjoint_inner_left]
      rw [hzz, sub_self]
    have heval :
        gramProjOperator L S.starProjection ((x : E) + y) = ((A x : S) : E) + y := by
      simp only [gramProjOperator, add_apply,
        sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, hxy, hproj, add_sub_cancel_left]
    change e.symm (gramProjOperator L S.starProjection (e (x, y))) = (A x, y)
    rw [LinearEquiv.symm_apply_eq]
    exact heval
  have hconj :
      (e.symm.toLinearMap.comp
        ((gramProjOperator L S.starProjection).toLinearMap.comp e.toLinearMap)).det =
        (gramProjOperator L S.starProjection).toLinearMap.det :=
    LinearMap.det_conj (gramProjOperator L S.starProjection).toLinearMap e.symm
  rw [← hconj, he, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  exact L_S.normDet_sq

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_normDet_comp_subtype :
    Continuous (fun p : (E →L[ℝ] E) × Grassmannian n E ↦
      ((p.1.toLinearMap.comp p.2.toSubmodule.subtype).normDet)) := by
  let b := Module.Free.chooseBasis ℝ E
  let toMat : (E →L[ℝ] E) →ₗ[ℝ] Matrix (Module.Free.ChooseBasisIndex ℝ E)
      (Module.Free.ChooseBasisIndex ℝ E) ℝ :=
    { toFun := fun T ↦ LinearMap.toMatrix b b T.toLinearMap
      map_add' := fun T S ↦ by
        simp [ContinuousLinearMap.toLinearMap_add, map_add]
      map_smul' := fun c T ↦ by
        simp [ContinuousLinearMap.toLinearMap_smul, map_smul] }
  have hdetCont : Continuous (fun T : E →L[ℝ] E ↦ T.toLinearMap.det) := by
    have heq : (fun T : E →L[ℝ] E ↦ T.toLinearMap.det) =
        fun T ↦ (toMat T).det := by
      funext T
      exact (LinearMap.det_toMatrix b T.toLinearMap).symm
    rw [heq]
    exact Continuous.matrix_det toMat.continuous_of_finiteDimensional
  have hsqrt :
      (fun p : (E →L[ℝ] E) × Grassmannian n E ↦
        ((p.1.toLinearMap.comp p.2.toSubmodule.subtype).normDet)) =
        fun p ↦ Real.sqrt (gramProjOperator p.1 p.2.starProjection).toLinearMap.det := by
    funext p
    change (p.1.toLinearMap.comp p.2.toSubmodule.subtype).normDet =
      Real.sqrt (gramProjOperator p.1 p.2.toSubmodule.starProjection).toLinearMap.det
    rw [← normDet_comp_subtype_sq_eq_det p.1 p.2.toSubmodule]
    exact (Real.sqrt_sq (p.1.toLinearMap.comp p.2.toSubmodule.subtype).normDet_nonneg).symm
  rw [hsqrt]
  exact Real.continuous_sqrt.comp (hdetCont.comp continuous_gramProjOperator)

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_tangentialJacobian {f : E → E} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : E × Grassmannian n E ↦ tangentialJacobian f p) := by
  have hmap : Continuous (fun p : E × Grassmannian n E ↦
      (fderiv ℝ f p.1, p.2)) :=
    (hf.continuous_fderiv (by norm_num)).comp continuous_fst |>.prodMk continuous_snd
  exact continuous_normDet_comp_subtype.comp hmap

def tangentialDerivative (f : E → E) (x : E) (S : Grassmannian n E) :
    S.toSubmodule →ₗ[ℝ] E :=
  (fderiv ℝ f x).toLinearMap.domRestrict S.toSubmodule

omit [MeasurableSpace E] [BorelSpace E] in
theorem tangentialJacobian_eq_normDet (f : E → E) (x : E) (S : Grassmannian n E) :
    tangentialJacobian f (x, S) = (tangentialDerivative f x S).normDet := rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem tangentialJacobian_nonneg (f : E → E) (p : E × Grassmannian n E) :
    0 ≤ tangentialJacobian f p :=
  LinearMap.normDet_nonneg _

omit [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem tangentialJacobian_id (x : E) (S : Grassmannian n E) :
    tangentialJacobian (fun y : E ↦ y) (x, S) = 1 := by
  simp [tangentialJacobian]

def tangentialJacobianENNReal (f : E → E) (p : E × Grassmannian n E) : ℝ≥0∞ :=
  ENNReal.ofReal (tangentialJacobian f p)

def pushforwardMeasure (V : Varifold n U) (f : E → E) :
    Measure (E × Grassmannian n E) :=
  Measure.map (imageMap f)
    (V.toMeasure.withDensity fun z ↦ tangentialJacobianENNReal f z)

theorem pushforwardMeasure_apply (V : Varifold n U) (f : E → E)
    (hF : Measurable (imageMap (n := n) f))
    {A : Set (E × Grassmannian n E)} (hA : MeasurableSet A) :
    V.pushforwardMeasure f A =
      ∫⁻ z in imageMap (n := n) f ⁻¹' A,
        tangentialJacobianENNReal f z ∂V.toMeasure := by
  rw [pushforwardMeasure, Measure.map_apply hF hA,
    withDensity_apply _ (hA.preimage hF)]

theorem pushforwardMeasure_univ (V : Varifold n U) (f : E → E)
    (hF : Measurable (imageMap (n := n) f)) :
    V.pushforwardMeasure f univ =
      ∫⁻ z, tangentialJacobianENNReal f z ∂V.toMeasure := by
  rw [V.pushforwardMeasure_apply f hF MeasurableSet.univ, preimage_univ,
    setLIntegral_univ]

@[simp] theorem pushforwardMeasure_id (V : Varifold n U) :
    V.pushforwardMeasure (fun y : E ↦ y) = V.toMeasure := by
  rw [pushforwardMeasure]
  have hdens : (fun z : E × Grassmannian n E ↦
      tangentialJacobianENNReal (fun y : E ↦ y) z) = 1 := by
    funext z
    obtain ⟨x, S⟩ := z
    simp [tangentialJacobianENNReal, tangentialJacobian_id]
  have himg : imageMap (n := n) (fun y : E ↦ y) = id := by
    funext p
    obtain ⟨x, S⟩ := p
    simp [imageMap, pushforwardPlane]
  rw [hdens, withDensity_one, himg, Measure.map_id]

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuousOn_tangentialJacobian {f : E → E} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (fun p : E × Grassmannian n E ↦ tangentialJacobian f p)
      (U ×ˢ (univ : Set (Grassmannian n E))) := by
  have hD : ContinuousOn (fun x : E × Grassmannian n E ↦ fderiv ℝ f x.1)
      (U ×ˢ (univ : Set (Grassmannian n E))) :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).comp continuous_fst.continuousOn
      (fun x hx ↦ hx.1)
  have hpair : ContinuousOn (fun x : E × Grassmannian n E ↦ (fderiv ℝ f x.1, x.2))
      (U ×ˢ (univ : Set (Grassmannian n E))) :=
    hD.prodMk continuous_snd.continuousOn
  simpa only [tangentialJacobian, Function.comp_def] using
    ContinuousOn.comp continuous_normDet_comp_subtype.continuousOn hpair
      (by intro x hx; exact mem_univ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem grassmannian_ext {S T : Grassmannian n E} (h : S.toSubmodule = T.toSubmodule) :
    S = T := by
  obtain ⟨S, hS⟩ := S
  obtain ⟨T, hT⟩ := T
  simp only at h
  subst h
  rfl

theorem aemeasurable_imageMap_of_contDiffOn (V : Varifold n U)
    {f : E → E} (hf : ContDiffOn ℝ 1 f U) :
    AEMeasurable (imageMap (n := n) f) V.toMeasure := by
  classical
  let g : E → E := U.piecewise f id
  have hg : Measurable g := by
    apply ContinuousOn.measurable_piecewise
    · exact hf.continuousOn
    · exact continuous_id.continuousOn
    · exact V.isOpen_domain.measurableSet
  have hmeas : Measurable (imageMap (n := n) g) := measurable_imageMap hg
  refine hmeas.aemeasurable.congr ?_
  filter_upwards [V.ae_mem_domain] with z hz
  have hgz : g =ᶠ[𝓝 z.1] f := by
    filter_upwards [V.isOpen_domain.mem_nhds hz.1] with y hy
    simp [g, hy]
  have hfderiv : fderiv ℝ g z.1 = fderiv ℝ f z.1 := hgz.fderiv_eq
  have hval : g z.1 = f z.1 := hgz.self_of_nhds
  have hplane : pushforwardPlane (n := n) g z = pushforwardPlane f z := by
    by_cases h : Module.finrank ℝ (Submodule.map (fderiv ℝ f z.1).toLinearMap
        z.2.toSubmodule) = n
    · have hg : Module.finrank ℝ (Submodule.map (fderiv ℝ g z.1).toLinearMap
          z.2.toSubmodule) = n := by rwa [hfderiv]
      simp only [pushforwardPlane, h, hg, ↓reduceDIte]
      exact grassmannian_ext (by simp only [hfderiv])
    · have hg : ¬ Module.finrank ℝ (Submodule.map (fderiv ℝ g z.1).toLinearMap
          z.2.toSubmodule) = n := by rwa [hfderiv]
      simp only [pushforwardPlane, h, hg, ↓reduceDIte]
  simp only [imageMap, hval]
  rw [hplane]

theorem aestronglyMeasurable_tangentialJacobian (V : Varifold n U)
    {f : E → E} (hf : ContDiffOn ℝ 1 f U) :
    AEStronglyMeasurable
      (fun z : E × Grassmannian n E ↦ tangentialJacobian f z) V.toMeasure := by
  have h := aemeasurable_restrict_of_measurable_subtype
    (f := fun z : E × Grassmannian n E ↦ tangentialJacobian f z)
    (V.isOpen_domain.measurableSet.prod MeasurableSet.univ)
    (continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_tangentialJacobian V.isOpen_domain hf)).measurable
    (μ := V.toMeasure)
  rw [Measure.restrict_eq_self_of_ae_mem V.ae_mem_domain] at h
  exact h.aestronglyMeasurable

theorem pushforwardMeasure_apply_of_contDiffOn (V : Varifold n U)
    {f : E → E} (hf : ContDiffOn ℝ 1 f U)
    {A : Set (E × Grassmannian n E)} (hA : MeasurableSet A) :
    V.pushforwardMeasure f A =
      ∫⁻ z in imageMap (n := n) f ⁻¹' A,
        tangentialJacobianENNReal f z ∂V.toMeasure := by
  have hF : AEMeasurable (imageMap (n := n) f) V.toMeasure :=
    V.aemeasurable_imageMap_of_contDiffOn hf
  rw [pushforwardMeasure, Measure.map_apply_of_aemeasurable
    (hF.mono_ac (withDensity_absolutelyContinuous _ _)) hA]
  exact withDensity_apply₀ _ (hF.nullMeasurable hA)

theorem exists_compact_preimage_on_support (V : Varifold n U)
    {f : E → E} (hfW : MapsTo f U W)
    (hproper : IsProperMap
      (fun x : ↥(V.weight.support ∩ U) ↦ (⟨f x, hfW x.2.2⟩ : W)))
    (K : Set E) (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ L : Set E, IsCompact L ∧ L ⊆ U ∧
      V.weight.support ∩ U ∩ f ⁻¹' K ⊆ L := by
  let g : ↥(V.weight.support ∩ U) → W := fun x ↦ ⟨f x, hfW x.2.2⟩
  have hK' : IsCompact ((Subtype.val : W → E) ⁻¹' K) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKW)
  let C := g ⁻¹' (Subtype.val ⁻¹' K)
  have hC : IsCompact C := hproper.isCompact_preimage hK'
  refine ⟨Subtype.val '' C, hC.image continuous_subtype_val, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.2.2
  · intro x hx
    exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩

theorem pushforwardMeasure_finite_on_compact (V : Varifold n U)
    {f : E → E} (hf : ContDiffOn ℝ 1 f U)
    (hfW : MapsTo f U W)
    (hproper : IsProperMap
      (fun x : ↥(V.weight.support ∩ U) ↦ (⟨f x, hfW x.2.2⟩ : W)))
    (K : Set E) (hK : IsCompact K) (hKW : K ⊆ W) :
    V.pushforwardMeasure f (K ×ˢ (univ : Set (Grassmannian n E))) ≠ ∞ := by
  obtain ⟨L, hL, hLU, hpre⟩ := V.exists_compact_preimage_on_support hfW hproper K hK hKW
  have hsupp : ∀ᵐ z ∂V.toMeasure, z.1 ∈ V.weight.support :=
    ae_of_ae_map measurable_fst.aemeasurable V.weight.support_mem_ae
  have hsubset : imageMap f ⁻¹' (K ×ˢ (univ : Set (Grassmannian n E))) ≤ᵐ[V.toMeasure]
      L ×ˢ (univ : Set (Grassmannian n E)) := by
    filter_upwards [hsupp, V.ae_mem_domain] with z hz hU hKz
    exact ⟨hpre ⟨⟨hz, hU.1⟩, hKz.1⟩, mem_univ _⟩
  have hJcont : ContinuousOn (fun z : E × Grassmannian n E ↦ tangentialJacobian f z)
      (L ×ˢ (univ : Set (Grassmannian n E))) :=
    (continuousOn_tangentialJacobian V.isOpen_domain hf).mono
      (prod_mono hLU (subset_refl _))
  obtain ⟨C, hC⟩ := (hL.prod (isCompact_univ : IsCompact (univ : Set (Grassmannian n E))))
    |>.exists_bound_of_continuousOn hJcont
  have hJint : IntegrableOn
      (fun z : E × Grassmannian n E ↦ tangentialJacobian f z)
      (L ×ˢ univ) V.toMeasure := by
    apply V.toMeasure.integrableOn_of_bounded (M := C) (V.finite_on_compact L hL hLU)
      (V.aestronglyMeasurable_tangentialJacobian hf)
    filter_upwards [ae_restrict_mem (hL.measurableSet.prod MeasurableSet.univ)] with z hz
    exact hC z hz
  rw [V.pushforwardMeasure_apply_of_contDiffOn hf (hK.measurableSet.prod MeasurableSet.univ)]
  apply ne_top_of_le_ne_top ?_ (lintegral_mono_set' hsubset)
  exact (lintegral_ofReal_ne_top_iff_integrable hJint.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ tangentialJacobian_nonneg f z)).mpr hJint

def pushforward (V : Varifold n U) (hW : IsOpen W)
    {f : E → E} (hf : ContDiffOn ℝ 1 f U)
    (hfW : MapsTo f U W)
    (hproper : IsProperMap
      (fun x : ↥(V.weight.support ∩ U) ↦ (⟨f x, hfW x.2.2⟩ : W))) : Varifold n W where
  isOpen_domain := hW
  toMeasure := V.pushforwardMeasure f
  supported := by
    rw [pushforwardMeasure, Measure.map_apply_of_aemeasurable
      ((V.aemeasurable_imageMap_of_contDiffOn hf).mono_ac (withDensity_absolutelyContinuous _ _))
      (hW.measurableSet.compl.prod MeasurableSet.univ)]
    apply (withDensity_absolutelyContinuous _ _)
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [V.ae_mem_domain] with z hz
    intro hnot
    exact hnot.1 (hfW hz.1)
  finite_on_compact K hK hKW := V.pushforwardMeasure_finite_on_compact hf hfW hproper K hK hKW

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
