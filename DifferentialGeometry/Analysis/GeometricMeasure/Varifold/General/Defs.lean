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
    [FiniteDimensional ℝ E] [MeasurableSpace E] (U : Set E) where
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

def weight (V : Varifold n U) : Measure E :=
  V.toMeasure.map Prod.fst

def massOn (V : Varifold n U) (A : Set E) : ℝ≥0∞ :=
  V.weight A

omit [BorelSpace E] in
theorem weight_apply (V : Varifold n U) {A : Set E} (hA : MeasurableSet A) :
    V.weight A = V.toMeasure (A ×ˢ (Set.univ : Set (Grassmannian n E))) := by
  rw [weight, MeasureTheory.Measure.map_apply measurable_fst hA]
  congr 1
  ext z
  simp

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

def tangentialDerivative (f : E → E) (x : E) (S : Grassmannian n E) :
    S.toSubmodule →ₗ[ℝ] E :=
  (fderiv ℝ f x).toLinearMap.domRestrict S.toSubmodule

def tangentialJacobianENNReal (f : E → E) (p : E × Grassmannian n E) : ℝ≥0∞ :=
  ENNReal.ofReal (tangentialJacobian f p)

def pushforwardMeasure (V : Varifold n U) (f : E → E) :
    Measure (E × Grassmannian n E) :=
  Measure.map (imageMap f)
    (V.toMeasure.withDensity fun z ↦ tangentialJacobianENNReal f z)

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
