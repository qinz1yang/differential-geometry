/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.General
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section

open Filter Function MeasureTheory Module Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Varifold

variable {U : Set E}

def tangentialDivergence (X : E → E) (x : E) (S : Grassmannian n E) : ℝ :=
  LinearMap.trace ℝ E ((fderiv ℝ X x).toLinearMap.comp S.starProjection.toLinearMap)

omit [MeasurableSpace E] [BorelSpace E] in
theorem tangentialDivergence_eq_sum_inner (X : E → E) (x : E) (S : Grassmannian n E)
    (b : OrthonormalBasis (Fin n) ℝ S.toSubmodule) :
    tangentialDivergence X x S =
      ∑ i, inner ℝ (b i : E) ((fderiv ℝ X x) (b i : E)) := by
  let D : E →ₗ[ℝ] E := (fderiv ℝ X x).toLinearMap
  let P : E →ₗ[ℝ] E := S.starProjection.toLinearMap
  let q : E →ₗ[ℝ] S.toSubmodule := S.toSubmodule.orthogonalProjectionOnto
  let i : S.toSubmodule →ₗ[ℝ] E := S.toSubmodule.subtype
  have hP : P = i.comp q := rfl
  calc
    tangentialDivergence X x S = LinearMap.trace ℝ E (D.comp P) := rfl
    _ = LinearMap.trace ℝ E (P.comp D) := (LinearMap.trace_comp_comm' D P).symm
    _ = LinearMap.trace ℝ E ((i.comp q).comp D) := by rw [hP]
    _ = LinearMap.trace ℝ E (i.comp (q.comp D)) := by rw [LinearMap.comp_assoc]
    _ = LinearMap.trace ℝ S.toSubmodule ((q.comp D).comp i) :=
      (LinearMap.trace_comp_comm' i (q.comp D)).symm
    _ = ∑ j, inner ℝ (b j) ((q.comp (D.comp i)) (b j)) :=
      LinearMap.trace_eq_sum_inner ((q.comp D).comp i) b
    _ = ∑ j, inner ℝ (b j : E) (D (b j : E)) := by
      apply Finset.sum_congr rfl
      intro j _
      change inner ℝ (b j : E) (S.toSubmodule.starProjection (D (b j : E))) = _
      rw [← Submodule.inner_starProjection_left_eq_right (K := S.toSubmodule)]
      simp
    _ = ∑ j, inner ℝ (b j : E) ((fderiv ℝ X x) (b j : E)) := rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem tangentialDivergence_add {X Y : E → E}
    {x : E} (S : Grassmannian n E)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    tangentialDivergence (X + Y) x S =
      tangentialDivergence X x S + tangentialDivergence Y x S := by
  rw [tangentialDivergence, tangentialDivergence, tangentialDivergence, fderiv_add hX hY]
  simp only [ContinuousLinearMap.toLinearMap_add, LinearMap.add_comp, map_add]

omit [MeasurableSpace E] [BorelSpace E] in
theorem tangentialDivergence_const_smul (c : ℝ)
    {X : E → E} {x : E} (S : Grassmannian n E) (hX : DifferentiableAt ℝ X x) :
    tangentialDivergence (c • X) x S = c * tangentialDivergence X x S := by
  rw [tangentialDivergence, tangentialDivergence, fderiv_const_smul hX c]
  simp only [ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_comp, map_smul, smul_eq_mul]

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_tangentialDivergence {X : E → E} (hX : ContDiff ℝ 1 X) :
    Continuous (fun z : E × Grassmannian n E ↦
      tangentialDivergence X z.1 z.2) := by
  let b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E :=
    stdOrthonormalBasis ℝ E
  have htrace : Continuous (fun A : E →L[ℝ] E ↦ LinearMap.trace ℝ E A.toLinearMap) := by
    have heq : (fun A : E →L[ℝ] E ↦ LinearMap.trace ℝ E A.toLinearMap) =
        fun A => ∑ i, inner ℝ (b i) (A (b i)) := by
      funext A
      exact LinearMap.trace_eq_sum_inner A.toLinearMap b
    rw [heq]
    fun_prop
  have hD : Continuous (fun z : E × Grassmannian n E ↦ fderiv ℝ X z.1) :=
    (hX.continuous_fderiv (by norm_num)).comp continuous_fst
  have hP : Continuous (fun z : E × Grassmannian n E ↦ z.2.starProjection) :=
    Grassmannian.continuous_starProjection.comp continuous_snd
  have hcomp : Continuous (fun z : E × Grassmannian n E ↦
      (fderiv ℝ X z.1).comp z.2.starProjection) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp₂ hD hP
  exact htrace.comp hcomp

omit [MeasurableSpace E] [BorelSpace E] in
theorem support_tangentialDivergence_subset (X : E → E) :
    support (fun z : E × Grassmannian n E ↦
      tangentialDivergence X z.1 z.2) ⊆
      tsupport X ×ˢ (Set.univ : Set (Grassmannian n E)) := by
  intro z hz
  refine ⟨?_, Set.mem_univ _⟩
  contrapose! hz
  rw [Function.mem_support]
  simp only [tangentialDivergence, fderiv_of_notMem_tsupport ℝ hz,
    ContinuousLinearMap.toLinearMap_zero, LinearMap.zero_comp, map_zero]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_tangentialDivergence (X : E → E)
    (hX : HasCompactSupport X) :
    HasCompactSupport (fun z : E × Grassmannian n E ↦
      tangentialDivergence X z.1 z.2) := by
  apply (hX.prod isCompact_univ).of_isClosed_subset (isClosed_tsupport _)
  exact closure_minimal (support_tangentialDivergence_subset X)
    ((isClosed_tsupport X).prod isClosed_univ)

theorem integrable_tangentialDivergence (V : Varifold n U)
    (X : E → E) (hX_c1 : ContDiff ℝ 1 X)
    (hXcompact : HasCompactSupport X) (hXU : tsupport X ⊆ U) :
    Integrable (fun z : E × Grassmannian n E ↦
      tangentialDivergence X z.1 z.2) V.toMeasure := by
  let F := fun z : E × Grassmannian n E ↦ tangentialDivergence X z.1 z.2
  have hFcont : Continuous F := continuous_tangentialDivergence hX_c1
  have hFcompact : HasCompactSupport F := hasCompactSupport_tangentialDivergence X hXcompact
  obtain ⟨C, hC⟩ := hFcompact.exists_bound_of_continuous hFcont
  have hfinite : V.toMeasure
      (tsupport X ×ˢ (Set.univ : Set (Grassmannian n E))) ≠ ∞ :=
    V.finite_on_compact (tsupport X) hXcompact hXU
  have hOn : IntegrableOn F
      (tsupport X ×ˢ (Set.univ : Set (Grassmannian n E))) V.toMeasure :=
    V.toMeasure.integrableOn_of_bounded hfinite hFcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ hC z)
  exact (integrableOn_iff_integrable_of_support_subset
    (support_tangentialDivergence_subset X)).mp hOn

def firstVariation (V : Varifold n U) (X : E → E) : ℝ :=
  ∫ z : E × Grassmannian n E, tangentialDivergence X z.1 z.2 ∂V.toMeasure

theorem firstVariation_add (V : Varifold n U)
    {X Y : E → E}
    (hX : ContDiff ℝ 1 X) (hY : ContDiff ℝ 1 Y)
    (hXcompact : HasCompactSupport X) (hYcompact : HasCompactSupport Y)
    (hXU : tsupport X ⊆ U) (hYU : tsupport Y ⊆ U) :
    V.firstVariation (X + Y) = V.firstVariation X + V.firstVariation Y := by
  have hXint := V.integrable_tangentialDivergence X hX hXcompact hXU
  have hYint := V.integrable_tangentialDivergence Y hY hYcompact hYU
  rw [firstVariation, firstVariation, firstVariation, ← integral_add hXint hYint]
  apply integral_congr_ae
  filter_upwards with z
  exact tangentialDivergence_add z.2 hX.differentiable_one.differentiableAt
    hY.differentiable_one.differentiableAt

theorem firstVariation_const_smul (V : Varifold n U) (c : ℝ)
    {X : E → E} (hX : ContDiff ℝ 1 X)
    (_hXcompact : HasCompactSupport X) :
    V.firstVariation (c • X) = c * V.firstVariation X := by
  rw [firstVariation, firstVariation, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  exact tangentialDivergence_const_smul c z.2 hX.differentiable_one.differentiableAt

structure TestVectorField (U : Set E) where
  toFun : E → E
  contDiff : ContDiff ℝ 1 toFun
  compactSupport : HasCompactSupport toFun
  support_subset : tsupport toFun ⊆ U

instance : CoeFun (TestVectorField (E := E) U) (fun _ ↦ E → E) :=
  ⟨TestVectorField.toFun⟩

def TestVectorField.unitSupportedIn (X : TestVectorField (E := E) U)
    (W : Set E) : Prop :=
  tsupport X.toFun ⊆ W ∧ ∀ x, ‖X x‖ ≤ 1

def firstVariationNormOn (V : Varifold n U) (W : Set E) : ℝ≥0∞ := by
  classical
  exact ⨆ X : TestVectorField (E := E) U,
    if X.unitSupportedIn W then ENNReal.ofReal |V.firstVariation X| else 0

def hasLocallyBoundedFirstVariation (V : Varifold n U) : Prop :=
  ∀ W : Set E, IsOpen W →
    (IsCompact (closure W) ∧ closure W ⊆ U) →
      V.firstVariationNormOn W ≠ ∞

def isFirstVariationMeasure (V : Varifold n U) (mu : Measure E) : Prop :=
  IsLocallyFiniteMeasure (mu.comap (Subtype.val : U → E)) ∧
    mu Uᶜ = 0 ∧
    ∀ W : Set E, IsOpen W →
      (IsCompact (closure W) ∧ closure W ⊆ U) →
        mu W = V.firstVariationNormOn W

def isFirstVariationPolarRepresentation (V : Varifold n U)
    (mu : Measure E) (nu : E → E) : Prop :=
  AEStronglyMeasurable nu mu ∧
    (∀ᵐ x ∂mu, ‖nu x‖ = 1) ∧
    ∀ X : TestVectorField (E := E) U,
      Integrable (fun x ↦ inner ℝ (nu x) (X x)) mu ∧
      V.firstVariation X = -(∫ x, inner ℝ (nu x) (X x) ∂mu)

def isStationary (V : Varifold n U) : Prop :=
  ∀ X : TestVectorField (E := E) U, V.firstVariation X = 0

def hasMeanCurvature (V : Varifold n U) (H : E → E) : Prop :=
  LocallyIntegrableOn H U V.weight ∧
    ∀ X : TestVectorField (E := E) U,
      V.firstVariation X = -∫ x, inner ℝ (X x) (H x) ∂V.weight

theorem isStationary_iff (V : Varifold n U) : V.isStationary ↔
    ∀ X : E → E,
      ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ U →
        V.firstVariation X = 0 := by
  constructor
  · intro h X hC1 hcompact hsupp
    exact h ⟨X, hC1, hcompact, hsupp⟩
  · intro h X
    exact h X X.contDiff X.compactSupport X.support_subset

theorem isStationary.firstVariationNormOn_eq_zero {V : Varifold n U}
    (hV : V.isStationary) (W : Set E) :
    V.firstVariationNormOn W = 0 := by
  classical
  unfold firstVariationNormOn
  apply le_antisymm
  · refine iSup_le fun X ↦ ?_
    by_cases hX : X.unitSupportedIn W
    · rw [ite_eq_left hX, hV X]
      simp
    · rw [ite_eq_right hX]
  · exact bot_le

theorem isStationary.hasLocallyBoundedFirstVariation {V : Varifold n U}
    (hV : V.isStationary) : V.hasLocallyBoundedFirstVariation := by
  intro W _ _
  rw [hV.firstVariationNormOn_eq_zero W]
  exact ENNReal.zero_ne_top

omit [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem tangentialDivergence_zero (x : E) (S : Grassmannian n E) :
    tangentialDivergence (fun _ : E ↦ 0) x S = 0 := by
  simp [tangentialDivergence]

@[simp] theorem firstVariation_zero (V : Varifold n U) :
    V.firstVariation (fun _ : E ↦ 0) = 0 := by
  simp [firstVariation]

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
