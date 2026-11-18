/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.General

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

def rescalePointMap (x : E) (t : ℝ) : E × Grassmannian n E → E × Grassmannian n E :=
  fun z ↦ (t⁻¹ • (z.1 - x), z.2)

def translatePointMap (x : E) : E × Grassmannian n E → E × Grassmannian n E :=
  fun z ↦ (z.1 + x, z.2)

private theorem measurable_rescalePointMap (x : E) (t : ℝ) :
    Measurable (rescalePointMap (n := n) x t) :=
  ((measurable_fst.sub measurable_const).const_smul t⁻¹).prodMk measurable_snd

private theorem measurable_translatePointMap (x : E) :
    Measurable (translatePointMap (n := n) x) :=
  (measurable_fst.add measurable_const).prodMk measurable_snd

private theorem map_rescalePointMap_apply (V : Varifold n U) (x : E) (t : ℝ)
    {A : Set (E × Grassmannian n E)} (hA : MeasurableSet A) :
    (V.toMeasure.map (rescalePointMap (n := n) x t)) A =
      V.toMeasure (rescalePointMap (n := n) x t ⁻¹' A) :=
  Measure.map_apply (measurable_rescalePointMap x t) hA

private theorem map_translatePointMap_apply (V : Varifold n U) (x : E)
    {A : Set (E × Grassmannian n E)} (hA : MeasurableSet A) :
    (V.toMeasure.map (translatePointMap (n := n) x)) A =
      V.toMeasure (translatePointMap (n := n) x ⁻¹' A) :=
  Measure.map_apply (measurable_translatePointMap x) hA

def rescaledMeasure (V : Varifold n U) (x : E) (t : ℝ) (_ht : 0 < t) :
    Measure (E × Grassmannian n E) :=
  ENNReal.ofReal (t⁻¹ ^ n) • V.toMeasure.map (rescalePointMap (n := n) x t)

theorem rescaledMeasure_absolutelyContinuous (V : Varifold n U) (x : E) {t : ℝ} (ht : 0 < t) :
    V.rescaledMeasure x t ht ≪ V.toMeasure.map (rescalePointMap (n := n) x t) := by
  rw [rescaledMeasure]
  exact Measure.smul_absolutelyContinuous

def rescaleHomeomorph (x : E) (t : ℝ) (ht : 0 < t) : E ≃ₜ E :=
  (Homeomorph.addRight (-x)).trans
    (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht.ne'))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem rescaleHomeomorph_apply (x : E) {t : ℝ} (ht : 0 < t) (y : E) :
    rescaleHomeomorph x t ht y = t⁻¹ • (y - x) := by
  simp [rescaleHomeomorph, sub_eq_add_neg]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem injective_rescaleHomeomorph (x : E) {t : ℝ} (ht : 0 < t) :
    Function.Injective (rescaleHomeomorph x t ht) :=
  (rescaleHomeomorph x t ht).injective

def translateHomeomorph (x : E) : E ≃ₜ E := Homeomorph.addRight x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem translateHomeomorph_apply (x y : E) : translateHomeomorph x y = y + x := by
  simp [translateHomeomorph]

def rescale (V : Varifold n U) (x : E) (t : ℝ) (ht : 0 < t) :
    Varifold n ((fun y ↦ t⁻¹ • (y - x)) '' U) where
  isOpen_domain := by
    have h := (rescaleHomeomorph x t ht).isOpenMap U V.isOpen_domain
    simpa only [rescaleHomeomorph_apply x ht] using h
  toMeasure := rescaledMeasure V x t ht
  supported := by
    have hUopen : IsOpen ((fun y ↦ t⁻¹ • (y - x)) '' U) := by
      have h := (rescaleHomeomorph x t ht).isOpenMap U V.isOpen_domain
      simpa only [rescaleHomeomorph_apply x ht] using h
    have hA : MeasurableSet (((fun y ↦ t⁻¹ • (y - x)) '' U)ᶜ ×ˢ
        (univ : Set (Grassmannian n E))) :=
      hUopen.measurableSet.compl.prod MeasurableSet.univ
    rw [rescaledMeasure, Measure.smul_apply, smul_eq_mul,
      map_rescalePointMap_apply V x t (A := ((fun y ↦ t⁻¹ • (y - x)) '' U)ᶜ ×ˢ
        (univ : Set (Grassmannian n E))) hA]
    have hpre : rescalePointMap (n := n) x t ⁻¹'
        (((fun y ↦ t⁻¹ • (y - x)) '' U)ᶜ ×ˢ (univ : Set (Grassmannian n E))) =
        Uᶜ ×ˢ (univ : Set (Grassmannian n E)) := by
      ext z
      simp only [rescalePointMap, mem_preimage, mem_prod, mem_compl_iff,
        mem_image, mem_univ, and_true]
      constructor
      · intro hz
        exact fun hzU ↦ hz ⟨z.1, hzU, rfl⟩
      · intro hzU hmem
        obtain ⟨y, hyU, hyz⟩ := hmem
        exact hzU (by
          have hEq : (rescaleHomeomorph x t ht) z.1 = (rescaleHomeomorph x t ht) y := by
            simpa only [rescaleHomeomorph_apply x ht] using hyz.symm
          rw [injective_rescaleHomeomorph x ht hEq]
          exact hyU)
    rw [hpre, V.supported, mul_zero]
  finite_on_compact := by
    intro K hK hKU
    have hA : MeasurableSet (K ×ˢ (univ : Set (Grassmannian n E))) :=
      hK.measurableSet.prod MeasurableSet.univ
    rw [rescaledMeasure, Measure.smul_apply, smul_eq_mul,
      map_rescalePointMap_apply V x t (A := K ×ˢ (univ : Set (Grassmannian n E))) hA]
    have hpre : rescalePointMap (n := n) x t ⁻¹'
        (K ×ˢ (univ : Set (Grassmannian n E))) =
        ((rescaleHomeomorph x t ht) ⁻¹' K) ×ˢ univ := by
      ext z
      simp only [rescalePointMap, mem_preimage, mem_prod, mem_univ, and_true]
      rw [rescaleHomeomorph_apply x ht]
    rw [hpre]
    have hcomp : IsCompact ((rescaleHomeomorph x t ht) ⁻¹' K) :=
      ((rescaleHomeomorph x t ht).isCompact_preimage).mpr hK
    have hsub : (rescaleHomeomorph x t ht) ⁻¹' K ⊆ U := by
      intro y hy
      by_contra hyU
      rcases hKU hy with ⟨z, hzU, hzy⟩
      exact hyU (by
        have hEq : (rescaleHomeomorph x t ht) z = (rescaleHomeomorph x t ht) y := by
          simpa only [rescaleHomeomorph_apply x ht] using hzy
        simpa [injective_rescaleHomeomorph x ht hEq] using hzU)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (V.finite_on_compact _ hcomp hsub)

def translate (V : Varifold n U) (x : E) : Varifold n ((fun y ↦ y + x) '' U) where
  isOpen_domain := by
    have h := (translateHomeomorph x).isOpenMap U V.isOpen_domain
    simpa only [translateHomeomorph_apply] using h
  toMeasure := V.toMeasure.map (translatePointMap (n := n) x)
  supported := by
    have hUopen : IsOpen ((fun y ↦ y + x) '' U) := by
      have h := (translateHomeomorph x).isOpenMap U V.isOpen_domain
      simpa only [translateHomeomorph_apply] using h
    have hA : MeasurableSet (((fun y ↦ y + x) '' U)ᶜ ×ˢ
        (univ : Set (Grassmannian n E))) :=
      hUopen.measurableSet.compl.prod MeasurableSet.univ
    rw [map_translatePointMap_apply V x (A := ((fun y ↦ y + x) '' U)ᶜ ×ˢ
      (univ : Set (Grassmannian n E))) hA]
    have hpre : translatePointMap (n := n) x ⁻¹'
        (((fun y ↦ y + x) '' U)ᶜ ×ˢ (univ : Set (Grassmannian n E))) =
        Uᶜ ×ˢ (univ : Set (Grassmannian n E)) := by
      ext z
      simp only [translatePointMap, mem_preimage, mem_prod, mem_compl_iff,
        mem_image, mem_univ, and_true]
      constructor
      · intro hz
        exact fun hzU ↦ hz ⟨z.1, hzU, rfl⟩
      · intro hzU hmem
        obtain ⟨y, hyU, hyz⟩ := hmem
        exact hzU (by
          have hEq : (translateHomeomorph x) z.1 = (translateHomeomorph x) y := by
            simpa only [translateHomeomorph_apply] using hyz.symm
          rw [(translateHomeomorph x).injective hEq]
          exact hyU)
    rw [hpre, V.supported]
  finite_on_compact := by
    intro K hK hKU
    have hA : MeasurableSet (K ×ˢ (univ : Set (Grassmannian n E))) :=
      hK.measurableSet.prod MeasurableSet.univ
    rw [map_translatePointMap_apply V x (A := K ×ˢ (univ : Set (Grassmannian n E))) hA]
    have hpre : translatePointMap (n := n) x ⁻¹'
        (K ×ˢ (univ : Set (Grassmannian n E))) =
        ((translateHomeomorph x) ⁻¹' K) ×ˢ univ := by
      ext z
      simp only [translatePointMap, mem_preimage, mem_prod, mem_univ, and_true]
      rfl
    rw [hpre]
    exact V.finite_on_compact _ (((translateHomeomorph x).isCompact_preimage).mpr hK)
      (by
        intro y hy
        by_contra hyU
        rcases hKU hy with ⟨z, hzU, hzy⟩
        exact hyU (by
          have hEq : (translateHomeomorph x) z = (translateHomeomorph x) y := by
            simpa only [translateHomeomorph_apply] using hzy
          simpa [(translateHomeomorph x).injective hEq] using hzU))

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
