module

public import DifferentialGeometry.Geometry.Bundle.Section
public import DifferentialGeometry.Analysis.Calculus.CompactSupportSection
public import DifferentialGeometry.Geometry.Connection.Realization.SmoothSections

@[expose] public section

noncomputable section

open Bundle Filter Set
open DifferentialGeometry.Geometry.Connection.Realization
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry

namespace Geometry.Bundle.Hom.ContMDiffSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

def compactlySupportedSections : Submodule ℝ Cₛ^∞⟮I; F, V⟯ where
  carrier := {s | IsCompact (closure {x : M | s x ≠ 0})}
  zero_mem' := by
    simp
  add_mem' := by
    intro s t hs ht
    have hsub : {x : M | (s + t) x ≠ 0} ⊆ {x : M | s x ≠ 0} ∪ {x : M | t x ≠ 0} := by
      intro x hx
      by_cases hs : s x = 0
      · by_cases ht : t x = 0
        · exfalso
          apply hx
          rw [ContMDiffSection.coe_add, Pi.add_apply, hs, ht, add_zero]
        · exact Or.inr ht
      · exact Or.inl hs
    have hclosure : closure {x : M | (s + t) x ≠ 0} ⊆
        closure ({x : M | s x ≠ 0} ∪ {x : M | t x ≠ 0}) := closure_mono hsub
    rw [closure_union] at hclosure
    exact IsCompact.of_isClosed_subset (hs.union ht) isClosed_closure hclosure
  smul_mem' := by
    intro c s hs
    have hsub : {x : M | (c • s) x ≠ 0} ⊆ {x : M | s x ≠ 0} := by
      intro x hx h0
      apply hx
      rw [ContMDiffSection.coe_smul, Pi.smul_apply, h0, smul_zero]
    have hclosure : closure {x : M | (c • s) x ≠ 0} ⊆ closure {x : M | s x ≠ 0} :=
      closure_mono hsub
    exact IsCompact.of_isClosed_subset hs isClosed_closure hclosure

theorem mem_compactlySupportedSections {s : Cₛ^∞⟮I; F, V⟯} :
    s ∈ compactlySupportedSections (I := I) (F := F) (V := V) ↔
      IsCompact (closure {x : M | s x ≠ 0}) := Iff.rfl

theorem exists_compactlySupportedSection_eq_at
    [IsManifold I ∞ M] [T2Space M]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle ∞ F V I]
    (x : M) (v : V x) :
    ∃ s : compactlySupportedSections (I := I) (F := F) (V := V),
      (s : Cₛ^∞⟮I; F, V⟯) x = v := by
  obtain ⟨S, hS⟩ := ContMDiffSection.exists_eq_at (I := I) (F := F) (V := V)
    (n := (⊤ : ℕ∞)) x v
  obtain ⟨T, hT_compact, hT_eq⟩ :=
    ContMDiffSection.exists_compactly_supported_eq_nhdsSet (I := I) (S := S)
      (K := {x}) isCompact_singleton
  refine ⟨⟨T, hT_compact⟩, ?_⟩
  have hx : x ∈ ({x} : Set M) := rfl
  exact (hT_eq.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds.trans hS

private noncomputable def chooseCompactlySupportedSection
    [IsManifold I ∞ M] [T2Space M]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle ∞ F V I]
    (x : M) (v : V x) : compactlySupportedSections (I := I) (F := F) (V := V) :=
  Classical.choose (exists_compactlySupportedSection_eq_at (I := I) (F := F) (V := V) x v)

private theorem chooseCompactlySupportedSection_eq
    [IsManifold I ∞ M] [T2Space M]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle ∞ F V I]
    (x : M) (v : V x) :
    (chooseCompactlySupportedSection (I := I) (F := F) (V := V) x v :
      Cₛ^∞⟮I; F, V⟯) x = v :=
  Classical.choose_spec (exists_compactlySupportedSection_eq_at (I := I) (F := F) (V := V) x v)

end Geometry.Bundle.Hom.ContMDiffSection

namespace Bundle
namespace Hom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
variable {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ I]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
variable {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]

private noncomputable def localLinearMap
    (T : DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.compactlySupportedSections (I := I) (F := F₁) (V := V₁) →
      Cₛ^∞⟮I; F₂, V₂⟯)
    (hadd : ∀ s t : DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.compactlySupportedSections (I := I) (F := F₁) (V := V₁),
      T (s + t) = T s + T t)
    (hsmul : ∀ (c : ℝ) (s : DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.compactlySupportedSections
      (I := I) (F := F₁) (V := V₁)), T (c • s) = c • T s)
    (hloc : ∀ (s t : DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.compactlySupportedSections
      (I := I) (F := F₁) (V := V₁)) (x : M),
      (s : Cₛ^∞⟮I; F₁, V₁⟯) x = (t : Cₛ^∞⟮I; F₁, V₁⟯) x → T s x = T t x)
    (x : M) : V₁ x →L[ℝ] V₂ x :=
  letI : T2Space (V₁ x) := FiberBundle.t2Space F₁ V₁ x
  haveI : FiniteDimensional ℝ (V₁ x) := VectorBundle.finiteDimensional ℝ F₁ V₁ x
  haveI : IsTopologicalAddGroup (V₁ x) :=
    (VectorBundle.continuousLinearEquivAt ℝ F₁ V₁ x).toContinuousAddEquiv.isTopologicalAddGroup
  haveI : ContinuousSMul ℝ (V₁ x) :=
    (VectorBundle.continuousLinearEquivAt ℝ F₁ V₁ x).continuousSMul
  LinearMap.toContinuousLinearMap
    { toFun := fun v =>
        T (DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.chooseCompactlySupportedSection (I := I) (F := F₁) (V := V₁) x v) x
      map_add' := by
        intro v w
        have h : (DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.chooseCompactlySupportedSection (I := I) (F := F₁) (V := V₁)
            x (v + w) : Cₛ^∞⟮I; F₁, V₁⟯) x =
            ((DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.chooseCompactlySupportedSection (I := I) (F := F₁) (V := V₁) x v +
              DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.chooseCompactlySupportedSection (I := I) (F := F₁) (V := V₁) x w :
              DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.compactlySupportedSections (I := I) (F := F₁) (V := V₁)) :
                Cₛ^∞⟮I; F₁, V₁⟯) x := by
          rw [Submodule.coe_add, ContMDiffSection.coe_add, Pi.add_apply,
            DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.chooseCompactlySupportedSection_eq,
            DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.chooseCompactlySupportedSection_eq,
            DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.chooseCompactlySupportedSection_eq]
        rw [hloc _ _ x h]
        have h' := congrArg (fun u : Cₛ^∞⟮I; F₂, V₂⟯ => u x)
          (hadd (DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.chooseCompactlySupportedSection (I := I) (F := F₁) (V := V₁) x v)
            (DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.chooseCompactlySupportedSection (I := I) (F := F₁) (V := V₁) x w))
        simpa only [ContMDiffSection.coe_add, Pi.add_apply] using h'
      map_smul' := by
        intro c v
        have h : (DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.chooseCompactlySupportedSection (I := I) (F := F₁) (V := V₁)
            x (c • v) : Cₛ^∞⟮I; F₁, V₁⟯) x =
            ((c • DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.chooseCompactlySupportedSection (I := I) (F := F₁) (V := V₁)
              x v : DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.compactlySupportedSections (I := I) (F := F₁) (V := V₁)) :
                Cₛ^∞⟮I; F₁, V₁⟯) x := by
          rw [Submodule.coe_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
            DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.chooseCompactlySupportedSection_eq,
            DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.chooseCompactlySupportedSection_eq]
        rw [hloc _ _ x h]
        have h' := congrArg (fun u : Cₛ^∞⟮I; F₂, V₂⟯ => u x)
          (hsmul c (DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.chooseCompactlySupportedSection (I := I) (F := F₁) (V := V₁) x v))
        simpa only [ContMDiffSection.coe_smul, Pi.smul_apply, RingHom.id_apply] using h' }

private theorem localLinearMap_apply
    (T : DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.compactlySupportedSections (I := I) (F := F₁) (V := V₁) →
      Cₛ^∞⟮I; F₂, V₂⟯)
    (hadd : ∀ s t : DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.compactlySupportedSections (I := I) (F := F₁) (V := V₁),
      T (s + t) = T s + T t)
    (hsmul : ∀ (c : ℝ) (s : DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.compactlySupportedSections
      (I := I) (F := F₁) (V := V₁)), T (c • s) = c • T s)
    (hloc : ∀ (s t : DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.compactlySupportedSections
      (I := I) (F := F₁) (V := V₁)) (x : M),
      (s : Cₛ^∞⟮I; F₁, V₁⟯) x = (t : Cₛ^∞⟮I; F₁, V₁⟯) x → T s x = T t x)
    (s : DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.compactlySupportedSections (I := I) (F := F₁) (V := V₁))
    (x : M) :
    T s x = localLinearMap T hadd hsmul hloc x ((s : Cₛ^∞⟮I; F₁, V₁⟯) x) := by
  change T s x =
    T (DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.chooseCompactlySupportedSection (I := I) (F := F₁) (V := V₁) x ((s : Cₛ^∞⟮I; F₁, V₁⟯) x)) x
  exact (hloc _ _ x
    (DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.chooseCompactlySupportedSection_eq (I := I) (F := F₁) (V := V₁) x ((s : Cₛ^∞⟮I; F₁, V₁⟯) x))).symm

theorem exists_contMDiff_homSection_of_additive_homogeneous_local
    (T : DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.compactlySupportedSections (I := I) (F := F₁) (V := V₁) →
      Cₛ^∞⟮I; F₂, V₂⟯)
    (hadd : ∀ s t : DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.compactlySupportedSections (I := I) (F := F₁) (V := V₁),
      T (s + t) = T s + T t)
    (hsmul : ∀ (c : ℝ) (s : DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.compactlySupportedSections
      (I := I) (F := F₁) (V := V₁)), T (c • s) = c • T s)
    (hloc : ∀ (s t : DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.compactlySupportedSections
      (I := I) (F := F₁) (V := V₁)) (x : M),
      (s : Cₛ^∞⟮I; F₁, V₁⟯) x = (t : Cₛ^∞⟮I; F₁, V₁⟯) x → T s x = T t x) :
    ∃ Θ : (x : M) → V₁ x →L[ℝ] V₂ x,
      ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
        (fun x => (⟨x, Θ x⟩ : TotalSpace (F₁ →L[ℝ] F₂)
          (fun x : M => V₁ x →L[ℝ] V₂ x))) ∧
      ∀ (s : DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.compactlySupportedSections (I := I) (F := F₁) (V := V₁))
        (x : M), T s x = Θ x ((s : Cₛ^∞⟮I; F₁, V₁⟯) x) := by
  let Θ : (x : M) → V₁ x →L[ℝ] V₂ x := fun x => localLinearMap T hadd hsmul hloc x
  have hΘ_apply : ∀ (s : DifferentialGeometry.Geometry.Bundle.Hom.ContMDiffSection.compactlySupportedSections
      (I := I) (F := F₁) (V := V₁)) (x : M), T s x = Θ x ((s : Cₛ^∞⟮I; F₁, V₁⟯) x) := by
    intro s x
    exact localLinearMap_apply T hadd hsmul hloc s x
  refine ⟨Θ, ?_, hΘ_apply⟩
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := F₁) (V₁ := V₁) (F₂ := F₂) (V₂ := V₂) (φ := Θ)
  intro Y x
  obtain ⟨Yc, hYc_compact, hYc_eq⟩ :=
    ContMDiffSection.exists_compactly_supported_eq_nhdsSet (I := I) (S := Y)
      (K := {x}) isCompact_singleton
  have hYc_nhds : ∀ᶠ y in 𝓝 x, (Yc : Cₛ^∞⟮I; F₁, V₁⟯) y = Y y :=
    hYc_eq.filter_mono (nhds_le_nhdsSet (by rfl : x ∈ ({x} : Set M)))
  have hΘYc : ∀ᶠ y in 𝓝 x,
      Θ y (Y y) = T ⟨Yc, hYc_compact⟩ y := by
    filter_upwards [hYc_nhds] with y hy
    rw [← hy]
    exact (hΘ_apply ⟨Yc, hYc_compact⟩ y).symm
  refine ((T ⟨Yc, hYc_compact⟩).contMDiff x).congr_of_eventuallyEq ?_
  filter_upwards [hΘYc] with y hy
  exact TotalSpace.mk_inj.mpr hy

end Hom
end Bundle
end DifferentialGeometry
