module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem exists_continuousOn_ray_coordinates
    {Y X : Type*} [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace X] [T2Space X]
    [Nonempty Y] {M : Set X} {Φ : Y → ℝ → X}
    (hΦc : ContinuousOn (fun q : Y × ℝ => Φ q.1 q.2) (Set.univ ×ˢ Set.Icc 0 1))
    (hM : ∀ b t, t ∈ Set.Icc 0 1 → (Φ b t ∈ M ↔ t < 1))
    (hinj : Set.InjOn (fun q : Y × ℝ => Φ q.1 q.2) (Set.univ ×ˢ Set.Ico 0 1))
    (hsurj : ∀ z ∈ M, ∃ b t, t ∈ Set.Ico 0 1 ∧ Φ b t = z) :
    ∃ β : X → Y, ∃ τ : X → ℝ, ContinuousOn β M ∧ ContinuousOn τ M ∧
      ∀ z ∈ M, τ z ∈ Set.Ico 0 1 ∧ Φ (β z) (τ z) = z := by
  classical
  let D : Type _ := ↥((Set.univ : Set Y) ×ˢ Set.Icc (0 : ℝ) 1)
  let F : D → X := fun q => Φ q.1.1 q.1.2
  have hDc : IsCompact ((Set.univ : Set Y) ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ.prod isCompact_Icc
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hDc
  have hF : Continuous F := hΦc.domRestrict
  let F' := M.restrictPreimage F
  have hbij : Function.Bijective F' := by
    constructor
    · rintro ⟨⟨q, hq⟩, hqM⟩ ⟨⟨q', hq'⟩, hq'M⟩ heq
      have h1 : q.2 < 1 := (hM q.1 q.2 hq.2).mp hqM
      have h2 : q'.2 < 1 := (hM q'.1 q'.2 hq'.2).mp hq'M
      have hqq : q = q' := hinj ⟨hq.1, hq.2.1, h1⟩ ⟨hq'.1, hq'.2.1, h2⟩
        (congrArg Subtype.val heq)
      subst hqq
      rfl
    · rintro ⟨z, hz⟩
      obtain ⟨b, t, ht, rfl⟩ := hsurj z hz
      exact ⟨⟨⟨(b, t), mem_univ b, ⟨ht.1, ht.2.le⟩⟩,
        (hM b t ⟨ht.1, ht.2.le⟩).mpr ht.2⟩, rfl⟩
  have hhom : IsHomeomorph F' := isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨hF.restrictPreimage, hF.isClosedMap.restrictPreimage M, hbij⟩
  let ψ := (IsHomeomorph.homeomorph F' hhom).symm
  have hψ : ∀ z : M, F' (ψ z) = z :=
    fun z => (IsHomeomorph.homeomorph F' hhom).apply_symm_apply z
  let y₀ : Y := Classical.choice (inferInstance : Nonempty Y)
  let β' : M → Y := fun z => ((ψ z).1 : Y × ℝ).1
  let τ' : M → ℝ := fun z => ((ψ z).1 : Y × ℝ).2
  have hβ' : Continuous β' := continuous_fst.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp ψ.continuous))
  have hτ' : Continuous τ' := continuous_snd.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp ψ.continuous))
  refine ⟨fun z => if hz : z ∈ M then β' ⟨z, hz⟩ else y₀,
    fun z => if hz : z ∈ M then τ' ⟨z, hz⟩ else 0, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have heq : M.domRestrict
        (fun z => if hz : z ∈ M then β' ⟨z, hz⟩ else y₀) = β' := by
      funext z
      simp only [domRestrict_apply, dite_eq_left z.2]
    rw [heq]
    exact hβ'
  · rw [continuousOn_iff_continuous_domRestrict]
    have heq : M.domRestrict
        (fun z => if hz : z ∈ M then τ' ⟨z, hz⟩ else 0) = τ' := by
      funext z
      simp only [domRestrict_apply, dite_eq_left z.2]
    rw [heq]
    exact hτ'
  · intro z hz
    simp only [dite_eq_left hz]
    let q : D := (ψ ⟨z, hz⟩).1
    have hq : q.1 ∈ Set.univ ×ˢ Set.Icc (0 : ℝ) 1 := q.2
    have hqM : F q ∈ M := (ψ ⟨z, hz⟩).2
    refine ⟨⟨hq.2.1, (hM q.1.1 q.1.2 hq.2).mp hqM⟩, ?_⟩
    exact congrArg Subtype.val (hψ ⟨z, hz⟩)

end DifferentialGeometry.Topology
