module

public import Mathlib.Topology.UnitInterval
public import DifferentialGeometry.Topology.InvarianceOfDomainManifold

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.Manifold

private theorem frontier_range_prod_Icc_subset {E M N : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace E (M × ℝ)]
    [TopologicalSpace N] [T2Space N] [ChartedSpace E N]
    (g : M × unitInterval → N) (hg : Continuous g) (hinj : Function.Injective g) :
    frontier (range g) ⊆
      g '' {p | (p.2 : ℝ) = 0} ∪ g '' {p | (p.2 : ℝ) = 1} := by
  have hmiddle : ∀ a : M × unitInterval, (a.2 : ℝ) ∈ Ioo (0 : ℝ) 1 →
      g a ∈ interior (range g) := by
    intro a ha
    let U : Set (M × ℝ) := univ ×ˢ Ioo (0 : ℝ) 1
    let k : U → M × unitInterval := fun p =>
      (p.val.1, ⟨p.val.2, Ioo_subset_Icc_self p.property.2⟩)
    have hkc : Continuous k := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hki : Function.Injective k := by
      intro p q hpq
      exact Subtype.ext (congrArg (fun z : M × unitInterval => (z.1, (z.2 : ℝ))) hpq)
    let f : U → N := g ∘ k
    let f₀ : M × ℝ → N := Function.extend Subtype.val f (fun _ => g a)
    have heq (z : U) : f₀ z.val = f z :=
      Function.Injective.extend_apply Subtype.val_injective f (fun _ => g a) z
    have hc : ContinuousOn f₀ U := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert hg.comp hkc using 1
      funext z
      exact heq z
    have hi : InjOn f₀ U := by
      intro z hz w hw hzw
      exact congrArg (fun p : U => (p : M × ℝ))
        ((hinj.comp hki) ((heq ⟨z, hz⟩).symm.trans (hzw.trans (heq ⟨w, hw⟩))))
    have hopen := DifferentialGeometry.Topology.isOpen_image_of_continuousOn_injOn
      (E := E) (show IsOpen U from isOpen_univ.prod isOpen_Ioo) hc hi
    have hsub : f₀ '' U ⊆ range g := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨k ⟨z, hz⟩, (heq ⟨z, hz⟩).symm⟩
    apply interior_maximal hsub hopen
    exact ⟨(a.1, (a.2 : ℝ)), ⟨mem_univ _, ha⟩, heq ⟨_, ⟨mem_univ _, ha⟩⟩⟩
  intro z hz
  obtain ⟨a, rfl⟩ := (isCompact_range hg).isClosed.frontier_subset hz
  by_cases h₀ : (a.2 : ℝ) = 0
  · exact Or.inl ⟨a, h₀, rfl⟩
  by_cases h₁ : (a.2 : ℝ) = 1
  · exact Or.inr ⟨a, h₁, rfl⟩
  exact False.elim (hz.2 (hmiddle a
    ⟨lt_of_le_of_ne a.2.property.1 (fun h => h₀ h.symm),
      lt_of_le_of_ne a.2.property.2 h₁⟩))

theorem frontier_range_prod_Icc_eq {E M N : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace E (M × ℝ)]
    [TopologicalSpace N] [T2Space N] [ChartedSpace E N]
    (g : M × unitInterval → N) (hg : Continuous g) (hinj : Function.Injective g) :
    frontier (range g) =
      g '' {p | (p.2 : ℝ) = 0} ∪ g '' {p | (p.2 : ℝ) = 1} := by
  refine Subset.antisymm (frontier_range_prod_Icc_subset (E := E) (M := M) (N := N) g hg hinj) ?_
  have hend (a : M × unitInterval) (ha : (a.2 : ℝ) = 0 ∨ (a.2 : ℝ) = 1) :
      g a ∉ interior (range g) := by
    let φ := (hg.isClosedEmbedding hinj).isEmbedding.toHomeomorph
    let j : M × unitInterval → M × ℝ := fun p => (p.1, p.2.val)
    have hj : Continuous j := continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)
    have hji : Function.Injective j := by
      intro x y hxy
      exact Prod.ext (congrArg (fun z : M × ℝ => z.1) hxy)
        (Subtype.ext (congrArg (fun z : M × ℝ => z.2) hxy))
    let k : N → M × ℝ := Function.extend Subtype.val (j ∘ φ.symm) (fun _ => j a)
    have hkeq (z : range g) : k z.val = j (φ.symm z) :=
      Function.Injective.extend_apply Subtype.val_injective (j ∘ φ.symm) (fun _ => j a) z
    have hkg (b : M × unitInterval) : k (g b) = j b := by
      calc
        k (g b) = j (φ.symm (φ b)) := hkeq (φ b)
        _ = j b := by rw [φ.symm_apply_apply]
    have hkc : ContinuousOn k (range g) := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert hj.comp φ.symm.continuous using 1
      funext z
      exact hkeq z
    have hki : InjOn k (range g) := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
      rw [hkg, hkg] at hxy
      exact congrArg g (hji hxy)
    intro hint
    have hopen := DifferentialGeometry.Topology.isOpen_image_of_continuousOn_injOn
      (E := E) isOpen_interior (hkc.mono interior_subset) (hki.mono interior_subset)
    have hsub : k '' interior (range g) ⊆ (univ : Set M) ×ˢ Icc (0 : ℝ) 1 := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨b, rfl⟩ := interior_subset hz
      rw [hkg]
      exact ⟨mem_univ _, b.2.property⟩
    have hx := interior_maximal hsub hopen (mem_image_of_mem k hint)
    rw [hkg, interior_prod_eq, interior_univ, interior_Icc] at hx
    rcases ha with ha | ha
    · have hz : 0 < (a.2 : ℝ) := hx.2.1
      linarith
    · have hz : (a.2 : ℝ) < 1 := hx.2.2
      linarith
  rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
  · exact ⟨subset_closure ⟨a, rfl⟩, hend a (Or.inl ha)⟩
  · exact ⟨subset_closure ⟨a, rfl⟩, hend a (Or.inr ha)⟩

end DifferentialGeometry.Topology.Manifold
