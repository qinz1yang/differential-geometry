module

public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import DifferentialGeometry.Topology.Compactness.ProductChartBand
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

@[expose] public section

namespace DifferentialGeometry.Topology.Compactness

open Set

theorem isCompact_coordinate_band_of_opens_product_chart
    {N M : Type*} [TopologicalSpace N] [CompactSpace N] [TopologicalSpace M]
    (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens M)
    (e : O ≃ₜ V) (U : Set O) (χ : ℝ ≃ₜ ℝ) (q : M → ℝ)
    (hq : ∀ p : O, q (e p) = χ (p : N × ℝ).2) (l r : ℝ)
    (hband : (univ : Set N) ×ˢ (χ ⁻¹' Icc l r) ⊆ Subtype.val '' U) :
    IsCompact ((Subtype.val '' (e '' U)) ∩ q ⁻¹' Icc l r) := by
  classical
  by_cases hO : (O : Set (N × ℝ)).Nonempty
  · obtain ⟨o₀, ho₀⟩ := hO
    let p₀ : O := ⟨o₀, ho₀⟩
    have hV : Nonempty V := ⟨e p₀⟩
    let F : (N × ℝ) ≃ₜ (N × ℝ) :=
      { toFun := fun p => (p.1, χ.symm p.2)
        invFun := fun p => (p.1, χ p.2)
        left_inv := by intro p; simp
        right_inv := by intro p; simp
        continuous_toFun := continuous_fst.prodMk (χ.symm.continuous.comp continuous_snd)
        continuous_invFun := continuous_fst.prodMk (χ.continuous.comp continuous_snd) }
    let O' : TopologicalSpace.Opens (N × ℝ) :=
      ⟨F ⁻¹' (O : Set (N × ℝ)), O.isOpen.preimage F.continuous⟩
    have hO' : Nonempty O' := by
      refine ⟨⟨F.symm o₀, ?_⟩⟩
      change F (F.symm o₀) ∈ (O : Set (N × ℝ))
      simpa using ho₀
    let hFsub : O' ≃ₜ O :=
      F.subtype (p := fun p => p ∈ O') (q := fun p => p ∈ O) (fun p => Iff.rfl)
    let E : OpenPartialHomeomorph (N × ℝ) M :=
      (O'.openPartialHomeomorphSubtypeCoe hO').symm.trans
        ((hFsub.toOpenPartialHomeomorph).trans
          ((e.toOpenPartialHomeomorph).trans (V.openPartialHomeomorphSubtypeCoe hV)))
    have hEsource : E.source = (O' : Set (N × ℝ)) := by
      simp [E]
    have hEtarget : E.target = (V : Set M) := by
      simp [E]
    have hEsymm (x : M) (hx : x ∈ (V : Set M)) : (E.symm x).2 = q x := by
      have hx' : x ∈ (V.openPartialHomeomorphSubtypeCoe hV).target := by
        simpa using hx
      have hD : (V.openPartialHomeomorphSubtypeCoe hV).symm x = ⟨x, hx⟩ := by
        apply Subtype.ext
        simpa using (V.openPartialHomeomorphSubtypeCoe hV).right_inv hx'
      calc
        (E.symm x).2 = χ ((e.symm ⟨x, hx⟩ : O) : N × ℝ).2 := by
          simp [E, hFsub, F, hD]
        _ = q x := by
          rw [← hq (e.symm ⟨x, hx⟩)]
          simp
    have hsource : (univ : Set N) ×ˢ Icc l r ⊆ E.source := by
      rw [hEsource]
      intro p hp
      change F p ∈ (O : Set (N × ℝ))
      have hχ : χ.symm p.2 ∈ χ ⁻¹' Icc l r := by
        rw [mem_preimage]
        simpa using hp.2
      have hpband : (p.1, χ.symm p.2) ∈ (univ : Set N) ×ˢ (χ ⁻¹' Icc l r) :=
        ⟨mem_univ p.1, hχ⟩
      obtain ⟨z, hzU, hz⟩ := hband hpband
      change (p.1, χ.symm p.2) ∈ (O : Set (N × ℝ))
      rw [← hz]
      exact z.2
    have hcompact := isCompact_coordinate_band_of_product_chart E l r hsource
    have hKeq : E.target ∩ (fun x => (E.symm x).2) ⁻¹' Icc l r =
        (Subtype.val '' (e '' U)) ∩ q ⁻¹' Icc l r := by
      ext x
      constructor
      · intro hx
        have hxV : x ∈ (V : Set M) := by
          rw [← hEtarget]
          exact hx.1
        have hxq : q x ∈ Icc l r := by
          have hxband : (E.symm x).2 ∈ Icc l r := hx.2
          rwa [hEsymm x hxV] at hxband
        refine ⟨?_, hxq⟩
        let p : O := e.symm ⟨x, hxV⟩
        have hpU : p ∈ U := by
          have hpband : (p : N × ℝ) ∈ (univ : Set N) ×ˢ (χ ⁻¹' Icc l r) := by
            refine ⟨mem_univ _, ?_⟩
            rw [mem_preimage]
            rw [← hq p]
            simpa [p] using hxq
          obtain ⟨z, hzU, hz⟩ := hband hpband
          have hzp : z = p := Subtype.val_injective hz
          simpa [hzp] using hzU
        have hpe : e p = ⟨x, hxV⟩ := by simp [p]
        exact ⟨⟨e p, (e p).2⟩, ⟨p, hpU, rfl⟩, congrArg Subtype.val hpe⟩
      · rintro ⟨⟨y, ⟨p, hpU, hpe⟩, hxy⟩, hxq⟩
        subst y
        subst x
        have hxV : (e p : M) ∈ (V : Set M) := (e p).2
        refine ⟨?_, ?_⟩
        · rw [hEtarget]
          exact hxV
        · rw [mem_preimage, hEsymm (e p) hxV]
          exact hxq
    rw [hKeq] at hcompact
    exact hcompact
  · have hU : U = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      exact hO ⟨x.1, x.2⟩
    simp [hU]

end DifferentialGeometry.Topology.Compactness
