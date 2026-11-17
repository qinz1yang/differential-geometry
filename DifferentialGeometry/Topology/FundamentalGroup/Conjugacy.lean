module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace DifferentialGeometry.Topology

theorem conjugacyClassMeets_comap_iff {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (C : ConjClasses G) (N : Subgroup H) [N.Normal] :
    conjugacyClassMeets C (N.comap φ) ↔ conjugacyClassMeets (C.map φ) N := by
  obtain ⟨g, rfl⟩ := C.exists_rep
  constructor
  · intro h
    rw [conjugacyClassMeets_iff_carrier_subset] at h ⊢
    change (ConjClasses.mk (φ g)).carrier ⊆ (N : Set H)
    have hφg : φ g ∈ N := h ConjClasses.mem_carrier_mk
    exact (conjugacyClassMeets_iff_carrier_subset (ConjClasses.mk (φ g)) N).mp
      ⟨φ g, ConjClasses.mem_carrier_mk, hφg⟩
  · intro h
    rw [conjugacyClassMeets_iff_carrier_subset] at h ⊢
    intro x hx
    change φ x ∈ N
    have hx' : ConjClasses.mk x = ConjClasses.mk g :=
      ConjClasses.mem_carrier_iff_mk_eq.mp hx
    have hxconj : IsConj x g := ConjClasses.mk_eq_mk_iff_isConj.mp hx'
    obtain ⟨c, hc⟩ := isConj_iff.mp (φ.map_isConj hxconj).symm
    rw [← hc]
    exact ‹N.Normal›.conj_mem (φ g) (h ConjClasses.mem_carrier_mk) c


theorem eq_one_of_conj {X : Type*} [TopologicalSpace X] {a b : X}
    (γ : Path.Homotopic.Quotient a b) (za : FundamentalGroup X a)
    (zb : FundamentalGroup X b)
    (h : Path.Homotopic.Quotient.trans γ zb = Path.Homotopic.Quotient.trans za γ)
    (hb : zb = 1) : za = 1 := by
  let γ' : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b := γ
  let za' : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk a := za
  let zb' : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b := zb
  have h' : γ' ≫ zb' = za' ≫ γ' := h
  have hb' : zb' = 𝟙 _ := hb
  rw [hb', Category.comp_id] at h'
  change za' = 𝟙 _
  have := congrArg (fun q => q ≫ Groupoid.inv γ') h'
  simp only [Groupoid.comp_inv, Category.assoc, Category.comp_id] at this
  exact this.symm

end DifferentialGeometry.Topology
