module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell
public import DifferentialGeometry.Topology.FundamentalGroup.MarkedMapComposition

public section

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
    (h : Path.Homotopic.Quotient.trans γ zb.toPath = Path.Homotopic.Quotient.trans za.toPath γ)
    (hb : zb = 1) : za = 1 := by
  let γ' : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b := γ
  let za' : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk a := za.asHom
  let zb' : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b := zb.asHom
  have h' : γ' ≫ zb' = za' ≫ γ' := h
  have hb' : zb' = 𝟙 _ := congrArg End.asHom hb
  rw [hb', Category.comp_id] at h'
  apply End.ext
  change za' = 𝟙 _
  have := congrArg (fun q => q ≫ Groupoid.inv γ') h'
  simp only [Groupoid.comp_inv, Category.assoc, Category.comp_id] at this
  exact this.symm

section MarkedMapConjugacy

theorem forall_conj_markedMap_comp {Y W' T : Type*} [TopologicalSpace Y] [TopologicalSpace W']
    [TopologicalSpace T] {G : Type*} [Group G] {w : W'}
    (F : FundamentalGroup W' w →* G) (g : C(Y, W')) (y₀ : Y) (β : Path w (g y₀))
    (f : C(T, Y)) (t : T) (E : FundamentalGroup T t → G)
    (h : ∀ δ : Path w ((g.comp f) t), ∃ k : G, ∀ a,
      F (markedMap (g.comp f) t δ a) = k * E a * k⁻¹) :
    ∀ δ : Path y₀ (f t), ∃ k : G, ∀ a,
      (F.comp (markedMap g y₀ β)) (markedMap f t δ a) = k * E a * k⁻¹ := by
  intro δ
  obtain ⟨k, hk⟩ := h (β.trans (δ.map g.continuous))
  refine ⟨k, fun a => ?_⟩
  rw [MonoidHom.comp_apply, ← MonoidHom.comp_apply (markedMap g y₀ β), ← markedMap_comp]
  exact hk a

theorem forall_conj_markedMap_congr {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {G : Type*} [Group G] {x : X}
    (F : FundamentalGroup X x →* G) {f g : C(T, X)} (hfg : f = g) (t : T)
    (E : FundamentalGroup T t → G)
    (h : ∀ δ : Path x (g t), ∃ k : G, ∀ a,
      F (markedMap g t δ a) = k * E a * k⁻¹) :
    ∀ δ : Path x (f t), ∃ k : G, ∀ a, F (markedMap f t δ a) = k * E a * k⁻¹ := by
  subst hfg
  exact h

theorem forall_conj_markedMap_pull {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] {G : Type*} [Group G]
    (h : C(Y, X)) {y : Y} (F' : FundamentalGroup X (h y) →* G)
    (p : C(T, Y)) (t : T) (E : FundamentalGroup T t → G)
    (H : ∀ δ : Path (h y) ((h.comp p) t), ∃ k : G, ∀ a,
      F' (markedMap (h.comp p) t δ a) = k * E a * k⁻¹) :
    ∀ δ : Path y (p t), ∃ k : G, ∀ a,
      (F'.comp (FundamentalGroup.map h y)) (markedMap p t δ a) = k * E a * k⁻¹ := by
  intro δ
  obtain ⟨k, hk⟩ := H (δ.map h.continuous)
  refine ⟨k, fun a => ?_⟩
  rw [MonoidHom.comp_apply, ← MonoidHom.comp_apply (FundamentalGroup.map h y),
    fundamentalGroup_map_comp_markedMap]
  exact hk a

theorem forall_conj_markedMap_push {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] {G : Type*} [Group G]
    (i : C(Y, X)) (y₀ : Y)
    (F : FundamentalGroup X (i y₀) →* G) (FY : FundamentalGroup Y y₀ →* G)
    (hF : F.comp (FundamentalGroup.map i y₀) = FY) (g : C(T, Y)) (t : T) (δ₀ : Path y₀ (g t))
    (E : FundamentalGroup T t → G)
    (h : ∀ δ : Path y₀ (g t), ∃ k : G, ∀ a,
      FY (markedMap g t δ a) = k * E a * k⁻¹) :
    ∀ δ : Path (i y₀) ((i.comp g) t), ∃ k : G, ∀ a,
      F (markedMap (i.comp g) t δ a) = k * E a * k⁻¹ := by
  refine forall_conj_of_exists F _ t E ⟨δ₀.map i.continuous, ?_⟩
  obtain ⟨k, hk⟩ := h δ₀
  refine ⟨k, fun a => ?_⟩
  rw [← fundamentalGroup_map_comp_markedMap, MonoidHom.comp_apply, ← MonoidHom.comp_apply F, hF]
  exact hk a

end MarkedMapConjugacy

end DifferentialGeometry.Topology
