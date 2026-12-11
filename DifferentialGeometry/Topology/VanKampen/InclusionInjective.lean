module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TwoComponentVanKampen
public import DifferentialGeometry.Topology.VanKampen.OpenCover
public import DifferentialGeometry.Topology.FundamentalGroup.BasedMapComposition

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open scoped Topology ContinuousMap

universe u v

namespace DifferentialGeometry.Topology.VanKampen

def pi1ToSubset {M : Type u} {T : Type v} [TopologicalSpace M] [TopologicalSpace T]
    (f : C(T, M)) (S : Set M) (hf : ∀ t, f t ∈ S) : C(T, S) :=
  ⟨fun t => ⟨f t, hf t⟩, f.continuous.subtype_mk _⟩

def Pi1InjInto {M : Type u} {T : Type v} [TopologicalSpace M] [TopologicalSpace T]
    (S : Set M) (f : C(T, M)) : Prop :=
  ∃ hf : ∀ t, f t ∈ S, ∀ t, Function.Injective (FundamentalGroup.map (pi1ToSubset f S hf) t)

def pi1InclusionMap {M : Type u} [TopologicalSpace M] {S S' : Set M} (h : S ⊆ S') : C(S, S') :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

def Pi1Injective {M : Type u} [TopologicalSpace M] (S S' : Set M) : Prop :=
  ∃ h : S ⊆ S', ∀ x : S, Function.Injective (FundamentalGroup.map (pi1InclusionMap h) x)

def pi1PreimageValHomeo {M : Type u} [TopologicalSpace M] (X S : Set M) (h : S ⊆ X) :
    (Subtype.val ⁻¹' S : Set X) ≃ₜ S where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, h y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def pi1LiftTo {M : Type u} {T : Type v} [TopologicalSpace M] [TopologicalSpace T]
    (X S : Set M) (h : S ⊆ X) (f : C(T, M)) (hf : ∀ t, f t ∈ S) :
    C(T, (Subtype.val ⁻¹' S : Set X)) :=
  ⟨fun t => ⟨⟨f t, h (hf t)⟩, hf t⟩, (f.continuous.subtype_mk _).subtype_mk _⟩

theorem pi1PathConnectedSpace_preimage {M : Type u} [TopologicalSpace M] {X S : Set M}
    (hS : IsPathConnected S) (h : S ⊆ X) :
    PathConnectedSpace (Subtype.val ⁻¹' S : Set X) :=
  isPathConnected_iff_pathConnectedSpace.mp (hS.preimage_coe h)

theorem pi1Injective_map_iff_of_homeomorph {T : Type u} {Y Y' : Type v}
    [TopologicalSpace T] [TopologicalSpace Y] [TopologicalSpace Y']
    (e : Y ≃ₜ Y') (g : C(T, Y)) (h : C(T, Y'))
    (hgh : ∀ t, e (g t) = h t) (t : T) :
    Function.Injective (FundamentalGroup.map g t) ↔
      Function.Injective (FundamentalGroup.map h t) := by
  have hh : h = (e : C(Y, Y')).comp g := ContinuousMap.ext fun s => (hgh s).symm
  subst hh
  rw [DifferentialGeometry.Topology.fundamentalGroup_map_comp, MonoidHom.coe_comp]
  exact ⟨fun hg => (injective_fundamentalGroup_map_of_leftInverse (e : C(Y, Y'))
    (e.symm : C(Y', Y)) e.symm_apply_apply (g t)).comp hg, fun hc => hc.of_comp⟩

theorem pi1Surjective_map_of_homeomorph {T : Type u} {Y Y' : Type v}
    [TopologicalSpace T] [TopologicalSpace Y] [TopologicalSpace Y']
    (e : Y ≃ₜ Y') (g : C(T, Y)) (h : C(T, Y'))
    (hgh : ∀ t, e (g t) = h t) (t : T)
    (hs : Function.Surjective (FundamentalGroup.map g t)) :
    Function.Surjective (FundamentalGroup.map h t) := by
  have hh : h = (e : C(Y, Y')).comp g := ContinuousMap.ext fun s => (hgh s).symm
  subst hh
  rw [DifferentialGeometry.Topology.fundamentalGroup_map_comp, MonoidHom.coe_comp]
  exact (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse e.symm.toHomotopyEquiv
    (e : C(Y, Y')) e.symm_apply_apply (g t)).2.comp hs

theorem pi1Injective_liftTo_iff {M : Type u} {T : Type v} [TopologicalSpace M] [TopologicalSpace T]
    (X S : Set M) (h : S ⊆ X) (f : C(T, M)) (hf : ∀ t, f t ∈ S) (t : T) :
    Function.Injective (FundamentalGroup.map (pi1LiftTo X S h f hf) t) ↔
      Function.Injective (FundamentalGroup.map (pi1ToSubset f S hf) t) :=
  pi1Injective_map_iff_of_homeomorph (pi1PreimageValHomeo X S h) _ _ (fun _ => rfl) t

theorem pi1Surjective_liftTo {M : Type u} {T : Type v} [TopologicalSpace M] [TopologicalSpace T]
    (X S : Set M) (h : S ⊆ X) (f : C(T, M)) (hf : ∀ t, f t ∈ S) (t : T)
    (hs : Function.Surjective (FundamentalGroup.map (pi1ToSubset f S hf) t)) :
    Function.Surjective (FundamentalGroup.map (pi1LiftTo X S h f hf) t) :=
  pi1Surjective_map_of_homeomorph (pi1PreimageValHomeo X S h).symm _ _ (fun _ => rfl) t hs

theorem pi1Bijective_liftTo {M : Type u} {T : Type v} [TopologicalSpace M] [TopologicalSpace T]
    (X S : Set M) (h : S ⊆ X) (f : C(T, M)) (hf : ∀ t, f t ∈ S) (t : T)
    (hb : Function.Bijective (FundamentalGroup.map (pi1ToSubset f S hf) t)) :
    Function.Bijective (FundamentalGroup.map (pi1LiftTo X S h f hf) t) :=
  ⟨(pi1Injective_liftTo_iff X S h f hf t).mpr hb.1, pi1Surjective_liftTo X S h f hf t hb.2⟩

theorem pi1Injective_of_preimage {M : Type u} [TopologicalSpace M] {A X : Set M}
    (h : A ⊆ X) (hpc : IsPathConnected A)
    (a₀ : (Subtype.val ⁻¹' A : Set X)) (ha₀ : Function.Injective
      (FundamentalGroup.map (subsetToAmbient (Subtype.val ⁻¹' A : Set X)) a₀)) :
    Pi1Injective A X := by
  refine ⟨h, fun x => ?_⟩
  have := pi1PathConnectedSpace_preimage hpc h
  have he : pi1InclusionMap h = (subsetToAmbient (Subtype.val ⁻¹' A : Set X)).comp
      ((pi1PreimageValHomeo X A h).symm : C(A, (Subtype.val ⁻¹' A : Set X))) :=
    ContinuousMap.ext fun _ => rfl
  rw [he, DifferentialGeometry.Topology.fundamentalGroup_map_comp, MonoidHom.coe_comp]
  refine ((DifferentialGeometry.Topology.injective_fundamentalGroup_map_iff
    (subsetToAmbient (Subtype.val ⁻¹' A : Set X)) a₀
    ((pi1PreimageValHomeo X A h).symm x)).mp ha₀).comp ?_
  exact injective_fundamentalGroup_map_of_leftInverse
    ((pi1PreimageValHomeo X A h).symm : C(A, (Subtype.val ⁻¹' A : Set X)))
    (pi1PreimageValHomeo X A h : C((Subtype.val ⁻¹' A : Set X), A))
    (pi1PreimageValHomeo X A h).apply_symm_apply x

theorem Pi1Injective.injInto {M : Type u} {T : Type v} [TopologicalSpace M] [TopologicalSpace T]
    {S S' : Set M} (h : Pi1Injective S S') {f : C(T, M)} (hf : Pi1InjInto S f) :
    Pi1InjInto S' f := by
  obtain ⟨hsub, hinj⟩ := h
  obtain ⟨hfmem, hfinj⟩ := hf
  refine ⟨fun t => hsub (hfmem t), fun t => ?_⟩
  let hf' : ∀ t, f t ∈ S' := fun t => hsub (hfmem t)
  have hc := (hinj ⟨f t, hfmem t⟩).comp (hfinj t)
  have hcomp : pi1ToSubset f S' hf' = (pi1InclusionMap hsub).comp (pi1ToSubset f S hfmem) := by
    ext t
    rfl
  rw [hcomp, DifferentialGeometry.Topology.fundamentalGroup_map_comp, MonoidHom.coe_comp]
  exact hc

theorem pi1Not_joined_of_separated {M : Type u} [TopologicalSpace M] {Y : Type v}
    [TopologicalSpace Y] (π : C(Y, M)) {N₀ N₁ : Set M}
    (hN₀ : IsOpen N₀) (hN₁ : IsOpen N₁) (hdisj : Disjoint N₀ N₁) (hcov : ∀ y, π y ∈ N₀ ∪ N₁)
    {y₀ y₁ : Y} (h₀ : π y₀ ∈ N₀) (h₁ : π y₁ ∈ N₁) : ¬ Joined y₀ y₁ := by
  rintro ⟨γ⟩
  have hp : Continuous (π ∘ γ) := π.continuous.comp γ.continuous
  have hcl : IsClopen ((π ∘ γ) ⁻¹' N₀) := by
    refine ⟨?_, hN₀.preimage hp⟩
    have he : (π ∘ γ) ⁻¹' N₀ = ((π ∘ γ) ⁻¹' N₁)ᶜ := by
      ext s
      rcases hcov (γ s) with h | h
      · exact ⟨fun _ h' => hdisj.le_bot ⟨h, h'⟩, fun _ => h⟩
      · exact ⟨fun h' => (hdisj.le_bot ⟨h', h⟩).elim, fun h' => (h' h).elim⟩
    rw [he]
    exact (hN₁.preimage hp).isClosed_compl
  have h0 : (0 : unitInterval) ∈ (π ∘ γ) ⁻¹' N₀ := by
    change π (γ 0) ∈ N₀
    rw [Path.source]
    exact h₀
  have huniv := hcl.eq_univ ⟨0, h0⟩
  have h1 : (1 : unitInterval) ∈ (π ∘ γ) ⁻¹' N₀ := huniv ▸ Set.mem_univ _
  have h1' : π (γ 1) ∈ N₁ := by
    rw [Path.target]
    exact h₁
  exact hdisj.le_bot ⟨h1, h1'⟩

theorem pi1Injective_union_of_amalgam {M : Type u} {T : Type v}
    [TopologicalSpace M] [TopologicalSpace T] {A V : Set M}
    (hA : IsOpen A) (hV : IsOpen V) (hApc : IsPathConnected A) (hVpc : IsPathConnected V)
    (hAVpc : IsPathConnected (A ∩ V)) (f : C(T, M)) (hf : ∀ t, f t ∈ A ∩ V) (t₀ : T)
    (hsurj : Function.Surjective (FundamentalGroup.map (pi1ToSubset f (A ∩ V) hf) t₀))
    (hfA : Pi1InjInto A f) (hfV : Pi1InjInto V f) :
    Pi1Injective A (A ∪ V) ∧ Pi1Injective V (A ∪ V) := by
  have hAX : A ⊆ A ∪ V := Set.subset_union_left
  have hVX : V ⊆ A ∪ V := Set.subset_union_right
  have hIX : A ∩ V ⊆ A ∪ V := Set.inter_subset_left.trans hAX
  have hU'o : IsOpen (Subtype.val ⁻¹' A : Set (A ∪ V : Set M)) :=
    hA.preimage continuous_subtype_val
  have hV'o : IsOpen (Subtype.val ⁻¹' V : Set (A ∪ V : Set M)) :=
    hV.preimage continuous_subtype_val
  have hcov : (Subtype.val ⁻¹' A : Set (A ∪ V : Set M)) ∪ Subtype.val ⁻¹' V = Set.univ :=
    Set.eq_univ_of_forall fun y => y.2
  have := pi1PathConnectedSpace_preimage hApc hAX
  have := pi1PathConnectedSpace_preimage hVpc hVX
  have hI : PathConnectedSpace ↑((Subtype.val ⁻¹' A : Set (A ∪ V : Set M)) ∩
      Subtype.val ⁻¹' V) := pi1PathConnectedSpace_preimage hAVpc hIX
  let F := pi1LiftTo (A ∪ V) (A ∩ V) hIX f hf
  have hFs : Function.Surjective (FundamentalGroup.map F t₀) :=
    pi1Surjective_liftTo (A ∪ V) (A ∩ V) hIX f hf t₀ hsurj
  have hFU : Function.Injective (FundamentalGroup.map ((interToLeft
      (Subtype.val ⁻¹' A : Set (A ∪ V : Set M)) (Subtype.val ⁻¹' V)).comp F) t₀) :=
    (pi1Injective_liftTo_iff (A ∪ V) A hAX f (fun t => (hf t).1) t₀).mpr (hfA.2 t₀)
  have hFV : Function.Injective (FundamentalGroup.map ((interToRight
      (Subtype.val ⁻¹' A : Set (A ∪ V : Set M)) (Subtype.val ⁻¹' V)).comp F) t₀) :=
    (pi1Injective_liftTo_iff (A ∪ V) V hVX f (fun t => (hf t).2) t₀).mpr (hfV.2 t₀)
  have hl := injective_fundamentalGroup_map_of_comp_right F _ t₀ hFs hFU
  have hr := injective_fundamentalGroup_map_of_comp_right F _ t₀ hFs hFV
  have hleft := DifferentialGeometry.Topology.VanKampen.injective_fundamentalGroup_map_left _ _ hU'o hV'o hcov (F t₀) hl hr
  have hright := DifferentialGeometry.Topology.VanKampen.injective_fundamentalGroup_map_right _ _ hU'o hV'o hcov (F t₀) hl hr
  exact ⟨pi1Injective_of_preimage hAX hApc _ hleft,
    pi1Injective_of_preimage hVX hVpc _ hright⟩

theorem pi1Injective_union_of_hnn {M : Type u} {T : Type v}
    [TopologicalSpace M] [TopologicalSpace T] {A V N₀ N₁ : Set M}
    (hA : IsOpen A) (hV : IsOpen V) (hApc : IsPathConnected A) (hVpc : IsPathConnected V)
    (hN : A ∩ V = N₀ ∪ N₁) (hN₀ : IsOpen N₀) (hN₁ : IsOpen N₁) (hdisj : Disjoint N₀ N₁)
    (hN₀pc : IsPathConnected N₀) (hN₁pc : IsPathConnected N₁) (f₀ f₁ : C(T, M))
    (hf₀ : ∀ t, f₀ t ∈ A ∩ V) (hf₁ : ∀ t, f₁ t ∈ A ∩ V) (t₀ : T) (hf₀N : f₀ t₀ ∈ N₀)
    (hf₁N : f₁ t₀ ∈ N₁)
    (hb₀ : Function.Bijective (FundamentalGroup.map (pi1ToSubset f₀ (A ∩ V) hf₀) t₀))
    (hb₀V : Function.Bijective (FundamentalGroup.map (pi1ToSubset f₀ V (fun t => (hf₀ t).2)) t₀))
    (hs₁ : Function.Surjective (FundamentalGroup.map (pi1ToSubset f₁ (A ∩ V) hf₁) t₀))
    (hi₁V : Pi1InjInto V f₁) (hi₀A : Pi1InjInto A f₀) (hi₁A : Pi1InjInto A f₁) :
    Pi1Injective A (A ∪ V) := by
  have hAX : A ⊆ A ∪ V := Set.subset_union_left
  have hVX : V ⊆ A ∪ V := Set.subset_union_right
  have hIX : A ∩ V ⊆ A ∪ V := Set.inter_subset_left.trans hAX
  let F₀ := pi1LiftTo (A ∪ V) (A ∩ V) hIX f₀ hf₀
  let F₁ := pi1LiftTo (A ∪ V) (A ∩ V) hIX f₁ hf₁
  have hF₀ := pi1Bijective_liftTo (A ∪ V) (A ∩ V) hIX f₀ hf₀ t₀ hb₀
  have hF₁ := pi1Surjective_liftTo (A ∪ V) (A ∩ V) hIX f₁ hf₁ t₀ hs₁
  have hsplit : ∀ y : M, y ∈ A ∩ V → (y ∈ N₀ ↔ y ∉ N₁) := fun y hy => by
    rw [hN] at hy
    rcases hy with h0 | h1
    · exact ⟨fun _ h1 => hdisj.le_bot ⟨h0, h1⟩, fun _ => h0⟩
    · exact ⟨fun h0 => (hdisj.le_bot ⟨h0, h1⟩).elim, fun h => (h h1).elim⟩
  let K : TwoComponentCover (Subtype.val ⁻¹' A : Set (A ∪ V : Set M)) (Subtype.val ⁻¹' V) :=
    { left_connected := pi1PathConnectedSpace_preimage hApc hAX
      right_connected := pi1PathConnectedSpace_preimage hVpc hVX
      isOpen_left := hA.preimage continuous_subtype_val
      isOpen_right := hV.preimage continuous_subtype_val
      cover := Set.eq_univ_of_forall fun y => y.2
      base := F₀ t₀
      far := F₁ t₀
      not_joined := pi1Not_joined_of_separated
        ⟨fun y : ↑((Subtype.val ⁻¹' A : Set (A ∪ V : Set M)) ∩ Subtype.val ⁻¹' V) => y.1.1,
          continuous_subtype_val.comp continuous_subtype_val⟩ hN₀ hN₁ hdisj
        (fun y => hN ▸ y.2) hf₀N hf₁N
      joined := fun a => by
        have ha : (a : M) ∈ A ∩ V := a.2
        have hsub : ∀ N : Set M, N ⊆ A ∩ V → (Subtype.val ⁻¹' N : Set (A ∪ V : Set M)) ⊆
            (Subtype.val ⁻¹' A : Set (A ∪ V : Set M)) ∩ Subtype.val ⁻¹' V :=
          fun N hNs y hy => hNs hy
        have hN₀s : N₀ ⊆ A ∩ V := hN ▸ Set.subset_union_left
        have hN₁s : N₁ ⊆ A ∩ V := hN ▸ Set.subset_union_right
        by_cases h0 : (a : M) ∈ N₀
        · exact Or.inl ((((hN₀pc.preimage_coe (hN₀s.trans hIX)).joinedIn _ hf₀N _ h0).mono
            (hsub N₀ hN₀s)).joined_subtype)
        · have h1 : (a : M) ∈ N₁ := by
            by_contra h1
            exact h0 ((hsplit _ ha).mpr h1)
          exact Or.inr ((((hN₁pc.preimage_coe (hN₁s.trans hIX)).joinedIn _ hf₁N _ h1).mono
            (hsub N₁ hN₁s)).joined_subtype)
      right_bijective := DifferentialGeometry.Topology.bijective_fundamentalGroup_map_of_comp_right F₀ _ t₀ hF₀
        (pi1Bijective_liftTo (A ∪ V) V hVX f₀ (fun t => (hf₀ t).2) t₀ hb₀V)
      left_injective := injective_fundamentalGroup_map_of_comp_right F₀ _ t₀ hF₀.2
        ((pi1Injective_liftTo_iff (A ∪ V) A hAX f₀ (fun t => (hf₀ t).1) t₀).mpr (hi₀A.2 t₀))
      left_injective_far := injective_fundamentalGroup_map_of_comp_right F₁ _ t₀ hF₁
        ((pi1Injective_liftTo_iff (A ∪ V) A hAX f₁ (fun t => (hf₁ t).1) t₀).mpr (hi₁A.2 t₀))
      right_injective_far := injective_fundamentalGroup_map_of_comp_right F₁ _ t₀ hF₁
        ((pi1Injective_liftTo_iff (A ∪ V) V hVX f₁ (fun t => (hf₁ t).2) t₀).mpr (hi₁V.2 t₀)) }
  exact pi1Injective_of_preimage hAX hApc _ K.injective_fundamentalGroup_map_left

end DifferentialGeometry.Topology.VanKampen
