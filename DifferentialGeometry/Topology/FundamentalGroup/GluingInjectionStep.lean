module

public import DifferentialGeometry.Topology.FundamentalGroup.GluingInjectionCore

@[expose] public section

set_option autoImplicit false

noncomputable section
open CategoryTheory DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.VanKampen
open scoped Topology ContinuousMap

universe u

open DifferentialGeometry.RicciFlow.LongTime (injective_iff_homeo2 inclusionInjective)

namespace DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.Seifert

section Steps
variable {M : Type u} [TopologicalSpace M]

theorem injective_inclusionMap_iff_injective_subsetToAmbient (X S : Set M) (h : S ⊆ X) (y : S) :
    Function.Injective (FundamentalGroup.map (inclusionMap h) y) ↔
      Function.Injective (FundamentalGroup.map
        (subsetToAmbient (Subtype.val ⁻¹' S : Set X)) ((preimageValHomeo X S h).symm y)) :=
  injective_iff_homeo2 (preimageValHomeo X S h).symm (Homeomorph.refl _) (inclusionMap h)
    (subsetToAmbient (Subtype.val ⁻¹' S : Set X)) (fun _ => rfl) y

theorem IncInj.union_of_amalgam {A V : Set M} (hA : IsOpen A) (hV : IsOpen V)
    (hApc : IsPathConnected A) (hVpc : IsPathConnected V) (hAVpc : IsPathConnected (A ∩ V))
    (f : C(Torus, M)) (hf : ∀ t, f t ∈ A ∩ V) (t₀ : Torus)
    (hsurj : Function.Surjective (FundamentalGroup.map (toSubset f (A ∩ V) hf) t₀))
    (hfA : InjInto A f) (hfV : InjInto V f) :
    inclusionInjective (Set.subset_union_left : A ⊆ A ∪ V) ∧
      inclusionInjective (Set.subset_union_right : V ⊆ A ∪ V) := by
  rcases pi1Injective_union_of_amalgam hA hV hApc hVpc hAVpc f hf t₀ hsurj hfA hfV with
    ⟨⟨hleft, hiLeft⟩, ⟨hright, hiRight⟩⟩
  have hleft' : hleft = (Set.subset_union_left : A ⊆ A ∪ V) := Subsingleton.elim _ _
  have hright' : hright = (Set.subset_union_right : V ⊆ A ∪ V) := Subsingleton.elim _ _
  have hmapLeft : pi1InclusionMap (Set.subset_union_left : A ⊆ A ∪ V) =
      inclusionMap (Set.subset_union_left : A ⊆ A ∪ V) := rfl
  have hmapRight : pi1InclusionMap (Set.subset_union_right : V ⊆ A ∪ V) =
      inclusionMap (Set.subset_union_right : V ⊆ A ∪ V) := rfl
  constructor
  · intro x
    rw [hleft'] at hiLeft
    rw [← hmapLeft]
    exact hiLeft x
  · intro x
    rw [hright'] at hiRight
    rw [← hmapRight]
    exact hiRight x

theorem IncInj.union_of_hnn {A V N₀ N₁ : Set M} (hA : IsOpen A) (hV : IsOpen V)
    (hApc : IsPathConnected A) (hVpc : IsPathConnected V) (hN : A ∩ V = N₀ ∪ N₁)
    (hN₀ : IsOpen N₀) (hN₁ : IsOpen N₁) (hdisj : Disjoint N₀ N₁)
    (hN₀pc : IsPathConnected N₀) (hN₁pc : IsPathConnected N₁) (f₀ f₁ : C(Torus, M))
    (hf₀ : ∀ t, f₀ t ∈ A ∩ V) (hf₁ : ∀ t, f₁ t ∈ A ∩ V) (t₀ : Torus) (hf₀N : f₀ t₀ ∈ N₀)
    (hf₁N : f₁ t₀ ∈ N₁)
    (hb₀ : Function.Bijective (FundamentalGroup.map (toSubset f₀ (A ∩ V) hf₀) t₀))
    (hb₀V : Function.Bijective (FundamentalGroup.map (toSubset f₀ V (fun t => (hf₀ t).2)) t₀))
    (hs₁ : Function.Surjective (FundamentalGroup.map (toSubset f₁ (A ∩ V) hf₁) t₀))
    (hi₁V : InjInto V f₁) (hi₀A : InjInto A f₀) (hi₁A : InjInto A f₁) :
    inclusionInjective (Set.subset_union_left : A ⊆ A ∪ V) := by
  obtain ⟨h, hi⟩ := pi1Injective_union_of_hnn hA hV hApc hVpc hN hN₀ hN₁ hdisj hN₀pc
    hN₁pc f₀ f₁ hf₀ hf₁ t₀ hf₀N hf₁N hb₀ hb₀V hs₁ hi₁V hi₀A hi₁A
  have h' : h = (Set.subset_union_left : A ⊆ A ∪ V) := Subsingleton.elim _ _
  have hmap : pi1InclusionMap (Set.subset_union_left : A ⊆ A ∪ V) =
    inclusionMap (Set.subset_union_left : A ⊆ A ∪ V) := rfl
  intro x
  rw [h'] at hi
  rw [← hmap]
  exact hi x

end Steps

end DifferentialGeometry.Topology
