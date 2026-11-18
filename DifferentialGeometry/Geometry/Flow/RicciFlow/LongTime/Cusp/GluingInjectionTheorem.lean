module

public import DifferentialGeometry.Topology.Connected.ComponentIn
public import DifferentialGeometry.Topology.FundamentalGroup.GluingInjectionMain
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.VertexGroupInjective

@[expose] public section

set_option autoImplicit false

noncomputable section
open CategoryTheory DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.VanKampen
open scoped Topology ContinuousMap

universe u

namespace DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Topology.ThreeManifold.Seifert

attribute [local instance] TorusPresentation.locallyPathConnectedSpace_carrier

section Final
variable {W : CompactCarrier.{u}} {G : TorusPresentation W}

theorem cutOpen_empty_subset (K : Finset (Fin G.pairing.count)) :
    G.cutOpen ∅ ⊆ G.cutOpen K := fun _ hy =>
  G.mem_cutOpen.mpr fun k _ => G.mem_cutOpen.mp hy k (Finset.notMem_empty k)

theorem injective_component_inclusion {M : Type u} [TopologicalSpace M]
    [LocallyPathConnectedSpace M] {O : Set M} (hO : IsOpen O) (x : M) (hx : x ∈ O)
    (h : pathComponentIn O x ⊆ O) :
    Function.Injective (FundamentalGroup.map (inclusionMap h) ⟨x, mem_pathComponentIn_self hx⟩) := by
  refine injective_inclusion_of_isClopen h ?_ _
  refine isClopen_preimage_of_disjoint_open_cover (D := O \ pathComponentIn O x) (hO.pathComponentIn x)
    (DifferentialGeometry.Topology.isOpen_diff_pathComponentIn hO x) (fun y hy => ?_) ?_
  · by_cases hm : y ∈ pathComponentIn O x
    · exact Or.inl hm
    · exact Or.inr ⟨hy, hm⟩
  · rw [Set.disjoint_left]
    exact fun y hy hy' => hy'.2 hy

theorem injective_pieceComponent_of_seamLevelsInj (h0 : G.SeamLevelsInj ∅) (x : W.Carrier)
    (hx : x ∈ G.cutOpen ∅) (K : Finset (Fin G.pairing.count))
    (h : pathComponentIn (G.cutOpen ∅) x ⊆ G.cutOpen K) :
    Function.Injective (FundamentalGroup.map (inclusionMap h)
      ⟨x, mem_pathComponentIn_self hx⟩) := by
  induction K using Finset.induction_on with
  | empty => exact injective_component_inclusion (G.isOpen_cutOpen ∅) x hx h
  | insert j K hj ih =>
    have hKx : x ∈ G.cutOpen K := cutOpen_empty_subset K hx
    have hD0 : pathComponentIn (G.cutOpen ∅) x ⊆ pathComponentIn (G.cutOpen K) x :=
      (isPathConnected_pathComponentIn hx).subset_pathComponentIn (mem_pathComponentIn_self hx)
        ((pathComponentIn_subset).trans (cutOpen_empty_subset K))
    have hD0K : pathComponentIn (G.cutOpen ∅) x ⊆ G.cutOpen K :=
      hD0.trans pathComponentIn_subset
    have h1 := injective_inner_inclusion hD0 (pathComponentIn_subset : pathComponentIn
      (G.cutOpen K) x ⊆ G.cutOpen K) ⟨x, mem_pathComponentIn_self hx⟩ (ih hD0K)
    have h2 := step hj (G.seamLevelsInj_of_empty h0 K) x hKx
    exact injective_inclusion_trans hD0 _ ⟨x, mem_pathComponentIn_self hx⟩ h1 h2

theorem injective_subsetToAmbient_of_eq_univ {M : Type u} [TopologicalSpace M] {S S' : Set M}
    (hS : S ⊆ S') (hu : S' = Set.univ) (x : S)
    (h : Function.Injective (FundamentalGroup.map (inclusionMap hS) x)) :
    Function.Injective (FundamentalGroup.map (subsetToAmbient S) x) := by
  subst hu
  have hr : Function.Injective (FundamentalGroup.map
      (subsetToAmbient (Set.univ : Set M)) (inclusionMap hS x)) :=
    injective_fundamentalGroup_map_of_leftInverse (subsetToAmbient (Set.univ : Set M))
      (⟨fun y => ⟨y, trivial⟩, continuous_id.subtype_mk _⟩ : C(M, (Set.univ : Set M)))
      (fun z => Subtype.ext rfl) _
  have := hr.comp h
  rw [← MonoidHom.coe_comp, ← DifferentialGeometry.Topology.fundamentalGroup_map_comp] at this
  exact this

theorem injective_pieceComponent (hext : G.externalCount = 0)
    (hports : ∀ i, (G.pieceBoundaryTori i).incompressible) (x : G.cutOpen ∅) :
    Function.Injective (FundamentalGroup.map
      (subsetToAmbient (pathComponentIn (G.cutOpen ∅) (x : W.Carrier)))
      ⟨x, mem_pathComponentIn_self x.2⟩) := by
  have h0 := G.seamLevelsInj_empty hext hports
  have h := injective_pieceComponent_of_seamLevelsInj h0 (x : W.Carrier) x.2 Finset.univ
    (pathComponentIn_subset.trans (cutOpen_empty_subset Finset.univ))
  exact injective_subsetToAmbient_of_eq_univ _ G.cutOpen_univ _ h

end Final

end DifferentialGeometry.RicciFlow.LongTime
