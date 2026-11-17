module

public import DifferentialGeometry.Topology.FundamentalGroup.Retraction
public import DifferentialGeometry.Topology.FundamentalGroup.BasedMapComposition
public import DifferentialGeometry.Topology.Manifold.Collar.CarrierInteriorPush
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.VertexGroupInjective

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology ContinuousMap

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert
open DifferentialGeometry.Topology.ThreeManifold.Seifert

variable {W : CompactCarrier.{u}} (G : TorusPresentation W)

def cutMapC : C(G.cutCarrier.Carrier, W.Carrier) :=
  ⟨G.cutMap, (G.reconstruction.continuous.comp G.pairing.quotientMap.continuous)⟩

def pieceMapC (i : Fin G.components.count) : C(↥(G.components.piece i), W.Carrier) :=
  (cutMapC G).comp ⟨Subtype.val, continuous_subtype_val⟩

variable {G}

theorem interiorImage_eq_cutOpen (hext : G.externalCount = 0) :
    (G.interiorImage : Set W.Carrier) = G.cutOpen ∅ := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := G.interiorDiffeomorph.surjective ⟨y, hy⟩
    have h : y = G.cutMap x.val := by
      have := congrArg Subtype.val hx
      exact this.symm.trans (G.interior_map x)
    rw [h]
    exact G.cutMap_mem_cutOpen_empty x.2
  · exact fun hy => G.mem_interiorImage hext hy

theorem injective_pieceMapC (hext : G.externalCount = 0)
    (hports : ∀ i, (G.pieceBoundaryTori i).incompressible) (i : Fin G.components.count)
    (x : G.components.piece i) :
    Function.Injective (FundamentalGroup.map (pieceMapC G i) x) := by
  obtain ⟨r, hr, ⟨H⟩⟩ := DifferentialGeometry.Topology.Manifold.exists_inward_homotopy (G.pieceBoundaryTori i)
    (G.pieceBoundaryTori_image i)
  have hr' : ∀ p, (r p).val ∈ G.cutCarrier.interior := fun p =>
    (G.cutCarrier.model.isInteriorPoint_iff_isInteriorPoint_val (u := G.components.piece i)).mp
      (hr p)
  let ρ : C(↥(G.components.piece i), G.cutCarrier.pieceInterior (G.components.piece i)) :=
    ⟨fun p => ⟨(r p).val, (r p).2, hr' p⟩, by fun_prop⟩
  let ι : C(G.cutCarrier.pieceInterior (G.components.piece i), ↥(G.components.piece i)) :=
    ⟨fun y => ⟨y.1, y.2.1⟩, by fun_prop⟩
  have hιρ : ι.comp ρ = r := ContinuousMap.ext fun _ => rfl
  have hid : Function.Injective (FundamentalGroup.map
      (ContinuousMap.id (↥(G.components.piece i))) x) :=
    injective_fundamentalGroup_map_of_leftInverse _ (ContinuousMap.id _) (fun _ => rfl) x
  have hrinj : Function.Injective (FundamentalGroup.map r x) :=
    (DifferentialGeometry.Topology.homotopic_injective_iff _ _ H x).mp hid
  have hρ : Function.Injective (FundamentalGroup.map ρ x) := by
    apply DifferentialGeometry.Topology.injective_inner_of_composite ρ ι x
    rw [hιρ]
    exact hrinj
  have hint := G.injective_pieceInterior_of_ports hext hports i (ρ x)
  have hcomp : Function.Injective (FundamentalGroup.map
      ((G.pieceInteriorToCarrier i).comp ρ) x) := by
    rw [DifferentialGeometry.Topology.fundamentalGroup_map_comp, MonoidHom.coe_comp]
    exact hint.comp hρ
  have he : (G.pieceInteriorToCarrier i).comp ρ = (pieceMapC G i).comp r :=
    ContinuousMap.ext fun _ => rfl
  rw [he] at hcomp
  let hF : ((pieceMapC G i).comp (ContinuousMap.id _)).Homotopy ((pieceMapC G i).comp r) :=
    { toFun := fun y => pieceMapC G i (H y)
      continuous_toFun := (pieceMapC G i).continuous.comp H.continuous
      map_zero_left := fun p => congrArg (pieceMapC G i) (H.apply_zero p)
      map_one_left := fun p => congrArg (pieceMapC G i) (H.apply_one p) }
  have := (DifferentialGeometry.Topology.homotopic_injective_iff _ _ hF x).mpr hcomp
  rwa [ContinuousMap.comp_id] at this

open Classical in
def pieceRetraction (i : Fin G.components.count) (z : ↥(G.components.piece i)) :
    C(G.cutCarrier.Carrier, ↥(G.components.piece i)) := by
  refine ⟨fun y => ⟨if y ∈ (G.components.piece i : Set G.cutCarrier.Carrier) then y else z.val,
    ?_⟩, ?_⟩
  · split_ifs with hy
    exacts [hy, z.2]
  · refine Continuous.subtype_mk (Continuous.if (fun a ha => ?_) continuous_id continuous_const) _
    have hcl : IsClopen (G.components.piece i : Set G.cutCarrier.Carrier) :=
      ⟨G.components.closed i, (G.components.piece i).isOpen⟩
    rw [show {y : G.cutCarrier.Carrier | y ∈ (G.components.piece i : Set G.cutCarrier.Carrier)} =
      (G.components.piece i : Set G.cutCarrier.Carrier) from rfl, hcl.frontier_eq] at ha
    exact absurd ha (Set.notMem_empty _)

open Classical in
theorem injective_cutMap (hext : G.externalCount = 0)
    (hports : ∀ i, (G.pieceBoundaryTori i).incompressible) (x : G.cutCarrier.Carrier) :
    Function.Injective (FundamentalGroup.map (cutMapC G) x) := by
  obtain ⟨i, hi⟩ : ∃ i, x ∈ G.components.piece i := by
    have := G.components.covers
    have hx : x ∈ ⋃ i, (G.components.piece i : Set G.cutCarrier.Carrier) := this ▸ Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, hi⟩
  let v : C(↥(G.components.piece i), G.cutCarrier.Carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let z : ↥(G.components.piece i) := ⟨x, hi⟩
  have hr : Function.LeftInverse (pieceRetraction (G := G) i z) v := fun p => by
    apply Subtype.ext
    change (if p.val ∈ (G.components.piece i : Set G.cutCarrier.Carrier) then p.val else z.val) = p.val
    exact ite_eq_left p.2
  have hcl : IsClopen (G.components.piece i : Set G.cutCarrier.Carrier) :=
    ⟨G.components.closed i, (G.components.piece i).isOpen⟩
  have hsurj : Function.Surjective (FundamentalGroup.map v z) :=
    surjective_fundamentalGroup_map_of_clopen_retract v (pieceRetraction (G := G) i z) hr _ hcl
      (fun y hy => by
        change (if y ∈ (G.components.piece i : Set G.cutCarrier.Carrier) then y else z.val) = y
        exact ite_eq_left hy) z hi
  exact injective_fundamentalGroup_map_of_comp_right v (cutMapC G) z hsurj
    (injective_pieceMapC hext hports i z)

end DifferentialGeometry.Topology.ThreeManifold.Seifert
