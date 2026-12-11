module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveTerminal
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.LinearSeams
public import DifferentialGeometry.Topology.FundamentalGroup.BasedMapComposition
public import DifferentialGeometry.Topology.FundamentalGroup.Retraction
public import DifferentialGeometry.Topology.Manifold.Collar.CarrierInteriorPush
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.VertexGroupInjective
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveMergeLedgerKept
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.UnionGeometry
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs

@[expose] public section

section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology ContinuousMap

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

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

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

end

end

section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology (componentCarrier)
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusPresentation

variable {W : CompactCarrier.{u}} (T : TorusPresentation W)
  (S : Finset (Fin T.components.count)) (K : Finset (Fin T.pairing.count))
  (hK : ∀ k ∈ K, T.leftPiece k ∈ S ∧ T.rightPiece k ∈ S)
  (hext : ∀ i, T.externalPiece i ∉ S) (hk : T.cutCarrier.kind = .withBoundary)
  (hconn : IsConnected ((T.restrictAlongCarrier S K hK hext).interior :
    Set (T.restrictAlongPairing S K hK).QuotientSpace))
  {i : Fin T.components.count} (hi : i ∉ S)

def relativeKeptInteriorDiffeomorph :
    T.cutCarrier.pieceInterior (T.components.piece i) ≃ₘ⟮T.cutCarrier.model,
      (T.contractAlong S K hK hext hk hconn).cutCarrier.model⟯
      (T.contractAlong S K hK hext hk hconn).cutCarrier.pieceInterior
        ((T.contractAlong S K hK hext hk hconn).components.piece
          (T.contractAlongKeptIndex S K hK hext hk hconn hi)) := by
  let U := T.contractAlong S K hK hext hk hconn
  let j := T.contractAlongKeptIndex S K hK hext hk hconn hi
  let C := componentCarrier T.cutCarrier T.components i
  let D := componentCarrier U.cutCarrier U.components j
  let e := T.contractAlongKeptDiffeomorph S K hK hext hk hconn hi
  let et : (⊤ : TopologicalSpace.Opens C.Carrier) ≃ₘ⟮C.model, D.model⟯
      (⊤ : TopologicalSpace.Opens D.Carrier) :=
    (DifferentialGeometry.Manifold.topOpensDiffeomorph (I := C.model) C.Carrier).trans
      (e.trans (DifferentialGeometry.Manifold.topOpensDiffeomorph (I := D.model) D.Carrier).symm)
  exact (componentInteriorDiffeomorph T.cutCarrier T.components i).symm.trans
    ((pieceInteriorCongr et).trans (componentInteriorDiffeomorph U.cutCarrier U.components j))

def relativeKeptGeometry (g : T.cutCarrier.InteriorGeometry (T.components.piece i)) :
    (T.contractAlong S K hK hext hk hconn).cutCarrier.InteriorGeometry
      ((T.contractAlong S K hK hext hk hconn).components.piece
        (T.contractAlongKeptIndex S K hK hext hk hconn hi)) :=
  transportInteriorGeometry (T.relativeKeptInteriorDiffeomorph S K hK hext hk hconn hi).symm g

theorem relativeKeptGeometry_model
    (g : T.cutCarrier.InteriorGeometry (T.components.piece i)) :
    letI := Manifold.interiorChartedSpace T.cutCarrier.model ∞
      (M := T.cutCarrier.pieceInterior (T.components.piece i))
    letI := Manifold.interiorIsManifold T.cutCarrier.model ∞
      (M := T.cutCarrier.pieceInterior (T.components.piece i))
    letI := Manifold.interiorChartedSpace
      (T.contractAlong S K hK hext hk hconn).cutCarrier.model ∞
      (M := (T.contractAlong S K hK hext hk hconn).cutCarrier.pieceInterior
        ((T.contractAlong S K hK hext hk hconn).components.piece
          (T.contractAlongKeptIndex S K hK hext hk hconn hi)))
    letI := Manifold.interiorIsManifold
      (T.contractAlong S K hK hext hk hconn).cutCarrier.model ∞
      (M := (T.contractAlong S K hK hext hk hconn).cutCarrier.pieceInterior
        ((T.contractAlong S K hK hext hk hconn).components.piece
          (T.contractAlongKeptIndex S K hK hext hk hconn hi)))
    (T.relativeKeptGeometry S K hK hext hk hconn hi g).model = g.model := rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusPresentation

end

end

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace TorusPresentation

variable {Q : ConnectedClosedOrientedManifold.{u} 3}
  (T : TorusPresentation (Geometrization.carrier Q)) (j : Fin T.pairing.count)
  (PL : SolidTorusPiece T (T.leftPiece j)) (PR : SolidTorusPiece T (T.rightPiece j))

include PL PR

theorem mem_seamPair_of_solidSides (i : Fin T.components.count) : i ∈ T.seamPair j := by
  classical
  have hsideL := PL.subsingleton_ownedSide
  have hsideR := PR.subsingleton_ownedSide
  have hL : T.leftPiece j ∈ T.seamPair j := by simp [seamPair]
  have hR : T.rightPiece j ∈ T.seamPair j := by simp [seamPair]
  refine T.mem_of_not_isCrossing (T.seamPair j) ⟨T.leftPiece j, hL⟩ (fun k hk => ?_) i
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [seamPair, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with he | he
    · have hs := congrArg Subtype.val (hsideL.elim
        (⟨.inl k, he⟩ : T.OwnedSide (T.leftPiece j)) ⟨.inl j, rfl⟩)
      obtain rfl : k = j := Sum.inl_injective hs
      exact h2 hR
    · have hs := congrArg Subtype.val (hsideR.elim
        (⟨.inl k, he⟩ : T.OwnedSide (T.rightPiece j)) ⟨.inr (.inl j), rfl⟩)
      exact Sum.inl_ne_inr hs
  · simp only [seamPair, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with he | he
    · have hs := congrArg Subtype.val (hsideL.elim
        (⟨.inr (.inl k), he⟩ : T.OwnedSide (T.leftPiece j)) ⟨.inl j, rfl⟩)
      exact Sum.inr_ne_inl hs
    · have hs := congrArg Subtype.val (hsideR.elim
        (⟨.inr (.inl k), he⟩ : T.OwnedSide (T.rightPiece j)) ⟨.inr (.inl j), rfl⟩)
      obtain rfl : k = j := Sum.inl_injective (Sum.inr_injective hs)
      exact h2 hL

theorem components_count_of_solidSides : T.components.count = 2 := by
  classical
  have hAll : T.seamPair j = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (T.mem_seamPair_of_solidSides j PL PR)
  have hc := congrArg Finset.card hAll
  simpa only [seamPair, Finset.card_pair (T.leftPiece_ne_rightPiece j PL),
    Finset.card_univ, Fintype.card_fin] using hc.symm

theorem all_seams_eq_of_solidSides (k : Fin T.pairing.count) : k = j := by
  have hsideL := PL.subsingleton_ownedSide
  have hsideR := PR.subsingleton_ownedSide
  have hk := T.mem_seamPair_of_solidSides j PL PR (T.leftPiece k)
  simp only [seamPair, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with he | he
  · exact Sum.inl_injective (congrArg Subtype.val (hsideL.elim
      (⟨.inl k, he⟩ : T.OwnedSide (T.leftPiece j)) ⟨.inl j, rfl⟩))
  · exact (Sum.inl_ne_inr (congrArg Subtype.val (hsideR.elim
      (⟨.inl k, he⟩ : T.OwnedSide (T.rightPiece j)) ⟨.inr (.inl j), rfl⟩))).elim

private theorem pairing_count_of_solidSides : T.pairing.count = 1 := by
  let : Subsingleton (Fin T.pairing.count) := ⟨fun k k' =>
    (T.all_seams_eq_of_solidSides j PL PR k).trans
      (T.all_seams_eq_of_solidSides j PL PR k').symm⟩
  have hc := (Fintype.card_le_one_iff_subsingleton (α := Fin T.pairing.count)).mpr
    inferInstance
  rw [Fintype.card_fin] at hc
  have hp := j.pos
  omega

end TorusPresentation

namespace ElementaryPresentation

variable {Q : ConnectedClosedOrientedManifold.{u} 3}
  (E : ElementaryPresentation (Geometrization.carrier Q)) {j : Fin E.toTorus.pairing.count}
  (hL : E.kind (E.toTorus.leftPiece j) = 1) (hR : E.kind (E.toTorus.rightPiece j) = 1)

include hL hR in
theorem kind_eq_one_of_solidSides (i : Fin E.toTorus.components.count) : E.kind i = 1 := by
  have hi := E.toTorus.mem_seamPair_of_solidSides j (E.pieceOfKind hL) (E.pieceOfKind hR) i
  simp only [TorusPresentation.seamPair, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact hL
  · exact hR

def solidPiecesOfSolidSides (i : Fin E.toTorus.components.count) : SolidTorusPiece E.toTorus i :=
  E.pieceOfKind (E.kind_eq_one_of_solidSides hL hR i)

include hL hR in
theorem genusOne_counts_of_solidSides : E.toTorus.components.count = 2 ∧ E.complexity = 1 :=
  ⟨E.toTorus.components_count_of_solidSides j (E.pieceOfKind hL) (E.pieceOfKind hR),
    E.toTorus.pairing_count_of_solidSides j (E.pieceOfKind hL) (E.pieceOfKind hR)⟩

end ElementaryPresentation

theorem delta_smul_fiber_meridian (A : GL (Fin 2) ℤ) :
    DehnFilling.PrimitiveSlope.delta (A • fiberSlope) meridianSlope =
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1).natAbs := by
  simp [meridianSlope, fiberSlope, DehnFilling.PrimitiveSlope.smul_mk, DehnFilling.PrimitiveSlope.delta_mk,
    DehnFilling.smulVec, DifferentialGeometry.Topology.FundamentalGroup.slopeDet]

theorem delta_smul_meridian_meridian (A : GL (Fin 2) ℤ) :
    DehnFilling.PrimitiveSlope.delta (A • meridianSlope) meridianSlope =
      ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0).natAbs := by
  simp [meridianSlope, DehnFilling.PrimitiveSlope.smul_mk, DehnFilling.PrimitiveSlope.delta_mk, DehnFilling.smulVec, DifferentialGeometry.Topology.FundamentalGroup.slopeDet]

namespace ElementaryPresentation

variable {W : CompactCarrier.{u}} (E : ElementaryPresentation W)
  (j : Fin E.toTorus.pairing.count)

theorem lensDistance_eq_one_of_zero_fillingDistance (h0 : E.fillingDistance j true = 0) :
    DehnFilling.PrimitiveSlope.delta (torusUnit (E.toTorus.pairing.matching j) • meridianSlope)
      meridianSlope = 1 := by
  change DehnFilling.PrimitiveSlope.delta (torusUnit (E.toTorus.pairing.matching j) • meridianSlope)
    fiberSlope = 0 at h0
  have he := (DehnFilling.PrimitiveSlope.delta_eq_zero_iff _ _).mp h0
  rw [he]
  decide

end ElementaryPresentation

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
