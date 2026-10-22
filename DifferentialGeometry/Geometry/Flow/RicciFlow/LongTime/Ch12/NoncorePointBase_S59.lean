import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.LateCutAssemblyReal_S31
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.InteriorScaleMain
import DifferentialGeometry.Topology.Manifold.InteriorBoundary

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry.Hyperbolic Set
open DifferentialGeometry.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

theorem mem_pieceInterior_of_dist_S59 {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (p : (D.component i).Carrier)
    (hp : ENNReal.ofReal 10 < distanceToBoundary (D.component i) h p) :
    p.val ∈ (D.carrier.pieceInterior (D.components.piece i) : Set D.carrier.Carrier) := by
  have hint : p ∈ (D.component i).model.interior (D.component i).Carrier :=
    mem_interior_of_edist_lt_distanceToBoundary h p p
      (by rw [riemannianEDistOf_self]; exact lt_trans (by simp) hp)
  exact ⟨p.2, (D.carrier.model.isInteriorPoint_iff_isInteriorPoint_val).mp hint⟩

theorem isOpen_image_cutInterior_S59 {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) {O : Set D.carrier.Carrier} (hO : IsOpen O)
    (hOI : O ⊆ D.carrier.interior) :
    IsOpen ((fun x => D.reconstruction.val (D.boundary.quotientMap x)) '' O) := by
  let := D.reconstructionAtlas.charts
  let := D.reconstructionAtlas.smooth
  have heq : (fun x => D.reconstruction.val (D.boundary.quotientMap x)) '' O =
      D.reconstruction.val '' (Subtype.val '' (D.reconstructionAtlas.interiorDiffeomorph ''
        (Subtype.val ⁻¹' O))) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨_, ⟨D.reconstructionAtlas.interiorDiffeomorph ⟨x, hOI hx⟩,
        ⟨⟨x, hOI hx⟩, hx, rfl⟩, rfl⟩, ?_⟩
      exact congrArg D.reconstruction.val (D.reconstructionAtlas.interior_map ⟨x, hOI hx⟩)
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x.val, hx, (congrArg D.reconstruction.val (D.reconstructionAtlas.interior_map x)).symm⟩
  rw [heq]
  exact D.reconstruction.val.toHomeomorph.isOpenMap _
    (D.reconstructionAtlas.interiorImage.isOpen.isOpenMap_subtype_val _
      (D.reconstructionAtlas.interiorDiffeomorph.toHomeomorph.isOpenMap _
        (hO.preimage continuous_subtype_val)))

theorem not_mem_open_of_disjoint_dense_S59 {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z]
    {S : Set A} (hS : Dense S) {f : A → Z} (hf : Continuous f) {U : Set Z} (hU : IsOpen U)
    (hd : Disjoint U (f '' S)) (a : A) : f a ∉ U := by
  intro ha
  obtain ⟨x, hxU, hxS⟩ := hS.inter_open_nonempty (f ⁻¹' U) (hU.preimage hf) ⟨a, ha⟩
  exact Set.disjoint_left.mp hd hxU ⟨x, hxS, rfl⟩

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem noncore_point_stage_S59 {K : ℕ} {cores : PersistentHyperbolicCores F K} {t : ℝ}
    (D : TruncatedCutData_IF4 cores t) (ht : cores.start ≤ t)
    (hdom : ∀ i, range (D.truncation i).inclusion ⊆
      (cores.domain i t : Set (cores.model i).Carrier))
    {Q : OrientedThreeStage.{u}} (h : postStage F.observation t = Q)
    (C : ConnectedComponents Q.Carrier)
    (dec : TorusDecomposition (Q.toClosedOrientedManifold.component C))
    (i : Fin dec.components.count)
    (hnc : ∀ c : Fin cores.count,
      Disjoint
        ((fun x => ((dec.reconstruction.val (dec.boundary.quotientMap x)).val : Q.Carrier)) ''
          (dec.carrier.pieceInterior (dec.components.piece i) : Set _))
        ((fun x => cast (congrArg (fun Q : OrientedThreeStage.{u} => Q.Carrier) h)
            (cores.map c t ht ((D.truncation c).inclusion x))) ''
          ((D.truncation c).core.interior : Set _)))
    (g' : SmoothRiemannianMetric (dec.component i).model (dec.component i).Carrier)
    (p : (dec.component i).Carrier)
    (hp : ENNReal.ofReal 10 < distanceToBoundary (dec.component i) g' p) :
    ((cutPieceMap dec i p).val : Q.Carrier) ∉
      cast (congrArg (fun Q : OrientedThreeStage.{u} => Q.Carrier) h) '' ⋃ c : Fin cores.count,
        cores.map c t ht '' Set.range (D.truncation c).inclusion := by
  subst h
  rintro ⟨z, hz, hzy⟩
  obtain ⟨c, hc⟩ := mem_iUnion.mp hz
  obtain ⟨w, ⟨x, rfl⟩, rfl⟩ := hc
  have hU : IsOpen ((fun x => ((dec.reconstruction.val (dec.boundary.quotientMap x)).val :
      (postStage F.observation t).Carrier)) ''
        (dec.carrier.pieceInterior (dec.components.piece i) : Set _)) := by
    have himg : (fun x => ((dec.reconstruction.val (dec.boundary.quotientMap x)).val :
        (postStage F.observation t).Carrier)) ''
          (dec.carrier.pieceInterior (dec.components.piece i) : Set _) =
        Subtype.val '' ((fun x => dec.reconstruction.val (dec.boundary.quotientMap x)) ''
          (dec.carrier.pieceInterior (dec.components.piece i) : Set _)) :=
      (Set.image_image Subtype.val (fun x => dec.reconstruction.val (dec.boundary.quotientMap x))
        _).symm
    rw [himg]
    exact ((postStage F.observation t).toClosedOrientedManifold.componentOpen C).isOpen.isOpenMap_subtype_val _
      (isOpen_image_cutInterior_S59 dec (dec.carrier.pieceInterior _).isOpen (fun x hx => hx.2))
  have hy : ((cutPieceMap dec i p).val : (postStage F.observation t).Carrier) ∈
      (fun x => ((dec.reconstruction.val (dec.boundary.quotientMap x)).val :
        (postStage F.observation t).Carrier)) ''
        (dec.carrier.pieceInterior (dec.components.piece i) : Set _) :=
    ⟨p.val, mem_pieceInterior_of_dist_S59 dec i g' p hp, rfl⟩
  have hd : Disjoint ((fun x => ((dec.reconstruction.val (dec.boundary.quotientMap x)).val :
      (postStage F.observation t).Carrier)) ''
        (dec.carrier.pieceInterior (dec.components.piece i) : Set _))
      (corePhi_S28 D ht c '' ((D.truncation c).core.interior : Set _)) := hnc c
  have key := not_mem_open_of_disjoint_dense_S59
    (S := ((D.truncation c).core.interior : Set _))
    (ModelWithCorners.dense_interior (I := (D.truncation c).core.model)
      (M := (D.truncation c).core.Carrier))
    (corePhi_continuous_S28 D ht hdom c) hU hd x
  apply key
  have hzy' : corePhi_S28 D ht c x = (cutPieceMap dec i p).val := hzy
  rw [hzy']
  exact hy

end DifferentialGeometry.RicciFlow.LongTime
