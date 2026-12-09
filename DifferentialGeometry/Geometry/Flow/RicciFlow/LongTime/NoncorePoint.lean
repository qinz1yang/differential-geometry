module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BufferedRestart
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutReal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BlockCoreSlice
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.InteriorScaleMain
public import DifferentialGeometry.Topology.Embedding.DenseEmbedding

public section
section x_descaf_design_110_16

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

theorem mem_pieceInterior_of_dist {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (p : (D.component i).Carrier)
    (hp : ENNReal.ofReal 10 < distanceToBoundary (D.component i) h p) :
    p.val ∈ (D.carrier.pieceInterior (D.components.piece i) : Set D.carrier.Carrier) := by
  have hint : p ∈ (D.component i).model.interior (D.component i).Carrier :=
    mem_interior_of_edist_lt_distanceToBoundary h p p
      (by rw [riemannianEDistOf_self]; exact lt_trans (by simp) hp)
  exact ⟨p.2, (D.carrier.model.isInteriorPoint_iff_isInteriorPoint_val).mp hint⟩

theorem isOpen_image_cutInterior {M : ConnectedClosedOrientedManifold.{u} 3}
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

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem noncore_point_stage {K : ℕ} {cores : PersistentHyperbolicCores F K} {t : ℝ}
    (D : TruncatedCutData cores t) (ht : cores.start ≤ t)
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
      (isOpen_image_cutInterior dec (dec.carrier.pieceInterior _).isOpen (fun x hx => hx.2))
  have hy : ((cutPieceMap dec i p).val : (postStage F.observation t).Carrier) ∈
      (fun x => ((dec.reconstruction.val (dec.boundary.quotientMap x)).val :
        (postStage F.observation t).Carrier)) ''
        (dec.carrier.pieceInterior (dec.components.piece i) : Set _) :=
    ⟨p.val, mem_pieceInterior_of_dist dec i g' p hp, rfl⟩
  have hd : Disjoint ((fun x => ((dec.reconstruction.val (dec.boundary.quotientMap x)).val :
      (postStage F.observation t).Carrier)) ''
        (dec.carrier.pieceInterior (dec.components.piece i) : Set _))
      (corePhi D ht c '' ((D.truncation c).core.interior : Set _)) := hnc c
  have key := not_mem_open_of_disjoint_dense
    (S := ((D.truncation c).core.interior : Set _))
    (ModelWithCorners.dense_interior (I := (D.truncation c).core.model)
      (M := (D.truncation c).core.Carrier))
    (corePhi_continuous D ht hdom c) hU hd x
  apply key
  have hzy' : corePhi D ht c x = (cutPieceMap dec i p).val := hzy
  rw [hzy']
  exact hy

end DifferentialGeometry.RicciFlow.LongTime
end
end x_descaf_design_110_16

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

theorem noncore_point {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {K : ℕ} (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) :
    ∀ (T : ℝ) (hT : B.start ≤ T) (level : ℕ → ℝ) (two_le : ∀ j, 2 ≤ level j)
      (hball : ∀ j, ⌈(B.restart T hT).start⌉₊ ≤ j → ∀ i (q : Fin (base i).count) (p : CuspHalfSpace),
        p.2.val 0 ≤ level j + 200 →
          (base i).cuspMap q p ∈ riemannianBallOf ((B.restart T hT).model i).metric ((B.restart T hT).model i).basepoint
            (2 * ((B.restart T hT).accuracy (slices j).time)⁻¹))
      (_hcore : ∀ j, ⌈(B.restart T hT).start⌉₊ ≤ j → ∀ i : Fin (B.restart T hT).count,
        Set.range (trunc (B.restart T hT) base level two_le j i).inclusion ⊆
          riemannianBallOf ((B.restart T hT).model i).metric ((B.restart T hT).model i).basepoint
            ((B.restart T hT).accuracy (slices j).time)⁻¹)
      ,
      (∀ j, (B.accuracy (slices j).time)⁻¹ / 2 ≤ level j) →
      (∀ j, ⌈(B.restart T hT).start⌉₊ ≤ j → ∀ i : Fin (B.restart T hT).count,
        riemannianClosedBallOf ((B.restart T hT).model i).metric
            ((B.restart T hT).model i).basepoint
            (((B.restart T hT).accuracy (slices j).time)⁻¹ / 2) ⊆
          interior (Set.range (trunc (B.restart T hT) base level two_le j i).inclusion)) →
      ∀ j (hj : ⌈(B.restart T hT).start⌉₊ ≤ j)
      (C : ConnectedComponents (slices j).stage.Carrier)
      (i : Fin (realDec (B.restart T hT) base level two_le slices htimes hball j C).components.count),
        (∀ c : Fin (B.restart T hT).count,
          Disjoint
            ((fun x => (((realDec (B.restart T hT) base level two_le slices htimes hball j C).reconstruction.val
                ((realDec (B.restart T hT) base level two_le slices htimes hball j C).boundary.quotientMap x)).val :
                  (slices j).stage.Carrier)) ''
              ((realDec (B.restart T hT) base level two_le slices htimes hball j C).carrier.pieceInterior
                ((realDec (B.restart T hT) base level two_le slices htimes hball j C).components.piece i) :
                  Set _))
            ((fun x => sliceCast (slices j)
                ((B.restart T hT).toCores.map c (slices j).time (ceil_le_time (B.restart T hT) slices htimes j hj)
                  ((trunc (B.restart T hT) base level two_le j c).inclusion x))) ''
              ((trunc (B.restart T hT) base level two_le j c).core.interior : Set _))) →
        ∀ p : ((realDec (B.restart T hT) base level two_le slices htimes hball j C).component i).Carrier,
          ENNReal.ofReal 10 <
            distanceToBoundary ((realDec (B.restart T hT) base level two_le slices htimes hball j C).component i)
              (Metric.Pullback.cutMetric ((slices j).componentMetric C)
                (realDec (B.restart T hT) base level two_le slices htimes hball j C) i) p →
          ((cutPieceMap (realDec (B.restart T hT) base level two_le slices htimes hball j C) i p).val :
              (slices j).stage.Carrier) ∉
            sliceCast (slices j) '' ⋃ c : Fin (B.restart T hT).count,
              (B.restart T hT).map c (slices j).time (ceil_le_time (B.restart T hT) slices htimes j hj) ''
                Set.range (trunc (B.restart T hT) base level two_le j c).inclusion
 := by
  intro T hT level two_le hball hcore _ _ j hj C i hnc p hp
  exact noncore_point_stage
    (TruncatedCutData.ofBuffered (B.restart T hT)
      (ceil_le_time (B.restart T hT) slices htimes j hj) base (level j) (two_le j)
      (hball j hj))
    (ceil_le_time (B.restart T hT) slices htimes j hj)
    (hdom_ofBuffered (B.restart T hT) base level two_le slices htimes hball hcore j hj)
    (postStage_eq_sliceStage (slices j)) C
    (realDec (B.restart T hT) base level two_le slices htimes hball j C) i hnc
    (Metric.Pullback.cutMetric ((slices j).componentMetric C)
      (realDec (B.restart T hT) base level two_le slices htimes hball j C) i) p hp

end DifferentialGeometry.RicciFlow.LongTime
