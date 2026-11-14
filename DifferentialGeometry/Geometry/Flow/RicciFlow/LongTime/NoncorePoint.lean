module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BufferedRestart
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutReal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NoncorePointBase

@[expose] public section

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
