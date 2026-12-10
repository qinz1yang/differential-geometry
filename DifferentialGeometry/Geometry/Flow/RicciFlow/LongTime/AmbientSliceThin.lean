module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutFamilyOfCoresConstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NearlyCuspidalBoundary
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NoncorePoint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OuterThinAmbient
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OuterThinAmbientTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThinAlternativesFinite

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic Set
open DifferentialGeometry.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem volumeCollapsed_of_post {Q : EventData.OrientedThreeStage.{u}} (t : ℝ)
    (h : postStage F.observation t = Q) (m : Q.Metric)
    (hm : HEq (postMetric F.observation t) m) (hp : 0 < t⁻¹) (w : ℝ)
    (S : Set (postStage F.observation t).Carrier)
    (hS : ∀ x, x ∉ S → volumeCollapsedAtCurvatureScale
      (scaleMetric t⁻¹ hp (postMetric F.observation t)) w x)
    (y : Q.Carrier) (hy : y ∉ cast (congrArg (fun Q : EventData.OrientedThreeStage.{u} => Q.Carrier) h) '' S) :
    volumeCollapsedAtCurvatureScale (scaleMetric t⁻¹ hp m) w y := by
  subst h
  obtain rfl := eq_of_heq hm
  exact hS y (fun hyS => hy ⟨y, hyS, rfl⟩)

theorem volumeCollapsed_component (s : RegularSlice F.observation)
    (C : ConnectedComponents s.stage.Carrier) (w : ℝ)
    (x : (s.stage.toClosedOrientedManifold.component C).Carrier)
    (hx : volumeCollapsedAtCurvatureScale s.normalizedMetric w x.val) :
    volumeCollapsedAtCurvatureScale (s.componentMetric C) w x := by
  set U := s.stage.toClosedOrientedManifold.componentOpen C with hUdef
  have hU : IsClosed (U : Set s.stage.toClosedOrientedManifold.Carrier) :=
    ClosedOrientedManifold.isClosed_componentSet s.stage.toClosedOrientedManifold C
  intro r hr hcr
  have hRc : CurvatureRadius.curvatureRadius (s.componentMetric C) x = CurvatureRadius.curvatureRadius s.normalizedMetric x.val :=
    CurvatureRadius.curvatureRadius_restrictOpen_of_isClosed s.normalizedMetric U hU x
  have hvol : DifferentialGeometry.Geometry.Measure.ballVolume (s.componentMetric C) x r = DifferentialGeometry.Geometry.Measure.ballVolume s.normalizedMetric x.val r :=
    Analysis.Integration.Measure.riemannianVolumeMeasure_ball_restrictOpen_of_isClosed s.normalizedMetric U hU x r
  rw [hvol]
  exact hx r hr (hRc ▸ hcr)

theorem hAmbS_of_outerThin {K : ℕ} (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) (level : ℕ → ℝ)
    (two_le : ∀ j, 2 ≤ level j)
    (hball : ∀ j, ⌈B.start⌉₊ ≤ j → ∀ i (q : Fin (base i).count) (p : CuspHalfSpace),
      p.2.val 0 ≤ level j + 200 →
        (base i).cuspMap q p ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
          (2 * (B.accuracy (slices j).time)⁻¹))
    (hTrans : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ T₁ : ℝ, ∀ t (ht : B.start ≤ t), T₁ ≤ t →
      ∀ i : Fin B.count,
      ∀ y ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹,
        (∀ q ∈ riemannianBallOf (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) (B.map i t ht y) c₀,
          Comparison.SectionalBoundedBelowAt (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) q (-(c₀ ^ 2)⁻¹)) ∧
        ¬ Comparison.SectionalBoundedBelowAt (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) (B.map i t ht y) (-(1 / 8 : ℝ)) ∧
        ∀ r : ℝ, 0 < r → r ^ 2 ≤ 8 →
          DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) (B.map i t ht y) r ≤
          ENNReal.ofReal 2 * DifferentialGeometry.Geometry.Measure.ballVolume (B.model i).metric y 4)
    (hinner : ∀ j, ⌈B.start⌉₊ ≤ j → ∀ i : Fin B.count,
      riemannianClosedBallOf (B.model i).metric (B.model i).basepoint
          ((B.accuracy (slices j).time)⁻¹ / 2) ⊆
        interior (Set.range (trunc B base level two_le j i).inclusion))
    (hNC : ∀ j (hj : ⌈B.start⌉₊ ≤ j)
      (C : ConnectedComponents (slices j).stage.Carrier)
      (i : Fin (realDec B base level two_le slices htimes hball j C).components.count),
        (∀ c : Fin B.count,
          Disjoint
            ((fun x => (((realDec B base level two_le slices htimes hball j C).reconstruction.val
                ((realDec B base level two_le slices htimes hball j C).boundary.quotientMap x)).val :
                  (slices j).stage.Carrier)) ''
              ((realDec B base level two_le slices htimes hball j C).carrier.pieceInterior
                ((realDec B base level two_le slices htimes hball j C).components.piece i) :
                  Set _))
            ((fun x => sliceCast (slices j)
                (B.toCores.map c (slices j).time (ceil_le_time B slices htimes j hj)
                  ((trunc B base level two_le j c).inclusion x))) ''
              ((trunc B base level two_le j c).core.interior : Set _))) →
        ∀ p : ((realDec B base level two_le slices htimes hball j C).component i).Carrier,
          ENNReal.ofReal 10 <
            distanceToBoundary ((realDec B base level two_le slices htimes hball j C).component i)
              (Metric.Pullback.cutMetric ((slices j).componentMetric C)
                (realDec B base level two_le slices htimes hball j C) i) p →
          ((cutPieceMap (realDec B base level two_le slices htimes hball j C) i p).val :
              (slices j).stage.Carrier) ∉
            sliceCast (slices j) '' ⋃ c : Fin B.count,
              B.map c (slices j).time (ceil_le_time B slices htimes j hj) ''
                Set.range (trunc B base level two_le j c).inclusion) :
    ∀ w : ℝ, 0 < w → ∃ N : ℕ, ∀ j (hj : ⌈B.start⌉₊ ≤ j), N ≤ j →
      ∀ C (i : Fin (realDec B base level two_le slices htimes hball j C).components.count),
        (∀ c : Fin B.count,
          Disjoint
            ((fun x => (((realDec B base level two_le slices htimes hball j C).reconstruction.val
                ((realDec B base level two_le slices htimes hball j C).boundary.quotientMap x)).val :
                  (slices j).stage.Carrier)) ''
              ((realDec B base level two_le slices htimes hball j C).carrier.pieceInterior
                ((realDec B base level two_le slices htimes hball j C).components.piece i) :
                  Set _))
            ((fun x => sliceCast (slices j)
                (B.toCores.map c (slices j).time (ceil_le_time B slices htimes j hj)
                  ((trunc B base level two_le j c).inclusion x))) ''
              ((trunc B base level two_le j c).core.interior : Set _))) →
        ∀ p : ((realDec B base level two_le slices htimes hball j C).component i).Carrier,
          ENNReal.ofReal 10 <
            distanceToBoundary ((realDec B base level two_le slices htimes hball j C).component i)
              (Metric.Pullback.cutMetric ((slices j).componentMetric C)
                (realDec B base level two_le slices htimes hball j C) i) p →
          volumeCollapsedAtCurvatureScale ((slices j).componentMetric C) w
            (cutPieceMap (realDec B base level two_le slices htimes hball j C) i p) := by
  intro w hw
  obtain ⟨T, hT⟩ := volumeCollapsedAtCurvatureScale_of_not_mem_truncationImages B base hTrans w hw
  refine ⟨⌈T⌉₊, fun j hj hN C i hnc p hD => ?_⟩
  have hTt : T ≤ (slices j).time :=
    ((Nat.le_ceil T).trans (by exact_mod_cast hN)).trans (htimes j).le
  have hpost := hT (slices j).time (ceil_le_time B slices htimes j hj) hTt
    (fun c => trunc B base level two_le j c) (fun c => (hinner j hj c).trans interior_subset)
  refine volumeCollapsed_component (slices j) C w _ ?_
  exact volumeCollapsed_of_post (slices j).time (postStage_eq_sliceStage (slices j))
    (slices j).metric (postMetric_regularSlice F.observation (slices j)) _ w _ hpost _
    (hNC j hj C i hnc p hD)

theorem exists_late_cut_family_of_buffered_cores_with_thin_ambient {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i))
    (hG2 : CollarNegativePlane.{u} K)
    (hNP : ∀ (W : CompactCarrier.{u}) (h : SmoothRiemannianMetric W.model W.Carrier),
      NearlyCuspidalBoundary W h (K + 4) (1 / 10000) → ∃ q, ¬ Comparison.SectionalBoundedBelowAt h q (-(1 / 81 : ℝ)))
    (hNCB : ∀ (T : ℝ) (hT : B.start ≤ T) (level : ℕ → ℝ) (two_le : ∀ j, 2 ≤ level j)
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
      ∀ w : ℝ, 0 < w → ∃ N : ℕ, ∀ j (hj : ⌈(B.restart T hT).start⌉₊ ≤ j), N ≤ j →
      ∀ C (i : Fin (realDec (B.restart T hT) base level two_le slices htimes hball j C).components.count),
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
        ((realDec (B.restart T hT) base level two_le slices htimes hball j C).component i).model.boundary
            ((realDec (B.restart T hT) base level two_le slices htimes hball j C).component i).Carrier ≠ ∅ →
        Nonempty (NearlyCuspidalBoundary
          ((realDec (B.restart T hT) base level two_le slices htimes hball j C).component i)
          (Metric.Pullback.cutMetric ((slices j).componentMetric C)
            (realDec (B.restart T hT) base level two_le slices htimes hball j C) i) (K + 4) w))
    (hTrans : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ T₁ : ℝ, ∀ t (ht : B.start ≤ t), T₁ ≤ t →
      ∀ i : Fin B.count,
      ∀ y ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint (B.accuracy t)⁻¹,
        (∀ q ∈ riemannianBallOf (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) (B.map i t ht y) c₀,
          Comparison.SectionalBoundedBelowAt (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) q (-(c₀ ^ 2)⁻¹)) ∧
        ¬ Comparison.SectionalBoundedBelowAt (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) (B.map i t ht y) (-(1 / 8 : ℝ)) ∧
        ∀ r : ℝ, 0 < r → r ^ 2 ≤ 8 →
          DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht))
            (postMetric F.observation t)) (B.map i t ht y) r ≤
          ENNReal.ofReal 2 * DifferentialGeometry.Geometry.Measure.ballVolume (B.model i).metric y 4)
    (hNC : ∀ (T : ℝ) (hT : B.start ≤ T) (level : ℕ → ℝ) (two_le : ∀ j, 2 ≤ level j)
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
                Set.range (trunc (B.restart T hT) base level two_le j c).inclusion) :
    Nonempty (LateCutFamily F K slices) := by
  obtain ⟨T, hT, level, two_le, hlev, hball, hcore, hinner⟩ :=
    exists_restart_ball_inputs B base slices htimes
  obtain ⟨c₀, hc₀, T₁, hT₁⟩ := hTrans
  exact exists_late_cut_family_thin F K slices htimes
    (B.restart T hT) base level two_le hball hcore hG2 hNP
    (hNCB T hT level two_le hball hcore hlev hinner)
    (hAmbS_of_outerThin slices htimes (B.restart T hT) base level two_le hball
      ⟨c₀, hc₀, T₁, fun t ht hT1 i y hy => hT₁ t (hT.trans ht) hT1 i y hy⟩ hinner
      (hNC T hT level two_le hball hcore hlev hinner))


theorem exists_lateCutFamily_of_bufferedPersistentCores_and_noncore_points {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i))
    (hNCB : ∀ (T : ℝ) (hT : B.start ≤ T) (level : ℕ → ℝ) (two_le : ∀ j, 2 ≤ level j)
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
      ∀ w : ℝ, 0 < w → ∃ N : ℕ, ∀ j (hj : ⌈(B.restart T hT).start⌉₊ ≤ j), N ≤ j →
      ∀ C (i : Fin (realDec (B.restart T hT) base level two_le slices htimes hball j C).components.count),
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
        ((realDec (B.restart T hT) base level two_le slices htimes hball j C).component i).model.boundary
            ((realDec (B.restart T hT) base level two_le slices htimes hball j C).component i).Carrier ≠ ∅ →
        Nonempty (NearlyCuspidalBoundary
          ((realDec (B.restart T hT) base level two_le slices htimes hball j C).component i)
          (Metric.Pullback.cutMetric ((slices j).componentMetric C)
            (realDec (B.restart T hT) base level two_le slices htimes hball j C) i) (K + 4) w))
    (hNC : ∀ (T : ℝ) (hT : B.start ≤ T) (level : ℕ → ℝ) (two_le : ∀ j, 2 ≤ level j)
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
                Set.range (trunc (B.restart T hT) base level two_le j c).inclusion) :
    Nonempty (LateCutFamily F K slices) :=
  exists_late_cut_family_of_buffered_cores_with_thin_ambient F K slices htimes B base
    (collarNegativePlane K) (fun _ _ N => exists_negative_plane_of_nearlyCuspidal N)
    hNCB (hTrans B) hNC

theorem exists_lateCutFamily_of_bufferedPersistentCores_and_nearlyCuspidalBoundary {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i))
    (hNCB : ∀ (T : ℝ) (hT : B.start ≤ T) (level : ℕ → ℝ) (two_le : ∀ j, 2 ≤ level j)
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
      ∀ w : ℝ, 0 < w → ∃ N : ℕ, ∀ j (hj : ⌈(B.restart T hT).start⌉₊ ≤ j), N ≤ j →
      ∀ C (i : Fin (realDec (B.restart T hT) base level two_le slices htimes hball j C).components.count),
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
        ((realDec (B.restart T hT) base level two_le slices htimes hball j C).component i).model.boundary
            ((realDec (B.restart T hT) base level two_le slices htimes hball j C).component i).Carrier ≠ ∅ →
        Nonempty (NearlyCuspidalBoundary
          ((realDec (B.restart T hT) base level two_le slices htimes hball j C).component i)
          (Metric.Pullback.cutMetric ((slices j).componentMetric C)
            (realDec (B.restart T hT) base level two_le slices htimes hball j C) i) (K + 4) w)) :
    Nonempty (LateCutFamily F K slices) :=
  exists_lateCutFamily_of_bufferedPersistentCores_and_noncore_points F K slices htimes B base hNCB
    (noncore_point slices htimes B base)

theorem exists_lateCutFamily_of_bufferedCores {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) :
    Nonempty (LateCutFamily F K slices) :=
  exists_lateCutFamily_of_bufferedPersistentCores_and_nearlyCuspidalBoundary F K slices htimes B base
    (eventually_nearlyCuspidalBoundary_of_bufferedPersistentCores slices htimes B base)

end DifferentialGeometry.RicciFlow.LongTime
