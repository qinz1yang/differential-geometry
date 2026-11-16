module

public import DifferentialGeometry.Geometry.Metric.Pullback.CutPiece
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCut
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RealCutDecomposition

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry.Hyperbolic Set
open DifferentialGeometry.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem ceil_le_time {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {K : ℕ} (B : BufferedPersistentCores F K) (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time) (j : ℕ) (hj : ⌈B.start⌉₊ ≤ j) :
    B.start ≤ (slices j).time :=
  ((Nat.le_ceil B.start).trans (by exact_mod_cast hj)).trans (htimes j).le

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

def transportDec {P' Q : OrientedThreeStage.{u}} (h : P' = Q)
    (G : ∀ C : ConnectedComponents P'.Carrier,
      TorusDecomposition (P'.toClosedOrientedManifold.component C)) :
    ∀ C : ConnectedComponents Q.Carrier, TorusDecomposition (Q.toClosedOrientedManifold.component C) :=
  Eq.rec (motive := fun Q _ => ∀ C : ConnectedComponents Q.Carrier,
    TorusDecomposition (Q.toClosedOrientedManifold.component C)) G h

def realDec {K : ℕ} (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) (level : ℕ → ℝ)
    (two_le : ∀ j, 2 ≤ level j) (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hball : ∀ j, ⌈B.start⌉₊ ≤ j → ∀ i (q : Fin (base i).count) (p : CuspHalfSpace),
      p.2.val 0 ≤ level j + 200 →
        (base i).cuspMap q p ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
          (2 * (B.accuracy (slices j).time)⁻¹)) (j : ℕ) :
    ∀ C : ConnectedComponents (slices j).stage.Carrier,
      TorusDecomposition ((slices j).stage.toClosedOrientedManifold.component C) :=
  if hj : ⌈B.start⌉₊ ≤ j then
    transportDec (postStage_eq_sliceStage (slices j))
      (sliceDec (TruncatedCutData.ofBuffered B (ceil_le_time B slices htimes j hj)
        base (level j) (two_le j) (hball j hj)) (ceil_le_time B slices htimes j hj))
  else fun C => (cutAlongTori ((slices j).stage.toClosedOrientedManifold.component C)
    (CollaredTorusFamily.empty _)).choose

theorem realDec_eq {K : ℕ} (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) (level : ℕ → ℝ)
    (two_le : ∀ j, 2 ≤ level j) (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hball : ∀ j, ⌈B.start⌉₊ ≤ j → ∀ i (q : Fin (base i).count) (p : CuspHalfSpace),
      p.2.val 0 ≤ level j + 200 →
        (base i).cuspMap q p ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
          (2 * (B.accuracy (slices j).time)⁻¹)) (j : ℕ) (hj : ⌈B.start⌉₊ ≤ j) :
    realDec B base level two_le slices htimes hball j =
      transportDec (postStage_eq_sliceStage (slices j))
        (sliceDec (TruncatedCutData.ofBuffered B (ceil_le_time B slices htimes j hj)
          base (level j) (two_le j) (hball j hj)) (ceil_le_time B slices htimes j hj)) := by
  unfold realDec
  simp only [hj, ↓reduceDIte]

theorem sliceDecompReal {K : ℕ} {cores : PersistentHyperbolicCores F K} {t : ℝ}
    (D : TruncatedCutData cores t) (ht : cores.start ≤ t) (Q : OrientedThreeStage.{u})
    (h : postStage F.observation t = Q)
    (dec : ∀ C : ConnectedComponents Q.Carrier, TorusDecomposition (Q.toClosedOrientedManifold.component C))
    (hdec : dec = transportDec h (sliceDec D ht)) :
    ∃ port : (Σ C, Fin (dec C).boundary.count) ≃ Σ i : Fin cores.count, Fin (D.truncation i).count,
      ∀ C (b : Fin (dec C).boundary.count) (x : Torus),
        cast (congrArg (fun Q : OrientedThreeStage.{u} => Q.Carrier) h)
          (cores.map (port ⟨C, b⟩).1 t ht
            ((D.truncation (port ⟨C, b⟩).1).cuspMap (port ⟨C, b⟩).2 (x, halfZero))) =
          ((dec C).reconstructionAtlas.torusInPrime (dec C).reconstruction b x).val := by
  subst hdec
  subst h
  obtain ⟨port, hport⟩ := exists_torus_decomposition D ht
  exact ⟨port, fun C b x => (hport C b x).symm⟩

theorem hdom_ofBuffered {K : ℕ} (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) (level : ℕ → ℝ)
    (two_le : ∀ j, 2 ≤ level j) (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hball : ∀ j, ⌈B.start⌉₊ ≤ j → ∀ i (q : Fin (base i).count) (p : CuspHalfSpace),
      p.2.val 0 ≤ level j + 200 →
        (base i).cuspMap q p ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
          (2 * (B.accuracy (slices j).time)⁻¹))
    (hcore : ∀ j, ⌈B.start⌉₊ ≤ j → ∀ i : Fin B.count,
      Set.range (trunc B base level two_le j i).inclusion ⊆
        riemannianBallOf (B.model i).metric (B.model i).basepoint
          (B.accuracy (slices j).time)⁻¹)
    (j : ℕ) (hj : ⌈B.start⌉₊ ≤ j) (i : Fin B.count) :
    Set.range ((TruncatedCutData.ofBuffered B (ceil_le_time B slices htimes j hj)
        base (level j) (two_le j) (hball j hj)).truncation i).inclusion ⊆
      (B.toCores.domain i (slices j).time : Set (B.toCores.model i).Carrier) :=
  (hcore j hj i).trans (B.toCores.advertised_ball i (slices j).time
    (ceil_le_time B slices htimes j hj))

theorem realBlock_dichotomy {K : ℕ} {cores : PersistentHyperbolicCores F K} {t : ℝ}
    (D : TruncatedCutData cores t) (ht : cores.start ≤ t)
    (hdom : ∀ i, range (D.truncation i).inclusion ⊆ (cores.domain i t : Set (cores.model i).Carrier))
    {Q : OrientedThreeStage.{u}} (h : postStage F.observation t = Q)
    (C : ConnectedComponents Q.Carrier)
    (dec : TorusDecomposition (Q.toClosedOrientedManifold.component C))
    (hdec : dec = transportDec h (sliceDec D ht) C) (i : Fin dec.components.count) :
    (∀ c : Fin cores.count,
      Disjoint
        ((fun x => ((dec.reconstruction.val (dec.boundary.quotientMap x)).val : Q.Carrier)) ''
          (dec.carrier.pieceInterior (dec.components.piece i) : Set _))
        ((fun x => cast (congrArg (fun Q : OrientedThreeStage.{u} => Q.Carrier) h)
            (cores.map c t ht ((D.truncation c).inclusion x))) ''
          ((D.truncation c).core.interior : Set _))) ∨
    ∃ c : Fin cores.count, Nonempty (Diffeomorph dec.carrier.model (D.truncation c).core.model
      (dec.carrier.pieceInterior (dec.components.piece i)) (D.truncation c).core.interior ∞) := by
  subst hdec
  subst h
  rcases block_core_or_complement D ht hdom C i with hc | ⟨c, -, hd⟩
  · left
    intro c
    by_cases hcc : coreComp D ht c = C
    · exact hc c hcc
    · refine Set.disjoint_left.mpr ?_
      rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyz⟩
      apply hcc
      have h1 := corePhi_comp D ht hdom c y
      have h2 : ConnectedComponents.mk (corePhi D ht c y) = C := by
        have : (corePhi D ht c y) =
          ((sliceDec D ht C).reconstruction.val ((sliceDec D ht C).boundary.quotientMap x)).val :=
          hyz
        rw [this]
        exact ((sliceDec D ht C).reconstruction.val
          ((sliceDec D ht C).boundary.quotientMap x)).property
      exact h1.symm.trans h2
  · exact Or.inr ⟨c, hd⟩

theorem exists_lateCutFamily {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (_hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (_hadm : hasAnalyticAdmissibility F δ)
    (_hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (_hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier)
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) (level : ℕ → ℝ)
    (two_le : ∀ j, 2 ≤ level j)
    (hball : ∀ j, ⌈B.start⌉₊ ≤ j → ∀ i (q : Fin (base i).count) (p : CuspHalfSpace),
      p.2.val 0 ≤ level j + 200 →
        (base i).cuspMap q p ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
          (2 * (B.accuracy (slices j).time)⁻¹))
    (hcore : ∀ j, ⌈B.start⌉₊ ≤ j → ∀ i : Fin B.count,
      Set.range (trunc B base level two_le j i).inclusion ⊆
        riemannianBallOf (B.model i).metric (B.model i).basepoint
          (B.accuracy (slices j).time)⁻¹)
    (thin : ∀ j (C : ConnectedComponents (slices j).stage.Carrier),
      Fin (realDec B base level two_le slices htimes hball j C).components.count → Prop)
    (hfin : ∀ j, ⌈B.start⌉₊ ≤ j → ∀ C i, thin j C i → ∀ p,
      curvatureRadius (Geometry.Metric.Pullback.cutMetric ((slices j).componentMetric C)
        (realDec B base level two_le slices htimes hball j C) i) p ≠ ⊤)
    (halt : ∀ w : ℝ, 0 < w → w < Geometry.Riemannian.euclideanThreeUnitBallVolume →
      ∃ N : ℕ, ∀ j (hj : ⌈B.start⌉₊ ≤ j), N ≤ j →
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
          (thin j C i ∧ hasThinVolumeGeometry
              ((realDec B base level two_le slices htimes hball j C).component i)
              (Geometry.Metric.Pullback.cutMetric ((slices j).componentMetric C)
                (realDec B base level two_le slices htimes hball j C) i) K w) ∨
            (¬ thin j C i ∧
              (((realDec B base level two_le slices htimes hball j C).component i).model.boundary
                  ((realDec B base level two_le slices htimes hball j C).component i).Carrier = ∅ ∧
                DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow
                  (Geometry.Metric.Pullback.cutMetric ((slices j).componentMetric C)
                    (realDec B base level two_le slices htimes hball j C) i) 0))) :
    Nonempty (LateCutFamily F K slices) := by
  classical
  have hfirst : ∀ j, ⌈B.start⌉₊ ≤ j → B.start ≤ (slices j).time :=
    fun j hj => ceil_le_time B slices htimes j hj
  have hex : ∀ j, ∃ port : ⌈B.start⌉₊ ≤ j →
      (Σ C : ConnectedComponents (slices j).stage.Carrier,
        Fin (realDec B base level two_le slices htimes hball j C).boundary.count) ≃
          Σ i : Fin B.toCores.count, Fin (trunc B base level two_le j i).count,
      ∀ (hj : ⌈B.start⌉₊ ≤ j) C
        (b : Fin (realDec B base level two_le slices htimes hball j C).boundary.count) (x : Torus),
        sliceCast (slices j)
          (B.toCores.map (port hj ⟨C, b⟩).1 (slices j).time (hfirst j hj)
            ((trunc B base level two_le j (port hj ⟨C, b⟩).1).cuspMap
              (port hj ⟨C, b⟩).2 (x, halfZero))) =
          ((realDec B base level two_le slices htimes hball j C).reconstructionAtlas.torusInPrime
            (realDec B base level two_le slices htimes hball j C).reconstruction b x).val := by
    intro j
    by_cases hj : ⌈B.start⌉₊ ≤ j
    · obtain ⟨port, hport⟩ := sliceDecompReal
        (TruncatedCutData.ofBuffered B (hfirst j hj) base (level j) (two_le j) (hball j hj))
        (hfirst j hj) (slices j).stage (postStage_eq_sliceStage (slices j))
        (realDec B base level two_le slices htimes hball j)
        (realDec_eq B base level two_le slices htimes hball j hj)
      exact ⟨fun _ => port, fun _ C b x => hport C b x⟩
    · exact ⟨fun h => absurd h hj, fun h => absurd h hj⟩
  choose port hport using hex
  refine ⟨{
    cores := B.toCores
    decomposition := realDec B base level two_le slices htimes hball
    metric := fun j C i => Geometry.Metric.Pullback.cutMetric ((slices j).componentMetric C)
      (realDec B base level two_le slices htimes hball j C) i
    induced := fun j C i => Geometry.Metric.Pullback.isInducedCutMetric_cutMetric ((slices j).componentMetric C)
      (realDec B base level two_le slices htimes hball j C) i
    thin := fun j C i => ∃ hj : ⌈B.start⌉₊ ≤ j, thin j C i ∧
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
            ((trunc B base level two_le j c).core.interior : Set _)))
    first := ⌈B.start⌉₊
    time_late := hfirst
    truncation := fun j i => trunc B base level two_le j i
    port := port
    core_in_ball := hcore
    seam_image := ?_
    finite_scales := fun j C i hi => hfin j hi.1 C i hi.2.1
    alternatives := ?_ }⟩
  · exact seamImageFamily_of_pointwise slices B.toCores
      (realDec B base level two_le slices htimes hball) ⌈B.start⌉₊ hfirst
      (fun j i => trunc B base level two_le j i) port (fun _ _ _ _ => Equiv.refl Torus)
      (fun j hj C b x => hport j hj C b x)
  · intro w hw hwc
    obtain ⟨N0, hN0⟩ := halt w hw hwc
    refine ⟨max N0 ⌈B.start⌉₊, fun j hj C => ?_⟩
    have hj0 : N0 ≤ j := (le_max_left _ _).trans hj
    have hj1 : ⌈B.start⌉₊ ≤ j := (le_max_right _ _).trans hj
    refine ⟨fun i => Classical.choice ?_⟩
    by_cases hnc : (∀ c : Fin B.count,
        Disjoint
          ((fun x => (((realDec B base level two_le slices htimes hball j C).reconstruction.val
              ((realDec B base level two_le slices htimes hball j C).boundary.quotientMap x)).val :
                (slices j).stage.Carrier)) ''
            ((realDec B base level two_le slices htimes hball j C).carrier.pieceInterior
              ((realDec B base level two_le slices htimes hball j C).components.piece i) :
                Set _))
          ((fun x => sliceCast (slices j)
              (B.toCores.map c (slices j).time (ceil_le_time B slices htimes j hj1)
                ((trunc B base level two_le j c).inclusion x))) ''
            ((trunc B base level two_le j c).core.interior : Set _)))
    · rcases hN0 j hj1 hj0 C i hnc with ⟨hth, hgeo⟩ | ⟨hnot, hclosed, hcurv⟩
      · exact ⟨.thin ⟨hj1, hth, hnc⟩ hgeo⟩
      · exact ⟨.nonnegative (fun h => hnot h.2.1) hclosed hcurv⟩
    · rcases realBlock_dichotomy
        (TruncatedCutData.ofBuffered B (hfirst j hj1) base (level j) (two_le j) (hball j hj1))
        (hfirst j hj1) (hdom_ofBuffered B base level two_le slices htimes hball hcore j hj1)
        (postStage_eq_sliceStage (slices j)) C
        (realDec B base level two_le slices htimes hball j C)
        (congrFun (realDec_eq B base level two_le slices htimes hball j hj1) C) i with
        h1 | ⟨c, ⟨e⟩⟩
      · exact absurd h1 hnc
      · exact hyperbolicAlternative_of_truncation (trunc B base level two_le j c)
          (realDec B base level two_le slices htimes hball j C)
          (fun i => Geometry.Metric.Pullback.cutMetric ((slices j).componentMetric C)
            (realDec B base level two_le slices htimes hball j C) i)
          _ K w i (fun h => hnc h.2.2) e

end DifferentialGeometry.RicciFlow.LongTime
