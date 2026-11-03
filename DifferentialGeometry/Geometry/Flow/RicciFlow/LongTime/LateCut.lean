module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OpenCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeamImage
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceTorusFamilyComponent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Parameters

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry.Hyperbolic Set
open DifferentialGeometry.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Pieces
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem sliceDecomp {K : ℕ} {cores : PersistentHyperbolicCores F K} {t : ℝ}
    (D : TruncatedCutData cores t) (ht : cores.start ≤ t) (Q : OrientedThreeStage.{u})
    (h : postStage F.observation t = Q) :
    ∃ (G : ∀ C : ConnectedComponents Q.Carrier,
        TorusDecomposition (Q.toClosedOrientedManifold.component C))
      (port : (Σ C, Fin (G C).boundary.count) ≃ Σ i : Fin cores.count, Fin (D.truncation i).count),
      ∀ C (b : Fin (G C).boundary.count) (x : Torus),
        cast (congrArg (fun Q : OrientedThreeStage.{u} => Q.Carrier) h)
          (cores.map (port ⟨C, b⟩).1 t ht
            ((D.truncation (port ⟨C, b⟩).1).cuspMap (port ⟨C, b⟩).2 (x, halfZero))) =
          ((G C).reconstructionAtlas.torusInPrime (G C).reconstruction b x).val := by
  subst h
  obtain ⟨G, port, hG⟩ := sliceTorusDecomposition D ht
  exact ⟨G, port, fun C b x => (cast_eq _ _).trans (hG C b x).symm⟩

def emptyFamily (N : Type*) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] : CollaredTorusFamily N where
  count := 0
  collar := fun i => i.elim0
  source_eq := fun i => i.elim0
  disjoint := fun i => i.elim0

def trunc {K : ℕ} (B : BufferedPersistentCores F K)
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) (level : ℕ → ℝ)
    (two_le : ∀ j, 2 ≤ level j) (j : ℕ) (i : Fin B.count) : HyperbolicTruncation (B.model i) :=
  truncationAtLevel (base i) (two_le j)

end Pieces

theorem exists_decomposition {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) (level : ℕ → ℝ)
    (two_le : ∀ j, 2 ≤ level j)
    (slices : ℕ → RegularSlice F.observation) (first : ℕ)
    (hfirst : ∀ j, first ≤ j → B.start ≤ (slices j).time)
    (hball : ∀ j, first ≤ j → ∀ i (q : Fin (base i).count) (p : CuspHalfSpace),
      p.2.val 0 ≤ level j + 200 →
        (base i).cuspMap q p ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
          (2 * (B.accuracy (slices j).time)⁻¹)) :
    ∃ dec : ∀ j (C : ConnectedComponents (slices j).stage.Carrier),
        TorusDecomposition ((slices j).stage.toClosedOrientedManifold.component C),
      ∃ port : ∀ j, first ≤ j →
        (Σ C : ConnectedComponents (slices j).stage.Carrier, Fin (dec j C).boundary.count) ≃
          Σ i : Fin B.toCores.count, Fin (trunc B base level two_le j i).count,
      ∀ j (hj : first ≤ j) C (b : Fin (dec j C).boundary.count) (x : Torus),
        sliceCast (slices j)
          (B.toCores.map (port j hj ⟨C, b⟩).1 (slices j).time (hfirst j hj)
            ((trunc B base level two_le j (port j hj ⟨C, b⟩).1).cuspMap
              (port j hj ⟨C, b⟩).2 (x, halfZero))) =
          ((dec j C).reconstructionAtlas.torusInPrime (dec j C).reconstruction b x).val := by
  have key : ∀ j, ∃ G : ∀ C : ConnectedComponents (slices j).stage.Carrier,
      TorusDecomposition ((slices j).stage.toClosedOrientedManifold.component C),
      ∀ hj : first ≤ j, ∃ port : (Σ C : ConnectedComponents (slices j).stage.Carrier,
          Fin (G C).boundary.count) ≃
          Σ i : Fin B.toCores.count, Fin (trunc B base level two_le j i).count,
        ∀ C (b : Fin (G C).boundary.count) (x : Torus),
          sliceCast (slices j)
            (B.toCores.map (port ⟨C, b⟩).1 (slices j).time (hfirst j hj)
              ((trunc B base level two_le j (port ⟨C, b⟩).1).cuspMap
                (port ⟨C, b⟩).2 (x, halfZero))) =
            ((G C).reconstructionAtlas.torusInPrime (G C).reconstruction b x).val := by
    intro j
    by_cases hj : first ≤ j
    · let D : TruncatedCutData B.toCores (slices j).time :=
        TruncatedCutData.ofBuffered B (hfirst j hj) base (level j) (two_le j)
          (hball j hj)
      obtain ⟨G, port, hG⟩ := sliceDecomp D (hfirst j hj) (slices j).stage
        (postStage_eq_sliceStage (slices j))
      exact ⟨G, fun _ => ⟨port, hG⟩⟩
    · choose G _ using fun C : ConnectedComponents (slices j).stage.Carrier =>
        cutAlongTori ((slices j).stage.toClosedOrientedManifold.component C)
          (emptyFamily _)
      exact ⟨G, fun h => absurd h hj⟩
  choose dec hdec using key
  exact ⟨dec, fun j hj => (hdec j hj).choose, fun j hj => (hdec j hj).choose_spec⟩

theorem exists_late_cut_family {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier)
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
    (hmetric : ∀ j (C : ConnectedComponents (slices j).stage.Carrier)
      (D : TorusDecomposition ((slices j).stage.toClosedOrientedManifold.component C)),
      ∃ met : ∀ i : Fin D.components.count,
          SmoothRiemannianMetric (D.component i).model (D.component i).Carrier,
        ∀ i, isInducedCutMetric ((slices j).componentMetric C) D i (met i))
    (hthin : ∀ (dec : ∀ j (C : ConnectedComponents (slices j).stage.Carrier),
          TorusDecomposition ((slices j).stage.toClosedOrientedManifold.component C))
      (met : ∀ j C (i : Fin (dec j C).components.count),
          SmoothRiemannianMetric ((dec j C).component i).model ((dec j C).component i).Carrier),
      (∀ j C i, isInducedCutMetric ((slices j).componentMetric C) (dec j C) i (met j C i)) →
      ∃ thin : ∀ j (C : ConnectedComponents (slices j).stage.Carrier),
          Fin (dec j C).components.count → Prop,
        (∀ j, ⌈B.start⌉₊ ≤ j → ∀ C i, thin j C i → ∀ p, curvatureRadius (met j C i) p ≠ ⊤) ∧
        ∀ w : ℝ, 0 < w → w < euclideanThreeUnitBallVolume →
          ∃ N : ℕ, ∀ j, N ≤ j → ∀ C (i : Fin (dec j C).components.count),
            (thin j C i ∧ hasThinVolumeGeometry ((dec j C).component i) (met j C i) K w) ∨
            (¬ thin j C i ∧
              ((∃ c : Fin B.count, Nonempty (Diffeomorph (dec j C).carrier.model
                  (trunc B base level two_le j c).core.model
                  ((dec j C).carrier.pieceInterior ((dec j C).components.piece i))
                  (trunc B base level two_le j c).core.interior ∞)) ∨
                (((dec j C).component i).model.boundary ((dec j C).component i).Carrier = ∅ ∧
                  DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow
                    (met j C i) 0)))) :
    Nonempty (LateCutFamily F K slices) := by
  classical
  have hK_keep := hK
  have hAdm_keep := hadm
  have hDec_keep := hdec
  have hNonempty_keep := hnonempty
  set first : ℕ := ⌈B.start⌉₊ with hfirst_def
  have hfirst : ∀ j, first ≤ j → B.start ≤ (slices j).time := fun j hj =>
    ((Nat.le_ceil B.start).trans (by exact_mod_cast hj)).trans (htimes j).le
  obtain ⟨dec, port, hport⟩ := exists_decomposition B base level two_le slices first hfirst
    (fun j hj => hball j hj)
  choose met hind using fun j C => hmetric j C (dec j C)
  obtain ⟨thin0, hfin, halt⟩ := hthin dec met hind
  refine ⟨{
    cores := B.toCores
    decomposition := dec
    metric := met
    induced := hind
    thin := fun j C i => first ≤ j ∧ thin0 j C i
    first := first
    time_late := hfirst
    truncation := fun j i => trunc B base level two_le j i
    port := port
    core_in_ball := hcore
    seam_image := ?_
    finite_scales := fun j C i hi => hfin j hi.1 C i hi.2
    alternatives := ?_ }⟩
  · exact seamImageFamily_of_pointwise slices B.toCores dec first hfirst
      (fun j i => trunc B base level two_le j i) port (fun _ _ _ _ => Equiv.refl Torus)
      (fun j hj C b x => hport j hj C b x)
  · intro w hw hwc
    obtain ⟨N0, hN0⟩ := halt w hw hwc
    refine ⟨max N0 first, fun j hj C => ?_⟩
    have hj0 : N0 ≤ j := (le_max_left _ _).trans hj
    have hj1 : first ≤ j := (le_max_right _ _).trans hj
    have hi : ∀ i : Fin (dec j C).components.count, Nonempty (HyperbolicOrThin (dec j C) (met j C)
        (fun i => first ≤ j ∧ thin0 j C i) K w i) := by
      intro i
      rcases hN0 j hj0 C i with ⟨hth, hgeo⟩ | ⟨hnot, ⟨c, ⟨e⟩⟩ | ⟨hclosed, hcurv⟩⟩
      · exact ⟨.thin ⟨hj1, hth⟩ hgeo⟩
      · exact hyperbolicAlternative_of_truncation (trunc B base level two_le j c)
          (dec j C) (met j C) (fun i => first ≤ j ∧ thin0 j C i) K w i
          (fun h => hnot h.2) e
      · exact ⟨.nonnegative (fun h => hnot h.2) hclosed hcurv⟩
    exact ⟨fun i => Classical.choice (hi i)⟩

end DifferentialGeometry.RicciFlow.LongTime
