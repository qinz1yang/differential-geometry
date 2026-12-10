module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerInductionStep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTowerInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.SpatialWitnessTransport

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private def overlapPoint_C11RD {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (h : P = Q) (x : P.Carrier) :
    Q.Carrier := h ▸ x

private theorem overlapPoint_heq_C11RD {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (h : P = Q)
    (x : P.Carrier) : HEq (overlapPoint_C11RD h x) x := by
  cases h
  exact HEq.rfl

private theorem overlap_witness_C11RD {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (h : P = Q)
    {g : P.Metric} {g' : Q.Metric} (hg : HEq g g') {x : P.Carrier} {y : Q.Carrier}
    (hx : HEq x y) {ε C1 C2 : ℝ}
    (hW : ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g ε C1 C2 x, W.capTubeHasNeckChart ε) :
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g' ε C1 C2 y, W.capTubeHasNeckChart ε := by
  cases h
  cases eq_of_heq hg
  cases eq_of_heq hx
  exact hW

theorem canonical_of_overlap {A B : EventData.ObservedHistory.{u}}
    {tA : Icc (0 : ℝ) A.horizon} {tB : Icc (0 : ℝ) B.horizon}
    (hstage : A.stageAt tA = B.stageAt tB)
    (hmetric : HEq (A.stageMetric (A.activeStage tA) tA) (B.stageMetric (B.activeStage tB) tB))
    {Q ε C1 C2 : ℝ}
    (hB : ∀ y : (B.stageAt tB).Carrier,
      Q < metricScalarAt (B.stageMetric (B.activeStage tB) tB) y →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (B.stageMetric (B.activeStage tB) tB) ε C1 C2 y,
        W.capTubeHasNeckChart ε) :
    ∀ x : (A.stageAt tA).Carrier,
      Q < metricScalarAt (A.stageMetric (A.activeStage tA) tA) x →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (A.stageMetric (A.activeStage tA) tA) ε C1 C2 x,
        W.capTubeHasNeckChart ε := by
  intro x hx
  have hxy : HEq x (overlapPoint_C11RD hstage x) := (overlapPoint_heq_C11RD hstage x).symm
  have hs := SpatialCanonicalWitness.metricScalarAt_eq_of_heq hstage hmetric hxy
  exact overlap_witness_C11RD hstage.symm hmetric.symm hxy.symm (hB _ (by rw [← hs]; exact hx))

theorem canonical_restrict (H : RetainedCoreHistory.{u}) (a : Icc (0 : ℝ) H.horizon)
    (ρ : ℝ → ℝ) (E : ℝ) (haE : (a : ℝ) < E) {ε C1 C2 : ℝ}
    (hH : ∀ t : Icc (0 : ℝ) H.toHistory.horizon, (t : ℝ) < E →
      ∀ x : (H.toHistory.stageAt t).Carrier,
        (ρ t ^ 2)⁻¹ < metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
          (H.toHistory.stageMetric (H.toHistory.activeStage t) t) ε C1 C2 x,
          W.capTubeHasNeckChart ε) :
    ∀ t : Icc (0 : ℝ) (H.restrict a).toHistory.horizon,
      ∀ x : ((H.restrict a).toHistory.stageAt t).Carrier,
        (ρ t ^ 2)⁻¹ < metricScalarAt
          ((H.restrict a).toHistory.stageMetric ((H.restrict a).toHistory.activeStage t) t) x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
          ((H.restrict a).toHistory.stageMetric ((H.restrict a).toHistory.activeStage t) t)
          ε C1 C2 x, W.capTubeHasNeckChart ε := by
  intro t
  let tH : Icc (0 : ℝ) H.toHistory.horizon := ⟨t, t.2.1, t.2.2.trans a.2.2⟩
  have htE : (tH : ℝ) < E := t.2.2.trans_lt haE
  exact canonical_of_overlap (H.toHistory.restrict_stageAt a t)
    (H.toHistory.restrict_sliceMetric a t) (hH tH htE)

theorem canonical_old_of_prefix {H J : RetainedCoreHistory.{u}}
    (hIJ : H.toHistory.IsPrefixOf J.toHistory) (ρH ρJ : ℝ → ℝ) (E : ℝ) (hE : H.horizon = E)
    (hρ : ∀ t : ℝ, t ≤ E → ρJ t = ρH t) {ε C1 C2 : ℝ}
    (hH : ∀ t : Icc (0 : ℝ) H.toHistory.horizon, (t : ℝ) < E →
      ∀ x : (H.toHistory.stageAt t).Carrier,
        (ρH t ^ 2)⁻¹ < metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
          (H.toHistory.stageMetric (H.toHistory.activeStage t) t) ε C1 C2 x,
          W.capTubeHasNeckChart ε) :
    ∀ t : Icc (0 : ℝ) J.toHistory.horizon, (t : ℝ) < E →
      ∀ x : (J.toHistory.stageAt t).Carrier,
        (ρJ t ^ 2)⁻¹ < metricScalarAt (J.toHistory.stageMetric (J.toHistory.activeStage t) t) x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
          (J.toHistory.stageMetric (J.toHistory.activeStage t) t) ε C1 C2 x,
          W.capTubeHasNeckChart ε := by
  intro t htE x hx
  let tOld : Icc (0 : ℝ) H.toHistory.horizon := ⟨t, t.2.1, htE.le.trans_eq hE.symm⟩
  rw [hρ t htE.le] at hx
  exact canonical_of_overlap (hIJ.stageAt_eq tOld).symm (hIJ.sliceMetric_heq tOld).symm
    (hH tOld htE) x hx

theorem canonical_tail_of_closed (J : RetainedCoreHistory.{u}) (ρ : ℝ → ℝ)
    (E B Q b : ℝ) (hJB : J.horizon = B) (hE0 : 0 ≤ E) (hEB : E < B) (hbE : b ≤ E)
    (hthr : ∀ t : ℝ, E ≤ t → t < B → Q ≤ (ρ t ^ 2)⁻¹) {ε C1 C2 : ℝ}
    (closed : ∀ T : Icc (0 : ℝ) J.horizon, (T : ℝ) < J.horizon →
      ∀ t : Icc (0 : ℝ) (J.restrict T).toHistory.horizon, b ≤ (t : ℝ) →
        ∀ x : ((J.restrict T).toHistory.stageAt t).Carrier,
          Q < metricScalarAt
            ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t) x →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
            ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t)
            ε C1 C2 x, W.capTubeHasNeckChart ε) :
    ∀ t : Icc (0 : ℝ) J.toHistory.horizon, E ≤ (t : ℝ) → (t : ℝ) < B →
      ∀ x : (J.toHistory.stageAt t).Carrier,
        (ρ t ^ 2)⁻¹ < metricScalarAt (J.toHistory.stageMetric (J.toHistory.activeStage t) t) x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
          (J.toHistory.stageMetric (J.toHistory.activeStage t) t) ε C1 C2 x,
          W.capTubeHasNeckChart ε := by
  intro t hEt htB x hx
  have hmaxB : max E (t : ℝ) < B := max_lt hEB htB
  have hmaxT : max E (t : ℝ) < (max E (t : ℝ) + B) / 2 := by linarith
  let T : Icc (0 : ℝ) J.horizon :=
    ⟨(max E (t : ℝ) + B) / 2, by
      have hnonneg := hE0.trans (le_max_left E (t : ℝ))
      linarith, by rw [hJB]; linarith⟩
  have hbuffer : (T : ℝ) < J.horizon := by
    change (max E (t : ℝ) + B) / 2 < J.horizon
    rw [hJB]
    linarith
  have htT : (t : ℝ) ≤ (T : ℝ) := (le_max_right E (t : ℝ)).trans hmaxT.le
  let tO : Icc (0 : ℝ) (J.restrict T).toHistory.horizon := ⟨(t : ℝ), t.property.1, htT⟩
  exact canonical_of_overlap (J.toHistory.restrict_stageAt T tO).symm
    (J.toHistory.restrict_sliceMetric T tO).symm
    (closed T hbuffer tO (hbE.trans hEt)) x (lt_of_le_of_lt (hthr t hEt htB) hx)

theorem canonical_step {H J : RetainedCoreHistory.{u}}
    (hIJ : H.toHistory.IsPrefixOf J.toHistory) (ρH ρJ : ℝ → ℝ) (E B Q b : ℝ)
    (hE : H.horizon = E) (hJB : J.horizon = B) (hE0 : 0 ≤ E) (hEB : E < B) (hbE : b ≤ E)
    (hρ : ∀ t : ℝ, t ≤ E → ρJ t = ρH t)
    (hthr : ∀ t : ℝ, E ≤ t → t < B → Q ≤ (ρJ t ^ 2)⁻¹) {ε C1 C2 : ℝ}
    (hH : ∀ t : Icc (0 : ℝ) H.toHistory.horizon, (t : ℝ) < E →
      ∀ x : (H.toHistory.stageAt t).Carrier,
        (ρH t ^ 2)⁻¹ < metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
          (H.toHistory.stageMetric (H.toHistory.activeStage t) t) ε C1 C2 x,
          W.capTubeHasNeckChart ε)
    (closed : ∀ T : Icc (0 : ℝ) J.horizon, (T : ℝ) < J.horizon →
      ∀ t : Icc (0 : ℝ) (J.restrict T).toHistory.horizon, b ≤ (t : ℝ) →
        ∀ x : ((J.restrict T).toHistory.stageAt t).Carrier,
          Q < metricScalarAt
            ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t) x →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
            ((J.restrict T).toHistory.stageMetric ((J.restrict T).toHistory.activeStage t) t)
            ε C1 C2 x, W.capTubeHasNeckChart ε) :
    ∀ t : Icc (0 : ℝ) J.toHistory.horizon, (t : ℝ) < B →
      ∀ x : (J.toHistory.stageAt t).Carrier,
        (ρJ t ^ 2)⁻¹ < metricScalarAt (J.toHistory.stageMetric (J.toHistory.activeStage t) t) x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
          (J.toHistory.stageMetric (J.toHistory.activeStage t) t) ε C1 C2 x,
          W.capTubeHasNeckChart ε := by
  intro t htB x hx
  by_cases htE : (t : ℝ) < E
  · exact canonical_old_of_prefix hIJ ρH ρJ E hE hρ hH t htE x hx
  · exact canonical_tail_of_closed J ρJ E B Q b hJB hE0 hEB hbE hthr closed t
      (le_of_not_gt htE) htB x hx

theorem canonical_vacuous (H : RetainedCoreHistory.{u}) (ρ : ℝ → ℝ) (ε C1 C2 : ℝ) :
    ∀ t : Icc (0 : ℝ) H.toHistory.horizon, (t : ℝ) < 0 →
      ∀ x : (H.toHistory.stageAt t).Carrier,
        (ρ t ^ 2)⁻¹ < metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
          (H.toHistory.stageMetric (H.toHistory.activeStage t) t) ε C1 C2 x,
          W.capTubeHasNeckChart ε :=
  fun t ht => absurd t.2.1 (not_le.2 ht)

theorem canonical_chain (H : ℕ → RetainedCoreHistory.{u}) (ρ : ℕ → ℝ → ℝ)
    (E Q b : ℕ → ℝ) {ε C1 C2 : ℝ} (hE0 : E 0 = 0) (hHE : ∀ n, (H n).horizon = E n)
    (hEnonneg : ∀ n, 0 ≤ E n) (hEB : ∀ n, E n < E (n + 1)) (hbE : ∀ n, b n ≤ E n)
    (hprefix : ∀ n, (H n).toHistory.IsPrefixOf (H (n + 1)).toHistory)
    (hρ : ∀ n (t : ℝ), t ≤ E n → ρ (n + 1) t = ρ n t)
    (hthr : ∀ n (t : ℝ), E n ≤ t → t < E (n + 1) → Q n ≤ (ρ (n + 1) t ^ 2)⁻¹)
    (closed : ∀ n, ∀ T : Icc (0 : ℝ) (H (n + 1)).horizon, (T : ℝ) < (H (n + 1)).horizon →
      ∀ t : Icc (0 : ℝ) ((H (n + 1)).restrict T).toHistory.horizon, b n ≤ (t : ℝ) →
        ∀ x : (((H (n + 1)).restrict T).toHistory.stageAt t).Carrier,
          Q n < metricScalarAt
            (((H (n + 1)).restrict T).toHistory.stageMetric
              (((H (n + 1)).restrict T).toHistory.activeStage t) t) x →
          ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
            (((H (n + 1)).restrict T).toHistory.stageMetric
              (((H (n + 1)).restrict T).toHistory.activeStage t) t) ε C1 C2 x,
            W.capTubeHasNeckChart ε) :
    ∀ n, ∀ t : Icc (0 : ℝ) (H n).toHistory.horizon, (t : ℝ) < E n →
      ∀ x : ((H n).toHistory.stageAt t).Carrier,
        (ρ n t ^ 2)⁻¹ < metricScalarAt
          ((H n).toHistory.stageMetric ((H n).toHistory.activeStage t) t) x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
          ((H n).toHistory.stageMetric ((H n).toHistory.activeStage t) t) ε C1 C2 x,
          W.capTubeHasNeckChart ε := by
  intro n
  induction n with
  | zero =>
    rw [hE0]
    exact canonical_vacuous (H 0) (ρ 0) ε C1 C2
  | succ n ih =>
    exact canonical_step (hprefix n) (ρ n) (ρ (n + 1)) (E n) (E (n + 1)) (Q n) (b n)
      (hHE n) (hHE (n + 1)) (hEnonneg n) (hEB n) (hbE n) (hρ n) (hthr n) ih (closed n)

end DifferentialGeometry.RicciFlow.LongTime
