import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyPinching
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryExtendAt
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryPrefix
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedSlabEndpoints
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SeedsKL84Sub86RmBound_O22

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section Pointwise

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X]

theorem inFixedHamiltonIveyRegion_zero_P6HP (g : SmoothRiemannianMetric ThreeModel X) (x : X) :
    InFixedHamiltonIveyRegion g 0 x := by
  apply (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion g 0 x).mpr
  obtain ⟨B, hB⟩ := exists_orthonormalBasisAt g x (by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    simp)
  have hmin := leastCurvatureOperatorEigenvalueAt_eq_sectionalMin g x B hB
    (metricAlgebraicCurvatureTensorAt g x)
  have hscal := DifferentialGeometry.RicciFlow.LongTime.metricScalarAt_eq_two_mul_sum_orderedSectional_O22 g x B hB
  have hanti := orderedSectionalCurvaturesAt_antitone x B (metricAlgebraicCurvatureTensorAt g x)
  have h12 := hanti (show (1 : Fin 3) ≤ 2 by decide)
  have h02 := hanti (show (0 : Fin 3) ≤ 2 by decide)
  rw [Fin.sum_univ_three] at hscal
  change 0 ≤ _ ∨ fixedHamiltonIveyBarrier 0 (-_) ≤ metricScalarAt g x
  right
  rw [hmin, hscal]
  simp only [fixedHamiltonIveyBarrier, zero_mul, Real.log_zero, zero_sub]
  linarith

theorem inFixedHamiltonIveyRegion_of_le_P6HP {g : SmoothRiemannianMetric ThreeModel X} {x : X}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h : InFixedHamiltonIveyRegion g b x) :
    InFixedHamiltonIveyRegion g a x := by
  rcases ha.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact inFixedHamiltonIveyRegion_zero_P6HP g x
  · apply (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion g a x).mpr
    exact fixedHamiltonIveyRegion_antitoneOn (show a ∈ Ioi (0 : ℝ) from hpos)
      (show b ∈ Ioi (0 : ℝ) from hpos.trans_le hab) hab
      ((inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion g b x).mp h)

end Pointwise

theorem hiIncoming_of_start_P6HP {P : OrientedThreeStage.{u}} {a s : ℝ} (I : P.IncomingSlab a s)
    {a₀ : ℝ} (hA : 0 < a₀ + a)
    (h0 : ∀ x, InFixedHamiltonIveyRegion (I.flow.base.metric a) (a₀ + a) x ∧
      -3 / (a₀ + a) ≤ metricScalarAt (I.flow.base.metric a) x)
    (t : ℝ) (ht : t ∈ Ico a s) (x : P.Carrier) :
    InFixedHamiltonIveyRegion (I.flow.base.metric t) (a₀ + t) x := by
  have h := I.fixedHamiltonIveyRegion_and_scalar_lower hA (fun y => (h0 y).1)
    (fun y => (h0 y).2) t ht x
  have heq : a₀ + a + t - a = a₀ + t := by ring
  rw [heq] at h
  exact h.1

section History

variable (H : ObservedHistory.{u}) {p : CutoffParameters}
  (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i p) {a₀ : ℝ} (ha₀ : 0 < a₀)
  (hHI : ∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x ∧
    -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x)

include records ha₀ hHI

theorem ObservedHistory.hiActive_of_records_P6HP (τ : Icc (0 : ℝ) H.horizon)
    (x : (H.stageAt τ).Carrier) :
    InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage τ) τ) (a₀ + τ) x :=
  ((H.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ (fun x => (hHI x).1)
    (fun x => (hHI x).2)).1 (H.activeStage τ) τ (H.activeStage_mem τ) x).1

theorem ObservedHistory.hiEvent_of_records_P6HP (i : Fin H.eventCount) (t : ℝ)
    (ht : t ∈ Ico (H.time i.castSucc) (H.time i.succ)) (x : (H.stage i.castSucc).Carrier) :
    InFixedHamiltonIveyRegion ((H.event i).incoming.flow.base.metric t) (a₀ + t) x := by
  have hd : t ∈ H.stageDomain i.castSucc := by
    simpa only [ObservedHistory.stageDomain, Fin.lastCases_castSucc] using ht
  have h := ((H.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ (fun x => (hHI x).1)
    (fun x => (hHI x).2)).1 i.castSucc t hd x).1
  simpa only [ObservedHistory.stageMetric, Fin.lastCases_castSucc] using h

theorem ObservedHistory.hiLast_of_records_P6HP (x : (H.stage (Fin.last H.eventCount)).Carrier) :
    InFixedHamiltonIveyRegion (H.initialMetric (Fin.last H.eventCount))
        (a₀ + H.time (Fin.last H.eventCount)) x ∧
      -3 / (a₀ + H.time (Fin.last H.eventCount)) ≤
        metricScalarAt (H.initialMetric (Fin.last H.eventCount)) x := by
  have hd : H.time (Fin.last H.eventCount) ∈ H.stageDomain (Fin.last H.eventCount) := by
    simp only [ObservedHistory.stageDomain, Fin.lastCases_last]
    exact ⟨le_rfl, H.time_le_horizon⟩
  have h := (H.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ (fun x => (hHI x).1)
    (fun x => (hHI x).2)).1 (Fin.last H.eventCount) (H.time (Fin.last H.eventCount)) hd x
  rw [H.stageMetric_initial] at h
  exact h

theorem ObservedHistory.hiSlab_of_records_P6HP {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG0 : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (t : ℝ) (ht : t ∈ Ico (H.time (Fin.last H.eventCount)) s)
    (x : (H.stage (Fin.last H.eventCount)).Carrier) :
    InFixedHamiltonIveyRegion (G.flow.base.metric t) (a₀ + t) x := by
  have hlast := H.hiLast_of_records_P6HP records ha₀ hHI
  refine hiIncoming_of_start_P6HP G (add_pos_of_pos_of_nonneg ha₀ (H.time_nonneg _)) ?_ t ht x
  intro y
  rw [hG0]
  exact hlast y

end History

theorem finalSlab_restrictIncoming_initial_P6HP (K : RetainedCoreHistory.{u})
    (hfin : K.time (Fin.last K.eventCount) < K.horizon)
    (G : (K.stage (Fin.last K.eventCount)).IncomingSlab (K.time (Fin.last K.eventCount)) K.horizon)
    (hG : G = (K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl) :
    G.flow.base.metric (K.time (Fin.last K.eventCount)) =
      K.initialMetric (Fin.last K.eventCount) := by
  rw [hG]
  exact K.final_initial hfin

theorem hpinX_of_initial_P6HP {H : ℕ → RetainedCoreHistory.{u}} {s t : ℕ → ℝ}
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n))
    (hGi : ∀ n, (G n).flow.base.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) (hts : ∀ n, t n < s n)
    {pF : ℕ → CutoffParameters}
    (recordsF : ∀ n i, GeometricCutoffRecord (H n).toHistory i (pF n))
    {a₀ : ℕ → ℝ} (ha₀ : ∀ n, 0 < a₀ n)
    (hHI : ∀ n x, InFixedHamiltonIveyRegion ((H n).initialMetric 0) (a₀ n) x ∧
      -3 / a₀ n ≤ metricScalarAt ((H n).initialMetric 0) x)
    (Hs : ℕ → ObservedHistory.{u})
    (hHs : Hs = fun n => ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory) :
    ∀ n (τ : Icc (0 : ℝ) (Hs n).horizon) (x : ((Hs n).stageAt τ).Carrier),
      InFixedHamiltonIveyRegion ((Hs n).stageMetric ((Hs n).activeStage τ) τ) (a₀ n + τ) x := by
  subst hHs
  intro n τ x
  exact ObservedHistory.hiActive_of_records_P6HP
    ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory
    (fun i => (recordsF n i).extendHorizon (t n) ((hend n).symm.le.trans (hat n).le)
      ((G n).closedPrefix (t n) (hat n) (hts n)) (hGi n))
    (ha₀ n) (hHI n) τ x

theorem hpin_of_hpinX_P6HP (Hs : ℕ → ObservedHistory.{u}) (a₀X : ℕ → ℝ)
    (ha₀X : ∀ n, 0 ≤ a₀X n)
    (hpinX : ∀ n (τ : Icc (0 : ℝ) (Hs n).horizon) (x : ((Hs n).stageAt τ).Carrier),
      InFixedHamiltonIveyRegion ((Hs n).stageMetric ((Hs n).activeStage τ) τ) (a₀X n + τ) x) :
    ∀ n (τ : Icc (0 : ℝ) (Hs n).horizon) (x : ((Hs n).stageAt τ).Carrier),
      InFixedHamiltonIveyRegion ((Hs n).stageMetric ((Hs n).activeStage τ) τ) (0 + τ) x :=
  fun n τ x => inFixedHamiltonIveyRegion_of_le_P6HP (by simpa using τ.2.1)
    (add_le_add (ha₀X n) le_rfl) (hpinX n τ x)

theorem hpin_of_initial_P6HP {K : ℕ → RetainedCoreHistory.{u}} {pF : ℕ → CutoffParameters}
    (recordsF : ∀ n i, GeometricCutoffRecord (K n).toHistory i (pF n))
    {a₀ : ℕ → ℝ} (ha₀ : ∀ n, 0 < a₀ n)
    (hHI : ∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀ n) x ∧
      -3 / a₀ n ≤ metricScalarAt ((K n).initialMetric 0) x) :
    ∀ᶠ n in atTop, ∀ (τ' : Icc (0 : ℝ) (K n).toHistory.horizon)
      (x : ((K n).toHistory.stageAt τ').Carrier),
      InFixedHamiltonIveyRegion
        ((K n).toHistory.stageMetric ((K n).toHistory.activeStage τ') τ') (0 + τ') x :=
  .of_forall (hpin_of_hpinX_P6HP (fun n => (K n).toHistory) a₀ (fun n => (ha₀ n).le)
    (fun n => ObservedHistory.hiActive_of_records_P6HP (K n).toHistory (recordsF n) (ha₀ n)
      (hHI n)))

theorem hpinch_of_initial_P6HP {A : ℝ} (hA : 0 < A) :
    ∃ Phi : ℝ → ℝ, Perelman.AdmissiblePinchingFunction Phi ∧
    ∀ (K : ℕ → RetainedCoreHistory.{u}) (pF : ℕ → CutoffParameters)
      (_recordsF : ∀ n i, GeometricCutoffRecord (K n).toHistory i (pF n)) (a₀ T₀ : ℕ → ℝ),
      (∀ n, 0 < a₀ n) → (∀ n, A ≤ a₀ n + T₀ n) →
      (∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀ n) x ∧
        -3 / a₀ n ≤ metricScalarAt ((K n).initialMetric 0) x) →
      (∀ n (i : Fin (K n).eventCount), Perelman.PhiAlmostNonnegative
        ((K n).toHistory.event i).incoming.flow
        (Ico ((K n).time i.castSucc) ((K n).time i.succ) ∩ Ici (T₀ n)) Phi) ∧
      ∀ (s : ℕ → ℝ) (G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
          ((K n).time (Fin.last (K n).eventCount)) (s n)),
        (∀ n, (G n).flow.base.metric ((K n).time (Fin.last (K n).eventCount)) =
          (K n).initialMetric (Fin.last (K n).eventCount)) →
        ∀ n, Perelman.PhiAlmostNonnegative (G n).flow
          (Ico ((K n).time (Fin.last (K n).eventCount)) (s n) ∩ Ici (T₀ n)) Phi := by
  obtain ⟨Phi, hPhi, hP⟩ :=
    Perelman.exists_admissiblePinchingFunction_phiAlmostNonnegative_of_fixedHamiltonIveyRegion.{u}
      hA
  refine ⟨Phi, hPhi, ?_⟩
  intro K pF recordsF a₀ T₀ ha₀ hAT hHI
  refine ⟨fun n i => ?_, fun s G hG n => ?_⟩
  · exact hP _ _ _ _ (fun t => a₀ n + t)
      (fun t ht => (hAT n).trans (add_le_add le_rfl ht.2))
      (fun t ht x => (K n).toHistory.hiEvent_of_records_P6HP (recordsF n) (ha₀ n) (hHI n) i t
        ht.1 x)
  · exact hP _ _ _ _ (fun t => a₀ n + t)
      (fun t ht => (hAT n).trans (add_le_add le_rfl ht.2))
      (fun t ht x => (K n).toHistory.hiSlab_of_records_P6HP (recordsF n) (ha₀ n) (hHI n) (G n)
        (hG n) t ht.1 x)

theorem hpinch_anchor_of_initial_P6HP {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ Phi : ℝ → ℝ, Perelman.AdmissiblePinchingFunction Phi ∧
    ∀ (K : ℕ → RetainedCoreHistory.{u}) (j : ∀ n, Fin (K n).eventCount)
      (pF : ℕ → CutoffParameters)
      (_recordsF : ∀ n i, GeometricCutoffRecord ((K n).prefixAt (j n).castSucc).toHistory i (pF n)),
      (∀ n x,
        InFixedHamiltonIveyRegion (((K n).prefixAt (j n).castSucc).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt (((K n).prefixAt (j n).castSucc).initialMetric 0) x) →
      ∀ n, ((K n).prefixAt (j n).castSucc).EventSlabsPinched Phi ∧
        Perelman.PhiAlmostNonnegative ((K n).toHistory.event (j n)).incoming.flow
          (Ico ((K n).time (j n).castSucc) ((K n).time (j n).succ)) Phi := by
  obtain ⟨Phi, hPhi, hP⟩ :=
    Perelman.exists_admissiblePinchingFunction_phiAlmostNonnegative_of_fixedHamiltonIveyRegion.{u}
      ha₀
  refine ⟨Phi, hPhi, ?_⟩
  intro K j pF recordsF hHI n
  refine ⟨fun i => ?_, ?_⟩
  · exact hP _ _ _ _ (fun t => a₀ + t)
      (fun t ht => le_add_of_nonneg_right
        ((((K n).prefixAt (j n).castSucc).toHistory.time_nonneg _).trans ht.1))
      (fun t ht x => ((K n).prefixAt (j n).castSucc).toHistory.hiEvent_of_records_P6HP
        (recordsF n) ha₀ (hHI n) i t ht x)
  · have hlast := ((K n).prefixAt (j n).castSucc).toHistory.hiLast_of_records_P6HP
      (recordsF n) ha₀ (hHI n)
    have h0 : ∀ x, InFixedHamiltonIveyRegion
        (((K n).toHistory.event (j n)).incoming.flow.base.metric ((K n).time (j n).castSucc))
        (a₀ + (K n).time (j n).castSucc) x ∧ -3 / (a₀ + (K n).time (j n).castSucc) ≤
        metricScalarAt
          (((K n).toHistory.event (j n)).incoming.flow.base.metric ((K n).time (j n).castSucc))
          x := by
      intro x
      rw [(K n).toHistory.event_initial (j n)]
      exact hlast x
    exact hP _ _ _ _ (fun t => a₀ + t)
      (fun t ht => le_add_of_nonneg_right (((K n).toHistory.time_nonneg _).trans ht.1))
      (fun t ht x => hiIncoming_of_start_P6HP ((K n).toHistory.event (j n)).incoming
        (add_pos_of_pos_of_nonneg ha₀ ((K n).toHistory.time_nonneg _)) h0 t ht x)

theorem hpinch_anchorFinal_of_initial_P6HP {A : ℝ} (hA : 0 < A) :
    ∃ Phi : ℝ → ℝ, Perelman.AdmissiblePinchingFunction Phi ∧
    ∀ (K : ℕ → RetainedCoreHistory.{u}) (pF : ℕ → CutoffParameters)
      (_recordsF : ∀ n i,
        GeometricCutoffRecord ((K n).prefixAt (Fin.last (K n).eventCount)).toHistory i (pF n))
      (a₀ T₀ : ℕ → ℝ), (∀ n, 0 < a₀ n) → (∀ n, A ≤ a₀ n + T₀ n) →
      (∀ n x,
        InFixedHamiltonIveyRegion (((K n).prefixAt (Fin.last (K n).eventCount)).initialMetric 0)
          (a₀ n) x ∧
        -3 / a₀ n ≤ metricScalarAt (((K n).prefixAt (Fin.last (K n).eventCount)).initialMetric 0)
          x) →
      ∀ (G : ∀ n, ((K n).stage (Fin.last (K n).eventCount)).IncomingSlab
          ((K n).time (Fin.last (K n).eventCount)) (K n).horizon),
        (∀ n, (G n).flow.base.metric ((K n).time (Fin.last (K n).eventCount)) =
          (K n).initialMetric (Fin.last (K n).eventCount)) →
      ∀ n, (∀ i : Fin ((K n).prefixAt (Fin.last (K n).eventCount)).eventCount,
          Perelman.PhiAlmostNonnegative
            (((K n).prefixAt (Fin.last (K n).eventCount)).toHistory.event i).incoming.flow
            (Ico (((K n).prefixAt (Fin.last (K n).eventCount)).time i.castSucc)
              (((K n).prefixAt (Fin.last (K n).eventCount)).time i.succ) ∩ Ici (T₀ n)) Phi) ∧
        Perelman.PhiAlmostNonnegative (G n).flow
          (Ico ((K n).time (Fin.last (K n).eventCount)) (K n).horizon ∩ Ici (T₀ n)) Phi := by
  obtain ⟨Phi, hPhi, hP⟩ := hpinch_of_initial_P6HP.{u} hA
  refine ⟨Phi, hPhi, ?_⟩
  intro K pF recordsF a₀ T₀ ha₀ hAT hHI G hG n
  have h := hP (fun n => (K n).prefixAt (Fin.last (K n).eventCount)) pF recordsF a₀ T₀ ha₀ hAT hHI
  exact ⟨h.1 n, h.2 (fun n => (K n).horizon) G hG n⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
