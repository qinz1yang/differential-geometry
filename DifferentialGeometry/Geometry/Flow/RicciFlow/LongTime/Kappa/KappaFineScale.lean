module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaBarrierWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaFineBarrierCore

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def FineBarrierSpec (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (a₀ E A r₀ qcan Λ ρ : ℝ) (Ctime : ℝ≥0) (c : ℝ × ℝ × ℝ × ℕ) : Prop :=
  0 < c.1 ∧ 0 < c.2.1 ∧ DifferentialGeometry.Geometry.Neck.transitionEnd < c.2.2.1 ∧
  ∀ (H : EventData.ObservedHistory.{u}), Nonempty (InitialIdentification P₀ g₀ H) →
  ∀ (parameters : CutoffParameters), parameters.recenterConstant ≤ Λ →
  ∀ records : ∀ j, GeometricCutoffRecord H j parameters,
  ∀ (t : Icc (0 : ℝ) H.horizon) (W : ℝ), W ≤ E →
    (∀ j : Fin H.eventCount, t.val - W ^ 2 ≤ H.time j.succ → H.time j.succ ≤ t.val →
      parameters.delta (H.time j.succ) ≤ c.1) →
    (∀ j : Fin H.eventCount, t.val - W ^ 2 ≤ H.time j.succ → H.time j.succ ≤ t.val →
      parameters.neckRadius (H.time j.succ) ≤ ρ) →
    (∀ (j : Fin (H.eventCount + 1)) (y : (H.stage j).Carrier), t.val - W ^ 2 ≤ H.time j →
      ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s < t.val →
        qcan < metricScalarAt (H.stageMetric j s) y →
          |derivWithin (fun z => metricScalarAt (H.stageMetric j z) y) (Iic s) s| ≤
            Ctime * metricScalarAt (H.stageMetric j s) y ^ 2) →
    (∀ (i : Fin H.eventCount) (b : (H.event i).RetainedBoundaryIndex),
      t.val - W ^ 2 ≤ H.time i.succ → H.time i.succ < t.val →
      FineCapRealization ((records i).static b) c.2.2.1 c.2.2.2 c.2.1) →
  ∀ (p : (H.stageAt t).Carrier), H.isParabolicallyRmControlledBall t p r₀ →
  ∀ (first : Fin (H.eventCount + 1)) (hle : first ≤ H.activeStage t) (v : ℝ), v ≤ W →
  ∀ q : (H.stage first).Carrier,
    H.regularizedCost first (H.activeStage t) hle t (3 / a₀) 0 v p q < (A : WithTop ℝ) →
    q ∈ H.regularMinimizerEndpoints first (H.activeStage t) hle t (3 / a₀) v p

theorem exists_fineBarrierSpec (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (E A r₀ qcan Λ ρ : ℝ) (Ctime : ℝ≥0) (hE : 0 ≤ E) (hr₀ : 0 < r₀) (hqcan : 0 < qcan)
    (hΛ : 0 < Λ) (hρ : 0 < ρ) :
    ∃ c : ℝ × ℝ × ℝ × ℕ,
      FineBarrierSpec P₀ g₀ (windowBarrierA₀ P₀ g₀) E A r₀ qcan Λ ρ Ctime c := by
  obtain ⟨ha₀, hinit, -⟩ := windowBarrierA₀_spec P₀ g₀
  obtain ⟨m₀, R₀, ε₀, δ₀, hR₀, hε₀, hδ₀, hbarrier⟩ :=
    EventData.ObservedHistory.exists_window_regularCrossing_minimizer_of_fineCapRealization.{u}
      A E r₀ qcan (windowBarrierA₀ P₀ g₀) Λ ρ Ctime hE hr₀ hqcan ha₀ hΛ hρ
  refine ⟨(δ₀, ε₀, R₀, m₀), hδ₀, hε₀, hR₀, ?_⟩
  intro H hid parameters hrecenter records t W hWE hδ hρp hderiv hfine p hball first hle v hvW
    q hcost
  obtain ⟨identification⟩ := hid
  have hstart := hinit H identification
  exact hbarrier H parameters hrecenter records hstart.1 hstart.2 t W hWE hδ hρp hderiv hfine
    p hball first hle v hvW q hcost

def fineBarrierConsts (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (E A r₀ qcan Λ ρ : ℝ) (Ctime : ℝ≥0) : ℝ × ℝ × ℝ × ℕ :=
  if h : 0 ≤ E ∧ 0 < r₀ ∧ 0 < qcan ∧ 0 < Λ ∧ 0 < ρ then
    Classical.choose (exists_fineBarrierSpec P₀ g₀ E A r₀ qcan Λ ρ Ctime h.1 h.2.1
      h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else (1, 1, 1, 0)

theorem fineBarrierConsts_spec (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    {E A r₀ qcan Λ ρ : ℝ} (Ctime : ℝ≥0) (hE : 0 ≤ E) (hr₀ : 0 < r₀) (hqcan : 0 < qcan)
    (hΛ : 0 < Λ) (hρ : 0 < ρ) :
    FineBarrierSpec P₀ g₀ (windowBarrierA₀ P₀ g₀) E A r₀ qcan Λ ρ Ctime
      (fineBarrierConsts P₀ g₀ E A r₀ qcan Λ ρ Ctime) := by
  have h : 0 ≤ E ∧ 0 < r₀ ∧ 0 < qcan ∧ 0 < Λ ∧ 0 < ρ := ⟨hE, hr₀, hqcan, hΛ, hρ⟩
  unfold fineBarrierConsts
  rw [dite_eq_left h]
  exact Classical.choose_spec (exists_fineBarrierSpec P₀ g₀ E A r₀ qcan Λ ρ Ctime
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)

theorem exists_fineCapThreshold (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (D' : ℝ) (m' : ℕ) (ε' : ℝ) :
    ∃ δs : ℝ, 0 < δs ∧ (DifferentialGeometry.Geometry.Neck.transitionEnd ≤ D' → 0 < ε' →
      ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s} {D ε : ℝ}
        {m : ℕ} {b : E.RetainedBoundaryIndex} (S : E.PresentedStaticCap fixed D m ε b),
        CanonicalInsertion S → S.delta ≤ δs →
          FineCapRealization S D' m' ε') := by
  by_cases h : DifferentialGeometry.Geometry.Neck.transitionEnd ≤ D' ∧ 0 < ε'
  · obtain ⟨δs, hδs, hS⟩ := exists_fineCapRealization_of_canonicalInsertion.{u} fixed D' h.1 m' ε' h.2
    exact ⟨δs, hδs, fun _ _ => hS⟩
  · exact ⟨1, one_pos, fun hD hε => (h ⟨hD, hε⟩).elim⟩

def fineCapThreshold.{v} (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (D' : ℝ) (m' : ℕ) (ε' : ℝ) : ℝ :=
  Classical.choose (exists_fineCapThreshold.{v} fixed D' m' ε')

theorem fineCapThreshold_spec (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (D' : ℝ) (m' : ℕ) (ε' : ℝ) :
    0 < fineCapThreshold.{u} fixed D' m' ε' ∧ (DifferentialGeometry.Geometry.Neck.transitionEnd ≤ D' → 0 < ε' →
      ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s} {D ε : ℝ}
        {m : ℕ} {b : E.RetainedBoundaryIndex} (S : E.PresentedStaticCap fixed D m ε b),
        CanonicalInsertion S → S.delta ≤ fineCapThreshold.{u} fixed D' m' ε' →
          FineCapRealization S D' m' ε') :=
  Classical.choose_spec (exists_fineCapThreshold.{u} fixed D' m' ε')

def fineKappaConsts (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) (ΛA Λrec : ℝ)
    (Eb r₀ qcan ρbar : ℝ → ℝ) (Ctime : ℝ≥0) (t : ℝ) : ℝ × ℝ × ℝ × ℕ :=
  fineBarrierConsts P₀ g₀ (Eb t) (ΛA * Eb t) (r₀ t) (qcan t) Λrec (ρbar t) Ctime

def fineCapDelta (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold)
    (ΛA Λrec : ℝ) (Eb r₀ qcan ρbar : ℝ → ℝ) (Ctime : ℝ≥0) (t : ℝ) : ℝ :=
  min (fineKappaConsts P₀ g₀ ΛA Λrec Eb r₀ qcan ρbar Ctime t).1
    (fineCapThreshold.{u} fixed
      (fineKappaConsts P₀ g₀ ΛA Λrec Eb r₀ qcan ρbar Ctime t).2.2.1
      (fineKappaConsts P₀ g₀ ΛA Λrec Eb r₀ qcan ρbar Ctime t).2.2.2
      (fineKappaConsts P₀ g₀ ΛA Λrec Eb r₀ qcan ρbar Ctime t).2.1 / Λrec)

theorem fineCapDelta_pos (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (ΛA : ℝ) {Λrec : ℝ} (Eb r₀ qcan ρbar : ℝ → ℝ) (Ctime : ℝ≥0)
    {t : ℝ} (hE : 0 ≤ Eb t) (hr₀ : 0 < r₀ t) (hqcan : 0 < qcan t) (hΛ : 0 < Λrec)
    (hρ : 0 < ρbar t) :
    0 < fineCapDelta P₀ g₀ fixed ΛA Λrec Eb r₀ qcan ρbar Ctime t :=
  lt_min (fineBarrierConsts_spec P₀ g₀ (A := ΛA * Eb t) Ctime hE hr₀ hqcan hΛ hρ).1
    (div_pos (fineCapThreshold_spec.{u} fixed _ _ _).1 hΛ)

theorem fineWindowBarrier_slice {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (R : RetainedCoreHistory.{u}) (hid : Nonempty (InitialIdentification P g R.toHistory))
    (params : CutoffParameters) (records : ∀ i, GeometricCutoffRecord R.toHistory i params)
    {E A r₀ qcan ρ : ℝ} (Ctime : ℝ≥0) (hE : 0 ≤ E) (hr₀ : 0 < r₀) (hqcan : 0 < qcan)
    (hρ : 0 < ρ) (t : Icc (0 : ℝ) R.toHistory.horizon) (W : ℝ) (hWE : W ≤ E)
    (hδ : ∀ j : Fin R.toHistory.eventCount, t.val - W ^ 2 ≤ R.toHistory.time j.succ →
      R.toHistory.time j.succ ≤ t.val → params.delta (R.toHistory.time j.succ) ≤
        (fineBarrierConsts P g E A r₀ qcan params.recenterConstant ρ Ctime).1)
    (hneck : ∀ j : Fin R.toHistory.eventCount, t.val - W ^ 2 ≤ R.toHistory.time j.succ →
      R.toHistory.time j.succ ≤ t.val → params.neckRadius (R.toHistory.time j.succ) ≤ ρ)
    (hderiv : ∀ (j : Fin (R.toHistory.eventCount + 1)) (y : (R.toHistory.stage j).Carrier),
      t.val - W ^ 2 ≤ R.toHistory.time j →
      ∀ s ∈ Ioo (R.toHistory.time j) (R.toHistory.stageEndTime j), s < t.val →
        qcan < metricScalarAt (R.toHistory.stageMetric j s) y →
          |derivWithin (fun z => metricScalarAt (R.toHistory.stageMetric j z) y) (Iic s) s| ≤
            Ctime * metricScalarAt (R.toHistory.stageMetric j s) y ^ 2)
    (hfine : ∀ (i : Fin R.toHistory.eventCount) (b : (R.toHistory.event i).RetainedBoundaryIndex),
      t.val - W ^ 2 ≤ R.toHistory.time i.succ → R.toHistory.time i.succ < t.val →
      FineCapRealization ((records i).static b)
        (fineBarrierConsts P g E A r₀ qcan params.recenterConstant ρ Ctime).2.2.1
        (fineBarrierConsts P g E A r₀ qcan params.recenterConstant ρ Ctime).2.2.2
        (fineBarrierConsts P g E A r₀ qcan params.recenterConstant ρ Ctime).2.1)
    (x : (R.toHistory.stageAt t).Carrier)
    (hball : R.toHistory.isParabolicallyRmControlledBall t x r₀)
    {Bf : ℝ} (hBf : ScalarFloor R Bf)
    (s : Icc (0 : ℝ) R.toHistory.horizon) (q : (R.toHistory.stageAt s).Carrier)
    (hvW : Real.sqrt ((t : ℝ) - s) ≤ W)
    (hcost : sliceCost R Bf t s x q < (A : WithTop ℝ)) :
    IsRegularMinimizerEnd R Bf t s x q := by
  have hΛ : 0 < params.recenterConstant :=
    lt_of_lt_of_le (by norm_num) params.recenterConstant_ge_four
  obtain ⟨ha₀, hinit, -⟩ := windowBarrierA₀_spec P g
  set a₀ := windowBarrierA₀ P g
  obtain ⟨identification⟩ := hid
  have hstart := hinit R.toHistory identification
  have hfloor := scalarFloor_min R ha₀ hBf records hstart.1 hstart.2
  have hspec := (fineBarrierConsts_spec P g (A := A) Ctime hE hr₀ hqcan hΛ hρ).2.2.2
  unfold sliceCost at hcost
  split_ifs at hcost with hle
  · rw [EventData.ObservedHistory.regularizedCost_eq_of_scalar_lower_bound_le hfloor _ _ hle _
      (min_le_left Bf (3 / a₀)) (min_le_right Bf (3 / a₀))] at hcost
    have hmem := hspec R.toHistory ⟨identification⟩ params le_rfl records t W hWE hδ hneck
      hderiv hfine x hball (R.toHistory.activeStage s) hle (Real.sqrt ((t : ℝ) - s)) hvW q hcost
    refine ⟨hle, ?_⟩
    rw [EventData.ObservedHistory.regularMinimizerEndpoints_eq_of_scalar_lower_bound_le hfloor _ _ hle _
      (min_le_left Bf (3 / a₀)) (min_le_right Bf (3 / a₀))]
    exact hmem
  · exact absurd hcost (not_lt.mpr le_top)

theorem surgeryActionBarrier_of_fineCap {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr Λ : ℝ → ℝ}
    (params : CutoffParameters)
    (records : ∀ n i, GeometricCutoffRecord (F.tower.history n).toHistory i params)
    (hact : ∀ n i b, CanonicalInsertion ((records n i).static b))
    (hδ : ∀ s, 0 ≤ s → params.delta s ≤ δ s) (hΛ : ∀ A, 0 < A → 0 < Λ A)
    (Eb r₀ qcan ρbar : ℝ → ℝ) (hEb : ∀ t, 0 < t → Real.sqrt (t / 2) ≤ Eb t)
    (hr₀ : ∀ t, 0 < t → 0 < r₀ t ∧ r₀ t ≤ nr t / 100)
    (hqcan : ∀ t, 0 < t → 0 < qcan t) (hρbar : ∀ t, 0 < t → 0 < ρbar t)
    (hneck : ∀ t s, 0 < t → t / 2 ≤ s → s ≤ t → params.neckRadius s ≤ ρbar t)
    (Ctime : ℝ≥0)
    (hderiv : ∀ n, ∀ (t : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
      (j : Fin ((F.tower.history n).toHistory.eventCount + 1))
      (y : ((F.tower.history n).toHistory.stage j).Carrier),
      (t : ℝ) / 2 ≤ (F.tower.history n).toHistory.time j →
      ∀ s ∈ Ioo ((F.tower.history n).toHistory.time j)
        ((F.tower.history n).toHistory.stageEndTime j), s < t.val →
        qcan t < metricScalarAt ((F.tower.history n).toHistory.stageMetric j s) y →
          |derivWithin (fun z => metricScalarAt ((F.tower.history n).toHistory.stageMetric j z) y)
              (Iic s) s| ≤
            Ctime * metricScalarAt ((F.tower.history n).toHistory.stageMetric j s) y ^ 2)
    (hfine : ∀ A, 0 < A → ∀ t, 0 < t → ∀ s ∈ Icc (t / 2) t,
      α A s ≤ fineCapDelta P g params.fixed (Λ A) params.recenterConstant Eb r₀ qcan ρbar
        Ctime t) :
    SurgeryActionBarrier F δ α nr Λ := by
  intro A hA n R H t p r hr hacc hsmall hvol b hbt hb seedTrace x hx ϱ₀ hϱ₀ hball Bf hBf v hv
  have hr0 : 0 < r := hsmall.1
  have ht0 : 0 < (t : ℝ) := by nlinarith
  have hid : Nonempty (InitialIdentification P g R.toHistory) := ⟨F.tower.initial n⟩
  obtain ⟨hv2, -, hsq, hvE, hslice⟩ := halfClock_slice_facts R hr hb hv
  refine ⟨?_, fun _ => cutoffValue_attained R hid (records n) hBf hbt seedTrace x hr0
    hv.1 hv2 hr hslice⟩
  intro q hq
  have hΛrec : 0 < params.recenterConstant :=
    lt_of_lt_of_le (by norm_num) params.recenterConstant_ge_four
  obtain ⟨hr₀t, hr₀nr⟩ := hr₀ t ht0
  have hEt := hEb t ht0
  have hE0 : 0 ≤ Eb t := (Real.sqrt_nonneg _).trans hEt
  have hE2 : (t : ℝ) - Real.sqrt ((t : ℝ) / 2) ^ 2 = (t : ℝ) / 2 := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hball' : H.isParabolicallyRmControlledBall t x (r₀ t) :=
    EventData.ObservedHistory.isParabolicallyRmControlledBall.mono_radius _ hball hr₀t (hr₀nr.trans hϱ₀)
  have hthr := (fineCapThreshold_spec.{u} params.fixed
    (fineKappaConsts P g (Λ A) params.recenterConstant Eb r₀ qcan ρbar Ctime t).2.2.1
    (fineKappaConsts P g (Λ A) params.recenterConstant Eb r₀ qcan ρbar Ctime t).2.2.2
    (fineKappaConsts P g (Λ A) params.recenterConstant Eb r₀ qcan ρbar Ctime t).2.1).2
  have hspec := fineBarrierConsts_spec P g (A := Λ A * Eb t) Ctime hE0 hr₀t (hqcan t ht0)
    hΛrec (hρbar t ht0)
  have hα := hfine A hA t ht0
  have hrt : r ≤ Real.sqrt ((t : ℝ) / 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  refine fineWindowBarrier_slice (A := Λ A * Eb t) R hid params (records n) Ctime hE0 hr₀t
    (hqcan t ht0) (hρbar t ht0) t (Real.sqrt ((t : ℝ) / 2)) hEt ?_ ?_ ?_ ?_ x hball' hBf _ q ?_ ?_
  · intro j hj1 hj2
    rw [hE2] at hj1
    have htime0 : 0 ≤ H.time j.succ := by linarith
    exact (hδ _ htime0).trans ((hacc _ ⟨hj1, hj2⟩).le.trans
      ((hα _ ⟨hj1, hj2⟩).trans (min_le_left _ _)))
  · intro j hj1 hj2
    rw [hE2] at hj1
    exact hneck t _ ht0 hj1 hj2
  · intro j y hj s hs hst hqs
    rw [hE2] at hj
    exact hderiv n t j y hj s hs hst hqs
  · intro i b hi1 hi2
    rw [hE2] at hi1
    have htime0 : 0 ≤ H.time i.succ := by linarith
    have hdel : params.delta (H.time i.succ) ≤
        fineCapThreshold.{u} params.fixed
          (fineKappaConsts P g (Λ A) params.recenterConstant Eb r₀ qcan ρbar Ctime t).2.2.1
          (fineKappaConsts P g (Λ A) params.recenterConstant Eb r₀ qcan ρbar Ctime t).2.2.2
          (fineKappaConsts P g (Λ A) params.recenterConstant Eb r₀ qcan ρbar Ctime t).2.1
          / params.recenterConstant :=
      (hδ _ htime0).trans ((hacc _ ⟨hi1, hi2.le⟩).le.trans
        ((hα _ ⟨hi1, hi2.le⟩).trans (min_le_right _ _)))
    refine hthr hspec.2.2.1.le hspec.2.1 ((records n i).static b) (hact n i b) ?_
    refine (staticCap_delta_le (records n i) b).trans ?_
    have hmul := mul_le_mul_of_nonneg_left hdel hΛrec.le
    rwa [mul_div_cancel₀ _ hΛrec.ne'] at hmul
  · rw [hsq]
    exact hvE
  · refine lt_of_le_of_lt hq (WithTop.coe_lt_coe.mpr ?_)
    have hΛA := hΛ A hA
    nlinarith

end DifferentialGeometry.RicciFlow.LongTime
