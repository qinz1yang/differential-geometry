module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaFineScale
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.WindowMetricGeometry

public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Mono

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
  {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}

theorem FineCapRealization.mono {S : E.PresentedStaticCap fixed D m ε b}
    {D' D'' ε' ε'' : ℝ} {m' m'' : ℕ} (h : FineCapRealization S D' m' ε')
    (hD'' : 0 < D'') (hDD : D'' ≤ D') (hcap : DifferentialGeometry.Geometry.Neck.transitionEnd < D'' + 1)
    (hm : m'' ≤ m') (hε : ε' ≤ ε'') : FineCapRealization S D'' m'' ε'' := by
  exact DifferentialGeometry.RicciFlow.Surgery.StandardCap.FineCapRealization.mono
    h hD'' hDD hcap hm hε

theorem fineCapRealization_of_sameCap (S : E.PresentedStaticCap fixed D m ε b)
    {D' ε' : ℝ} {m' : ℕ} (S' : E.PresentedStaticCap fixed D' m' ε' b)
    (hS' : S'.hasCanonicalWindow) (hscale : S'.neck.scale = S.neck.scale)
    (hcap : ∀ z, S'.inclusion (S'.witness.cap z) = S.inclusion (S.witness.cap z)) :
    FineCapRealization S D' m' ε' := by
  exact DifferentialGeometry.RicciFlow.Surgery.StandardCap.fineCapRealization_of_sameCap
    S S' hS' hscale hcap

end Mono

theorem surgeryActionBarrier_of_fineReal {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr Λ : ℝ → ℝ}
    (params : CutoffParameters)
    (records : ∀ n i, GeometricCutoffRecord (F.tower.history n).toHistory i params)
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
    (hreal : ∀ A, 0 < A → ∀ n (t : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon),
      0 < (t : ℝ) → ∀ (i : Fin (F.tower.history n).toHistory.eventCount) b,
      (t : ℝ) / 2 ≤ (F.tower.history n).toHistory.time i.succ →
      (F.tower.history n).toHistory.time i.succ < t →
      ∃ (D' ε' : ℝ) (m' : ℕ),
        (fineKappaConsts P g (Λ A) params.recenterConstant Eb r₀ qcan ρbar Ctime t).2.2.1
          ≤ D' ∧
        (fineKappaConsts P g (Λ A) params.recenterConstant Eb r₀ qcan ρbar Ctime t).2.2.2
          ≤ m' ∧
        ε' ≤ (fineKappaConsts P g (Λ A) params.recenterConstant Eb r₀ qcan ρbar Ctime t).2.1 ∧
        FineCapRealization ((records n i).static b) D' m' ε')
    (hfineδ : ∀ A, 0 < A → ∀ t, 0 < t → ∀ s ∈ Icc (t / 2) t,
      α A s ≤ (fineKappaConsts P g (Λ A) params.recenterConstant Eb r₀ qcan ρbar Ctime t).1) :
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
  have hspec := fineBarrierConsts_spec P g (A := Λ A * Eb t) Ctime hE0 hr₀t (hqcan t ht0)
    hΛrec (hρbar t ht0)
  have hα := hfineδ A hA t ht0
  have hrt : r ≤ Real.sqrt ((t : ℝ) / 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  refine fineWindowBarrier_slice (A := Λ A * Eb t) R hid params (records n) Ctime hE0 hr₀t
    (hqcan t ht0) (hρbar t ht0) t (Real.sqrt ((t : ℝ) / 2)) hEt ?_ ?_ ?_ ?_ x hball' hBf _ q ?_ ?_
  · intro j hj1 hj2
    rw [hE2] at hj1
    have htime0 : 0 ≤ H.time j.succ := by linarith
    exact (hδ _ htime0).trans ((hacc _ ⟨hj1, hj2⟩).le.trans (hα _ ⟨hj1, hj2⟩))
  · intro j hj1 hj2
    rw [hE2] at hj1
    exact hneck t _ ht0 hj1 hj2
  · intro j y hj s hs hst hqs
    rw [hE2] at hj
    exact hderiv n t j y hj s hs hst hqs
  · intro i b hi1 hi2
    rw [hE2] at hi1
    obtain ⟨D', ε', m', hD', hm', hε', hfine⟩ := hreal A hA n t ht0 i b hi1 hi2
    have hR := hspec.2.2.1
    exact DifferentialGeometry.RicciFlow.Surgery.StandardCap.FineCapRealization.mono hfine
      (DifferentialGeometry.Geometry.Neck.transitionEnd_pos.trans hR) hD' (by linarith) hm' hε'
  · rw [hsq]
    exact hvE
  · refine lt_of_le_of_lt hq (WithTop.coe_lt_coe.mpr ?_)
    have hΛA := hΛ A hA
    nlinarith

end DifferentialGeometry.RicciFlow.LongTime
