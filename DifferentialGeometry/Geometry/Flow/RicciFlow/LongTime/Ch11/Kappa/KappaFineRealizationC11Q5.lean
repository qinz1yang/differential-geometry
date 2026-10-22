import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Kappa.KappaFineScaleC11Q5
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPortC11P

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Mono

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
  {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}

theorem FineCapRealization_C11Q5.mono {S : E.PresentedStaticCap fixed D m ε b}
    {D' D'' ε' ε'' : ℝ} {m' m'' : ℕ} (h : FineCapRealization_C11Q5 S D' m' ε')
    (hD'' : 0 < D'') (hDD : D'' ≤ D') (hcap : StandardCap.transitionEnd < D'' + 1)
    (hm : m'' ≤ m') (hε : ε' ≤ ε'') : FineCapRealization_C11Q5 S D'' m'' ε'' := by
  obtain ⟨x₀, δ, k, d, w, J, hJ, hscale, hmetric, hcover⟩ := h
  let hsub : standardCapWindow D'' ≤ standardCapWindow D' :=
    fun _ hx => hx.trans_le (add_le_add hDD (le_refl 1))
  refine ⟨x₀, δ, k, d, (w.weakenOrderAccuracy hm hε).restrictWindow hD'' hDD,
    J ∘ TopologicalSpace.Opens.inclusion hsub,
    hJ.comp (isSmoothEmbedding_opens_inclusion hsub) (by simp), hscale, ?_, ?_⟩
  · intro x v z
    rw [StandardCap.CanonicalStaticInsertionWitness.restrictWindow_windowMetric,
      StandardCap.CanonicalStaticInsertionWitness.weakenOrderAccuracy_windowMetric]
    refine (hmetric (TopologicalSpace.Opens.inclusion hsub x) v z).trans ?_
    have hmd : MDifferentiableAt ThreeModel ThreeModel J
        (TopologicalSpace.Opens.inclusion hsub x) :=
      hJ.contMDiff.mdifferentiableAt (by simp)
    have hmd' : MDifferentiableAt ThreeModel ThreeModel (TopologicalSpace.Opens.inclusion hsub) x :=
      (contMDiff_inclusion (I := ThreeModel) (n := ∞) hsub).contMDiffAt.mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    rw [mfderiv_comp_apply x (f := TopologicalSpace.Opens.inclusion hsub) (g := J) hmd hmd' v,
      mfderiv_comp_apply x (f := TopologicalSpace.Opens.inclusion hsub) (g := J) hmd hmd' z,
      mfderiv_opens_incl (I := ThreeModel) hsub x]
    rfl
  · intro z
    obtain ⟨x, hx, hpoint⟩ := hcover z
    refine ⟨⟨x.val, hx.trans_lt hcap⟩, hx, ?_⟩
    change J ⟨x.val, (hx.trans_lt hcap).trans_le (add_le_add hDD (le_refl 1))⟩ = _
    exact hpoint

theorem fineCapRealization_of_sameCap_C11Q5 (S : E.PresentedStaticCap fixed D m ε b)
    {D' ε' : ℝ} {m' : ℕ} (S' : E.PresentedStaticCap fixed D' m' ε' b)
    (hS' : S'.hasCanonicalWindow) (hscale : S'.neck.scale = S.neck.scale)
    (hcap : ∀ z, S'.inclusion (S'.witness.cap z) = S.inclusion (S.witness.cap z)) :
    FineCapRealization_C11Q5 S D' m' ε' := by
  obtain ⟨x₀, δ, k, d, w, hsc, hmetric, hcover⟩ := hS'
  refine ⟨x₀, δ, k, d, w, S'.window, S'.window_smooth, hsc.trans hscale, ?_, ?_⟩
  · intro x v z
    rw [← hscale]
    exact hmetric x v z
  · intro z
    obtain ⟨x, hx, hpoint⟩ := hcover z
    exact ⟨x, hx, hpoint.trans (hcap z)⟩

end Mono

theorem surgeryActionBarrier_of_fineReal_C11Q5 {P : OrientedThreeStage.{u}} {g : P.Metric}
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
        (fineKappaConsts_C11Q5 P g (Λ A) params.recenterConstant Eb r₀ qcan ρbar Ctime t).2.2.1
          ≤ D' ∧
        (fineKappaConsts_C11Q5 P g (Λ A) params.recenterConstant Eb r₀ qcan ρbar Ctime t).2.2.2
          ≤ m' ∧
        ε' ≤ (fineKappaConsts_C11Q5 P g (Λ A) params.recenterConstant Eb r₀ qcan ρbar Ctime t).2.1 ∧
        FineCapRealization_C11Q5 ((records n i).static b) D' m' ε')
    (hfineδ : ∀ A, 0 < A → ∀ t, 0 < t → ∀ s ∈ Icc (t / 2) t,
      α A s ≤ (fineKappaConsts_C11Q5 P g (Λ A) params.recenterConstant Eb r₀ qcan ρbar Ctime t).1) :
    SurgeryActionBarrier_C11Q F δ α nr Λ := by
  intro A hA n R H t p r hr hacc hsmall hvol b hbt hb seedTrace x hx ϱ₀ hϱ₀ hball Bf hBf v hv
  have hr0 : 0 < r := hsmall.1
  have ht0 : 0 < (t : ℝ) := by nlinarith
  have hid : Nonempty (InitialIdentification P g R.toHistory) := ⟨F.tower.initial n⟩
  obtain ⟨hv2, -, hsq, hvE, hslice⟩ := halfClock_slice_facts_C11Q2 R hr hb hv
  refine ⟨?_, fun _ => cutoffValue_attained_C11Q2 R hid (records n) hBf hbt seedTrace x hr0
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
    ObservedHistory.isParabolicallyRmControlledBall.mono_radius _ hball hr₀t (hr₀nr.trans hϱ₀)
  have hspec := fineBarrierConsts_spec_C11Q5 P g (A := Λ A * Eb t) Ctime hE0 hr₀t (hqcan t ht0)
    hΛrec (hρbar t ht0)
  have hα := hfineδ A hA t ht0
  have hrt : r ≤ Real.sqrt ((t : ℝ) / 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  refine fineWindowBarrier_slice_C11Q5 (A := Λ A * Eb t) R hid params (records n) Ctime hE0 hr₀t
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
    exact hfine.mono (StandardCap.transitionEnd_pos.trans hR) hD' (by linarith) hm' hε'
  · rw [hsq]
    exact hvE
  · refine lt_of_le_of_lt hq (WithTop.coe_lt_coe.mpr ?_)
    have hΛA := hΛ A hA
    nlinarith

end DifferentialGeometry.RicciFlow.LongTime
