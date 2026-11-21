module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutoffRecordTracedRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CurvatureBallBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventTracedRegionConstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SubArith

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.VolumeComparison DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow
open scoped NNReal Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hev {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ) :
    ∀ n, ∀ {a t : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon} {τ r K Λ : ℝ},
      0 < τ → 0 < r → 0 < K → 1 ≤ Λ → 2 * (9 * K) < Λ ^ 2 → Real.exp (9 * K * τ) < 2 →
      a.val = t.val - τ * r ^ 2 → ∀ (hat : a ≤ t), (F.tower.history n).toHistory.time ((F.tower.history n).toHistory.activeStage t) = t.val → 0 < t.val →
      ∀ {p y : ((F.tower.history n).toHistory.stageAt t).Carrier},
      y ∈ riemannianBallOf ((F.tower.history n).toHistory.stageMetric ((F.tower.history n).toHistory.activeStage t) t) p r →
      ∀ (Y : BackwardPointTrace (F.tower.history n).toHistory ((F.tower.history n).toHistory.activeStage a) ((F.tower.history n).toHistory.activeStage t) ((F.tower.history n).toHistory.activeStage_mono hat) y),
      (∀ (v : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon) (hav : a ≤ v) (hvt : v ≤ t),
        ∀ q ∈ riemannianBallOf ((F.tower.history n).toHistory.stageMetric ((F.tower.history n).toHistory.activeStage v) v)
          (Y.point ((F.tower.history n).toHistory.activeStage v) ((F.tower.history n).toHistory.activeStage_mono hav) ((F.tower.history n).toHistory.activeStage_mono hvt)) (20 * r),
        Real.sqrt (normSq0S ((F.tower.history n).toHistory.stageMetric ((F.tower.history n).toHistory.activeStage v) v) q 4
          (metricRm04At ((F.tower.history n).toHistory.stageMetric ((F.tower.history n).toHistory.activeStage v) v) q)) ≤ K / r ^ 2) →
      (∀ (i : Fin (F.tower.history n).toHistory.eventCount), (F.tower.history n).toHistory.activeStage a ≤ i.castSucc → i.succ ≤ (F.tower.history n).toHistory.activeStage t →
        ∀ j, (Hp.records n i).delta j ≤ 1 / 8646) →
      (∀ (i : Fin (F.tower.history n).toHistory.eventCount), (F.tower.history n).toHistory.activeStage a ≤ i.castSucc → i.succ ≤ (F.tower.history n).toHistory.activeStage t →
        ∀ h, Λ * (Hp.records n i).nominalRadius h ≤ r) →
      (F.tower.history n).toHistory.isTracedRegion t p (2 * r) (τ * r ^ 2) (K / r ^ 2) :=
  fun n => record_seed_tracedRegion_event (F.tower.history n).toHistory Hp.parameters (Hp.records n)

end DifferentialGeometry.RicciFlow.LongTime

end

end

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem isTracedRegion_of_scalarBound {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ) {C : ℝ}
    (hCrm : ∀ (s : RegularSlice F.observation)
      (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon), (v : ℝ) ≤ s.time →
      ∀ (x : ((sliceTowerHistory s).stage ((sliceTowerHistory s).activeStage v)).Carrier)
        (Mb : ℝ), 1 ≤ Mb →
      metricScalarAt ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage v) v) x ≤ Mb →
      Real.sqrt (normSq0S ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage v) v) x 4
        (metricRm04At ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage v) v) x)) ≤ C * Mb)
    {A' Q κ₀ K Λs τs τ₁ τ₂ C₁ : ℝ} (hA'1 : 1 ≤ A') (hQdef : Q = 32 * Hp.C2 * A') (hQ : 0 < Q)
    (hκdef : κ₀ = 1 / (10 * (Q + 1))) (hκ : 0 < κ₀) (hKdef : K = C * Q * κ₀ ^ 2 / 4) (hK : 0 < K)
    (hΛs1 : 1 ≤ Λs) (hΛsK : 2 * (9 * K) < Λs ^ 2) (hτs : 0 < τs) (hexp : Real.exp (9 * K * τs) < 2)
    (hτ₂def : τ₂ = τs * κ₀ ^ 2 / 4) (hτ₂ : 0 < τ₂) (hτ₂le : τ₂ ≤ τ₁) (hC₁Λ : 2 * Λs / κ₀ ≤ C₁)
    (s : RegularSlice F.observation) (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
    (hu0 : 0 < (u : ℝ)) (hus : (u : ℝ) ≤ s.time) {r0 : ℝ} (hr0 : 0 < r0)
    (hrad : r0 ≤ Hp.parameters.neckRadius u) (hr0A : r0 ^ 2 ≤ A')
    (hLu : (τ₁ + τ₂) * r0 ^ 2 ≤ (u : ℝ) / 2)
    (hδ : ∀ n (i : Fin (F.tower.history n).eventCount),
      (F.tower.history n).time i.succ ∈ Icc ((u : ℝ) / 2) u →
      ∀ j, (Hp.records n i).delta j ≤ 1 / 8646)
    (hnom : ∀ m (i : Fin (F.tower.history m).eventCount),
      (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - (τ₁ + τ₂) * r0 ^ 2) u →
      ∀ h, C₁ * (Hp.records m i).nominalRadius h ≤ r0)
    {a₂ : Icc (0 : ℝ) (sliceTowerHistory s).horizon} (ha₂ : (a₂ : ℝ) = (u : ℝ) - (τ₁ + τ₂) * r0 ^ 2)
    (hau : a₂ ≤ u) {x0 : ((sliceTowerHistory s).stageAt u).Carrier}
    (X : BackwardPointTrace (sliceTowerHistory s) ((sliceTowerHistory s).activeStage a₂)
      ((sliceTowerHistory s).activeStage u) ((sliceTowerHistory s).activeStage_mono hau) x0)
    (hX : ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a₂ ≤ w) (hwu : w ≤ u),
      metricScalarAt ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage w) w)
        (X.point ((sliceTowerHistory s).activeStage w)
          ((sliceTowerHistory s).activeStage_mono haw)
          ((sliceTowerHistory s).activeStage_mono hwu)) ≤ 16 * A' / r0 ^ 2)
    (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a₂ ≤ w) (hwu : w ≤ u)
    (hw1 : (u : ℝ) - τ₁ * r0 ^ 2 ≤ w) :
    (sliceTowerHistory s).isTracedRegion w
      (X.point ((sliceTowerHistory s).activeStage w)
        ((sliceTowerHistory s).activeStage_mono haw)
        ((sliceTowerHistory s).activeStage_mono hwu))
      (κ₀ * r0) (τ₂ * r0 ^ 2) (C * Q * (r0 ^ 2)⁻¹) := by
  have hr2 : 0 < r0 ^ 2 := by positivity
  have hτ₁ : 0 < τ₁ := lt_of_lt_of_le hτ₂ hτ₂le
  have hτr : 0 < τ₂ * r0 ^ 2 := by positivity
  have hrpos : 0 < κ₀ * r0 / 2 := by positivity
  have hMb : 1 ≤ 16 * A' / r0 ^ 2 := arith_Mb hr0 hr0A
  have hL2 : (τ₁ + τ₂) * r0 ^ 2 = τ₁ * r0 ^ 2 + τ₂ * r0 ^ 2 := by ring
  have hawnn : 0 ≤ (w : ℝ) - τ₂ * r0 ^ 2 := by
    have := a₂.2.1
    linarith
  let aw : Icc (0 : ℝ) (sliceTowerHistory s).horizon :=
    ⟨(w : ℝ) - τ₂ * r0 ^ 2, hawnn, by linarith [w.2.2]⟩
  have ha : aw.val = w.val - τs * (κ₀ * r0 / 2) ^ 2 := by
    change (w : ℝ) - τ₂ * r0 ^ 2 = _
    rw [arith_depth hτ₂def]
  have ha₂aw : a₂ ≤ aw := show (a₂ : ℝ) ≤ (w : ℝ) - τ₂ * r0 ^ 2 by rw [ha₂]; linarith
  have hawle : aw ≤ w := show (w : ℝ) - τ₂ * r0 ^ 2 ≤ w by linarith
  have hw0 : 0 < (w : ℝ) := by linarith
  have hRm : ∀ (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hav : a₂ ≤ v) (hvu : v ≤ u),
      ∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage v) v)
        (X.point ((sliceTowerHistory s).activeStage v)
          ((sliceTowerHistory s).activeStage_mono hav)
          ((sliceTowerHistory s).activeStage_mono hvu)) (20 * (κ₀ * r0 / 2)),
      Real.sqrt (normSq0S ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage v) v) q 4
        (metricRm04At ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage v) v) q)) ≤ K / (κ₀ * r0 / 2) ^ 2 := by
    intro v hav hvu q hq
    have hvs : (v : ℝ) ≤ s.time := (show (v : ℝ) ≤ u from hvu).trans hus
    have hNM : (Hp.parameters.neckRadius v ^ 2)⁻¹ ≤ 16 * A' / r0 ^ 2 := by
      have h := Hp.radius_antitone (Set.mem_Ici.mpr v.2.1) (Set.mem_Ici.mpr hu0.le) hvu
      have h1 : (Hp.parameters.neckRadius v ^ 2)⁻¹ ≤ (r0 ^ 2)⁻¹ :=
        inv_anti₀ hr2 (pow_le_pow_left₀ hr0.le (hrad.trans h) 2)
      refine h1.trans ?_
      rw [inv_eq_one_div, div_le_div_iff_of_pos_right hr2]
      linarith
    have h := rm_ball_bound Hp hCrm s v hvs hMb hNM (arith_ball hQdef hκdef hQ hr0) _
      (hX v hav hvu) q hq
    rwa [arith_rm hQdef hKdef hκ hr0] at h
  have hwin : ∀ (i : Fin (sliceTowerHistory s).eventCount),
      (sliceTowerHistory s).activeStage a₂ ≤ i.castSucc →
      i.succ ≤ (sliceTowerHistory s).activeStage u →
      ((sliceTowerHistory s).time i.succ ∈ Icc ((u : ℝ) / 2) u ∧
        (sliceTowerHistory s).time i.succ ∈ Icc ((u : ℝ) - (τ₁ + τ₂) * r0 ^ 2) u) := by
    intro i hf hl
    obtain ⟨h1, h2⟩ := window_event (sliceTowerHistory s) i hf hl
    rw [ha₂] at h1
    exact ⟨⟨by linarith, h2⟩, ⟨h1.le, h2⟩⟩
  have hδ' : ∀ (i : Fin (sliceTowerHistory s).eventCount),
      (sliceTowerHistory s).activeStage a₂ ≤ i.castSucc →
      i.succ ≤ (sliceTowerHistory s).activeStage u →
      ∀ j, (Hp.records (sliceTowerIndex s) i).delta j ≤ 1 / 8646 :=
    fun i hf hl => hδ (sliceTowerIndex s) i (hwin i hf hl).1
  have hnom' : ∀ (i : Fin (sliceTowerHistory s).eventCount),
      (sliceTowerHistory s).activeStage a₂ ≤ i.castSucc →
      i.succ ≤ (sliceTowerHistory s).activeStage u →
      ∀ h, Λs * (Hp.records (sliceTowerIndex s) i).nominalRadius h ≤ κ₀ * r0 / 2 := by
    intro i hf hl h
    have hn := hnom (sliceTowerIndex s) i (hwin i hf hl).2 h
    have hnp := (Hp.records (sliceTowerIndex s) i).nominal_pos h
    have hΛ : Λs ≤ κ₀ * C₁ / 2 := by
      have := (div_le_iff₀ hκ).mp hC₁Λ
      linarith
    calc Λs * (Hp.records (sliceTowerIndex s) i).nominalRadius h
        ≤ (κ₀ * C₁ / 2) * (Hp.records (sliceTowerIndex s) i).nominalRadius h :=
          mul_le_mul_of_nonneg_right hΛ hnp.le
      _ = κ₀ / 2 * (C₁ * (Hp.records (sliceTowerIndex s) i).nominalRadius h) := by ring
      _ ≤ κ₀ / 2 * r0 := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = κ₀ * r0 / 2 := by ring
  have hb := b4_point (sliceTowerHistory s) Hp.parameters (Hp.records (sliceTowerIndex s))
    (hev Hp (sliceTowerIndex s)) hτs hrpos hK hΛs1 hΛsK hexp hw0 ha ha₂aw hawle hwu X
    hRm hδ' hnom'
  have e1 : 2 * (κ₀ * r0 / 2) = κ₀ * r0 := by ring
  rw [e1, arith_depth hτ₂def, arith_out hKdef hκ hr0] at hb
  exact hb

end DifferentialGeometry.RicciFlow.LongTime
