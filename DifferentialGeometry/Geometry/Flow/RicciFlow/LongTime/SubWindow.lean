module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BackwardTraceScalarBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CurvatureBallBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SubPoint


@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.VolumeComparison DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow
open scoped NNReal Manifold ContDiff ENNReal





open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.VolumeComparison DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow
open scoped NNReal Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private theorem exists_backwardPointTrace_of_scalarBound {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    {Ctime : ℝ≥0} (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime)
    (hscale : ∀ n (i : Fin (F.tower.history n).eventCount)
      (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) (z : Manifold.ThreeBall),
      ((Hp.records n i).static b).neck.scale / 2 ≤
        metricScalarAt ((Hp.records n i).static b).witness.metric
          (((Hp.records n i).static b).witness.cap z))
    (s : RegularSlice F.observation) (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
    (hu0 : 0 < (u : ℝ))
    (hreg : (sliceTowerHistory s).time ((sliceTowerHistory s).activeStage u) < (u : ℝ))
    (x0 : ((sliceTowerHistory s).stageAt u).Carrier) {r0 : ℝ} (hr0 : 0 < r0)
    (hrad : r0 ≤ Hp.parameters.neckRadius u)
    {A A' Cb β C₁ τ₁ τ₂ : ℝ} (hA : 0 < A) (hAA' : A < A') (hA'1 : 1 ≤ A') (hCb : 0 < Cb)
    (hCbC : (Ctime : ℝ) ≤ Cb) (hβdef : β = r0 ^ 2 / (8 * A')) (hτ₁def : τ₁ = 1 / (64 * Cb * A'))
    (hτ₂ : 0 < τ₂) (hτ₂le : τ₂ ≤ τ₁) (hC₁A : 8 * A' + 1 ≤ C₁)
    (hLu : (τ₁ + τ₂) * r0 ^ 2 ≤ (u : ℝ) / 2)
    (hrcI : ∀ t : ℝ, (u : ℝ) / 2 < t → Hp.parameters.recenterConstant * δ t ≤ 1 / 2)
    (htop : metricScalarAt ((sliceTowerHistory s).stageMetric
      ((sliceTowerHistory s).activeStage u) u) x0 ≤ 4 * A / r0 ^ 2)
    (hnom : ∀ m (i : Fin (F.tower.history m).eventCount),
      (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - (τ₁ + τ₂) * r0 ^ 2) u →
      ∀ h, C₁ * (Hp.records m i).nominalRadius h ≤ r0) :
    ∃ (a₂ : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (_ : (a₂ : ℝ) = (u : ℝ) - (τ₁ + τ₂) * r0 ^ 2)
      (hau : a₂ ≤ u)
      (X : BackwardPointTrace (sliceTowerHistory s) ((sliceTowerHistory s).activeStage a₂)
        ((sliceTowerHistory s).activeStage u) ((sliceTowerHistory s).activeStage_mono hau) x0),
      ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a₂ ≤ w) (hwu : w ≤ u),
        metricScalarAt ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage w) w)
          (X.point ((sliceTowerHistory s).activeStage w)
            ((sliceTowerHistory s).activeStage_mono haw)
            ((sliceTowerHistory s).activeStage_mono hwu)) ≤ 16 * A' / r0 ^ 2 := by
  have hr2 : 0 < r0 ^ 2 := by positivity
  have hτ₁ : 0 < τ₁ := by rw [hτ₁def]; positivity
  have hu1 := u.2.2
  have hLnn : 0 ≤ (τ₁ + τ₂) * r0 ^ 2 := by positivity
  let a₂ : Icc (0 : ℝ) (sliceTowerHistory s).horizon :=
    ⟨(u : ℝ) - (τ₁ + τ₂) * r0 ^ 2,
      by linarith only [hLu, hu0], by linarith only [hu1, hLnn]⟩
  have ha₂u : a₂ ≤ u :=
    show (u : ℝ) - (τ₁ + τ₂) * r0 ^ 2 ≤ u by linarith only [hLnn]
  have hβ : 0 < β := by rw [hβdef]; positivity
  have hβM : β * (r0 ^ 2)⁻¹ < 1 := by
    rw [hβdef]; field_simp; nlinarith only [hA'1, hr2]
  have hneck : ∀ t : ℝ, t ≤ u → (Hp.parameters.neckRadius (max t 0) ^ 2)⁻¹ ≤ (r0 ^ 2)⁻¹ := by
    intro t ht
    have h := Hp.radius_antitone (Set.mem_Ici.mpr (le_max_right t 0)) (Set.mem_Ici.mpr hu0.le)
      (max_le ht hu0.le)
    exact inv_anti₀ hr2 (pow_le_pow_left₀ hr0.le (hrad.trans h) 2)
  have hw : 2 * Cb * ((τ₁ + τ₂) * r0 ^ 2) ≤ β / 2 := by
    calc
      2 * Cb * ((τ₁ + τ₂) * r0 ^ 2) ≤ 2 * Cb * ((2 * τ₁) * r0 ^ 2) := by
        gcongr
        linarith only [hτ₂le]
      _ = β / 2 := by rw [hτ₁def, hβdef]; field_simp; ring
  have hbarr : ∀ v : ℝ, (a₂ : ℝ) ≤ v → v ≤ u → β / 2 ≤ β - 2 * Cb * ((u : ℝ) - v) := by
    intro v hv _
    have : 2 * Cb * ((u : ℝ) - v) ≤ 2 * Cb * ((τ₁ + τ₂) * r0 ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change (u : ℝ) - v ≤ (τ₁ + τ₂) * r0 ^ 2
      have : (a₂ : ℝ) = u - (τ₁ + τ₂) * r0 ^ 2 := rfl
      linarith only [hv, this]
    linarith only [this, hw]
  have hRinv : ∀ v : ℝ, (a₂ : ℝ) ≤ v → v ≤ u → (β - 2 * Cb * ((u : ℝ) - v))⁻¹ ≤ 16 * A' / r0 ^ 2 := by
    intro v h1 h2
    have h := hbarr v h1 h2
    calc (β - 2 * Cb * ((u : ℝ) - v))⁻¹ ≤ (β / 2)⁻¹ := inv_anti₀ (by positivity) h
      _ = 16 * A' / r0 ^ 2 := by rw [hβdef]; field_simp; ring
  have hden : 0 < β - 2 * Cb * ((u : ℝ) - a₂) := by
    have := hbarr a₂ le_rfl ha₂u
    linarith only [this, hβ]
  have hcapB : (β - 2 * Cb * ((u : ℝ) - a₂))⁻¹ < C₁ ^ 2 / (4 * r0 ^ 2) := by
    refine (hRinv a₂ le_rfl ha₂u).trans_lt ?_
    rw [div_lt_div_iff₀ hr2 (by positivity)]
    have h64 : 64 * A' < C₁ ^ 2 := by
      have hbase : 0 ≤ 8 * A' + 1 := by linarith only [hA'1]
      have hsquare := pow_le_pow_left₀ hbase hC₁A 2
      nlinarith only [hsquare, hA'1, sq_nonneg (A' - 1)]
    calc 16 * A' * (4 * r0 ^ 2) = (64 * A') * r0 ^ 2 := by ring
      _ < C₁ ^ 2 * r0 ^ 2 := by gcongr
  have hx0 : metricScalarAt ((sliceTowerHistory s).stageMetric
      ((sliceTowerHistory s).activeStage u) u) x0 < β⁻¹ := by
    refine htop.trans_lt ?_
    rw [hβdef, inv_div, div_lt_div_iff₀ hr2 hr2]
    have hprod := mul_lt_mul_of_pos_right hAA' hr2
    nlinarith only [hprod, mul_pos hr2 hA]
  have hevt : ∀ i : Fin (sliceTowerHistory s).eventCount,
      (sliceTowerHistory s).activeStage a₂ ≤ i.castSucc →
      i.succ ≤ (sliceTowerHistory s).activeStage u →
      (u : ℝ) / 2 < (sliceTowerHistory s).time i.succ ∧
      (sliceTowerHistory s).time i.succ ≤ (u : ℝ) := by
    intro i hf hl
    obtain ⟨h1, h2⟩ := window_event (sliceTowerHistory s) i hf hl
    exact ⟨by
      have : (a₂ : ℝ) = u - (τ₁ + τ₂) * r0 ^ 2 := rfl
      linarith only [this, h1, hLu], h2⟩
  have hnomN : ∀ i : Fin (sliceTowerHistory s).eventCount,
      (sliceTowerHistory s).activeStage a₂ ≤ i.castSucc →
      i.succ ≤ (sliceTowerHistory s).activeStage u →
      ∀ h, C₁ * (Hp.records (sliceTowerIndex s) i).nominalRadius h ≤ r0 := by
    intro i hf hl h
    obtain ⟨h1, h2⟩ := window_event (sliceTowerHistory s) i hf hl
    exact hnom (sliceTowerIndex s) i ⟨(show (u : ℝ) - (τ₁ + τ₂) * r0 ^ 2 < _ from h1).le, h2⟩ h
  obtain ⟨X₂, hX₂⟩ := exists_trace_scalar_bound (sliceTowerHistory s)
    (Hp.records (sliceTowerIndex s)) (C₁ := C₁) (r0 := r0) (M := (r0 ^ 2)⁻¹) (β := β) (C := Cb)
    (θ := fun t => (Hp.parameters.neckRadius (max t 0) ^ 2)⁻¹) hCb hβ hβM
    (by linarith only [hC₁A, hA'1]) hr0
    (hscale (sliceTowerIndex s))
    (fun i y t ht hlt => by
      have hmax : max t 0 = t := max_eq_left (((sliceTowerHistory s).time_nonneg _).trans ht.1.le)
      simp only [hmax] at hlt
      refine (hP2.1 (sliceTowerIndex s) i y t ht hlt).trans ?_
      exact mul_le_mul_of_nonneg_right hCbC (sq_nonneg _))
    (fun h y t ht hlt => by
      have hmax : max t 0 = t := max_eq_left (((sliceTowerHistory s).time_nonneg _).trans ht.1.le)
      simp only [hmax] at hlt
      refine (hP2.2 (sliceTowerIndex s) h y t ht hlt).trans ?_
      exact mul_le_mul_of_nonneg_right hCbC (sq_nonneg _))
    ha₂u (fun t ht => hneck t ht) hreg hden hcapB
    (fun i hf hl => by
      have ht := (hevt i hf hl).1
      rw [Hp.accuracy_eq]
      have h := hrcI _ ht
      exact h)
    hnomN x0 hx0
  exact ⟨a₂, rfl, ha₂u, X₂, fun w haw hwu => (hX₂ w haw hwu).trans (hRinv w haw hwu)⟩

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_backwardPointTrace_isTracedRegion_of_scalarBound {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    {Ctime : ℝ≥0} (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime)
    (hscale : ∀ n (i : Fin (F.tower.history n).eventCount)
      (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) (z : Manifold.ThreeBall),
      ((Hp.records n i).static b).neck.scale / 2 ≤
        metricScalarAt ((Hp.records n i).static b).witness.metric
          (((Hp.records n i).static b).witness.cap z))
    {C : ℝ}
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
    {A A' Cb Q κ₀ K Λs τs τ₁ τ₂ C₁ : ℝ} (hA0 : 0 < A) (hAA' : A < A') (hA'1 : 1 ≤ A') (hCb : 0 < Cb)
    (hCbC : (Ctime : ℝ) ≤ Cb) (hτ₁def : τ₁ = 1 / (64 * Cb * A')) (hQdef : Q = 32 * Hp.C2 * A') (hQ : 0 < Q)
    (hκdef : κ₀ = 1 / (10 * (Q + 1))) (hκ : 0 < κ₀) (hKdef : K = C * Q * κ₀ ^ 2 / 4) (hK : 0 < K)
    (hΛs1 : 1 ≤ Λs) (hΛsK : 2 * (9 * K) < Λs ^ 2) (hτs : 0 < τs) (hexp : Real.exp (9 * K * τs) < 2)
    (hτ₂def : τ₂ = τs * κ₀ ^ 2 / 4) (hτ₂ : 0 < τ₂) (hτ₂le : τ₂ ≤ τ₁) (hC₁A : 8 * A' + 1 ≤ C₁)
    (hC₁Λ : 2 * Λs / κ₀ ≤ C₁)
    (s : RegularSlice F.observation) (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
    (hu0 : 0 < (u : ℝ)) (hus : (u : ℝ) ≤ s.time)
    (hreg : (sliceTowerHistory s).time ((sliceTowerHistory s).activeStage u) < (u : ℝ))
    (x0 : ((sliceTowerHistory s).stageAt u).Carrier) {r0 : ℝ} (hr0 : 0 < r0)
    (hrad : r0 ≤ Hp.parameters.neckRadius u) (hr0A : r0 ^ 2 ≤ A')
    (hLu : (τ₁ + τ₂) * r0 ^ 2 ≤ (u : ℝ) / 2)
    (hrcI : ∀ t : ℝ, (u : ℝ) / 2 < t → Hp.parameters.recenterConstant * δ t ≤ 1 / 2)
    (htop : metricScalarAt ((sliceTowerHistory s).stageMetric
      ((sliceTowerHistory s).activeStage u) u) x0 ≤ 4 * A / r0 ^ 2)
    (hδ : ∀ n (i : Fin (F.tower.history n).eventCount),
      (F.tower.history n).time i.succ ∈ Icc ((u : ℝ) / 2) u →
      ∀ j, (Hp.records n i).delta j ≤ 1 / 8646)
    (hnom : ∀ m (i : Fin (F.tower.history m).eventCount),
      (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - (τ₁ + τ₂) * r0 ^ 2) u →
      ∀ h, C₁ * (Hp.records m i).nominalRadius h ≤ r0) :
    ∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hat : a ≤ u)
      (X : BackwardPointTrace (sliceTowerHistory s)
        ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
        ((sliceTowerHistory s).activeStage_mono hat) x0),
      (a : ℝ) = (u : ℝ) - τ₁ * r0 ^ 2 ∧
      ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
        (sliceTowerHistory s).isTracedRegion w
          (X.point ((sliceTowerHistory s).activeStage w)
            ((sliceTowerHistory s).activeStage_mono haw)
            ((sliceTowerHistory s).activeStage_mono hwu))
          (κ₀ * r0) (τ₂ * r0 ^ 2) (C * Q * (r0 ^ 2)⁻¹) := by
  have hr2 : 0 < r0 ^ 2 := by positivity
  have hτ₁ : 0 < τ₁ := lt_of_lt_of_le hτ₂ hτ₂le
  obtain ⟨a₂, ha₂, ha₂u, X₂, hX₂⟩ := exists_backwardPointTrace_of_scalarBound Hp hP2 hscale s u hu0 hreg x0 hr0 hrad
    (A := A) (A' := A') (Cb := Cb) (β := r0 ^ 2 / (8 * A')) (C₁ := C₁) (τ₁ := τ₁) (τ₂ := τ₂) hA0
    hAA' hA'1 hCb hCbC rfl hτ₁def hτ₂ hτ₂le hC₁A hLu hrcI htop hnom
  have h1 : 0 < τ₁ * r0 ^ 2 := mul_pos hτ₁ hr2
  have h2 : 0 < τ₂ * r0 ^ 2 := mul_pos hτ₂ hr2
  have hL2 : (τ₁ + τ₂) * r0 ^ 2 = τ₁ * r0 ^ 2 + τ₂ * r0 ^ 2 := by ring
  have hau₁ : (u : ℝ) - τ₁ * r0 ^ 2 ≤ u := by linarith
  have hnn₁ : 0 ≤ (u : ℝ) - τ₁ * r0 ^ 2 := by linarith [u.2.1]
  let a₁ : Icc (0 : ℝ) (sliceTowerHistory s).horizon :=
    ⟨(u : ℝ) - τ₁ * r0 ^ 2, hnn₁, hau₁.trans u.2.2⟩
  have ha₂a₁ : a₂ ≤ a₁ := show (a₂ : ℝ) ≤ u - τ₁ * r0 ^ 2 by rw [ha₂]; linarith
  have ha₁u : a₁ ≤ u := hau₁
  refine ⟨a₁, ha₁u, X₂.restrictFirst ((sliceTowerHistory s).activeStage_mono ha₂a₁)
    ((sliceTowerHistory s).activeStage_mono ha₁u), rfl, ?_⟩
  intro w haw hwu
  exact isTracedRegion_of_scalarBound Hp hCrm hA'1 hQdef hQ hκdef hκ hKdef hK hΛs1 hΛsK hτs hexp hτ₂def hτ₂ hτ₂le
    hC₁Λ s u hu0 hus hr0 hrad hr0A hLu hδ hnom ha₂ ha₂u X₂ hX₂ w (ha₂a₁.trans haw) hwu haw

end DifferentialGeometry.RicciFlow.LongTime
