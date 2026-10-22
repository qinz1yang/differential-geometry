import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6J10CrossSlabProtCXJD
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Dist.EndpointAssemblyC11G
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Local.AdapterAgeObject_P6N

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem hscale_of_fineBudget_P6HS {H : ObservedHistory.{u}} {p : CutoffParameters} {T₀ a M : ℝ}
    (records : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → GeometricCutoffRecord H e p)
    (hbud : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → a < H.time e.succ →
      p.recenterConstant * p.delta (H.time e.succ) ≤ 1 / 2 ∧
        2 * M * (p.delta (H.time e.succ) ^ 4 * p.neckRadius (H.time e.succ) ^ 2) ≤ 1) :
    ∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b, a < H.time e.succ →
      M < ((records e he).static b).neck.scale := by
  intro e he b hae
  obtain ⟨hΛδ, hM⟩ := hbud e he hae
  have hlow := (records e he).inv_two_mul_delta_sq_lt_static_scale_C11G hΛδ b
  have hτ := H.time_nonneg e.succ
  have hpos : 0 < p.delta (H.time e.succ) ^ 4 * p.neckRadius (H.time e.succ) ^ 2 := by
    have h1 := p.delta_pos _ hτ
    have h2 := p.neckRadius_pos _ hτ
    positivity
  have h2 : M ≤ (2 * (p.delta (H.time e.succ) ^ 4 * p.neckRadius (H.time e.succ) ^ 2))⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith [hpos])]
    linarith
  exact h2.trans_lt hlow

def WindowNeckScaleBudget_P6HS (H : ObservedHistory.{u}) (p : CutoffParameters)
    (T₀ a R : ℝ) : Prop :=
  ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → a < H.time e.succ →
    R ≤ (p.neckRadius (H.time e.succ) ^ 2)⁻¹

theorem windowNeckScaleBudget_of_nonpos_P6HS (H : ObservedHistory.{u}) (p : CutoffParameters)
    (T₀ a : ℝ) {R : ℝ} (hR : R ≤ 0) : WindowNeckScaleBudget_P6HS H p T₀ a R :=
  fun _ _ _ => hR.trans (inv_nonneg.mpr (sq_nonneg _))

theorem hscale_of_windowNeck_P6HS {H : ObservedHistory.{u}} {p : CutoffParameters}
    {T₀ a R r Qb : ℝ}
    (records : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → GeometricCutoffRecord H e p)
    (hW : WindowNeckScaleBudget_P6HS H p T₀ a R)
    (hδ : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → a < H.time e.succ →
      p.recenterConstant * p.delta (H.time e.succ) ≤ 1 / 2 ∧
        8 * Qb * p.delta (H.time e.succ) ^ 4 ≤ 1)
    (h3 : 3 / r ^ 2 ≤ 2 * (Qb * R)) (hQb : 0 ≤ Qb) :
    ∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b, a < H.time e.succ →
      2 * max (3 / r ^ 2) (2 * (Qb * R)) < ((records e he).static b).neck.scale := by
  refine hscale_of_fineBudget_P6HS (M := 2 * max (3 / r ^ 2) (2 * (Qb * R))) records
    (fun e he hae => ⟨(hδ e he hae).1, ?_⟩)
  have hτ := H.time_nonneg e.succ
  have hρ2 : 0 < p.neckRadius (H.time e.succ) ^ 2 := pow_pos (p.neckRadius_pos _ hτ) 2
  have hRρ : R * p.neckRadius (H.time e.succ) ^ 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (hW e he hae) hρ2.le
    rwa [inv_mul_cancel₀ hρ2.ne'] at h
  have h8 : 0 ≤ 8 * Qb * p.delta (H.time e.succ) ^ 4 :=
    mul_nonneg (by linarith) (pow_nonneg (p.delta_pos _ hτ).le 4)
  have hk := mul_le_mul_of_nonneg_left hRρ h8
  have hd := (hδ e he hae).2
  rw [max_eq_right h3]
  linarith

theorem eventually_windowDelta_le_rescale_P6HS (H : ℕ → ObservedHistory.{u}) {q : CutoffParameters}
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {a : ℕ → ℝ} (hδlim : Tendsto q.delta atTop (𝓝 0))
    (hca : Tendsto (fun k => c k * a k) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ e : Fin (H k).eventCount, a k < (H k).time e.succ →
      (q.rescale_P6N (c k) (hc k)).delta ((H k).time e.succ) ≤ ε := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hδlim.eventually (gt_mem_nhds hε))
  filter_upwards [hca.eventually_ge_atTop T] with k hk e hae
  change q.delta (c k * (H k).time e.succ) ≤ ε
  exact (hT _ (hk.trans (mul_le_mul_of_nonneg_left hae.le (hc k).le))).le

theorem eventually_windowDelta_le_P6HS (H : ℕ → ObservedHistory.{u}) {q : CutoffParameters}
    {a : ℕ → ℝ} (hδlim : Tendsto q.delta atTop (𝓝 0)) (ha : Tendsto a atTop atTop) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ e : Fin (H k).eventCount, a k < (H k).time e.succ →
      q.delta ((H k).time e.succ) ≤ ε := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hδlim.eventually (gt_mem_nhds hε))
  filter_upwards [ha.eventually_ge_atTop T] with k hk e hae
  exact (hT _ (hk.trans hae.le)).le

theorem three_div_le_of_tendsto_P6HS {R : ℕ → ℝ} {Qb : ℝ} (hQb : 1 ≤ Qb)
    (hRlim : Tendsto R atTop atTop) :
    ∀ᶠ k in atTop, 3 / (1 : ℝ) ^ 2 ≤ 2 * (Qb * R k) := by
  filter_upwards [hRlim.eventually_ge_atTop (3 / 2)] with k hk
  have h1 : (3 : ℝ) / 1 ^ 2 = 3 := by norm_num
  have h2 := mul_le_mul hQb hk (by norm_num) (by linarith)
  rw [h1]
  linarith

theorem hscale_eventually_of_windowNeck_P6HS (H : ℕ → ObservedHistory.{u})
    {p : ℕ → CutoffParameters} {T₀ a R r : ℕ → ℝ} {Qb Λ : ℝ} (hQb : 1 ≤ Qb)
    (hΛ : ∀ k, (p k).recenterConstant ≤ Λ)
    (records : ∀ k (e : Fin (H k).eventCount), T₀ k ≤ (H k).time e.succ →
      GeometricCutoffRecord (H k) e (p k))
    (hδW : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ e : Fin (H k).eventCount,
      a k < (H k).time e.succ → (p k).delta ((H k).time e.succ) ≤ ε)
    (hW : ∀ᶠ k in atTop, WindowNeckScaleBudget_P6HS (H k) (p k) (T₀ k) (a k) (R k))
    (h3 : ∀ᶠ k in atTop, 3 / r k ^ 2 ≤ 2 * (Qb * R k)) :
    ∀ᶠ k in atTop, ∀ (e : Fin (H k).eventCount) (he : T₀ k ≤ (H k).time e.succ) b,
      a k < (H k).time e.succ →
      2 * max (3 / r k ^ 2) (2 * (Qb * R k)) < ((records k e he).static b).neck.scale := by
  have hΛ4 : 4 ≤ Λ := (p 0).recenterConstant_ge_four.trans (hΛ 0)
  have hε : 0 < min (1 / (2 * Λ)) (1 / (8 * Qb)) :=
    lt_min (div_pos one_pos (by linarith)) (div_pos one_pos (by linarith))
  filter_upwards [hδW _ hε, hW, h3] with k hk hWk h3k
  refine hscale_of_windowNeck_P6HS (records k) hWk (fun e _ hae => ?_) h3k (by linarith)
  have hτ := (H k).time_nonneg e.succ
  have hd0 := (p k).delta_pos _ hτ
  have hd1 := (p k).delta_lt_one _ hτ
  have hdε := hk e hae
  have hd2 : (p k).delta ((H k).time e.succ) * (2 * Λ) ≤ 1 :=
    (le_div_iff₀ (by linarith)).mp (hdε.trans (min_le_left _ _))
  have hd3 : (p k).delta ((H k).time e.succ) * (8 * Qb) ≤ 1 :=
    (le_div_iff₀ (by linarith)).mp (hdε.trans (min_le_right _ _))
  have hd4 : (p k).delta ((H k).time e.succ) ^ 4 ≤ (p k).delta ((H k).time e.succ) := by
    have h3' : (p k).delta ((H k).time e.succ) ^ 3 ≤ 1 := pow_le_one₀ hd0.le hd1.le
    calc (p k).delta ((H k).time e.succ) ^ 4
        = (p k).delta ((H k).time e.succ) * (p k).delta ((H k).time e.succ) ^ 3 := by ring
      _ ≤ (p k).delta ((H k).time e.succ) * 1 := mul_le_mul_of_nonneg_left h3' hd0.le
      _ = (p k).delta ((H k).time e.succ) := mul_one _
  have hΛk := mul_le_mul_of_nonneg_right (hΛ k) hd0.le
  have h8 := mul_le_mul_of_nonneg_left hd4 (show (0 : ℝ) ≤ 8 * Qb by linarith)
  exact ⟨by linarith, by linarith⟩

theorem hscale_eventually_rescale_P6HS (H : ℕ → ObservedHistory.{u}) {q : CutoffParameters}
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {T₀ a R : ℕ → ℝ} {Qb : ℝ} (hQb : 1 ≤ Qb)
    (records : ∀ k (e : Fin (H k).eventCount), T₀ k ≤ (H k).time e.succ →
      GeometricCutoffRecord (H k) e (q.rescale_P6N (c k) (hc k)))
    (hδlim : Tendsto q.delta atTop (𝓝 0)) (hca : Tendsto (fun k => c k * a k) atTop atTop)
    (hRlim : Tendsto R atTop atTop)
    (hW : ∀ᶠ k in atTop,
      WindowNeckScaleBudget_P6HS (H k) (q.rescale_P6N (c k) (hc k)) (T₀ k) (a k) (R k)) :
    ∀ᶠ k in atTop, ∀ (e : Fin (H k).eventCount) (he : T₀ k ≤ (H k).time e.succ) b,
      a k < (H k).time e.succ →
      2 * max (3 / (1 : ℝ) ^ 2) (2 * (Qb * R k)) < ((records k e he).static b).neck.scale :=
  hscale_eventually_of_windowNeck_P6HS H (p := fun k => q.rescale_P6N (c k) (hc k))
    (r := fun _ => 1) (Λ := q.recenterConstant) hQb (fun _ => le_rfl) records
    (fun _ hε => eventually_windowDelta_le_rescale_P6HS H hc hδlim hca hε) hW
    (three_div_le_of_tendsto_P6HS hQb hRlim)

theorem not_windowBudget_of_TnLine_P6HS {Qb d : ℝ} (hQb : 1 ≤ Qb) (hd0 : 0 < d) (hd1 : d < 1) :
    ∃ ρ : ℝ → ℝ, Antitone ρ ∧ (∀ t, 0 < ρ t) ∧ ρ 1 = d ^ 2 ∧
      1 < 4 * (2 * (Qb * (ρ 1 ^ 2)⁻¹)) * (d ^ 4 * ρ 0 ^ 2) := by
  refine ⟨fun t => if t < 1 then 1 else d ^ 2, ?_, ?_, ite_eq_right (lt_irrefl _), ?_⟩
  · intro x y hxy
    change (if y < 1 then (1 : ℝ) else d ^ 2) ≤ (if x < 1 then (1 : ℝ) else d ^ 2)
    split_ifs <;> first | exact le_rfl | nlinarith
  · intro t
    change 0 < (if t < 1 then (1 : ℝ) else d ^ 2)
    split_ifs <;> first | exact one_pos | exact pow_pos hd0 2
  · have h1 : (if (1 : ℝ) < 1 then (1 : ℝ) else d ^ 2) = d ^ 2 := ite_eq_right (lt_irrefl _)
    have h0 : (if (0 : ℝ) < 1 then (1 : ℝ) else d ^ 2) = 1 := ite_eq_left one_pos
    change 1 < 4 * (2 * (Qb * ((if (1 : ℝ) < 1 then (1 : ℝ) else d ^ 2) ^ 2)⁻¹)) *
      (d ^ 4 * (if (0 : ℝ) < 1 then (1 : ℝ) else d ^ 2) ^ 2)
    rw [h1, h0]
    have hk : ((d ^ 2) ^ 2)⁻¹ * d ^ 4 = 1 := by
      rw [show (d ^ 2) ^ 2 = d ^ 4 by ring]
      exact inv_mul_cancel₀ (pow_ne_zero _ hd0.ne')
    have hk2 : Qb * (((d ^ 2) ^ 2)⁻¹ * d ^ 4) = Qb := by rw [hk, mul_one]
    have h11 : (1 : ℝ) ^ 2 = 1 := one_pow 2
    rw [h11, mul_one]
    linarith

theorem not_hscale_of_J6_J10_P6HS (Qb : ℝ) :
    ∃ (c Qs sc R : ℝ) (n : ℕ), 0 < c ∧ ((n : ℝ) + 1) * max (((n : ℝ) + 1) / c) Qs ≤ sc ∧
      c * Qs < R ∧ ¬ (2 * max (3 / (1 : ℝ) ^ 2) (2 * (Qb * R)) < c * sc) := by
  refine ⟨1, 1, 1, 2, 0, one_pos, by norm_num, by norm_num, fun h => ?_⟩
  have h1 := le_max_left (3 / (1 : ℝ) ^ 2) (2 * (Qb * 2))
  have h2 : (3 : ℝ) / 1 ^ 2 = 3 := by norm_num
  linarith

namespace ObservedHistory

theorem exists_crossSlab_ceiling_windowNeck_P6HS :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {Cg Cball Qb T K ℓ D : ℝ} (_ : 0 ≤ C2')
    (H : ObservedHistory.{u}) {Tn aSeed a σ : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn)
    {pT : (H.stageAt Tn).Carrier} {r : ℝ}
    (_ : DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H Tn pT r)
    (_ : (aSeed : ℝ) = (Tn : ℝ) - r ^ 2)
    (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    {a₀ : ℝ} (_ : 0 ≤ a₀)
    (_ : ∀ (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier),
      InFixedHamiltonIveyRegion (H.stageMetric (H.activeStage t) t) (a₀ + t) x)
    (hσT : σ ≤ Tn) (has : aSeed ≤ σ) (y : (H.stageAt σ).Carrier) {R : ℝ} (L : ℝ) (_ : 0 < R)
    (_ : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ σ),
      (σ : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hσT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
              (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
                (H.activeStage_mono hσT)) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        Cg * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (_ : max (max Cball Cg) 1 ≤ Qb) (_ : 2 * Ctime' * Qb * T ≤ 1) (_ : aSeed ≤ a)
    (haσ : a ≤ σ) (_ : H.activeStage σ < Fin.last H.eventCount)
    (_ : (σ : ℝ) - L ^ 2 / R ≤ a) (_ : (σ : ℝ) - a ≤ T / R) (_ : 1 ≤ R * a)
    {z : (H.stageAt σ).Carrier}
    (_ : metricScalarAt (H.stageMetric (H.activeStage σ) σ) z ≤ Cball * R)
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage σ) (H.activeStage_mono haσ) z)
    (_ : 0 < ℓ) (_ : K * ℓ ^ 2 ≤ 1) (_ : ℓ ≤ r / 50) (_ : 1 / r ^ 2 ≤ K)
    (_ : 2 * Real.sqrt 3 * (6 * Qb / 2 + max (6 * Qb) (2 * Real.exp 4)) * R ≤ K)
    (_ : ℓ ≤ localPropagationRadius C2' / Real.sqrt (2 * (Qb * R)))
    (_ : 2 * (localPropagationRadius C2' / Real.sqrt (2 * (Qb * R))) ≤ L / 2 / Real.sqrt R)
    {q : CutoffParameters} {T₀ : ℝ} (_ : T₀ ≤ (a : ℝ))
    (records : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → GeometricCutoffRecord H e q)
    (_ : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ →
      (H.event e).old = (H.event e).transition.trace.retainedCore)
    (_ : ∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b,
      ((records e he).static b).hasCanonicalWindow)
    (_ : StandardCap.transitionEnd + 10 < q.modelRadius)
    (_ : q.modelAccuracy ≤ ε₀) (_ : 2 ≤ q.modelOrder)
    (_ : WindowNeckScaleBudget_P6HS H q T₀ (a : ℝ) R)
    (_ : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → (a : ℝ) < H.time e.succ →
      q.recenterConstant * q.delta (H.time e.succ) ≤ 1 / 2 ∧
        8 * Qb * q.delta (H.time e.succ) ^ 4 ≤ 1)
    (_ : 3 / r ^ 2 ≤ 2 * (Qb * R))
    (_ : z ∈ riemannianBallOf (H.stageMetric (H.activeStage σ) σ) y (D / Real.sqrt R))
    (_ : riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
        (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
          (H.activeStage_mono hσT)) y ≠ ⊤)
    (_ : D / Real.sqrt R + 8 / ℓ * (T / R) < L / 2 / Real.sqrt R),
      ∀ (v : Icc (0 : ℝ) H.horizon) (hav : a ≤ v) (hvt : v ≤ σ),
        metricScalarAt (H.stageMetric (H.activeStage v) v)
          (A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)) ≤
          2 * (Qb * R) := by
  obtain ⟨ε₀, hε₀, hB⟩ := exists_crossSlab_ceiling_CXJD.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro eps C1' C2' Ctime' Cg Cball Qb T K ℓ D hC2 H Tn aSeed a σ haT pT r hsmall hclock seedTrace
    a₀ ha₀ hpin hσT has y R L hR hgood hQb hstep haS haσ hσlast haL hdepth hRa z hz A hℓ hKℓ hℓr hKr
    hKC hℓρ hρL q T₀ hT₀ records hOld hcan hDm hacc hm hW hδw h3r hzy hdσ hnum
  exact hB hC2 H haT hsmall hclock seedTrace ha₀ hpin hσT has y L hR hgood hQb hstep haS haσ hσlast
    haL hdepth hRa hz A hℓ hKℓ hℓr hKr hKC hℓρ hρL hT₀ records hOld hcan hDm hacc hm
    (hscale_of_windowNeck_P6HS records hW hδw h3r
      ((zero_le_one.trans (le_max_right _ _)).trans hQb)) hzy hdσ hnum

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
