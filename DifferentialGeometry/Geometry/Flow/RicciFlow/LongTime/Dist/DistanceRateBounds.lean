module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.Distance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.Curvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.LateRecordsSupply

public section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime.Dist
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.inv_two_mul_delta_sq_lt_static_scale
    {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : Surgery.Topology.CutoffParameters}
    (R : Surgery.Topology.GeometricCutoffRecord H i p)
    (hΛδ : p.recenterConstant * p.delta (H.time i.succ) ≤ 1 / 2)
    (b : (H.event i).RetainedBoundaryIndex) :
    (2 * (p.delta (H.time i.succ) ^ 4 * p.neckRadius (H.time i.succ) ^ 2))⁻¹ <
      (R.static b).neck.scale := by
  have hn := R.nominal_small ⟨b.1.1⟩
  have hnpos := R.nominal_pos ⟨b.1.1⟩
  have hNlow : ((p.delta (H.time i.succ) ^ 2 * p.neckRadius (H.time i.succ)) ^ 2)⁻¹ <
      (R.neck b.1.1).scale := by
    rw [R.scale_eq b.1.1]
    exact inv_strictAnti₀ (pow_pos hnpos 2) (pow_lt_pow_left₀ hn hnpos.le two_ne_zero)
  have hNpos : 0 < (R.neck b.1.1).scale := by
    rw [R.scale_eq b.1.1]
    exact inv_pos.mpr (pow_pos hnpos 2)
  have hΛδα : p.recenterConstant * R.delta b.1.1 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (R.delta_le b.1.1)
      (by linarith [p.recenterConstant_ge_four])).trans hΛδ
  have hhalf : 1 / 2 ≤ (R.static b).neck.scale / (R.neck b.1.1).scale := by
    have := (abs_le.mp ((R.recenter_scale_comparison b).trans hΛδα)).1
    linarith
  have hS : (R.neck b.1.1).scale / 2 ≤ (R.static b).neck.scale := by
    rw [le_div_iff₀ hNpos] at hhalf
    linarith
  have h2 : (2 * (p.delta (H.time i.succ) ^ 4 * p.neckRadius (H.time i.succ) ^ 2))⁻¹ =
      ((p.delta (H.time i.succ) ^ 2 * p.neckRadius (H.time i.succ)) ^ 2)⁻¹ / 2 := by
    ring
  rw [h2]
  linarith

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_hprot_window :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (H : EventData.ObservedHistory.{u}) {T aSeed s : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ T)
        {p : (H.stageAt T).Carrier} {r : ℝ},
        DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature H T p r → (aSeed : ℝ) = (T : ℝ) - r ^ 2 →
        ∀ (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage T)
          (H.activeStage_mono haT) p)
        (y : (H.stageAt s).Carrier) {Q θ Rad T₀ B : ℝ} {q : Surgery.Topology.CutoffParameters}
        (records : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → Surgery.Topology.GeometricCutoffRecord H e q),
        (∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b,
          ((records e he).static b).hasCanonicalWindow) →
        q.modelAccuracy ≤ ε₀ → 2 ≤ q.modelOrder →
        DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < q.modelRadius →
        (∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b,
          (s : ℝ) - θ / Q < H.time e.succ →
          2 * max (3 / r ^ 2) B < ((records e he).static b).neck.scale) →
        (∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
          ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : aSeed ≤ v) (hvs : v ≤ s), (s : ℝ) - θ / Q ≤ v →
          ∀ tr : Surgery.Topology.BackwardPointTrace H (H.activeStage v) (H.activeStage s)
            (H.activeStage_mono hvs) x,
          ∀ (e : Fin H.eventCount) (h3 : H.activeStage v ≤ e.castSucc)
            (h4 : e.succ ≤ H.activeStage s) (t' : ℝ),
            (v : ℝ) < t' → H.time e.castSucc < t' → t' < H.time e.succ →
            metricScalarAt (H.stageMetric e.castSucc t')
              (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) ≤ B) →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
          ∀ (v : Icc (0 : ℝ) H.horizon) (_hav : aSeed ≤ v) (hvs : v ≤ s), (s : ℝ) - θ / Q ≤ v →
          ∀ tr : Surgery.Topology.BackwardPointTrace H (H.activeStage v) (H.activeStage s)
            (H.activeStage_mono hvs) x,
          ∀ (e : Fin H.eventCount) (h1 : H.activeStage aSeed ≤ e.castSucc)
            (h2 : e.succ ≤ H.activeStage T) (h3 : H.activeStage v ≤ e.castSucc)
            (h4 : e.succ ≤ H.activeStage s), (v : ℝ) < H.time e.succ →
          ∀ (he : T₀ ≤ H.time e.succ) b,
            seedTrace.point e.succ (h1.trans e.castSucc_lt_succ.le) h2 ∉
                ((records e he).static b).window ''
                  {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius |
                    ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} ∧
              tr.point e.succ (h3.trans e.castSucc_lt_succ.le) h4 ∉
                ((records e he).static b).window ''
                  {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow q.modelRadius |
                    ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} := by
  obtain ⟨ε₀, hε₀, h⟩ := EventData.ObservedHistory.exists_hprot_of_scalar_lt.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro H T aSeed s haT p r hsmall hclock seedTrace y Q θ Rad T₀ B q records hcan hacc hm hDm
    hscale hslab
  refine h H haT seedTrace y records hcan hacc hm hDm ?_
  intro x hx v hav hvs hθv tr e h1 h2 h3 h4 hvτ he b
  have hsc := hscale e he b (lt_of_le_of_lt hθv hvτ)
  have hmax1 : 3 / r ^ 2 ≤ max (3 / r ^ 2) B := le_max_left _ _
  have hmax2 : B ≤ max (3 / r ^ 2) B := le_max_right _ _
  have hav' : (aSeed : ℝ) ≤ v := hav
  refine ⟨?_, ?_⟩
  · have hτ1 : aSeed ≤ H.stageTime e.succ := by
      change (aSeed : ℝ) ≤ H.time e.succ
      exact hav'.trans hvτ.le
    have hτ2 : H.stageTime e.succ ≤ T := by
      change H.time e.succ ≤ (T : ℝ)
      exact (H.time_strictMono.monotone h2).trans (H.activeStage_time_le T)
    have hseed := H.seed_scalar_le_of_smallParabolic haT hsmall hclock seedTrace
      (H.stageTime e.succ) hτ1 hτ2 e.succ (H.activeStage_stageTime e.succ)
      (h1.trans e.castSucc_lt_succ.le) h2
    change metricScalarAt (H.stageMetric e.succ (H.time e.succ)) _ ≤ _ at hseed
    rw [H.stageMetric_succ_time e] at hseed
    linarith
  · have hpt := H.scalar_succ_le_of_slab e (tr.crossing e h3 h4) hvτ
      (fun t' h₁ h₂ h₃ => hslab x hx v hav hvs hθv tr e h3 h4 t' h₁ h₂ h₃)
    linarith

end ObservedHistory

theorem exists_epsilon_uniformRmNormSqBound_and_ricciTensorBound_of_pinching :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (Hs : ℕ → EventData.ObservedHistory.{u})
      (t : ∀ n, Icc (0 : ℝ) (Hs n).horizon) (p : ∀ n, ((Hs n).stageAt (t n)).Carrier)
      (aSeed : ∀ n, Icc (0 : ℝ) (Hs n).horizon) (haT : ∀ n, aSeed n ≤ t n)
      (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage (aSeed n))
        ((Hs n).activeStage (t n)) ((Hs n).activeStage_mono (haT n)) (p n))
      (s : ∀ n, Icc (0 : ℝ) (Hs n).horizon) (hst : ∀ n, s n ≤ t n) (has : ∀ n, aSeed n ≤ s n)
      (y : ∀ n, ((Hs n).stageAt (s n)).Carrier) (R r : ℕ → ℝ), (∀ᶠ n in atTop, 0 < R n) →
      (∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Hs n) (t n) (p n) (r n)) →
      (∀ n, (aSeed n : ℝ) = (t n : ℝ) - r n ^ 2) →
      Tendsto (fun n => R n * r n ^ 2) atTop atTop →
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ (s n : ℝ) - T / R n) →
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, 1 ≤ R n * ((s n : ℝ) - T / R n)) →
      ∀ {a₀ : ℝ}, 0 ≤ a₀ →
      (∀ n (τ : Icc (0 : ℝ) (Hs n).horizon) (x : ((Hs n).stageAt τ).Carrier),
        Surgery.Topology.InFixedHamiltonIveyRegion ((Hs n).stageMetric ((Hs n).activeStage τ) τ) (a₀ + τ) x) →
      (∀ D T : ℝ, 0 < D → 0 < T → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
        (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
            (D / Real.sqrt (R n)),
          ∀ τ : ℝ, (s n : ℝ) - T / R n < τ → (Hs n).time ((Hs n).activeStage (s n)) < τ →
            τ < s n →
          ∀ z : ((Hs n).stageAt (s n)).Carrier,
            riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) x z <
              ENNReal.ofReal (1 / Real.sqrt (R n)) →
            metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) z ≤ C * R n) ∧
        (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
            (D / Real.sqrt (R n)),
          ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (_hav : aSeed n ≤ v) (hvs : v ≤ s n),
            (s n : ℝ) - T / R n ≤ v →
          ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (s n))
            ((Hs n).activeStage_mono hvs) x,
          ∀ (e : Fin (Hs n).eventCount) (h3 : (Hs n).activeStage v ≤ e.castSucc)
            (h4 : e.succ ≤ (Hs n).activeStage (s n)) (t' : ℝ),
            (v : ℝ) < t' → (Hs n).time e.castSucc < t' → t' < (Hs n).time e.succ →
          ∀ z : ((Hs n).stage e.castSucc).Carrier,
            riemannianEDistOf ((Hs n).stageMetric e.castSucc t')
                (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) z <
              ENNReal.ofReal (1 / Real.sqrt (R n)) →
            metricScalarAt ((Hs n).stageMetric e.castSucc t') z ≤ C * R n)) →
    ∀ (q : ℕ → Surgery.Topology.CutoffParameters) (T₀ : ℕ → ℝ)
      (records : ∀ n (e : Fin (Hs n).eventCount), T₀ n ≤ (Hs n).time e.succ →
        Surgery.Topology.GeometricCutoffRecord (Hs n) e (q n)),
      (∀ n (e : Fin (Hs n).eventCount) (he : T₀ n ≤ (Hs n).time e.succ) b,
        ((records n e he).static b).hasCanonicalWindow) →
      (∀ n, (q n).modelAccuracy ≤ ε₀) → (∀ n, 2 ≤ (q n).modelOrder) →
      (∀ n, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (q n).modelRadius) →
      (∀ C : ℝ, 0 ≤ C → ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop,
        ∀ (e : Fin (Hs n).eventCount) (he : T₀ n ≤ (Hs n).time e.succ) b,
          (s n : ℝ) - T / R n < (Hs n).time e.succ →
          2 * max (3 / r n ^ 2) (C * R n) < ((records n e he).static b).neck.scale) →
    ∀ D T : ℝ, 0 < D → 0 < T → ∃ ℓ K : ℝ, 0 < ℓ ∧ K * ℓ ^ 2 ≤ 1 ∧ ∀ᶠ n in atTop,
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ τ : ℝ, (s n : ℝ) - T / R n < τ → (Hs n).time ((Hs n).activeStage (s n)) < τ →
          τ < s n →
        ∀ z : ((Hs n).stageAt (s n)).Carrier,
          (riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ)
              ((seedTrace n).point ((Hs n).activeStage (s n))
                ((Hs n).activeStage_mono (has n)) ((Hs n).activeStage_mono (hst n))) z <
              ENNReal.ofReal (ℓ / Real.sqrt (R n)) ∨
            riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) x z <
              ENNReal.ofReal (ℓ / Real.sqrt (R n))) →
          Real.sqrt (normSq0S ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) z 4
            (metricRm04At ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) z)) ≤ K * R n) ∧
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (_hav : aSeed n ≤ v) (hvs : v ≤ s n),
          (s n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (s n))
          ((Hs n).activeStage_mono hvs) x,
        ∀ (e : Fin (Hs n).eventCount) (h1 : (Hs n).activeStage (aSeed n) ≤ e.castSucc)
          (h2 : e.succ ≤ (Hs n).activeStage (t n)) (h3 : (Hs n).activeStage v ≤ e.castSucc)
          (h4 : e.succ ≤ (Hs n).activeStage (s n)), (v : ℝ) < (Hs n).time e.succ →
        ∀ (he : T₀ n ≤ (Hs n).time e.succ) b,
          (seedTrace n).point e.succ (h1.trans e.castSucc_lt_succ.le) h2 ∉
              ((records n e he).static b).window ''
                {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (q n).modelRadius |
                  ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10} ∧
            tr.point e.succ (h3.trans e.castSucc_lt_succ.le) h4 ∉
              ((records n e he).static b).window ''
                {z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow (q n).modelRadius |
                  ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd + 10}) ∧
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (_hav : aSeed n ≤ v) (hvs : v ≤ s n),
          (s n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (s n))
          ((Hs n).activeStage_mono hvs) x,
        ∀ (e : Fin (Hs n).eventCount) (h1 : (Hs n).activeStage (aSeed n) ≤ e.castSucc)
          (h2 : e.succ ≤ (Hs n).activeStage (t n)) (h3 : (Hs n).activeStage v ≤ e.castSucc)
          (h4 : e.succ ≤ (Hs n).activeStage (s n)) (t' : ℝ),
          (v : ℝ) < t' → (Hs n).time e.castSucc < t' → t' < (Hs n).time e.succ →
        ∀ z : ((Hs n).stage e.castSucc).Carrier, ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
          (riemannianEDistOf ((Hs n).stageMetric e.castSucc t')
              ((seedTrace n).point e.castSucc h1 (e.castSucc_lt_succ.le.trans h2)) z <
              ENNReal.ofReal (ℓ / Real.sqrt (R n)) ∨
            riemannianEDistOf ((Hs n).stageMetric e.castSucc t')
              (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) z <
              ENNReal.ofReal (ℓ / Real.sqrt (R n))) →
          ricciTensor ((Hs n).stageMetric e.castSucc t') z ξ ξ ≤
            (3 / (ℓ / Real.sqrt (R n)) ^ 2) *
              ((Hs n).stageMetric e.castSucc t').inner z ξ ξ) := by
  obtain ⟨ε₀, hε₀, hP⟩ := EventData.ObservedHistory.exists_hprot_window.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro Hs t p aSeed haT seedTrace s hst has y R r hR hsmall hclock hX hwin hlate a₀ ha₀ hpin
    hscal q T₀ records hcan hacc0 hm hDm hsepW D T hD hT
  obtain ⟨ℓ, K, hℓ, hKℓ, hev⟩ := exists_uniformRmNormSqBound_and_ricciTensorBound_of_pinching Hs t p aSeed haT seedTrace
    s hst has y R r hR hsmall hclock hX hwin hlate ha₀ hpin hscal D T hD hT
  obtain ⟨C, hC, hevC⟩ := hscal D T hD hT
  refine ⟨ℓ, K, hℓ, hKℓ, ?_⟩
  filter_upwards [hev, hevC, hsepW C hC T hT, hR] with n hn hnC hsep hRn
  obtain ⟨hi, hiii⟩ := hn
  have hslab : ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n))
      (y n) (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (_hav : aSeed n ≤ v) (hvs : v ≤ s n),
        (s n : ℝ) - T / R n ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (s n))
        ((Hs n).activeStage_mono hvs) x,
      ∀ (e : Fin (Hs n).eventCount) (h3 : (Hs n).activeStage v ≤ e.castSucc)
        (h4 : e.succ ≤ (Hs n).activeStage (s n)) (t' : ℝ),
        (v : ℝ) < t' → (Hs n).time e.castSucc < t' → t' < (Hs n).time e.succ →
        metricScalarAt ((Hs n).stageMetric e.castSucc t')
          (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) ≤ C * R n := by
    intro x hx v hav hvs hθv tr e h3 h4 t' ht1 ht2 ht3
    refine hnC.2 x hx v hav hvs hθv tr e h3 h4 t' ht1 ht2 ht3 _ ?_
    rw [riemannianEDistOf_self]
    have := Real.sqrt_pos.2 hRn
    exact ENNReal.ofReal_pos.mpr (by positivity)
  exact ⟨hi, hP (Hs n) (haT n) (hsmall n) (hclock n) (seedTrace n) (y n) (records n) (hcan n)
    (hacc0 n) (hm n) (hDm n) hsep hslab, hiii⟩

theorem exists_distanceRate_of_pinching {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q₀ : Surgery.Topology.CutoffParameters}
    (hP5 : DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F q₀)
    (ind : ℕ → ℕ)
    (Hs : ℕ → EventData.ObservedHistory.{u}) (hHs : Hs = fun n => (F.tower.history (ind n)).toHistory)
    (t : ∀ n, Icc (0 : ℝ) (Hs n).horizon) (p : ∀ n, ((Hs n).stageAt (t n)).Carrier)
    (aSeed : ∀ n, Icc (0 : ℝ) (Hs n).horizon) (haT : ∀ n, aSeed n ≤ t n)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage (aSeed n))
      ((Hs n).activeStage (t n)) ((Hs n).activeStage_mono (haT n)) (p n))
    (s : ∀ n, Icc (0 : ℝ) (Hs n).horizon) (hst : ∀ n, s n ≤ t n) (has : ∀ n, aSeed n ≤ s n)
    (y : ∀ n, ((Hs n).stageAt (s n)).Carrier) (R r : ℕ → ℝ) (hR1 : ∀ᶠ n in atTop, 1 ≤ R n)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Hs n) (t n) (p n) (r n))
    (hclock : ∀ n, (aSeed n : ℝ) = (t n : ℝ) - r n ^ 2)
    (htime : ∀ n, 2 * r n ^ 2 < (t n : ℝ))
    (hlateT : Tendsto (fun n => (t n : ℝ)) atTop atTop)
    (hX : Tendsto (fun n => R n * r n ^ 2) atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ (s n : ℝ) - T / R n)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ n (τ : Icc (0 : ℝ) (Hs n).horizon) (x : ((Hs n).stageAt τ).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((Hs n).stageMetric ((Hs n).activeStage τ) τ) (a₀ + τ) x)
    (hscal : ∀ D T : ℝ, 0 < D → 0 < T → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ τ : ℝ, (s n : ℝ) - T / R n < τ → (Hs n).time ((Hs n).activeStage (s n)) < τ →
          τ < s n →
        ∀ z : ((Hs n).stageAt (s n)).Carrier,
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) x z <
            ENNReal.ofReal (1 / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) z ≤ C * R n) ∧
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (_hav : aSeed n ≤ v) (hvs : v ≤ s n),
          (s n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (s n))
          ((Hs n).activeStage_mono hvs) x,
        ∀ (e : Fin (Hs n).eventCount) (h3 : (Hs n).activeStage v ≤ e.castSucc)
          (h4 : e.succ ≤ (Hs n).activeStage (s n)) (t' : ℝ),
          (v : ℝ) < t' → (Hs n).time e.castSucc < t' → t' < (Hs n).time e.succ →
        ∀ z : ((Hs n).stage e.castSucc).Carrier,
          riemannianEDistOf ((Hs n).stageMetric e.castSucc t')
              (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) z <
            ENNReal.ofReal (1 / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric e.castSucc t') z ≤ C * R n))
    (hsep : ∀ C : ℝ, 0 ≤ C → ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop,
      ∀ e : Fin (Hs n).eventCount, (s n : ℝ) - T / R n < (Hs n).time e.succ →
        q₀.recenterConstant * q₀.delta ((Hs n).time e.succ) ≤ 1 / 2 ∧
        4 * max (3 / r n ^ 2) (C * R n) *
          (q₀.delta ((Hs n).time e.succ) ^ 4 * q₀.neckRadius ((Hs n).time e.succ) ^ 2) ≤ 1) :
    ∀ D T : ℝ, 0 < D → 0 < T → ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n in atTop,
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ τ : ℝ, (s n : ℝ) - T / R n ≤ τ → (Hs n).time ((Hs n).activeStage (s n)) ≤ τ →
          τ ≤ s n →
        riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ)
            ((seedTrace n).point ((Hs n).activeStage (s n)) ((Hs n).activeStage_mono (has n))
              ((Hs n).activeStage_mono (hst n))) x ≤
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n))
              ((seedTrace n).point ((Hs n).activeStage (s n))
                ((Hs n).activeStage_mono (has n)) ((Hs n).activeStage_mono (hst n))) x +
            ENNReal.ofReal (c * Real.sqrt (R n) * ((s n : ℝ) - τ))) ∧
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (_hav : aSeed n ≤ v) (hvs : v ≤ s n),
          (s n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (s n))
          ((Hs n).activeStage_mono hvs) x,
        ∀ (e : Fin (Hs n).eventCount) (h1 : (Hs n).activeStage (aSeed n) ≤ e.castSucc)
          (h2 : e.succ ≤ (Hs n).activeStage (t n)) (h3 : (Hs n).activeStage v ≤ e.castSucc)
          (h4 : e.succ ≤ (Hs n).activeStage (s n)) (τ : ℝ),
          (v : ℝ) ≤ τ → (Hs n).time e.castSucc ≤ τ → τ < (Hs n).time e.succ →
        riemannianEDistOf ((Hs n).stageMetric e.castSucc τ)
            ((seedTrace n).point e.castSucc h1 (e.castSucc_lt_succ.le.trans h2))
            (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) ≤
          riemannianEDistOf ((Hs n).stageMetric e.succ ((Hs n).time e.succ))
              ((seedTrace n).point e.succ (h1.trans e.castSucc_lt_succ.le) h2)
              (tr.point e.succ (h3.trans e.castSucc_lt_succ.le) h4) +
            ENNReal.ofReal (c * Real.sqrt (R n) * ((Hs n).time e.succ - τ))) := by
  subst hHs
  obtain ⟨ε₀, hε₀, hB⟩ := exists_epsilon_uniformRmNormSqBound_and_ricciTensorBound_of_pinching.{u}
  obtain ⟨T₀, q, records, hcan, hacc, hacc0, hm, hDm, hpar⟩ :=
    DifferentialGeometry.RicciFlow.LongTime.exists_late_cutoff_records_of_linked_supply hP5 hε₀
  have hR : ∀ᶠ n in atTop, 0 < R n := hR1.mono fun n h => by linarith
  have hs : Tendsto (fun n => (s n : ℝ)) atTop atTop :=
    DifferentialGeometry.RicciFlow.LongTime.tendsto_s_of_seed t s aSeed r hlateT htime hclock has
  have hlate := DifferentialGeometry.RicciFlow.LongTime.hlate_of_late s R hs hR1
  have hT₀ := DifferentialGeometry.RicciFlow.LongTime.hT₀_of_late s R T₀ hs hR1
  have hsepW : ∀ C : ℝ, 0 ≤ C → ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop,
      ∀ (e : Fin (F.tower.history (ind n)).toHistory.eventCount)
        (he : T₀ ≤ (F.tower.history (ind n)).toHistory.time e.succ) b,
        (s n : ℝ) - T / R n < (F.tower.history (ind n)).toHistory.time e.succ →
        2 * max (3 / r n ^ 2) (C * R n) < ((records (ind n) e he).static b).neck.scale := by
    intro C hC T hT
    filter_upwards [hsep C hC T hT] with n hn e he b hwe
    obtain ⟨hΛδ, hρ⟩ := hn e hwe
    obtain ⟨hδeq, hρeq, hΛeq⟩ := hpar (ind n)
    have hΛδ' : (q (ind n)).recenterConstant *
        (q (ind n)).delta ((F.tower.history (ind n)).toHistory.time e.succ) ≤ 1 / 2 := by
      rw [hδeq, hΛeq]
      exact hΛδ
    have hlow := (records (ind n) e he).inv_two_mul_delta_sq_lt_static_scale hΛδ' b
    rw [hδeq, hρeq] at hlow
    have hpos : 0 < q₀.delta ((F.tower.history (ind n)).toHistory.time e.succ) ^ 4 *
        q₀.neckRadius ((F.tower.history (ind n)).toHistory.time e.succ) ^ 2 := by
      have ht := (F.tower.history (ind n)).toHistory.time_nonneg e.succ
      have h1 := (q (ind n)).delta_pos _ ht
      have h2 := (q (ind n)).neckRadius_pos _ ht
      rw [hδeq] at h1
      rw [hρeq] at h2
      positivity
    have h2 : 2 * max (3 / r n ^ 2) (C * R n) ≤
        (2 * (q₀.delta ((F.tower.history (ind n)).toHistory.time e.succ) ^ 4 *
          q₀.neckRadius ((F.tower.history (ind n)).toHistory.time e.succ) ^ 2))⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith [hpos])]
      linarith
    linarith
  have hgeom := hB (fun n => (F.tower.history (ind n)).toHistory) t p aSeed haT seedTrace s hst
    has y R r hR hsmall hclock hX hwin hlate ha₀ hpin hscal (fun n => q (ind n)) (fun _ => T₀)
    (fun n => records (ind n)) (fun n => hcan (ind n)) (fun n => hacc0 (ind n))
    (fun n => hm (ind n)) (fun n => hDm (ind n)) hsepW
  have hrate := exists_distanceRate_of_endpointBounds (fun n => (F.tower.history (ind n)).toHistory) t p
    aSeed haT seedTrace s hst has y R hR (fun n => q (ind n)) (fun _ => T₀)
    (fun n => records (ind n)) (fun n e he => (records (ind n) e he).old_eq_retained)
    (fun n => hcan (ind n)) (fun n => hacc (ind n)) (fun n => hDm (ind n)) hT₀ hgeom
  exact hrate

theorem eventually_exists_spatialCanonicalWitness_of_high_scalar {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q₀ : Surgery.Topology.CutoffParameters}
    (hP5 : DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F q₀)
    {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} (ind : ℕ → ℕ)
    (Hs : ℕ → EventData.ObservedHistory.{u}) (hHs : Hs = fun n => (F.tower.history (ind n)).toHistory)
    (t : ∀ n, Icc (0 : ℝ) (Hs n).horizon) (p : ∀ n, ((Hs n).stageAt (t n)).Carrier)
    (aSeed : ∀ n, Icc (0 : ℝ) (Hs n).horizon) (haT : ∀ n, aSeed n ≤ t n)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage (aSeed n))
      ((Hs n).activeStage (t n)) ((Hs n).activeStage_mono (haT n)) (p n))
    (s : ∀ n, Icc (0 : ℝ) (Hs n).horizon) (hst : ∀ n, s n ≤ t n) (has : ∀ n, aSeed n ≤ s n)
    (y : ∀ n, ((Hs n).stageAt (s n)).Carrier) (R L r : ℕ → ℝ) (hR1 : ∀ᶠ n in atTop, 1 ≤ R n)
    (hL : Tendsto L atTop atTop)
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Hs n) (t n) (p n) (r n))
    (hclock : ∀ n, (aSeed n : ℝ) = (t n : ℝ) - r n ^ 2)
    (htime : ∀ n, 2 * r n ^ 2 < (t n : ℝ))
    (hlateT : Tendsto (fun n => (t n : ℝ)) atTop atTop)
    (hX : Tendsto (fun n => R n * r n ^ 2) atTop atTop)
    (hgood : ∀ᶠ n in atTop, ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hav : aSeed n ≤ v)
      (hvs : v ≤ s n), (s n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((Hs n).stageAt v).Carrier,
        riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage v) v)
            ((seedTrace n).point ((Hs n).activeStage v) ((Hs n).activeStage_mono hav)
              ((Hs n).activeStage_mono (hvs.trans (hst n)))) z ≤
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n))
              ((seedTrace n).point ((Hs n).activeStage (s n)) ((Hs n).activeStage_mono (has n))
                ((Hs n).activeStage_mono (hst n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        4 * R n ≤ metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v) z →
        (Hs n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ (s n : ℝ) - T / R n)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ n (τ : Icc (0 : ℝ) (Hs n).horizon) (x : ((Hs n).stageAt τ).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((Hs n).stageMetric ((Hs n).activeStage τ) τ) (a₀ + τ) x)
    (hscal : ∀ D T : ℝ, 0 < D → 0 < T → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ τ : ℝ, (s n : ℝ) - T / R n < τ → (Hs n).time ((Hs n).activeStage (s n)) < τ →
          τ < s n →
        ∀ z : ((Hs n).stageAt (s n)).Carrier,
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) x z <
            ENNReal.ofReal (1 / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (s n)) τ) z ≤ C * R n) ∧
      (∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (_hav : aSeed n ≤ v) (hvs : v ≤ s n),
          (s n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (s n))
          ((Hs n).activeStage_mono hvs) x,
        ∀ (e : Fin (Hs n).eventCount) (h3 : (Hs n).activeStage v ≤ e.castSucc)
          (h4 : e.succ ≤ (Hs n).activeStage (s n)) (t' : ℝ),
          (v : ℝ) < t' → (Hs n).time e.castSucc < t' → t' < (Hs n).time e.succ →
        ∀ z : ((Hs n).stage e.castSucc).Carrier,
          riemannianEDistOf ((Hs n).stageMetric e.castSucc t')
              (tr.point e.castSucc h3 (e.castSucc_lt_succ.le.trans h4)) z <
            ENNReal.ofReal (1 / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric e.castSucc t') z ≤ C * R n))
    (hsep : ∀ C : ℝ, 0 ≤ C → ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop,
      ∀ e : Fin (Hs n).eventCount, (s n : ℝ) - T / R n < (Hs n).time e.succ →
        q₀.recenterConstant * q₀.delta ((Hs n).time e.succ) ≤ 1 / 2 ∧
        4 * max (3 / r n ^ 2) (C * R n) *
          (q₀.delta ((Hs n).time e.succ) ^ 4 * q₀.neckRadius ((Hs n).time e.succ) ^ 2) ≤ 1) :
    ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ s n), (s n : ℝ) - T / R n ≤ v →
      (v : ℝ) < s n → (Hs n).time ((Hs n).activeStage v) < v →
      ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (s n))
        ((Hs n).activeStage_mono hvt) x,
        4 * R n < metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
          (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) →
        ∃ Wt : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((Hs n).stageMetric ((Hs n).activeStage v) v) eps C1' C2'
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)),
          Wt.capTubeHasNeckChart eps := by
  have hR : ∀ᶠ n in atTop, 0 < R n := hR1.mono fun n h => by linarith
  exact hwit_of_selection Hs t p aSeed haT seedTrace s hst has y R L hR hL hgood hwin
    (exists_distanceRate_of_pinching hP5 ind Hs hHs t p aSeed haT seedTrace s hst has y R r hR1
      hsmall hclock htime hlateT hX hwin ha₀ hpin hscal hsep)

end DifferentialGeometry.RicciFlow.LongTime.Dist

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

end DifferentialGeometry.RicciFlow.LongTime
