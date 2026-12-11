module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedTracedRegion
public import DifferentialGeometry.Topology.ThreeManifold.EventData.BallTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedRestrictionBounds

public section

section SliceSeedTracedRegion

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Comparison
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem slice_seed_tracedRegion
    {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ) (s : RegularSlice F.observation)
    {a : Icc (0 : ℝ) s.history.horizon} {τ r K Λ : ℝ}
    (hτ : 0 < τ) (hr : 0 < r) (hK : 0 < K) (hΛ : 1 ≤ Λ)
    (hKΛ : 2 * (9 * K) < Λ ^ 2) (hexp : Real.exp (9 * K * τ) < 2)
    (ha : a.val = s.time - τ * r ^ 2) (hat : a ≤ sliceTop s) (hhalf : s.time / 2 ≤ a.val)
    {p y : (s.history.stageAt (sliceTop s)).Carrier}
    (hy : y ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) p r)
    (Y : BackwardPointTrace s.history (s.history.activeStage a)
      (s.history.activeStage (sliceTop s)) (s.history.activeStage_mono hat) y)
    (hbound : ∀ (v : Icc (0 : ℝ) s.history.horizon) (hav : a ≤ v) (hvt : v ≤ sliceTop s),
      ∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage v) v)
        (Y.point (s.history.activeStage v) (s.history.activeStage_mono hav) (s.history.activeStage_mono hvt)) (20 * r),
      Real.sqrt (normSq0S (s.history.stageMetric (s.history.activeStage v) v) q 4
        (metricRm04At (s.history.stageMetric (s.history.activeStage v) v) q)) ≤ K / r ^ 2)
    (hδ : ∀ n (i : Fin (F.tower.history n).eventCount),
      (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
      ∀ j, (Hp.records n i).delta j ≤ 1 / 8646)
    (hnom : ∀ n (i : Fin (F.tower.history n).eventCount),
      (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
      ∀ h, Λ * (Hp.records n i).nominalRadius h ≤ r) :
    s.history.isTracedRegion (sliceTop s) p (2 * r) (τ * r ^ 2) (K / r ^ 2) := by
  let H := sliceTowerHistory s
  let cut := sliceTowerTime s
  let a' := restrictTime H cut a
  let t' := restrictTime H cut (sliceTop s)
  let Y' := traceAtOfRestriction H cut (hat := hat) Y
  have hbound' := seed_trace_ball_bound_of_restriction H cut (hat := hat) Y hbound
  have hy' := (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.metricBall_heq (H.restrict_stageAt cut (sliceTop s))
    (H.restrict_sliceMetric cut (sliceTop s))
    (restrictPoint_heq H cut (sliceTop s) p).symm
    (restrictPoint_heq H cut (sliceTop s) y).symm r).mp hy
  have hregular : H.time (H.activeStage t') < t'.val := s.preceding
  have hevent (i : Fin H.eventCount) (hf : H.activeStage a' ≤ i.castSucc)
      (hl : i.succ ≤ H.activeStage t') : H.time i.succ ∈ Icc (s.time / 2) s.time := by
    have h := (H.crossed_event_iff_mem_Ioc a' t' i).mp ⟨hf, hl⟩
    exact ⟨hhalf.trans h.1.le, h.2⟩
  have htr := record_seed_tracedRegion H Hp.parameters (Hp.records (sliceTowerIndex s))
    hτ hr hK hΛ hKΛ hexp (a := a') (t := t') ha hat hregular hy' Y' hbound'
    (fun i hf hl => hδ (sliceTowerIndex s) i (hevent i hf hl))
    (fun i hf hl => hnom (sliceTowerIndex s) i (hevent i hf hl))
  exact (isTracedRegion_restrict_iff s (sliceTop s) p (2 * r) (τ * r ^ 2) (K / r ^ 2)).mpr htr

end DifferentialGeometry.RicciFlow.LongTime
end
end SliceSeedTracedRegion

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Comparison
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
  (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)

variable (hG2 : ∀ w : ℝ, 0 < w → ∃ a c c₁ Λ₀ b₀ T₀ : ℝ,
    0 < a ∧ 2 * a ^ 2 < c ∧ 0 < c₁ ∧ 1 ≤ Λ₀ ∧ 0 < b₀ ∧ 0 < T₀ ∧
    ∀ s : RegularSlice F.observation, T₀ ≤ s.time →
    ∀ (p : (s.history.stageAt (sliceTop s)).Carrier) (r : ℝ), 0 < r →
      r ≤ b₀ * Real.sqrt s.time →
      (∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) p r,
        SectionalBoundedBelowAt (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time)
          q (-(r ^ 2)⁻¹)) →
      ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume
        (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) p r →
      (∀ n (i : Fin (F.tower.history n).eventCount),
        (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
        ∀ h, Λ₀ * (Hp.records n i).nominalRadius h ≤ r) →
      ∃ y ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) p r,
        ∀ v : Icc (0 : ℝ) s.history.horizon, s.time - c * r ^ 2 ≤ v.val →
        ∃ yv : (s.history.stageAt v).Carrier,
          (v.val = s.time → HEq yv y) ∧
          hasSmallParabolicCurvature s.history v yv (a * r) ∧
          ENNReal.ofReal (c₁ * (a * r) ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric (s.history.activeStage v) v) yv (a * r) ∧
          ∃ A : BackwardPointTrace s.history (s.history.activeStage v)
              (s.history.activeStage (sliceTop s))
              (s.history.activeStage_mono (show v ≤ sliceTop s from v.property.2)) y,
            A.point (s.history.activeStage v) le_rfl
              (s.history.activeStage_mono (show v ≤ sliceTop s from v.property.2)) = yv)

include hdec hG2

theorem w2_of_g2 :
    ∀ w : ℝ, 0 < w → ∃ T Λ b τ C : ℝ, 0 < T ∧ 1 ≤ Λ ∧ 0 < b ∧ 0 < τ ∧ 0 < C ∧
      τ * b ^ 2 < 1 / 2 ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (p : (s.history.stageAt (sliceTop s)).Carrier) (r : ℝ), 0 < r →
        r ≤ b * Real.sqrt s.time →
        (∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) p r,
          SectionalBoundedBelowAt (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time)
            q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume
          (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) p r →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, Λ * (Hp.records n i).nominalRadius h ≤ r) →
        s.history.isTracedRegion (sliceTop s) p (2 * r) (τ * r ^ 2) (C / r ^ 2) := by
  intro w hw
  obtain ⟨a, c, c₁, Λ₀, b₀, Tseed, ha, hac, hc₁, _, hb₀, hTseed, hseed⟩ := hG2 w hw
  have hc : 0 < c := (by positivity : 0 ≤ 2 * a ^ 2).trans_lt hac
  obtain ⟨Tcurv, ρ, K, hTcurv, hρ, hK, henlarge⟩ := enlarged_rm_bound_along_seed_trace Hp ha hc₁
  obtain ⟨b, τ, hb, hτ, hbb₀, hbρ, hτc, hwindow, hexp⟩ := exists_window_constants hc hb₀ hρ hK
  obtain ⟨Λ, hΛ, hΛ₀, hKΛ⟩ := exists_cutoff_multiplier (9 * K) Λ₀
  obtain ⟨Tδ, _, hδ⟩ := eventually_recent_cutoff_accuracy Hp hdec
  let T := max Tseed (max (2 * Tcurv) Tδ)
  have hT : 0 < T := hTseed.trans_le (le_max_left _ _)
  refine ⟨T, Λ, b, τ, K, hT, hΛ, hb, hτ, hK, hwindow, ?_⟩
  intro s hs p r hr hrb hsec hvol hrec
  have hsSeed : Tseed ≤ s.time := (le_max_left Tseed _).trans hs
  have hsCurv : 2 * Tcurv ≤ s.time := (le_max_left (2 * Tcurv) Tδ).trans ((le_max_right Tseed _).trans hs)
  have hsδ : Tδ ≤ s.time := (le_max_right (2 * Tcurv) Tδ).trans ((le_max_right Tseed _).trans hs)
  have hrb₀ : r ≤ b₀ * Real.sqrt s.time := hrb.trans
    (mul_le_mul_of_nonneg_right hbb₀ (Real.sqrt_nonneg _))
  obtain ⟨y, hy, hseedTime⟩ := hseed s hsSeed p r hr hrb₀ hsec hvol
    (recent_nominal_mono Hp hΛ₀ hrec)
  have hlowLe : s.time - τ * r ^ 2 ≤ s.time := sub_le_self _ (by positivity)
  have hlow := window_time_and_radius hb hτ hbρ hwindow s.positive hr hrb ⟨le_rfl, hlowLe⟩
  let l : Icc (0 : ℝ) s.history.horizon := ⟨s.time - τ * r ^ 2, hlow.2.1.le, hlowLe⟩
  have hlt : l ≤ sliceTop s := hlowLe
  have hsize : ∀ v : Icc (0 : ℝ) s.history.horizon, l ≤ v → Tcurv ≤ v.val ∧ r ≤ ρ * Real.sqrt v := by
    intro v hlv
    have hv := window_time_and_radius hb hτ hbρ hwindow s.positive hr hrb
      (show v.val ∈ Icc (s.time - τ * r ^ 2) s.time from ⟨hlv, v.property.2⟩)
    exact ⟨by linarith [hv.1], hv.2.2⟩
  obtain ⟨Y, hY⟩ := henlarge s l hlt y r hr hsize (by
    intro v hlv
    have hv : s.time - c * r ^ 2 ≤ v.val := by
      have hm := mul_le_mul_of_nonneg_right hτc (sq_nonneg r)
      have hl : s.time - τ * r ^ 2 ≤ v.val := hlv
      linarith
    obtain ⟨yv, _, hseedv, hvolv, A, hA⟩ := hseedTime v hv
    exact ⟨yv, hseedv, hvolv, A, hA⟩)
  exact slice_seed_tracedRegion Hp s hτ hr hK hΛ hKΛ hexp (a := l) rfl hlt hlow.1.le
    hy Y (fun v hlv _ => hY v hlv) (hδ s.time hsδ) hrec

theorem macro_whole_ball_of_g2 : MacroWholeBall Hp :=
  macroWholeBall_of_bufferedTrace Hp (w2_of_g2 Hp hdec hG2)

end DifferentialGeometry.RicciFlow.LongTime
