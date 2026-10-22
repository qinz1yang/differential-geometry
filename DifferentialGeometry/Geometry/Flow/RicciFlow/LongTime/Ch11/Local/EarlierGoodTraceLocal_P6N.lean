import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Local.BoundedCurvatureAtDistanceSliceTerminal_P6L
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Local.AdapterGood_P6L
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Local.AdapterTrunc_P6L

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped NNReal Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

variable (H : ObservedHistory.{u})

theorem hasSpatialCanonicalTimeControl_on_window_traces_P6N
    {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    {T aSeed s : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ T) (hsT : s ≤ T) (has : aSeed ≤ s)
    {p : (H.stageAt T).Carrier}
    (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage T)
      (H.activeStage_mono haT) p)
    (y : (H.stageAt s).Carrier) {Q L θ Rad : ℝ} (hQ : 0 < Q)
    (hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ s),
      (s : ℝ) - L ^ 2 / Q ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage s) s)
              (seedTrace.point (H.activeStage s) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt Q) →
        4 * Q ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hθ : θ ≤ L ^ 2) (hwin : (aSeed : ℝ) ≤ s - θ / Q)
    (hdist : ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
      ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ s), (s : ℝ) - θ / Q ≤ v →
      ∀ tr : BackwardPointTrace H (H.activeStage v) (H.activeStage s) (H.activeStage_mono hvs) x,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hsT)))
            (tr.point (H.activeStage v) le_rfl (H.activeStage_mono hvs)) ≤
          riemannianEDistOf (H.stageMetric (H.activeStage s) s)
              (seedTrace.point (H.activeStage s) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt Q)) :
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
      ∀ (v : Icc (0 : ℝ) H.horizon) (hvs : v ≤ s), (s : ℝ) - θ / Q ≤ v →
      ∀ tr : BackwardPointTrace H (H.activeStage v) (H.activeStage s) (H.activeStage_mono hvs) x,
        4 * Q ≤ metricScalarAt (H.stageMetric (H.activeStage v) v)
          (tr.point (H.activeStage v) le_rfl (H.activeStage_mono hvs)) →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v
          (tr.point (H.activeStage v) le_rfl (H.activeStage_mono hvs)) := by
  intro x hx v hvs hθv tr hR
  have hav : aSeed ≤ v := hwin.trans hθv
  have hLθ : (s : ℝ) - L ^ 2 / Q ≤ (s : ℝ) - θ / Q :=
    sub_le_sub_left (div_le_div_of_nonneg_right hθ hQ.le) _
  exact hgood v hav hvs (hLθ.trans hθv) _ (hdist x hx v hav hvs hθv tr) hR

theorem derivative_footprint_on_window_traces_P6N
    {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {s : Icc (0 : ℝ) H.horizon}
    (y : (H.stageAt s).Carrier) {Q θ Rad : ℝ}
    (hgoodW : ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
      ∀ (v : Icc (0 : ℝ) H.horizon) (hvs : v ≤ s), (s : ℝ) - θ / Q ≤ v →
      ∀ tr : BackwardPointTrace H (H.activeStage v) (H.activeStage s) (H.activeStage_mono hvs) x,
        4 * Q ≤ metricScalarAt (H.stageMetric (H.activeStage v) v)
          (tr.point (H.activeStage v) le_rfl (H.activeStage_mono hvs)) →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v
          (tr.point (H.activeStage v) le_rfl (H.activeStage_mono hvs))) :
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
      ∀ (v : Icc (0 : ℝ) H.horizon) (hvs : v ≤ s), (s : ℝ) - θ / Q ≤ v →
      ∀ tr : BackwardPointTrace H (H.activeStage v) (H.activeStage s) (H.activeStage_mono hvs) x,
        H.time (H.activeStage v) < (v : ℝ) → (v : ℝ) < H.horizon →
        4 * Q < metricScalarAt (H.stageMetric (H.activeStage v) v)
          (tr.point (H.activeStage v) le_rfl (H.activeStage_mono hvs)) →
        |derivWithin (fun w => metricScalarAt (H.stageMetric (H.activeStage v) w)
            (tr.point (H.activeStage v) le_rfl (H.activeStage_mono hvs))) (Iic (v : ℝ)) v| ≤
          Ctime' * metricScalarAt (H.stageMetric (H.activeStage v) v)
            (tr.point (H.activeStage v) le_rfl (H.activeStage_mono hvs)) ^ 2 :=
  fun x hx v hvs hθv tr hage htop hR => (hgoodW x hx v hvs hθv tr hR.le).2 hage htop

theorem hasSpatialCanonicalTimeControl_at_terminal_of_selection_P6N
    {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    {T aSeed s : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ T) (hsT : s ≤ T) (has : aSeed ≤ s)
    {p : (H.stageAt T).Carrier}
    (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage T)
      (H.activeStage_mono haT) p)
    (y : (H.stageAt s).Carrier) {Q L Rad : ℝ} (hQ : 0 < Q)
    (hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ s),
      (s : ℝ) - L ^ 2 / Q ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage s) s)
              (seedTrace.point (H.activeStage s) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) y +
            ENNReal.ofReal (L / Real.sqrt Q) →
        4 * Q ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hRad : Rad ≤ L) :
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s) y (Rad / Real.sqrt Q),
      4 * Q ≤ metricScalarAt (H.stageMetric (H.activeStage s) s) x →
      H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' s x := by
  intro x hx hR
  have hwin : (s : ℝ) - L ^ 2 / Q ≤ (s : ℝ) :=
    sub_le_self _ (div_nonneg (sq_nonneg L) hQ.le)
  refine hgood s has le_rfl hwin x ?_ hR
  have hyx : riemannianEDistOf (H.stageMetric (H.activeStage s) s) y x ≤
      ENNReal.ofReal (L / Real.sqrt Q) :=
    (le_of_lt hx).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hRad (Real.sqrt_nonneg Q)))
  exact (riemannianEDistOf_triangle _ _ y x).trans (add_le_add le_rfl hyx)

theorem scalar_gradient_at_terminal_of_good_P6N
    {eps C1' C2' : ℝ} {Ctime' : ℝ≥0} {s : Icc (0 : ℝ) H.horizon} {x : (H.stageAt s).Carrier}
    (hx : H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' s x)
    (w : TangentSpace ThreeModel x) :
    |(show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ)
        (metricScalarAt (H.stageMetric (H.activeStage s) s)) x w)| ≤
      C2' * metricScalarAt (H.stageMetric (H.activeStage s) s) x *
        Real.sqrt (metricScalarAt (H.stageMetric (H.activeStage s) s) x) *
        Real.sqrt ((H.stageMetric (H.activeStage s) s).inner x w w) := by
  obtain ⟨⟨W, -⟩, -⟩ := hx
  exact W.gradient w

theorem eventually_window_scale_le_P6N {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (θ Rad : ℝ) :
    ∀ᶠ n in atTop, θ ≤ L n ^ 2 ∧ Rad ≤ L n := by
  filter_upwards [hL.eventually_ge_atTop (max (max θ Rad) 1)] with n hn
  have h1 : (1 : ℝ) ≤ L n := (le_max_right _ _).trans hn
  have hθ : θ ≤ L n := ((le_max_left θ Rad).trans (le_max_left _ _)).trans hn
  refine ⟨hθ.trans ?_, ((le_max_right θ Rad).trans (le_max_left _ _)).trans hn⟩
  nlinarith

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
