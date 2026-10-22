import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Dist.SurgeryNoShortcutC11D
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalTimeControlPointSelection

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped NNReal Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

theorem hgood_center_transport_P6DP4D {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    (H : ObservedHistory.{u}) (Tn aSeed s t : Icc (0 : ℝ) H.horizon)
    (haT : aSeed ≤ Tn) (hsT : s ≤ Tn) (has : aSeed ≤ s) (hat : aSeed ≤ t) (hts : t ≤ s)
    (p : (H.stageAt Tn).Carrier)
    (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) p)
    (w : (H.stageAt s).Carrier) (y : (H.stageAt t).Carrier) {R Λ L δ : ℝ}
    (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ s),
      (s : ℝ) - Λ ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvs.trans hsT))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage s) s)
              (seedTrace.point (H.activeStage s) (H.activeStage_mono has)
                (H.activeStage_mono hsT)) w +
            ENNReal.ofReal (Λ / Real.sqrt R) →
        4 * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hcomp : riemannianEDistOf (H.stageMetric (H.activeStage t) t)
        (seedTrace.point (H.activeStage t) (H.activeStage_mono hat)
          (H.activeStage_mono (hts.trans hsT))) y ≤
      riemannianEDistOf (H.stageMetric (H.activeStage s) s)
          (seedTrace.point (H.activeStage s) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) w +
        ENNReal.ofReal (δ / Real.sqrt R))
    (hwinL : (s : ℝ) - Λ ^ 2 / R ≤ (t : ℝ) - L ^ 2 / R) (hLδ : L + δ ≤ Λ) :
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
      (t : ℝ) - L ^ 2 / R ≤ (v : ℝ) →
      ∀ z : (H.stageAt v).Carrier,
        riemannianEDistOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
              (H.activeStage_mono (hvt.trans (hts.trans hsT)))) z ≤
          riemannianEDistOf (H.stageMetric (H.activeStage t) t)
              (seedTrace.point (H.activeStage t) (H.activeStage_mono hat)
                (H.activeStage_mono (hts.trans hsT))) y +
            ENNReal.ofReal (L / Real.sqrt R) →
        4 * R ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) z →
        H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z := by
  intro v hav hvt hvw z hd hz
  refine hgood v hav (hvt.trans hts) (by linarith) z ?_ hz
  have hsum : ENNReal.ofReal (δ / Real.sqrt R) + ENNReal.ofReal (L / Real.sqrt R) ≤
      ENNReal.ofReal (Λ / Real.sqrt R) := by
    rw [← ENNReal.ofReal_add (div_nonneg hδ (Real.sqrt_nonneg R))
      (div_nonneg hL (Real.sqrt_nonneg R)), ← add_div]
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg R)
  calc _ ≤ _ := hd
    _ ≤ (riemannianEDistOf (H.stageMetric (H.activeStage s) s)
          (seedTrace.point (H.activeStage s) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) w + ENNReal.ofReal (δ / Real.sqrt R)) +
          ENNReal.ofReal (L / Real.sqrt R) := add_le_add hcomp le_rfl
    _ = riemannianEDistOf (H.stageMetric (H.activeStage s) s)
          (seedTrace.point (H.activeStage s) (H.activeStage_mono has)
            (H.activeStage_mono hsT)) w +
          (ENNReal.ofReal (δ / Real.sqrt R) + ENNReal.ofReal (L / Real.sqrt R)) := add_assoc _ _ _
    _ ≤ _ := add_le_add le_rfl hsum

theorem window_center_transport_P6DP4D {f s t R : ℕ → ℝ}
    (hclose : ∀ n, s n - t n ≤ 1 / R n)
    (h : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, f n ≤ s n - T / R n) :
    ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, f n ≤ t n - T / R n := by
  intro T hT
  filter_upwards [h (T + 1) (by linarith)] with n hn
  have h1 : (T + 1) / R n = T / R n + 1 / R n := by
    rw [add_div]
  have h2 := hclose n
  linarith

theorem hgood_center_transport_seq_P6DP4D {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    (H : ℕ → ObservedHistory.{u}) (Tn aSeed s t : ∀ n, Icc (0 : ℝ) (H n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, s n ≤ Tn n) (has : ∀ n, aSeed n ≤ s n)
    (hat : ∀ n, aSeed n ≤ t n) (hts : ∀ n, t n ≤ s n)
    (p : ∀ n, ((H n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (H n) ((H n).activeStage (aSeed n))
      ((H n).activeStage (Tn n)) ((H n).activeStage_mono (haT n)) (p n))
    (w : ∀ n, ((H n).stageAt (s n)).Carrier) (y : ∀ n, ((H n).stageAt (t n)).Carrier)
    {R Λ : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hΛ : ∀ n, 2 ≤ Λ n)
    (hclose : ∀ n, (s n : ℝ) - t n ≤ 1 / R n)
    (hgood : ∀ n, ∀ (v : Icc (0 : ℝ) (H n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ s n),
      (s n : ℝ) - Λ n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((H n).stageAt v).Carrier,
        riemannianEDistOf ((H n).stageMetric ((H n).activeStage v) v)
            ((seedTrace n).point ((H n).activeStage v) ((H n).activeStage_mono hav)
              ((H n).activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((H n).stageMetric ((H n).activeStage (s n)) (s n))
              ((seedTrace n).point ((H n).activeStage (s n)) ((H n).activeStage_mono (has n))
                ((H n).activeStage_mono (hsT n))) (w n) +
            ENNReal.ofReal (Λ n / Real.sqrt (R n)) →
        4 * R n ≤ metricScalarAt ((H n).stageMetric ((H n).activeStage v) v) z →
        (H n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hcomp : ∀ n, riemannianEDistOf ((H n).stageMetric ((H n).activeStage (t n)) (t n))
        ((seedTrace n).point ((H n).activeStage (t n)) ((H n).activeStage_mono (hat n))
          ((H n).activeStage_mono ((hts n).trans (hsT n)))) (y n) ≤
      riemannianEDistOf ((H n).stageMetric ((H n).activeStage (s n)) (s n))
          ((seedTrace n).point ((H n).activeStage (s n)) ((H n).activeStage_mono (has n))
            ((H n).activeStage_mono (hsT n))) (w n) +
        ENNReal.ofReal (1 / Real.sqrt (R n))) :
    ∀ n, ∀ (v : Icc (0 : ℝ) (H n).horizon) (hav : aSeed n ≤ v) (hvt : v ≤ t n),
      (t n : ℝ) - (Λ n - 2) ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((H n).stageAt v).Carrier,
        riemannianEDistOf ((H n).stageMetric ((H n).activeStage v) v)
            ((seedTrace n).point ((H n).activeStage v) ((H n).activeStage_mono hav)
              ((H n).activeStage_mono (hvt.trans ((hts n).trans (hsT n))))) z ≤
          riemannianEDistOf ((H n).stageMetric ((H n).activeStage (t n)) (t n))
              ((seedTrace n).point ((H n).activeStage (t n)) ((H n).activeStage_mono (hat n))
                ((H n).activeStage_mono ((hts n).trans (hsT n)))) (y n) +
            ENNReal.ofReal ((Λ n - 2) / Real.sqrt (R n)) →
        4 * R n ≤ metricScalarAt ((H n).stageMetric ((H n).activeStage v) v) z →
        (H n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z := by
  intro n
  have hΛn := hΛ n
  have hRn := hR n
  have hwinL : (s n : ℝ) - Λ n ^ 2 / R n ≤ (t n : ℝ) - (Λ n - 2) ^ 2 / R n := by
    have h1 : (Λ n - 2) ^ 2 / R n + 1 / R n ≤ Λ n ^ 2 / R n := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hRn.le
      nlinarith
    linarith [hclose n]
  exact hgood_center_transport_P6DP4D (H n) (Tn n) (aSeed n) (s n) (t n) (haT n) (hsT n) (has n)
    (hat n) (hts n) (p n) (seedTrace n) (w n) (y n) zero_le_one (by linarith) (hgood n)
    (hcomp n) hwinL (by linarith)

theorem hcomp_event_of_noShortcut_P6DP4D (H : ObservedHistory.{u}) (e : Fin H.eventCount)
    {first last : Fin (H.eventCount + 1)} {hle : first ≤ last} {endpoint : (H.stage last).Carrier}
    (A : BackwardPointTrace H first last hle endpoint)
    (hf : first ≤ e.castSucc) (hl : e.succ ≤ last)
    {fixed : StaticCapScaffold} {Dc εc : ℝ} {mc : ℕ}
    (S : ∀ b : (H.event e).RetainedBoundaryIndex,
      (H.event e).PresentedStaticCap fixed Dc mc εc b)
    (hOld : (H.event e).old = (H.event e).transition.trace.retainedCore)
    (hcanonical : ∀ b, (S b).hasCanonicalWindow) (hε : εc ≤ 1 / 2)
    (hD : StandardCap.transitionEnd + 10 < Dc)
    {ym : (H.stage e.castSucc).Carrier} {yp : (H.stage e.succ).Carrier}
    (hy : (H.event e).RegularCrossing ym yp)
    (hseedprot : ∀ b, A.point e.succ (hf.trans (Fin.castSucc_lt_succ (i := e)).le) hl ∉
      (S b).window '' {x : standardCapWindow Dc | ‖x.val‖ ≤ StandardCap.transitionEnd + 10})
    (hyprot : ∀ b, yp ∉ (S b).window ''
      {x : standardCapWindow Dc | ‖x.val‖ ≤ StandardCap.transitionEnd + 10})
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] H.time e.succ,
      riemannianEDistOf (H.stageMetric e.castSucc t)
          (A.point e.castSucc hf ((Fin.castSucc_lt_succ (i := e)).le.trans hl)) ym ≤
        riemannianEDistOf (H.stageMetric e.succ (H.time e.succ))
            (A.point e.succ (hf.trans (Fin.castSucc_lt_succ (i := e)).le) hl) yp +
          ENNReal.ofReal δ :=
  H.surgery_no_shortcut_C11D e S hOld hcanonical hε hD (A.crossing e hf hl) hy hseedprot hyprot hδ

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
