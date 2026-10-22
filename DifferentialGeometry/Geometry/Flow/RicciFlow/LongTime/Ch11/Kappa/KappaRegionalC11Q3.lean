import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Kappa.KappaEndToEndC11Q2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SliceHistoryBridgeP6M

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def RegionalKappa_C11Q3 (K : RetainedCoreHistory.{u}) (j : Fin K.eventCount)
    (U : Set (K.stage j.castSucc).Carrier) (a t ρ κ : ℝ) : Prop :=
  ∀ (τ : Icc (0 : ℝ) K.toHistory.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
    K.time j.castSucc < τ → (τ : ℝ) < K.time j.succ →
    ∀ z ∈ U, ∀ zz : (K.toHistory.stageAt τ).Carrier, HEq zz z →
    ∀ b : ℝ, 0 < b → b ≤ ρ → K.toHistory.isParabolicallyRmControlledBall τ zz b →
      ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
        riemannianVolumeMeasure ThreeModel (K.toHistory.stageAt τ).Carrier
          (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ)
          (riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage τ) τ) zz b)

theorem regionalKappa_of_window_C11Q3 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {A κ : ℝ} (hκ : 0 ≤ κ)
    (hW : LocalKappaWindowAt_P6B F (fun _ => 0) A κ) :
    ∃ T : ℝ, 0 < T ∧ ∀ n, let H := (F.tower.history n).toHistory;
    ∀ (t₀ : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t₀).Carrier) (r : ℝ),
      T ≤ (t₀ : ℝ) → 2 * r ^ 2 < (t₀ : ℝ) → hasSmallParabolicCurvature H t₀ p r →
      ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t₀) t₀) p r →
      ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t₀), (aSeed : ℝ) = (t₀ : ℝ) - r ^ 2 →
      ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t₀)
        (H.activeStage_mono haT) p,
      ∀ (j : Fin (F.tower.history n).eventCount)
        (U : Set ((F.tower.history n).stage j.castSucc).Carrier) (a t ρ : ℝ),
        (t₀ : ℝ) - r ^ 2 / 2 ≤ a → t ≤ (t₀ : ℝ) → ρ < r / 100 →
        (∀ (τ : Icc (0 : ℝ) H.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          ∀ (hav : aSeed ≤ τ) (hvt : τ ≤ t₀),
          ∀ z ∈ U, ∀ zz : (H.stageAt τ).Carrier, HEq zz z →
            riemannianEDistOf (H.stageMetric (H.activeStage τ) τ)
              (seedTrace.point (H.activeStage τ) (H.activeStage_mono hav)
                (H.activeStage_mono hvt)) zz < ENNReal.ofReal (A * r)) →
        RegionalKappa_C11Q3 (F.tower.history n) j U a t ρ κ := by
  obtain ⟨T, hT, hK⟩ := hW
  refine ⟨T, hT, ?_⟩
  intro n H t₀ p r hTt hr hsmall hvol aSeed haT hclock seedTrace j U a t ρ ha ht hρ hU τ haτ hτt _ _
    z hz zz hzz b hb hbρ hball
  have hr0 : 0 < r := hsmall.1
  have hav : aSeed ≤ τ := by
    change (aSeed : ℝ) ≤ (τ : ℝ)
    rw [hclock]
    nlinarith
  have hvt : τ ≤ t₀ := by
    change (τ : ℝ) ≤ (t₀ : ℝ)
    linarith
  have hx := hU τ haτ hτt hav hvt z hz zz hzz
  have h := hK n t₀ p r hTt hr hsmall hvol aSeed haT hclock seedTrace τ hav hvt (by linarith)
    zz hx b (by simpa using hb.le) (hbρ.trans_lt hρ) hball
  rw [ENNReal.ofReal_mul hκ, ENNReal.ofReal_pow hb.le] at h
  exact h

end DifferentialGeometry.RicciFlow.LongTime
