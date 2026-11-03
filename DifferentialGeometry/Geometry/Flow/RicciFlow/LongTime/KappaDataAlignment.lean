module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KappaDiagonalExtraction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NoncollapsedCanonicalHypothesesDefs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

namespace ObservedHistory

universe u

theorem exists_traced_volume_lower_bound_of_profile_data {H : ℕ → ObservedHistory.{u}}
    {t : ∀ n, Icc (0 : ℝ) (H n).horizon} {y : ∀ n, ((H n).stageAt (t n)).Carrier} {R : ℕ → ℝ}
    {hR : ∀ n, 0 < R n} (d : DifferentialGeometry.RicciFlow.LongTime.NoncollapsedCanonicalHypotheses H t y R hR) (σ : ℕ → ℝ)
    (hσ : Tendsto (fun n => σ n * Real.sqrt (R n)) atTop atTop) :
    ∃ ρnc : ℕ → ℝ, (∀ n, ρnc n ≤ σ n) ∧
      Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop ∧
      ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - T / R n ≤ v →
        ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
          ((H n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (H n).isParabolicallyRmControlledBall v
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (d.kappa * r'' ^ 3) ≤
            Geometry.Collapse.ballVolume ((H n).stageMetric ((H n).activeStage v) v)
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'' :=
  exists_tracedKappa_le d.volume_ge σ hσ

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
