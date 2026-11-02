import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NeckThresholdObstruction
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem not_forall_scaled_inv_sq_lt_of_antitone {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (hρa : AntitoneOn q.neckRadius (Ici 0)) (ind : ℕ → ℕ) (r : ℕ → ℝ) (hr : ∀ k, 0 < r k)
    (Tno : ∀ k, Icc (0 : ℝ) (F.tower.history (ind k)).toHistory.horizon) (R : ℕ → ℝ)
    (hQρ : ∀ k, R k ≤ ((q.rescale (r k ^ 2) (pow_pos (hr k) 2)).neckRadius
      ((F.tower.history (ind k)).rescaleTime (pow_pos (hr k) 2) (Tno k)) ^ 2)⁻¹) :
    let Ho : ℕ → RetainedCoreHistory.{u} := fun k => F.tower.history (ind k)
    let c : ℕ → ℝ := fun k => r k ^ 2
    let Qs : ℕ → ℝ := fun n => (q.neckRadius (Ho n).horizon ^ 2)⁻¹
    ∀ n, ¬ c n * Qs n < R n :=
  fun n => not_scaled_inv_sq_lt_at_horizon q hρa (F.tower.history (ind n)) (pow_pos (hr n) 2) (Tno n)
    (hQρ n)

end DifferentialGeometry.RicciFlow.Surgery.Topology
