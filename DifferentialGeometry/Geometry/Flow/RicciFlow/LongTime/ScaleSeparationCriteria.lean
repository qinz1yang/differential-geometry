module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarScaleSeparation
public import DifferentialGeometry.Analysis.Order.Archimedean

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem sq_mul_qcanSup_lt_scalar_of_qcanSup_lt_original_scalar {pBase : Surgery.Topology.CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase C P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (ind : ℕ → ℕ) (r : ℕ → ℝ) (hr : ∀ k, 0 < r k)
    (σ : ∀ k, Icc (0 : ℝ)
      ((F.tower.history (ind k)).rescale (r k ^ 2) (pow_pos (hr k) 2)).toHistory.horizon)
    (y : ∀ k, (((F.tower.history (ind k)).rescale (r k ^ 2)
      (pow_pos (hr k) 2)).toHistory.stageAt (σ k)).Carrier) (R : ℕ → ℝ)
    (hRdef : ∀ k, R k = metricScalarAt (((F.tower.history (ind k)).rescale (r k ^ 2)
      (pow_pos (hr k) 2)).toHistory.stageMetric (((F.tower.history (ind k)).rescale (r k ^ 2)
        (pow_pos (hr k) 2)).toHistory.activeStage (σ k)) (σ k)) (y k))
    (hsep : ∀ n, DifferentialGeometry.RicciFlow.LongTime.qcanSup S (F.tower.history (ind n)).horizon <
      origScalar (F.tower.history (ind n)) (pow_pos (hr n) 2) (σ n) (y n)) :
    let Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => F.tower.history (ind k)
    let c : ℕ → ℝ := fun k => r k ^ 2
    let Qs : ℕ → ℝ := fun n => DifferentialGeometry.RicciFlow.LongTime.qcanSup S (Ho n).horizon
    ∀ n, c n * Qs n < R n :=
  rescaled_qcanSup_lt_scalar_of_qcanSup_lt_original_scalar S (fun k => F.tower.history (ind k)) (fun k => r k ^ 2)
    (fun k => pow_pos (hr k) 2) σ y R hRdef hsep

theorem sq_mul_lt_of_le_max {pBase : Surgery.Topology.CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase C P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (ind : ℕ → ℕ) (r R Qt : ℕ → ℝ) (hQt : ∀ k, Qt k < R k) (hR1 : ∀ k : ℕ, (k : ℝ) + 1 < R k)
    (henv : ∀ n, r n ^ 2 * DifferentialGeometry.RicciFlow.LongTime.qcanSup S (F.tower.history (ind n)).horizon ≤
      max (Qt n) ((n : ℝ) + 1)) :
    let Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u} := fun k => F.tower.history (ind k)
    let c : ℕ → ℝ := fun k => r k ^ 2
    let Qs : ℕ → ℝ := fun n => DifferentialGeometry.RicciFlow.LongTime.qcanSup S (Ho n).horizon
    ∀ n, c n * Qs n < R n :=
  DifferentialGeometry.Analysis.Order.lt_of_le_max hQt hR1 henv

end DifferentialGeometry.RicciFlow.LongTime
