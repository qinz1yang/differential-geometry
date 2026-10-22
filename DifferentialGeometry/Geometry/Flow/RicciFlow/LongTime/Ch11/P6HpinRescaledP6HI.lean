import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6GapWireKP6WR
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HIPropagationResidueP6HP2

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

theorem hpin_rescaled_of_records_P6HI {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {pF : CutoffParameters}
    (records : ∀ n (e : Fin (F.tower.history n).eventCount),
      GeometricCutoffRecord (F.tower.history n).toHistory e pF)
    (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (n : ℕ)
    (τ' : Icc (0 : ℝ) ((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).toHistory.horizon)
    (x : (((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).toHistory.stageAt τ').Carrier) :
    InFixedHamiltonIveyRegion
      (((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).toHistory.stageMetric
        (((F.tower.history (ind n)).rescale_P6N (c n) (hc n)).toHistory.activeStage τ') τ') (0 + τ')
            x := by
  obtain ⟨a, ha, hHI⟩ := exists_initialHI_P6WR F
  have hpos : 0 < a / c n := rescaledHIParam_pos_P6HP2 ha (hc n)
  have h := ObservedHistory.hiActive_of_records_P6HP ((F.tower.history (ind n)).rescale_P6N (c n)
      (hc n)).toHistory
    (fun i => (records (ind n) i).rescale_P6M (c n) (hc n)) hpos
    (fun y => (F.tower.history (ind n)).rescale_initialHI_P6HP2 (hc n) 0 ha (hHI (ind n)) y) τ' x
  have hτ : (0 : ℝ) ≤ τ' := τ'.2.1
  exact inFixedHamiltonIveyRegion_of_le_P6HP (by linarith) (by linarith) h

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
