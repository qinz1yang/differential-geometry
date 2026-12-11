module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HDist
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueSliceTransfer.Defs

public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}

theorem hFront (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hRFCa : ∀ (s : RegularSlice F.observation) (pp : CutoffParameters),
      pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
      pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
      DifferentialGeometry.Geometry.Neck.transitionEnd + 3 < pp.modelRadius → pp.modelAccuracy ≤ 3 / 4 →
      4 ≤ pp.modelOrder →
      ∀ (i : Fin (sliceHistory F s).eventCount)
        (R : GeometricCutoffRecord (sliceHistory F s).toHistory i pp),
        (∀ b, LongTime.linkedCanonicalWindow (R.static b)) →
        ∀ y ∈ frontier (range ((sliceHistory F s).toHistory.event i).oldOutput),
          ∃ (b : ((sliceHistory F s).toHistory.event i).RetainedBoundaryIndex)
            (c : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar (R.static b).delta), c.1.2 ≤ 1 ∧
              (R.static b).inclusion ((R.static b).witness.retained c) = y) :
    ∀ (θ Dcap : ℝ), DifferentialGeometry.Geometry.Neck.transitionEnd + 3 < Dcap → ∃ (Tf εFr : ℝ), 0 < εFr ∧
      ∀ s : RegularSlice F.observation, Tf ≤ s.time → ∀ T₀ : ℝ, Tf ≤ T₀ → T₀ ≤ s.time →
      ∀ (pp : CutoffParameters)
        (records : ∀ i : Fin (sliceHistory F s).eventCount,
          T₀ - θ ≤ (sliceHistory F s).time i.succ →
          GeometricCutoffRecord (sliceHistory F s).toHistory i pp),
        pp.delta = Hp.parameters.delta → pp.neckRadius = Hp.parameters.neckRadius →
        pp.fixed = Hp.parameters.fixed → pp.recenterConstant = Hp.parameters.recenterConstant →
        32 * (Dcap + 1) + 2 ≤ pp.modelRadius →
        pp.modelAccuracy ≤ εFr → 4 ≤ pp.modelOrder →
        (∀ i hi b, LongTime.linkedCanonicalWindow ((records i hi).static b)) →
      ∀ (j : Fin (sliceHistory F s).eventCount)
        (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ),
        ∀ y ∈ frontier (range ((sliceHistory F s).toHistory.event j).oldOutput),
          ∃ (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
            (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius),
            ((records j hj).static b).window x = y ∧ ‖x.val‖ < Dcap - 1 + 1 := by
  intro θ Dcap hDcap
  refine ⟨0, 3 / 4, by norm_num, ?_⟩
  intro s _ T₀ _ _ pp records h1 h2 h3 h4 hrad hacc hord hlink j hj
  have hte : 0 < DifferentialGeometry.Geometry.Neck.transitionEnd := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  have hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 3 < pp.modelRadius := by linarith
  exact hFront_of_collar (Dc := Dcap - 1) (records j hj)
    (hRFCa s pp h1 h2 h3 h4 hD hacc hord j (records j hj) (hlink j hj))
    (fun b cc hcc => rfcB (records j hj) b (hlink j hj b) hacc (by linarith) hD cc hcc)

end DifferentialGeometry.RicciFlow.LongTime
