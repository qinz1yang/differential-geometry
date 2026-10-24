import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MacroWholeBallWbd01
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueSliceTransfer
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.L862Pinching
import DifferentialGeometry.Geometry.Neck.PinchingDatum
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Curvature.DimensionThree
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem curvatureOperatorLowerBoundAt_of_fixedHI {X : Type u} [TopologicalSpace X]
    [ChartedSpace ThreeSpace X] [IsManifold ThreeModel ∞ X] [T2Space X]
    {a₀ : ℝ} {Phi : ℝ → ℝ} (hPhi : Perelman.AdmissiblePinchingFunction Phi)
    (hbound : ∀ a : ℝ, a₀ ≤ a → ∀ R ν : ℝ,
      (R, ν) ∈ fixedHamiltonIveyRegion a → -ν ≤ Phi R)
    (gm : SmoothRiemannianMetric ThreeModel X) {a : ℝ} (ha : a₀ ≤ a) (x : X)
    (hx : InFixedHamiltonIveyRegion gm a x) :
    curvatureOperatorLowerBoundAt gm x (metricAlgebraicCurvatureTensorAt gm x)
      (Phi (metricScalarAt gm x)) := by
  have hdim : Module.finrank ℝ (TangentSpace ThreeModel x) = 3 := by
    change Module.finrank ℝ ThreeSpace = 3
    simp [ThreeSpace]
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt gm x hdim
  have hr := (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion gm a x).mp hx
  have hb := hbound a ha _ _ hr
  have hp := hPhi.pos (metricScalarAt gm x)
  rw [leastCurvatureOperatorEigenvalueAt_eq_sectionalMin gm x basis horth] at hb
  refine (curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le gm basis horth).mpr ?_
  linarith

section Slice

variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem hpinchS {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
    (Hp : AnalyticSurgeryProfile F δ) :
    ∃ Phi : ℝ → ℝ, Perelman.AdmissiblePinchingFunction Phi ∧
      ∀ s : RegularSlice F.observation, ∀ v : Icc (0 : ℝ) s.history.horizon, v ≤ sliceTop s →
        ∀ x, curvatureOperatorLowerBoundAt (s.history.stageMetric (s.history.activeStage v) v) x
          (metricAlgebraicCurvatureTensorAt (s.history.stageMetric (s.history.activeStage v) v) x)
          (Phi (metricScalarAt (s.history.stageMetric (s.history.activeStage v) v) x)) := by
  obtain ⟨Phi, hPhi, hbound⟩ :=
    Perelman.exists_admissiblePinchingFunction_neg_le_of_fixedHamiltonIveyRegion
      Hp.pinchingShift_pos
  refine ⟨Phi, hPhi, fun s v _ x => ?_⟩
  have ha : Hp.pinchingShift ≤ Hp.pinchingShift + v := le_add_of_nonneg_right v.2.1
  exact curvatureOperatorLowerBoundAt_of_fixedHI hPhi hbound _ ha x
    (DifferentialGeometry.RicciFlow.LongTime.slice_history_fixedHI Hp s v x)

end Slice

end DifferentialGeometry.RicciFlow.LongTime
