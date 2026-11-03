module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateComparisonSliceDichotomy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ShallowContracts

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem boundedCurvatureAtDistance_of_shallowSliceCurvatureDichotomy_for_retainedCore :
    ∃ η₃ Cup Lc : ℝ, 0 < η₃ ∧ 0 < Cup ∧ 0 < Lc ∧
    ∀ (K : ℕ → RetainedCoreHistory.{u}) (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
      (y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier) (R : ℕ → ℝ), (∀ n, 0 < R n) →
      (∀ᶠ n in atTop, 1 ≤ R n) →
      ObservedHistory.shallowSliceCurvatureDichotomy η₃ Lc (fun n => (K n).toHistory) σ y R →
      ObservedHistory.ShallowBcadC (fun n => (K n).toHistory) σ y R :=
  ObservedHistory.backward_scalar_le_of_slice_dichotomy.{u}

end DifferentialGeometry.RicciFlow.Surgery.Topology
