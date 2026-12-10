module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section ProducerContracts

def PickedCenterStepOne (Dw Dc Tc θ Rn Λ eps C1 C2 : ℝ) (Ctime : ℝ≥0)
    (K : Surgery.Topology.RetainedCoreHistory.{u}) (σ : Icc (0 : ℝ) K.toHistory.horizon)
    (y : (K.toHistory.stageAt σ).Carrier) : Prop :=
  ∀ (j' : Fin K.eventCount) (v : ℝ), K.time j'.castSucc < v → v < K.time j'.succ →
    (σ : ℝ) - Tc / Rn ≤ v → v ≤ σ →
  ∀ x₁ ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
      (Dw / Real.sqrt Rn),
  ∀ (hjσ : j'.castSucc ≤ K.toHistory.activeStage σ)
    (tr : Surgery.Topology.BackwardPointTrace K.toHistory j'.castSucc (K.toHistory.activeStage σ) hjσ x₁),
  ∀ x ∈ riemannianBallOf ((K.toHistory.event j').incoming.flow.metric v)
      (tr.point j'.castSucc le_rfl hjσ) (Dc / Real.sqrt Rn),
  ∀ (v' : Icc (0 : ℝ) K.toHistory.horizon), v - θ / Rn ≤ (v' : ℝ) → (v' : ℝ) ≤ v →
    K.time j'.castSucc < v' →
  ∀ z : (K.toHistory.stageAt v').Carrier, HEq z x →
    Λ * Rn ≤ metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v') v') z →
    K.toHistory.HasSpatialCanonicalTimeControl eps C1 C2 Ctime v' z

def PickedCenterWindowSeed (Dw Dc Tc θ Rn qthr : ℝ) (K : Surgery.Topology.RetainedCoreHistory.{u})
    (σ : Icc (0 : ℝ) K.toHistory.horizon) (y : (K.toHistory.stageAt σ).Carrier)
    (O : ∀ j' : Fin K.eventCount, (K.stage j'.castSucc).Carrier) (D : ℝ≥0∞) : Prop :=
  ∀ (j' : Fin K.eventCount) (v : ℝ), K.time j'.castSucc < v → v < K.time j'.succ →
    (σ : ℝ) - Tc / Rn ≤ v → v ≤ σ →
  ∀ x₁ ∈ riemannianBallOf (K.toHistory.stageMetric (K.toHistory.activeStage σ) σ) y
      (Dw / Real.sqrt Rn),
  ∀ (hjσ : j'.castSucc ≤ K.toHistory.activeStage σ)
    (tr : Surgery.Topology.BackwardPointTrace K.toHistory j'.castSucc (K.toHistory.activeStage σ) hjσ x₁),
  ∀ x ∈ riemannianBallOf ((K.toHistory.event j').incoming.flow.metric v)
      (tr.point j'.castSucc le_rfl hjσ) (Dc / Real.sqrt Rn),
  ∀ v' ∈ Ioo (K.time j'.castSucc) v, v - θ / Rn ≤ v' →
    qthr < (K.toHistory.event j').incoming.flow.scalar v' x →
    riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v') (O j') x ≤ D

theorem pickedCenterStepOne_zero (Dw Tc θ Rn Λ eps C1 C2 : ℝ) (Ctime : ℝ≥0)
    (K : Surgery.Topology.RetainedCoreHistory.{u}) (σ : Icc (0 : ℝ) K.toHistory.horizon)
    (y : (K.toHistory.stageAt σ).Carrier) :
    PickedCenterStepOne Dw 0 Tc θ Rn Λ eps C1 C2 Ctime K σ y := by
  intro j' v _ _ _ _ x₁ _ hjσ tr x hx
  exfalso
  have hx' : riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v)
      (tr.point j'.castSucc le_rfl hjσ) x < ENNReal.ofReal (0 / Real.sqrt Rn) := hx
  rw [zero_div, ENNReal.ofReal_zero] at hx'
  exact ENNReal.not_lt_zero hx'

theorem pickedCenterWindowSeed_zero (Dw Tc θ Rn qthr : ℝ) (K : Surgery.Topology.RetainedCoreHistory.{u})
    (σ : Icc (0 : ℝ) K.toHistory.horizon) (y : (K.toHistory.stageAt σ).Carrier)
    (O : ∀ j' : Fin K.eventCount, (K.stage j'.castSucc).Carrier) (D : ℝ≥0∞) :
    PickedCenterWindowSeed Dw 0 Tc θ Rn qthr K σ y O D := by
  intro j' v _ _ _ _ x₁ _ hjσ tr x hx
  exfalso
  have hx' : riemannianEDistOf ((K.toHistory.event j').incoming.flow.metric v)
      (tr.point j'.castSucc le_rfl hjσ) x < ENNReal.ofReal (0 / Real.sqrt Rn) := hx
  rw [zero_div, ENNReal.ofReal_zero] at hx'
  exact ENNReal.not_lt_zero hx'

end ProducerContracts

end DifferentialGeometry.RicciFlow.LongTime
