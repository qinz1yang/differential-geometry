module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Backward.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Comparison
  DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def RegEvent {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {s₀ s₁ : ℝ} (E : EventData.MetricCutCapEvent P Q s₀ s₁)
    (p : P.Carrier) (q : Q.Carrier) (r : ℝ) : Prop :=
  ∃ p' : E.incoming.terminalRegularOpen, p'.val = p ∧
    riemannianBallOf E.outputMetric q r ⊆ interior (range E.oldOutput) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
      (∀ z ∈ riemannianBallOf E.terminal.metric p' ρ,
        z.val ∈ interior (Subtype.val '' E.old) ∧
          ∃ y ∈ riemannianBallOf E.outputMetric q ρ, E.RegularCrossing z.val y) ∧
      (∀ y ∈ riemannianBallOf E.outputMetric q ρ,
        ∃ z ∈ riemannianBallOf E.terminal.metric p' ρ, E.RegularCrossing z.val y)) ∧
    (∀ ρ : ℝ, 0 ≤ ρ → ρ < r → IsCompact (riemannianClosedBallOf E.terminal.metric p' ρ))

def Reg (N : EventData.ObservedHistory.{u}) {a u : Icc (0 : ℝ) N.horizon} (hau : a ≤ u)
    {x : (N.stageAt u).Carrier}
    (X : BackwardPointTrace N (N.activeStage a) (N.activeStage u) (N.activeStage_mono hau) x)
    (r : ℝ) : Prop :=
  (∀ (v : Icc (0 : ℝ) N.horizon) (hav : a ≤ v) (hvu : v ≤ u),
    ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
        (X.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hvu)) r,
      SectionalBoundedBelowAt (N.stageMetric (N.activeStage v) v) q (-(r ^ 2)⁻¹)) ∧
  (∃ K : ℝ, ∀ (v : Icc (0 : ℝ) N.horizon) (hav : a ≤ v) (hvu : v ≤ u),
    ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage v) v)
        (X.point (N.activeStage v) (N.activeStage_mono hav) (N.activeStage_mono hvu)) r,
      metricScalarAt (N.stageMetric (N.activeStage v) v) q ≤ K) ∧
  ∀ (i : Fin N.eventCount) (hf : N.activeStage a ≤ i.castSucc) (hl : i.succ ≤ N.activeStage u),
    RegEvent (N.event i)
      (X.point i.castSucc hf (i.castSucc_lt_succ.le.trans hl))
      (X.point i.succ (hf.trans i.castSucc_lt_succ.le) hl) r

theorem reg_top (N : EventData.ObservedHistory.{u}) (u : Icc (0 : ℝ) N.horizon)
    (x : (N.stageAt u).Carrier) {r : ℝ}
    (hsec0 : ∀ q ∈ riemannianBallOf (N.stageMetric (N.activeStage u) u) x r,
      SectionalBoundedBelowAt (N.stageMetric (N.activeStage u) u) q (-(r ^ 2)⁻¹)) :
    Reg N (le_refl u) (BackwardPointTrace.singleton N (N.activeStage u) x) r := by
  obtain ⟨K, hK⟩ := (isCompact_univ.image
    (metricScalar_smooth (N.stageMetric (N.activeStage u) u)).continuous).bddAbove
  refine ⟨fun v hav hvu q hq => ?_, ⟨K, fun v hav hvu q _ => ?_⟩, fun i hf hl => ?_⟩
  · obtain rfl : v = u := le_antisymm hvu hav
    exact hsec0 q hq
  · obtain rfl : v = u := le_antisymm hvu hav
    exact hK ⟨q, mem_univ _, rfl⟩
  · exact absurd (hl.trans hf) (not_le_of_gt (Fin.castSucc_lt_succ (i := i)))

end DifferentialGeometry.RicciFlow.LongTime
