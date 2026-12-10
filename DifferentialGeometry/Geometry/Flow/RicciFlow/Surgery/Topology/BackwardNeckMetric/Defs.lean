module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderTimeErrorJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalTimeExtension
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

noncomputable section

open Bundle Set Filter Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology BigOperators
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private local instance neckSigmaCompactDefs (δ : ℝ) : SigmaCompactSpace (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel
      (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ).isOpen)

def TerminalLimitMetric.neckMetric (L : G.TerminalLimitMetric) {δ : ℝ} {k : ℕ}
    (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k) (v : ℝ) :
    SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :=
  let V := N.cylindricalChart.target
  let Φ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ ≃ₘ⟮DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ V := N.cylindricalChart.chart
  scaleMetric N.scale N.scale_pos
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross ((L.extendedMetric (s + v / N.scale)).restrictOpen V) Φ)

abbrev BackwardNeckMetric.cylinderJet (δ : ℝ) (q : ℕ) (v : ℝ) :
    Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2 :=
  shrinkingCylinderTimeJet δ q v

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
