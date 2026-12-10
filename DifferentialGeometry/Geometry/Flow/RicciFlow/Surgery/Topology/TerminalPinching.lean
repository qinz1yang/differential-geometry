module

public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.CurvatureOperator
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PinchingDatum
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCurvatureConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalTimeExtension
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed

public section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.curvatureOperatorLowerBoundAt_of_phiAlmostNonnegative
    (L : G.TerminalLimitMetric) {Phi : ℝ → ℝ} (hPhi : Continuous Phi)
    (hpinch : RicciFlow.Perelman.PhiAlmostNonnegative G.flow (Ico a s) Phi)
    (x : G.terminalRegularOpen) :
    curvatureOperatorLowerBoundAt L.metric x (metricAlgebraicCurvatureTensorAt L.metric x)
      (Phi (metricScalarAt L.metric x)) := by
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have hp := (RicciFlow.Perelman.phiAlmostNonnegative_iff_neg_le_leastCurvatureOperatorEigenvalueAt
    G.flow (Ico a s) Phi (by exact hdim)).mp hpinch
  have htime : ∀ᶠ t : ℝ in 𝓝[<] s, t ∈ Ioo a s := Ioo_mem_nhdsLT G.lt
  have heventual : ∀ᶠ t in 𝓝[<] s,
      -Phi (metricScalarAt (G.flow.metric t) x.val) ≤
        leastCurvatureOperatorEigenvalueAt (G.flow.metric t) x.val
          (metricAlgebraicCurvatureTensorAt (G.flow.metric t) x.val) :=
    htime.mono fun t ht => hp t ⟨ht.1.le, ht.2⟩ x.val
  have hlimit : -Phi (metricScalarAt L.metric x) ≤
      leastCurvatureOperatorEigenvalueAt L.metric x
        (metricAlgebraicCurvatureTensorAt L.metric x) :=
    le_of_tendsto_of_tendsto
      (((hPhi.tendsto (metricScalarAt L.metric x)).comp
        (L.tendsto_metricScalarAt x)).neg)
      (L.tendsto_leastCurvatureOperatorEigenvalueAt x) heventual
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt L.metric x (by
    change Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3
    exact hdim)
  exact (curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le
    basis horth).mpr (neg_le.mp hlimit)

theorem TerminalLimitMetric.extendedMetric_curvatureOperatorLowerBoundAt_of_phiAlmostNonnegative
    (L : G.TerminalLimitMetric) {Phi : ℝ → ℝ} (hPhi : Continuous Phi)
    (hpinch : RicciFlow.Perelman.PhiAlmostNonnegative G.flow (Ico a s) Phi)
    {t : ℝ} (ht : t ∈ Icc a s) (x : G.terminalRegularOpen) :
    curvatureOperatorLowerBoundAt (L.extendedMetric t) x
      (metricAlgebraicCurvatureTensorAt (L.extendedMetric t) x)
      (Phi (metricScalarAt (L.extendedMetric t) x)) := by
  rcases lt_or_eq_of_le ht.2 with hts | rfl
  · rw [L.extendedMetric_before hts, ← DifferentialGeometry.localPullMetric_subtype_val,
      metricScalarAt_localPull, curvatureOperatorLowerBoundAt_localPullMetric_iff]
    exact hpinch t ⟨ht.1, hts⟩ x.val
  · rw [L.extendedMetric_terminal]
    exact L.curvatureOperatorLowerBoundAt_of_phiAlmostNonnegative hPhi hpinch x

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
