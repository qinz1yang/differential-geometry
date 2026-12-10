module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedSlabEndpoints
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabSpatialJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTensorContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalTimeExtension
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction
public import DifferentialGeometry.Geometry.Metric.Restriction
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Continuity
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (P : OrientedThreeStage.{u})

theorem MetricSmoothUpTo.metricDerivNorm_continuousOn
    {g : ℝ → P.Metric} {J : Set ℝ} (hg : P.MetricSmoothUpTo g J)
    (gInf gRef : P.Metric) (a : ℕ) :
    ContinuousOn (fun q : ℝ × P.Carrier => metricDerivNorm a (g q.1) gInf gRef q.2)
      (J ×ˢ univ) := by
  exact DerivativeNorm.continuousOn_metricDerivNorm_of_smoothMetricFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (hg.toSmoothMetricFamilyUpTo P) gInf gRef a

theorem MetricSmoothUpTo.terminal_convergence {g : ℝ → P.Metric} {u v : ℝ}
    (hg : P.MetricSmoothUpTo g (Icc u v)) (huv : u < v)
    {K : Set P.Carrier} (hK : IsCompact K) (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d ∈ Ico u v, ∀ t ∈ Ioo d v, ∀ x ∈ K,
      metricDerivNorm a (g t) (g v) (g v) x < ε := by
  have h := DerivativeNorm.tendstoUniformlyOn_metricDerivNorm_of_smoothMetricFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (hg.toSmoothMetricFamilyUpTo P) a huv
    (subset_rfl : Icc u v ⊆ Icc u v) hK
  rw [Metric.tendstoUniformlyOn_iff] at h
  have h' : ∀ᶠ t in 𝓝[<] v, ∀ x ∈ K,
      metricDerivNorm a (g t) (g v) (g v) x < ε := by
    filter_upwards [h ε hε] with t ht x hx
    have hnn : 0 ≤ metricDerivNorm a (g t) (g v) (g v) x := by
      rw [metricDerivNorm]
      positivity
    have hxx := ht x hx
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnn] at hxx
    exact hxx
  exact (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset huv).mp h'

theorem ClosedSlab.terminalRegularRegion_eq_univ {u v : ℝ} (G : P.ClosedSlab u v) :
    (G.restrictIncoming le_rfl G.lt le_rfl).terminalRegularRegion = univ := by
  obtain ⟨K, hK, hbound⟩ := G.curvature_bound P
  apply eq_univ_of_forall
  intro x
  refine ⟨univ, isOpen_univ, mem_univ x, u, ⟨le_rfl, G.lt⟩, K, hK, ?_⟩
  intro y _ t ht
  exact hbound t ⟨ht.1, ht.2.le⟩ y

theorem ClosedSlab.endpoint_terminalMetricConverges {u v : ℝ} (G : P.ClosedSlab u v) :
    (G.restrictIncoming le_rfl G.lt le_rfl).TerminalMetricConverges
      ((G.flow.metric v).restrictOpen
        (G.restrictIncoming le_rfl G.lt le_rfl).terminalRegularOpen) := by
  let : SecondCountableTopology P.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace P.Carrier
  let F := G.restrictIncoming le_rfl G.lt le_rfl
  let : LocallyCompactSpace F.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace F.terminalRegularOpen
  intro K hK a ε hε
  have hc : IsCompact (Subtype.val '' K : Set P.Carrier) := hK.image continuous_subtype_val
  obtain ⟨d, hd, hbound⟩ := G.smoothUpTo.terminal_convergence P G.lt hc a hε
  refine ⟨d, hd, fun t ht x hx => ?_⟩
  rw [DerivativeNorm.Restriction.metricDerivNorm_restrictOpen]
  exact hbound t ht x.1 ⟨x, hx, rfl⟩

def ClosedSlab.endpointTerminalLimitMetric {u v : ℝ} (G : P.ClosedSlab u v) :
    (G.restrictIncoming le_rfl G.lt le_rfl).TerminalLimitMetric where
  metric := (G.flow.metric v).restrictOpen
    (G.restrictIncoming le_rfl G.lt le_rfl).terminalRegularOpen
  converges := G.endpoint_terminalMetricConverges P

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}}

theorem ClosedSlab.endpointTerminalLimitMetric_extendedMetric_of_le
    {a b : ℝ} (S : P.ClosedSlab a b) {v : ℝ} (hv : v ≤ b) :
    (S.endpointTerminalLimitMetric P).extendedMetric v =
      (S.flow.metric v).restrictOpen
        (S.restrictIncoming le_rfl S.lt le_rfl).terminalRegularOpen := by
  rcases lt_or_eq_of_le hv with hlt | rfl
  · rw [IncomingSlab.TerminalLimitMetric.extendedMetric_before _ hlt]
    rfl
  · rw [IncomingSlab.TerminalLimitMetric.extendedMetric_terminal]
    rfl

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage

end

section

set_option autoImplicit false
noncomputable section

open Set

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ}

theorem ClosedSlab.riemannianEDistOf_endpointTerminalLimitMetric
    (A : P.ClosedSlab a s)
    (x y : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) :
    riemannianEDistOf (A.endpointTerminalLimitMetric P).metric x y =
      riemannianEDistOf (A.flow.metric s) x.val y.val := by
  exact riemannianEDistOf_restrictOpen_of_isClosed (A.flow.metric s)
    (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen
    (by
      change IsClosed (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularRegion
      rw [A.terminalRegularRegion_eq_univ P]
      exact isClosed_univ) x y

theorem ClosedSlab.mem_scaled_endpoint_closedBall_iff
    (A : P.ClosedSlab a s) (Q : ℝ) (hQ : 0 < Q)
    (x y : (A.restrictIncoming le_rfl A.lt le_rfl).terminalRegularOpen) (R : ℝ) :
    y ∈ riemannianClosedBallOf (scaleMetric Q hQ (A.endpointTerminalLimitMetric P).metric) x R ↔
      y.val ∈ riemannianClosedBallOf (A.flow.metric s) x.val (R / Real.sqrt Q) := by
  have hr : Real.sqrt Q * (R / Real.sqrt Q) = R := by
    rw [mul_div_cancel₀ R (Real.sqrt_pos.mpr hQ).ne']
  have hball := riemannianClosedBallOf_scaleMetric Q hQ
    (A.endpointTerminalLimitMetric P).metric x (R / Real.sqrt Q)
  rw [hr] at hball
  rw [hball]
  change riemannianEDistOf (A.endpointTerminalLimitMetric P).metric x y ≤ _ ↔ _
  rw [A.riemannianEDistOf_endpointTerminalLimitMetric x y]
  rfl

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage

end
end
