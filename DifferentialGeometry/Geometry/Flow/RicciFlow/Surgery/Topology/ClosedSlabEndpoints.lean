module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Analysis.Calculus.EndpointDerivative

@[expose] public section

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P : OrientedThreeStage.{u}} {u v : ℝ} (G : P.ClosedSlab u v)

theorem ricciAt_continuousOn (x : P.Carrier) (X Y : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    ContinuousOn (fun t => G.flow.ricciAt t x (vec2 X Y)) (Icc u v) := by
  have heval := DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.eval_continuous
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) (s := 2) G.equation.ricciCont
    (P := Icc u v) (τ := fun t => t.1) (b := fun _ => x)
    continuous_subtype_val (fun t => t.2) continuous_const
    (v := fun i _ => vec2 X Y i) (fun _ => continuous_const)
  rw [continuousOn_iff_continuous_domRestrict]
  exact heval

theorem endpoint_derivatives (x : P.Carrier) (X Y : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    HasDerivWithinAt (fun t => (G.flow.metric t).inner x X Y)
      (-2 * G.flow.ricciAt u x (vec2 X Y)) (Ici u) u ∧
    HasDerivWithinAt (fun t => (G.flow.metric t).inner x X Y)
      (-2 * G.flow.ricciAt v x (vec2 X Y)) (Iic v) v := by
  exact DifferentialGeometry.Analysis.hasDerivWithinAt_endpoints_of_hasDerivWithinAt_Ioo
    G.lt (G.equation.smoothMetric.coeff_cont x X Y)
    (continuousOn_const.mul (G.ricciAt_continuousOn x X Y))
    (fun t ht => G.equation.equation ⟨t, ht⟩ x X Y)

def restrictClosed {a b : ℝ} (hua : u ≤ a) (hab : a < b) (hbv : b ≤ v) :
    P.ClosedSlab a b where
  lt := hab
  flow := G.flow
  equation := RicciFlow.isSolutionOn_timeRestrict G.equation
    (fun _ ht => ⟨hua.trans ht.1, ht.2.trans hbv⟩)
    (fun _ ht => ⟨hua.trans_lt ht.1, ht.2.trans_le hbv⟩)
  smoothUpTo := G.smoothUpTo.mono (fun _ ht => ⟨hua.trans ht.1, ht.2.trans hbv⟩)

def restrictIncoming {a b : ℝ} (hua : u ≤ a) (hab : a < b) (hbv : b ≤ v) :
    P.IncomingSlab a b where
  lt := hab
  flow := G.flow
  equation := RicciFlow.isSolutionOn_timeRestrict G.equation
    (fun _ ht => ⟨hua.trans ht.1, ht.2.le.trans hbv⟩)
    (fun _ ht => ⟨hua.trans_lt ht.1, ht.2.trans_le hbv⟩)
  smoothUpTo := G.smoothUpTo.mono (fun _ ht => ⟨hua.trans ht.1, ht.2.le.trans hbv⟩)



end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab
