module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessMargins
public import DifferentialGeometry.Geometry.Neck.SpatialTransport

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open Perelman.CanonicalNeighborhood

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

structure BufferedFootprintData (E : MetricCutCapEvent P Q a s) (p : P.Carrier)
    (q : Q.Carrier) (ηout C1 C2 m : ℝ) (k : ℕ) where
  ηout_lt : ηout < 1 / 11
  one_le_C1 : 1 ≤ C1
  one_le_C2 : 1 ≤ C2
  m_pos : 0 < m
  m_le : m ≤ 1 / 2
  order_le : max 2 ⌈ηout⁻¹⌉₊ ≤ k
  J : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.Carrier Q.Carrier ∞
  J_apply : J p = q
  U : Opens P.Carrier
  U_sub : (U : Set P.Carrier) ⊆ J.source
  v : ℕ → ℝ
  v_mem : ∀ n, v n ∈ Ioo a s
  v_tendsto : Tendsto v atTop (𝓝 s)
  Q_pos : 0 < metricScalarAt E.outputMetric q
  scalar_tendsto : Tendsto (fun n => metricScalarAt (E.incoming.flow.metric (v n)) p) atTop
    (𝓝 (metricScalarAt E.outputMetric q))
  footprint : ∀ᶠ n in atTop,
    riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (E.incoming.flow.metric (v n)) p
      ((8 * C1 + 3 * ((ηout / 2)⁻¹ + 7) * Real.sqrt C2) /
        Real.sqrt (metricScalarAt (E.incoming.flow.metric (v n)) p)) ⊆ U
  comparison : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => E.incoming.flow.metric (v n))
      (fun _ => E.outputMetric) J U {0} k δ)
  gradient_tendsto : ∀ w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel q, ∃ u : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel p,
    Tendsto (fun n => (show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ)
        (metricScalarAt (E.incoming.flow.metric (v n))) p u)) atTop
      (𝓝 (show ℝ from mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 𝓘(ℝ, ℝ) (metricScalarAt E.outputMetric) q w)) ∧
    Tendsto (fun n => (E.incoming.flow.metric (v n)).inner p u u) atTop
      (𝓝 (E.outputMetric.inner q w w))

structure BufferedTransferData (E : MetricCutCapEvent P Q a s) (p : P.Carrier)
    (q : Q.Carrier) (ηfine ηout C1 C2 m : ℝ) (k : ℕ) extends
    E.BufferedFootprintData p q ηout C1 C2 m k where
  ηfine_le : ηfine ≤ Geometry.Neck.neckModelTolerance (ηout / 2)
  fine : ∀ᶠ n in atTop, ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (E.incoming.flow.metric (v n)) ηfine
    C1 C2 p, W.capTubeHasNeckChart ηfine ∧ W.HasMargins m

variable {E : MetricCutCapEvent P Q a s} {p : P.Carrier} {q : Q.Carrier}
  {ηfine ηout C1 C2 m : ℝ} {k : ℕ}

def BufferedTransferData.ofFootprint
    (D : E.BufferedFootprintData p q ηout C1 C2 m k)
    (hle : ηfine ≤ Geometry.Neck.neckModelTolerance (ηout / 2))
    (hfine : ∀ᶠ n in atTop, ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (E.incoming.flow.metric (D.v n))
      ηfine C1 C2 p, W.capTubeHasNeckChart ηfine ∧ W.HasMargins m) :
    E.BufferedTransferData p q ηfine ηout C1 C2 m k :=
  { D with ηfine_le := hle, fine := hfine }



end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
