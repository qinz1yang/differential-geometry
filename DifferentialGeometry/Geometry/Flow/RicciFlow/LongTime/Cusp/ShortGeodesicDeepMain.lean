module

public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicClosedRange
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ShortGeodesicDeepExterior

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

def deepenTruncationOf {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)
    {b : ℝ} (hb : 2 ≤ b) : HyperbolicTruncation H :=
  Truncation.deepenTruncation T (Truncation.isClosed_range_cuspMap T) hb

open DifferentialGeometry.RicciFlow.LongTime in
def deepExteriorOf {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} {cores : PersistentHyperbolicCores F K}
    (E : PersistentCuspExterior cores) {b : ℝ} (hb : 2 ≤ b) : PersistentCuspExterior cores :=
  deepExterior E (fun i q => Truncation.isClosed_range_cuspMap (E.truncation i) q) hb

end DifferentialGeometry.RicciFlow.LongTime
