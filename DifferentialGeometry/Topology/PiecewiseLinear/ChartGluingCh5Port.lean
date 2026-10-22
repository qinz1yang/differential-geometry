import DifferentialGeometry.Topology.PiecewiseLinear.ChartGluing
import DifferentialGeometry.Topology.PiecewiseLinear.Moise352Producer

open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

open DifferentialGeometry.Topology.Manifold (AtlasOn)

theorem exists_atlasOn_union_three_of_metrizable
    {Y : Type u} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    (A : AtlasOn (plGroupoid 3) U) (B : AtlasOn (plGroupoid 3) V) :
    Nonempty (AtlasOn (plGroupoid 3) (U ∪ V)) :=
  exists_atlasOn_union_of_plApproximation_of_metrizable plApproximation_three hU hV A B

end DifferentialGeometry.Topology.PiecewiseLinear
