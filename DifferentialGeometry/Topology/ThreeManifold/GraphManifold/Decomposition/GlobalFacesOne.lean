module

public import DifferentialGeometry.Analysis.Calculus.SupportedMultiplication
public import DifferentialGeometry.Analysis.FiniteSum.WeightedSum
public import DifferentialGeometry.Geometry.Boundary.DefiningFunction.FaceFunctions
public import DifferentialGeometry.Topology.Manifold.Corner.DefiningFunctions
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.GlobalFacesPatch
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.GlobalFacesSign

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff
