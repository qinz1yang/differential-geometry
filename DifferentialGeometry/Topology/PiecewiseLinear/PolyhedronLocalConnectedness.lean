module

public import Mathlib.Topology.Connected.LocallyConnected
public import DifferentialGeometry.Topology.SimplicialComplex.GeometricConnectivity
public import DifferentialGeometry.External.ClassificationOfSurfaces.Topology.InvarianceOfDomain
public import DifferentialGeometry.Topology.PiecewiseLinear.Triangulation

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsPolyhedron.locallyPathConnectedSpace [FiniteDimensional ℝ E] {P : Set E}
    (hP : IsPolyhedron P) : LocallyPathConnectedSpace P := by
  obtain ⟨K, hKfin, hK⟩ := hP.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  rw [← hK]
  exact DifferentialGeometry.Topology.SimplicialComplex.locallyPathConnectedSpace_geometricSpace K

theorem locallyConnectedSpace_space (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    LocallyConnectedSpace K.space := by
  let _ : LocallyPathConnectedSpace K.space :=
    DifferentialGeometry.Topology.SimplicialComplex.locallyPathConnectedSpace_geometricSpace K
  exact inferInstance

theorem IsPolyhedron.locallyConnectedSpace [FiniteDimensional ℝ E] {P : Set E}
    (hP : IsPolyhedron P) : LocallyConnectedSpace P := by
  let _ : LocallyPathConnectedSpace P := hP.locallyPathConnectedSpace
  exact inferInstance

end DifferentialGeometry.Topology.PiecewiseLinear
