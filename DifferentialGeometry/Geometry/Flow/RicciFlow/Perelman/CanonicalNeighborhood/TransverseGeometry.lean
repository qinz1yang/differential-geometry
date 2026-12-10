module

public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
public import DifferentialGeometry.Geometry.Metric.ConeChart.Defs
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Neck

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]

structure TransversePath (p z : M) (sphere : Set M) where
  curve : ℝ → M
  continuous : ContinuousOn curve (Set.Icc 0 1)
  start : curve 0 = p
  finish : curve 1 = z
  collar : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Cylinder M ∞
  collar_domain : Set.univ ×ˢ Set.Icc (-1) 1 ⊆ collar.source
  central_eq : sphere = collar '' (Set.univ ×ˢ ({0} : Set ℝ))
  crossings : Finset ℝ
  crossings_interior : ∀ s ∈ crossings, s ∈ Set.Ioo 0 1
  crossings_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, curve s ∈ sphere ↔ s ∈ crossings
  transverse : ∀ s ∈ crossings,
    deriv (fun t => (collar.symm (curve t)).2) s ≠ 0

def TransversePath.intersection {p z : M} {sphere : Set M}
    (c : TransversePath p z sphere) : ℤ :=
  ∑ s ∈ c.crossings, if 0 < deriv (fun t => (c.collar.symm (c.curve t)).2) s then 1 else -1

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood
