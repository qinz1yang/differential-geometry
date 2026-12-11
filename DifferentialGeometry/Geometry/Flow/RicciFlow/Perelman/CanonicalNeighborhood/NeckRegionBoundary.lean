module

public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Order.DenselyOrdered
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckLocalTransport
public import DifferentialGeometry.Geometry.Neck.SpatialNeckTopology
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.Images

@[expose] public section
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Manifold

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}

def StrongNeck.region {eps : ℝ} {x : M} {t : ℝ} (nk : StrongNeck S D eps x t) : Set M :=
  nk.map '' (Set.univ ×ˢ Set.Icc (-10) 10)

theorem StrongNeck.frontier_region {eps : ℝ} {x : M} {t : ℝ} (nk : StrongNeck S D eps x t) :
    frontier nk.region = nk.map '' (Set.univ ×ˢ ({-10, 10} : Set ℝ)) := by
  have h11 : (10 : ℝ) < eps⁻¹ := by
    have h : (1 / 11 : ℝ)⁻¹ < eps⁻¹ :=
      (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 11) nk.eps_pos).2 nk.eps_small
    norm_num at h
    linarith
  exact (DifferentialGeometry.Geometry.Neck.SpatialNeck.frontier_image_slab nk.toSpatialNeck) (by linarith) h11 (by norm_num)

def StrongNeck.toLocalNeck {eps : ℝ} {x : M} {t : ℝ} (nk : StrongNeck S D eps x t) :
    LocalNeck S D eps x t nk.region where
  strong := nk
  region_eq := rfl
  boundary_eq := nk.frontier_region

theorem canonicalAlternative_neck_of_strongNeck {eps : ℝ} {x : M} {t : ℝ} {C : ℝ}
    (nk : StrongNeck S D eps x t) :
    Nonempty (CanonicalAlternative S D eps C x t nk.region) :=
  ⟨CanonicalAlternative.neck nk.toLocalNeck⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
