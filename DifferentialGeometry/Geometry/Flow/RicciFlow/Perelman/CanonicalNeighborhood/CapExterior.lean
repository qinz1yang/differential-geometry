module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckCapCompactDomains
public import DifferentialGeometry.Topology.Connected.OpenPartition
public import DifferentialGeometry.Topology.Embedding.Factor
public import DifferentialGeometry.Topology.Embedding.LocalSeparation
public import DifferentialGeometry.Topology.SphereSeparation.HalfSpaceClosure
import DifferentialGeometry.Topology.Manifold.SliceEmbedding
import DifferentialGeometry.Topology.Manifold.SphereBoundaryDomain
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

section
set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D}
  {eps t : ℝ} {x : M} {U : Set M}

omit [SigmaCompactSpace M] in
theorem LocalCap.outer_boundary_isSmoothEmbedding (cap : LocalCap S eps x t U) :
    Manifold.IsSmoothEmbedding SphereModel Topology.Manifold.ThreeSpaceModel ∞ (fun z : Sphere 2 => cap.tubeMap (z, 1)) :=
  (fun (_ : T2Space M) =>
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.isSmoothEmbedding_slice
      (I := SphereModel) (J := Topology.Manifold.ThreeSpaceModel) (B := Sphere 2) (M := M)
      cap.tubeMap 1 (fun z => cap.tube_domain ⟨mem_univ z, zero_le_one, le_rfl⟩)) inferInstance

omit [T2Space M] [SigmaCompactSpace M] in
theorem LocalCap.range_outer_boundary_eq (cap : LocalCap S eps x t U) :
    range (fun z : Sphere 2 => cap.tubeMap (z, 1)) = frontier U := by
  rw [← cap.outer_boundary]
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(z, 1), ⟨mem_univ _, rfl⟩, rfl⟩
  · rintro ⟨⟨z, s⟩, hs, rfl⟩
    have hs1 : s = 1 := hs.2
    rw [hs1]
    exact mem_range_self z

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section
set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D}
  {eps t : ℝ} {x : M} {U : Set M}

omit [SigmaCompactSpace M] in
theorem LocalCap.isConnected_interior_and_compl [PreconnectedSpace M]
    (cap : LocalCap S eps x t U) : IsConnected (interior U) ∧ IsConnected Uᶜ :=
  DifferentialGeometry.Topology.Manifold.isConnected_interior_and_compl_of_sphere_boundary
    cap.isCompact_carrier.isClosed
    ⟨x, cap.core_inside (interior_subset cap.center_inside)⟩
    (fun z : Sphere 2 => cap.tubeMap (z, 1))
    cap.outer_boundary_isSmoothEmbedding
    cap.range_outer_boundary_eq.symm

omit [SigmaCompactSpace M] in
theorem LocalCap.complementary_region [PreconnectedSpace M] [CompactSpace M]
    (cap : LocalCap S eps x t U) :
    IsOpen Uᶜ ∧ IsConnected Uᶜ ∧ IsCompact (closure Uᶜ) ∧
      IsConnected (closure Uᶜ) ∧ closure Uᶜ = (interior U)ᶜ ∧
      frontier Uᶜ = frontier U ∧ U ∪ closure Uᶜ = univ ∧ U ∩ closure Uᶜ = frontier U ∧
      range (fun z : Sphere 2 => cap.tubeMap (z, 1)) = frontier Uᶜ ∧
      Manifold.IsSmoothEmbedding SphereModel Topology.Manifold.ThreeSpaceModel ∞ (fun z : Sphere 2 => cap.tubeMap (z, 1)) := by
  have hc : IsClosed U := cap.isCompact_carrier.isClosed
  have hext := cap.isConnected_interior_and_compl.2
  refine ⟨hc.isOpen_compl, hext, isClosed_closure.isCompact, hext.closure,
    closure_compl, frontier_compl U, ?_, ?_, ?_, cap.outer_boundary_isSmoothEmbedding⟩
  · rw [closure_compl]
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ U
    · exact Or.inl hy
    · exact Or.inr fun h => hy (interior_subset h)
  · rw [closure_compl, hc.frontier_eq]
    rfl
  · rw [frontier_compl]
    exact cap.range_outer_boundary_eq

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section
set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.SphereSeparation

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D}
  {eps t : ℝ} {x : M} {U : Set M}

theorem LocalCap.interior_closure_compl (cap : LocalCap S eps x t U) :
    interior (closure Uᶜ) = Uᶜ := by
  obtain ⟨K, hK, _hx⟩ := cap.exists_compactDomain
  rw [closure_compl, interior_compl]
  exact congrArg compl (by simpa only [hK] using K.regular_closed)

theorem LocalCap.frontier_closure_compl (cap : LocalCap S eps x t U) :
    frontier (closure Uᶜ) = frontier U := by
  have hc : IsClosed U := cap.isCompact_carrier.isClosed
  calc
    frontier (closure Uᶜ) = closure Uᶜ \ Uᶜ := by
      rw [frontier, closure_closure, cap.interior_closure_compl]
    _ = frontier Uᶜ := by rw [frontier, hc.isOpen_compl.interior_eq]
    _ = frontier U := frontier_compl U

theorem LocalCap.nonempty_smoothSideClosure_compl (cap : LocalCap S eps x t U) :
    Nonempty (SmoothSideClosure Uᶜ (frontier U)) := by
  obtain ⟨K, hK, _hx⟩ := cap.exists_compactDomain
  have hregular : closure (interior U) = U := by
    simpa only [hK] using K.regular_closed
  have hc : IsClosed U := cap.isCompact_carrier.isClosed
  let e : Sphere 2 → M := fun z => cap.tubeMap (z, 1)
  have he : Manifold.IsSmoothEmbedding SphereModel Topology.Manifold.ThreeSpaceModel ∞ e := cap.outer_boundary_isSmoothEmbedding
  have hrange : range e = frontier U := cap.range_outer_boundary_eq
  have hBclosure : closure Uᶜ = Uᶜ ∪ range e := by
    rw [hrange, ← frontier_compl U]
    exact closure_eq_self_union_frontier _
  have hCclosure : closure (interior U) = interior U ∪ range e := by
    rw [hregular, hrange, ← closure_eq_interior_union_frontier, hc.closure_eq]
  have hnormal (z : Sphere 2) : Nonempty (EmbeddedSphereSideNormalChart e Uᶜ z) := by
    apply exists_embeddedSphereSideNormalChart_of_isOpen_side he hc.isOpen_compl isOpen_interior
      ?_ ?_ ?_ hBclosure hCclosure z
    · rw [hrange]
      exact compl_subset_compl.mpr (hc.frontier_subset)
    · exact (disjoint_compl_right.mono_left interior_subset).symm
    · rw [hrange, compl_frontier_eq_union_interior, hc.isOpen_compl.interior_eq, union_comm]
  have hresult : Nonempty (SmoothSideClosure Uᶜ (range e)) :=
    ⟨smoothSideClosure hc.isOpen_compl hBclosure hnormal⟩
  rwa [hrange] at hresult

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end
