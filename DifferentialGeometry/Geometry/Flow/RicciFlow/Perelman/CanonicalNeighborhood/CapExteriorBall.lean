module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckCapCompactDomains
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CompactAncientSphericalCover
public import DifferentialGeometry.Topology.Connected.OpenPartition
public import DifferentialGeometry.Topology.Covering.SphericalBall
public import DifferentialGeometry.Topology.Embedding.Factor
public import DifferentialGeometry.Topology.Embedding.LocalSeparation
public import DifferentialGeometry.Topology.ProjectiveSpace.SmoothNonembedding
public import DifferentialGeometry.Topology.SphereSeparation.HalfSpaceClosure
import DifferentialGeometry.Topology.Manifold.SliceEmbedding
import DifferentialGeometry.Topology.Manifold.SphereBoundaryDomain
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

section
set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {eps t : ℝ} {x : M} {U : Set M}

omit [SigmaCompactSpace M] in
theorem LocalCap.outer_boundary_isSmoothEmbedding (cap : LocalCap S D eps x t U) :
    Manifold.IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun z : Sphere 2 => cap.tubeMap (z, 1)) :=
  (fun (_ : T2Space M) =>
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.isSmoothEmbedding_slice
      (I := DifferentialGeometry.Geometry.Neck.SphereModel) (J := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (B := Sphere 2) (M := M)
      cap.tubeMap 1 (fun z => cap.tube_domain ⟨mem_univ z, zero_le_one, le_rfl⟩)) inferInstance

omit [T2Space M] [SigmaCompactSpace M] in
theorem LocalCap.range_outer_boundary_eq (cap : LocalCap S D eps x t U) :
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

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {eps t : ℝ} {x : M} {U : Set M}

omit [SigmaCompactSpace M] in
theorem LocalCap.isConnected_interior_and_compl [PreconnectedSpace M]
    (cap : LocalCap S D eps x t U) : IsConnected (interior U) ∧ IsConnected Uᶜ :=
  DifferentialGeometry.Topology.Manifold.isConnected_interior_and_compl_of_sphere_boundary
    cap.isCompact_carrier.isClosed
    ⟨x, cap.core_inside (interior_subset cap.center_inside)⟩
    (fun z : Sphere 2 => cap.tubeMap (z, 1))
    cap.outer_boundary_isSmoothEmbedding
    cap.range_outer_boundary_eq.symm

omit [SigmaCompactSpace M] in
theorem LocalCap.complementary_region [PreconnectedSpace M] [CompactSpace M]
    (cap : LocalCap S D eps x t U) :
    IsOpen Uᶜ ∧ IsConnected Uᶜ ∧ IsCompact (closure Uᶜ) ∧
      IsConnected (closure Uᶜ) ∧ closure Uᶜ = (interior U)ᶜ ∧
      frontier Uᶜ = frontier U ∧ U ∪ closure Uᶜ = univ ∧ U ∩ closure Uᶜ = frontier U ∧
      range (fun z : Sphere 2 => cap.tubeMap (z, 1)) = frontier Uᶜ ∧
      Manifold.IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun z : Sphere 2 => cap.tubeMap (z, 1)) := by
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

open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Topology.SphereSeparation

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {eps t : ℝ} {x : M} {U : Set M}

theorem LocalCap.interior_closure_compl (cap : LocalCap S D eps x t U) :
    interior (closure Uᶜ) = Uᶜ := by
  obtain ⟨K, hK, _hx⟩ := cap.exists_compactDomain
  rw [closure_compl, interior_compl]
  exact congrArg compl (by simpa only [hK] using K.regular_closed)

theorem LocalCap.frontier_closure_compl (cap : LocalCap S D eps x t U) :
    frontier (closure Uᶜ) = frontier U := by
  have hc : IsClosed U := cap.isCompact_carrier.isClosed
  calc
    frontier (closure Uᶜ) = closure Uᶜ \ Uᶜ := by
      rw [frontier, closure_closure, cap.interior_closure_compl]
    _ = frontier Uᶜ := by rw [frontier, hc.isOpen_compl.interior_eq]
    _ = frontier U := frontier_compl U

theorem LocalCap.nonempty_smoothSideClosure_compl (cap : LocalCap S D eps x t U) :
    Nonempty (SmoothSideClosure Uᶜ (frontier U)) := by
  obtain ⟨K, hK, _hx⟩ := cap.exists_compactDomain
  have hregular : closure (interior U) = U := by
    simpa only [hK] using K.regular_closed
  have hc : IsClosed U := cap.isCompact_carrier.isClosed
  let e : Sphere 2 → M := fun z => cap.tubeMap (z, 1)
  have he : Manifold.IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ e := cap.outer_boundary_isSmoothEmbedding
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

section
set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem LocalCap.exists_exterior_ball_of_compact_ancientKappa_of_projective_slice
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) [CompactSpace F.M]
    {eps t : ℝ} {x : F.M} {U : Set F.M} (cap : LocalCap F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps x t U)
    (rp : DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient → F.M)
    (hrp : Manifold.IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ rp) (hrpU : range rp ⊆ U) :
    ∃ G : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace F.M ∞,
      Metric.closedBall (0 : ThreeSpace) 1 ⊆ G.source ∧
      G '' Metric.ball (0 : ThreeSpace) 1 = Uᶜ ∧
      G '' Metric.closedBall (0 : ThreeSpace) 1 = closure Uᶜ ∧
      G '' Metric.sphere (0 : ThreeSpace) 1 = frontier U := by
  let _ : ConnectedSpace F.M := hF.connected
  obtain ⟨⟨p, hp, honto, hlocal⟩, _hpi⟩ := exists_spherical_cover_of_compact_ancientKappa F hF
  have hxU : x ∈ interior U := cap.core_inside (interior_subset cap.center_inside)
  have hxout : x ∉ range (fun z : Sphere 2 => cap.tubeMap (z, 1)) := by
    rw [cap.range_outer_boundary_eq]
    exact fun h => disjoint_interior_frontier.le_bot ⟨hxU, h⟩
  obtain ⟨G, hG, hGs⟩ := DifferentialGeometry.Topology.exists_ball_chart_of_spherical_cover
    hp honto hlocal (fun z : Sphere 2 => cap.tubeMap (z, 1)) cap.outer_boundary_isSmoothEmbedding hxout
  rw [cap.range_outer_boundary_eq] at hGs
  let B : Set F.M := G '' Metric.ball (0 : ThreeSpace) 1
  have hbs : Metric.ball (0 : ThreeSpace) 1 ⊆ G.source := Metric.ball_subset_closedBall.trans hG
  have hGcont : ContinuousOn G G.source := G.contMDiffOn_toFun.continuousOn
  have hBo : IsOpen B := DifferentialGeometry.image_opens_isOpen G (U := ⟨_, Metric.isOpen_ball⟩) hbs
  have hBc : IsConnected B := ((convex_ball (0 : ThreeSpace) (1 : ℝ)).isConnected
    ⟨0, Metric.mem_ball_self zero_lt_one⟩).image G (hGcont.mono hbs)
  have hKc : IsCompact (G '' Metric.closedBall (0 : ThreeSpace) 1) :=
    (isCompact_closedBall (0 : ThreeSpace) 1).image_of_continuousOn
      (hGcont.mono hG)
  have hBcl : closure B = G '' Metric.closedBall (0 : ThreeSpace) 1 := by
    apply subset_antisymm
    · exact closure_minimal (image_mono Metric.ball_subset_closedBall) hKc.isClosed
    · have hc : ContinuousOn G (closure (Metric.ball (0 : ThreeSpace) 1)) := by
        rw [closure_ball _ one_ne_zero]
        exact hGcont.mono hG
      simpa only [closure_ball _ one_ne_zero] using hc.image_closure
  have hBfr : frontier B = frontier U := by
    rw [frontier, hBcl, hBo.interior_eq, ← hGs]
    apply subset_antisymm
    · rintro y ⟨⟨z, hz, rfl⟩, hnot⟩
      have hznot : z ∉ Metric.ball (0 : ThreeSpace) 1 := fun h => hnot (mem_image_of_mem _ h)
      refine ⟨z, ?_, rfl⟩
      rw [Metric.mem_sphere]
      exact le_antisymm hz (not_lt.mp hznot)
    · rintro y ⟨z, hz, rfl⟩
      have hzc : z ∈ Metric.closedBall (0 : ThreeSpace) 1 := hz.le
      refine ⟨mem_image_of_mem _ hzc, ?_⟩
      rintro ⟨w, hw, heq⟩
      have hwz : w = z := G.toPartialEquiv.injOn (hbs hw) (hG hzc) heq
      subst w
      exact (ne_of_lt hw) hz
  have hc : IsClosed U := cap.isCompact_carrier.isClosed
  have hUi := cap.isConnected_interior_and_compl
  have hreg : closure (interior U) = U := by
    obtain ⟨K, hK, _hx⟩ := cap.exists_compactDomain
    simpa only [hK] using K.regular_closed
  have hfrontUi : frontier (interior U) = frontier U := by
    rw [frontier, hreg, interior_interior, hc.frontier_eq]
  have hBside : B = interior U ∨ B = Uᶜ := by
    obtain ⟨y, hy⟩ := hBc.nonempty
    have hyF : y ∉ frontier U := by
      rw [← hBfr]
      exact fun h => disjoint_interior_frontier.le_bot ⟨hBo.interior_eq.symm ▸ hy, h⟩
    have hycases : y ∈ interior U ∪ Uᶜ := by
      rw [← hc.isOpen_compl.interior_eq, ← compl_frontier_eq_union_interior]
      exact hyF
    rcases hycases with hyU | hyU
    · exact Or.inl (Topology.eq_of_isOpen_isPreconnected_of_frontier_eq hBo isOpen_interior
        hBc.isPreconnected hUi.1.isPreconnected (hBfr.trans hfrontUi.symm) ⟨y, hy, hyU⟩)
    · exact Or.inr (Topology.eq_of_isOpen_isPreconnected_of_frontier_eq hBo hc.isOpen_compl
        hBc.isPreconnected hUi.2.isPreconnected (hBfr.trans (frontier_compl U).symm) ⟨y, hy, hyU⟩)
  have hBext : B = Uᶜ := by
    rcases hBside with hinside | hout
    · have hUimage : U = G '' Metric.closedBall (0 : ThreeSpace) 1 := by
        rw [← hBcl, hinside, hreg]
      apply False.elim
      apply DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.not_range_subset_partialDiffeomorph_target rp hrp G
      apply hrpU.trans
      rw [hUimage]
      rintro y ⟨z, hz, rfl⟩
      exact G.map_source' (hG hz)
    · exact hout
  exact ⟨G, hG, hBext, hBcl.symm.trans (congrArg closure hBext), hGs⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end
