module

public import DifferentialGeometry.Topology.InvarianceOfDomainManifold
public import DifferentialGeometry.Topology.Manifold.HalfLine
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepFun
public import DifferentialGeometry.Topology.Manifold.Boundary.Collar
public import DifferentialGeometry.Topology.Manifold.CollarStretch
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation

variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)

theorem collar_interior (k : Fin T.count) {q : Topology.Torus × EuclideanHalfSpace 1}
    (hq : q.2.val 0 < 1) (h0 : 0 < q.2.val 0) :
    T.core.model.IsInteriorPoint ((T.boundary.collar k) q) := by
  have hs : q ∈ (T.boundary.collar k).source := by rw [T.boundary.source_eq]; exact hq
  have hloc := PartialDiffeomorph.isLocalDiffeomorphAt halfCollarModel T.core.model ∞
    (T.boundary.collar k) hs
  exact (hloc.isInteriorPoint_iff (by simp)).mp ((isInteriorPoint_halfCollar_iff q).mpr h0)

theorem inclusion_collar_not_mem_range (k i : Fin T.count) {u : EuclideanHalfSpace 1}
    (hu1 : u.val 0 < 1) (hu0 : 0 < u.val 0) (x : Topology.Torus) :
    T.inclusion (T.boundary.collar k (x, u)) ∉ range (T.cuspMap i) := by
  rintro ⟨q, hq⟩
  have hmem : T.inclusion (T.boundary.collar k (x, u)) ∈
      range T.inclusion ∩ range (T.cuspMap i) := ⟨⟨_, rfl⟩, ⟨q, hq⟩⟩
  rw [T.intersection i] at hmem
  obtain ⟨x₀, hx₀⟩ := hmem
  have hx₀' : T.cuspMap i (x₀, halfZero) = T.inclusion (T.boundary.collar k (x, u)) := hx₀
  rw [T.cusp_zero] at hx₀'
  have hc : T.boundary.collar k (x, u) = T.boundary.torusMap i x₀ :=
    T.embedding.isEmbedding.injective hx₀'.symm
  have hbd : T.core.model.IsBoundaryPoint (T.boundary.collar k (x, u)) := by
    rw [hc]; exact T.boundary.boundary_zero i x₀
  exact Set.disjoint_left.mp (T.core.model.disjoint_interior_boundary (M := T.core.Carrier))
    (collar_interior T k hu1 hu0) hbd

end DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation
