module

public import DifferentialGeometry.Geometry.Collapse.ClosedStageExports

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz)

theorem frontier_zeroUnion_eq (hεr : εr < 1 / 2) :
    frontier S.chain.zeroUnion = ⋃ k : S.ZeroCentreIndex, frontier (S.zeroDomain k) := by
  have hcl : ∀ k : S.ZeroCentreIndex, IsClosed (S.zeroDomain k) := fun k =>
    (S.chain.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).1.isClosed
  exact (frontier_iUnion_of_finite_disjoint_isClosed (fun k : S.ZeroCentreIndex => S.zeroDomain k) hcl
    (fun k k' hkk => S.chain.toStageChainWithPlanes.disjoint hεr hkk)).2

theorem exists_zeroFace_of_frontier (hεr : εr < 1 / 2) (zero : ZeroDomainExit S)
    {x : M.X}
    (hx : x ∈ frontier S.chain.zeroUnion) :
    ∃ (i : Fin zero.rows.count) (Fm : ModelBoundaryFace (zero.rows.piece i)),
      M.ψ x ∈ (zero.rows.piece i).map '' Fm.1 := by
  obtain ⟨σ, hσ⟩ := zero.link
  rw [S.frontier_zeroUnion_eq hεr] at hx
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  have hbd : pieceBoundary (zero.rows.piece (σ.symm k)) = M.ψ '' frontier (S.zeroDomain k) := by
    have h := (hσ (σ.symm k)).2.1
    rw [σ.apply_symm_apply] at h
    exact h
  have hxb : M.ψ x ∈ pieceBoundary (zero.rows.piece (σ.symm k)) := by
    rw [hbd]
    exact ⟨x, hk, rfl⟩
  obtain ⟨p, hp, hpx⟩ := hxb
  exact ⟨σ.symm k, Component.of hp, p, mem_connectedComponentIn hp, hpx⟩

theorem frontier_of_zeroFace (hεr : εr < 1 / 2) (zero : ZeroDomainExit S)
    (i : Fin zero.rows.count) (Fm : ModelBoundaryFace (zero.rows.piece i)) {x : M.X}
    (hx : M.ψ x ∈ (zero.rows.piece i).map '' Fm.1) :
    x ∈ frontier S.chain.zeroUnion := by
  obtain ⟨σ, hσ⟩ := zero.link
  rw [S.frontier_zeroUnion_eq hεr]
  obtain ⟨p, hp, hpx⟩ := hx
  have hpb : (zero.rows.piece i).map p ∈ pieceBoundary (zero.rows.piece i) :=
    ⟨p, Fm.subset hp, rfl⟩
  rw [(hσ i).2.1] at hpb
  obtain ⟨y, hy, hyp⟩ := hpb
  rw [hpx] at hyp
  rw [← M.ψ.injective hyp]
  exact mem_iUnion.2 ⟨σ i, hy⟩

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
