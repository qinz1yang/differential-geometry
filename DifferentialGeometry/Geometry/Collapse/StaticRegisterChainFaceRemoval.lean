module

public import DifferentialGeometry.Geometry.Collapse.ClosedCutCover
public import DifferentialGeometry.Geometry.Collapse.EdgeCutSublevel
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2)

theorem zeroFrontier_slim_relInt (k : S.ZeroCentreIndex) :
    frontier (S.zeroDomain k) ∩ (S.goodCut B hT hεr).slimSet ⊆
      Topology.relInterior S.chain.toStageChainWithPlanes.outsideZeroUnionInterior (S.goodCut B hT hεr).slimSet := by
  obtain ⟨hD, hKs, hKF, -⟩ := S.chain.slimDomains_spec hεr
  have hDreg := S.goodCut_D₃_reg B hT hεr
  obtain ⟨hSD, -, -, -, -, hcollar, -, -, -⟩ := S.chain.slim_piece_facts hεr
    (S.chain.slimK₃ hεr) (S.chain.slimD₃ hεr) hD hKs hKF hDreg
  have hcl : ∀ k : S.ZeroCentreIndex, IsClosed (S.zeroDomain k) := fun k =>
    (S.chain.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).1.isClosed
  obtain ⟨hfrk, hfru⟩ := DifferentialGeometry.Topology.frontier_iUnion_of_finite_disjoint_isClosed
    (fun k : S.ZeroCentreIndex => S.zeroDomain k) hcl
    (fun k k' hkk => S.chain.toStageChainWithPlanes.disjoint hεr hkk)
  obtain ⟨-, hfr2⟩ := S.chain.slim_zero_domain hεr
  rintro z ⟨hzf, hzs⟩
  have hzU : z ∈ frontier S.chain.zeroUnion := by
    have : z ∈ ⋃ k, frontier (S.zeroDomain k) := mem_iUnion.2 ⟨k, hzf⟩
    exact hfru ▸ this
  have hzp : z ∈ S.chain.slimPiece (S.chain.slimK₃ hεr).carrier := by
    rw [hSD]
    exact hzs
  have key := hcollar ⟨hzp, hfr2 hzU⟩
  have hs : (S.goodCut B hT hεr).slimSet =
      S.chain.slimPiece (S.chain.slimK₃ hεr).carrier := hSD.symm
  rw [hs]
  exact key

theorem zero_piece_boundary_slim_relInt (A : SmoothStageBases S) (zero : ZeroDomainExit S)
    (i : Fin (S.closedStagesAt B hT hεr A zero).A.zero.count) :
    pieceBoundary ((S.closedStagesAt B hT hεr A zero).A.zero.piece i) ∩
        (S.closedStagesAt B hT hεr A zero).cut.slimSet ⊆
      Topology.relInterior (zeroCuspComplement (S.closedStagesAt B hT hεr A zero).A.zero
        (S.closedStagesAt B hT hεr A zero).A.cusp)
        (S.closedStagesAt B hT hεr A zero).cut.slimSet := by
  obtain ⟨σ, hσ⟩ := zero.link
  rintro x ⟨hxb, hxs⟩
  have hb : pieceBoundary (zero.rows.piece i) = M.ψ '' frontier (S.zeroDomain (σ i)) := (hσ i).2.1
  rw [cut_slimSet_eq_image] at hxs
  change x ∈ pieceBoundary (zero.rows.piece i) at hxb
  rw [hb] at hxb
  obtain ⟨z, hz, rfl⟩ := hxb
  obtain ⟨z', hz's, hzz'⟩ := hxs
  have hzs : z ∈ (S.goodCut B hT hεr).slimSet := by
    rw [← M.ψ.injective hzz']
    exact hz's
  have hrel := S.zeroFrontier_slim_relInt B hT hεr (σ i) ⟨hz, hzs⟩
  change M.ψ z ∈ Topology.relInterior (zeroCuspComplement zero.rows M.cusp)
    (S.closedStagesAt B hT hεr A zero).cut.slimSet
  rw [S.zero_cusp_interior_complement_eq_image zero, S.cut_slimSet_eq_image B hT hεr A zero, DifferentialGeometry.Topology.relInterior_image_diffeomorph M.ψ]
  exact ⟨z, hrel, rfl⟩

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
