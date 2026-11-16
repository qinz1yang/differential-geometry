module

public import DifferentialGeometry.Geometry.Collapse.ClosedStageCut
public import DifferentialGeometry.Geometry.Fibration.EdgeRimFibre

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

theorem cornerT_const_on_fibre (A : SmoothStageBases S) (zero : ZeroDomainExit S)
    (Rw : CutRows (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (x y : Rw.circle.domain) (hx : (x : W.Carrier) ∈ Rw.edge.source)
    (hy : (y : W.Carrier) ∈ Rw.edge.source) (hxy : Rw.circle.proj y = Rw.circle.proj x) :
    Rw.cornerT x = Rw.cornerT y := by
  have hπ0 := gafStageQ_zero_starProjection
    S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas
  have hxp : (x : W.Carrier) ∈ (S.closedStagesAt B hT hεr A zero).A.circle.parent :=
    (S.closedStagesAt B hT hεr A zero).A.circle.restrictParent_le _ x.2
  have hyp : (y : W.Carrier) ∈ (S.closedStagesAt B hT hεr A zero).A.circle.parent :=
    (S.closedStagesAt B hT hεr A zero).A.circle.restrictParent_le _ y.2
  have hqx := (S.closedStagesAt B hT hεr A zero).circle_ident.proj_eq ⟨x, hxp⟩
  have hqy := (S.closedStagesAt B hT hεr A zero).circle_ident.proj_eq ⟨y, hyp⟩
  have hq : S.chain.toStageChainWithPlanes.cutQ 0 (M.ψ.symm y) =
      S.chain.toStageChainWithPlanes.cutQ 0 (M.ψ.symm x) :=
    hqy.symm.trans ((congrArg (fun v : (S.closedStagesAt B hT hεr A zero).cut.circleBaseOpen =>
      (S.closedStagesAt B hT hεr A zero).ιcircle v.1) hxy).trans hqx)
  have hE : S.chain.toChain.E (M.ψ.symm x) = S.chain.toChain.E (M.ψ.symm y) := by
    have h : (gafStageQ S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
        S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero 0).starProjection
          (S.chain.toChain.E (M.ψ.symm y)) =
      (gafStageQ S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
        S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero 0).starProjection
          (S.chain.toChain.E (M.ψ.symm x)) := hq
    rw [hπ0, hπ0] at h
    exact h.symm
  have hTT := (S.chain.toChain.edgeRim_data_eq_of_E_eq hE).2
  have hxe : (x : W.Carrier) ∈ (S.closedStagesAt B hT hεr A zero).A.edge.parent :=
    (S.closedStagesAt B hT hεr A zero).A.edge.restrictParent_le _ hx
  have hye : (y : W.Carrier) ∈ (S.closedStagesAt B hT hεr A zero).A.edge.parent :=
    (S.closedStagesAt B hT hεr A zero).A.edge.restrictParent_le _ hy
  have hhx := (S.closedStagesAt B hT hεr A zero).edge_height ⟨x, hxe⟩
  have hhy := (S.closedStagesAt B hT hεr A zero).edge_height ⟨y, hye⟩
  simp only [CutRows.cornerT, hx, hy, ↓reduceDIte]
  have hHx : (S.closedStagesAt B hT hεr A zero).A.edge.height ⟨x, hxe⟩ =
      (S.closedStagesAt B hT hεr A zero).A.edge.height ⟨y, hye⟩ := by
    rw [hhx, hhy, S.height_eq, S.height_eq]
    exact hTT
  exact sub_left_inj.2 hHx

theorem zero_ratio_fibreConst (zero : ZeroDomainExit S) (i : Fin zero.rows.count)
    {x y : W.Carrier} (hx : x ∈ (zero.rows.near i : Set W.Carrier))
    (hy : y ∈ (zero.rows.near i : Set W.Carrier))
    (hE : S.chain.toChain.E (M.ψ.toEquiv.symm x) = S.chain.toChain.E (M.ψ.toEquiv.symm y)) :
    zero.rows.ratio i x = zero.rows.ratio i y := by
  obtain ⟨σ, hσ⟩ := zero.link
  rw [(hσ i).2.2.2.2.1 x hx, (hσ i).2.2.2.2.1 y hy]
  unfold ClosedChainOrientedRowsSource.zero
  rw [hE]

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
