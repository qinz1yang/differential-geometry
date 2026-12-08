module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGoodCut
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsOfExports
public import DifferentialGeometry.Geometry.Collapse.ClosedCutTransport
public import DifferentialGeometry.Topology.RelativeInterior

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem closed_rows_at_of_exits {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (D : ClosedCutChoice S) (O : ClosedExitsOver D) :
    ∃ Rw : Rows W (BoundaryTori.empty W), ClosedRowsLinkAt S D Rw :=
  exists_rows_link_of_geometricExports S O.toExports

theorem closed_rows_at_of_rows {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (D : ClosedCutChoice S) (Htail : ClosedCutDecompositionFacts D)
    (Hrows : RemainingRowExits S D) :
    ∃ Rw : Rows W (BoundaryTori.empty W), ClosedRowsLinkAt S D Rw := by
  obtain ⟨O⟩ := Hrows.exits Htail
  exact closed_rows_at_of_exits S D O

theorem closed_link_values_at_cut {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (D : ClosedCutChoice S)
    (hcov : S.chain.zeroUnion ∪ D.slimSet ∪ D.M₂ = univ)
    (hM3 : D.M₃ ⊆ {x | S.chain.toStageChainWithPlanes.cutQ 0 x ∈ S.chain.toChain.finalBase 0 ∩
      circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas}) :
    M.ψ '' D.edgeSet = M.ψ '' D.M₂ ∩ (S.stageProjW 1 ⁻¹'
        (S.chain.toChain.finalBase 1 ∩ edgeRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections) ∩
        {x | S.edgeHeightW x ≤ R.edgeLevel}) ∧
      M.ψ '' D.M₃ ⊆ S.stageProjW 0 ⁻¹' (S.chain.toChain.finalBase 0 ∩
        circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas) ∧
      M.ψ '' S.chain.zeroUnion ∪ M.ψ '' D.slimSet ∪ M.ψ '' D.M₂ = univ ∧
      ∀ j x, S.stageProjW j x =
        S.chain.toChain.laterTransport j (S.chain.toChain.stageMap j (M.ψ.symm x)) := by
  refine ⟨D.edgeSet_W, ?_, ?_, S.stageProjW_ident B⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h := hM3 hx
    rw [mem_preimage, ClosedChainOrientedRowsSource.stageProjW, comp_apply,
      M.ψ.symm_apply_apply]
    exact h
  · rw [← image_union, ← image_union, hcov, image_univ]
    exact M.ψ.surjective.range_eq

theorem closed_link_values_goodCut {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hεr : εr < 1 / 2) :
    M.ψ '' (S.goodCut hT hεr).edgeSet = M.ψ '' (S.goodCut hT hεr).M₂ ∩
        (S.stageProjW 1 ⁻¹' (S.chain.toChain.finalBase 1 ∩
          edgeRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections) ∩
        {x | S.edgeHeightW x ≤ R.edgeLevel}) ∧
      M.ψ '' (S.goodCut hT hεr).M₃ ⊆ S.stageProjW 0 ⁻¹'
        (S.chain.toChain.finalBase 0 ∩
          circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas) ∧
      M.ψ '' S.chain.zeroUnion ∪ M.ψ '' (S.goodCut hT hεr).slimSet ∪
        M.ψ '' (S.goodCut hT hεr).M₂ = univ ∧
      ∀ j x, S.stageProjW j x =
        S.chain.toChain.laterTransport j (S.chain.toChain.stageMap j (M.ψ.symm x)) := by
  obtain ⟨-, -, hcov, hM3⟩ := S.goodCut_facts hT hεr
  exact closed_link_values_at_cut S B _ hcov hM3

theorem exists_rows_link_of_numerics {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (N : ClosedRowsNumerics R εr) (Htail : ClosedCutDecompositionFactsForAllChoices S)
    (Hrows : RemainingRowExits S (S.goodCut N.strategy_below N.eps_lt)) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S (S.goodCut N.strategy_below N.eps_lt) Rw ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) := by
  obtain ⟨Rw, L⟩ := closed_rows_at_of_rows S
    (S.goodCut N.strategy_below N.eps_lt) (Htail.facts _) Hrows
  exact ⟨Rw, L, exists_strongCertificate_of_rows Rw⟩

end DifferentialGeometry.Geometry.Collapse
