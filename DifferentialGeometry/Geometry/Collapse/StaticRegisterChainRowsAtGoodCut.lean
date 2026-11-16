module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGoodCut
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsOfExports
public import DifferentialGeometry.Geometry.Collapse.ClosedCutTransport
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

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
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (D : ClosedCutChoice S B) (O : ClosedExitsOver D) :
    ∃ Rw : Rows W (BoundaryTori.empty W), ClosedRowsLinkAt S B D Rw :=
  exists_rows_link_of_geometricExports S B O.toExports

theorem closed_rows_at_of_rows {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (D : ClosedCutChoice S B) (Htail : ClosedCutDecompositionFacts D)
    (Hrows : RemainingRowExits S B D) :
    ∃ Rw : Rows W (BoundaryTori.empty W), ClosedRowsLinkAt S B D Rw := by
  obtain ⟨O⟩ := Hrows.exits Htail
  exact closed_rows_at_of_exits S B D O

theorem closed_link_values_at_cut {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (D : ClosedCutChoice S B)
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
    M.ψ '' (S.goodCut B hT hεr).edgeSet = M.ψ '' (S.goodCut B hT hεr).M₂ ∩
        (S.stageProjW 1 ⁻¹' (S.chain.toChain.finalBase 1 ∩
          edgeRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections) ∩
        {x | S.edgeHeightW x ≤ R.edgeLevel}) ∧
      M.ψ '' (S.goodCut B hT hεr).M₃ ⊆ S.stageProjW 0 ⁻¹'
        (S.chain.toChain.finalBase 0 ∩
          circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas) ∧
      M.ψ '' S.chain.zeroUnion ∪ M.ψ '' (S.goodCut B hT hεr).slimSet ∪
        M.ψ '' (S.goodCut B hT hεr).M₂ = univ ∧
      ∀ j x, S.stageProjW j x =
        S.chain.toChain.laterTransport j (S.chain.toChain.stageMap j (M.ψ.symm x)) := by
  obtain ⟨-, -, hcov, hM3⟩ := S.goodCut_facts B hT hεr
  exact closed_link_values_at_cut S B _ hcov hM3

theorem exists_rows_link_with_values {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hεr : εr < 1 / 2) (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))
    (Hrows : RemainingRowExits S B (S.goodCut B hT hεr)) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B hT hεr) Rw ∧
      (M.ψ '' (S.goodCut B hT hεr).edgeSet = M.ψ '' (S.goodCut B hT hεr).M₂ ∩
          (S.stageProjW 1 ⁻¹' (S.chain.toChain.finalBase 1 ∩
            edgeRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections) ∩
          {x | S.edgeHeightW x ≤ R.edgeLevel}) ∧
        M.ψ '' (S.goodCut B hT hεr).M₃ ⊆ S.stageProjW 0 ⁻¹'
          (S.chain.toChain.finalBase 0 ∩
            circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas) ∧
        M.ψ '' S.chain.zeroUnion ∪ M.ψ '' (S.goodCut B hT hεr).slimSet ∪
          M.ψ '' (S.goodCut B hT hεr).M₂ = univ ∧
        ∀ j x, S.stageProjW j x =
          S.chain.toChain.laterTransport j (S.chain.toChain.stageMap j (M.ψ.symm x))) ∧
      (M.ψ '' (S.goodCut B hT hεr).M₃ = M.ψ '' (S.goodCut B hT hεr).M₂ \
          Topology.relInterior (M.ψ '' (S.goodCut B hT hεr).M₂)
            (M.ψ '' (S.goodCut B hT hεr).edgeSet) ∧
        M.ψ '' frontier (S.goodCut B hT hεr).slimSet =
          frontier (M.ψ '' (S.goodCut B hT hεr).slimSet) ∧
        (∀ j (T' : Set (BlockSpace (fun _ : GlobalBlockIndex
            S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
            S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero => EuclideanSpace ℝ (Fin 2)))),
          (S.chain.toStageChainWithPlanes.cutQ j ∘ M.ψ.symm) ⁻¹' T' =
            M.ψ '' (S.chain.toStageChainWithPlanes.cutQ j ⁻¹' T')) ∧
        M.ψ '' (S.goodCut B hT hεr).edgeSource =
          (S.chain.toStageChainWithPlanes.cutQ 1 ∘ M.ψ.symm) ⁻¹'
            (S.goodCut B hT hεr).edgeBaseOpen ∧
        M.ψ '' (S.goodCut B hT hεr).circleSource =
          (S.chain.toStageChainWithPlanes.cutQ 0 ∘ M.ψ.symm) ⁻¹'
            (S.goodCut B hT hεr).circleBaseOpen) ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) := by
  obtain ⟨Rw, L⟩ := closed_rows_at_of_rows S B _ Htail Hrows
  exact ⟨Rw, L, closed_link_values_goodCut S B hT hεr,
    (S.goodCut B hT hεr).transport, exists_strongCertificate_of_rows Rw⟩

theorem exists_rows_link_of_numerics {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)}
    {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (N : ClosedRowsNumerics S) (Htail : ClosedCutDecompositionFactsForAllChoices S B)
    (Hrows : RemainingRowExits S B (S.goodCut B N.strategy_below N.eps_lt)) :
    ∃ Rw : Rows W (BoundaryTori.empty W),
      ClosedRowsLinkAt S B (S.goodCut B N.strategy_below N.eps_lt) Rw ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) := by
  obtain ⟨Rw, L⟩ := closed_rows_at_of_rows S B
    (S.goodCut B N.strategy_below N.eps_lt) (Htail.facts _) Hrows
  exact ⟨Rw, L, exists_strongCertificate_of_rows Rw⟩

end DifferentialGeometry.Geometry.Collapse
