import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainGoodCutOCL
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainLinkValues74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainTransport74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainRowsOfExportsU74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainFdcFacts74

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem closed_rows_at_of_exitsU74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
    (D : ClosedCutChoice74 S B) (O : ClosedExitsOverU74 D) :
    ∃ Rw : FC39RowsV2 W (BoundaryTori.empty W), ClosedRowsLinkAtU74 S B D Rw :=
  closed_rows_of_geometric_exports_atU74 S B O.toExports

theorem closed_rows_at_of_rowsU74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
    (D : ClosedCutChoice74 S B) (Htail : ClosedFdcFacts74 D)
    (Hrows : RemainingActualRowExitsU74 S B D) :
    ∃ Rw : FC39RowsV2 W (BoundaryTori.empty W), ClosedRowsLinkAtU74 S B D Rw := by
  obtain ⟨O⟩ := Hrows.exits Htail
  exact closed_rows_at_of_exitsU74 S B D O

theorem closed_link_values_at_R74LND {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
    (D : ClosedCutChoice74 S B)
    (hcov : S.chain.zeroUnion_ZSP35 ∪ D.slimSet ∪ D.M₂ = univ)
    (hM3 : D.M₃ ⊆ {x | S.chain.toGaf02ChainE.cutQ_R74 0 x ∈ S.chain.toChain.finalBase_BAS 0 ∩
      gaf07CircleRatio_G47 S.F.family.toLocalChartPacketsC14.toLocalChartPackets}) :
    M.ψ '' D.edgeSet = M.ψ '' D.M₂ ∩ (S.stageProjW_R74 1 ⁻¹'
        (S.chain.toChain.finalBase_BAS 1 ∩ edgeRatio_R74 S.F.family.toLocalChartPacketsC14) ∩
        {x | S.edgeHeightW_R74 x ≤ R.edgeLevel_R74}) ∧
      M.ψ '' D.M₃ ⊆ S.stageProjW_R74 0 ⁻¹' (S.chain.toChain.finalBase_BAS 0 ∩
        gaf07CircleRatio_G47 S.F.family.toLocalChartPacketsC14.toLocalChartPackets) ∧
      M.ψ '' S.chain.zeroUnion_ZSP35 ∪ M.ψ '' D.slimSet ∪ M.ψ '' D.M₂ = univ ∧
      ∀ j x, S.stageProjW_R74 j x =
        S.chain.toChain.Θ_BAS j (S.chain.toChain.stageMap_BAS j (M.ψ.symm x)) := by
  refine ⟨D.edgeSet_W_R74, ?_, ?_, S.stageProjW_ident_R74 B⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h := hM3 hx
    rw [mem_preimage, ClosedChainEZRowsSource_RGC.stageProjW_R74, comp_apply,
      M.ψ.symm_apply_apply]
    exact h
  · rw [← image_union, ← image_union, hcov, image_univ]
    exact M.ψ.surjective.range_eq

theorem closed_link_values_goodCut_R74LND {K : ℕ}
    {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (hεr : εr < 1 / 2) :
    M.ψ '' (S.goodCut_OCL B hT hεr).edgeSet = M.ψ '' (S.goodCut_OCL B hT hεr).M₂ ∩
        (S.stageProjW_R74 1 ⁻¹' (S.chain.toChain.finalBase_BAS 1 ∩
          edgeRatio_R74 S.F.family.toLocalChartPacketsC14) ∩
        {x | S.edgeHeightW_R74 x ≤ R.edgeLevel_R74}) ∧
      M.ψ '' (S.goodCut_OCL B hT hεr).M₃ ⊆ S.stageProjW_R74 0 ⁻¹'
        (S.chain.toChain.finalBase_BAS 0 ∩
          gaf07CircleRatio_G47 S.F.family.toLocalChartPacketsC14.toLocalChartPackets) ∧
      M.ψ '' S.chain.zeroUnion_ZSP35 ∪ M.ψ '' (S.goodCut_OCL B hT hεr).slimSet ∪
        M.ψ '' (S.goodCut_OCL B hT hεr).M₂ = univ ∧
      ∀ j x, S.stageProjW_R74 j x =
        S.chain.toChain.Θ_BAS j (S.chain.toChain.stageMap_BAS j (M.ψ.symm x)) := by
  obtain ⟨-, -, hcov, hM3⟩ := S.goodCut_facts_OCL B hT hεr
  exact closed_link_values_at_R74LND S B _ hcov hM3

theorem closed_rows_values_atDR_U74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (hεr : εr < 1 / 2) (Htail : ClosedFdcFacts74 (S.goodCut_OCL B hT hεr))
    (Hrows : RemainingActualRowExitsU74 S B (S.goodCut_OCL B hT hεr)) :
    ∃ Rw : FC39RowsV2 W (BoundaryTori.empty W),
      ClosedRowsLinkAtU74 S B (S.goodCut_OCL B hT hεr) Rw ∧
      (M.ψ '' (S.goodCut_OCL B hT hεr).edgeSet = M.ψ '' (S.goodCut_OCL B hT hεr).M₂ ∩
          (S.stageProjW_R74 1 ⁻¹' (S.chain.toChain.finalBase_BAS 1 ∩
            edgeRatio_R74 S.F.family.toLocalChartPacketsC14) ∩
          {x | S.edgeHeightW_R74 x ≤ R.edgeLevel_R74}) ∧
        M.ψ '' (S.goodCut_OCL B hT hεr).M₃ ⊆ S.stageProjW_R74 0 ⁻¹'
          (S.chain.toChain.finalBase_BAS 0 ∩
            gaf07CircleRatio_G47 S.F.family.toLocalChartPacketsC14.toLocalChartPackets) ∧
        M.ψ '' S.chain.zeroUnion_ZSP35 ∪ M.ψ '' (S.goodCut_OCL B hT hεr).slimSet ∪
          M.ψ '' (S.goodCut_OCL B hT hεr).M₂ = univ ∧
        ∀ j x, S.stageProjW_R74 j x =
          S.chain.toChain.Θ_BAS j (S.chain.toChain.stageMap_BAS j (M.ψ.symm x))) ∧
      (M.ψ '' (S.goodCut_OCL B hT hεr).M₃ = M.ψ '' (S.goodCut_OCL B hT hεr).M₂ \
          relInt (M.ψ '' (S.goodCut_OCL B hT hεr).M₂)
            (M.ψ '' (S.goodCut_OCL B hT hεr).edgeSet) ∧
        M.ψ '' frontier (S.goodCut_OCL B hT hεr).slimSet =
          frontier (M.ψ '' (S.goodCut_OCL B hT hεr).slimSet) ∧
        (∀ j (T' : Set (BlockSpace (fun _ : CGPTag
            S.F.family.toLocalChartPacketsC14.toLocalChartFamily
            S.F.family.toLocalChartPacketsC14.zero => EuclideanSpace ℝ (Fin 2)))),
          (S.chain.toGaf02ChainE.cutQ_R74 j ∘ M.ψ.symm) ⁻¹' T' =
            M.ψ '' (S.chain.toGaf02ChainE.cutQ_R74 j ⁻¹' T')) ∧
        M.ψ '' (S.goodCut_OCL B hT hεr).edgeSource =
          (S.chain.toGaf02ChainE.cutQ_R74 1 ∘ M.ψ.symm) ⁻¹'
            (S.goodCut_OCL B hT hεr).edgeBaseOpen ∧
        M.ψ '' (S.goodCut_OCL B hT hεr).circleSource =
          (S.chain.toGaf02ChainE.cutQ_R74 0 ∘ M.ψ.symm) ⁻¹'
            (S.goodCut_OCL B hT hεr).circleBaseOpen) ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) := by
  obtain ⟨Rw, L⟩ := closed_rows_at_of_rowsU74 S B _ Htail Hrows
  exact ⟨Rw, L, closed_link_values_goodCut_R74LND S B hT hεr,
    (S.goodCut_OCL B hT hεr).transport_R74, exists_strongCertificate_of_rows_GFIN Rw⟩

theorem closed_rows_atDR_of_numerics_U74 {K : ℕ}
    {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
    (N : ClosedRowsNumericsAt74 S) (Htail : ClosedFdcMemberFacts74 S B)
    (Hrows : RemainingActualRowExitsU74 S B (S.goodCut_OCL B N.strategy_below N.eps_lt)) :
    ∃ Rw : FC39RowsV2 W (BoundaryTori.empty W),
      ClosedRowsLinkAtU74 S B (S.goodCut_OCL B N.strategy_below N.eps_lt) Rw ∧
      Nonempty (StrongCertificate W (BoundaryTori.empty W)) := by
  obtain ⟨Rw, L⟩ := closed_rows_at_of_rowsU74 S B
    (S.goodCut_OCL B N.strategy_below N.eps_lt) (Htail.facts _) Hrows
  exact ⟨Rw, L, exists_strongCertificate_of_rows_GFIN Rw⟩

theorem register_yields_closed_rows_atDR_of_rows_U74 (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedThresholdsV4 (earlyDataSharedV4 K),
      ∀ R : ClosedRegisterV4 (earlyDataSharedV4 K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∃ n : ℕ, ∀ m, n ≤ m → ∃ M : ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : ClosedChainEZRowsSource_RGC K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ N : ClosedRowsNumericsAt74 S, ∀ B : ClosedBases74 S,
              RemainingActualRowExitsU74 S B (S.goodCut_OCL B N.strategy_below N.eps_lt) →
                ∃ Rw : FC39RowsV2 (Wseq m) (BoundaryTori.empty (Wseq m)),
                  ClosedRowsLinkAtU74 S B (S.goodCut_OCL B N.strategy_below N.eps_lt) Rw ∧
                  Nonempty (StrongCertificate (Wseq m) (BoundaryTori.empty (Wseq m))) := by
  refine (register_yields_fdcFacts_RNUM K hK A hA Wseq gseq hf hg).elim fun T hT => ?_
  refine ⟨T, fun R => ?_⟩
  refine (hT.2.2.2 R).elim fun εr hεr => ?_
  refine hεr.elim fun δ hδ => ?_
  refine hδ.elim fun Λz hΛz => ?_
  refine ⟨εr, δ, Λz, hΛz.1, hΛz.2.1, ?_⟩
  refine hΛz.2.2.elim fun n hn => ?_
  refine ⟨n, fun m hm => ?_⟩
  refine (hn m hm).elim fun M hM => ?_
  refine ⟨M, hM.1, fun x₀ => ?_⟩
  refine (hM.2 x₀).elim fun S hS => ?_
  refine hS.2.1.elim fun N => ?_
  exact ⟨S, hS.1, N, fun B Hrows =>
    closed_rows_atDR_of_numerics_U74 S B N (hS.2.2 B) Hrows⟩

end DifferentialGeometry.Geometry.Collapse
