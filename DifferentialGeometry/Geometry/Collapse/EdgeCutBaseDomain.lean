module

public import DifferentialGeometry.Geometry.Collapse.EdgeCutFacts
public import DifferentialGeometry.Geometry.Collapse.EdgeCutSublevel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

theorem cbaseDomain_congr {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Y] {V V' : TopologicalSpace.Opens Y} (hV : V = V')
    {C : Set V} {C' : Set V'}
    (hC : ∀ y (hy : y ∈ V), (⟨y, hy⟩ : V) ∈ C ↔ (⟨y, hV ▸ hy⟩ : V') ∈ C')
    (H : ∀ c ∈ frontier C', ∃ U : TopologicalSpace.Opens V', c ∈ U ∧
      ∃ φ : V' → ℝ, ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U ∧ φ c = 0 ∧
        mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧ C' ∩ U = {c' | c' ∈ U ∧ 0 ≤ φ c'}) :
    ∀ c ∈ frontier C, ∃ U : TopologicalSpace.Opens V, c ∈ U ∧
      ∃ φ : V → ℝ, ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U ∧ φ c = 0 ∧
        mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧ C ∩ U = {c' | c' ∈ U ∧ 0 ≤ φ c'} := by
  subst hV
  have hCC : C = C' := by
    ext ⟨y, hy⟩
    exact hC y hy
  subst hCC
  exact H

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

theorem goodCut_edgeSet :
    S.chain.toStageChainWithPlanes.outsideSlimPieceInterior (S.goodCut B hT hεr).K₃.carrier ∩
        Subtype.val '' {x : S.chain.toStageChainWithPlanes.edgeSource |
          S.chain.toStageChainWithPlanes.edgeHeight x ≤ 4 * R.later.excl.Δ} =
      (S.goodCut B hT hεr).edgeSet := by
  have hreg := S.chain.toStageChainWithPlanes.edgeRegion_eq_sublevel
  ext x
  constructor
  · rintro ⟨hM, ⟨y, hy, rfl⟩⟩
    refine ⟨hM, ?_⟩
    rw [hreg]
    exact ⟨S.chain.toStageChainWithPlanes.edgeSource_mem y.2, hy⟩
  · intro hx
    have hx2 := hx.2
    rw [hreg] at hx2
    have hh : S.toE.toRowsSource.height x ≤ R.edgeLevel := by
      rw [S.height_eq]
      exact hx2.2
    have hU := S.goodCut_edge_local B hT hεr
      ((S.goodCut B hT hεr).edgeBaseOpen_sub ⟨x, hx, rfl⟩) hh
    exact ⟨hx.1, ⟨x, ⟨hU, hx2.1.2⟩⟩, hx2.2, rfl⟩

theorem goodCut_hcpt (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr)) :
    IsCompact (S.chain.toStageChainWithPlanes.outsideSlimPieceInterior (S.goodCut B hT hεr).K₃.carrier ∩
      Subtype.val '' {x : S.chain.toStageChainWithPlanes.edgeSource |
        S.chain.toStageChainWithPlanes.edgeHeight x ≤ 4 * R.later.excl.Δ}) := by
  rw [S.goodCut_edgeSet B hT hεr]
  exact Htail.edge_compact

variable (A : SmoothStageBases S) (zero : ZeroDomainExit S)

theorem cut_C₂ {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {B : ClosedStageBases S}
    {hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K))}
    {hεr : εr < 1 / 2} {y : ↥(S.chain.toChain.finalBase 1)}
    (hy : y ∈ S.chain.toStageChainWithPlanes.edgeBaseOpens) :
    (y : S.blockSpace) ∈ (S.goodCut B hT hεr).C₂ ↔
      (⟨y, hy⟩ : S.chain.toStageChainWithPlanes.edgeBaseOpens) ∈ S.chain.toStageChainWithPlanes.edgeProj ''
        {x : S.chain.toStageChainWithPlanes.edgeSource |
          (x : M.X) ∈ S.chain.toStageChainWithPlanes.outsideSlimPieceInterior (S.goodCut B hT hεr).K₃.carrier ∧
            S.chain.toStageChainWithPlanes.edgeHeight x ≤ 4 * R.later.excl.Δ} := by
  constructor
  · rintro ⟨x', hx', hq⟩
    have hx'' : x' ∈ (S.goodCut B hT hεr).edgeSet := hx'
    rw [← S.goodCut_edgeSet B hT hεr] at hx''
    obtain ⟨hM, ⟨z, hz, rfl⟩⟩ := hx''
    exact ⟨z, ⟨hM, hz⟩, Subtype.ext (Subtype.ext hq)⟩
  · rintro ⟨z, ⟨hM, hz⟩, hzy⟩
    have hz' : (z : M.X) ∈ (S.goodCut B hT hεr).edgeSet := by
      rw [← S.goodCut_edgeSet B hT hεr]
      exact ⟨hM, ⟨z, hz, rfl⟩⟩
    refine ⟨z, hz', ?_⟩
    have h1 := congrArg (fun c : S.chain.toStageChainWithPlanes.edgeBaseOpens =>
      ((c : ↥(S.chain.toChain.finalBase 1)) : S.blockSpace)) hzy
    exact h1

theorem edge_cbase_domain (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr)) :
    ∀ c ∈ frontier (Subtype.val ⁻¹' (S.closedStagesAt B hT hεr A zero).cut.C₂ :
        Set (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen),
      ∃ U : TopologicalSpace.Opens (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen, c ∈ U ∧
        ∃ φ : (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen → ℝ,
          ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U ∧ φ c = 0 ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c ≠ 0 ∧
          (Subtype.val ⁻¹' (S.closedStagesAt B hT hεr A zero).cut.C₂ :
            Set (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen) ∩ U =
            {c' | c' ∈ U ∧ 0 ≤ φ c'} := by
  by_cases hC2 : (S.goodCut B hT hεr).C₂ = ∅
  · intro c hc
    exfalso
    have hCb : (Subtype.val ⁻¹' (S.closedStagesAt B hT hεr A zero).cut.C₂ :
        Set (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun c' hc' => ?_
      let b : ↥(S.chain.toChain.finalBase 1) := c'.1
      have h1 : (b : S.blockSpace) ∈ (S.goodCut B hT hεr).C₂ := hc'
      rw [hC2] at h1
      exact h1
    rw [hCb, frontier_empty] at hc
    exact hc
  · have hV : (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen =
        S.chain.toStageChainWithPlanes.edgeBaseOpens := by
      apply TopologicalSpace.Opens.ext
      ext w
      let b : ↥(S.chain.toChain.finalBase 1) := w
      change (b : S.blockSpace) ∈ (S.goodCut B hT hεr).edgeBaseOpen ↔
        (b : S.blockSpace) ∈ edgeRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
      rw [(S.goodCut_bases B hT hεr).2.1 hC2]
      exact ⟨fun h => h.2, fun h => ⟨b.2, h⟩⟩
    obtain ⟨hD, hKs, hKF, -⟩ := S.chain.slimDomains_spec hεr
    have hE := R.edpE_numerics hT hNb hcw
    have h := S.chain.edgeCompactDomain A hεr R.two_le_Δ hE.2.2.1 hE.2.2.2.1
      hE.2.2.2.2.1 hE.2.2.2.2.2.1 R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le
      R.qe_le_thousandth (R.b_mul_le hT) hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1
      hE.2.2.2.2.2.2.2.2 (S.chain.slimK₃ hεr) (S.chain.slimD₃ hεr) hD hKs hKF
      (S.goodCut_D₃_reg B hT hεr) (S.goodCut_D₃_bdry B hT hεr)
      (S.goodCut_hcpt B hT hεr Htail)
    exact cbaseDomain_congr hV
      (fun y hy => cut_C₂ (S := S) (B := B) (hT := hT) (hεr := hεr) (hV ▸ hy)) h.2.2

theorem edgeCutFactsAt2 (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Htail : ClosedCutDecompositionFacts (S.goodCut B hT hεr))
    (rank_two : ∀ x : (S.closedStagesAt B hT hεr A zero).cut.edgeSource,
      (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x =
        (S.closedStagesAt B hT hεr A zero).A.edge.level →
      Surjective fun v : TangentSpace W.model (x : W.Carrier) =>
        (mfderiv W.model (𝓡 1) ((S.closedStagesAt B hT hεr A zero).A.edge.restrictProj
            (S.closedStagesAt B hT hεr A zero).cut.edgeBaseOpen) x v,
          mfderiv W.model 𝓘(ℝ, ℝ) (S.closedStagesAt B hT hεr A zero).cut.edgeHeight x v)) :
    EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut :=
  S.edgeCutFactsAt B hT hεr A zero hNb hcw Htail rank_two
    (S.edge_cbase_domain B hT hεr A zero hNb hcw Htail)

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
