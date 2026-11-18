module

public import DifferentialGeometry.Geometry.Collapse.ClosedCutCover
public import DifferentialGeometry.Geometry.Collapse.EdgeCutSublevel
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeRimRelInt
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

theorem goodCut_edgeSet_inter_M₃ (A : SmoothStageBases S) (hNb : T.Nb = maxNb)
    (hcw : T.cw = maxCw) :
    (S.goodCut B hT hεr).edgeSet ∩ (S.goodCut B hT hεr).M₃ =
      {x | x ∈ (S.goodCut B hT hεr).edgeSet ∧
        S.toE.toRowsSource.height x = R.edgeLevel} := by
  have hE := R.edpE_numerics hT hNb hcw
  have hiff := fun {x : M.X} => StageChainWithAdjustmentBound.mem_relative_interior_iff (C := S.chain) (x := x) A hεr
    R.two_le_Δ hE.2.2.1 hE.2.2.2.1 hE.2.2.2.2.1 hE.2.2.2.2.2.1 hE.2.2.2.2.2.2.1
    hE.2.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.2 (S.goodCut B hT hεr).D₃_eq
    (S.goodCut B hT hεr).K₃_req (S.goodCut B hT hεr).K₃_faces
    (S.goodCut_D₃_reg B hT hεr) (S.goodCut_D₃_bdry B hT hεr)
  ext x
  constructor
  · rintro ⟨hxE, hx3⟩
    refine ⟨hxE, ?_⟩
    rw [S.height_eq, ClosedStaticRegister.edgeLevel]
    refine le_antisymm (S.chain.cutEdgeSet_height_le R.two_le_Δ _ hxE).1
      (not_lt.mp fun hlt => hx3.2 ((hiff).mpr ⟨hxE, hlt⟩))
  · rintro ⟨hxE, hxT⟩
    refine ⟨hxE, hxE.1, fun hrel => ?_⟩
    have h := ((hiff).mp hrel).2
    rw [S.height_eq, ClosedStaticRegister.edgeLevel] at hxT
    exact absurd hxT (ne_of_lt h)

theorem cut_M₃_eq_image (A : SmoothStageBases S) (zero : ZeroDomainExit S)
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) :
    (S.closedStagesAt B hT hεr A zero).cut.M₃ = M.ψ '' (S.goodCut B hT hεr).M₃ := by
  have hE := S.goodCut_edgeSet_eq B hT hεr hNb hcw
  change (S.closedStagesAt B hT hεr A zero).cut.M₂ \
    Topology.relInterior (S.closedStagesAt B hT hεr A zero).cut.M₂
      (S.closedStagesAt B hT hεr A zero).cut.edgeSet = _
  rw [S.cut_M₂_eq_image B hT hεr A zero, S.cut_edgeSet_eq_image B hT hεr A zero hE,
    DifferentialGeometry.Topology.relInterior_image_diffeomorph M.ψ, ← image_sdiff (f := (M.ψ : M.X → W.Carrier)) M.ψ.injective]
  rfl

private theorem edgeSet_inter_M₃_eq_vertical_of_images_JN74
    (zero : ZeroDomainExit S) {choice : ClosedCutChoice S B}
    (P : ClosedStageGeometry choice zero) (F : EdgeCutFacts P.A P.cut)
    (E N : Set M.X) (hES : P.cut.edgeSet = M.ψ '' E)
    (hM3 : P.cut.M₃ = M.ψ '' N)
    (hEN : E ∩ N = {x | x ∈ E ∧
      S.toE.toRowsSource.height x = R.edgeLevel}) :
    P.cut.edgeSet ∩ P.cut.M₃ = (edgeBundleOfCut P.A P.cut F).vertical := by
  have hheight := P.edge_height
  have hlevel := P.edge_level
  rw [hES, hM3, ← image_inter (f := (M.ψ : M.X → W.Carrier)) M.ψ.injective, hEN]
  ext y
  constructor
  · rintro ⟨x, ⟨hxE, hxH⟩, rfl⟩
    have hy : M.ψ x ∈ P.cut.edgeSet := by
      rw [hES]
      exact ⟨x, hxE, rfl⟩
    obtain ⟨hpar, hproj, hhgt⟩ := hy
    have hsrc : M.ψ x ∈ P.cut.edgeSource :=
      P.cut.edgeSet_subset_edgeSource ⟨hpar, hproj, hhgt⟩
    refine ⟨⟨M.ψ x, hsrc⟩, ⟨hproj, ?_⟩, rfl⟩
    change P.A.edge.height ⟨M.ψ x, hpar⟩ =
      P.A.edge.level
    rw [hlevel,
      hheight ⟨M.ψ x, hpar⟩, M.ψ.symm_apply_apply]
    exact hxH
  · rintro ⟨⟨y, hsrc⟩, ⟨hproj, hh⟩, rfl⟩
    have hy : y ∈ P.cut.edgeSet := by
      refine ⟨P.A.edge.restrictParent_le _ hsrc, hproj, ?_⟩
      exact le_of_eq hh
    rw [hES] at hy
    obtain ⟨x, hxE, rfl⟩ := hy
    refine ⟨x, ⟨hxE, ?_⟩, rfl⟩
    have h2 := hheight
      ⟨M.ψ x, P.A.edge.restrictParent_le _ hsrc⟩
    rw [M.ψ.symm_apply_apply] at h2
    rw [← h2, ← hlevel]
    exact hh

theorem cut_edgeSet_inter_M₃_eq_vertical (A : SmoothStageBases S)
    (zero : ZeroDomainExit S) (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (F : EdgeCutFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut) :
    (S.closedStagesAt B hT hεr A zero).cut.edgeSet ∩
        (S.closedStagesAt B hT hεr A zero).cut.M₃ =
      (edgeBundleOfCut (S.closedStagesAt B hT hεr A zero).A
        (S.closedStagesAt B hT hεr A zero).cut F).vertical := by
  have hE := S.goodCut_edgeSet_eq B hT hεr hNb hcw
  exact edgeSet_inter_M₃_eq_vertical_of_images_JN74 S B zero
    (S.closedStagesAt B hT hεr A zero) F
    (S.goodCut B hT hεr).edgeSet (S.goodCut B hT hεr).M₃
    (S.cut_edgeSet_eq_image B hT hεr A zero hE)
    (S.cut_M₃_eq_image B hT hεr A zero hNb hcw)
    (S.goodCut_edgeSet_inter_M₃ B hT hεr A hNb hcw)

def junctionRimFacts_ofPrimitives (A : SmoothStageBases S) (zero : ZeroDomainExit S)
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Rw : CutRows (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut)
    (rimBase : Rw.edge.Base → Rw.circle.Base)
    (rimBase_smooth : ContMDiffOn (𝓡 1) (𝓡 2) ∞ rimBase Rw.edge.cbase)
    (rim_fibre : ∀ c ∈ Rw.edge.cbase, Rw.edge.rim c = Rw.circle.fibre (rimBase c))
    (local_faces : ∀ c ∈ frontier Rw.circle.cbase, ∃ U : TopologicalSpace.Opens Rw.circle.Base,
      c ∈ U ∧
      ∃ (L : Finset (CircleFaceLabel Rw.slimPieces.ResidualFace Rw.edge.EdgeBaseComponent))
        (φ : CircleFaceLabel Rw.slimPieces.ResidualFace Rw.edge.EdgeBaseComponent →
          Rw.circle.Base → ℝ),
        1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
          {c' | c' ∈ U ∧ c' ∈ Rw.circle.cbase ∧ φ f c' = 0} =
            {c' | c' ∈ U ∧ c' ∈ Rw.circle.cbase ∧
              Rw.circle.fibre c' ⊆ circleFaceSet Rw.slimPieces Rw.edge f}) ∧
        (Surjective fun w : TangentSpace (𝓡 2) c =>
          fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c w) ∧
        Rw.circle.cbase ∩ U = {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0}) :
    JunctionRimFacts (S.closedStagesAt B hT hεr A zero).A
      (S.closedStagesAt B hT hεr A zero).cut Rw where
  rimBase := rimBase
  rimBase_smooth := rimBase_smooth
  rim_fibre := rim_fibre
  edge_region := S.cut_edgeSet_inter_M₃_eq_vertical B hT hεr A zero hNb hcw Rw.edgeFacts
  local_faces := local_faces

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
