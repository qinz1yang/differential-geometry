module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainEdgeRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.StaticRegisterChainLocalFacesHorizontal
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRimSmooth
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageLocalFaces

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
  (hεr : εr < 1 / 2) (A : SmoothStageBases S) (hK : 5 ≤ K)
  (edge : EdgeCutExitWithCharts (S.stagesAtZ B hT hεr A))
  (final : CircleCutExitWithCharts (S.stagesAtZ B hT hεr A))

theorem exists_rims_of_faces3 (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (Rw : CutRows (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut)
    (hRw : Rw = (S.stagesAtZ B hT hεr A).rows
      (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final)
    (F : JunctionFaceFacts (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut Rw)
    (hprim : ∀ e : Rw.edge.EdgeEnd, ∃ (b : Rw.edge.Base → ℝ)
      (U : TopologicalSpace.Opens Rw.edge.Base), e.1 ∈ U ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) b e.1 ≠ 0 ∧
      Rw.edge.cbase ∩ U = {c | c ∈ U ∧ 0 ≤ b c} ∧
      ∃ N' : Set W.Carrier, IsOpen N' ∧ Rw.edge.rim e.1 ⊆ N' ∧ ∀ x ∈ N',
        ∃ hx : x ∈ Rw.edge.source,
          Rw.slimPieces.residualFn (F.horizontal e) x = b (Rw.edge.proj ⟨x, hx⟩)) :
    Nonempty (JunctionRimFacts (S.stagesAtZ B hT hεr A).A
      (S.stagesAtZ B hT hεr A).cut Rw) := by
  obtain ⟨rimBase, hsm, hrim⟩ := S.exists_rimBase_contMDiffOn B hT hεr A
    (S.zeroDomainExit hεr) hNb hcw Rw.edgeFacts Rw.circleFacts
  have hlf := Rw.localFaces_assemble F
    (S.zero_piece_boundary_slim_relInt B hT hεr A (S.zeroDomainExit hεr)) rimBase hrim
    (S.cut_edgeSet_inter_M₃_eq_vertical B hT hεr A (S.zeroDomainExit hεr) hNb hcw
      Rw.edgeFacts)
    (S.cut_cover_facts B hT hεr A (S.zeroDomainExit hεr)
      (S.goodCut_edgeSet_eq B hT hεr hNb hcw)).edgeSet_subset_M₂
    (fun x y hx hy hxy => S.cornerT_const_on_fibre B hT hεr A (S.zeroDomainExit hεr) Rw x y
      hx hy hxy)
    (by
      subst hRw
      exact fun Fl x y hx hy hxy =>
        S.hconstH_atExit3 B hT hεr A hK edge final Fl x y hx hy hxy)
    hprim
  exact ⟨S.junctionRimFacts_ofPrimitives B hT hεr A (S.zeroDomainExit hεr) hNb hcw Rw
    rimBase hsm hrim hlf⟩

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
