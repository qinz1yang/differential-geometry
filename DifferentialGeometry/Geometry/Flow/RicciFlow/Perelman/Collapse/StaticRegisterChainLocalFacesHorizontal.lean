module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsFromJunctionSaturated
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.SlimEndFreeCircleFibre
public import DifferentialGeometry.Geometry.Collapse.ClosedStageCut
public import DifferentialGeometry.Geometry.Fibration.EdgeRimFibre
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChain.RowFaceGeometry
public import DifferentialGeometry.Geometry.Collapse.ClosedCutCover
public import DifferentialGeometry.Geometry.Collapse.EdgeCutSublevel
public import DifferentialGeometry.Topology.RelativeInterior
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageLocalFacesHoriz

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

theorem hconstH_atExit3
    (Fl : ((S.stagesAtZ B hT hεr A).rows
      (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final).slimPieces.ResidualFace)
    (x y : ((S.stagesAtZ B hT hεr A).rows
      (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final).circle.domain)
    (hx : (x : W.Carrier) ∈ (((S.stagesAtZ B hT hεr A).rows
      (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final).slimPieces.residualNear Fl :
          Set W.Carrier))
    (hy : (y : W.Carrier) ∈ (((S.stagesAtZ B hT hεr A).rows
      (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final).slimPieces.residualNear Fl :
          Set W.Carrier))
    (hxy : ((S.stagesAtZ B hT hεr A).rows
      (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final).circle.proj y =
      ((S.stagesAtZ B hT hεr A).rows
      (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final).circle.proj x) :
    ((S.stagesAtZ B hT hεr A).rows
      (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final).slimPieces.residualFn Fl x.1 =
    ((S.stagesAtZ B hT hεr A).rows
      (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final).slimPieces.residualFn Fl y.1 := by
  have hE := S.circle_fibre_E_eq B hT hεr A (S.zeroDomainExit hεr) _ x y hxy
  rcases Fl with ⟨F' | F', hF'⟩ | en
  · exact S.zero_ratio_fibreConst (S.zeroDomainExit hεr) F'.1 hx hy hE
  · obtain ⟨b, -⟩ := F'
    exact (IsEmpty.false b).elim
  · exact S.slimEnd3_circleFibreConst B hT hεr A hK edge final en x y hx hy hxy

theorem localFaces_horizontal_at3
    (Rw : CutRows (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut)
    (hRw : Rw = (S.stagesAtZ B hT hεr A).rows
      (S.slimCutExit B hT hεr A (S.zeroDomainExit hεr)
        (S.slimExitAt3 B hT hεr A hK)) edge final)
    (F : JunctionFaceFacts (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut Rw)
    (Fl : Rw.slimPieces.ResidualFace) {c : Rw.circle.Base} {x₀ : W.Carrier}
    (hx₀ : x₀ ∈ Rw.circle.fibre c) (hx₀F : x₀ ∈ Rw.slimPieces.residualSet Fl)
    (hnoE : ∀ x ∈ Rw.circle.fibre c, x ∉ (S.stagesAtZ B hT hεr A).cut.edgeSet) :
    ∃ U : TopologicalSpace.Opens Rw.circle.Base, c ∈ U ∧
      ∃ (L : Finset (CircleFaceLabel Rw.slimPieces.ResidualFace Rw.edge.EdgeBaseComponent))
        (φ : CircleFaceLabel Rw.slimPieces.ResidualFace Rw.edge.EdgeBaseComponent →
          Rw.circle.Base → ℝ),
        1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
          {c'' | c'' ∈ U ∧ c'' ∈ Rw.circle.cbase ∧ φ f c'' = 0} =
            {c'' | c'' ∈ U ∧ c'' ∈ Rw.circle.cbase ∧
              Rw.circle.fibre c'' ⊆ circleFaceSet Rw.slimPieces Rw.edge f}) ∧
        (Surjective fun w : TangentSpace (𝓡 2) c =>
          fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c w) ∧
        Rw.circle.cbase ∩ U = {c'' | c'' ∈ U ∧ ∀ f ∈ L, φ f c'' ≤ 0} := by
  subst hRw
  exact CutRows.localFaces_horizontal _ F
    (S.zero_piece_boundary_slim_relInt B hT hεr A (S.zeroDomainExit hεr)) Fl
    (fun x y hx hy hxy => S.hconstH_atExit3 B hT hεr A hK edge final Fl x y hx hy hxy)
    hx₀ hx₀F hnoE

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
