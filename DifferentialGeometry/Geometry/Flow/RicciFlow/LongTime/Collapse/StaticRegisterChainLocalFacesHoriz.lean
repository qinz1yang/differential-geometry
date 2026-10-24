import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCornerDescent
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainFaceRemoval
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimEndCoordOCLConsumer
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageLocalFacesHoriz
import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainLocalFacesHoriz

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

namespace ClosedChainEZRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

section At

variable (S : ClosedChainEZRowsSource K R M δ εr Λz) (B : ClosedBases74 S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2) (A : SmoothStageBases74 S) (hK : 5 ≤ K)
  (edge : EDP04WholeDiskExitU74 (S.stagesAtZ B hT hεr A))
  (final : FDC03ActualRemainderU74 (S.stagesAtZ B hT hεr A))

theorem hconstH_atExit2
    (Fl : ((S.stagesAtZ B hT hεr A).rows
      (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr)
        (S.slimExitAt2 B hT hεr A hK)) edge final).slimPieces.ResidualFace)
    (x y : ((S.stagesAtZ B hT hεr A).rows
      (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr)
        (S.slimExitAt2 B hT hεr A hK)) edge final).circle.domain)
    (hx : (x : W.Carrier) ∈ (((S.stagesAtZ B hT hεr A).rows
      (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr)
        (S.slimExitAt2 B hT hεr A hK)) edge final).slimPieces.residualNear Fl :
          Set W.Carrier))
    (hy : (y : W.Carrier) ∈ (((S.stagesAtZ B hT hεr A).rows
      (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr)
        (S.slimExitAt2 B hT hεr A hK)) edge final).slimPieces.residualNear Fl :
          Set W.Carrier))
    (hxy : ((S.stagesAtZ B hT hεr A).rows
      (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr)
        (S.slimExitAt2 B hT hεr A hK)) edge final).circle.proj y =
      ((S.stagesAtZ B hT hεr A).rows
      (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr)
        (S.slimExitAt2 B hT hεr A hK)) edge final).circle.proj x) :
    ((S.stagesAtZ B hT hεr A).rows
      (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr)
        (S.slimExitAt2 B hT hεr A hK)) edge final).slimPieces.residualFn Fl x.1 =
    ((S.stagesAtZ B hT hεr A).rows
      (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr)
        (S.slimExitAt2 B hT hεr A hK)) edge final).slimPieces.residualFn Fl y.1 := by
  have hE := S.circle_fibre_E_eq B hT hεr A (S.zsp02SmoothExit74 hεr) _ x y hxy
  rcases Fl with ⟨F' | F', hF'⟩ | en
  · exact S.zero_ratio_fibreConst (S.zsp02SmoothExit74 hεr) F'.1 hx hy hE
  · obtain ⟨b, -⟩ := F'
    exact (IsEmpty.false b).elim
  · exact S.slimEnd_circleFibreConst B hT hεr A hK edge final en x y hx hy hxy

theorem localFaces_horizontal_at_JN74
    (Rw : StageCutRows74 (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut)
    (hRw : Rw = (S.stagesAtZ B hT hεr A).rows
      (S.zsp04ExitAt B hT hεr A (S.zsp02SmoothExit74 hεr)
        (S.slimExitAt2 B hT hεr A hK)) edge final)
    (F : JunctionFaceFacts74 (S.stagesAtZ B hT hεr A).A (S.stagesAtZ B hT hεr A).cut Rw)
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
  exact StageCutRows74.localFaces_horizontal _ F
    (S.zeroFace_slim_relInt_at_JN74 B hT hεr A (S.zsp02SmoothExit74 hεr)) Fl
    (fun x y hx hy hxy => S.hconstH_atExit2 B hT hεr A hK edge final Fl x y hx hy hxy)
    hx₀ hx₀F hnoE

end At

end ClosedChainEZRowsSource

end DifferentialGeometry.Geometry.Collapse
