module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NormalizedTerminalLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalBackwardFlow
public import DifferentialGeometry.Analysis.Pinching.Admissible

public section

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem exists_noncompact_backwardExtension_of_not_boundedAtDistance
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hkappa : 0 < kappa) (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ¬ BoundedAtDistance X →
        ∃ D : ℝ, 0 < D ∧ ∃ f : ℕ → ℕ, ∃ hf : StrictMono f,
          ∃ (x : ∀ i, (X.term (f i)).M) (r : ℕ → ℝ)
            (hQ : ∀ i, 1 ≤ (X.term (f i)).S.scalar 0 (x i)),
            (∀ i, 0 < r i) ∧
            Tendsto (fun i => (X.term (f i)).S.scalar 0 (x i)) atTop atTop ∧
            Tendsto (fun i => (X.term (f i)).S.scalar 0 (x i) * r i ^ 2) atTop atTop ∧
            (∀ i y, DifferentialGeometry.Geometry.Neck.metricDistance ((X.term (f i)).S.metric 0) (x i) y ≤ r i →
              DifferentialGeometry.Geometry.Neck.metricDistance ((X.term (f i)).S.metric 0) (X.term (f i)).basepoint y < D ∧
              (X.term (f i)).S.scalar 0 y ≤ 2 * (X.term (f i)).S.scalar 0 (x i)) ∧
            ∃ L : TerminalLimit ((X.reindex f hf).terminalCurvatureRescale x hQ),
              NoncompactSpace L.space.M ∧
              (∀ y : L.space.M, metricScalarAt L.space.metric y ≤ 2) ∧
              ∃ delta : ℝ, ∃ hd : 0 < delta,
                Nonempty (BackwardExtension L
                  (Analysis.TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith))) := by
  obtain ⟨e₀, he₀, hterminal⟩ := exists_noncompact_terminalLimit_of_not_boundedAtDistance.{u} hkappa
  obtain ⟨e₁, he₁, hbackward⟩ := exists_backward_extension_of_model_curvature_bound
    (KappaSolutions.ancientKappa_modelCurvatureBoundNearBase
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (by simp [ThreeSpace])) hsigma hPhi
  refine ⟨min e₀ e₁, lt_min he₀ he₁, fun eps heps hle X hfail => ?_⟩
  obtain ⟨D, hD, f, hf, x, r, hQ, hr, hlarge, hQr, hcontrol, L, hnoncompact, hupper⟩ :=
    hterminal eps heps (hle.trans (min_le_left _ _)) sigma hsigma Phi hPhi X hfail
  exact ⟨D, hD, f, hf, x, r, hQ, hr, hlarge, hQr, hcontrol, L, hnoncompact, hupper,
    hbackward eps heps (hle.trans (min_le_right _ _)) _ L⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
