module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RecenteredFarField
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalLocalPropagationOfHarnackCollapse
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalSliceScalarTransfer
public import DifferentialGeometry.Analysis.Pinching.Admissible

public section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem recentered_source_bound_of_harnackCollapseBound_and_boundedAtDistanceShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hharnack : KappaSolutions.KLimHarnackCollapseBound.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa)
    (hshell : BoundedAtDistanceShell.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ A D : ℝ, 0 ≤ D → ∃ C : ℝ,
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi, ∀ᶠ i in Filter.atTop,
          ∀ s ∈ Set.Icc (-(X.depth i / 2)) 0, ∀ z y : (X.term i).M,
            (X.term i).S.scalar s z ≤ A →
            DifferentialGeometry.Geometry.Neck.metricDistance ((X.term i).S.metric s) z y ≤ D →
              (X.term i).S.scalar s y ≤ C := by
  obtain ⟨c, hc, hlocal⟩ :=
    exists_terminalLocalPropagationBound_of_harnackCollapseBound hharnack
  exact recentered_source_bound_of_boundedAtDistanceShell hsigma hPhi hc hlocal hshell

theorem uniform_moving_slice_propagation_of_harnackCollapseBound_and_boundedAtDistanceShell
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hharnack : KappaSolutions.KLimHarnackCollapseBound.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa)
    (hshell : BoundedAtDistanceShell.{u} kappa sigma Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ A D : ℝ, 0 ≤ D → ∃ C : ℝ,
        ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X)
          (J : Analysis.TimeInterval.RealTimeInterval) (B : BackwardExtension L J),
          ∀ s ∈ J.carrier, ∀ z y : L.space.M,
            B.solution.scalar s z ≤ A →
            DifferentialGeometry.Geometry.Neck.metricDistance (B.solution.metric s) z y ≤ D →
              B.solution.scalar s y ≤ C := by
  exact uniform_moving_slice_propagation_of_recenteredSourceBound
    (recentered_source_bound_of_harnackCollapseBound_and_boundedAtDistanceShell
      hsigma hPhi hharnack hshell)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
