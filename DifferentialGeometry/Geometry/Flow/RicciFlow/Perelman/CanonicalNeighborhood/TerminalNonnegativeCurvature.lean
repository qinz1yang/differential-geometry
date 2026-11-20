module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalCompatibleBackwardFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PullbackSectionalLowerLimit
public import DifferentialGeometry.Analysis.Pinching.Admissible

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set Filter
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_compatible_nonnegative_local_backward_flows_on_exhaustion_of_terminal_metric_convergence
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} Topology.Manifold.ThreeSpaceModel kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ P : MetricCompactLimit (X.toFlowSequence.atTime 0),
            (∀ i, P.convergence.metrics.domain i =
              CanonicalMetricCompactness.canonicalSourceData P.maps i) →
            ConnectedSpace P.limit.M →
            ∃ U : ℕ → TopologicalSpace.Opens P.limit.M,
              (∀ n, (U n : Set P.limit.M) =
                riemannianBallOf (I := Topology.Manifold.ThreeSpaceModel) P.limit.metric P.limit.basepoint ((n : ℝ) + 1)) ∧
              ExhaustsByOpen (fun n => (U n : Set P.limit.M)) ∧
              (∀ n, IsCompact (closure (U n : Set P.limit.M))) ∧
              ∃ delta : ℕ → ℝ, ∃ hd : ∀ n, 0 < delta n, ∃ N : ℕ → ℕ,
                ∃ S : ∀ n, ℕ → SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := U n)
                  (RealTimeInterval.closed (-delta n) 0 (by have := hd n; linarith)),
                  (∀ n i, IsSolutionOn (S n i)) ∧
                  (∀ n i, (U n : Set P.limit.M) ⊆
                    (P.maps.partialDiffeomorph (i + N n)).source) ∧
                  (∀ n i t (x : U n) (v w : TangentSpace Topology.Manifold.ThreeSpaceModel x),
                    ((S n i).base.metric t).inner x v w =
                      ((X.term (P.subseq (i + N n))).S.base.metric t).inner
                        (P.maps.partialDiffeomorph (i + N n) x)
                        (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) x v)
                        (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (P.maps.partialDiffeomorph (i + N n)) x w)) ∧
                  ∃ rho : ℕ → ℕ, StrictMono rho ∧
                    ∃ g : ∀ n, ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (U n),
                      (∀ n, g n 0 = P.limit.metric.restrictOpen (U n)) ∧
                      (∀ n, IsSolutionOn ({ base.metric := g n } :
                        SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := U n)
                          (RealTimeInterval.closed (-delta n / 2) 0
                            (by have := hd n; linarith)))) ∧
                      (∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ,
                        ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ, ∀ i ≥ j,
                          ∀ t ∈ Icc (-delta n / 2) 0,
                            metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
                              (g n t) (P.limit.metric.restrictOpen (U n)) < epsilon) ∧
                      (∀ n m, ∀ W : TopologicalSpace.Opens P.limit.M,
                        (hWn : W ≤ U n) → (hWm : W ≤ U m) →
                        ∀ t, t ∈ Icc (-delta n / 2) 0 → t ∈ Icc (-delta m / 2) 0 →
                          (g n t).restrictOpenOfSubset hWn =
                            (g m t).restrictOpenOfSubset hWm) ∧
                      (∀ n t, t ∈ Icc (-delta n / 2) 0 → SecLower (g n t) 0 univ) := by
  obtain ⟨epsStar, hepsStar, hmain⟩ :=
    exists_compatible_local_backward_flows_on_exhaustion_of_terminal_metric_convergence hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X P hcanonical hconn
  let _ : ConnectedSpace P.limit.M := hconn
  obtain ⟨U, hUeq, hexhausts, hcompact, delta, hd, N, S, hS, hsource, hmetric,
    rho, hrho, g, hg0, hsol, hconv, hoverlap⟩ :=
    hmain eps heps hle sigma hsigma Phi hPhi X P hcanonical hconn
  refine ⟨U, hUeq, hexhausts, hcompact, delta, hd, N, S, hS, hsource, hmetric,
    rho, hrho, g, hg0, hsol, hconv, hoverlap, ?_⟩
  intro n t ht
  have hpU : P.limit.basepoint ∈ U n := by
    change P.limit.basepoint ∈ (U n : Set P.limit.M)
    rw [hUeq n]
    change riemannianEDistOf (I := Topology.Manifold.ThreeSpaceModel) P.limit.metric P.limit.basepoint P.limit.basepoint < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  let G : ℕ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (U n) := fun j => (S n j).base.metric t
  have hconv_t : MetricCInfConvergenceOnCompacts
      (fun i => G (rho i - N n)) (g n t)
        (P.limit.metric.restrictOpen (U n)) := by
    intro K hK p epsilon hepsilon
    obtain ⟨j, hj⟩ := hconv n K hK p epsilon hepsilon
    refine ⟨j, ?_⟩
    intro i hi
    exact hj i hi t ht
  exact secLower_zero_of_normalized_pullback_metric_convergence X hPhi P (U n) hpU
    (N n) rho hrho t ht.2 G (g n t)
    (P.limit.metric.restrictOpen (U n)) (fun j => hsource n j)
    (fun j x v w => hmetric n j t x v w) hconv_t

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
