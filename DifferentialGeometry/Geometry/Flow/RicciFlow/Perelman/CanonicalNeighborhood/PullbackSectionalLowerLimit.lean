module

public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CurvatureOperatorStability
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs
public import DifferentialGeometry.Geometry.Curvature.Algebraic.CurvatureOperatorCone
public import DifferentialGeometry.Geometry.Curvature.Algebraic.CurvatureOperatorConeMetric
public import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor
public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.VariableIntervals
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Metric.SolutionBasic
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.Topology.SigmaCompactOpen
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

public section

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

theorem secLower_zero_of_normalized_pullback_metric_convergence
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (P : MetricCompactLimit (X.toFlowSequence.atTime 0))
    (U : TopologicalSpace.Opens P.limit.M) (hpU : P.limit.basepoint ∈ U)
    (N : ℕ) (rho : ℕ → ℕ) (hrho : StrictMono rho)
    (t : ℝ) (ht : t ≤ 0)
    (G : ℕ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel U) (g r : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel U)
    (hsource : ∀ j, (U : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (j + N)).source)
    (hmetric : ∀ j (x : U) (v w : TangentSpace Topology.Manifold.ThreeSpaceModel x),
      (G j).inner x v w =
        ((X.term (P.subseq (j + N))).S.base.metric t).inner
          (P.maps.partialDiffeomorph (j + N) x)
          (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (P.maps.partialDiffeomorph (j + N)) x v)
          (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (P.maps.partialDiffeomorph (j + N)) x w))
    (hconv : MetricCInfConvergenceOnCompacts (fun i => G (rho i - N)) g r) :
    SecLower g 0 univ := by
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen Topology.Manifold.ThreeSpaceModel U.isOpen)
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hpU' := hpU
  clear hpU'
  let f : ℕ → ℕ := fun i => P.subseq (rho i - N + N)
  have hf : Tendsto f atTop atTop := by
    have heq : f =ᶠ[atTop] fun i => P.subseq (rho i) := by
      filter_upwards [eventually_ge_atTop N] with i hi
      dsimp only [f]
      rw [Nat.sub_add_cancel (hi.trans (hrho.id_le i))]
    exact (P.strictMono.tendsto_atTop.comp hrho.tendsto_atTop).congr' heq.symm
  have htime : ∀ᶠ i in atTop, t ∈ (X.interval (f i)).carrier := by
    filter_upwards [(X.depth_tendsto.comp hf).eventually_ge_atTop (-t)] with i hi
    change -t ≤ X.depth (f i) at hi
    rw [X.carrier_eq]
    exact ⟨by linarith [X.depth_pos (f i)], ht⟩
  have hpinching : ∀ᶠ i in atTop, ∀ y : (X.term (f i)).M,
      curvatureOperatorLowerBoundAt ((X.term (f i)).S.base.metric t) y
        (metricAlgebraicCurvatureTensorAt ((X.term (f i)).S.base.metric t) y)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale (f i)) Phi
          (metricScalarAt ((X.term (f i)).S.base.metric t) y)) := by
    filter_upwards [htime] with i hi
    intro y
    have h := X.pinching (f i) t hi y
    have hval : ((X.term (f i)).S.base.rm04 t) y =
        metricRm04At ((X.term (f i)).S.base.metric t) y := by
      simp only [SolutionFamily.rm04]
      exact metricRm04_apply _ _
    have hK : (X.term (f i)).S.scalar t y =
        metricScalarAt ((X.term (f i)).S.base.metric t) y := by
      simp only [SolutionOn.scalar, SolutionFamily.scalar]
    intro n c v w
    have hh := h n c v w
    simp only [algebraicCurvatureOperatorQuadraticEval, algebraicCurvatureIdentityQuadraticEval,
      hval, hK] at hh ⊢
    exact hh
  have hconvG : MetricCInfConvergenceOnCompacts
      (fun i => G (rho i - N)) g g := hconv.change_reference g
  have hpinchG : ∀ᶠ i in atTop, ∀ y : U,
      curvatureOperatorLowerBoundAt (G (rho i - N)) y
        (metricAlgebraicCurvatureTensorAt (G (rho i - N)) y)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale (f i)) Phi
          (metricScalarAt (G (rho i - N)) y)) := by
    filter_upwards [hpinching] with i hi
    intro y
    dsimp only [f]
    let Phi' : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P.limit.M
        ((X.term (P.subseq (rho i - N + N))).M) ∞ :=
      P.maps.partialDiffeomorph (rho i - N + N)
    have hsource' : (U : Set P.limit.M) ⊆ Phi'.source := hsource (rho i - N)
    have hmet' : ∀ (x : U) (v w : TangentSpace Topology.Manifold.ThreeSpaceModel x),
        ((G (rho i - N)).inner x) v w =
          (((X.term (P.subseq (rho i - N + N))).S.base.metric t).inner (Phi' x))
            ((mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel Phi' x) v) ((mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel Phi' x) w) :=
      fun x v w => hmetric (rho i - N) x v w
    have hscal :=
      DifferentialGeometry.CheegerGromovCompactness.metricScalarAt_eq_of_partialDiffeomorph_restriction
        Phi' U hsource' (G (rho i - N))
        ((X.term (P.subseq (rho i - N + N))).S.base.metric t) hmet' y
    rw [hscal]
    exact
      DifferentialGeometry.CheegerGromovCompactness.curvatureOperatorLowerBoundAt_of_partialDiffeomorph_restriction
        Phi' U hsource' (G (rho i - N))
        ((X.term (P.subseq (rho i - N + N))).S.base.metric t) hmet' y
        (DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale (P.subseq (rho i - N + N))) Phi
          (metricScalarAt ((X.term (P.subseq (rho i - N + N))).S.base.metric t) (Phi' y)))
        (hi (Phi' y))
  have hnonneg :=
    DifferentialGeometry.CheegerGromovCompactness.curvatureOperator_nonnegative_of_metricCInf_admissible_pinching
      (fun i => G (rho i - N)) g hconvG hPhi (X.scale_tendsto.comp hf) hpinchG
  intro x _ v w
  have h := (mem_algebraicCurvatureOperatorNonnegativeCone.mp (hnonneg x))
    1 (fun _ => 1) (fun _ => v) (fun _ => w)
  have h' : 0 ≤ metricRm04StandardAt g x v w w v := by
    simpa only [algebraicCurvatureOperatorQuadraticEval, Fin.sum_univ_one, one_mul,
      tensor04StandardAt_apply, metricAlgebraicCurvatureTensorAt_coe,
      metricRm04StandardAt_apply] using h
  have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := Topology.Manifold.ThreeSpaceModel) v w w v := by
    funext i
    fin_cases i <;> simp [vec4]
  simpa only [SecLower, zero_mul, metricRm04StandardAt_apply, hvec] using h'

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
