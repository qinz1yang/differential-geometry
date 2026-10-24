import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.OperatorField.Composition
import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior.EffectiveSourceRegularity
import DifferentialGeometry.Analysis.Estimates.GeometricTail
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.LinearChangeOfVariables
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.ConnectionDifference
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Regularity.PointwiseDerivative
import DifferentialGeometry.Analysis.Sobolev.Solutions.SobolevToCinftyRep
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.L2JetBound
import DifferentialGeometry.Analysis.Spectral.Intrinsic.ConnectionLaplacianMaximalRegularity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.CenteredDecomposition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Composition.PartialDiffeomorph
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Existence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.BoundedGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Cage
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Composition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.HatBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Framed
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.EndpointInverse
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLowerBound
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Polar
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Ratio
import DifferentialGeometry.Geometry.Connection.LeviCivita.Hessian.ScalarBochner
import DifferentialGeometry.Geometry.Coordinates.RadialPairing
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.TensorFormula
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Solution.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.FullyPulledDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.FirstDerivativeNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Invariant
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Restart.SolutionBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CurvatureNormalization
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Minimality.TwoPieces
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.TimeParameter
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.HeatEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.Existence
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.Regularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.VectorFieldFamily
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.GaugeRecovery.FlatInteriorRicciFlowPde
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.FirstOrderPairing
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Time.FirstOrderAffineRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Galerkin.CoordinateSolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.TopOrderPermutationH4Bounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Canonical
import DifferentialGeometry.Geometry.Metric.Family.ChartHeatRegularity
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
import DifferentialGeometry.Geometry.Metric.ModelChange
import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquaredTime
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Inequality
import DifferentialGeometry.Geometry.Operator.Laplacian.VossWeylFormula
import DifferentialGeometry.Geometry.Operator.TimeLaplacian
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA4
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA5EvolutionNorm
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA5Gauge
import DifferentialGeometry.Topology.LocallyLipschitzOperations
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.ModelWithCorners
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Topology.Manifold.ProductOrientation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.FirstTermBound
import DifferentialGeometry.Geometry.Thurston.EquivariantRoundMetricA5EvolutionRegularity

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open Bundle Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem surfaceFlow_tracelessHess_normSq_contMDiffOn [NeZero (Module.finrank ℝ E)]
    [CompactSpace M] {T : ℝ} {hT : 0 < T} (hdim : Module.finrank ℝ E = 2)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)) (hS : IsSolutionOn S)
    (f : ℝ → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => f q.1 q.2) (Ioo 0 T ×ˢ univ))
    {Tst : ℝ} (hTT : T ≤ Tst) (hfeq : ∀ t ∈ Ioo 0 T, ∀ x,
      ΔG (S.family.metric t) (f t) x = S.scalar t x - 1 / (Tst - t))
    (Mf : ℝ → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (hM : ∀ t ∈ Ioo 0 T, ∀ x, Mf t x = tracelessHessAt (S.family.metric t) (f t) x) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => normSq0S (S.family.metric q.1) q.2 2 (Mf q.1 q.2))
      (Ioo 0 T ×ˢ univ) := by
  set G := S.family.metric with hGdef
  have hmetric := MetricFamilySmoothOn.metricCLMSection_contMDiffOn
    (D := RealTimeInterval.closedOpen 0 T hT) hS.smoothMetric (J := Ioo 0 T) subset_rfl
  have hgram := fun (x₀ : M) (i j : Fin (Module.finrank ℝ E)) =>
    chartGramMatrix_joint_contMDiffOn G (Ioo 0 T) hmetric x₀ i j
  have hR : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => S.scalar q.1 q.2)
      (Ioo 0 T ×ˢ univ) := scalar_joint S hS
  have hW := gradSq_joint G isOpen_Ioo hgram (fun s y => f s y) hf
  have hΔW := laplacian_family_contMDiffOn hS.smoothMetric isOpen_Ioo subset_rfl
    (u := fun s y => (G s).inner y (gradientFun (G s) (fun z => f s z) y)
      (gradientFun (G s) (fun z => f s z) y)) hW
  have hPlus := gradSq_joint G isOpen_Ioo hgram (fun s y => f s y + S.scalar s y) (hf.add hR)
  have hMinus := gradSq_joint G isOpen_Ioo hgram (fun s y => f s y + (-1) * S.scalar s y)
    (hf.add (contMDiffOn_const.mul hR))
  have hr : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => (Tst - q.1)⁻¹)
      (Ioo 0 T ×ˢ univ) :=
    (contMDiffOn_const.sub contMDiffOn_fst).inv₀ fun q hq => by
      have : q.1 < Tst := hq.1.2.trans_le hTT
      exact (sub_pos.mpr this).ne'
  have hP2 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (S.scalar q.1 q.2 - (Tst - q.1)⁻¹) ^ 2) (Ioo 0 T ×ˢ univ) :=
    (hR.sub hr).pow 2
  have hall := ((((hΔW.div_const 2).sub ((hR.mul hW).div_const 2)).sub
    ((hPlus.sub hMinus).div_const 4)).sub (hP2.div_const 2))
  refine hall.congr fun q hq => ?_
  obtain ⟨s, y⟩ := q
  have hs : s ∈ Ioo 0 T := hq.1
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f s) := (f s).contMDiff
  have hRs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (S.scalar s) := scalarSmoothOfSolution S s
  have hmf : MDifferentiableAt I 𝓘(ℝ, ℝ) (f s) y := (hfs y).mdifferentiableAt (by simp)
  have hmR : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => (-1) * S.scalar s z) y :=
    mdifferentiableAt_const.mul ((hRs y).mdifferentiableAt (by simp))
  have hmR' : MDifferentiableAt I 𝓘(ℝ, ℝ) (S.scalar s) y := (hRs y).mdifferentiableAt (by simp)
  have hΔfun : ΔG (G s) (f s) = fun z => S.scalar s z - 1 / (Tst - s) := by
    funext z; exact hfeq s hs z
  have hgradΔ : gradientFun (G s) (ΔG (G s) (f s)) y = gradientFun (G s) (S.scalar s) y := by
    rw [hΔfun, gradientFun_sub_const (G s) _ hmR']
  have hgp := gradientFun_add_of_mdifferentiableAt (G s) hmf hmR'
  have hgm := gradientFun_add_of_mdifferentiableAt (G s) hmf hmR
  have hneg : gradientFun (G s) (fun z => (-1) * S.scalar s z) y =
      (-1 : ℝ) • gradientFun (G s) (S.scalar s) y := by
    apply SmoothRiemannianMetric.eq_of_inner_eq (G s)
    intro v
    change (G s).inner y (gradFun (G s) _ y) v = (G s).inner y ((-1 : ℝ) • gradFun (G s) _ y) v
    rw [map_smul, smul_apply, inner_gradFun, inner_gradFun]
    change mvfderiv (I := I) (fun z => (-1) * S.scalar s z) y v = _
    rw [mvfderiv_const_mul I _ hmR']
    rfl
  simp only
  rw [hM s hs y, normSq0S_tracelessHessAt_eq hdim (G s) (f s) y, hgradΔ, hfeq s hs y]
  change _ = _ - _ - ((G s).inner y (gradientFun (G s) (fun z => f s z + S.scalar s z) y)
      (gradientFun (G s) (fun z => f s z + S.scalar s z) y) -
    (G s).inner y (gradientFun (G s) (fun z => f s z + (-1) * S.scalar s z) y)
      (gradientFun (G s) (fun z => f s z + (-1) * S.scalar s z) y)) / 4 - _
  rw [hgp, hgm, hneg]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [(G s).symm y (gradientFun (G s) (S.scalar s) y) (gradientFun (G s) (f s) y)]
  have hRy : metricScalarAt (G s) y = S.scalar s y := rfl
  rw [hRy, one_div]
  simp only [Pi.mul_apply]
  ring

end DifferentialGeometry.Geometry
