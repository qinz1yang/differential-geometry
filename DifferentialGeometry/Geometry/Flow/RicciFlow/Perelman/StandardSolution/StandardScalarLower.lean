import DifferentialGeometry.Analysis.Calculus.TimeJet.EndpointJets
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.OperatorField.Composition
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.CompleteHeatComparison
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.ConnectionDifference
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Regularity.PointwiseDerivative
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.L2JetBound
import DifferentialGeometry.Analysis.Spectral.Intrinsic.ConnectionLaplacianMaximalRegularity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.CenteredDecomposition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.InjectivityRadius
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricVariation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Cutoff.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.AllBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Solution.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.FirstDerivativeNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Invariant
import Mathlib.Topology.Order.IsLUB
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.Estimate
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Limit.Smooth
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Compactness
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.RicciFromJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Restart.SolutionBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCurvatureControl
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardInitialExistence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardSolutionRealization
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.HeatEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.Existence
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.Regularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.VectorFieldFamily
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.GaugeRecovery.FlatInteriorRicciFlowPde
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.FirstOrderPairing
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Time.FirstOrderAffineRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Galerkin.CoordinateSolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.TopOrderPermutationH4Bounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity
import DifferentialGeometry.Geometry.Neck.Scalar
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricCongr
import DifferentialGeometry.Topology.LocallyLipschitzOperations
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.FirstTermBound

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem scalar_lower_closed (S : PartialStandardSolution)
    (T : ℝ) (hT : 0 < T) (hTl : ENNReal.ofReal T < S.lifetime) :
    ∀ t ∈ Icc 0 T, ∀ x : E3, 1 ≤ metricScalarAt (S.metric t) x := by
  let Q := S.toSolutionOn
  let G := flowG Q
  have hQ : IsSolutionOn Q := S.isSolutionOn
  have hQs := smoothOfSolution Q hQ
  have hslab := (Icc_subset_lifetimeInterval_iff S.lifetime S.lifetime_pos T hT.le).mpr hTl
  have hreg (t : ℝ) (ht : t ∈ Icc 0 T) (hp : 0 < t) :
      t ∈ (lifetimeInterval S.lifetime S.lifetime_pos).regular :=
    (mem_lifetimeInterval_regular S.lifetime S.lifetime_pos t).mpr
      ⟨hp, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hTl⟩
  obtain ⟨K, hK, hRm⟩ := S.curvature_bound T hT.le hTl
  have hnorm : ∀ t ∈ Icc 0 T, ∀ x : E3,
      nablaKRm04NormSqIntrinsic Q 0 t x ≤ K ^ 2 := by
    intro t ht x
    exact (Real.sqrt_le_iff.mp (hRm t ht x)).2
  have hcut := nonempty_shi_barrier_cutoff_data_of_solution Q hQ hT hslab
    (fun t ht => hreg t ⟨ht.1.le, ht.2⟩ ht.1)
    (S.complete 0 (hslab ⟨le_rfl, hT.le⟩)) (sq_nonneg K) hnorm
  let q := fun t x => 1 - Q.scalar t x
  have hcont : ContinuousOn (fun p : ℝ × E3 => q p.1 p.2) (Icc 0 T ×ˢ univ) :=
    continuousOn_const.sub (hQ.scalarCont.mono (prod_mono hslab subset_rfl))
  have htime (t : ℝ) (ht : t ∈ Icc 0 T) (_hp : 0 < t) (x : E3) :
      DifferentiableWithinAt ℝ (fun r => q r x) (Icc 0 T) t :=
    (hQ.scalarTime ht hslab x).const_sub 1
  have hspace (t : ℝ) (_ht : t ∈ Icc 0 T) (_hp : 0 < t) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (q t) :=
    contMDiff_const.sub (scalarSmoothOfSolution Q t)
  have hinit (x : E3) : q 0 x ≤ 0 := by
    change 1 - metricScalarAt (S.metric 0) x ≤ 0
    rw [S.initial]
    exact sub_nonpos.mpr (DifferentialGeometry.RicciFlow.StandardCap.one_le_metricScalarAt x)
  have hbound : ∀ t ∈ Icc 0 T, ∀ x : E3, q t x ≤ 1 + 9 * K := by
    intro t ht x
    have hs := scalar_abs_le_rm (S.metric t) x
    have hd : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 := by
      change Module.finrank ℝ E3 = 3
      exact finrank_euclideanSpace_fin
    norm_num only [hd] at hs
    change |metricScalarAt (S.metric t) x| ≤
      9 * Real.sqrt (normSq0S (S.metric t) x 4 (metricRm04 (S.metric t) x)) at hs
    have hr := hRm t ht x
    have hneg := neg_le_abs (metricScalarAt (S.metric t) x)
    change 1 - metricScalarAt (S.metric t) x ≤ _
    nlinarith only [hs, hr, hneg]
  have hheat : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : E3,
      parabolicOperatorWithDrift G T (fun _ _ => 0) q t x ≤ 0 := by
    intro t ht hp x
    have hevolution := hQs.scalarEvolution G (fun _ => rfl) (fun _ => rfl)
      ⟨t, hreg t ht hp⟩ x
    have hd : derivWithin (fun r => Q.scalar r x) (Icc 0 T) t =
        laplacianAt G t (Q.scalar t) x +
          2 * normSq0S (Q.family.metric t) x 2 (Q.ricci t x) :=
      (hevolution.hasDerivAt
        ((lifetimeInterval S.lifetime S.lifetime_pos).regular_mem_nhds (hreg t ht hp))).hasDerivWithinAt.derivWithin
          ((uniqueDiffOn_Icc hT) t ht)
    have hpq := parabolic_const_sub G T (fun _ _ => 0) Q.scalar 1 t x
      ((uniqueDiffOn_Icc hT) t ht) (hQ.scalarTime ht hslab x)
      (fun y => (scalarSmoothOfSolution Q t).mdifferentiableAt (by simp))
      (gradientFun_mdiffAt (G.metric t) (scalarSmoothOfSolution Q t) x)
    change parabolicOperatorWithDrift G T (fun _ _ => 0) (fun r y => 1 - Q.scalar r y) t x ≤ 0
    rw [hpq, parabolicOperatorWithDrift_eq, hd, heatOperatorWithDrift_zero_drift]
    have hn := normSq0S_nonneg (Q.family.metric t) x 2 (Q.ricci t x)
    change -(laplacianAt G t (Q.scalar t) x + 2 * _ - laplacianAt G t (Q.scalar t) x) ≤ 0
    linarith only [hn]
  have hb := DifferentialGeometry.Analysis.nonpositive_of_heat_subsolution_and_cutoffs G T hT q
    (1 + 9 * K) hcont htime hspace hinit hbound hheat hcut
  intro t ht x
  exact sub_nonpos.mp (hb t ht x)

theorem PartialStandardSolution.one_le_scalar (S : PartialStandardSolution)
    (t : ℝ) (ht : t ∈ S.domain) (x : E3) : 1 ≤ metricScalarAt (S.metric t) x := by
  have htime := (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t).mp ht
  by_cases hp : 0 < t
  · exact scalar_lower_closed S t hp htime.2 t ⟨hp.le, le_rfl⟩ x
  · have hz : t = 0 := le_antisymm (le_of_not_gt hp) htime.1
    rw [hz, S.initial]
    exact DifferentialGeometry.RicciFlow.StandardCap.one_le_metricScalarAt x
end DifferentialGeometry.RicciFlow
