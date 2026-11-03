module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.LocalCurvatureInjectivity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientLocalCurvatureDerivatives
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticShrinkerBlowdown
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceInjectivity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalPoleCenters

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance BackwardSliceCompactness.compactnessTopology : TopologicalSpace F.M := F.topology
local instance BackwardSliceCompactness.compactnessCharted : ChartedSpace H F.M := F.charted
local instance BackwardSliceCompactness.compactnessSmooth : IsManifold I ∞ F.M := F.smooth
private local instance compactnessT2 : T2Space F.M := F.t2
private local instance compactnessSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem backwardSliceApproximateMetricCompactness_of_redLength_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {A : ℝ} (hbase : ∀ i, redLength F.S 0 p (q i) (tau i) ≤ A) :
    backwardSliceApproximateMetricCompactness F hF tau htau q := by
  let X := backwardSliceSequence F tau htau q
  have hcomplete := backwardSliceSequence_complete F hF tau htau q
  have hconnected := backwardSliceSequence_connected F hF tau htau q
  obtain ⟨phi, hphi, hpair⟩ :=
    exists_subsequence_pairwise_metric_approximation_of_local_curvature_injectivity_on_balls X
      hcomplete hconnected
      (fun R hR m => by
        let K := 1 + (Module.finrank ℝ E : ℝ) ^ 2 *
          (3 * (Real.sqrt A + Real.sqrt 3 / 2 * (R + 1)) ^ 2)
        have hK : 0 ≤ K := by
          dsimp only [K]
          exact add_nonneg (by norm_num)
            (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))
        refine ⟨shiLocalUniformBound (Module.finrank ℝ E) m K (Real.sqrt K) * K,
          mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hK, Eventually.of_forall ?_⟩
        intro i x hx
        exact curvDerivNorm_le_of_rescaled_distance_le F hF p (q i) x (htau i) hR.le (hbase i) hx m)
      (fun R hR => by
        obtain ⟨eta, heta, hbound⟩ :=
          exists_backwardSliceSequence_injRadius_bound F hF p tau htau q hbase hR.le
        exact ⟨eta, heta, Eventually.of_forall hbound⟩)
  exact ⟨phi, hphi, HasPairwiseApproximateIsometries.of_partial_metric_approximations (X.subseq phi)
    (fun k => properMetricOn (X.obj (phi k)) (hcomplete.complete (phi k)) (hconnected (phi k)))
    hpair⟩

theorem exists_backward_slice_centers_with_approximate_metric_compactness
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) :
    ∃ q : ℕ → F.M,
      (∀ i, redLength F.S 0 p (q i) (tau i) ≤ (Module.finrank ℝ E : ℝ) / 2) ∧
      backwardSliceApproximateMetricCompactness F hF tau htau q := by
  classical
  choose q hq using fun i => exists_redLength_le_half_finrank_of_ancient F hF p (htau i)
  exact ⟨q, hq, backwardSliceApproximateMetricCompactness_of_redLength_le F hF p tau htau q hq⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
