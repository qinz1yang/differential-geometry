import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyParameterRefinement
import DifferentialGeometry.Geometry.Fibration.CircleGramExternalApplications
import DifferentialGeometry.Geometry.Fibration.EdgeZeroComparisonApplications
import DifferentialGeometry.Geometry.Fibration.ZeroConstantComparison
import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyRowTolerances
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.LocalChartFamilyToleranceParameters

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] instMetricN_FAM2b

attribute [local instance] instChartedN_FAM2b

attribute [local instance] instMetricC_FAM2b

theorem exists_c14_staged_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ → ℝ)
    (hA : ∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v) (t : LocalChartFamilyTolerances) :
    ∃ P : LocalChartFamilyParameters, P.toLocalChartFamilyTolerances = t ∧ slimZeroComparisonToleranceBounds.Meets P ∧
      edgeComparisonToleranceBounds.Meets P ∧ circleZeroComparisonToleranceBounds.Meets P ∧
      ∀ (X : ℕ → Type) [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
        [∀ i, IsManifold 𝓘(ℝ, E3) ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E3) (X i))
        (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
        (α : ℕ → ℝ), Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * firstVolumeScale (g i) p (α i)⁻¹) ≤
          curvatureRadius (g i) p) →
        (∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
          ∀ C, 0 < C → C < α i → ∀ k ≤ K,
          ∀ y ∈ riemannianBallOf (g i) p (C * firstVolumeScale (g i) p v),
            curvatureDerivativeNorm (g i) k y ≤
              A C v * (firstVolumeScale (g i) p v ^ (k + 2))⁻¹) →
        (∀ i, ManifoldOrientation (𝓡 3) (X i) 3) →
      ∃ V : ℝ, P.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < P.δ' ∧
        400 * V < c14Lmax c14RowsRq P V ∧
        slimZeroComparisonToleranceBounds.Lmax P V ≤ c14Lmax c14RowsRq P V ∧
        edgeComparisonToleranceBounds.Lmax P V ≤ c14Lmax c14RowsRq P V ∧
        circleZeroComparisonToleranceBounds.Lmax P V ≤ c14Lmax c14RowsRq P V ∧
        ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ∃ hρpos : ∀ p, 0 < ρ p,
        (∀ p, firstVolumeScale (g i) p P.w / 2 < ρ p ∧
          ρ p < 2 * firstVolumeScale (g i) p (P.w / (2 * (1 + 2 * P.Λ⁻¹) ^ 3))) ∧
        Nonempty (LocalChartFamilyWithZeroCurvatureAndEdgeSections (X i) (g i) (hmetric i) ρ hρpos P.Λ P.β P.Δ P.σs K
          P.σc P.μ P.b P.s P.b' P.s' P.ε P.γc P.βc (c14Lmax c14RowsRq P V) P.τ P.γ δ P.εr
          P.e P.T V P.vs P.ζ P.Λz) := by
  obtain ⟨P, hPt, hM, h⟩ := exists_c14_staged_assignment K hK A hA t c14RowsRq
  refine ⟨P, hPt, hM.inf_left, hM.inf_right.inf_left, hM.inf_right.inf_right, ?_⟩
  intro X _ _ _ _ g hmetric α hα hstand hder hor
  obtain ⟨V, hTV, δ, hδ, hδδ', h400, hL, hev⟩ := h X g hmetric α hα hstand hder hor
  refine ⟨V, hTV, δ, hδ, hδδ', h400, (LocalChartFamilyToleranceBounds.inf_Lmax_left _ _ P V).trans hL,
    ((LocalChartFamilyToleranceBounds.inf_Lmax_left _ _ P V).trans
      (LocalChartFamilyToleranceBounds.inf_Lmax_right _ _ P V)).trans hL,
    ((LocalChartFamilyToleranceBounds.inf_Lmax_right _ _ P V).trans
      (LocalChartFamilyToleranceBounds.inf_Lmax_right _ _ P V)).trans hL, hev⟩

end DifferentialGeometry.Geometry.Collapse
