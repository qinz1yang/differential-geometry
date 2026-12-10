module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyRowTolerances
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.LocalChartFamilyToleranceParameters

public section


set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] Collapse.LocalChartAtlas.instMetricSpaceNTolerances

attribute [local instance] Collapse.LocalChartAtlas.instChartedSpaceNTolerances

attribute [local instance] Collapse.LocalChartAtlas.instMetricSpaceCTolerances

theorem exists_c14_staged_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ → ℝ)
    (hA : ∀ C v, 0 < C → 0 < v → v < 4 * Real.pi / 3 → 0 < A C v) (t : Collapse.LocalChartFamilyTolerances) :
    ∃ P : Collapse.LocalChartFamilyParameters, P.toLocalChartFamilyTolerances = t ∧ Collapse.slimZeroComparisonToleranceBounds.Meets P ∧
      Collapse.edgeComparisonToleranceBounds.Meets P ∧ Collapse.circleZeroComparisonToleranceBounds.Meets P ∧
      ∀ (X : ℕ → Type) [∀ i, MetricSpace (X i)] [∀ i, ChartedSpace E3 (X i)]
        [∀ i, IsManifold 𝓘(ℝ, E3) ∞ (X i)] [∀ i, CompactSpace (X i)]
        (g : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E3) (X i))
        (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
        (α : ℕ → ℝ), Tendsto α atTop atTop →
        (∀ i (p : X i), ENNReal.ofReal (α i * Comparison.Volume.firstVolumeScale (g i) p (α i)⁻¹) ≤
          CurvatureRadius.curvatureRadius (g i) p) →
        (∀ i (p : X i) v, 0 < v → v < 4 * Real.pi / 3 → (α i)⁻¹ ≤ v →
          ∀ C, 0 < C → C < α i → ∀ k ≤ K,
          ∀ y ∈ riemannianBallOf (g i) p (C * Comparison.Volume.firstVolumeScale (g i) p v),
            curvatureDerivativeNorm (g i) k y ≤
              A C v * (Comparison.Volume.firstVolumeScale (g i) p v ^ (k + 2))⁻¹) →
        (∀ i, ManifoldOrientation (𝓡 3) (X i) 3) →
      ∃ V : ℝ, P.T ≤ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ < P.δ' ∧
        400 * V < Collapse.c14Lmax Collapse.c14RowsRq P V ∧
        Collapse.slimZeroComparisonToleranceBounds.Lmax P V ≤ Collapse.c14Lmax Collapse.c14RowsRq P V ∧
        Collapse.edgeComparisonToleranceBounds.Lmax P V ≤ Collapse.c14Lmax Collapse.c14RowsRq P V ∧
        Collapse.circleZeroComparisonToleranceBounds.Lmax P V ≤ Collapse.c14Lmax Collapse.c14RowsRq P V ∧
        ∀ᶠ i in atTop, ∃ ρ : X i → ℝ, ∃ hρpos : ∀ p, 0 < ρ p,
        (∀ p, Comparison.Volume.firstVolumeScale (g i) p P.w / 2 < ρ p ∧
          ρ p < 2 * Comparison.Volume.firstVolumeScale (g i) p (P.w / (2 * (1 + 2 * P.Λ⁻¹) ^ 3))) ∧
        Nonempty (Collapse.LocalChartFamilyWithZeroCurvatureAndEdgeSections (X i) (g i) (hmetric i) ρ hρpos P.Λ P.β P.Δ P.σs K
          P.σc P.μ P.b P.s P.b' P.s' P.ε P.γc P.βc (Collapse.c14Lmax Collapse.c14RowsRq P V) P.τ P.γ δ P.εr
          P.e P.T V P.vs P.ζ P.Λz) := by
  obtain ⟨P, hPt, hM, h⟩ := exists_c14_staged_assignment K hK A hA t Collapse.c14RowsRq
  refine ⟨P, hPt, hM.inf_left, hM.inf_right.inf_left, hM.inf_right.inf_right, ?_⟩
  intro X _ _ _ _ g hmetric α hα hstand hder hor
  obtain ⟨V, hTV, δ, hδ, hδδ', h400, hL, hev⟩ := h X g hmetric α hα hstand hder hor
  refine ⟨V, hTV, δ, hδ, hδδ', h400, (Collapse.LocalChartFamilyToleranceBounds.inf_Lmax_left _ _ P V).trans hL,
    ((Collapse.LocalChartFamilyToleranceBounds.inf_Lmax_left _ _ P V).trans
      (Collapse.LocalChartFamilyToleranceBounds.inf_Lmax_right _ _ P V)).trans hL,
    ((Collapse.LocalChartFamilyToleranceBounds.inf_Lmax_right _ _ P V).trans
      (Collapse.LocalChartFamilyToleranceBounds.inf_Lmax_right _ _ P V)).trans hL, hev⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport
