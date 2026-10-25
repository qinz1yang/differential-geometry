import DifferentialGeometry.Geometry.Comparison.HopfRinow.GeodesicSpeedBound
import DifferentialGeometry.Geometry.Collapse.SublevelCore.ScaledMinimizingDirections

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem isGeodesic_scaleMetric_of_isGeodesic
    (c : ℝ) (hc : 0 < c) {g : SmoothRiemannianMetric I M} {γ : ℝ → M}
    (hγ : IsGeodesic (I := I) g γ) :
    IsGeodesic (I := I) (scaleMetric (I := I) c hc g) γ := by
  unfold IsGeodesic HasGeodesicEquationAt at hγ ⊢
  simpa only [Collapse.chartChristoffelContraction_scaleMetric (I := I) c hc g] using hγ

variable [I.Boundaryless]

theorem exists_scale_geodesic_speed_lt
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hgeo : IsGeodesic (I := I) g γ) :
    ∃ c₀ > 0, ∀ c (hc : 0 < c), c ≤ c₀ →
      IsGeodesic (I := I) (scaleMetric c hc g) γ ∧
      ∃ L, 0 < L ∧ L < 1 ∧ ∀ s,
        (scaleMetric c hc g).inner (γ s)
          (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) ≤ L ^ 2 := by
  have hC1 : ContMDiff 𝓘(ℝ, ℝ) I 1 γ := hsm.of_le (by simp)
  have hspeed : ∀ s : ℝ,
      g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) =
        g.inner (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) :=
    fun s => DifferentialGeometry.Geometry.Riemannian.HopfRinow.geodesic_speed_constant
      g hgeo hC1 s 0
  let B := g.inner (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1)
  have hB0 : 0 ≤ B := DifferentialGeometry.metric_inner_self_nonneg g (γ 0) _
  refine ⟨1 / (4 * (B + 1)), by positivity, ?_⟩
  intro c hc hcle
  refine ⟨isGeodesic_scaleMetric_of_isGeodesic (I := I) c hc hgeo,
    1 / 2, by norm_num, by norm_num, fun s => ?_⟩
  have hcle' : c * (B + 1) ≤ 1 / 4 := by
    calc
      c * (B + 1) ≤ (1 / (4 * (B + 1))) * (B + 1) :=
        mul_le_mul_of_nonneg_right hcle (by positivity)
      _ = 1 / 4 := by field_simp
  have hcB : c * B ≤ 1 / 4 := by nlinarith [hcle', hB0]
  rw [scaleMetric_inner, hspeed s]
  norm_num
  exact hcB

end DifferentialGeometry.Geometry.Riemannian.Geodesic
