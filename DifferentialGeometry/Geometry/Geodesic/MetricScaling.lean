import DifferentialGeometry.Geometry.Comparison.HopfRinow.GeodesicSpeedBound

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

private theorem chartGramMatrix_scaleMetric
    (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (x₀ x : M) :
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
        (scaleMetric (I := I) c hc g) x₀ x =
      c • DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x₀ x := by
  ext i j
  simp [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, scaleMetric_inner]

private theorem chartInvGramMatrix_scaleMetric
    (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (x₀ x : M) :
    chartInvGramMatrix (I := I) (scaleMetric (I := I) c hc g) x₀ x =
      c⁻¹ • chartInvGramMatrix (I := I) g x₀ x := by
  let A := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x₀ x
  have hc₀ : c ≠ 0 := ne_of_gt hc
  change (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
    (scaleMetric (I := I) c hc g) x₀ x)⁻¹ = c⁻¹ • A⁻¹
  rw [chartGramMatrix_scaleMetric (I := I) c hc g x₀ x]
  by_cases hA : IsUnit A.det
  · let : Invertible c := invertibleOfNonzero hc₀
    simpa only [invOf_eq_inv] using Matrix.inv_smul A c hA
  · have hscaled : ¬IsUnit (c • A).det := by
      simpa [Matrix.det_smul, isUnit_iff_ne_zero, hc₀] using hA
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hscaled,
      Matrix.nonsing_inv_apply_not_isUnit _ hA, smul_zero]

private theorem partialDeriv_const_mul_ne
    (c : ℝ) (hc : c ≠ 0) (u : E → ℝ)
    (i : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (fun z => c * u z) y =
      c * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i u y := by
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  by_cases hu : DifferentiableAt ℝ u y
  · rw [fderiv_const_mul hu c]
    simp
  · have hcu : ¬DifferentiableAt ℝ (fun z => c * u z) y := by
      intro h
      have hinv : DifferentiableAt ℝ (fun z => c⁻¹ * (c * u z)) y := h.const_mul c⁻¹
      have heq : (fun z => c⁻¹ * (c * u z)) = u := by
        funext z
        field_simp [hc]
      exact hu (by simpa only [heq] using hinv)
    rw [fderiv_zero_of_not_differentiableAt hu,
      fderiv_zero_of_not_differentiableAt hcu]
    simp

private theorem chartGramOnE_scaleMetric
    (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :
    chartGramOnE (I := I) (scaleMetric (I := I) c hc g) x₀ i j =
      fun y => c * chartGramOnE (I := I) g x₀ i j y := by
  funext y
  simp [chartGramOnE, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
    scaleMetric_inner]

private theorem chartChristoffel_scaleMetric
    (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (x₀ : M) (i j k : Fin (Module.finrank ℝ E)) (y : E) :
    chartChristoffel (I := I) (scaleMetric (I := I) c hc g) x₀ i j k y =
      chartChristoffel (I := I) g x₀ i j k y := by
  classical
  have hc₀ : c ≠ 0 := ne_of_gt hc
  rw [chartChristoffel_def, chartChristoffel_def]
  apply congrArg ((1 / 2 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro l _
  rw [chartInvGramMatrix_scaleMetric (I := I) c hc g]
  rw [chartGramOnE_scaleMetric (I := I) c hc g x₀ l j,
    chartGramOnE_scaleMetric (I := I) c hc g x₀ l i,
    chartGramOnE_scaleMetric (I := I) c hc g x₀ i j]
  rw [partialDeriv_const_mul_ne c hc₀,
    partialDeriv_const_mul_ne c hc₀,
    partialDeriv_const_mul_ne c hc₀]
  simp only [Matrix.smul_apply, smul_eq_mul]
  field_simp [hc₀]

private theorem chartChristoffelContraction_scaleMetric
    (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (x₀ : M) (v w y : E) :
    chartChristoffelContraction (I := I) (scaleMetric (I := I) c hc g) x₀ v w y =
      chartChristoffelContraction (I := I) g x₀ v w y := by
  classical
  unfold chartChristoffelContraction
  simp_rw [chartChristoffel_scaleMetric (I := I) c hc g]

private theorem isGeodesic_scaleMetric_of_isGeodesic
    (c : ℝ) (hc : 0 < c) {g : SmoothRiemannianMetric I M} {γ : ℝ → M}
    (hγ : IsGeodesic (I := I) g γ) :
    IsGeodesic (I := I) (scaleMetric (I := I) c hc g) γ := by
  unfold IsGeodesic HasGeodesicEquationAt at hγ ⊢
  simpa only [chartChristoffelContraction_scaleMetric (I := I) c hc g] using hγ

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
