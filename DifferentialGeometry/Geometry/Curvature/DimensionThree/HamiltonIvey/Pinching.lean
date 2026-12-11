module

public import DifferentialGeometry.Geometry.Curvature.HamiltonIveyRegion
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRicciShift
public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBoundScaling
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalScalarBounds
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.ExteriorSpectrum

public section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem scalar_ge_of_not_sectionalBoundedBelow
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ E = 3) {a s Λ : ℝ}
    (hs : 0 < s) (hsa : s < a)
    (hHI : (metricScalarAt g x, 2 * leastCurvatureOperatorEigenvalueAt g x
      (metricAlgebraicCurvatureTensorAt g x)) ∈ fixedHamiltonIveyRegion a)
    (hΛ : Real.exp 3 ≤ 2 * Λ)
    (hnot : ¬ SectionalBoundedBelowAt (scaleMetric s⁻¹ (inv_pos.mpr hs) g) x (-Λ)) :
    2 * Λ * (Real.log (2 * Λ) - 3) ≤
      metricScalarAt (scaleMetric s⁻¹ (inv_pos.mpr hs) g) x := by
  let : IsManifold I 3 M := IsManifold.of_le (n := ∞) (by decide)
  obtain ⟨B, hB⟩ := exists_orthonormalBasisAt g x (by
    change Module.finrank ℝ E = 3
    exact hdim)
  have hΛpos : 0 < 2 * Λ := lt_of_lt_of_le (Real.exp_pos 3) hΛ
  have hnotg : ¬ SectionalBoundedBelowAt g x (-(Λ / s)) := by
    intro hsec
    apply hnot
    have hscale := hsec.scaleMetric s⁻¹ (inv_pos.mpr hs)
    have heq : -(Λ / s) / s⁻¹ = -Λ := by field_simp [hs.ne']
    simpa only [heq] using hscale
  have hlam : Λ / s < -leastCurvatureOperatorEigenvalueAt g x
      (metricAlgebraicCurvatureTensorAt g x) := by
    by_contra hle
    rw [not_lt] at hle
    apply hnotg
    rw [sectionalBoundedBelowAt_iff_curvatureOperatorLowerBoundAt hdim]
    exact (curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le
      B hB).mpr hle
  set lam := leastCurvatureOperatorEigenvalueAt g x (metricAlgebraicCurvatureTensorAt g x)
  set X : ℝ := -(2 * lam) with hX
  have hXpos : 0 < X := by
    have hΛs : 0 < Λ / s := div_pos (by linarith [Real.exp_pos 3]) hs
    rw [hX]
    linarith
  have hbar : fixedHamiltonIveyBarrier a X ≤ metricScalarAt g x := by
    change 0 ≤ 2 * lam ∨ fixedHamiltonIveyBarrier a (-(2 * lam)) ≤ metricScalarAt g x at hHI
    rcases hHI with hnonneg | hbar
    · have hneg : 2 * lam < 0 := by
        rw [hX] at hXpos
        linarith
      exact absurd hnonneg (not_le.mpr hneg)
    · simpa only [hX] using hbar
  have hX1 : 2 * Λ / s < X := by
    have h2 : 2 * (Λ / s) < 2 * (-lam) := by linarith
    rw [hX]
    calc 2 * Λ / s = 2 * (Λ / s) := by ring
      _ < 2 * (-lam) := h2
      _ = -(2 * lam) := by ring
  have hX2 : 2 * Λ < s * X := by
    have hmul := mul_lt_mul_of_pos_left hX1 hs
    calc 2 * Λ = s * (2 * Λ / s) := by field_simp [hs.ne']
      _ < s * X := hmul
  have hlog2 : 3 ≤ Real.log (2 * Λ) := (Real.le_log_iff_exp_le hΛpos).mpr hΛ
  have hlogX : Real.log (2 * Λ) ≤ Real.log (a * X) := by
    apply Real.log_le_log hΛpos
    calc 2 * Λ ≤ s * X := hX2.le
      _ ≤ a * X := (mul_lt_mul_of_pos_right hsa hXpos).le
  have hsc : metricScalarAt (scaleMetric s⁻¹ (inv_pos.mpr hs) g) x =
      s * metricScalarAt g x := by
    rw [metricScalarAt_scaleMetric, inv_inv]
  rw [hsc]
  have hfac : 0 ≤ Real.log (a * X) - 3 := by linarith
  calc 2 * Λ * (Real.log (2 * Λ) - 3)
      ≤ (s * X) * (Real.log (a * X) - 3) := by
        apply mul_le_mul hX2.le (by linarith) (by linarith)
        exact (mul_pos hs hXpos).le
    _ = s * (X * (Real.log (a * X) - 3)) := by ring
    _ ≤ s * metricScalarAt g x := mul_le_mul_of_nonneg_left hbar hs.le

theorem sqrt_normSq_rm_le_of_pinching_and_scalar_bound
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 3)
    {a₀ t u s b CR : ℝ} (ha₀ : 0 ≤ a₀) (ht : 0 < t) (hu : t / 2 ≤ u) (hs : 0 < s)
    (hsb : s ≤ b * Real.sqrt t) (hCR : 0 ≤ CR)
    (hHI : (metricScalarAt g x, 2 * leastCurvatureOperatorEigenvalueAt g x
      (metricAlgebraicCurvatureTensorAt g x)) ∈ fixedHamiltonIveyRegion (a₀ + u))
    (hscalar : metricScalarAt g x ≤ CR / s ^ 2) :
    Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤
      2 * Real.sqrt 3 * (CR / 2 + max CR (2 * Real.exp 4 * b ^ 2)) / s ^ 2 := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold I 3 M := IsManifold.of_le (n := ∞) (by decide)
  have hs2 : 0 < s ^ 2 := pow_pos hs 2
  have ht2 : 0 < t / 2 := by linarith
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = CR / s ^ 2 := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max B (Real.exp 4 / (t / 2)) := ⟨_, rfl⟩
  rw [← hBdef] at hscalar
  have hB : 0 ≤ B := by
    rw [hBdef]
    exact div_nonneg hCR hs2.le
  have hK : 0 ≤ K := by
    rw [hKdef]
    exact (div_pos (Real.exp_pos 4) ht2).le.trans (le_max_right _ _)
  obtain ⟨e, he⟩ := exists_orthonormalBasisAt g x (by
    change Module.finrank ℝ E = 3
    exact hdim)
  let T := metricAlgebraicCurvatureTensorAt g x
  have hneg : -(2 * leastCurvatureOperatorEigenvalueAt g x T) ≤ K := by
    rw [hKdef]
    exact neg_le_max_of_mem_fixedHamiltonIveyRegion ht2 (by linarith) hHI hscalar
  rw [leastCurvatureOperatorEigenvalueAt_eq_sectionalMin g x e he T] at hneg
  have htrace : metricScalarAt g x =
      2 * ∑ i : Fin 3, orderedSectionalCurvaturesAt x e T i := by
    rw [← traceNormalizedMetricCurvatureOperatorMatrixAt_trace_eq_metricScalarAt g x e he,
      traceNormalizedMetricCurvatureOperatorMatrixAt,
      DifferentialGeometry.Geometry.Curvature.DimensionThree.traceNormalizedCurvatureOperatorMatrixAt,
      traceNormalizedCurvatureOperatorMatrix3_trace,
      curvatureOperatorMatrixAt_trace_eq_sum_orderedSectionalCurvaturesAt]
  rw [Fin.sum_univ_three] at htrace
  have hanti := orderedSectionalCurvaturesAt_antitone x e T
  have hlower (i : Fin 3) : -K / 2 ≤ orderedSectionalCurvaturesAt x e T i := by
    have hi := hanti (show i ≤ 2 by omega)
    linarith
  let U : ℝ := B / 2 + K
  have heigen (i : Fin 3) : |orderedSectionalCurvaturesAt x e T i| ≤ U := by
    have hi := hanti (Fin.zero_le i)
    have h1 := hlower 1
    have h2 := hlower 2
    have hi0 := hlower i
    rw [abs_le]
    dsimp only [U]
    constructor <;> linarith
  have hsquare (i : Fin 3) : orderedSectionalCurvaturesAt x e T i ^ 2 ≤ U ^ 2 := by
    have hi := heigen i
    nlinarith [sq_abs (orderedSectionalCurvaturesAt x e T i),
      abs_nonneg (orderedSectionalCurvaturesAt x e T i)]
  have hnorm : normSq0S g x 4 (metricRm04At g x) ≤ 12 * U ^ 2 := by
    change normSq0S g x 4 (T : Tensor04At (I := I) (M := M) x) ≤ _
    rw [normSq0S_eq_four_mul_sum_sq_orderedSectionalCurvaturesAt g x e he T,
      Fin.sum_univ_three]
    linarith [hsquare 0, hsquare 1, hsquare 2]
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hthree : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hfactor : (12 : ℝ) * U ^ 2 = (2 * Real.sqrt 3 * U) ^ 2 := by
    nlinarith [hthree]
  have hbase : Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ 2 * Real.sqrt 3 * U := by
    calc
      Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ Real.sqrt (12 * U ^ 2) :=
        Real.sqrt_le_sqrt hnorm
      _ = 2 * Real.sqrt 3 * U := by
        rw [hfactor]
        exact Real.sqrt_sq (by positivity)
  have hsq : s ^ 2 ≤ b ^ 2 * t := by
    nlinarith [Real.sq_sqrt ht.le, Real.sqrt_nonneg t]
  have hexp : Real.exp 4 / (t / 2) ≤ (2 * Real.exp 4 * b ^ 2) / s ^ 2 := by
    apply (div_le_div_iff₀ ht2 hs2).mpr
    nlinarith [Real.exp_pos (4 : ℝ)]
  have hmax : K ≤ max CR (2 * Real.exp 4 * b ^ 2) / s ^ 2 := by
    rw [hKdef, hBdef]
    apply max_le
    · exact div_le_div_of_nonneg_right (le_max_left _ _) hs2.le
    · exact hexp.trans (div_le_div_of_nonneg_right (le_max_right _ _) hs2.le)
  refine hbase.trans ?_
  calc
    2 * Real.sqrt 3 * U ≤ 2 * Real.sqrt 3 * (CR / s ^ 2 / 2 +
        max CR (2 * Real.exp 4 * b ^ 2) / s ^ 2) :=
      mul_le_mul_of_nonneg_left (by dsimp only [U]; rw [← hBdef]; linarith) (by positivity)
    _ = _ := by ring

end DifferentialGeometry.Geometry.Curvature.DimensionThree
