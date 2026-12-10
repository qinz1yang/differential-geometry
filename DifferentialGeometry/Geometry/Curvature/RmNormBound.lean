module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalScalarBounds
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.ExteriorSpectrum

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem metricScalarAt_eq_two_mul_sum_orderedSectionalCurvaturesAt
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : OrthonormalBasisAt g x basis) :
    metricScalarAt g x =
      2 * ∑ i : Fin 3,
        orderedSectionalCurvaturesAt x basis (metricAlgebraicCurvatureTensorAt g x) i := by
  have htrace := traceNormalizedMetricCurvatureOperatorMatrixAt_trace_eq_metricScalarAt
    g x basis horth
  calc
    metricScalarAt g x =
        (traceNormalizedMetricCurvatureOperatorMatrixAt g x basis).trace := htrace.symm
    _ = (2 • curvatureOperatorMatrixAt x basis (metricAlgebraicCurvatureTensorAt g x)).trace := rfl
    _ = 2 * (curvatureOperatorMatrixAt x basis (metricAlgebraicCurvatureTensorAt g x)).trace := by
      rw [Matrix.trace_smul]
      norm_num
    _ = 2 * ∑ i : Fin 3,
        orderedSectionalCurvaturesAt x basis (metricAlgebraicCurvatureTensorAt g x) i := by
      rw [curvatureOperatorMatrixAt_trace_eq_sum_orderedSectionalCurvaturesAt]

private theorem sqrt_normSq0S_le_of_curvatureOperatorLowerBound_scalar_upper
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 3)
    {k B : ℝ} (hk : 0 ≤ k)
    (hanc : curvatureOperatorLowerBoundAt g x (metricAlgebraicCurvatureTensorAt g x) k)
    (hR : metricScalarAt g x ≤ B) :
    Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤
      2 * Real.sqrt 3 * (max B 0 / 2 + 2 * k) := by
  have hdimT : Module.finrank ℝ (TangentSpace I x) = 3 := by
    calc Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
      _ = 3 := hdim
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt g x hdimT
  let A := metricAlgebraicCurvatureTensorAt g x
  have hmin := (curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le g basis horth).mp hanc
  have hanti := orderedSectionalCurvaturesAt_antitone x basis A
  have hlower (i : Fin 3) : -k ≤ orderedSectionalCurvaturesAt x basis A i := by
    have hi := hanti (show i ≤ 2 by omega)
    linarith
  have htrace : metricScalarAt g x =
      2 * ∑ i : Fin 3, orderedSectionalCurvaturesAt x basis A i := by
    simpa only [A] using metricScalarAt_eq_two_mul_sum_orderedSectionalCurvaturesAt g x basis horth
  rw [Fin.sum_univ_three] at htrace
  let U : ℝ := max B 0 / 2 + 2 * k
  have hB : 0 ≤ max B 0 := le_max_right _ _
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hscalar : metricScalarAt g x ≤ max B 0 := hR.trans (le_max_left _ _)
  have heigen (i : Fin 3) : |orderedSectionalCurvaturesAt x basis A i| ≤ U := by
    have hi := hanti (Fin.zero_le i)
    have hi0 := hlower i
    have h1 := hlower 1
    have h2 := hlower 2
    rw [abs_le]
    dsimp only [U]
    constructor <;> linarith
  have hsquare (i : Fin 3) : orderedSectionalCurvaturesAt x basis A i ^ 2 ≤ U ^ 2 := by
    have hi := heigen i
    nlinarith [sq_abs (orderedSectionalCurvaturesAt x basis A i),
      abs_nonneg (orderedSectionalCurvaturesAt x basis A i)]
  have hnorm : normSq0S g x 4 (metricRm04At g x) ≤ 12 * U ^ 2 := by
    change normSq0S g x 4 (A : Tensor04At (I := I) (M := M) x) ≤ _
    rw [normSq0S_eq_four_mul_sum_sq_orderedSectionalCurvaturesAt g x basis horth A,
      Fin.sum_univ_three]
    linarith [hsquare 0, hsquare 1, hsquare 2]
  have hthree : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hfactor : (12 : ℝ) * U ^ 2 = (2 * Real.sqrt 3 * U) ^ 2 := by
    nlinarith [hthree]
  calc
    Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ Real.sqrt (12 * U ^ 2) :=
      Real.sqrt_le_sqrt hnorm
    _ = 2 * Real.sqrt 3 * U := by
      rw [hfactor]
      exact Real.sqrt_sq (by positivity)

theorem sqrt_rmNormSq_le_mul_max_scalar_one_of_phiAlmostNonnegative
    {g : SmoothRiemannianMetric I M} {x : M} {Phi : ℝ → ℝ}
    (hmono : Monotone Phi) (hpos : ∀ v : ℝ, 0 < Phi v)
    (hquot : Phi (max (metricScalarAt g x) 1) ≤
      Phi 1 * max (metricScalarAt g x) 1)
    (hanc : curvatureOperatorLowerBoundAt g x
      (metricAlgebraicCurvatureTensorAt g x) (Phi (metricScalarAt g x)))
    (hdim : Module.finrank ℝ E = 3) :
    Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤
      4 * Real.sqrt 3 * (1 + Phi 1 + Phi 0) * max (metricScalarAt g x) 1 := by
  let s := metricScalarAt g x
  have hk : 0 ≤ Phi s := (hpos s).le
  have hnorm := sqrt_normSq0S_le_of_curvatureOperatorLowerBound_scalar_upper
    g x hdim hk hanc le_rfl
  have hmono' : Phi s ≤ Phi (max s 1) := hmono (le_max_left s 1)
  have hPhi : Phi s ≤ Phi 1 * max s 1 := hmono'.trans hquot
  have hmax0 : max s 0 ≤ max s 1 := max_le_max le_rfl zero_le_one
  have hmax1 : 1 ≤ max s 1 := le_max_right s 1
  have hphi0 := hpos 0
  have hmain : max s 0 / 2 + 2 * Phi s ≤
      2 * (1 + Phi 1 + Phi 0) * max s 1 := by
    nlinarith [hPhi, hmax0, hmax1, hphi0]
  calc
    Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤
        2 * Real.sqrt 3 * (max s 0 / 2 + 2 * Phi s) := hnorm
    _ ≤ 2 * Real.sqrt 3 * (2 * (1 + Phi 1 + Phi 0) * max s 1) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = 4 * Real.sqrt 3 * (1 + Phi 1 + Phi 0) * max (metricScalarAt g x) 1 := by
      dsimp only [s]
      ring

end DifferentialGeometry.Geometry.Curvature
