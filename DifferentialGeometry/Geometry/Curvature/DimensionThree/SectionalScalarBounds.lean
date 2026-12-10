module

public import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Positivity
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRicciShift
public import DifferentialGeometry.Geometry.Curvature.ScalarSectional
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Curvature.TraceNormalizedOperator

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Comparison
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

theorem sum_sq_entries_eq_sum_sq_eigenvalues
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) :
    ∑ i : Fin 3, ∑ j : Fin 3, A i j * A i j =
      ∑ i : Fin 3, hA.eigenvalues i ^ 2 := by
  classical
  let U : Matrix (Fin 3) (Fin 3) ℝ := hA.eigenvectorUnitary
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * D * star U := by
    conv_lhs => rw [hA.spectral_theorem]
    simp [U, D]
  have hsymm (i j : Fin 3) : A j i = A i j := by
    have h := congrFun (congrFun hA j) i
    simpa [Matrix.conjTranspose_apply] using h.symm
  have htrace : Matrix.trace (A * A) = ∑ i : Fin 3, ∑ j : Fin 3, A i j * A i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm i j]
  rw [← htrace]
  calc
    Matrix.trace (A * A) = Matrix.trace ((U * D * star U) * (U * D * star U)) := by
      rw [← hspec]
    _ = Matrix.trace (U * (D * D) * star U) := by
      congr 1
      simp only [mul_assoc]
      rw [← mul_assoc (star U) U, hU, one_mul]
    _ = Matrix.trace (D * D * (star U * U)) := by
      rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc]
    _ = Matrix.trace (D * D) := by rw [hU, mul_one]
    _ = ∑ i : Fin 3, hA.eigenvalues i ^ 2 := by
      dsimp only [D]
      rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [sq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem normSq0S_eq_four_mul_sum_sq_orderedSectionalCurvaturesAt
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : OrthonormalBasisAt g x basis)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    normSq0S g x 4 (A : Tensor04At (I := I) (M := M) x) =
      4 * ∑ i : Fin 3, orderedSectionalCurvaturesAt x basis A i ^ 2 := by
  classical
  have hA := curvatureOperatorMatrixAt_isHermitian x basis A
  have hperm : ∑ i : Fin 3, hA.eigenvalues i ^ 2 =
      ∑ i : Fin 3, orderedSectionalCurvaturesAt x basis A i ^ 2 := by
    unfold orderedSectionalCurvaturesAt Matrix.IsHermitian.eigenvalues
    exact (Fintype.equivOfCardEq (Fintype.card_fin 3)).symm.sum_comp
      (fun j => hA.eigenvalues₀ j ^ 2)
  rw [normSq0S, inner0S_algebraic_eq_four_mul_operatorInner g x basis horth A A,
    sum_sq_entries_eq_sum_sq_eigenvalues hA, hperm]

variable [T2Space M] [I.Boundaryless] [BoundarylessManifold I M]

theorem sqrt_normSq0S_le_of_sectional_lower_scalar_upper
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 3)
    {k B : ℝ} (hk : 0 ≤ k) (hsec : SectionalBoundedBelowAt g x (-k))
    (hR : metricScalarAt g x ≤ B) :
    Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤
      2 * Real.sqrt 3 * (max B 0 / 2 + 2 * k) := by
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt g x
    (show Module.finrank ℝ (TangentSpace I x) = 3 from hdim)
  let A := metricAlgebraicCurvatureTensorAt g x
  have hoperator : curvatureOperatorLowerBoundAt g x A k := by
    intro n c v w
    obtain ⟨a, b, hgram, hvalue⟩ :=
      DifferentialGeometry.Geometry.Curvature.DimensionThree.three_bivector_quadratic_realized
        g x hdim A c v w
    have hab := hsec a b
    change -k * (g.inner x a a * g.inner x b b - g.inner x a b ^ 2) ≤
      tensor04StandardAt (I := I) (A : Tensor04At (I := I) (M := M) x) a b b a at hab
    rw [hgram, hvalue] at hab
    linarith
  have hmin := (curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le
    g basis horth).mp hoperator
  have hanti := orderedSectionalCurvaturesAt_antitone x basis A
  have hlower (i : Fin 3) : -k ≤ orderedSectionalCurvaturesAt x basis A i := by
    have hi := hanti (show i ≤ 2 by omega)
    linarith
  have htrace : metricScalarAt g x =
      2 * ∑ i : Fin 3, orderedSectionalCurvaturesAt x basis A i := by
    have h := trace_traceNormalizedCurvatureOperatorMatrixAt g x basis horth
    rw [DifferentialGeometry.Geometry.Curvature.traceNormalizedCurvatureOperatorMatrixAt,
      Matrix.trace_smul,
      curvatureOperatorMatrixAt_trace_eq_sum_orderedSectionalCurvaturesAt] at h
    exact h.symm
  rw [Fin.sum_univ_three] at htrace
  let U : ℝ := max B 0 / 2 + 2 * k
  have hB : 0 ≤ max B 0 := le_max_right _ _
  have hU : 0 ≤ U := by dsimp [U]; positivity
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

end DifferentialGeometry.Geometry.Curvature.DimensionThree

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M] [T2Space M]

theorem sqrt_normSq0S_le_of_curvatureOperatorLowerBoundAt_scalar_upper
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3) {L Rb : ℝ}
    (hL : 0 ≤ L) (hRb : 0 ≤ Rb)
    (hlow : curvatureOperatorLowerBoundAt g x
      (metricAlgebraicCurvatureTensorAt g x) L)
    (hR : metricScalarAt g x ≤ Rb) :
    Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤
      2 * Real.sqrt 3 * (Rb / 2 + 2 * L) := by
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt g x hdim
  let A := metricAlgebraicCurvatureTensorAt g x
  have hmin := (curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le g basis horth
    (A := A) (K := L)).mp hlow
  have hanti := orderedSectionalCurvaturesAt_antitone x basis A
  have hscal := metricScalarAt_eq_two_mul_sum_orderedSectional g x basis horth
  rw [Fin.sum_univ_three] at hscal
  let U : ℝ := Rb / 2 + 2 * L
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hlower (i : Fin 3) : -L ≤ orderedSectionalCurvaturesAt x basis A i := by
    have hi := hanti (show i ≤ (2 : Fin 3) by fin_cases i <;> decide)
    linarith
  have heigen (i : Fin 3) : |orderedSectionalCurvaturesAt x basis A i| ≤ U := by
    have hi : orderedSectionalCurvaturesAt x basis A i ≤
        orderedSectionalCurvaturesAt x basis A 0 := hanti (Fin.zero_le i)
    rw [abs_le]
    dsimp only [U]
    constructor <;> linarith [hlower i, hlower 1, hlower 2]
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

theorem sqrt_normSq0S_le_of_admissiblePinching {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3) {Mb : ℝ} (hM : 1 ≤ Mb)
    (hlow : curvatureOperatorLowerBoundAt g x
      (metricAlgebraicCurvatureTensorAt g x)
      (Phi (metricScalarAt g x)))
    (hR : metricScalarAt g x ≤ Mb) :
    Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤
      Real.sqrt 3 * (1 + 4 * Phi 1) * Mb := by
  have hMpos : 0 < Mb := lt_of_lt_of_le one_pos hM
  have hq : Phi Mb / Mb ≤ Phi 1 / 1 :=
    hPhi.quotientAntitoneOn (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr hMpos) hM
  have hPM : Phi Mb ≤ Phi 1 * Mb := by
    rw [div_one, div_le_iff₀ hMpos] at hq
    exact hq
  have hPR : Phi (metricScalarAt g x) ≤ Phi 1 * Mb :=
    (hPhi.mono hR).trans hPM
  have hlow' : curvatureOperatorLowerBoundAt g x
      (metricAlgebraicCurvatureTensorAt g x) (Phi 1 * Mb) := by
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt g x hdim
    rw [curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le g basis horth] at hlow ⊢
    linarith
  have h := sqrt_normSq0S_le_of_curvatureOperatorLowerBoundAt_scalar_upper g x hdim
    (by have := hPhi.pos 1; positivity) hMpos.le hlow' hR
  have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  calc Real.sqrt (normSq0S g x 4 (metricRm04At g x))
      ≤ 2 * Real.sqrt 3 * (Mb / 2 + 2 * (Phi 1 * Mb)) := h
    _ = Real.sqrt 3 * (1 + 4 * Phi 1) * Mb := by ring

end General

section ThreeModel

open DifferentialGeometry.Topology.Manifold.Background

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

theorem normSq0S_metricRm04At_le_of_sectional_lower_scalar_upper
    (g : SmoothRiemannianMetric ThreeModel M) (z : M) {κ Λ : ℝ}
    (hκ : 0 ≤ κ) (hΛ : 0 ≤ Λ)
    (hsec : SectionalBoundedBelowAt g z (-κ)) (hR : metricScalarAt g z ≤ Λ) :
    normSq0S g z 4 (metricRm04At g z) ≤
      (2 * Real.sqrt 3 * (Λ / 2 + 2 * κ)) ^ 2 := by
  have hdim : Module.finrank ℝ (TangentSpace ThreeModel z) = 3 :=
    finrank_euclideanSpace_fin
  have hlow := (sectionalBoundedBelowAt_iff_curvatureOperatorLowerBoundAt hdim).mp hsec
  have h := sqrt_normSq0S_le_of_curvatureOperatorLowerBoundAt_scalar_upper g z hdim
    hκ hΛ hlow hR
  by_cases h0 : 0 ≤ normSq0S g z 4 (metricRm04At g z)
  · rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  · have : 0 ≤ (2 * Real.sqrt 3 * (Λ / 2 + 2 * κ)) ^ 2 := sq_nonneg _
    linarith [not_le.mp h0]

theorem metricScalar_eq_two_mul_sum_ordered {X : Type*} [TopologicalSpace X]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X] [IsManifold ThreeModel ∞ X] [T2Space X]
    (g : SmoothRiemannianMetric ThreeModel X) (x : X)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace ThreeModel x))
    (horth : OrthonormalBasisAt (I := ThreeModel) g x basis) :
    metricScalarAt g x = 2 * ∑ i : Fin 3, orderedSectionalCurvaturesAt (I := ThreeModel) x basis
      (metricAlgebraicCurvatureTensorAt g x) i := by
  have h := metricScalarAt_eq_two_mul_sum_orderedSectional (I := ThreeModel) (M := X)
    g x basis horth
  simpa only [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace] using h

theorem _root_.DifferentialGeometry.Geometry.Curvature.standardRmNormSq3_roundCylinder_scalar_one :
    standardRmNormSq3 (standardRmDiag3 (1 / 2) (1 / 2) 0) = 1 := by
  rw [standardRmNormSq3_diag]
  norm_num [rmSecNormSq3, sec12Ric3, sec13Ric3, sec23Ric3]

end ThreeModel

end DifferentialGeometry.Geometry.Curvature.DimensionThree
