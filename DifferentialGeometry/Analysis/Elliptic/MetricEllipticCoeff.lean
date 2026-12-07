module

public import DifferentialGeometry.Analysis.Elliptic.MetricExtension
public import DifferentialGeometry.Analysis.Elliptic.Coefficients
public import DifferentialGeometry.Analysis.InnerProductSpace.HilbertSchmidt
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs
public import DifferentialGeometry.Geometry.Coordinates.Frame.Chart
public import DifferentialGeometry.Geometry.Operator.DirectionalDerivative

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace MetricExtension

open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private def gramMatrixOnEuclid
    (g : SmoothRiemannianMetric I M) (alpha : M) (y : EuclN) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i j => gramOnEuclid (I := I) g alpha i j y

private def weightedMatrix
    (g : SmoothRiemannianMetric I M) (alpha : M) (y : EuclN) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i j => weightedInvGramOnEuclid (I := I) g alpha i j y

private def dualMatrix
    (g : SmoothRiemannianMetric I M) (alpha : M) (y : EuclN) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  (densityOnEuclid (I := I) g alpha y)⁻¹ • gramMatrixOnEuclid (I := I) g alpha y

omit [NeZero (Module.finrank ℝ E)] in
private lemma gramMatrixOnEuclid_posDef
    (g : SmoothRiemannianMetric I M) (alpha : M) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) alpha) :
    (gramMatrixOnEuclid (I := I) g alpha y).PosDef := by
  set x : M := (extChartAt I alpha).symm ((toEuclidean (E := E)).symm y) with hx_def
  have h_tgt : (toEuclidean (E := E)).symm y ∈ (extChartAt I alpha).target :=
    toEuclidean_symm_mem_target (I := I) hy
  have h_src : x ∈ (extChartAt I alpha).source :=
    (extChartAt I alpha).map_target h_tgt
  have h_base : x ∈ (trivializationAt E (TangentSpace I) alpha).baseSet := by
    change x ∈ (chartAt H alpha).source
    rwa [DifferentialGeometry.Tensor.Coordinates.extChartAt_source_eq_chartAt_source (I := I)] at h_src
  have hG :
      (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
        (I := I) g alpha x).PosDef :=
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_posDef
      (I := I) g alpha h_base
  have h_eq : gramMatrixOnEuclid (I := I) g alpha y =
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
        (I := I) g alpha x := by
    ext i j
    rfl
  rwa [h_eq]

private def matrixQuad
    (B : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (xi : EuclN) : ℝ :=
  ⟪xi, DeGiorgi.matMulE B xi⟫_ℝ

omit [NeZero (Module.finrank ℝ E)] in
private lemma weightedMatrix_inv
    (g : SmoothRiemannianMetric I M) (alpha : M) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) alpha) :
    (weightedMatrix (I := I) g alpha y)⁻¹ = dualMatrix (I := I) g alpha y := by
  let G := gramMatrixOnEuclid (I := I) g alpha y
  have hG : G.PosDef := gramMatrixOnEuclid_posDef (I := I) g alpha hy
  have hW : weightedMatrix (I := I) g alpha y =
      densityOnEuclid (I := I) g alpha y • G⁻¹ := by
    ext i j
    rfl
  have hdens : 0 < densityOnEuclid (I := I) g alpha y :=
    densityOnEuclid_pos (I := I) g alpha hy
  rw [hW]
  let : Invertible (densityOnEuclid (I := I) g alpha y) :=
    invertibleOfNonzero hdens.ne'
  have hscalar := Matrix.inv_smul G⁻¹
    (densityOnEuclid (I := I) g alpha y)
    ((Matrix.isUnit_iff_isUnit_det G⁻¹).mp hG.inv.isUnit)
  simp only [invOf_eq_inv] at hscalar
  rw [hscalar]
  let : Invertible G := hG.isUnit.invertible
  rw [Matrix.inv_inv_of_invertible]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma inv_smul_weighted
    (g : SmoothRiemannianMetric I M) (alpha : M) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) alpha)
    {s : ℝ} (hs : 0 < s) :
    (s • weightedMatrix (I := I) g alpha y)⁻¹ =
      s⁻¹ • dualMatrix (I := I) g alpha y := by
  have hWpos : (weightedMatrix (I := I) g alpha y).PosDef :=
    weightedInvGramOnEuclid_posDef (I := I) g alpha hy
  let : Invertible s := invertibleOfNonzero hs.ne'
  have hscalar := Matrix.inv_smul (weightedMatrix (I := I) g alpha y) s
    ((Matrix.isUnit_iff_isUnit_det (weightedMatrix (I := I) g alpha y)).mp hWpos.isUnit)
  simp only [invOf_eq_inv] at hscalar
  rw [hscalar, weightedMatrix_inv (I := I) g alpha hy]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_normalizedEllipticCoeff_eq_smul_weightedInvGramOnEuclid
    (g : SmoothRiemannianMetric I M) (alpha : M)
    {c : EuclN} {r : ℝ} (hr : 0 < r)
    (h_target : closure (Metric.ball c r) ⊆
      chartTargetEuclid (I := I) (M := M) alpha) :
    ∃ (A : DeGiorgi.NormalizedEllipticCoeff
        (Module.finrank ℝ E) (Metric.ball c r)) (s : ℝ),
      0 < s ∧ ∀ y ∈ Metric.ball c r, ∀ i j,
        A.1.a y i j = s * weightedInvGramOnEuclid (I := I) g alpha i j y := by
  classical
  let K : Set EuclN := closure (Metric.ball c r)
  have hK_compact : IsCompact K := by
    dsimp only [K]
    rw [closure_ball c hr.ne']
    exact isCompact_closedBall c r
  obtain ⟨lam, mu, hlam, hmu, hlam_bound, hmu_bound⟩ :=
    exists_uniform_matrix_and_inverse_quadratic_lower_bound hK_compact
      (weightedMatrix (I := I) g alpha)
      (fun i j => (weightedInvGramOnEuclid_contDiffOn (I := I) g alpha i j).continuousOn.mono
        h_target)
      (fun y hy => weightedInvGramOnEuclid_posDef (I := I) g alpha (h_target hy))
  let s : ℝ := lam⁻¹
  have hs : 0 < s := inv_pos.mpr hlam
  let nu : ℝ := min 1 (lam * mu)
  have hnu : 0 < nu := lt_min one_pos (mul_pos hlam hmu)
  have hnu_le : nu ≤ lam * mu := min_le_right _ _
  let aFun : EuclN → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    (Metric.ball c r).piecewise
      (fun y => s • weightedMatrix (I := I) g alpha y)
      (fun _ => 1)
  have hmeas : ∀ i j, Measurable (fun y => aFun y i j) := by
    intro i j
    have hm : Measurable ((Metric.ball c r).piecewise
      (fun y => (s • weightedMatrix (I := I) g alpha y) i j)
      (fun _ => (1 : Matrix (Fin (Module.finrank ℝ E))
        (Fin (Module.finrank ℝ E)) ℝ) i j)) := by
      apply ContinuousOn.measurable_piecewise
      · have hw : ContinuousOn (weightedInvGramOnEuclid (I := I) g alpha i j)
          (Metric.ball c r) :=
          (weightedInvGramOnEuclid_contDiffOn (I := I) g alpha i j).continuousOn.mono
            (subset_closure.trans h_target)
        have hmul : ContinuousOn
            (fun y => s * weightedInvGramOnEuclid (I := I) g alpha i j y)
            (Metric.ball c r) :=
          (continuousOn_const.mul hw).congr fun _ _ => rfl
        simpa only [Matrix.smul_apply, weightedMatrix, Matrix.of_apply, smul_eq_mul]
          using hmul
      · exact continuous_const.continuousOn
      · exact measurableSet_ball
    convert hm using 1
    funext y
    by_cases hy : y ∈ Metric.ball c r
    · simp [aFun, hy]
    · simp [aFun, hy]
  have hco : ∀ y ∈ Metric.ball c r, ∀ xi : EuclN,
      1 * ‖xi‖ ^ 2 ≤ matrixQuad (E := E) (aFun y) xi := by
    intro y hy xi
    have hraw := hlam_bound y (subset_closure hy) xi
    have hpiece : aFun y = s • weightedMatrix (I := I) g alpha y := by
      simp only [aFun, Set.piecewise, hy, ite_eq_left]
    have hquad : matrixQuad (E := E) (s • weightedMatrix (I := I) g alpha y) xi =
        s * matrixQuad (E := E) (weightedMatrix (I := I) g alpha y) xi := by
      unfold matrixQuad
      have h_mul : DeGiorgi.matMulE (s • weightedMatrix (I := I) g alpha y) xi =
          s • DeGiorgi.matMulE (weightedMatrix (I := I) g alpha y) xi := by
        apply WithLp.ofLp_injective 2
        simp only [DeGiorgi.matMulE_ofLp]
        rw [Matrix.smul_mulVec]
        rfl
      rw [h_mul, inner_smul_right]
    rw [hpiece, hquad]
    change lam * ‖xi‖ ^ 2 ≤ matrixQuad (E := E) (weightedMatrix (I := I) g alpha y) xi
      at hraw
    have hmul := mul_le_mul_of_nonneg_left hraw hs.le
    have hslam : s * lam = 1 := by
      dsimp [s]
      exact inv_mul_cancel₀ hlam.ne'
    calc
      1 * ‖xi‖ ^ 2 = s * (lam * ‖xi‖ ^ 2) := by rw [← mul_assoc, hslam, one_mul]
      _ ≤ s * matrixQuad (E := E) (weightedMatrix (I := I) g alpha y) xi := hmul
  have hco_inv : ∀ y ∈ Metric.ball c r, ∀ xi : EuclN,
      nu * ‖xi‖ ^ 2 ≤ matrixQuad (E := E) (aFun y)⁻¹ xi := by
    intro y hy xi
    have hdual : mu * ‖xi‖ ^ 2 ≤
        matrixQuad (E := E) (dualMatrix (I := I) g alpha y) xi := by
      have h := hmu_bound y (subset_closure hy) xi
      rw [weightedMatrix_inv (I := I) g alpha (h_target (subset_closure hy))] at h
      exact h
    have hpiece : aFun y = s • weightedMatrix (I := I) g alpha y := by
      simp only [aFun, Set.piecewise, hy, ite_eq_left]
    have hquad : matrixQuad (E := E) (s⁻¹ • dualMatrix (I := I) g alpha y) xi =
        s⁻¹ * matrixQuad (E := E) (dualMatrix (I := I) g alpha y) xi := by
      unfold matrixQuad
      have h_mul : DeGiorgi.matMulE (s⁻¹ • dualMatrix (I := I) g alpha y) xi =
          s⁻¹ • DeGiorgi.matMulE (dualMatrix (I := I) g alpha y) xi := by
        apply WithLp.ofLp_injective 2
        simp only [DeGiorgi.matMulE_ofLp]
        rw [Matrix.smul_mulVec]
        rfl
      rw [h_mul, inner_smul_right]
    rw [hpiece, inv_smul_weighted (I := I) g alpha (h_target (subset_closure hy)) hs,
      hquad]
    have hs_inv : s⁻¹ = lam := by simp [s]
    rw [hs_inv]
    calc
      nu * ‖xi‖ ^ 2 ≤ (lam * mu) * ‖xi‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hnu_le (sq_nonneg _)
      _ = lam * (mu * ‖xi‖ ^ 2) := by ring
      _ ≤ lam * matrixQuad (E := E) (dualMatrix (I := I) g alpha y) xi :=
        mul_le_mul_of_nonneg_left hdual hlam.le
  let coeff : DeGiorgi.EllipticCoeff (Module.finrank ℝ E) (Metric.ball c r) :=
    { a := aFun
      lam := 1
      Λ := nu⁻¹
      measurable_comp := hmeas
      hlam := one_pos
      hΛ := (one_le_inv₀ hnu).2 (min_le_left _ _)
      coercive := Filter.Eventually.of_forall fun y xi => by
        by_cases hy : y ∈ Metric.ball c r
        · exact hco y hy xi
        · change 1 * ‖xi‖ ^ 2 ≤ matrixQuad (E := E) (aFun y) xi
          have hone : matrixQuad (E := E)
              (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) xi =
              ‖xi‖ ^ 2 := by
            unfold matrixQuad
            have hmul : DeGiorgi.matMulE
                (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) xi =
                xi := by
              apply WithLp.ofLp_injective 2
              rw [DeGiorgi.matMulE_ofLp]
              exact Matrix.one_mulVec _
            rw [hmul, real_inner_self_eq_norm_sq]
          rw [show aFun y = 1 by simp [aFun, hy], hone, one_mul]
      coercive_inv := Filter.Eventually.of_forall fun y xi => by
        by_cases hy : y ∈ Metric.ball c r
        · simpa [nu, matrixQuad] using hco_inv y hy xi
        · change (nu⁻¹)⁻¹ * ‖xi‖ ^ 2 ≤ matrixQuad (E := E) (aFun y)⁻¹ xi
          rw [inv_inv]
          have hone : matrixQuad (E := E)
              (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) xi =
              ‖xi‖ ^ 2 := by
            unfold matrixQuad
            have hmul : DeGiorgi.matMulE
                (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) xi =
                xi := by
              apply WithLp.ofLp_injective 2
              rw [DeGiorgi.matMulE_ofLp]
              exact Matrix.one_mulVec _
            rw [hmul, real_inner_self_eq_norm_sq]
          rw [show aFun y = 1 by simp [aFun, hy], inv_one, hone]
          exact mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _) }
  refine ⟨⟨coeff, rfl⟩, s, hs, ?_⟩
  intro y hy i j
  change aFun y i j = s * weightedInvGramOnEuclid (I := I) g alpha i j y
  simp only [aFun, Set.piecewise, hy, ite_eq_left, Matrix.smul_apply, weightedMatrix,
    Matrix.of_apply, smul_eq_mul]

end MetricExtension
end Laplacian
end Analysis
end DifferentialGeometry
