module

public import DifferentialGeometry.Geometry.Curvature.TraceNormalizedOperator
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalOperator

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
open scoped Manifold ContDiff InnerProductSpace BigOperators
namespace DifferentialGeometry.Geometry.Curvature
abbrev SectionalOperator.E3 := EuclideanSpace ℝ (Fin 3)

private theorem exists_pair_of_bivector_coordinates (c : Fin 3 → ℝ) :
    ∃ u v : Fin 3 → ℝ, ∀ i : Fin 3,
      u (Analysis.LinearAlgebra.bivectorIndex3 i).1 * v (Analysis.LinearAlgebra.bivectorIndex3 i).2 -
        u (Analysis.LinearAlgebra.bivectorIndex3 i).2 * v (Analysis.LinearAlgebra.bivectorIndex3 i).1 = c i := by
  simpa [DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3, Analysis.LinearAlgebra.bivectorIndex3] using
    DifferentialGeometry.Analysis.LinearAlgebra.exists_pair_eq_bivector_coordinates c

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] in
private theorem vec4_eq_four {x : M} (a b c d : TangentSpace I x) :
    vec4 a b c d = ![a, b, c, d] := by
  funext i
  fin_cases i <;> rfl

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem exists_pair_for_curvature_quadratic
    (g : SmoothRiemannianMetric I M) (x : M)
    (B : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hB : OrthonormalBasisAt g x B)
    (c : Fin 3 → ℝ) :
    ∃ u v : TangentSpace I x,
      (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 = ∑ i : Fin 3, c i ^ 2) ∧
      metricRm04StandardAt g x u v v u = ∑ i : Fin 3, ∑ j : Fin 3,
        c i * c j * curvatureOperatorMatrixAt x B (metricAlgebraicCurvatureTensorAt g x) i j := by
  obtain ⟨a, b, hab⟩ := exists_pair_of_bivector_coordinates c
  let u := B.equivFun.symm a
  let v := B.equivFun.symm b
  have hu : ∀ i, B.repr u i = a i := fun i => congrArg (fun f => f i) (B.equivFun.apply_symm_apply a)
  have hv : ∀ i, B.repr v i = b i := fun i => congrArg (fun f => f i) (B.equivFun.apply_symm_apply b)
  have hcoeff : ∀ i : Fin 3,
      (∑ k : Fin 1, (1 : ℝ) *
        (B.repr ((fun _ : Fin 1 => u) k) (Analysis.LinearAlgebra.bivectorIndex3 i).1 *
          B.repr ((fun _ : Fin 1 => v) k) (Analysis.LinearAlgebra.bivectorIndex3 i).2 -
          B.repr ((fun _ : Fin 1 => u) k) (Analysis.LinearAlgebra.bivectorIndex3 i).2 *
          B.repr ((fun _ : Fin 1 => v) k) (Analysis.LinearAlgebra.bivectorIndex3 i).1)) = c i := by
    intro i
    simpa only [Fin.sum_univ_one, one_mul, hu, hv] using hab i
  have hgram := algebraicCurvatureIdentityQuadraticEval_eq_bivectorNormSq g x
    (fun _ : Fin 1 => (1 : ℝ)) (fun _ => u) (fun _ => v) B hB
  have hquad := algebraicCurvatureOperatorQuadraticEval_eq_bivectorQuad x B
    (metricAlgebraicCurvatureTensorAt g x) (fun _ : Fin 1 => (1 : ℝ)) (fun _ => u) (fun _ => v)
  simp_rw [hcoeff] at hgram hquad
  refine ⟨u, v, ?_, ?_⟩
  · simpa only [algebraicCurvatureIdentityQuadraticEval, Fin.sum_univ_one, one_mul,
      g.symm x v u, pow_two] using hgram
  · simpa only [algebraicCurvatureOperatorQuadraticEval, Fin.sum_univ_one, one_mul,
      metricAlgebraicCurvatureTensorAt_coe, metricRm04StandardAt] using hquad

omit [BoundarylessManifold I M] in
theorem traceNormalizedCurvatureOperatorAt_inner_self_nonneg_of_sectionalCurvature_nonneg
    (g : SmoothRiemannianMetric I M) (x : M)
    (B : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hB : OrthonormalBasisAt g x B)
    (hsec : ∀ u v : TangentSpace I x,
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 →
      0 ≤ sectionalCurvature g x u v) (c : SectionalOperator.E3) :
    0 ≤ ⟪traceNormalizedCurvatureOperatorAt g x B c, c⟫_ℝ := by
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let : NormedAddCommGroup (TangentSpace I x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    Bundle.instInnerProductSpaceReal (E := fun y : M => TangentSpace I y) x
  have hBorth : Orthonormal ℝ B := by
    rw [orthonormal_iff_ite]
    intro i j
    change g.inner x (B i) (B j) = if i = j then 1 else 0
    simpa [delta3] using hB i j
  let Bortho : OrthonormalBasis (Fin 3) ℝ (TangentSpace I x) := B.toOrthonormalBasis hBorth
  let R : AlgebraicCurvatureTensor (TangentSpace I x) :=
    ⟨(metricAlgebraicCurvatureTensorAt g x : Tensor04At (I := I) (M := M) x),
      (metricAlgebraicCurvatureTensorAt g x).2⟩
  have : Fact (Module.finrank ℝ (TangentSpace I x) = 3) :=
    ⟨by simpa using Module.finrank_eq_card_basis B⟩
  have hsecR : ∀ u v : TangentSpace I x, 0 ≤ sectional R u v := by
    intro u v
    by_cases hli : LinearIndependent ℝ ![u, v]
    · have hden : 0 < sectionalCurvatureDenominator g x u v :=
        Riemann.sectionalCurvatureDenominator_pos_of_linearIndependent g x u v hli
      have hden' : g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 := by
        rw [← Riemann.sectionalCurvatureDenominator_def]
        exact ne_of_gt hden
      have hr := hsec u v hden'
      rw [Riemann.sectionalCurvature_eq_metricRm04StandardAt_div] at hr
      have hden'' : 0 < g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 := by
        rwa [Riemann.sectionalCurvatureDenominator_def] at hden
      have hm := mul_nonneg hr hden''.le
      rw [div_mul_cancel₀ _ (ne_of_gt hden'')] at hm
      change 0 ≤ metricRm04StandardAt g x u v v u
      simpa only [metricRm04StandardAt, tensor04StandardAt, vec4_eq_four,
        Matrix.cons_val_zero, Matrix.cons_val_one] using hm
    · change 0 ≤ metricRm04StandardAt g x u v v u
      rw [Geometry.metricRm04StandardAt_eq_zero_of_not_linearIndependent g x u v hli]
  have hcoord := curvatureOperatorQuadratic_coordinate_nonneg R Bortho hsecR c.ofLp
  rw [traceNormalizedCurvatureOperatorAt_inner_self]
  convert hcoord using 1
  simp [R, Bortho, metricAlgebraicCurvatureTensorAt_coe, metricRm04StandardAt,
    tensor04StandardAt, vec4_eq_four, DifferentialGeometry.Analysis.LinearAlgebra.bivectorIndex3,
    Analysis.LinearAlgebra.bivectorIndex3]
  rfl

omit [BoundarylessManifold I M] in
theorem iInf_rayleigh_traceNormalizedCurvatureOperatorAt_nonneg_of_sectionalCurvature_nonneg
    (g : SmoothRiemannianMetric I M) (x : M)
    (B : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hB : OrthonormalBasisAt g x B)
    (hsec : ∀ u v : TangentSpace I x,
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 →
      0 ≤ sectionalCurvature g x u v) :
    0 ≤ ⨅ c : {c : SectionalOperator.E3 // c ≠ 0}, (traceNormalizedCurvatureOperatorAt g x B).rayleighQuotient c := by
  apply Real.iInf_nonneg
  intro c
  change 0 ≤ ⟪traceNormalizedCurvatureOperatorAt g x B c.val, c.val⟫_ℝ / ‖c.val‖ ^ 2
  exact div_nonneg
    (traceNormalizedCurvatureOperatorAt_inner_self_nonneg_of_sectionalCurvature_nonneg g x B hB hsec c)
    (sq_nonneg _)

omit [BoundarylessManifold I M] in
theorem leastCurvatureOperatorEigenvalueAt_nonneg_of_sectionalCurvature_nonneg
    (g : SmoothRiemannianMetric I M) (x : M)
    (B : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hB : OrthonormalBasisAt g x B)
    (hsec : ∀ u v : TangentSpace I x,
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 →
      0 ≤ sectionalCurvature g x u v) :
    0 ≤ leastCurvatureOperatorEigenvalueAt g x (metricAlgebraicCurvatureTensorAt g x) := by
  have h := iInf_rayleigh_traceNormalizedCurvatureOperatorAt_nonneg_of_sectionalCurvature_nonneg g x B hB hsec
  rw [iInf_rayleigh_traceNormalizedCurvatureOperatorAt g x B hB] at h
  linarith

end DifferentialGeometry.Geometry.Curvature
