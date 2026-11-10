module

public import DifferentialGeometry.Geometry.Curvature.Conformal
public import DifferentialGeometry.Geometry.Curvature.TraceNormalizedOperator
public import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
public import DifferentialGeometry.Geometry.Curvature.Algebraic.KulkarniNomizu
public import DifferentialGeometry.Geometry.Curvature.ConformalCircle

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped _root_.Manifold ContDiff

local instance leviCivitaConnection_isContMDiff_alias015_ConformalOperator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) ∞ :=
  DifferentialGeometry.Geometry.Connection.LeviCivita_isContMDiff (I := I) g
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff InnerProductSpace BigOperators
open DifferentialGeometry.Tensor.Curvature
namespace DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless] [BoundarylessManifold I M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
abbrev ConformalOperator.E3 := EuclideanSpace ℝ (Fin 3)

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
def conformalBasisAt (F : M → ℝ) (x : M)
    (B : Module.Basis (Fin 3) ℝ (TangentSpace I x)) : Module.Basis (Fin 3) ℝ (TangentSpace I x) :=
  B.map (LinearEquiv.smulOfNeZero ℝ (TangentSpace I x) (Real.exp (-F x)) (Real.exp_ne_zero _))

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M]
  [IsManifold I ∞ M] in
theorem conformalBasisAt_apply (F : M → ℝ) (x : M)
    (B : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (i : Fin 3) :
    conformalBasisAt F x B i = Real.exp (-F x) • B i := rfl

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
def bivectorNormalAt (x : M) (B : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (c : ConformalOperator.E3) :
    TangentSpace I x := c 2 • B 0 - c 1 • B 1 + c 0 • B 2

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem conformalBasisAt_orthonormal (g : SmoothRiemannianMetric I M)
    (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ) ∞ F) (x : M)
    (B : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hB : OrthonormalBasisAt g x B) :
    OrthonormalBasisAt (conformalMetricOfContDiff g F hF) x (conformalBasisAt F x B) := by
  have hBij : ∀ i j, g.inner x (B i) (B j) = delta3 i j := hB
  intro i j
  rw [conformalBasisAt_apply, conformalBasisAt_apply, conformalMetricOfContDiff_inner]
  simp only [map_smul, smul_apply, smul_eq_mul, hBij]
  have he := exp_two_mul_mul_exp_neg_sq (F x)
  by_cases hij : i = j
  · simp only [hij, delta3, ↓reduceIte, mul_one]
    nlinarith [he]
  · simp only [delta3, hij, ↓reduceIte, mul_zero]

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] in
theorem bivectorNormalAt_inner_self (g : SmoothRiemannianMetric I M) (x : M)
    (B : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hB : OrthonormalBasisAt g x B) (c : ConformalOperator.E3) :
    g.inner x (bivectorNormalAt x B c) (bivectorNormalAt x B c) = ‖c‖ ^ 2 := by
  have hBij : ∀ i j, g.inner x (B i) (B j) = delta3 i j := hB
  simp only [bivectorNormalAt, map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply,
    smul_eq_mul, hBij, delta3, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ring

private def conformalCorrection (g : SmoothRiemannianMetric I M) (F : M → ℝ) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  -hessFun g F x u v + mvfderiv I F x u * mvfderiv I F x v -
    (g.inner x (gradFun g F x) (gradFun g F x) / 2) * g.inner x u v

private theorem full_conformal_curvature (g : SmoothRiemannianMetric I M)
    (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ) ∞ F) (x : M) (u v w z : TangentSpace I x) :
    metricRm04StandardAt (conformalMetricOfContDiff g F hF) x u v w z = Real.exp (2 * F x) *
      (metricRm04StandardAt g x u v w z + kulkarni (fun a b => g.inner x a b) (conformalCorrection g F x) u v w z) := by
  let G := fun a b : TangentSpace I x => g.inner x a b
  let S := conformalCorrection g F x
  have hK : IsAlgCurvForm (kulkarni G S) := by
    let Gb : LinearMap.BilinForm ℝ (TangentSpace I x) :=
      LinearMap.mk₂ ℝ (fun a b => g.inner x a b)
        (by intro a b c; simp only [map_add, add_apply])
        (by intro a b c; simp only [map_smul, smul_apply, smul_eq_mul])
        (by intro a b c; simp only [map_add])
        (by intro a b c; simp only [map_smul, smul_eq_mul])
    let Sb : LinearMap.BilinForm ℝ (TangentSpace I x) :=
      LinearMap.mk₂ ℝ (conformalCorrection g F x)
        (by
          intro a b c
          simp only [conformalCorrection, map_add, add_apply, LinearMap.add_apply]
          ring)
        (by
          intro a b c
          simp only [conformalCorrection, map_smul, smul_apply, LinearMap.smul_apply, smul_eq_mul]
          ring)
        (by
          intro a b c
          simp only [conformalCorrection, map_add]
          ring)
        (by
          intro a b c
          simp only [conformalCorrection, map_smul, smul_eq_mul]
          ring)
    have hGb : Gb.IsSymm := by
      refine ⟨fun a b => ?_⟩
      simp only [Gb, LinearMap.mk₂_apply]
      exact g.symm x a b
    have hSb : Sb.IsSymm := by
      refine ⟨fun a b => ?_⟩
      simp only [Sb, LinearMap.mk₂_apply, conformalCorrection]
      rw [hessFun_symm_of_boundaryless g hF x a b, g.symm x a b]
      ring
    have hKb : IsAlgCurvForm (fun u v w z =>
        Sb v w * Gb u z + Sb u z * Gb v w - Sb u w * Gb v z - Sb v z * Gb u w) :=
      kulkarni_isAlgCurvForm Gb Sb hGb hSb
    change IsAlgCurvForm (fun u v w z => kulkarni G S u v w z)
    simpa only [kulkarni, G, S, Gb, Sb, LinearMap.mk₂_apply] using hKb
  have hR : IsAlgCurvForm (metricRm04StandardAt g x) :=
    mem_algebraicCurvatureTensorSubmodule.mp (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  have hR' : IsAlgCurvForm (metricRm04StandardAt (conformalMetricOfContDiff g F hF) x) :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule (conformalMetricOfContDiff g F hF) x)
  have heq := hR'.ext ((hR.add hK).smul (Real.exp (2 * F x))) (by
    intro a b
    rw [hR'.anti_last a b a b, metricRm04StdAt_conformalMetric_plane]
    rw [hR.anti_last a b a b]
    simp only [kulkarni, S, G, conformalCorrection]
    rw [hessFun_symm_of_boundaryless g hF x b a, g.symm x b a]
    ring)
  exact heq u v w z

private theorem curvature_smul_four (g : SmoothRiemannianMetric I M) (x : M)
    (t : ℝ) (u v w z : TangentSpace I x) :
    metricRm04StandardAt g x (t • u) (t • v) (t • w) (t • z) =
      t ^ 4 * metricRm04StandardAt g x u v w z := by
  let : NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x) :=
    ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :=
    ContinuousLinearMap.toNormedSpace
  rw [eq_inner_riem, eq_inner_riem]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

omit [BoundarylessManifold I M] in
private theorem correction_contraction (g : SmoothRiemannianMetric I M)
    (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ) ∞ F) (x : M)
    (B : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hB : OrthonormalBasisAt g x B) (c : ConformalOperator.E3) :
    (∑ i : Fin 3, ∑ j : Fin 3, c i * c j *
      kulkarni (fun a b => g.inner x a b) (conformalCorrection g F x)
        (B (bivectorIndex3 i).1) (B (bivectorIndex3 i).2)
        (B (bivectorIndex3 j).2) (B (bivectorIndex3 j).1)) =
      hessFun g F x (bivectorNormalAt x B c) (bivectorNormalAt x B c) -
        laplacian (leviCivitaConnection g) g F x * ‖c‖ ^ 2 -
        (mvfderiv I F x (bivectorNormalAt x B c)) ^ 2 := by
  have hBij : ∀ i j, g.inner x (B i) (B j) = delta3 i j := hB
  have hBon : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := hB
  rw [show laplacian (leviCivitaConnection g) g F x = laplacian (LeviCivita g) g F x from rfl]
  rw [laplacian_eq_sum_hessFun g F hF x B hBon]
  simp only [Fin.sum_univ_three, bivectorIndex3, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    kulkarni, conformalCorrection, hBij, delta3]
  rw [inner_gradFun_self_eq_sum_sq g F x B hBon, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three, bivectorNormalAt, map_add, map_sub, map_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hessFun_symm_of_boundaryless g hF x (B 1) (B 0),
    hessFun_symm_of_boundaryless g hF x (B 2) (B 0),
    hessFun_symm_of_boundaryless g hF x (B 2) (B 1)]
  ring

private theorem exp_four_normalization (r : ℝ) :
    Real.exp (-r) ^ 4 * Real.exp (2 * r) = Real.exp (-(2 * r)) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

theorem traceNormalizedCurvatureOperatorAt_conformal_inner_self
    (g : SmoothRiemannianMetric I M) (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ) ∞ F)
    (x : M) (B : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hB : OrthonormalBasisAt g x B) (c : ConformalOperator.E3) :
    ⟪traceNormalizedCurvatureOperatorAt (conformalMetricOfContDiff g F hF) x
        (conformalBasisAt F x B) c, c⟫_ℝ =
      Real.exp (-(2 * F x)) * (⟪traceNormalizedCurvatureOperatorAt g x B c, c⟫_ℝ +
        2 * (hessFun g F x (bivectorNormalAt x B c) (bivectorNormalAt x B c) -
          laplacian (leviCivitaConnection g) g F x * ‖c‖ ^ 2 -
          (mvfderiv I F x (bivectorNormalAt x B c)) ^ 2)) := by
  let R := fun i j : Fin 3 => metricRm04StandardAt g x
    (B (bivectorIndex3 i).1) (B (bivectorIndex3 i).2)
    (B (bivectorIndex3 j).2) (B (bivectorIndex3 j).1)
  let K := fun i j : Fin 3 =>
    kulkarni (fun a b => g.inner x a b) (conformalCorrection g F x)
      (B (bivectorIndex3 i).1) (B (bivectorIndex3 i).2)
      (B (bivectorIndex3 j).2) (B (bivectorIndex3 j).1)
  have hentry (i j : Fin 3) : metricRm04StandardAt (conformalMetricOfContDiff g F hF) x
      (conformalBasisAt F x B (bivectorIndex3 i).1)
      (conformalBasisAt F x B (bivectorIndex3 i).2)
      (conformalBasisAt F x B (bivectorIndex3 j).2)
      (conformalBasisAt F x B (bivectorIndex3 j).1) =
      Real.exp (-(2 * F x)) * (R i j + K i j) := by
    simp only [conformalBasisAt_apply]
    rw [curvature_smul_four, full_conformal_curvature, ← mul_assoc, exp_four_normalization]
  rw [traceNormalizedCurvatureOperatorAt_inner_self,
    traceNormalizedCurvatureOperatorAt_inner_self]
  simp_rw [hentry]
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3,
      c i * c j * (Real.exp (-(2 * F x)) * (R i j + K i j))) =
      Real.exp (-(2 * F x)) *
        ((∑ i : Fin 3, ∑ j : Fin 3, c i * c j * R i j) +
         (∑ i : Fin 3, ∑ j : Fin 3, c i * c j * K i j)) := by
    calc
      _ = ∑ i : Fin 3, ∑ j : Fin 3, Real.exp (-(2 * F x)) *
          (c i * c j * R i j + c i * c j * K i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [hsum]
  have hK := correction_contraction g F hF x B hB c
  change (∑ i : Fin 3, ∑ j : Fin 3, c i * c j * K i j) = _ at hK
  rw [hK]
  dsimp only [R]
  ring

end DifferentialGeometry.Geometry.Curvature
