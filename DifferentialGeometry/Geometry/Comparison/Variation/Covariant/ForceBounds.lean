module

public import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.CurvatureDerivative
public import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm

public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Variation.Covariant




open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem le_of_sq_le_mul_of_nonneg {q A : Real}
    (hq : 0 ≤ q) (hA : 0 ≤ A) (h : q ^ 2 ≤ A * q) : q ≤ A := by
  rcases hq.eq_or_lt with hq0 | hqpos
  · rw [← hq0]
    exact hA
  · exact le_of_mul_le_mul_right (by simpa [pow_two] using h) hqpos

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
private theorem riemannOp_le_of_curvDerivNorm_zero
    (g : SmoothRiemannianMetric I M) {C : Real}
    (hC : ∀ x : M, curvDerivNorm 0 g x ≤ C)
    (x : M) (X Y Z : TangentSpace I x) :
    let R := riemannOp (leviCivitaConnection g) x X Y Z
    Real.sqrt (g.inner x R R) ≤
      C * Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y) *
        Real.sqrt (g.inner x Z Z) := by
  let R := riemannOp (leviCivitaConnection g) x X Y Z
  let q := Real.sqrt (g.inner x R R)
  let A := C * Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y) *
    Real.sqrt (g.inner x Z Z)
  have hCnonneg : 0 ≤ C :=
    (Real.sqrt_nonneg (curvDerivNormSq (I := I) (M := M) 0 g x)).trans (hC x)
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hRR : 0 ≤ g.inner x R R := metric_inner_self_nonneg (I := I) g x R
  have hbound := curv_apply_le (I := I) (M := M) g 0 x
    (vec4 (I := I) X Y Z R)
  rw [curvZero_apply] at hbound
  rw [abs_of_nonneg hRR] at hbound
  have hprod :
      (∏ a : Fin 4,
        Real.sqrt (g.inner x (vec4 (I := I) X Y Z R a)
          (vec4 (I := I) X Y Z R a))) =
        Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y) *
          Real.sqrt (g.inner x Z Z) * q := by
    simp [vec4, Fin.prod_univ_succ, q, mul_assoc]
  rw [hprod] at hbound
  have hquad : q ^ 2 ≤ A * q := by
    rw [show q ^ 2 = g.inner x R R from Real.sq_sqrt hRR]
    have hboundC :
        g.inner x R R ≤
          C * (Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y) *
            Real.sqrt (g.inner x Z Z) * q) :=
      hbound.trans
        (mul_le_mul_of_nonneg_right (hC x) (by
          positivity : 0 ≤ Real.sqrt (g.inner x X X) *
            Real.sqrt (g.inner x Y Y) * Real.sqrt (g.inner x Z Z) * q))
    simpa [A, mul_assoc] using hboundC
  exact le_of_sq_le_mul_of_nonneg (Real.sqrt_nonneg _) hA hquad

omit [CompleteSpace E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [SigmaCompactSpace M] in
private theorem nablaRiemannOp_le_of_curvDerivNorm_one
    (g : SmoothRiemannianMetric I M) {C : Real}
    (hC : ∀ x : M, curvDerivNorm 1 g x ≤ C)
    (x : M) (D X Y Z : TangentSpace I x) :
    let R := nablaRiemannOp (I := I) g x D X Y Z
    Real.sqrt (g.inner x R R) ≤
      C * Real.sqrt (g.inner x D D) * Real.sqrt (g.inner x X X) *
        Real.sqrt (g.inner x Y Y) * Real.sqrt (g.inner x Z Z) := by
  let R := nablaRiemannOp (I := I) g x D X Y Z
  let q := Real.sqrt (g.inner x R R)
  let A := C * Real.sqrt (g.inner x D D) * Real.sqrt (g.inner x X X) *
    Real.sqrt (g.inner x Y Y) * Real.sqrt (g.inner x Z Z)
  have hCnonneg : 0 ≤ C :=
    (Real.sqrt_nonneg (curvDerivNormSq (I := I) (M := M) 1 g x)).trans (hC x)
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hRR : 0 ≤ g.inner x R R := metric_inner_self_nonneg (I := I) g x R
  have hbound := curv_apply_le (I := I) (M := M) g 1 x
    (vec5 (I := I) D X Y Z R)
  rw [curvOne_apply, abs_of_nonneg hRR] at hbound
  have hprod :
      (∏ a : Fin 5,
        Real.sqrt (g.inner x (vec5 (I := I) D X Y Z R a)
          (vec5 (I := I) D X Y Z R a))) =
        Real.sqrt (g.inner x D D) * Real.sqrt (g.inner x X X) *
          Real.sqrt (g.inner x Y Y) * Real.sqrt (g.inner x Z Z) * q := by
    simp [vec5, Fin.prod_univ_succ, q, mul_assoc]
  rw [hprod] at hbound
  have hquad : q ^ 2 ≤ A * q := by
    rw [show q ^ 2 = g.inner x R R from Real.sq_sqrt hRR]
    have hboundC :
        g.inner x R R ≤
          C * (Real.sqrt (g.inner x D D) * Real.sqrt (g.inner x X X) *
            Real.sqrt (g.inner x Y Y) * Real.sqrt (g.inner x Z Z) * q) :=
      hbound.trans
        (mul_le_mul_of_nonneg_right (hC x) (by
          positivity : 0 ≤ Real.sqrt (g.inner x D D) *
            Real.sqrt (g.inner x X X) * Real.sqrt (g.inner x Y Y) *
            Real.sqrt (g.inner x Z Z) * q))
    simpa [A, mul_assoc] using hboundC
  exact le_of_sq_le_mul_of_nonneg (Real.sqrt_nonneg _) hA hquad

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
private theorem curvature_along_le_of_curvDerivNorm_zero
    (g : SmoothRiemannianMetric I M) {C : Real}
    (hC : ∀ x : M, curvDerivNorm 0 g x ≤ C)
    (gamma : Real → M) (X Y Z : ∀ s, TangentSpace I (gamma s)) (t : Real) :
    let R := TwoParameterFields.curvAlong (I := I) g gamma X Y Z t
    Real.sqrt (g.inner (gamma t) R R) ≤
      C * Real.sqrt (g.inner (gamma t) (X t) (X t)) *
        Real.sqrt (g.inner (gamma t) (Y t) (Y t)) *
          Real.sqrt (g.inner (gamma t) (Z t) (Z t)) := by
  simpa only [TwoParameterFields.curvAlong] using
    riemannOp_le_of_curvDerivNorm_zero (I := I) g hC (gamma t) (X t) (Y t) (Z t)

omit [CompleteSpace E] [NeZero (Module.finrank Real E)]
  [SigmaCompactSpace M] in
private theorem curvature_derivative_along_le_of_curvDerivNorm_one
    (g : SmoothRiemannianMetric I M) {C : Real}
    (hC : ∀ x : M, curvDerivNorm 1 g x ≤ C)
    (gamma : Real → M) (X Y Z : ∀ s, TangentSpace I (gamma s)) (t : Real)
    (hgamma : ContMDiff 𝓘(Real, Real) I ∞ gamma)
    (hX : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma s) (X s) : TangentBundle I M)))
    (hY : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma s) (Y s) : TangentBundle I M)))
    (hZ : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (gamma s) (Z s) : TangentBundle I M))) :
    let R := TwoParameterFields.curvDerivAlong (I := I) g gamma X Y Z t
    let D := (mfderiv 𝓘(Real, Real) I gamma t : Real →L[Real] TangentSpace I (gamma t)) 1
    Real.sqrt (g.inner (gamma t) R R) ≤
      C * Real.sqrt (g.inner (gamma t) D D) *
        Real.sqrt (g.inner (gamma t) (X t) (X t)) *
          Real.sqrt (g.inner (gamma t) (Y t) (Y t)) *
            Real.sqrt (g.inner (gamma t) (Z t) (Z t)) := by
  rw [curvDeriv_eq_nabla (I := I) g gamma X Y Z t hgamma hX hY hZ]
  exact nablaRiemannOp_le_of_curvDerivNorm_one (I := I) g hC
    (gamma t)
    ((mfderiv 𝓘(Real, Real) I gamma t : Real →L[Real] TangentSpace I (gamma t)) 1)
    (X t) (Y t) (Z t)

omit [CompleteSpace E] [NeZero (Module.finrank Real E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem sqrt_six_add_le
    (g : SmoothRiemannianMetric I M) (x : M)
    (a b c d e f : TangentSpace I x) :
    Real.sqrt (g.inner x (a + b + c + d + e + f)
      (a + b + c + d + e + f)) ≤
      Real.sqrt (g.inner x a a) +
        Real.sqrt (g.inner x b b) +
        Real.sqrt (g.inner x c c) +
        Real.sqrt (g.inner x d d) +
        Real.sqrt (g.inner x e e) +
        Real.sqrt (g.inner x f f) := by
  have hab := DifferentialGeometry.Geometry.Metric.Coordinates.sqrt_inner_add_le (I := I) g x a b
  have habc := DifferentialGeometry.Geometry.Metric.Coordinates.sqrt_inner_add_le (I := I) g x (a + b) c
  have habcd := DifferentialGeometry.Geometry.Metric.Coordinates.sqrt_inner_add_le (I := I) g x (a + b + c) d
  have habcde := DifferentialGeometry.Geometry.Metric.Coordinates.sqrt_inner_add_le (I := I) g x (a + b + c + d) e
  have habcdef := DifferentialGeometry.Geometry.Metric.Coordinates.sqrt_inner_add_le (I := I) g x
    (a + b + c + d + e) f
  linarith

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem jacobi_variation_force_le
    (g : SmoothRiemannianMetric I M) {C0 C1 : Real}
    (h0 : ∀ x : M, curvDerivNorm 0 g x ≤ C0)
    (h1 : ∀ x : M, curvDerivNorm 1 g x ≤ C1)
    (f : Real → Real → M)
    (V : ∀ s t : Real, TangentSpace I (f s t)) (t : Real)
    (hγt : ContMDiff 𝓘(Real, Real) I ∞ (fun v : Real => f 0 v))
    (hAt : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun v : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f 0 v) (TwoParameterFields.varFst (I := I) f 0 v) : TangentBundle I M)))
    (hTt : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun v : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f 0 v) (TwoParameterFields.varSnd (I := I) f 0 v) : TangentBundle I M)))
    (hJt : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun v : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f 0 v) (V 0 v) : TangentBundle I M)))
    (hγs : ContMDiff 𝓘(Real, Real) I ∞ (fun s : Real => f s t))
    (hJs : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f s t) (V s t) : TangentBundle I M)))
    (hTs : ContMDiff 𝓘(Real, Real) I.tangent ∞
      (fun s : Real =>
        (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f s t) (TwoParameterFields.varSnd (I := I) f s t) : TangentBundle I M))) :
    let A := TwoParameterFields.varFst (I := I) f 0 t
    let T := TwoParameterFields.varSnd (I := I) f 0 t
    let J := V 0 t
    let K := TwoParameterFields.covSnd (I := I) g f
      (fun s v => TwoParameterFields.varFst (I := I) f s v) 0 t
    let DJ := TwoParameterFields.covSnd (I := I) g f V 0 t
    let F := TwoParameterFields.jacobianVarForce (I := I) g f V t
    let L : TangentSpace I (f 0 t) → Real :=
      fun z => Real.sqrt (g.inner (f 0 t) z z)
    L F ≤
      C1 * L T * L A * L T * L J +
        C0 * L K * L T * L J +
        2 * (C0 * L A * L T * L DJ) +
        C1 * L A * L J * L T * L T +
        C0 * L J * L K * L T +
        C0 * L J * L T * L K := by
  let A := TwoParameterFields.varFst (I := I) f 0 t
  let T := TwoParameterFields.varSnd (I := I) f 0 t
  let J := V 0 t
  let K := TwoParameterFields.covSnd (I := I) g f
    (fun s v => TwoParameterFields.varFst (I := I) f s v) 0 t
  let DJ := TwoParameterFields.covSnd (I := I) g f V 0 t
  let L : TangentSpace I (f 0 t) → Real :=
    fun z => Real.sqrt (g.inner (f 0 t) z z)
  let F1 := TwoParameterFields.curvDerivAlong (I := I) g
    (fun v : Real => f 0 v)
    (fun v : Real => TwoParameterFields.varFst (I := I) f 0 v)
    (fun v : Real => TwoParameterFields.varSnd (I := I) f 0 v)
    (fun v : Real => V 0 v) t
  let F2 := TwoParameterFields.curvAlong (I := I) g
    (fun v : Real => f 0 v)
    (fun v : Real =>
      TwoParameterFields.covSnd (I := I) g f
        (fun s w => TwoParameterFields.varFst (I := I) f s w) 0 v)
    (fun v : Real => TwoParameterFields.varSnd (I := I) f 0 v)
    (fun v : Real => V 0 v) t
  let F3 := TwoParameterFields.varCurv (I := I) g f
    (fun s v => TwoParameterFields.covSnd (I := I) g f V s v) 0 t
  let F4 := TwoParameterFields.curvDerivAlong (I := I) g
    (fun s : Real => f s t) (fun s : Real => V s t)
    (fun s : Real => TwoParameterFields.varSnd (I := I) f s t)
    (fun s : Real => TwoParameterFields.varSnd (I := I) f s t) 0
  let F5 := TwoParameterFields.curvAlong (I := I) g
    (fun v : Real => f 0 v) (fun v : Real => V 0 v)
    (fun v : Real =>
      TwoParameterFields.covSnd (I := I) g f
        (fun s w => TwoParameterFields.varFst (I := I) f s w) 0 v)
    (fun v : Real => TwoParameterFields.varSnd (I := I) f 0 v) t
  let F6 := TwoParameterFields.curvAlong (I := I) g
    (fun v : Real => f 0 v) (fun v : Real => V 0 v)
    (fun v : Real => TwoParameterFields.varSnd (I := I) f 0 v)
    (fun v : Real =>
      TwoParameterFields.covSnd (I := I) g f
        (fun s w => TwoParameterFields.varFst (I := I) f s w) 0 v) t
  have hF1 : L F1 ≤ C1 * L T * L A * L T * L J := by
    have hD : ((mfderiv 𝓘(Real, Real) I (fun v : Real => f 0 v) t :
        Real →L[Real] TangentSpace I (f 0 t)) 1) =
        TwoParameterFields.varSnd (I := I) f 0 t := rfl
    simpa only [F1, L, T, A, J, TwoParameterFields.varSnd, hD] using
      (curvature_derivative_along_le_of_curvDerivNorm_one (I := I) g h1
        (fun v : Real => f 0 v)
        (fun v : Real => TwoParameterFields.varFst (I := I) f 0 v)
        (fun v : Real => TwoParameterFields.varSnd (I := I) f 0 v)
        (fun v : Real => V 0 v) t hγt hAt hTt hJt)
  have hF2 : L F2 ≤ C0 * L K * L T * L J := by
    simpa only [F2, L, K, T, J] using
      (curvature_along_le_of_curvDerivNorm_zero (I := I) g h0
        (fun v : Real => f 0 v)
        (fun v : Real =>
          TwoParameterFields.covSnd (I := I) g f
            (fun s w => TwoParameterFields.varFst (I := I) f s w) 0 v)
        (fun v : Real => TwoParameterFields.varSnd (I := I) f 0 v)
        (fun v : Real => V 0 v) t)
  have hF3 : L F3 ≤ C0 * L A * L T * L DJ := by
    simpa only [F3, L, A, T, DJ, TwoParameterFields.varCurv] using
      (curvature_along_le_of_curvDerivNorm_zero (I := I) g h0
        (fun v : Real => f 0 v)
        (fun v : Real => TwoParameterFields.varFst (I := I) f 0 v)
        (fun v : Real => TwoParameterFields.varSnd (I := I) f 0 v)
        (fun v : Real => TwoParameterFields.covSnd (I := I) g f V 0 v) t)
  have hF4 : L F4 ≤ C1 * L A * L J * L T * L T := by
    have hD : ((mfderiv 𝓘(Real, Real) I (fun s : Real => f s t) 0 :
        Real →L[Real] TangentSpace I (f 0 t)) 1) =
        TwoParameterFields.varFst (I := I) f 0 t := rfl
    simpa only [F4, L, A, J, T, TwoParameterFields.varFst, hD] using
      (curvature_derivative_along_le_of_curvDerivNorm_one (I := I) g h1
        (fun s : Real => f s t) (fun s : Real => V s t)
        (fun s : Real => TwoParameterFields.varSnd (I := I) f s t)
        (fun s : Real => TwoParameterFields.varSnd (I := I) f s t) 0 hγs hJs hTs hTs)
  have hF5 : L F5 ≤ C0 * L J * L K * L T := by
    simpa only [F5, L, J, K, T] using
      (curvature_along_le_of_curvDerivNorm_zero (I := I) g h0
        (fun v : Real => f 0 v) (fun v : Real => V 0 v)
        (fun v : Real =>
          TwoParameterFields.covSnd (I := I) g f
            (fun s w => TwoParameterFields.varFst (I := I) f s w) 0 v)
        (fun v : Real => TwoParameterFields.varSnd (I := I) f 0 v) t)
  have hF6 : L F6 ≤ C0 * L J * L T * L K := by
    simpa only [F6, L, J, T, K] using
      (curvature_along_le_of_curvDerivNorm_zero (I := I) g h0
        (fun v : Real => f 0 v) (fun v : Real => V 0 v)
        (fun v : Real => TwoParameterFields.varSnd (I := I) f 0 v)
        (fun v : Real =>
          TwoParameterFields.covSnd (I := I) g f
            (fun s w => TwoParameterFields.varFst (I := I) f s w) 0 v) t)
  have hF3two : L ((2 : Real) • F3) ≤ 2 * (C0 * L A * L T * L DJ) := by
    rw [show L ((2 : Real) • F3) = 2 * L F3 from by
      simpa only [L, abs_of_nonneg (by norm_num : (0 : Real) ≤ 2)] using
        (DifferentialGeometry.Geometry.Metric.Coordinates.sqrt_inner_smul (I := I) g (f 0 t) (2 : Real) F3)]
    exact mul_le_mul_of_nonneg_left hF3 (by norm_num)
  have hsum :
      L (F1 + F2 + (2 : Real) • F3 + F4 + F5 + F6) ≤
        L F1 + L F2 + L ((2 : Real) • F3) + L F4 + L F5 + L F6 :=
    sqrt_six_add_le (I := I) g (f 0 t)
      F1 F2 ((2 : Real) • F3) F4 F5 F6
  have hneg :
      L (-(F1 + F2 + (2 : Real) • F3 + F4 + F5 + F6)) =
        L (F1 + F2 + (2 : Real) • F3 + F4 + F5 + F6) := by
    simpa only [L, neg_one_smul, abs_neg, abs_one, one_mul] using
      (DifferentialGeometry.Geometry.Metric.Coordinates.sqrt_inner_smul (I := I) g (f 0 t) (-1 : Real)
        (F1 + F2 + (2 : Real) • F3 + F4 + F5 + F6))
  change L (TwoParameterFields.jacobianVarForce (I := I) g f V t) ≤
    C1 * L T * L A * L T * L J +
      C0 * L K * L T * L J +
      2 * (C0 * L A * L T * L DJ) +
      C1 * L A * L J * L T * L T +
      C0 * L J * L K * L T +
      C0 * L J * L T * L K
  rw [show TwoParameterFields.jacobianVarForce (I := I) g f V t =
      -(F1 + F2 + (2 : Real) • F3 + F4 + F5 + F6) from rfl, hneg]
  linarith




end DifferentialGeometry.Geometry.Comparison.Variation.Covariant
