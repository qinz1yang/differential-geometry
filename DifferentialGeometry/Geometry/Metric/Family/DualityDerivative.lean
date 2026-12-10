module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import DifferentialGeometry.Analysis.Calculus.Derivative.Product
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.IndexRaising

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Family

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def tensor0SCurryTwo {x : M}
    (Ric : TensorField.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2 x) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ((continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ :
    (TangentSpace I x [×1]→L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ))).comp
    (ContinuousMultilinearMap.curryLeft
      (show ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I x) ℝ from Ric))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp] theorem tensor0SCurryTwo_apply {x : M}
    (Ric : TensorField.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2 x)
    (X Y : TangentSpace I x) :
    tensor0SCurryTwo Ric X Y = Ric (fun i : Fin 2 => if i = 0 then X else Y) := by
  have hfun : (fun i : Fin 2 => if i = 0 then X else Y) = Fin.cons X (fun _ => Y) := by
    funext i
    fin_cases i <;> simp
  rw [hfun]
  change (continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ)
      ((ContinuousMultilinearMap.curryLeft
        (show ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I x) ℝ from Ric)) X)
      Y = Ric (Fin.cons X fun _ => Y)
  rw [continuousMultilinearCurryFin1_apply,
    ContinuousMultilinearMap.curryLeft_apply]
  congr 1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem hasDerivAt_of_basis_repr_hasDerivAt {Idx : Type*} [Fintype Idx] {x : M}
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (V : ℝ → TangentSpace I x) (c : Idx → ℝ) {t : ℝ}
    (h : ∀ k : Idx, HasDerivAt (fun r : ℝ => basis.repr (V r) k) (c k) t) :
    HasDerivAt V (∑ k : Idx, c k • basis k) t := by
  have hfun : V = fun r : ℝ => ∑ k : Idx, basis.repr (V r) k • basis k := by
    funext r
    exact (basis.sum_repr (V r)).symm
  rw [hfun]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (h k).smul_const (basis k)

theorem hasDerivWithinAt_of_inner_basis_hasDerivWithinAt {Idx : Type*} [Fintype Idx]
    {x : M} (g : ℝ → SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (V : ℝ → TangentSpace I x) (a : Idx → ℝ)
    (h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {s : Set ℝ} {t : ℝ}
    (hPDE : ∀ X Y : TangentSpace I x,
      HasDerivWithinAt (fun r : ℝ => (g r).inner x X Y) (h X Y) s t)
    (hlow : ∀ l : Idx,
      HasDerivWithinAt (fun r : ℝ => (g r).inner x (V r) (basis l)) (a l) s t) :
    HasDerivWithinAt V
      (raiseAt (I := I) (g t) x basis
        (fun l : Idx => a l - h (V t) (basis l))) s t := by
  classical
  have hInv : ∀ p l : Idx,
      ContinuousWithinAt (fun r => basisInvMetric (I := I) (g r) x basis p l) s t := by
    intro p l
    let G : ℝ → Matrix Idx Idx ℝ :=
      fun r => Matrix.of (fun i j => (g r).inner x (basis i) (basis j))
    have hG : ContinuousWithinAt G s t :=
      continuousWithinAt_pi.mpr fun i =>
        continuousWithinAt_pi.mpr fun j => (hPDE (basis i) (basis j)).continuousWithinAt
    have hprod : Matrix.of (basisInvMetric (I := I) (g t) x basis) * G t = 1 := by
      ext i j
      exact (TensorInner.Cotangent.basisInvMetric_isInverse (I := I) (g t) x basis i j).1
    have hdet : (G t).det ≠ 0 := Matrix.det_ne_zero_of_left_inverse hprod
    have hinverse : ContinuousAt Ring.inverse (G t).det := by
      simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ hdet)
    have hInvMatrix := (continuousAt_matrix_inv (G t) hinverse).comp_continuousWithinAt hG
    change ContinuousWithinAt (fun r => (G r)⁻¹) s t at hInvMatrix
    have hentry := continuousWithinAt_pi.mp (continuousWithinAt_pi.mp hInvMatrix p) l
    have hEq : ∀ r : ℝ, basisInvMetric (I := I) (g r) x basis =
        (Matrix.of (fun i j => (g r).inner x (basis i) (basis j)))⁻¹ := by
      intro r
      symm
      apply Matrix.inv_eq_left_inv
      ext i j
      exact (TensorInner.Cotangent.basisInvMetric_isInverse (I := I) (g r) x basis i j).1
    have hfun : (fun r => basisInvMetric (I := I) (g r) x basis p l) =
        fun r => (G r)⁻¹ p l := by
      funext r
      rw [hEq r]
    rw [hfun]
    exact hentry
  have hcont : ContinuousWithinAt V s t := by
    have hfun : V =
        fun r => raiseAt (I := I) (g r) x basis
          (fun l => (g r).inner x (V r) (basis l)) := by
      funext r
      exact (raiseAt_lower (I := I) (g r) x basis (V r)).symm
    rw [hfun]
    simp only [raiseAt_eq]
    refine tendsto_finsetSum Finset.univ ?_
    intro p _
    refine Filter.Tendsto.smul_const ?_ (basis p)
    refine tendsto_finsetSum Finset.univ ?_
    intro l _
    exact (hInv p l).mul (hlow l).continuousWithinAt
  have hc : ∀ p : Idx, ContinuousWithinAt (fun r : ℝ => basis.repr (V r) p) s t := by
    intro p
    have h := (LinearMap.toContinuousLinearMap
      (basis.coord p)).continuous.continuousAt.comp_continuousWithinAt hcont
    simpa [Function.comp_def, Module.Basis.coord_apply] using h
  have hfroz : ∀ l : Idx,
      HasDerivWithinAt (fun r : ℝ => (g t).inner x (V r) (basis l))
        (a l - h (V t) (basis l)) s t := by
    intro l
    have hgt : ∀ r : ℝ, (g t).inner x (V r) (basis l) =
        ∑ p : Idx, basis.repr (V r) p * (g t).inner x (basis p) (basis l) := by
      intro r
      conv_lhs => rw [← basis.sum_repr (V r)]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    have hgr : ∀ r : ℝ, (g r).inner x (V r) (basis l) =
        ∑ p : Idx, basis.repr (V r) p * (g r).inner x (basis p) (basis l) := by
      intro r
      conv_lhs => rw [← basis.sum_repr (V r)]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    have hsplit : ∀ r : ℝ,
        (g t).inner x (V r) (basis l) =
          (g r).inner x (V r) (basis l) +
            ∑ p : Idx, basis.repr (V r) p *
              ((g t).inner x (basis p) (basis l) - (g r).inner x (basis p) (basis l)) := by
      intro r
      rw [hgt r, hgr r, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    have hterm : ∀ p : Idx, HasDerivWithinAt
        (fun r : ℝ => basis.repr (V r) p *
          ((g t).inner x (basis p) (basis l) - (g r).inner x (basis p) (basis l)))
        (basis.repr (V t) p * (- h (basis p) (basis l))) s t := by
      intro p
      refine DifferentialGeometry.hasDerivWithinAt_mul_of_eq_zero (hc p) ?_ (sub_self _)
      have hsub := (hasDerivWithinAt_const t s
        ((g t).inner x (basis p) (basis l))).sub (hPDE (basis p) (basis l))
      have hsub' : HasDerivWithinAt
          (fun r : ℝ => (g t).inner x (basis p) (basis l) -
            (g r).inner x (basis p) (basis l))
          (0 - h (basis p) (basis l)) s t := by
        convert hsub using 1
      simpa only [zero_sub] using hsub' 
    have hsum : HasDerivWithinAt
        (fun r : ℝ => ∑ p : Idx, basis.repr (V r) p *
          ((g t).inner x (basis p) (basis l) - (g r).inner x (basis p) (basis l)))
        (∑ p : Idx, basis.repr (V t) p * (- h (basis p) (basis l))) s t :=
      HasDerivWithinAt.fun_sum fun p _ => hterm p
    have hval : (∑ p : Idx, basis.repr (V t) p * (- h (basis p) (basis l))) =
        - h (V t) (basis l) := by
      have hexp : h (V t) (basis l) =
          ∑ p : Idx, basis.repr (V t) p * h (basis p) (basis l) := by
        conv_lhs => rw [← basis.sum_repr (V t)]
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      rw [hexp, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    have hfun : (fun r : ℝ => (g t).inner x (V r) (basis l)) =
        (fun r : ℝ => (g r).inner x (V r) (basis l) +
          ∑ p : Idx, basis.repr (V r) p *
            ((g t).inner x (basis p) (basis l) - (g r).inner x (basis p) (basis l))) :=
      funext hsplit
    rw [hfun]
    convert (hlow l).add hsum using 1
    rw [hval]
    ring
  have hVrepr : ∀ r : ℝ,
      V r = ∑ p : Idx, (∑ l : Idx, basisInvMetric (I := I) (g t) x basis p l *
        ((g t).inner x (V r) (basis l))) • basis p := by
    intro r
    have h := raiseAt_lower (I := I) (g t) x basis (V r)
    rw [raiseAt_eq] at h
    exact h.symm
  have hderiv : HasDerivWithinAt
      (fun r : ℝ => ∑ p : Idx, (∑ l : Idx,
        basisInvMetric (I := I) (g t) x basis p l *
          ((g t).inner x (V r) (basis l))) • basis p)
      (∑ p : Idx, (∑ l : Idx, basisInvMetric (I := I) (g t) x basis p l *
        (a l - h (V t) (basis l))) • basis p) s t :=
    HasDerivWithinAt.fun_sum fun p _ =>
      (HasDerivWithinAt.fun_sum fun l _ => (hfroz l).const_mul _).smul_const (basis p)
  rw [raiseAt_eq]
  exact hderiv.congr (fun y _ => hVrepr y) (hVrepr t)

theorem hasDerivAt_of_inner_basis_hasDerivAt {Idx : Type*} [Fintype Idx]
    {x : M} (g : ℝ → SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (V : ℝ → TangentSpace I x) (a : Idx → ℝ)
    (h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {t : ℝ}
    (hPDE : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : ℝ => (g r).inner x X Y) (h X Y) t)
    (hlow : ∀ l : Idx,
      HasDerivAt (fun r : ℝ => (g r).inner x (V r) (basis l)) (a l) t) :
    HasDerivAt V
      (raiseAt (I := I) (g t) x basis
        (fun l : Idx => a l - h (V t) (basis l))) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_of_inner_basis_hasDerivWithinAt g basis V a h
    (fun X Y => (hPDE X Y).hasDerivWithinAt)
    (fun l => (hlow l).hasDerivWithinAt)

theorem hasDerivAt_inner_of_hasDerivAt {n : ℕ} {x : M}
    (g : ℝ → SmoothRiemannianMetric I M)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (V : ℝ → TangentSpace I x) (V' : TangentSpace I x)
    (h : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {t : ℝ}
    (hPDE : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : ℝ => (g r).inner x X Y) (h X Y) t)
    (hV : HasDerivAt V V' t) (Y : TangentSpace I x) :
    HasDerivAt (fun r : ℝ => (g r).inner x (V r) Y)
      (h (V t) Y + (g t).inner x V' Y) t := by
  classical
  have hcoord : ∀ p : Fin n,
      HasDerivAt (fun r : ℝ => basis.repr (V r) p) (basis.repr V' p) t := by
    intro p
    have hL : HasDerivAt
        (fun r : ℝ => (LinearMap.toContinuousLinearMap (basis.coord p)) (V r))
        ((LinearMap.toContinuousLinearMap (basis.coord p)) V') t :=
      (LinearMap.toContinuousLinearMap (basis.coord p)).hasFDerivAt.comp_hasDerivAt t hV
    simpa using hL
  have hfun : (fun r : ℝ => (g r).inner x (V r) Y) =
      fun r : ℝ => ∑ p : Fin n, basis.repr (V r) p * (g r).inner x (basis p) Y := by
    funext r
    conv_lhs => rw [← basis.sum_repr (V r)]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have hterm : ∀ p : Fin n, HasDerivAt
      (fun r : ℝ => basis.repr (V r) p * (g r).inner x (basis p) Y)
      (basis.repr V' p * (g t).inner x (basis p) Y +
        basis.repr (V t) p * h (basis p) Y) t :=
    fun p => (hcoord p).mul (hPDE (basis p) Y)
  have hderiv : HasDerivAt
      (fun r : ℝ => ∑ p : Fin n, basis.repr (V r) p * (g r).inner x (basis p) Y)
      (∑ p : Fin n, (basis.repr V' p * (g t).inner x (basis p) Y +
        basis.repr (V t) p * h (basis p) Y)) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun p _ => hterm p
  rw [hfun]
  convert hderiv using 1
  have hVexp : h (V t) Y = ∑ p : Fin n, basis.repr (V t) p * h (basis p) Y := by
    conv_lhs => rw [← basis.sum_repr (V t)]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have hV'exp : (g t).inner x V' Y =
      ∑ p : Fin n, basis.repr V' p * (g t).inner x (basis p) Y := by
    conv_lhs => rw [← basis.sum_repr V']
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  rw [hVexp, hV'exp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

end DifferentialGeometry.Geometry.Metric.Family
