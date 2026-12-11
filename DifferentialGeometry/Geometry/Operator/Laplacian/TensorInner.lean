module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ProductLeibniz
public import DifferentialGeometry.Geometry.Metric.QuadraticBounds.FiniteArrayNorm
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import DifferentialGeometry.Geometry.Operator.Family.Basic
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Norm.BochnerIdentity
public import DifferentialGeometry.Geometry.TensorField.Smoothness
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Smoothness
import all DifferentialGeometry.Geometry.Operator.Family.Basic

public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Operator

noncomputable section

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Coordinates.NablaComponents.OneForm
open scoped Manifold ContDiff BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem metricTrace0S2TensorInBasis_tensor0SProductNabla2
    {p q : Nat} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (A : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ p)
    (nablaA : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ (p + 1))
    (nabla2A : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ (p + 2))
    (B : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ q)
    (nablaB : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ (q + 1))
    (nabla2B : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ (q + 2)) :
    metricTrace0S2TensorInBasis (I := I) basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
        (TensorNabla.Tensor0S.Algebra.tensor0SProductNabla2 A nablaA nabla2A B nablaB nabla2B x) =
      (metricTrace0S2TensorInBasis (I := I) basis
          (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2A x)).product (B x) +
        (A x).product
          (metricTrace0S2TensorInBasis (I := I) basis
            (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2B x)) +
        (2 : Real) • ∑ e : Idx,
          (TensorField.tensor0SCurry (I := I) (M := M) p x (nablaA x) (basis e)).product
            (TensorField.tensor0SCurry (I := I) (M := M) q x (nablaB x) (basis e)) := by
  apply TensorField.tensor0SSpace_ext (I := I) (p + q) x
  intro v
  let vA : Fin p -> TangentSpace I x := v ∘ Fin.castAdd q
  let vB : Fin q -> TangentSpace I x := v ∘ Fin.natAdd p
  have hv : Fin.append vA vB = v := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro a
      simp [vA, Fin.append]
    · intro b
      simp [vB, Fin.append]
  have hvA : Fin.append vA vB ∘ Fin.castAdd q = vA := by
    rw [hv]
  have hvB : Fin.append vA vB ∘ Fin.natAdd p = vB := by
    rw [hv]
  have hcollapse (F : Idx -> Idx -> Real) :
      (∑ i : Idx, ∑ j : Idx, if i = j then F i j else 0) =
        ∑ i : Idx, F i i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [metricTrace0S2TensorInBasis_apply]
  unfold metricTrace0S2InBasis
  simp only [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, ite_mul, one_mul, zero_mul]
  rw [hcollapse]
  rw [show v = Fin.append vA vB from hv.symm]
  simp_rw [show ∀ e : Idx,
      metricTraceInput (I := I) (basis e) (basis e) (Fin.append vA vB) =
        Fin.cons (basis e) (Fin.cons (basis e) (Fin.append vA vB)) by
    intro e
    rfl]
  simp_rw [TensorNabla.Tensor0S.Algebra.tensor0SProductNabla2_apply A nablaA nabla2A B nablaB nabla2B
    x]
  simp only [add_apply, TensorField.Tensor0SSpace.smul_apply,
    sum_apply, TensorField.Tensor0SSpace.product_apply,
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_apply_cons, smul_eq_mul]
  rw [metricTrace0S2TensorInBasis_apply,
    metricTrace0S2TensorInBasis_apply]
  unfold metricTrace0S2InBasis
  simp only [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, ite_mul, one_mul, zero_mul]
  rw [hvA, hvB]
  rw [hcollapse, hcollapse]
  simp_rw [show ∀ e : Idx,
      metricTraceInput (I := I) (basis e) (basis e) vA =
        Fin.cons (basis e) (Fin.cons (basis e) vA) by
    intro e
    rfl]
  simp_rw [show ∀ e : Idx,
      metricTraceInput (I := I) (basis e) (basis e) vB =
        Fin.cons (basis e) (Fin.cons (basis e) vB) by
    intro e
    rfl]
  simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  have hcomm :
      (∑ e : Idx,
          nabla2A x (Fin.cons (basis e) (Fin.cons (basis e) vA)) * B x vB) =
        ∑ e : Idx,
          B x vB * nabla2A x (Fin.cons (basis e) (Fin.cons (basis e) vA)) := by
    apply Finset.sum_congr rfl
    intro e _
    rw [mul_comm]
  rw [hcomm]
  have hcross :
      (2 : Real) • ∑ e : Idx,
          nablaA x (Fin.cons (basis e) vA) *
            nablaB x (Fin.cons (basis e) vB) =
        ∑ e : Idx,
          (2 : Real) * (nablaA x (Fin.cons (basis e) vA) *
            nablaB x (Fin.cons (basis e) vB)) := by
    change (2 : Real) * (∑ e : Idx,
      nablaA x (Fin.cons (basis e) vA) *
        nablaB x (Fin.cons (basis e) vB)) = _
    rw [Finset.mul_sum]
  rw [← hcross]
  let first : Real := ∑ e : Idx,
    B x vB * nabla2A x (Fin.cons (basis e) (Fin.cons (basis e) vA))
  let cross : Real := ∑ e : Idx,
    nablaA x (Fin.cons (basis e) vA) *
      nablaB x (Fin.cons (basis e) vB)
  let second : Real := ∑ e : Idx,
    A x vA * nabla2B x (Fin.cons (basis e) (Fin.cons (basis e) vB))
  have htwo : (2 : Real) • cross = cross + cross := by
    change (2 : Real) * cross = cross + cross
    ring
  rw [htwo]
  change first + cross + cross + second =
    first + second + (cross + cross)
  ac_rfl

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
private theorem inner0S_sum_smul_left {s : ℕ} {Idx : Type*} [Fintype Idx]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (x : M)
    (c : Idx -> Idx -> Real)
    (T : Idx -> Idx -> TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (S : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x) :
    inner0S (I := I) g x s (∑ i : Idx, ∑ j : Idx, c i j • T i j) S =
      ∑ i : Idx, ∑ j : Idx, c i j * inner0S (I := I) g x s (T i j) S := by
  classical
  simp only [inner0S, DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply]
  simp only [smul_eq_mul]

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
private theorem inner0S_sum_smul_right {s : ℕ} {Idx : Type*} [Fintype Idx]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (x : M)
    (c : Idx -> Idx -> Real)
    (T : Idx -> Idx -> TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (S : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x) :
    inner0S (I := I) g x s S (∑ i : Idx, ∑ j : Idx, c i j • T i j) =
      ∑ i : Idx, ∑ j : Idx, c i j * inner0S (I := I) g x s S (T i j) := by
  classical
  rw [inner0S_symm (I := I) g x S (∑ i : Idx, ∑ j : Idx, c i j • T i j)]
  rw [inner0S_sum_smul_left (I := I) g x c T S]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inner0S_symm (I := I) g x (T i j) S]

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem hessianSec_inner0S_slots {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov (∞ : WithTop ℕ∞))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (A B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaA : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (nablaB : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (hA : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov A nablaA)
    (h2A : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) cov nablaA nabla2A)
    (hB : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov B nablaB)
    (h2B : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) cov nablaB nabla2B)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x : M) (Y : TangentSpace I x) :
    hessianSec (I := I) cov hcov
        (fun y : M => inner0S (I := I) g y s (A y) (B y))
        (TensorField.contMDiff_inner0S g A B) x (vec2 (I := I) (X x) Y) =
      inner0S (I := I) g x s
        (freezeFirstTwoArgs0S (I := I) (nabla2A x) (X x) Y) (B x) +
      inner0S (I := I) g x s
        (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaA x) Y)
        (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaB x) (X x)) +
      inner0S (I := I) g x s
        (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaA x) (X x))
        (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaB x) Y) +
      inner0S (I := I) g x s (A x)
        (freezeFirstTwoArgs0S (I := I) (nabla2B x) (X x) Y) := by
  classical
  let phi : M -> Real := fun y => inner0S (I := I) g y s (A y) (B y)
  have hphi : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) phi := TensorField.contMDiff_inner0S g A B
  let du : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 :=
    duSec (I := I) phi hphi
  let Z : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Y).choose
  have hZ : Z x = Y :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Y).choose_spec
  have hHess := hessianSec_realizesAt (I := I) cov hcov phi hphi x
  have hduZ : ∀ y : M,
      du y (fun _ : Fin 1 => Z y) =
        inner0S (I := I) g y s (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaA Z y) (B y) +
          inner0S (I := I) g y s (A y) (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaB Z y) := by
    intro y
    rw [duSec_apply]
    rw [differential1FormFun_apply_eq_mvfderiv]
    have hL := inner0S_nabla (I := I) cov g hmc A B Z y
    have hAderiv :
        TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s cov Z A y =
          TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s y (nablaA y) (Z y) := by
      ext v
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_apply_cons]
      exact (TensorNabla.Iterated.TotalNabla0SRealizes.apply (I := I) hA Z y v).symm
    have hBderiv :
        TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s cov Z B y =
          TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s y (nablaB y) (Z y) := by
      ext v
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_apply_cons]
      exact (TensorNabla.Iterated.TotalNabla0SRealizes.apply (I := I) hB Z y v).symm
    rw [hL, hAderiv, hBderiv]
    rw [Bochner.Tensor.Norm.partialEval0SField_apply, Bochner.Tensor.Norm.partialEval0SField_apply]
  have hfun :
      (fun y : M => du y (fun _ : Fin 1 => Z y)) =
        fun y : M =>
          inner0S (I := I) g y s (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaA Z y) (B y) +
            inner0S (I := I) g y s (A y) (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaB Z y) :=
    funext hduZ
  have hFmdiff : MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M =>
        inner0S (I := I) g y s (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaA Z y) (B y)) x :=
    Bochner.Tensor.Norm.inner0S_mdiff (I := I) g (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaA Z) B x
  have hGmdiff : MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M =>
        inner0S (I := I) g y s (A y) (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaB Z y)) x :=
    Bochner.Tensor.Norm.inner0S_mdiff (I := I) g A (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaB Z) x
  have hderF :
      mvfderiv (I := I)
        (fun y : M =>
          inner0S (I := I) g y s (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaA Z y) (B y)) x (X x) =
        inner0S (I := I) g x s
          (freezeFirstTwoArgs0S (I := I) (nabla2A x) (X x) (Z x)) (B x) +
        inner0S (I := I) g x s
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaA x)
            ((cov (fun y : M => Z y) x) (X x))) (B x) +
        inner0S (I := I) g x s
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaA x) (Z x))
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaB x) (X x)) := by
    have h := inner0S_nabla (I := I) cov g hmc (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaA Z) B X x
    have hP := Bochner.Tensor.Norm.nabla_partialEval0S (I := I) cov nablaA nabla2A h2A X Z x
    have hBderiv :
        TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s cov X B x =
          TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaB x) (X x) := by
      ext v
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_apply_cons]
      exact (TensorNabla.Iterated.TotalNabla0SRealizes.apply (I := I) hB X x v).symm
    have hPx : Bochner.Tensor.Norm.partialEval0SField (I := I) nablaA Z x =
        TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaA x) (Z x) :=
      Bochner.Tensor.Norm.partialEval0SField_apply (I := I) nablaA Z x
    have hadd : ∀ (P Q R : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x),
        inner0S (I := I) g x s (P + Q) R =
          inner0S (I := I) g x s P R + inner0S (I := I) g x s Q R := by
      intro P Q R
      simp only [inner0S, DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_add, LinearMap.add_apply]
    rw [h, hP, hBderiv, hPx]
    rw [hadd]
  have hderG :
      mvfderiv (I := I)
        (fun y : M =>
          inner0S (I := I) g y s (A y) (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaB Z y)) x (X x) =
        inner0S (I := I) g x s
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaA x) (X x))
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaB x) (Z x)) +
        inner0S (I := I) g x s (A x)
          (freezeFirstTwoArgs0S (I := I) (nabla2B x) (X x) (Z x)) +
        inner0S (I := I) g x s (A x)
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaB x)
            ((cov (fun y : M => Z y) x) (X x))) := by
    have h := inner0S_nabla (I := I) cov g hmc A (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaB Z) X x
    have hAderiv :
        TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s cov X A x =
          TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaA x) (X x) := by
      ext v
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_apply_cons]
      exact (TensorNabla.Iterated.TotalNabla0SRealizes.apply (I := I) hA X x v).symm
    have hQ := Bochner.Tensor.Norm.nabla_partialEval0S (I := I) cov nablaB nabla2B h2B X Z x
    have hQx : Bochner.Tensor.Norm.partialEval0SField (I := I) nablaB Z x =
        TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaB x) (Z x) :=
      Bochner.Tensor.Norm.partialEval0SField_apply (I := I) nablaB Z x
    have hadd : ∀ (P Q R : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x),
        inner0S (I := I) g x s P (Q + R) =
          inner0S (I := I) g x s P Q + inner0S (I := I) g x s P R := by
      intro P Q R
      simp only [inner0S, DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_add]
    rw [h, hAderiv, hQ, hQx]
    rw [hadd]
    ring
  have hcorr : du x (fun _ : Fin 1 => (cov (fun y : M => Z y) x) (X x)) =
      inner0S (I := I) g x s
        (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaA x)
          ((cov (fun y : M => Z y) x) (X x))) (B x) +
      inner0S (I := I) g x s (A x)
        (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaB x)
          ((cov (fun y : M => Z y) x) (X x))) := by
    rw [duSec_apply]
    rw [differential1FormFun_apply_eq_mvfderiv]
    let W : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x
        ((cov (fun y : M => Z y) x) (X x))).choose
    have hW : W x = (cov (fun y : M => Z y) x) (X x) :=
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x
        ((cov (fun y : M => Z y) x) (X x))).choose_spec
    have hL := inner0S_nabla (I := I) cov g hmc A B W x
    have hAderiv :
        TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s cov W A x =
          TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaA x) (W x) := by
      ext v
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_apply_cons]
      exact (TensorNabla.Iterated.TotalNabla0SRealizes.apply (I := I) hA W x v).symm
    have hBderiv :
        TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s cov W B x =
          TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaB x) (W x) := by
      ext v
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_apply_cons]
      exact (TensorNabla.Iterated.TotalNabla0SRealizes.apply (I := I) hB W x v).symm
    rw [← hW, hL, hAderiv, hBderiv, hW]
  have hEval' :
      (TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 cov X du x)
        (fun _ : Fin 1 => Y) =
      mvfderiv (I := I) (fun y : M => du y (fun _ : Fin 1 => Z y)) x (X x) -
        du x (fun _ : Fin 1 => (cov (fun y : M => Z y) x) (X x)) := by
    simpa [hZ] using (nabla0SFun_one_eval_smooth_slots (I := I) cov X Z du x)
  have hfun' :
      mvfderiv (I := I) (fun y : M => du y (fun _ : Fin 1 => Z y)) x (X x) =
        mvfderiv (I := I)
            (fun y : M =>
              inner0S (I := I) g y s (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaA Z y) (B y)) x (X x) +
          mvfderiv (I := I)
            (fun y : M =>
              inner0S (I := I) g y s (A y) (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaB Z y)) x (X x) := by
    rw [hfun]
    change mvfderiv (I := I)
        ((fun y : M =>
            inner0S (I := I) g y s (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaA Z y) (B y)) +
          (fun y : M =>
            inner0S (I := I) g y s (A y) (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaB Z y))) x (X x) =
      mvfderiv (I := I)
          (fun y : M =>
            inner0S (I := I) g y s (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaA Z y) (B y)) x (X x) +
        mvfderiv (I := I)
          (fun y : M =>
            inner0S (I := I) g y s (A y) (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaB Z y)) x (X x)
    rw [mvfderiv_add (I := I)
      (g := fun y : M =>
        inner0S (I := I) g y s (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaA Z y) (B y))
      (g' := fun y : M =>
        inner0S (I := I) g y s (A y) (Bochner.Tensor.Norm.partialEval0SField (I := I) nablaB Z y))
      (x := x) hFmdiff hGmdiff]
    rw [add_apply]
  have hmain :
      (TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 cov X du x)
        (fun _ : Fin 1 => Y) =
      inner0S (I := I) g x s
        (freezeFirstTwoArgs0S (I := I) (nabla2A x) (X x) (Z x)) (B x) +
      inner0S (I := I) g x s
        (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaA x) (Z x))
        (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaB x) (X x)) +
      inner0S (I := I) g x s
        (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaA x) (X x))
        (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaB x) (Z x)) +
      inner0S (I := I) g x s (A x)
        (freezeFirstTwoArgs0S (I := I) (nabla2B x) (X x) (Z x)) := by
    rw [hEval']
    rw [hfun']
    rw [hderF, hderG]
    rw [hcorr]
    ring
  rw [show hessianSec (I := I) cov hcov phi hphi x (vec2 (I := I) (X x) Y) =
        (TensorNabla.nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 cov X du x)
          (fun _ : Fin 1 => Y) from by
    simpa [nablaDuAt, du] using (hHess X Y)]
  rw [hmain]
  rw [hZ]

omit [CompleteSpace E] [SigmaCompactSpace M] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [T2Space M] in
private theorem metricTraceInput_elim0_eq_vec2 {x : M} (X Y : TangentSpace I x) :
    metricTraceInput (I := I) X Y Fin.elim0 = vec2 (I := I) X Y := by
  funext i
  fin_cases i <;> rfl

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem laplacianAt_inner0S_eq_orthonormal
    {s : ℕ} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real}
    {t : Real} {x : M}
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaA : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaB : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (hA : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s (G.connection t) A nablaA)
    (h2A : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) (G.connection t) nablaA nabla2A)
    (hB : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s (G.connection t) B nablaB)
    (h2B : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) (G.connection t) nablaB nabla2B)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally (G.connection t)
      (∞ : WithTop ℕ∞))
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j,
      (G.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    Family.laplacianAt (I := I) G t
        (fun y : M => inner0S (I := I) (G.metric t) y s (A y) (B y)) x =
      inner0S (I := I) (G.metric t) x s
          (metricTrace0S2TensorInBasis (I := I) basis
            (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2A x)) (B x) +
        2 * ∑ e : Idx,
          inner0S (I := I) (G.metric t) x s
            (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
              (nablaA x) (basis e))
            (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
              (nablaB x) (basis e)) +
        inner0S (I := I) (G.metric t) x s (A x)
          (metricTrace0S2TensorInBasis (I := I) basis
            (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2B x)) := by
  classical
  let g : DifferentialGeometry.SmoothRiemannianMetric I M := G.metric t
  let cov : CovariantDerivative I E (TangentSpace I : M -> Type _) := G.connection t
  have hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g := by
    simpa [cov, g] using G.metricCompatible t
  let phi : M -> Real := fun y => inner0S (I := I) g y s (A y) (B y)
  have hphi : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) phi :=
    TensorField.contMDiff_inner0S g A B
  have hlap : ScalarLaplacianRealizesTraceAt (I := I) cov g phi
      (hessianSec (I := I) cov hcov phi hphi x) :=
    scalarLap_smooth (I := I) (M := M) (cov := cov) hcov g hmc phi hphi
  have hlapAt : Family.laplacianAt (I := I) G t phi x =
      metricTraceFirstTwo0SAt (I := I) g
        (hessianSec (I := I) cov hcov phi hphi x) Fin.elim0 := by
    simpa [Family.laplacianAt, phi, g, cov, ScalarLaplacianRealizesTraceAt] using hlap
  rw [hlapAt]
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth
  rw [metricTraceFirstTwo0SAt_eq_sum_basis g basis
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) hinv
    (hessianSec (I := I) cov hcov phi hphi x) Fin.elim0]
  let Ei : Idx -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) := fun i =>
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (basis i)).choose
  have hEi : ∀ i : Idx, Ei i x = basis i := fun i =>
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (basis i)).choose_spec
  have hslot : ∀ i j : Idx,
      (hessianSec (I := I) cov hcov phi hphi x)
          (vec2 (I := I) (basis i) (basis j)) =
        inner0S (I := I) g x s
            (freezeFirstTwoArgs0S (I := I) (nabla2A x) (basis i) (basis j)) (B x) +
          inner0S (I := I) g x s
            (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
              (nablaA x) (basis j))
            (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
              (nablaB x) (basis i)) +
          inner0S (I := I) g x s
            (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
              (nablaA x) (basis i))
            (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
              (nablaB x) (basis j)) +
          inner0S (I := I) g x s (A x)
            (freezeFirstTwoArgs0S (I := I) (nabla2B x) (basis i) (basis j)) := by
    intro i j
    simpa [phi, hEi i] using
      hessianSec_inner0S_slots (I := I) cov hcov g hmc A B
        nablaA nabla2A nablaB nabla2B hA h2A hB h2B (Ei i) x (basis j)
  have hsumA :
      (∑ i : Idx, ∑ j : Idx,
          DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric i j * inner0S (I := I) g x s
            (freezeFirstTwoArgs0S (I := I) (nabla2A x) (basis i) (basis j)) (B x)) =
        inner0S (I := I) g x s
          (metricTrace0S2TensorInBasis (I := I) basis
            (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2A x)) (B x) := by
    rw [metricTrace0S2TensorInBasis]
    exact (inner0S_sum_smul_left (I := I) g x DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric
      (fun i j : Idx => freezeFirstTwoArgs0S (I := I) (nabla2A x) (basis i) (basis j))
      (B x)).symm
  have hsumB :
      (∑ i : Idx, ∑ j : Idx,
          DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric i j * inner0S (I := I) g x s (A x)
            (freezeFirstTwoArgs0S (I := I) (nabla2B x) (basis i) (basis j))) =
        inner0S (I := I) g x s (A x)
          (metricTrace0S2TensorInBasis (I := I) basis
            (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2B x)) := by
    rw [metricTrace0S2TensorInBasis]
    exact (inner0S_sum_smul_right (I := I) g x DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric
      (fun i j : Idx => freezeFirstTwoArgs0S (I := I) (nabla2B x) (basis i) (basis j))
      (A x)).symm
  have hcross1 :
      (∑ i : Idx, ∑ j : Idx,
          DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric i j * inner0S (I := I) g x s
            (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
              (nablaA x) (basis j))
            (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
              (nablaB x) (basis i))) =
        ∑ e : Idx, inner0S (I := I) g x s
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
            (nablaA x) (basis e))
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
            (nablaB x) (basis e)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric_apply_self, one_mul]
    · intro j _ hji
      rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx) i j = 0 from
        DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric_eq_zero_of_ne (Ne.symm hji), zero_mul]
    · intro hni
      exact absurd (Finset.mem_univ i) hni
  have hcross2 :
      (∑ i : Idx, ∑ j : Idx,
          DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric i j * inner0S (I := I) g x s
            (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
              (nablaA x) (basis i))
            (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
              (nablaB x) (basis j))) =
        ∑ e : Idx, inner0S (I := I) g x s
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
            (nablaA x) (basis e))
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
            (nablaB x) (basis e)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric_apply_self, one_mul]
    · intro j _ hji
      rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx) i j = 0 from
        DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric_eq_zero_of_ne (Ne.symm hji), zero_mul]
    · intro hni
      exact absurd (Finset.mem_univ i) hni
  unfold metricTrace0S2InBasis
  simp_rw [metricTraceInput_elim0_eq_vec2]
  calc
    (∑ i : Idx, ∑ j : Idx,
        DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric i j *
          (hessianSec (I := I) cov hcov phi hphi x)
            (vec2 (I := I) (basis i) (basis j))) =
      ∑ i : Idx, ∑ j : Idx,
        DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric i j *
          (inner0S (I := I) g x s
              (freezeFirstTwoArgs0S (I := I) (nabla2A x) (basis i) (basis j)) (B x) +
            inner0S (I := I) g x s
              (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
                (nablaA x) (basis j))
              (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
                (nablaB x) (basis i)) +
            inner0S (I := I) g x s
              (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
                (nablaA x) (basis i))
              (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
                (nablaB x) (basis j)) +
            inner0S (I := I) g x s (A x)
              (freezeFirstTwoArgs0S (I := I) (nabla2B x) (basis i) (basis j))) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hslot i j]
    _ = _ := by
      simp_rw [mul_add]
      simp only [Finset.sum_add_distrib]
      rw [hsumA, hcross1, hcross2, hsumB]
      simp only [g]
      ring

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem ricciReaction0S_eq_inner_covariantEndomorphismAction0S_add_of_symmetric
    {s : Nat} {x : M}
    (g : SmoothRiemannianMetric I M)
    (Q : TensorField.Tensor0SSpace 2 I x)
    (A B : TensorField.Tensor0SSpace s I x)
    (L : TangentSpace I x →L[Real] TangentSpace I x)
    (hQ : ∀ X Y : TangentSpace I x,
      Q (fun a : Fin 2 => if a = 0 then X else Y) =
        Q (fun a : Fin 2 => if a = 0 then Y else X))
    (hL : ∀ X Y : TangentSpace I x,
      g.inner x (L X) Y = Q (fun a : Fin 2 => if a = 0 then X else Y)) :
    metricVariationPairing0S (I := I) g x s Q A B =
      inner0S (I := I) g x s
          (covariantEndomorphismAction0S (I := I) A L) B +
        inner0S (I := I) g x s A
          (covariantEndomorphismAction0S (I := I) B L) := by
  classical
  let basis := Module.finBasis Real (TangentSpace I x)
  let gInv := DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) g x basis
  let q : Fin (Module.finrank Real (TangentSpace I x)) →
      Fin (Module.finrank Real (TangentSpace I x)) → Real := fun i j =>
    Q (fun a : Fin 2 => if a = 0 then basis i else basis j)
  let raised : Fin (Module.finrank Real (TangentSpace I x)) →
      Fin (Module.finrank Real (TangentSpace I x)) → Real := fun i e =>
    ∑ j, gInv e j * q i j
  let cA : (Fin s → Fin (Module.finrank Real (TangentSpace I x))) → Real :=
    fun slots => tensor0SComponent (I := I) A basis slots
  let cB : (Fin s → Fin (Module.finrank Real (TangentSpace I x))) → Real :=
    fun slots => tensor0SComponent (I := I) B basis slots
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv := by
    simpa only [gInv] using DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_isInverse (I := I) g x basis
  have hgInv : ∀ i j, gInv i j = gInv j i := by
    intro i j
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_symm (I := I) g x basis i j
  have hq : ∀ i j, q i j = q j i := by
    intro i j
    exact hQ (basis i) (basis j)
  have hLcomp : ∀ i e, basis.repr (L (basis i)) e = raised i e := by
    intro i e
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.basis_repr_eq_sum_inv_inner (I := I) g x basis gInv hinv]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hL]
  have hinner (C D : TensorField.Tensor0SSpace s I x) :
      inner0S (I := I) g x s C
          (covariantEndomorphismAction0S (I := I) D L) =
        coordContract gInv
          (fun slots => tensor0SComponent (I := I) C basis slots)
          (covariantEndomorphismActionArray raised
            (fun slots => tensor0SComponent (I := I) D basis slots)) := by
    rw [inner0S_eq_coord (I := I) g x s basis gInv hinv C
      (covariantEndomorphismAction0S (I := I) D L)]
    rw [← coordContract_eq_coordInner0S (I := I) gInv C
      (covariantEndomorphismAction0S (I := I) D L) basis]
    change coordContract gInv
        (fun slots => tensor0SComponent (I := I) C basis slots)
        (fun slots => tensor0SComponent (I := I)
          (covariantEndomorphismAction0S (I := I) D L) basis slots) = _
    congr 1
    funext slots
    rw [tensor0SComponent_covariantEndomorphismAction0S]
    congr 1
    funext i e
    exact hLcomp i e
  have hreaction :
      metricVariationPairing0S (I := I) g x s Q A B =
        2 * coordContract gInv cA (covariantEndomorphismActionArray raised cB) := by
    simpa only [metricVariationPairing0S, basis, gInv, q, raised, cA, cB] using
      DifferentialGeometry.Geometry.Metric.QuadraticBounds.metricVariationContract_eq_coordContract
        gInv q cA cB
  have hcoord :
      coordContract gInv cB (covariantEndomorphismActionArray raised cA) =
        coordContract gInv cA (covariantEndomorphismActionArray raised cB) := by
    have hsymm := DifferentialGeometry.Geometry.Metric.QuadraticBounds.metricVariationContract_symm gInv q cA cB hgInv hq
    rw [DifferentialGeometry.Geometry.Metric.QuadraticBounds.metricVariationContract_eq_coordContract,
      DifferentialGeometry.Geometry.Metric.QuadraticBounds.metricVariationContract_eq_coordContract] at hsymm
    change 2 * coordContract gInv cA (covariantEndomorphismActionArray raised cB) =
      2 * coordContract gInv cB (covariantEndomorphismActionArray raised cA) at hsymm
    linarith
  have hright :
      inner0S (I := I) g x s A
          (covariantEndomorphismAction0S (I := I) B L) =
        coordContract gInv cA (covariantEndomorphismActionArray raised cB) := by
    simpa only [cA, cB] using hinner A B
  have hleft :
      inner0S (I := I) g x s
          (covariantEndomorphismAction0S (I := I) A L) B =
        coordContract gInv cA (covariantEndomorphismActionArray raised cB) := by
    rw [inner0S_symm (I := I) g x
      (covariantEndomorphismAction0S (I := I) A L) B]
    rw [show inner0S (I := I) g x s B
        (covariantEndomorphismAction0S (I := I) A L) =
          coordContract gInv cB (covariantEndomorphismActionArray raised cA) by
      simpa only [cA, cB] using hinner B A]
    exact hcoord
  rw [hreaction, hleft, hright]
  ring

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem inner0S_time_deriv_sub_laplacianAt_eq_orthonormal
    {s : ℕ} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real}
    {t : Real} {x : M}
    (Q : TensorField.Tensor0SSpace 2 I x)
    (A : Real -> TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (nablaA : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 2))
    (B : Real -> TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (nablaB : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 2))
    (Adot Bdot : TensorField.Tensor0SSpace s I x)
    (hg : forall X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (G.metric r).inner x X Y)
        ((-2 : Real) * Q (vec2 (I := I) X Y)) t)
    (hAt : forall v : Fin s -> TangentSpace I x,
      HasDerivAt (fun r : Real => A r x v) (Adot v) t)
    (hBt : forall v : Fin s -> TangentSpace I x,
      HasDerivAt (fun r : Real => B r x v) (Bdot v) t)
    (hA : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) s (G.connection t) (A t) nablaA)
    (h2A : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (s + 1) (G.connection t) nablaA nabla2A)
    (hB : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) s (G.connection t) (B t) nablaB)
    (h2B : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (s + 1) (G.connection t) nablaB nabla2B)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally (G.connection t)
      (∞ : WithTop ℕ∞))
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : forall i j,
      (G.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    let roughA := metricTrace0S2TensorInBasis (I := I) basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2A x)
    let roughB := metricTrace0S2TensorInBasis (I := I) basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2B x)
    let timeDeriv :=
      metricVariationPairing0S (I := I) (G.metric t) x s Q (A t x) (B t x) +
        inner0S (I := I) (G.metric t) x s Adot (B t x) +
        inner0S (I := I) (G.metric t) x s (A t x) Bdot
    HasDerivAt
        (fun r : Real => inner0S (I := I) (G.metric r) x s (A r x) (B r x))
        timeDeriv t ∧
      timeDeriv - Family.laplacianAt (I := I) G t
          (fun y : M => inner0S (I := I) (G.metric t) y s (A t y) (B t y)) x =
        metricVariationPairing0S (I := I) (G.metric t) x s Q (A t x) (B t x) +
          inner0S (I := I) (G.metric t) x s (Adot - roughA) (B t x) +
          inner0S (I := I) (G.metric t) x s (A t x) (Bdot - roughB) -
          2 * ∑ e : Idx,
            inner0S (I := I) (G.metric t) x s
              (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
                (nablaA x) (basis e))
              (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
                (nablaB x) (basis e)) := by
  dsimp only
  have htime := hasDerivAt_inner0S_of_metric_variation (I := I)
    (fun r => G.metric r) Q (fun r => A r x) (fun r => B r x)
      Adot Bdot hg hAt hBt
  refine ⟨htime, ?_⟩
  rw [laplacianAt_inner0S_eq_orthonormal
    (I := I) (G := G) (t := t) (x := x)
    (A t) nablaA nabla2A (B t) nablaB nabla2B
    hA h2A hB h2B hcov basis horth]
  rw [inner0S_sub_left, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_sub_right]
  ring

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem inner0S_time_deriv_sub_laplacianAt_eq_fixed_metric_orthonormal
    {s : ℕ} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real}
    {t : Real} {x : M}
    (Q : TensorField.Tensor0SSpace 2 I x)
    (L : TangentSpace I x →L[Real] TangentSpace I x)
    (A : Real -> TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (nablaA : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 2))
    (B : Real -> TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (nablaB : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 2))
    (Adot Bdot : TensorField.Tensor0SSpace s I x)
    (hQ : ∀ X Y : TangentSpace I x,
      Q (fun a : Fin 2 => if a = 0 then X else Y) =
        Q (fun a : Fin 2 => if a = 0 then Y else X))
    (hL : ∀ X Y : TangentSpace I x,
      (G.metric t).inner x (L X) Y =
        Q (fun a : Fin 2 => if a = 0 then X else Y))
    (hg : forall X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (G.metric r).inner x X Y)
        ((-2 : Real) * Q (vec2 (I := I) X Y)) t)
    (hAt : forall v : Fin s -> TangentSpace I x,
      HasDerivAt (fun r : Real => A r x v) (Adot v) t)
    (hBt : forall v : Fin s -> TangentSpace I x,
      HasDerivAt (fun r : Real => B r x v) (Bdot v) t)
    (hA : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) s (G.connection t) (A t) nablaA)
    (h2A : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (s + 1) (G.connection t) nablaA nabla2A)
    (hB : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) s (G.connection t) (B t) nablaB)
    (h2B : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (s + 1) (G.connection t) nablaB nabla2B)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally (G.connection t)
      (∞ : WithTop ℕ∞))
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : forall i j,
      (G.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    let roughA := metricTrace0S2TensorInBasis (I := I) basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2A x)
    let roughB := metricTrace0S2TensorInBasis (I := I) basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2B x)
    let timeDeriv :=
      metricVariationPairing0S (I := I) (G.metric t) x s Q (A t x) (B t x) +
        inner0S (I := I) (G.metric t) x s Adot (B t x) +
        inner0S (I := I) (G.metric t) x s (A t x) Bdot
    let fixedHeatA := Adot - roughA +
      covariantEndomorphismAction0S (I := I) (A t x) L
    let fixedHeatB := Bdot - roughB +
      covariantEndomorphismAction0S (I := I) (B t x) L
    HasDerivAt
        (fun r : Real => inner0S (I := I) (G.metric r) x s (A r x) (B r x))
        timeDeriv t ∧
      timeDeriv - Family.laplacianAt (I := I) G t
          (fun y : M => inner0S (I := I) (G.metric t) y s (A t y) (B t y)) x =
        inner0S (I := I) (G.metric t) x s fixedHeatA (B t x) +
          inner0S (I := I) (G.metric t) x s (A t x) fixedHeatB -
          2 * ∑ e : Idx,
            inner0S (I := I) (G.metric t) x s
              (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
                (nablaA x) (basis e))
              (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x
                (nablaB x) (basis e)) := by
  dsimp only
  obtain ⟨htime, hevolution⟩ :=
    inner0S_time_deriv_sub_laplacianAt_eq_orthonormal
      (I := I) (G := G) (t := t) (x := x) Q A nablaA nabla2A
        B nablaB nabla2B Adot Bdot hg hAt hBt hA h2A hB h2B hcov basis horth
  refine ⟨htime, ?_⟩
  rw [hevolution]
  rw [ricciReaction0S_eq_inner_covariantEndomorphismAction0S_add_of_symmetric
    (I := I) (G.metric t) Q (A t x) (B t x) L hQ hL]
  rw [inner0S_add_left, inner0S_add_right, inner0S_sub_left,
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_sub_right]
  ring

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
private theorem tensor0SCurry_tensor0SProductNabla
    {p q : Nat} {x : M}
    (A : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ p)
    (nablaA : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ (p + 1))
    (B : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ q)
    (nablaB : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ (q + 1))
    (X : TangentSpace I x) :
    TensorField.tensor0SCurry (I := I) (M := M) (p + q) x
        (TensorNabla.Tensor0S.Algebra.tensor0SProductNabla A nablaA B nablaB x) X =
      (TensorField.tensor0SCurry (I := I) (M := M) p x (nablaA x) X).product (B x) +
        (A x).product
          (TensorField.tensor0SCurry (I := I) (M := M) q x (nablaB x) X) := by
  apply TensorField.tensor0SSpace_ext (I := I) (p + q) x
  intro v
  let vA : Fin p -> TangentSpace I x := v ∘ Fin.castAdd q
  let vB : Fin q -> TangentSpace I x := v ∘ Fin.natAdd p
  have hv : Fin.append vA vB = v := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro a
      simp [vA, Fin.append]
    · intro b
      simp [vB, Fin.append]
  have hvA : Fin.append vA vB ∘ Fin.castAdd q = vA := by
    funext a
    simp [Fin.append]
  have hvB : Fin.append vA vB ∘ Fin.natAdd p = vB := by
    funext b
    simp [Fin.append]
  rw [show v = Fin.append vA vB from hv.symm]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_apply_cons]
  rw [TensorNabla.Tensor0S.Algebra.tensor0SProductNabla_apply A nablaA B nablaB x X vA vB]
  simp only [add_apply, TensorField.Tensor0SSpace.product_apply,
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_apply_cons]
  rw [hvA, hvB]

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem inner0S_product_time_deriv_sub_laplacianAt_eq_fixed_metric_orthonormal
    {p q : Nat} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real}
    {t : Real} {x : M}
    (Q : TensorField.Tensor0SSpace 2 I x)
    (L : TangentSpace I x →L[Real] TangentSpace I x)
    (T : Real -> TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (p + q))
    (nablaT : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (p + q + 1))
    (nabla2T : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (p + q + 2))
    (A : Real -> TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ p)
    (nablaA : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (p + 1))
    (nabla2A : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (p + 2))
    (B : Real -> TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ q)
    (nablaB : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (q + 1))
    (nabla2B : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (q + 2))
    (Tdot : TensorField.Tensor0SSpace (p + q) I x)
    (Adot : TensorField.Tensor0SSpace p I x) (Bdot : TensorField.Tensor0SSpace q I x)
    (hQ : ∀ X Y : TangentSpace I x,
      Q (vec2 (I := I) X Y) = Q (vec2 (I := I) Y X))
    (hL : ∀ X Y : TangentSpace I x,
      (G.metric t).inner x (L X) Y = Q (vec2 (I := I) X Y))
    (hg : forall X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (G.metric r).inner x X Y)
        ((-2 : Real) * Q (vec2 (I := I) X Y)) t)
    (hTt : forall v : Fin (p + q) -> TangentSpace I x,
      HasDerivAt (fun r : Real => T r x v) (Tdot v) t)
    (hAt : forall v : Fin p -> TangentSpace I x,
      HasDerivAt (fun r : Real => A r x v) (Adot v) t)
    (hBt : forall v : Fin q -> TangentSpace I x,
      HasDerivAt (fun r : Real => B r x v) (Bdot v) t)
    (hT : TensorNabla.Iterated.TotalNabla0SRealizes (p + q) (G.connection t) (T t) nablaT)
    (h2T : TensorNabla.Iterated.TotalNabla0SRealizes (p + q + 1) (G.connection t) nablaT nabla2T)
    (hA : TensorNabla.Iterated.TotalNabla0SRealizes p (G.connection t) (A t) nablaA)
    (h2A : TensorNabla.Iterated.TotalNabla0SRealizes (p + 1) (G.connection t) nablaA nabla2A)
    (hB : TensorNabla.Iterated.TotalNabla0SRealizes q (G.connection t) (B t) nablaB)
    (h2B : TensorNabla.Iterated.TotalNabla0SRealizes (q + 1) (G.connection t) nablaB nabla2B)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally (G.connection t)
      (∞ : WithTop ℕ∞))
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : forall i j,
      (G.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    let roughT := metricTrace0S2TensorInBasis (I := I) basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2T x)
    let roughA := metricTrace0S2TensorInBasis (I := I) basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2A x)
    let roughB := metricTrace0S2TensorInBasis (I := I) basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2B x)
    let fixedHeatT := Tdot - roughT +
      covariantEndomorphismAction0S (I := I) (T t x) L
    let fixedHeatA := Adot - roughA +
      covariantEndomorphismAction0S (I := I) (A t x) L
    let fixedHeatB := Bdot - roughB +
      covariantEndomorphismAction0S (I := I) (B t x) L
    let productValue := (A t x).product (B t x)
    let productDot := Adot.product (B t x) + (A t x).product Bdot
    let timeDeriv :=
      metricVariationPairing0S (I := I) (G.metric t) x (p + q) Q (T t x) productValue +
        inner0S (I := I) (G.metric t) x (p + q) Tdot productValue +
        inner0S (I := I) (G.metric t) x (p + q) (T t x) productDot
    HasDerivAt
        (fun r : Real => inner0S (I := I) (G.metric r) x (p + q)
          (T r x) ((A r x).product (B r x)))
        timeDeriv t ∧
      timeDeriv - Family.laplacianAt (I := I) G t
          (fun y : M => inner0S (I := I) (G.metric t) y (p + q)
            (T t y) ((A t y).product (B t y))) x =
        inner0S (I := I) (G.metric t) x (p + q) fixedHeatT productValue +
          inner0S (I := I) (G.metric t) x (p + q) (T t x)
            (fixedHeatA.product (B t x)) +
          inner0S (I := I) (G.metric t) x (p + q) (T t x)
            ((A t x).product fixedHeatB) -
          2 * ∑ e : Idx,
            inner0S (I := I) (G.metric t) x (p + q)
              (TensorField.tensor0SCurry (I := I) (M := M) (p + q) x
                (nablaT x) (basis e))
              ((TensorField.tensor0SCurry (I := I) (M := M) p x
                    (nablaA x) (basis e)).product (B t x) +
                (A t x).product
                  (TensorField.tensor0SCurry (I := I) (M := M) q x
                    (nablaB x) (basis e))) -
          2 * ∑ e : Idx,
            inner0S (I := I) (G.metric t) x (p + q) (T t x)
              ((TensorField.tensor0SCurry (I := I) (M := M) p x
                    (nablaA x) (basis e)).product
                (TensorField.tensor0SCurry (I := I) (M := M) q x
                  (nablaB x) (basis e))) := by
  dsimp only
  let productFamily : Real -> TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (p + q) := fun r =>
    TensorField.Coordinates.tensor0SFieldProduct ∞ (A r) (B r)
  let productNabla := TensorNabla.Tensor0S.Algebra.tensor0SProductNabla (A t) nablaA (B t) nablaB
  let productNabla2 := TensorNabla.Tensor0S.Algebra.tensor0SProductNabla2
    (A t) nablaA nabla2A (B t) nablaB nabla2B
  let productDot := Adot.product (B t x) + (A t x).product Bdot
  let roughA := metricTrace0S2TensorInBasis (I := I) basis
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2A x)
  let roughB := metricTrace0S2TensorInBasis (I := I) basis
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2B x)
  have hProductTime : forall v : Fin (p + q) -> TangentSpace I x,
      HasDerivAt (fun r : Real => productFamily r x v) (productDot v) t := by
    intro v
    exact TensorNabla.Tensor0S.Algebra.tensor0SFieldProduct_hasDerivAt A B Adot Bdot hAt hBt v
  have hProduct := TensorNabla.Tensor0S.Algebra.tensor0SProductNabla_realizes (G.connection t)
    (A t) nablaA (B t) nablaB hA hB
  have h2Product := TensorNabla.Tensor0S.Algebra.tensor0SProductNabla2_realizes (G.connection t)
    (A t) nablaA nabla2A (B t) nablaB nabla2B hA h2A hB h2B
  have hProductValue (r : Real) (y : M) :
      productFamily r y = (A r y).product (B r y) := by
    apply TensorField.tensor0SSpace_ext (I := I) (p + q) y
    intro v
    simp only [productFamily, TensorNabla.Tensor0S.Algebra.tensor0SField_product_apply,
      TensorField.Tensor0SSpace.product_apply]
  obtain ⟨htime, hevolution⟩ :=
    inner0S_time_deriv_sub_laplacianAt_eq_fixed_metric_orthonormal
      (I := I) (G := G) (t := t) (x := x) Q L
      T nablaT nabla2T productFamily productNabla productNabla2
      Tdot productDot hQ hL hg hTt hProductTime hT h2T
      hProduct h2Product hcov basis horth
  simp_rw [hProductValue] at htime hevolution
  refine ⟨?_, ?_⟩
  · simpa only [productDot] using htime
  · have hevolution' := hevolution
    simp only [productDot] at hevolution'
    rw [hevolution']
    have hrough := metricTrace0S2TensorInBasis_tensor0SProductNabla2 basis
      (A t) nablaA nabla2A (B t) nablaB nabla2B
    have hfixedProduct :
        productDot -
              metricTrace0S2TensorInBasis (I := I) basis
                (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (productNabla2 x) +
              covariantEndomorphismAction0S (I := I)
                ((A t x).product (B t x)) L =
          (Adot - roughA + covariantEndomorphismAction0S (I := I) (A t x) L).product
              (B t x) +
            (A t x).product
              (Bdot - roughB + covariantEndomorphismAction0S (I := I) (B t x) L) -
            (2 : Real) • ∑ e : Idx,
              (TensorField.tensor0SCurry (I := I) (M := M) p x
                    (nablaA x) (basis e)).product
                (TensorField.tensor0SCurry (I := I) (M := M) q x
                  (nablaB x) (basis e)) := by
      rw [show metricTrace0S2TensorInBasis (I := I) basis
          (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (productNabla2 x) =
          (metricTrace0S2TensorInBasis (I := I) basis
              (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2A x)).product (B t x) +
            (A t x).product
              (metricTrace0S2TensorInBasis (I := I) basis
                (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) (nabla2B x)) +
            (2 : Real) • ∑ e : Idx,
              (TensorField.tensor0SCurry (I := I) (M := M) p x
                    (nablaA x) (basis e)).product
                (TensorField.tensor0SCurry (I := I) (M := M) q x
                  (nablaB x) (basis e)) by
        simpa only [productNabla2] using hrough]
      rw [covariantEndomorphismAction0S_product]
      apply TensorField.tensor0SSpace_ext (I := I) (p + q) x
      intro v
      simp only [productDot, roughA, roughB, add_apply,
        TensorField.Tensor0SSpace.sub_apply, TensorField.Tensor0SSpace.smul_apply,
        sum_apply, TensorField.Tensor0SSpace.product_apply, smul_eq_mul]
      ring
    rw [hfixedProduct]
    have hnabla (e : Idx) :
        TensorField.tensor0SCurry (I := I) (M := M) (p + q) x
            (productNabla x) (basis e) =
          (TensorField.tensor0SCurry (I := I) (M := M) p x
              (nablaA x) (basis e)).product (B t x) +
            (A t x).product
              (TensorField.tensor0SCurry (I := I) (M := M) q x
                (nablaB x) (basis e)) := by
      simpa only [productNabla] using
        tensor0SCurry_tensor0SProductNabla
          (A t) nablaA (B t) nablaB (basis e)
    simp_rw [hnabla]
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_sub_right, inner0S_add_right,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_right]
    have hsum :
        inner0S (I := I) (G.metric t) x (p + q) (T t x)
            (∑ e : Idx,
              (TensorField.tensor0SCurry (I := I) (M := M) p x
                    (nablaA x) (basis e)).product
                (TensorField.tensor0SCurry (I := I) (M := M) q x
                  (nablaB x) (basis e))) =
          ∑ e : Idx,
            inner0S (I := I) (G.metric t) x (p + q) (T t x)
              ((TensorField.tensor0SCurry (I := I) (M := M) p x
                    (nablaA x) (basis e)).product
                (TensorField.tensor0SCurry (I := I) (M := M) q x
                  (nablaB x) (basis e))) := by
      classical
      let C : Idx -> TensorField.Tensor0SSpace (p + q) I x := fun e =>
        (TensorField.tensor0SCurry (I := I) (M := M) p x
              (nablaA x) (basis e)).product
          (TensorField.tensor0SCurry (I := I) (M := M) q x
            (nablaB x) (basis e))
      have hind : forall s : Finset Idx,
          inner0S (I := I) (G.metric t) x (p + q) (T t x)
              (∑ e ∈ s, C e) =
            ∑ e ∈ s,
              inner0S (I := I) (G.metric t) x (p + q) (T t x) (C e) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [inner0S]
        | @insert e s he ih =>
            simp only [Finset.sum_insert he,
              inner0S_add_right, ih]
      simpa only [C] using hind Finset.univ
    rw [hsum]
    ring

omit [CompleteSpace E] [SigmaCompactSpace M] in
omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem laplacianAt_inner0S_eq_inner_roughLap_of_flat
    {s : ℕ} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real}
    {t : Real} {x : M}
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaA : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaB : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nabla2B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (hA : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s (G.connection t) A nablaA)
    (h2A : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) (G.connection t) nablaA nabla2A)
    (hB : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s (G.connection t) B nablaB)
    (h2B : TensorNabla.Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 1) (G.connection t) nablaB nabla2B)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally (G.connection t)
      (∞ : WithTop ℕ∞))
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) (G.metric t) x basis gInv)
    (hBflat1 : nablaB x = 0)
    (hBflat2 : metricTrace0S2TensorInBasis (I := I) basis gInv (nabla2B x) = 0) :
    Family.laplacianAt (I := I) G t
        (fun y : M => inner0S (I := I) (G.metric t) y s (A y) (B y)) x =
      inner0S (I := I) (G.metric t) x s
        (metricTrace0S2TensorInBasis (I := I) basis gInv (nabla2A x)) (B x) := by
  classical
  let g : DifferentialGeometry.SmoothRiemannianMetric I M := G.metric t
  let cov : CovariantDerivative I E (TangentSpace I : M -> Type _) := G.connection t
  have hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g := by
    simpa [cov, g] using (G.metricCompatible t)
  let phi : M -> Real := fun y => inner0S (I := I) g y s (A y) (B y)
  have hphi : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) phi := TensorField.contMDiff_inner0S g A B
  have hlap : ScalarLaplacianRealizesTraceAt (I := I) cov g phi
      (hessianSec (I := I) cov hcov phi hphi x) :=
    scalarLap_smooth (I := I) (M := M) (cov := cov) hcov g hmc phi hphi
  unfold ScalarLaplacianRealizesTraceAt at hlap
  have hlapAt : Family.laplacianAt (I := I) G t phi x =
      metricTraceFirstTwo0SAt (I := I) g
        (hessianSec (I := I) cov hcov phi hphi x) Fin.elim0 := by
    simpa [Family.laplacianAt, phi, g, cov] using hlap
  rw [hlapAt]
  rw [metricTraceFirstTwo0SAt_eq_sum_basis g basis gInv hinv
    (hessianSec (I := I) cov hcov phi hphi x) Fin.elim0]
  let Ei : Idx -> ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    fun i => (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (basis i)).choose
  have hEi : ∀ i : Idx, Ei i x = basis i := fun i =>
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (basis i)).choose_spec
  have hslot : ∀ i j : Idx,
      (hessianSec (I := I) cov hcov phi hphi x) (vec2 (I := I) (basis i) (basis j)) =
        inner0S (I := I) g x s
          (freezeFirstTwoArgs0S (I := I) (nabla2A x) (basis i) (basis j)) (B x) +
        inner0S (I := I) g x s
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaA x) (basis j))
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaB x) (basis i)) +
        inner0S (I := I) g x s
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaA x) (basis i))
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaB x) (basis j)) +
        inner0S (I := I) g x s (A x)
          (freezeFirstTwoArgs0S (I := I) (nabla2B x) (basis i) (basis j)) := by
    intro i j
    have h := hessianSec_inner0S_slots (I := I) cov hcov g hmc A B nablaA nabla2A nablaB nabla2B
      hA h2A hB h2B (Ei i) x (basis j)
    simpa [phi, hEi i] using h
  have hcurryB : ∀ w : TangentSpace I x,
      TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaB x) w = 0 := by
    intro w
    rw [hBflat1]
    ext v
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.tensor0S_curry_apply_cons]
    rfl
  have hsumA : (∑ i : Idx, ∑ j : Idx,
        gInv i j * inner0S (I := I) g x s
          (freezeFirstTwoArgs0S (I := I) (nabla2A x) (basis i) (basis j)) (B x)) =
      inner0S (I := I) g x s
        (metricTrace0S2TensorInBasis (I := I) basis gInv (nabla2A x)) (B x) := by
    rw [metricTrace0S2TensorInBasis]
    exact (inner0S_sum_smul_left (I := I) g x gInv
      (fun i j : Idx => freezeFirstTwoArgs0S (I := I) (nabla2A x) (basis i) (basis j))
      (B x)).symm
  have hsumB : (∑ i : Idx, ∑ j : Idx,
        gInv i j * inner0S (I := I) g x s (A x)
          (freezeFirstTwoArgs0S (I := I) (nabla2B x) (basis i) (basis j))) =
      inner0S (I := I) g x s (A x)
        (metricTrace0S2TensorInBasis (I := I) basis gInv (nabla2B x)) := by
    rw [metricTrace0S2TensorInBasis]
    exact (inner0S_sum_smul_right (I := I) g x gInv
      (fun i j : Idx => freezeFirstTwoArgs0S (I := I) (nabla2B x) (basis i) (basis j))
      (A x)).symm
  have hB2zero : inner0S (I := I) g x s (A x)
      (metricTrace0S2TensorInBasis (I := I) basis gInv (nabla2B x)) = 0 := by
    rw [hBflat2]
    simp [inner0S]
  have hcross1 : (∑ i : Idx, ∑ j : Idx,
        gInv i j * inner0S (I := I) g x s
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaA x) (basis j))
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaB x) (basis i))) = 0 := by
    simp [hcurryB, inner0S]
  have hcross2 : (∑ i : Idx, ∑ j : Idx,
        gInv i j * inner0S (I := I) g x s
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaA x) (basis i))
          (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaB x) (basis j))) = 0 := by
    simp [hcurryB, inner0S]
  unfold metricTrace0S2InBasis
  simp_rw [metricTraceInput_elim0_eq_vec2]
  calc
    (∑ i : Idx, ∑ j : Idx,
        gInv i j * (hessianSec (I := I) cov hcov phi hphi x) (vec2 (I := I) (basis i) (basis j)))
        = ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          (inner0S (I := I) g x s
            (freezeFirstTwoArgs0S (I := I) (nabla2A x) (basis i) (basis j)) (B x) +
          inner0S (I := I) g x s
            (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaA x) (basis j))
            (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaB x) (basis i)) +
          inner0S (I := I) g x s
            (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaA x) (basis i))
            (TensorField.tensor0SCurry (I := I) (𝕜 := Real) (M := M) s x (nablaB x) (basis j)) +
          inner0S (I := I) g x s (A x)
            (freezeFirstTwoArgs0S (I := I) (nabla2B x) (basis i) (basis j))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hslot i j]
    _ = inner0S (I := I) (G.metric t) x s
        (metricTrace0S2TensorInBasis (I := I) basis gInv (nabla2A x)) (B x) := by
      simp_rw [mul_add]
      simp only [Finset.sum_add_distrib]
      rw [hsumA, hcross1, hcross2, hsumB, hB2zero]
      simp [g]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem inner0S_product_contMDiff
    {p q : Nat}
    (g : SmoothRiemannianMetric I M)
    (T : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ (p + q))
    (A : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ p)
    (B : TensorField.Coordinates.Field.Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ q) :
    ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      inner0S (I := I) g y (p + q) (T y) ((A y).product (B y))) := by
  have heq :
      (fun y : M => inner0S (I := I) g y (p + q)
        (T y) ((A y).product (B y))) =
        fun y : M => inner0S (I := I) g y (p + q) (T y)
          (TensorField.Coordinates.tensor0SFieldProduct ∞ A B y) := by
    funext y
    rw [tensor0SFieldProduct_apply (I := I)]
  rw [heq]
  exact TensorField.contMDiff_inner0S (I := I) g T (TensorField.Coordinates.tensor0SFieldProduct ∞ A B)

end

end DifferentialGeometry.Geometry.Operator
