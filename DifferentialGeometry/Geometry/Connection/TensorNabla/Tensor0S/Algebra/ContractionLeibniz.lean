module

public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
public import DifferentialGeometry.Geometry.TensorField.Field

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra


noncomputable section

open scoped Manifold ContDiff BigOperators
open _root_.Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem tensor0SField_product_apply {s q : ℕ}
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) q)
    (x : M) (V : Fin (s + q) -> TangentSpace I x) :
    TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x V =
      A x (V ∘ Fin.castAdd q) * B x (V ∘ Fin.natAdd s) := by
  change Bundle.continuousMultilinearMap.productFun
    (TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x (A x))
    (TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) q x (B x)) V = _
  rw [Bundle.continuousMultilinearMap.product_fun_apply]
  simp only [TensorField.tensor0SSpaceFiberContinuousLinearEquiv_apply_apply]

theorem tensor0SField_product_eval {s q : ℕ}
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) q)
    (x : M) (V : Fin (s + q) -> TangentSpace I x) :
    TensorField.Tensor0SSpace.eval (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x) V =
      TensorField.Tensor0SSpace.eval (A x) (V ∘ Fin.castAdd q) *
        TensorField.Tensor0SSpace.eval (B x) (V ∘ Fin.natAdd s) := by
  have h := tensor0SField_product_apply A B x V
  change TensorField.Tensor0SSpace.eval (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x) V =
    TensorField.Tensor0SSpace.eval (A x) (V ∘ Fin.castAdd q) *
      TensorField.Tensor0SSpace.eval (B x) (V ∘ Fin.natAdd s) at h
  exact h

theorem nabla0SFun_product_eval {s q : ℕ}
    [IsManifold I 1 M] [IsManifold I 2 M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) q)
    (nablaA : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (nablaB : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (q + 1))
    (hA : Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov A nablaA)
    (hB : Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      q cov B nablaB)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (V : Fin (s + q) -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (x : M) :
    (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + q) cov X
        (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) A B) x)
        (fun a : Fin (s + q) => V a x) =
      nablaA x (Fin.cons (X x) (fun a : Fin s => V (Fin.castAdd q a) x)) *
          B x (fun a : Fin q => V (Fin.natAdd s a) x) +
        A x (fun a : Fin s => V (Fin.castAdd q a) x) *
          nablaB x (Fin.cons (X x) (fun a : Fin q => V (Fin.natAdd s a) x)) := by
  classical
  let Vfirst : Fin s -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) := fun a => V (Fin.castAdd q a)
  let Vlast : Fin q -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) := fun a => V (Fin.natAdd s a)
  let P : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + q) :=
    TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) A B
  let af : M -> Real := fun y : M => A y (fun a : Fin s => Vfirst a y)
  let bf : M -> Real := fun y : M => B y (fun a : Fin q => Vlast a y)
  have heval :=
    Regularity.nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V P x
  have hPeval : ∀ y : M, P y (fun a : Fin (s + q) => V a y) = af y * bf y := by
    intro y
    dsimp only [P]
    rw [tensor0SField_product_apply]
    rfl
  have haf : MDifferentiableAt I 𝓘(Real, Real) af x :=
    (Regularity.tensor0SField_eval_smooth_slots_contMDiffAt
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) A Vfirst x).mdifferentiableAt
      (by simp)
  have hbf : MDifferentiableAt I 𝓘(Real, Real) bf x :=
    (Regularity.tensor0SField_eval_smooth_slots_contMDiffAt
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) B Vlast x).mdifferentiableAt
      (by simp)
  have hderiv :
      mvfderiv (I := I) (fun y : M => P y (fun a : Fin (s + q) => V a y)) x (X x) =
        af x * mvfderiv (I := I) bf x (X x) +
          mvfderiv (I := I) af x (X x) * bf x := by
    rw [show (fun y : M => P y (fun a : Fin (s + q) => V a y)) =
        fun y : M => af y * bf y from funext hPeval]
    exact Geometry.Operator.mvfderiv_mul (I := I) (f := af) (h := bf) (X x) haf hbf
  have hAeval := Iterated.TotalNabla0SRealizes.eval_smooth_slots (I := I) hA X Vfirst x
  have hBeval := Iterated.TotalNabla0SRealizes.eval_smooth_slots (I := I) hB X Vlast x
  rw [heval]
  have hsplit :
      (∑ a : Fin (s + q),
          P x (Function.update (fun b : Fin (s + q) => V b x) a
            ((cov (fun p : M => V a p) x) (X x)))) =
        (∑ a : Fin s,
            A x (Function.update (fun b : Fin s => Vfirst b x) a
              ((cov (fun p : M => Vfirst a p) x) (X x)))) * bf x +
          af x *
            (∑ a : Fin q,
              B x (Function.update (fun b : Fin q => Vlast b x) a
                ((cov (fun p : M => Vlast a p) x) (X x)))) := by
    rw [Fin.sum_univ_add]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [P]
      change Bundle.continuousMultilinearMap.productFun
        (TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x (A x))
        (TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) q x (B x))
        (Function.update (fun b : Fin (s + q) => V b x) (Fin.castAdd q a)
          ((cov (fun p : M => V (Fin.castAdd q a) p) x) (X x))) = _
      rw [Bundle.continuousMultilinearMap.product_fun_apply]
      congr 1
      · congr 1
        funext b
        simp only [Function.comp_apply]
        by_cases hb : b = a
        · subst hb
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hb,
            Function.update_of_ne (fun h => hb (Fin.castAdd_injective _ _ h))]
      · congr 1
        funext b
        simp only [Function.comp_apply, Vlast]
        rw [Function.update_of_ne (fun h => by
          exact absurd h.symm (by intro hcoe; have hv := Fin.val_eq_of_eq hcoe; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega))]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [P]
      change Bundle.continuousMultilinearMap.productFun
        (TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x (A x))
        (TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) q x (B x))
        (Function.update (fun b : Fin (s + q) => V b x) (Fin.natAdd s a)
          ((cov (fun p : M => V (Fin.natAdd s a) p) x) (X x))) = _
      rw [Bundle.continuousMultilinearMap.product_fun_apply]
      congr 1
      · congr 1
        funext b
        simp only [Function.comp_apply, Vfirst]
        rw [Function.update_of_ne (fun h => by
          exact absurd h (by intro hcoe; have hv := Fin.val_eq_of_eq hcoe; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega))]
      · congr 1
        funext b
        simp only [Function.comp_apply]
        by_cases hb : b = a
        · subst hb
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hb,
            Function.update_of_ne (fun h => hb (Fin.natAdd_injective _ _ h))]
  rw [hderiv, hsplit]
  have hAd : mvfderiv (I := I) af x (X x) =
      nablaA x (Fin.cons (X x) (fun a : Fin s => Vfirst a x)) +
        ∑ a : Fin s,
          A x (Function.update (fun b : Fin s => Vfirst b x) a
            ((cov (fun p : M => Vfirst a p) x) (X x))) := by
    have := hAeval
    rw [show af = fun y : M => A y (fun a : Fin s => Vfirst a y) from rfl]
    linarith [this]
  have hBd : mvfderiv (I := I) bf x (X x) =
      nablaB x (Fin.cons (X x) (fun a : Fin q => Vlast a x)) +
        ∑ a : Fin q,
          B x (Function.update (fun b : Fin q => Vlast b x) a
            ((cov (fun p : M => Vlast a p) x) (X x))) := by
    have := hBeval
    rw [show bf = fun y : M => B y (fun a : Fin q => Vlast a y) from rfl]
    linarith [this]
  rw [hAd, hBd]
  simp only [af, bf, Vfirst, Vlast]
  ring

theorem nabla_product_zero_of_zero {s q : ℕ}
    [T2Space M] [IsManifold I 1 M] [IsManifold I 2 M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) q)
    (hA : Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov A
      (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (s + 1)))
    (hB : Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      q cov B
      (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (q + 1))) :
    Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + q) cov
      (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) A B)
      (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (s + q + 1)) := by
  classical
  intro X x slots
  let V : Fin (s + q) -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    fun a =>
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (slots a)).choose
  have hV : ∀ a : Fin (s + q), V a x = slots a := fun a =>
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (slots a)).choose_spec
  have hslots : (fun a : Fin (s + q) => V a x) = slots := funext hV
  have hmain :=
    nabla0SFun_product_eval (I := I) cov A B
      (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (s + 1))
      (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (q + 1))
      hA hB X V x
  change (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + q + 1)) x (Fin.cons (X x) slots) =
    nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + q) cov X
      (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) A B) x slots
  rw [show slots = (fun a : Fin (s + q) => V a x) from hslots.symm]
  rw [hmain]
  simp

variable [IsManifold I 1 M]

noncomputable def metricPow
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    (r : ℕ) -> TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (2 * r)
  | 0 => TensorField.Coordinates.Field.Tensor0SField.one0 (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞))
  | (r + 1) => by
      have hcast : 2 + 2 * r = 2 * (r + 1) := by ring
      exact hcast ▸
        TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞)
          (MetricCompatibility.Tensor.metricTensorField (I := I) g) (metricPow g r)

private theorem nabla_one0_zero
    [IsManifold I 2 M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _)) :
    Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      0 cov
      (TensorField.Coordinates.Field.Tensor0SField.one0 (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)))
      (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 1) := by
  classical
  intro X x slots
  let V : Fin 0 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) := fun a => Fin.elim0 a
  have heval :=
    Regularity.nabla0SFun_eval_smooth_slots (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) cov X V
      (TensorField.Coordinates.Field.Tensor0SField.one0 (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞))) x
  have hone_apply : ∀ (p : M) (w : Fin 0 -> TangentSpace I p),
      (TensorField.Coordinates.Field.Tensor0SField.one0 (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞))) p w = (1 : Real) := by
    intro p w
    change ContinuousMultilinearMap.constOfIsEmpty Real
      (fun _ : Fin 0 => TangentSpace I p) (1 : Real) w = 1
    rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
  have hconst :
      mvfderiv (I := I)
          (fun p : M =>
            (TensorField.Coordinates.Field.Tensor0SField.one0 (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
              (n := (∞ : WithTop ℕ∞))) p (fun a : Fin 0 => V a p))
          x (X x) = 0 := by
    rw [show (fun p : M =>
        (TensorField.Coordinates.Field.Tensor0SField.one0 (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          (n := (∞ : WithTop ℕ∞))) p (fun a : Fin 0 => V a p)) =
          fun _ : M => (1 : Real) from funext fun p => hone_apply p _]
    simp [mvfderiv]
  change (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1) x (Fin.cons (X x) slots) =
    nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 0 cov X
      (TensorField.Coordinates.Field.Tensor0SField.one0 (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞))) x slots
  have hslots0 : slots = (fun a : Fin 0 => V a x) := by
    funext a; exact Fin.elim0 a
  rw [hslots0]
  rw [heval, hconst]
  simp

private theorem totalNabla0SRealizes_zero_cast
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    {s₁ s₂ : ℕ} (h : s₁ = s₂)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s₁)
    (hA : Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s₁ cov A
      (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (s₁ + 1))) :
    Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s₂ cov (h ▸ A)
      (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) (s₂ + 1)) := by
  subst h
  exact hA

theorem nabla_metricPow_zero
    [IsManifold I 2 M] [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g) :
    ∀ r : ℕ,
      Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (2 * r) cov (metricPow (I := I) g r)
        (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          (n := (∞ : WithTop ℕ∞)) (2 * r + 1)) := by
  intro r
  induction r with
  | zero =>
    exact nabla_one0_zero (I := I) cov
  | succ r ih =>
    have hg : Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov (MetricCompatibility.Tensor.metricTensorField (I := I) g)
        (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          (n := (∞ : WithTop ℕ∞)) 3) :=
      MetricCompatibility.Tensor.zero_realizes_metric (I := I) cov g hmc
    have hprod :=
      nabla_product_zero_of_zero (I := I) cov
        (MetricCompatibility.Tensor.metricTensorField (I := I) g) (metricPow (I := I) g r) hg ih
    have hcast : 2 + 2 * r = 2 * (r + 1) := by ring
    have htrans :=
      totalNabla0SRealizes_zero_cast (I := I) cov hcast
        (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞)
          (MetricCompatibility.Tensor.metricTensorField (I := I) g) (metricPow (I := I) g r))
        hprod
    have hmp : metricPow (I := I) g (r + 1) =
        hcast ▸ TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞)
          (MetricCompatibility.Tensor.metricTensorField (I := I) g) (metricPow (I := I) g r) := rfl
    rw [hmp]
    exact htrans

theorem nabla0SFun_metricPow_contraction_eval {s r : ℕ}
    [IsManifold I 2 M] [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (nablaA : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1))
    (hA : Iterated.TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov A nablaA)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (V : Fin (s + 2 * r) -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (x : M) :
    (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 2 * r) cov X
        (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) A (metricPow (I := I) g r)) x)
        (fun a : Fin (s + 2 * r) => V a x) =
      nablaA x (Fin.cons (X x) (fun a : Fin s => V (Fin.castAdd (2 * r) a) x)) *
        (metricPow (I := I) g r) x (fun a : Fin (2 * r) => V (Fin.natAdd s a) x) := by
  rw [nabla0SFun_product_eval (I := I) cov A (metricPow (I := I) g r)
    nablaA
    (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (2 * r + 1))
    hA (nabla_metricPow_zero (I := I) cov g hmc r) X V x]
  simp

end


end DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
