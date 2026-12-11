module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ContractionLeibniz
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.TensorInner.Estimates


open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [IsManifold I (∞ : WithTop ℕ∞) M]
variable [T2Space M]

omit [IsManifold I 2 M] [T2Space M] in
theorem normSq0S_product {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M) {s q : ℕ}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis (Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (A : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (B : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) q) :
    FiberMetric.normSq0S (I := I) g x (s + q)
        (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x)
      = FiberMetric.normSq0S (I := I) g x s (A x) * FiberMetric.normSq0S (I := I) g x q (B x) := by
  classical
  rw [Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x (s + q) basis hinv,
    Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x s basis hinv,
    Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x q basis hinv,
    Finset.sum_mul_sum,
    ← Fintype.sum_prod_type
      (f := fun p : (Fin s -> Idx) × (Fin q -> Idx) =>
        TensorField.Coordinates.component0S (I := I) basis (A x) p.1 ^ 2
          * TensorField.Coordinates.component0S (I := I) basis (B x) p.2 ^ 2)]
  refine Fintype.sum_equiv
    { toFun := fun slots : Fin (s + q) -> Idx =>
        (slots ∘ Fin.castAdd q, slots ∘ Fin.natAdd s)
      invFun := fun p => Fin.addCases p.1 p.2
      left_inv := fun slots => by
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [Fin.addCases_left, Function.comp_apply]
        · simp only [Fin.addCases_right, Function.comp_apply]
      right_inv := fun p => by
        obtain ⟨f, h⟩ := p
        refine Prod.ext ?_ ?_
        · funext a; simp only [Function.comp_apply, Fin.addCases_left]
        · funext b; simp only [Function.comp_apply, Fin.addCases_right] }
    _ _ ?_
  intro slots
  have hprod :
      TensorField.Coordinates.component0S (I := I) basis
          (TensorField.Coordinates.tensor0SFieldProduct (∞ : WithTop ℕ∞) A B x)
          slots
        = TensorField.Coordinates.component0S (I := I) basis (A x) (slots ∘ Fin.castAdd q)
          * TensorField.Coordinates.component0S (I := I) basis (B x) (slots ∘ Fin.natAdd s) := by
    rw [TensorField.Coordinates.component0S_apply, TensorField.Coordinates.component0S_apply, TensorField.Coordinates.component0S_apply,
      Connection.TensorNabla.Tensor0S.Algebra.tensor0SField_product_apply]
    rfl
  rw [hprod, mul_pow]
  rfl

omit [IsManifold I 2 M] [T2Space M] in
theorem normSq0S_prod {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M) {s q : ℕ}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis (Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (A : TensorField.Tensor0SSpace s I x) (B : TensorField.Tensor0SSpace q I x) :
    FiberMetric.normSq0S (I := I) g x (s + q)
        (TensorField.Tensor0SSpace.product A B)
      = FiberMetric.normSq0S (I := I) g x s A * FiberMetric.normSq0S (I := I) g x q B := by
  classical
  rw [Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x (s + q) basis hinv,
    Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x s basis hinv,
    Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x q basis hinv,
    Finset.sum_mul_sum,
    ← Fintype.sum_prod_type
      (f := fun p : (Fin s -> Idx) × (Fin q -> Idx) =>
        TensorField.Coordinates.component0S (I := I) basis A p.1 ^ 2 *
          TensorField.Coordinates.component0S (I := I) basis B p.2 ^ 2)]
  refine Fintype.sum_equiv
    { toFun := fun slots : Fin (s + q) -> Idx =>
        (slots ∘ Fin.castAdd q, slots ∘ Fin.natAdd s)
      invFun := fun p => Fin.addCases p.1 p.2
      left_inv := fun slots => by
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [Fin.addCases_left, Function.comp_apply]
        · simp only [Fin.addCases_right, Function.comp_apply]
      right_inv := fun p => by
        obtain ⟨f, h⟩ := p
        refine Prod.ext ?_ ?_
        · funext a
          simp only [Function.comp_apply, Fin.addCases_left]
        · funext b
          simp only [Function.comp_apply, Fin.addCases_right] }
    _ _ ?_
  intro slots
  have hprod :
      TensorField.Coordinates.component0S (I := I) basis
          (TensorField.Tensor0SSpace.product A B) slots
        = TensorField.Coordinates.component0S (I := I) basis A (slots ∘ Fin.castAdd q) *
          TensorField.Coordinates.component0S (I := I) basis B (slots ∘ Fin.natAdd s) := by
    rw [TensorField.Coordinates.component0S_apply, TensorField.Coordinates.component0S_apply, TensorField.Coordinates.component0S_apply,
      TensorField.Tensor0SSpace.product_apply]
    rfl
  rw [hprod, mul_pow]
  rfl

omit [IsManifold I 2 M] [T2Space M] [IsManifold I 1 M] in
theorem normSq0S_domDomCongr {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) (x : M) {s s' : ℕ}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv :
      TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis (Tensor0S.Coordinates.identityInvMetric (Idx := Idx)))
    (e : Fin s ≃ Fin s') (T : TensorField.Tensor0SSpace s I x) :
    FiberMetric.normSq0S (I := I) g x s' (T.domDomCongr e) = FiberMetric.normSq0S (I := I) g x s T := by
  classical
  rw [Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x s' basis hinv,
    Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x s basis hinv]
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Idx)) _ _ ?_
  intro w
  simp only [TensorField.Coordinates.component0S_apply, Equiv.arrowCongr_apply, Equiv.symm_symm,
    Equiv.coe_refl, Function.comp, id_eq]
  rw [TensorField.Tensor0SSpace.domDomCongr_apply]


end DifferentialGeometry.Geometry.Metric.TensorInner.Estimates
