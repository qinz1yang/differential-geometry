module

public import DifferentialGeometry.Geometry.Connection.MetricTrace.IteratedCovariantCalculus
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.SlotPermutation
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

@[expose] public section

noncomputable section


open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.MetricTrace
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "TF " k => Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
  (n := (∞ : WithTop ℕ∞)) k

def swapFirstTwo (n : ℕ) : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 (Fin.succ 0)

theorem cons_comp_swapFirstTwo {α : Type*} {n : ℕ} (a b : α) (r : Fin n → α) :
    (Fin.cons a (Fin.cons b r) : Fin (n + 2) → α) ∘ swapFirstTwo n = Fin.cons b (Fin.cons a r) := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · simp [swapFirstTwo]
  · simp [swapFirstTwo]
  · have h0 : (i.succ.succ : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero _
    have h1 : (i.succ.succ : Fin (n + 2)) ≠ Fin.succ 0 := fun h =>
      Fin.succ_ne_zero _ (Fin.succ_injective _ h)
    simp only [Function.comp_apply, swapFirstTwo, Equiv.swap_apply_of_ne_of_ne h0 h1]
    rfl

theorem cons_comp_frontExtend_swapFirstTwo {α : Type*} {n : ℕ} (a b c : α) (r : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c r)) : Fin (n + 2 + 1) → α) ∘
        TensorNabla.Naturality.frontExtendEquiv (swapFirstTwo n) = Fin.cons a (Fin.cons c (Fin.cons b r)) := by
  funext i
  rw [Function.comp_apply, TensorNabla.Naturality.cons_apply_frontExtendEquiv, cons_comp_swapFirstTwo]

omit [T2Space M] in
theorem metricTraceFirstTwoField_apply_basis (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A : TF (s + 2)) (x : M) {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (b : Module.Basis Idx ℝ (TangentSpace I x)) (gInv : Idx → Idx → ℝ)
    (hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x b gInv) (tail : Fin s → TangentSpace I x) :
    metricTraceFirstTwoField g A x tail =
      ∑ i, ∑ j, gInv i j * A x (Fin.cons (b i) (Fin.cons (b j) tail)) := by
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g b gInv hinv]
  rfl

def ricciSwapField (g : SmoothRiemannianMetric I M) (k : ℕ) (A : TF k) : TF (k + 2) :=
  iterCov g k A 2 - Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (swapFirstTwo k) (iterCov g k A 2)

def lapField (g : SmoothRiemannianMetric I M) (k : ℕ) (A : TF k) : TF k :=
  metricTraceFirstTwoField g (iterCov g k A 2)

def lapCommField (g : SmoothRiemannianMetric I M) (k : ℕ) (A : TF k) : TF (k + 1) :=
  metricTraceFirstTwoField g (covStep g (k + 2) (ricciSwapField g k A)) +
    metricTraceFirstTwoField g (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
      (TensorNabla.Naturality.frontExtendEquiv (swapFirstTwo k)) (ricciSwapField g (k + 1) (covStep g k A)))

theorem ricciSwapField_apply (g : SmoothRiemannianMetric I M) {k : ℕ} (A : TF k) (x : M)
    (X Y : TangentSpace I x) (r : Fin k → TangentSpace I x) :
    ricciSwapField g k A x (Fin.cons X (Fin.cons Y r)) =
      iterCov g k A 2 x (Fin.cons X (Fin.cons Y r)) -
        iterCov g k A 2 x (Fin.cons Y (Fin.cons X r)) := by
  rw [ricciSwapField, ContMDiffSection.coe_sub, Pi.sub_apply, TensorField.Tensor0SSpace.sub_apply,
    Tensor0SField.domDomCongr_apply, TensorField.Tensor0SSpace.domDomCongr_apply]
  congr 1
  exact congrArg _ (cons_comp_swapFirstTwo X Y r)

theorem covStep_ricciSwapField_apply (g : SmoothRiemannianMetric I M) {k : ℕ} (A : TF k)
    (x : M) (W X Y : TangentSpace I x) (r : Fin k → TangentSpace I x) :
    covStep g (k + 2) (ricciSwapField g k A) x (Fin.cons W (Fin.cons X (Fin.cons Y r))) =
      iterCov g k A 3 x (Fin.cons W (Fin.cons X (Fin.cons Y r))) -
        iterCov g k A 3 x (Fin.cons W (Fin.cons Y (Fin.cons X r))) := by
  rw [ricciSwapField, covStep_sub, covStep_domDomCongr_frontExtend, ContMDiffSection.coe_sub,
    Pi.sub_apply, TensorField.Tensor0SSpace.sub_apply, Tensor0SField.domDomCongr_apply,
    TensorField.Tensor0SSpace.domDomCongr_apply]
  congr 1
  exact congrArg _ (cons_comp_frontExtend_swapFirstTwo W X Y r)

theorem lapField_covStep (g : SmoothRiemannianMetric I M) {k : ℕ} (A : TF k) :
    lapField g (k + 1) (covStep g k A) = covStep g k (lapField g k A) + lapCommField g k A := by
  classical
  refine DFunLike.ext _ _ fun x => TensorField.tensor0SSpace_ext (k + 1) x fun v => ?_
  obtain ⟨b, hb⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis g x
  have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal g b hb
  rw [← Fin.cons_self_tail v]
  set c := v 0
  set r := Fin.tail v
  rw [ContMDiffSection.coe_add, Pi.add_apply, add_apply, lapCommField,
    ContMDiffSection.coe_add, Pi.add_apply, add_apply, lapField, lapField,
    covStep_metricTrace]
  rw [metricTraceFirstTwoField_apply_basis g _ x b _ hinv,
    metricTraceFirstTwoField_apply_basis g _ x b _ hinv,
    metricTraceFirstTwoField_apply_basis g _ x b _ hinv,
    metricTraceFirstTwoField_apply_basis g _ x b _ hinv, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Tensor0SField.domDomCongr_apply, TensorField.Tensor0SSpace.domDomCongr_apply,
    show (fun a => (Fin.cons (b i) (Fin.cons (b j) (Fin.cons c r)) :
        Fin (k + 1 + 2) → TangentSpace I x) (traceShiftEquiv k a)) =
      Fin.cons c (Fin.cons (b i) (Fin.cons (b j) r)) from traceShiftEquiv_comp c (b i) (b j) r,
    Tensor0SField.domDomCongr_apply, TensorField.Tensor0SSpace.domDomCongr_apply,
    show (fun a => (Fin.cons (b i) (Fin.cons (b j) (Fin.cons c r)) :
        Fin (k + 2 + 1) → TangentSpace I x) (TensorNabla.Naturality.frontExtendEquiv (swapFirstTwo k) a)) =
      Fin.cons (b i) (Fin.cons c (Fin.cons (b j) r)) from
        cons_comp_frontExtend_swapFirstTwo (b i) (b j) c r, covStep_ricciSwapField_apply]
  have h3 : ricciSwapField g (k + 1) (covStep g k A) x
      (Fin.cons (b i) (Fin.cons c (Fin.cons (b j) r))) =
        iterCov g k A 3 x (Fin.cons (b i) (Fin.cons c (Fin.cons (b j) r))) -
          iterCov g k A 3 x (Fin.cons c (Fin.cons (b i) (Fin.cons (b j) r))) :=
    ricciSwapField_apply g (covStep g k A) x (b i) c (Fin.cons (b j) r)
  have e1 : iterCov g (k + 1) (covStep g k A) 2 = iterCov g k A 3 := rfl
  have e2 : covStep g (k + 2) (iterCov g k A 2) = iterCov g k A 3 := rfl
  rw [h3, e1, e2]
  ring

end DifferentialGeometry.Geometry
