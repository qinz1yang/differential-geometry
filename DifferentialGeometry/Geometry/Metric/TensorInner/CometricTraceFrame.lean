module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Geometry.Metric.TensorInner

variable {V : Type*} [AddCommGroup V] [Module Real V] [TopologicalSpace V]
  [FiniteDimensional Real V]

noncomputable def cometricDual {s : Nat}
    (T : ContinuousMultilinearMap Real (fun _ : Fin (s + 2) => V) Real)
    (m : Fin s → V) : V →ₗ[Real] (V →ₗ[Real] Real) where
  toFun v :=
    { toFun := fun w => T (Fin.cons v (Fin.cons w m))
      map_add' := by
        intro w w'
        let base : Fin (s + 2) → V := Fin.cons v (Fin.cons (0 : V) m)
        have hbase : ∀ z : V,
            Fin.cons v (Fin.cons z m) =
              Function.update base (Fin.succ (0 : Fin (s + 1))) z := by
          intro z
          have h1 : (Fin.cons z m : Fin (s + 1) → V) =
              Function.update (Fin.cons (0 : V) m : Fin (s + 1) → V) 0 z := by
            exact (Fin.update_cons_zero (α := fun _ : Fin (s + 1) => V)
              (x := (0 : V)) (p := m) (z := z)).symm
          rw [h1]
          simpa only [base] using (Fin.cons_update (α := fun _ : Fin (s + 2) => V)
            (x := v) (p := Fin.cons (0 : V) m) (i := (0 : Fin (s + 1))) (y := z))
        calc
          T (Fin.cons v (Fin.cons (w + w') m)) =
              T (Function.update base (Fin.succ (0 : Fin (s + 1))) (w + w')) := by
            rw [hbase]
          _ = T (Function.update base (Fin.succ (0 : Fin (s + 1))) w) +
              T (Function.update base (Fin.succ (0 : Fin (s + 1))) w') :=
            T.toMultilinearMap.map_update_add base (Fin.succ (0 : Fin (s + 1))) w w'
          _ = T (Fin.cons v (Fin.cons w m)) +
              T (Fin.cons v (Fin.cons w' m)) := by rw [← hbase, ← hbase]
      map_smul' := by
        intro c w
        let base : Fin (s + 2) → V := Fin.cons v (Fin.cons (0 : V) m)
        have hbase : ∀ z : V,
            Fin.cons v (Fin.cons z m) =
              Function.update base (Fin.succ (0 : Fin (s + 1))) z := by
          intro z
          have h1 : (Fin.cons z m : Fin (s + 1) → V) =
              Function.update (Fin.cons (0 : V) m : Fin (s + 1) → V) 0 z := by
            exact (Fin.update_cons_zero (α := fun _ : Fin (s + 1) => V)
              (x := (0 : V)) (p := m) (z := z)).symm
          rw [h1]
          simpa only [base] using (Fin.cons_update (α := fun _ : Fin (s + 2) => V)
            (x := v) (p := Fin.cons (0 : V) m) (i := (0 : Fin (s + 1))) (y := z))
        calc
          T (Fin.cons v (Fin.cons (c • w) m)) =
              T (Function.update base (Fin.succ (0 : Fin (s + 1))) (c • w)) := by
            rw [hbase]
          _ = c • T (Function.update base (Fin.succ (0 : Fin (s + 1))) w) :=
            T.toMultilinearMap.map_update_smul base (Fin.succ (0 : Fin (s + 1))) c w
          _ = c • T (Fin.cons v (Fin.cons w m)) := by rw [← hbase] }
  map_add' v v' := by
    ext w
    let base : Fin (s + 2) → V := Fin.cons (0 : V) (Fin.cons w m)
    have hbase : ∀ z : V, Fin.cons z (Fin.cons w m) = Function.update base 0 z := by
      intro z
      rw [Fin.update_cons_zero]
    calc
      T (Fin.cons (v + v') (Fin.cons w m)) =
          T (Function.update base 0 (v + v')) := by rw [hbase]
      _ = T (Function.update base 0 v) + T (Function.update base 0 v') :=
        T.toMultilinearMap.map_update_add base 0 v v'
      _ = T (Fin.cons v (Fin.cons w m)) + T (Fin.cons v' (Fin.cons w m)) := by
        rw [← hbase, ← hbase]
  map_smul' c v := by
    ext w
    let base : Fin (s + 2) → V := Fin.cons (0 : V) (Fin.cons w m)
    have hbase : ∀ z : V, Fin.cons z (Fin.cons w m) = Function.update base 0 z := by
      intro z
      rw [Fin.update_cons_zero]
    calc
      T (Fin.cons (c • v) (Fin.cons w m)) =
          T (Function.update base 0 (c • v)) := by rw [hbase]
      _ = c • T (Function.update base 0 v) :=
        T.toMultilinearMap.map_update_smul base 0 c v
      _ = c • T (Fin.cons v (Fin.cons w m)) := by rw [← hbase]

noncomputable def cometricContract
    (B : LinearMap.BilinForm Real V) (hB : B.Nondegenerate) {s : Nat}
    (T : ContinuousMultilinearMap Real (fun _ : Fin (s + 2) => V) Real)
    (m : Fin s → V) : V →ₗ[Real] V :=
  (B.flip.toDual hB.flip).symm.toLinearMap.comp (cometricDual T m)

noncomputable def cometricDoubleTrace
    (B : LinearMap.BilinForm Real V) (hB : B.Nondegenerate) {s : Nat}
    (T : ContinuousMultilinearMap Real (fun _ : Fin (s + 2) => V) Real)
    (m : Fin s → V) : Real :=
  LinearMap.trace Real V (cometricContract B hB T m)

lemma cometricContract_apply
    (B : LinearMap.BilinForm Real V) (hB : B.Nondegenerate) {s : Nat}
    (T : ContinuousMultilinearMap Real (fun _ : Fin (s + 2) => V) Real)
    (m : Fin s → V) (v w : V) :
    B w (cometricContract B hB T m v) =
      T (Fin.cons v (Fin.cons w m)) := by
  change B w ((B.flip.toDual hB.flip).symm (cometricDual T m v)) = _
  rw [← LinearMap.BilinForm.flip_apply]
  rw [LinearMap.BilinForm.apply_toDual_symm_apply]
  rfl

lemma cometricDoubleTrace_eq_sum_dualBasis
    (B : LinearMap.BilinForm Real V) (hB : B.Nondegenerate) {s : Nat}
    (b : Module.Basis (Fin (Module.finrank Real V)) Real V)
    (T : ContinuousMultilinearMap Real (fun _ : Fin (s + 2) => V) Real)
    (m : Fin s → V) :
    cometricDoubleTrace B hB T m =
      ∑ i, T (Fin.cons (b i) (Fin.cons (B.dualBasis hB b i) m)) := by
  classical
  have hcoeff : ∀ (x : V) (i : Fin (Module.finrank Real V)),
      b.repr x i = B (B.dualBasis hB b i) x := by
    intro x i
    conv_rhs => rw [← b.sum_repr x]
    symm
    change (B (B.dualBasis hB b i)) (∑ j, b.repr x j • b j) = b.repr x i
    rw [map_sum]
    simp [LinearMap.BilinForm.apply_dualBasis_left hB b]
  rw [cometricDoubleTrace, LinearMap.trace_eq_matrix_trace Real b]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.toMatrix_apply, hcoeff]
  exact cometricContract_apply B hB T m (b i) (B.dualBasis hB b i)

theorem cometricDoubleTrace_eq_orthonormalFrame_sum
    (B : LinearMap.BilinForm Real V) (hB : B.Nondegenerate) {s : Nat}
    (e : Module.Basis (Fin (Module.finrank Real V)) Real V)
    (horth : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (T : ContinuousMultilinearMap Real (fun _ : Fin (s + 2) => V) Real)
    (m : Fin s → V) :
    cometricDoubleTrace B hB T m =
      ∑ i, T (Fin.cons (e i) (Fin.cons (e i) m)) := by
  classical
  have hrepr : ∀ (x : V) (i : Fin (Module.finrank Real V)),
      B (e i) x = e.repr x i := by
    intro x i
    conv_lhs => rw [← e.sum_repr x]
    change (B (e i)) (∑ j, e.repr x j • e j) = e.repr x i
    rw [map_sum]
    simp [horth, Finset.sum_ite_eq]
  rw [cometricDoubleTrace, LinearMap.trace_eq_matrix_trace Real e]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.toMatrix_apply, ← hrepr (cometricContract B hB T m (e i)) i]
  exact cometricContract_apply B hB T m (e i) (e i)

end DifferentialGeometry.Geometry.Metric.TensorInner
