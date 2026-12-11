module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric

open _root_.Bundle
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Operator
open scoped BigOperators Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem norm_trace_contraction_le_sqrt_finrank_mul_norm
    (g : SmoothRiemannianMetric I M) {x : M} {s : ℕ}
    (T : TensorField.Tensor0SSpace (s + 2) I x) :
    Real.sqrt (normSq0S (I := I) g x s (metricTraceFirstTwo0STensor (I := I) g T)) ≤
      Real.sqrt (Module.finrank ℝ E) *
        Real.sqrt (normSq0S (I := I) g x (s + 2) T) := by
  classical
  let n : ℕ := Module.finrank ℝ (TangentSpace I x)
  obtain ⟨basis, hON⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) :=
    TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON
  have hcons (i : Fin n) (φ : Fin s → Fin n) :
      (Fin.cons (basis i) (Fin.cons (basis i) (fun j => basis (φ j))) :
        Fin (s + 2) → TangentSpace I x) =
        fun a => basis ((Fin.cons i (Fin.cons i φ) : Fin (s + 2) → Fin n) a) := by
    funext a
    refine Fin.cases ?_ (fun a1 => ?_) a
    · rfl
    · refine Fin.cases ?_ (fun a2 => ?_) a1 <;> rfl
  have hinput (i : Fin n) (φ : Fin s → Fin n) :
      metricTraceInput (I := I) (basis i) (basis i) (fun j => basis (φ j)) =
        (Fin.cons (basis i) (Fin.cons (basis i) (fun j => basis (φ j))) :
          Fin (s + 2) → TangentSpace I x) := by
    funext a
    refine Fin.cases ?_ (fun a1 => ?_) a
    · rfl
    · refine Fin.cases ?_ (fun a2 => ?_) a1 <;> rfl
  have htraceComp (φ : Fin s → Fin n) :
      TensorField.Coordinates.component0S (I := I) basis (metricTraceFirstTwo0STensor (I := I) g T) φ =
        ∑ i : Fin n,
          T (Fin.cons (basis i) (Fin.cons (basis i) (fun j => basis (φ j)))) := by
    rw [TensorField.Coordinates.component0S_apply, metricTraceFirstTwo0STensor_apply,
      metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis
        (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) hinv]
    simp only [metricTrace0S2InBasis, TensorInner.Tensor0S.Coordinates.identityInvMetric, TensorInner.Tensor0S.Coordinates.diagonalInvMetric,
      ite_mul, one_mul, zero_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl, hinput i φ]
    · intro j _ hji
      rw [ite_eq_right (Ne.symm hji)]
    · intro hni
      exact absurd (Finset.mem_univ i) hni
  let full : ℝ := ∑ θ : Fin (s + 2) → Fin n,
    (T (fun a => basis (θ a))) ^ 2
  have hfull : full = normSq0S (I := I) g x (s + 2) T := by
    rw [TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x (s + 2) basis hinv]
    simp only [full, n, TensorField.Coordinates.component0S_apply]
  have hselected :
      (∑ p : Fin n × (Fin s → Fin n),
        (T (fun a => basis
          ((Fin.cons p.1 (Fin.cons p.1 p.2) : Fin (s + 2) → Fin n) a))) ^ 2) ≤ full := by
    let idx : Fin n × (Fin s → Fin n) → (Fin (s + 2) → Fin n) :=
      fun p => Fin.cons p.1 (Fin.cons p.1 p.2)
    have hinj : Function.Injective idx := by
      intro p q hpq
      have h0 : p.1 = q.1 := congrFun hpq 0
      have htail : p.2 = q.2 := by
        funext j
        have hj : p.2 j = q.2 j := by
          have := congrFun hpq (Fin.succ (Fin.succ j))
          simpa [idx] using this
        exact hj
      exact Prod.ext h0 htail
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (s := Finset.univ.image idx) (t := (Finset.univ : Finset (Fin (s + 2) → Fin n)))
      (by simp)
      (fun θ _ _ => sq_nonneg (T (fun a => basis (θ a))))
    rw [Finset.sum_image] at hle
    · simpa [full] using hle
    · intro p _ q _ hpq
      exact hinj hpq
  have hnormTrace :
      normSq0S (I := I) g x s (metricTraceFirstTwo0STensor (I := I) g T) =
        ∑ φ : Fin s → Fin n,
          (∑ i : Fin n,
            T (Fin.cons (basis i) (Fin.cons (basis i) (fun j => basis (φ j))))) ^ 2 := by
    rw [TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x s basis hinv]
    apply Finset.sum_congr rfl
    intro φ _
    rw [htraceComp φ]
  have hcs : ∀ φ : Fin s → Fin n,
      (∑ i : Fin n,
        T (Fin.cons (basis i) (Fin.cons (basis i) (fun j => basis (φ j))))) ^ 2 ≤
        (n : ℝ) *
          ∑ i : Fin n,
            (T (Fin.cons (basis i) (Fin.cons (basis i) (fun j => basis (φ j))))) ^ 2 := by
    intro φ
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i : Fin n =>
        T (Fin.cons (basis i) (Fin.cons (basis i) (fun j => basis (φ j)))))
    simpa [n, Finset.card_univ] using h
  have hmain :
      normSq0S (I := I) g x s (metricTraceFirstTwo0STensor (I := I) g T) ≤
        (n : ℝ) * normSq0S (I := I) g x (s + 2) T := by
    calc
      normSq0S (I := I) g x s (metricTraceFirstTwo0STensor (I := I) g T) =
          ∑ φ : Fin s → Fin n,
            (∑ i : Fin n,
              T (Fin.cons (basis i) (Fin.cons (basis i) (fun j => basis (φ j))))) ^ 2 :=
        hnormTrace
      _ ≤ ∑ φ : Fin s → Fin n,
            (n : ℝ) * ∑ i : Fin n,
              (T (Fin.cons (basis i) (Fin.cons (basis i) (fun j => basis (φ j))))) ^ 2 :=
        Finset.sum_le_sum fun φ _ => hcs φ
      _ = (n : ℝ) * ∑ φ : Fin s → Fin n,
            ∑ i : Fin n,
              (T (Fin.cons (basis i) (Fin.cons (basis i) (fun j => basis (φ j))))) ^ 2 := by
        rw [Finset.mul_sum]
      _ = (n : ℝ) * ∑ i : Fin n,
            ∑ φ : Fin s → Fin n,
              (T (Fin.cons (basis i) (Fin.cons (basis i) (fun j => basis (φ j))))) ^ 2 := by
        rw [Finset.sum_comm]
      _ = (n : ℝ) * ∑ p : Fin n × (Fin s → Fin n),
            (T (fun a => basis
              ((Fin.cons p.1 (Fin.cons p.1 p.2) : Fin (s + 2) → Fin n) a))) ^ 2 := by
        apply congrArg (fun t : ℝ => (n : ℝ) * t)
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro φ _
        rw [hcons i φ]
      _ ≤ (n : ℝ) * full :=
        mul_le_mul_of_nonneg_left hselected (Nat.cast_nonneg n)
      _ = (n : ℝ) * normSq0S (I := I) g x (s + 2) T := by rw [hfull]
  calc
    Real.sqrt (normSq0S (I := I) g x s (metricTraceFirstTwo0STensor (I := I) g T)) ≤
        Real.sqrt ((n : ℝ) * normSq0S (I := I) g x (s + 2) T) :=
      Real.sqrt_le_sqrt hmain
    _ = Real.sqrt (n : ℝ) * Real.sqrt (normSq0S (I := I) g x (s + 2) T) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n)]
    _ = Real.sqrt (Module.finrank ℝ E) *
        Real.sqrt (normSq0S (I := I) g x (s + 2) T) := by
      have hn : n = Module.finrank ℝ E := rfl
      rw [hn]

end DifferentialGeometry.Geometry.Metric
