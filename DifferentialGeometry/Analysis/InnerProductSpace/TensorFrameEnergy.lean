module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem sum_frame_field_sq_eq_sum_fiberNormSq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n s : ℕ} (e : Fin n → E)
    (horth : ∀ i j : Fin n, inner ℝ (e i) (e j) = if i = j then 1 else 0)
    (T : Fin n → (Fin s → E) → ℝ) :
    ∑ φ : Fin (s + 1) → Fin n,
        (∑ a : Fin n, inner ℝ (e a) (e (φ 0)) *
          T a (fun k => e (Fin.tail φ k))) ^ 2 =
      ∑ a : Fin n, ∑ ψ : Fin s → Fin n,
        (T a (fun k => e (ψ k))) ^ 2 := by
  classical
  have hterm (φ : Fin (s + 1) → Fin n) :
      (∑ a : Fin n, inner ℝ (e a) (e (φ 0)) *
        T a (fun k => e (Fin.tail φ k))) =
        T (φ 0) (fun k => e (Fin.tail φ k)) := by
    rw [Finset.sum_eq_single (φ 0)]
    · rw [horth (φ 0) (φ 0), ite_eq_left rfl, one_mul]
    · intro b _ hb
      rw [horth b (φ 0), ite_eq_right hb, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ (φ 0)) h
  simp_rw [hterm]
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => Fin n))
    (fun pr : Fin n × (Fin s → Fin n) =>
      T pr.1 (fun k => e (pr.2 k)) ^ 2)
    (fun φ : Fin (s + 1) → Fin n =>
      T (φ 0) (fun k => e (Fin.tail φ k)) ^ 2)
    (fun pr => by
      have hcons : (Fin.consEquiv (fun _ : Fin (s + 1) => Fin n)) pr =
          Fin.cons pr.1 pr.2 := rfl
      simp only [hcons, Fin.cons_zero, Fin.tail_cons])]
  rw [Fintype.sum_prod_type]

end DifferentialGeometry.Analysis.InnerProductSpace
