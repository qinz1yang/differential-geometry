module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Analysis.InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem orthonormal_expansion [FiniteDimensional ℝ V]
    {e : Fin (Module.finrank ℝ V) → V}
    (he : ∀ i j, inner ℝ (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (u : V) : (∑ i : Fin (Module.finrank ℝ V), inner ℝ (e i) u • e i) = u := by
  classical
  have hON : Orthonormal ℝ e := orthonormal_iff_ite.mpr he
  have hcard : Fintype.card (Fin (Module.finrank ℝ V)) = Module.finrank ℝ V :=
    Fintype.card_fin _
  let b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank' e hON.linearIndependent hcard
  have hb : ⇑b = e := coe_basisOfLinearIndependentOfCardEqFinrank' e hON.linearIndependent hcard
  have hrepr (i : Fin (Module.finrank ℝ V)) : b.repr u i = inner ℝ (e i) u := by
    have h := congrArg (fun w : V => inner ℝ (b i) w) (b.sum_repr u)
    rw [inner_sum] at h
    simp only [inner_smul_right] at h
    rw [show inner ℝ (b i) u = inner ℝ (e i) u by rw [hb]] at h
    have hdiag : ∀ j, inner ℝ (b i) (b j) = if j = i then (1 : ℝ) else 0 := by
      intro j
      rw [hb]
      exact (he i j).trans (if_congr eq_comm rfl rfl)
    rw [show (∑ x : Fin (Module.finrank ℝ V),
        b.repr u x * inner ℝ (b i) (b x)) =
        b.repr u i * inner ℝ (b i) (b i) from ?_] at h
    · rw [hdiag i] at h
      simpa using h
    · rw [Finset.sum_eq_single i]
      · intro j _ hji
        simp [hdiag, hji]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
  calc
    (∑ i : Fin (Module.finrank ℝ V), inner ℝ (e i) u • e i)
        = ∑ i : Fin (Module.finrank ℝ V), b.repr u i • b i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hrepr i, hb]
    _ = u := b.sum_repr u

theorem parseval_family_inner_mul_sum {N : ℕ} (W : Fin N → V)
    (hW : ∀ u : V, (∑ a : Fin N, inner ℝ (W a) u • W a) = u)
    (u v : V) :
    (∑ a : Fin N, inner ℝ (W a) u * inner ℝ (W a) v) = inner ℝ u v := by
  classical
  have h := congrArg (fun w : V => inner ℝ w v) (hW u)
  rw [show inner ℝ (∑ a : Fin N, inner ℝ (W a) u • W a) v =
      ∑ a : Fin N, inner ℝ (W a) u * inner ℝ (W a) v from ?_] at h
  · exact h
  · rw [sum_inner]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [inner_smul_left]
    norm_num

theorem parseval_family_sum_bilin_eq [FiniteDimensional ℝ V] {N : ℕ} (W : Fin N → V)
    (hW : ∀ u : V, (∑ a : Fin N, inner ℝ (W a) u • W a) = u)
    (e : Fin (Module.finrank ℝ V) → V)
    (he : ∀ i j, inner ℝ (e i) (e j) = if i = j then (1 : ℝ) else 0)
    {Z : Type*} [AddCommMonoid Z] [Module ℝ Z]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] Z) :
    (∑ a : Fin N, B (W a) (W a)) =
      ∑ i : Fin (Module.finrank ℝ V), B (e i) (e i) := by
  classical
  have hexp : ∀ u : V,
      (∑ i : Fin (Module.finrank ℝ V), inner ℝ (e i) u • e i) = u :=
    orthonormal_expansion he
  have hdual : ∀ i j : Fin (Module.finrank ℝ V),
      (∑ a : Fin N, inner ℝ (e i) (W a) * inner ℝ (e j) (W a)) =
        if i = j then (1 : ℝ) else 0 := by
    intro i j
    have h1 : (∑ a : Fin N, inner ℝ (W a) (e j) • W a) = e j := hW (e j)
    have h2 : inner ℝ (e i) (e j) =
        ∑ a : Fin N, inner ℝ (W a) (e j) * inner ℝ (e i) (W a) := by
      conv_lhs => rw [← h1]
      rw [inner_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [inner_smul_right]
    rw [← he i j, h2]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [real_inner_comm (W a) (e j)]
    ring
  calc
    (∑ a : Fin N, B (W a) (W a))
        = ∑ a : Fin N, ∑ i : Fin (Module.finrank ℝ V),
            ∑ j : Fin (Module.finrank ℝ V),
            (inner ℝ (e i) (W a) * inner ℝ (e j) (W a)) • B (e i) (e j) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          conv_lhs => rw [← hexp (W a)]
          rw [map_sum B, LinearMap.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [map_smul B, LinearMap.smul_apply]
          rw [map_sum (B (e i)), Finset.smul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [map_smul (B (e i)), smul_smul]
    _ = ∑ i : Fin (Module.finrank ℝ V), ∑ j : Fin (Module.finrank ℝ V),
            (∑ a : Fin N, inner ℝ (e i) (W a) * inner ℝ (e j) (W a)) • B (e i) (e j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_smul]
    _ = ∑ i : Fin (Module.finrank ℝ V), B (e i) (e i) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_congr rfl (fun j _ => by
            rw [hdual i j, ite_smul, one_smul, zero_smul])]
          rw [Finset.sum_ite_eq (Finset.univ : Finset (Fin (Module.finrank ℝ V))) i
            (fun j => B (e i) (e j))]
          simp

end DifferentialGeometry.Analysis.InnerProductSpace

end
