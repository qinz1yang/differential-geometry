module

public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set

namespace Filter

theorem add_le_liminf_add_of_tendsto
    {q r : ℕ → ℝ} {q₀ r₀ : ℝ}
    (hq : q₀ ≤ liminf q atTop)
    (hq_lo : IsBoundedUnder (· ≥ ·) atTop q)
    (hq_hi : IsBoundedUnder (· ≤ ·) atTop q)
    (hr : Tendsto r atTop (nhds r₀)) :
    q₀ + r₀ ≤ liminf (fun n ↦ q n + r n) atTop := by
  calc
    q₀ + r₀ ≤ liminf q atTop + r₀ := add_le_add_left hq r₀
    _ = liminf q atTop + liminf r atTop := by rw [hr.liminf_eq]
    _ ≤ liminf (fun n ↦ q n + r n) atTop := by
      with_unfolding_all
        exact le_liminf_add hq_lo hq_hi
          hr.isBoundedUnder_ge hr.isCoboundedUnder_ge

theorem sum_liminf_le
    {ι α : Type*} {l : Filter α} [NeBot l] (s : Finset ι) (q : ι → α → ℝ)
    (hlo : ∀ i ∈ s, IsBoundedUnder (· ≥ ·) l (q i))
    (hhi : ∀ i ∈ s, IsBoundedUnder (· ≤ ·) l (q i)) :
    (∑ i ∈ s, liminf (q i) l) ≤
      liminf (∑ i ∈ s, q i) l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      change 0 ≤ liminf (fun _ : α ↦ (0 : ℝ)) l
      rw [liminf_const]
  | @insert i s hi ih =>
      have hi_lo := hlo i (Finset.mem_insert_self i s)
      have hi_hi := hhi i (Finset.mem_insert_self i s)
      have hs_lo : ∀ j ∈ s, IsBoundedUnder (· ≥ ·) l (q j) :=
        fun j hj ↦ hlo j (Finset.mem_insert_of_mem hj)
      have hs_hi : ∀ j ∈ s, IsBoundedUnder (· ≤ ·) l (q j) :=
        fun j hj ↦ hhi j (Finset.mem_insert_of_mem hj)
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (add_le_add_right (ih hs_lo hs_hi) _).trans
        (le_liminf_add hi_lo hi_hi
          (isBoundedUnder_ge_sum s hs_lo)
          (isBoundedUnder_le_sum s hs_hi).isCoboundedUnder_ge)

end Filter
