module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem memWkp_finset_sum
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {ι : Type*} (S : Finset ι) (F : ι → E → ℝ)
    (hF : ∀ a ∈ S, MemWkp (d := d) k p (F a) Ω) :
    MemWkp (d := d) k p (fun x => ∑ a ∈ S, F a x) Ω := by
  classical
  induction S using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact MemWkp_zero_fun (d := d) hp hΩ
  | insert a S ha ih =>
      have hF_a : MemWkp (d := d) k p (F a) Ω :=
        hF a (Finset.mem_insert_self a S)
      have hF_S : ∀ b ∈ S, MemWkp (d := d) k p (F b) Ω :=
        fun b hb => hF b (Finset.mem_insert_of_mem hb)
      have h_sum : MemWkp (d := d) k p (fun x => ∑ b ∈ S, F b x) Ω := ih hF_S
      have h_add := MemWkp.add (d := d) hp hΩ hF_a h_sum
      have h_eq :
          (fun x => F a x + ∑ b ∈ S, F b x) =
            (fun x => ∑ b ∈ insert a S, F b x) := by
        funext x
        rw [Finset.sum_insert ha]
      rwa [h_eq] at h_add

theorem wkpNorm_finset_sum_le
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {ι : Type*} (S : Finset ι) (F : ι → E → ℝ)
    (hF : ∀ a ∈ S, MemWkp (d := d) k p (F a) Ω)
    (κ : ι → ℝ) (hκ_nn : ∀ a ∈ S, 0 ≤ κ a) (D : ℝ≥0∞)
    (hbound : ∀ a ∈ S,
      iteratedWeakSobolevNorm (d := d) k p (F a) Ω ≤ ENNReal.ofReal (κ a) * D) :
    iteratedWeakSobolevNorm (d := d) k p (fun x => ∑ a ∈ S, F a x) Ω ≤
      ENNReal.ofReal (∑ a ∈ S, κ a) * D := by
  classical
  induction S using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      rw [wkpNorm_zero_fun_zero (d := d) hp hΩ,
        ENNReal.ofReal_zero, zero_mul]
  | insert a S ha ih =>
      have hF_a : MemWkp (d := d) k p (F a) Ω :=
        hF a (Finset.mem_insert_self a S)
      have hF_S : ∀ b ∈ S, MemWkp (d := d) k p (F b) Ω :=
        fun b hb => hF b (Finset.mem_insert_of_mem hb)
      have hκ_S : ∀ b ∈ S, 0 ≤ κ b :=
        fun b hb => hκ_nn b (Finset.mem_insert_of_mem hb)
      have hbound_S : ∀ b ∈ S,
          iteratedWeakSobolevNorm (d := d) k p (F b) Ω ≤ ENNReal.ofReal (κ b) * D :=
        fun b hb => hbound b (Finset.mem_insert_of_mem hb)
      have h_sum_mem : MemWkp (d := d) k p (fun x => ∑ b ∈ S, F b x) Ω :=
        memWkp_finset_sum (d := d) hp hΩ S F hF_S
      have h_ih := ih hF_S hκ_S hbound_S
      have h_eq :
          (fun x => ∑ b ∈ insert a S, F b x) =
            (fun x => F a x + ∑ b ∈ S, F b x) := by
        funext x
        rw [Finset.sum_insert ha]
      rw [h_eq]
      have h_tri :=
        wkpNorm_add_le (d := d) hp hΩ hF_a h_sum_mem
      refine h_tri.trans ?_
      have h_terms :
          iteratedWeakSobolevNorm (d := d) k p (F a) Ω +
              iteratedWeakSobolevNorm (d := d) k p (fun x => ∑ b ∈ S, F b x) Ω ≤
            ENNReal.ofReal (κ a) * D + ENNReal.ofReal (∑ b ∈ S, κ b) * D :=
        add_le_add (hbound a (Finset.mem_insert_self a S)) h_ih
      refine h_terms.trans ?_
      rw [Finset.sum_insert ha,
        ENNReal.ofReal_add (hκ_nn a (Finset.mem_insert_self a S))
          (Finset.sum_nonneg hκ_S),
        add_mul]

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry

end
