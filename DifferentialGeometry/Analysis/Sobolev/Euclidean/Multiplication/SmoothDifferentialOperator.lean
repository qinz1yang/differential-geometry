import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolevQuant
import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.WeakPartial
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK
import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevAlgebra

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ}

private theorem wkpNorm_iterWeakPartial_le
    (k j : ℕ) {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (α : Fin j → Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    iteratedWeakSobolevNorm (d := d) k p
        (iterWeakPartial (d := d) p j α u Ω) Ω ≤
      iteratedWeakSobolevNorm (d := d) (k + j) p u Ω := by
  induction j generalizing k u with
  | zero => simp [iterWeakPartial_zero]
  | succ j ih =>
      rw [iterWeakPartial_succ]
      calc
        iteratedWeakSobolevNorm (d := d) k p
            (iterWeakPartial (d := d) p j (fun i : Fin j => α i.succ)
              (chosenWeakPartialOrZero (d := d) p (α 0) u Ω) Ω) Ω
            ≤ iteratedWeakSobolevNorm (d := d) (k + j) p
                (chosenWeakPartialOrZero (d := d) p (α 0) u Ω) Ω :=
              ih k (fun i : Fin j => α i.succ)
                (chosenWeakPartialOrZero (d := d) p (α 0) u Ω)
        _ ≤ iteratedWeakSobolevNorm (d := d) ((k + j) + 1) p u Ω :=
              wkpNorm_chosenWeakPartial_le_wkpNorm_succ (d := d) (k + j) (p := p) (Ω := Ω) u (α 0)
        _ = iteratedWeakSobolevNorm (d := d) (k + (j + 1)) p u Ω := rfl

theorem wkpNorm_sum_smul_iterWeakPartial_le
    [NeZero d] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (m r : ℕ)
    {ι : Type*} [Fintype ι]
    (j : ι → ℕ) (hj : ∀ i, j i ≤ r)
    (a : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (ha : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (a i))
    (A : ι → ℝ) (hA : ∀ i, 0 ≤ A i)
    (ha_bound : ∀ i, ∀ l ≤ m, ∀ x ∈ Ω,
      ‖iteratedFDeriv ℝ l (a i) x‖ ≤ A i)
    (β : ∀ i, Fin (j i) → Fin d) :
    ∃ C, 0 < C ∧ ∀ u, MemWkp (d := d) (m + r) p u Ω →
      MemWkp (d := d) m p
        (fun x => ∑ i, a i x * iterWeakPartial (d := d) p (j i) (β i) u Ω x) Ω ∧
      iteratedWeakSobolevNorm (d := d) m p
          (fun x => ∑ i, a i x * iterWeakPartial (d := d) p (j i) (β i) u Ω x) Ω ≤
        ENNReal.ofReal C * iteratedWeakSobolevNorm (d := d) (m + r) p u Ω := by
  classical
  have h_per_i : ∀ i : ι, ∃ K : ℝ, 0 < K ∧
      ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ},
        MemWkp (d := d) m p v Ω →
        iteratedWeakSobolevNorm (d := d) m p (fun x => a i x * v x) Ω ≤
          ENNReal.ofReal K * iteratedWeakSobolevNorm (d := d) m p v Ω := by
    intro i
    exact wkpNorm_smul_smooth_bounded_le (d := d) m hp hp_top hΩ (ha i) (hA i)
      (fun l hl x hx => ha_bound i l hl x hx)
  choose K hK_pos hK_bound using h_per_i
  have hK_sum_nonneg : 0 ≤ ∑ i, K i :=
    Finset.sum_nonneg (fun i _ => (hK_pos i).le)
  refine ⟨(∑ i, K i) + 1, by linarith, ?_⟩
  intro u hu
  have h_term_mem : ∀ i : ι,
      MemWkp (d := d) m p
        (fun x => a i x * iterWeakPartial (d := d) p (j i) (β i) u Ω x) Ω := by
    intro i
    have hji : j i ≤ r := hj i
    have hu_j : MemWkp (d := d) (m + j i) p u Ω :=
      hu.le_of_le (by omega)
    have hpart : MemWkp (d := d) m p
        (iterWeakPartial (d := d) p (j i) (β i) u Ω) Ω :=
      MemWkp.iterWeakPartial_mem (d := d) hu_j (β i)
    exact MemWkp.smul_smooth_bounded (d := d) m hp hΩ (ha i)
      (fun l hl x hx => ha_bound i l hl x hx) hpart
  have h_term_bound : ∀ i : ι,
      iteratedWeakSobolevNorm (d := d) m p
          (fun x => a i x * iterWeakPartial (d := d) p (j i) (β i) u Ω x) Ω ≤
        ENNReal.ofReal (K i) *
          iteratedWeakSobolevNorm (d := d) (m + r) p u Ω := by
    intro i
    have hji : j i ≤ r := hj i
    have hu_j : MemWkp (d := d) (m + j i) p u Ω :=
      hu.le_of_le (by omega)
    have hpart : MemWkp (d := d) m p
        (iterWeakPartial (d := d) p (j i) (β i) u Ω) Ω :=
      MemWkp.iterWeakPartial_mem (d := d) hu_j (β i)
    refine (hK_bound i hpart).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    exact (wkpNorm_iterWeakPartial_le (d := d) m (j i) (β i) u).trans
      (wkpNorm_mono_order (d := d) (by omega : m + j i ≤ m + r) u Ω)
  have h_sum_mem : MemWkp (d := d) m p
      (fun x => ∑ i, a i x * iterWeakPartial (d := d) p (j i) (β i) u Ω x) Ω :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.memWkp_finset_sum (d := d) hp hΩ Finset.univ
      (fun i x => a i x * iterWeakPartial (d := d) p (j i) (β i) u Ω x)
      (fun i _ => h_term_mem i)
  have h_sum_bound :
      iteratedWeakSobolevNorm (d := d) m p
          (fun x => ∑ i, a i x * iterWeakPartial (d := d) p (j i) (β i) u Ω x) Ω ≤
        ENNReal.ofReal (∑ i, K i) *
          iteratedWeakSobolevNorm (d := d) (m + r) p u Ω := by
    refine (wkpNorm_sum_le (d := d) hp hΩ Finset.univ
      (fun i x => a i x * iterWeakPartial (d := d) p (j i) (β i) u Ω x)
      (fun i _ => h_term_mem i)).trans ?_
    calc
      (∑ i, iteratedWeakSobolevNorm (d := d) m p
          (fun x => a i x * iterWeakPartial (d := d) p (j i) (β i) u Ω x) Ω)
          ≤ ∑ i, ENNReal.ofReal (K i) *
              iteratedWeakSobolevNorm (d := d) (m + r) p u Ω :=
            Finset.sum_le_sum (fun i _ => h_term_bound i)
      _ = (∑ i, ENNReal.ofReal (K i)) *
            iteratedWeakSobolevNorm (d := d) (m + r) p u Ω := by
            rw [Finset.sum_mul]
      _ = ENNReal.ofReal (∑ i, K i) *
            iteratedWeakSobolevNorm (d := d) (m + r) p u Ω := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (hK_pos i).le)]
  refine ⟨h_sum_mem, ?_⟩
  refine h_sum_bound.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem wkpNorm_smoothCoefficient_differentialOperator_le
    [NeZero d] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (m r : ℕ)
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {ι : Type*} [Fintype ι]
    (j : ι → ℕ) (hj : ∀ i, j i ≤ r)
    (a : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (ha : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (a i))
    (A : ι → ℝ) (hA : ∀ i, 0 ≤ A i)
    (ha_bound : ∀ i, ∀ l ≤ m, ∀ x ∈ Ω,
      ‖iteratedFDeriv ℝ l (a i) x‖ ≤ A i)
    (β : ∀ i, Fin (j i) → Fin d)
    (hL : ∀ u y, y ∈ Ω →
      L u y = ∑ i, a i y * iterWeakPartial (d := d) p (j i) (β i) u Ω y) :
    ∃ C, 0 < C ∧ ∀ u, MemWkp (d := d) (m + r) p u Ω →
      MemWkp (d := d) m p (L u) Ω ∧
      iteratedWeakSobolevNorm (d := d) m p (L u) Ω ≤
        ENNReal.ofReal C * iteratedWeakSobolevNorm (d := d) (m + r) p u Ω := by
  classical
  obtain ⟨C, hC_pos, h_sum⟩ :=
    wkpNorm_sum_smul_iterWeakPartial_le (d := d) hp hp_top hΩ m r j hj a ha A hA
      ha_bound β
  refine ⟨C, hC_pos, ?_⟩
  intro u hu
  obtain ⟨h_sum_mem, h_sum_bound⟩ := h_sum u hu
  have h_ae : L u =ᵐ[volume.restrict Ω]
      (fun x => ∑ i, a i x * iterWeakPartial (d := d) p (j i) (β i) u Ω x) := by
    refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
    exact Filter.Eventually.of_forall (fun y hy => hL u y hy)
  have h_mem : MemWkp (d := d) m p (L u) Ω :=
    (MemWkp_congr_ae (d := d) hp hΩ h_ae).mpr h_sum_mem
  refine ⟨h_mem, ?_⟩
  rw [wkpNorm_congr_ae (d := d) hp hΩ h_ae]
  exact h_sum_bound

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
