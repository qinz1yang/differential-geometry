module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK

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

theorem exists_uniform_wkpNorm_smul_le
    (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {η : E → ℝ} (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ j ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ j η x‖ ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Set E}, IsOpen Ω → ∀ {u : E → ℝ},
      MemWkp (d := d) k p u Ω →
      MemWkp (d := d) k p (fun x => η x * u x) Ω ∧
        iteratedWeakSobolevNorm (d := d) k p (fun x => η x * u x) Ω ≤
          ENNReal.ofReal K * iteratedWeakSobolevNorm (d := d) k p u Ω := by
  classical
  induction k generalizing η with
  | zero =>
      refine ⟨C + 1, by linarith, ?_⟩
      intro Ω hΩ u hu
      have h0 : ∀ x ∈ Ω, ‖η x‖ ≤ C := by
        intro x _
        have h := hbound 0 (le_refl 0) x
        rwa [norm_iteratedFDeriv_zero] at h
      refine ⟨MemWkp.smul_smooth_bounded (d := d) 0 hp hΩ hη_smooth
        (fun j hj x _ => hbound j hj x) hu, ?_⟩
      rw [wkpNorm_zero (d := d), wkpNorm_zero (d := d)]
      refine (eLpNorm_eta_mul_le (d := d) hΩ h0 u
        (hη_smooth.continuous.aestronglyMeasurable.mul hu.memLp.aestronglyMeasurable)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (by linarith)) (zero_le)
  | succ k ih =>
      have hbound_k : ∀ j ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ j η x‖ ≤ C :=
        fun j hj x => hbound j (hj.trans (Nat.le_succ _)) x
      obtain ⟨Kη, hKη_nn, hKη⟩ := ih hη_smooth hbound_k
      have h_partial_smooth : ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞)
          (fun x : E => (fderiv ℝ η x) (EuclideanSpace.single i 1)) := fun i =>
        contDiff_partial_eta (d := d) hη_smooth i
      have h_partial_bound : ∀ i : Fin d, ∀ j ≤ k, ∀ x : E,
          ‖iteratedFDeriv ℝ j
            (fun x : E => (fderiv ℝ η x) (EuclideanSpace.single i 1)) x‖ ≤ C := by
        intro i j hj x
        exact (norm_iteratedFDeriv_partial_le (d := d) hη_smooth i j x).trans
          (hbound (j + 1) (Nat.succ_le_succ hj) x)
      have h_partial_ih : ∀ i : Fin d, ∃ K' : ℝ, 0 ≤ K' ∧
          ∀ {Ω : Set E}, IsOpen Ω → ∀ {u : E → ℝ}, MemWkp (d := d) k p u Ω →
            MemWkp (d := d) k p
              (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) Ω ∧
              iteratedWeakSobolevNorm (d := d) k p
                (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) Ω ≤
                ENNReal.ofReal K' * iteratedWeakSobolevNorm (d := d) k p u Ω := fun i =>
        ih (h_partial_smooth i) (h_partial_bound i)
      choose Ki hKi_nn hKi using h_partial_ih
      have hsummand_nn : ∀ i : Fin d, 0 ≤ Kη + Ki i :=
        fun i => add_nonneg hKη_nn (hKi_nn i)
      refine ⟨C + ∑ i : Fin d, (Kη + Ki i),
        add_nonneg hC (Finset.sum_nonneg (fun i _ => hsummand_nn i)), ?_⟩
      intro Ω hΩ u hu
      have hmem : MemWkp (d := d) (k + 1) p (fun x => η x * u x) Ω :=
        MemWkp.smul_smooth_bounded (d := d) (k + 1) hp hΩ hη_smooth
          (fun j hj x _ => hbound j hj x) hu
      refine ⟨hmem, ?_⟩
      rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := d) k p Ω
        (fun x => η x * u x)]
      set D : ℝ≥0∞ := iteratedWeakSobolevNorm (d := d) (k + 1) p u Ω with hD_def
      have h0 : ∀ x ∈ Ω, ‖η x‖ ≤ C := by
        intro x _
        have h := hbound 0 (Nat.zero_le _) x
        rwa [norm_iteratedFDeriv_zero] at h
      have hLp_le : eLpNorm (fun x => η x * u x) p (volume.restrict Ω) ≤
          ENNReal.ofReal C * D := by
        refine (eLpNorm_eta_mul_le (d := d) hΩ h0 u
          (hη_smooth.continuous.aestronglyMeasurable.mul
            hu.memLp.aestronglyMeasurable)).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (zero_le)
        rw [hD_def, wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := d) k p Ω u]
        exact le_self_add
      have hpartial_le : ∀ i : Fin d,
          iteratedWeakSobolevNorm (d := d) k p
            (chosenWeakPartialOrZero (d := d) p i (fun x => η x * u x) Ω) Ω ≤
            ENNReal.ofReal (Kη + Ki i) * D := by
        intro i
        have hu_W1 : DeGiorgi.MemW1p (d := d) p u Ω := hu.memW1p
        have hae := chosenWeakPartialOrZero_smul_smooth_bounded_ae (d := d)
          hp hΩ hη_smooth h0
          (fun x hx => by
            have h := hbound 1 (by omega) x
            rwa [norm_iteratedFDeriv_one] at h) hu_W1 i
        rw [wkpNorm_congr_ae (d := d) hp hΩ hae]
        have h_du_mem : MemWkp (d := d) k p
            (chosenWeakPartialOrZero (d := d) p i u Ω) Ω :=
          hu.chosenWeakPartial_mem i
        have hu_k : MemWkp (d := d) k p u Ω := hu.le_succ
        have h_eta_du_mem : MemWkp (d := d) k p
            (fun x => η x * chosenWeakPartialOrZero (d := d) p i u Ω x) Ω :=
          MemWkp.smul_smooth_bounded (d := d) k hp hΩ hη_smooth
            (fun j hj x _ => hbound_k j hj x) h_du_mem
        have h_dei_u_mem : MemWkp (d := d) k p
            (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) Ω :=
          MemWkp.smul_smooth_bounded (d := d) k hp hΩ (h_partial_smooth i)
            (fun j hj x _ => h_partial_bound i j hj x) hu_k
        refine (wkpNorm_add_le (d := d) hp hΩ h_eta_du_mem h_dei_u_mem).trans ?_
        have hA : iteratedWeakSobolevNorm (d := d) k p
            (fun x => η x * chosenWeakPartialOrZero (d := d) p i u Ω x) Ω ≤
            ENNReal.ofReal Kη * D := by
          refine ((hKη hΩ h_du_mem).2).trans ?_
          exact mul_le_mul_of_nonneg_left
            (wkpNorm_chosenWeakPartial_le_wkpNorm_succ (d := d) k u i) (zero_le)
        have hB : iteratedWeakSobolevNorm (d := d) k p
            (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) Ω ≤
            ENNReal.ofReal (Ki i) * D := by
          refine ((hKi i hΩ hu_k).2).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (zero_le)
          rw [hD_def]
          exact wkpNorm_mono_order (d := d) (Nat.le_succ k) u Ω
        refine (add_le_add hA hB).trans ?_
        rw [← add_mul, ← ENNReal.ofReal_add hKη_nn (hKi_nn i)]
      have hsum_le :
          (∑ i : Fin d, iteratedWeakSobolevNorm (d := d) k p
            (chosenWeakPartialOrZero (d := d) p i (fun x => η x * u x) Ω) Ω) ≤
            ENNReal.ofReal (∑ i : Fin d, (Kη + Ki i)) * D := by
        refine (Finset.sum_le_sum (fun i _ => hpartial_le i)).trans ?_
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
          (fun i _ => hsummand_nn i)]
      refine (add_le_add hLp_le hsum_le).trans ?_
      rw [← add_mul, ← ENNReal.ofReal_add hC
        (Finset.sum_nonneg (fun i _ => hsummand_nn i))]

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry

end
