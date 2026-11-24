module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.SmoothDifferentialOperator

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ}

theorem weak_sobolev_norm_linear_differential_operator_le
    [NeZero d] {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (a : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i))
    (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    {A : ℝ} (hA : 0 ≤ A)
    (ha_bound : ∀ i j l, l ≤ k → ∀ x ∈ Ω,
      ‖iteratedFDeriv ℝ l (a i j) x‖ ≤ A)
    (hb_bound : ∀ i l, l ≤ k → ∀ x ∈ Ω,
      ‖iteratedFDeriv ℝ l (b i) x‖ ≤ A)
    (hc_bound : ∀ l, l ≤ k → ∀ x ∈ Ω,
      ‖iteratedFDeriv ℝ l c x‖ ≤ A)
    (hL : ∀ u y, y ∈ Ω →
      L u y =
        (∑ p : Fin d × Fin d,
          a p.1 p.2 y *
            iterClassicalPartial (d := d) 2
              (fun q : Fin 2 => if q = 0 then p.1 else p.2) u y) +
        (∑ i : Fin d,
          b i y * fderiv ℝ u y (EuclideanSpace.single i 1)) +
        c y * u y) :
    ∃ C, 0 < C ∧ ∀ u, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      tsupport u ⊆ Ω →
      iteratedWeakSobolevNorm (d := d) k 2 (L u) Ω ≤
        ENNReal.ofReal C * iteratedWeakSobolevNorm (d := d) (k + 2) 2 u Ω := by
  classical
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    wkpNorm_sum_smul_iterWeakPartial_le (d := d) hp hp_top hΩ k 2
      (fun _ : Fin d × Fin d => 2) (fun _ => le_rfl)
      (fun p : Fin d × Fin d => a p.1 p.2)
      (fun p => ha p.1 p.2) (A := fun _ => A) (fun _ => hA)
      (fun p => ha_bound p.1 p.2)
      (fun p : Fin d × Fin d =>
        fun q : Fin 2 => if q = 0 then p.1 else p.2)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    wkpNorm_sum_smul_iterWeakPartial_le (d := d) hp hp_top hΩ k 2
      (fun _ : Fin d => 1) (fun _ => by omega)
      (fun i : Fin d => b i) hb (A := fun _ => A) (fun _ => hA)
      (fun i => hb_bound i)
      (fun i : Fin d => fun _ : Fin 1 => i)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    wkpNorm_sum_smul_iterWeakPartial_le (d := d) hp hp_top hΩ k 2
      (fun _ : Unit => 0) (fun _ => Nat.zero_le 2)
      (fun _ : Unit => c) (fun _ => hc) (A := fun _ => A) (fun _ => hA)
      (fun _ => hc_bound)
      (fun _ : Unit => fun i : Fin 0 => i.elim0)
  refine ⟨C₂ + C₁ + C₀ + 1, by positivity, ?_⟩
  intro u hu_smooth hu_compact hu_support
  have hu_mem : MemWkp (d := d) (k + 2) 2 u Ω :=
    MemWkp_of_smooth_compactSupport (d := d) hΩ hu_smooth hu_compact hu_support hp (k + 2)
  obtain ⟨hS₂_mem, hS₂_bound⟩ := hC₂ u hu_mem
  obtain ⟨hS₁_mem, hS₁_bound⟩ := hC₁ u hu_mem
  obtain ⟨hS₀_mem, hS₀_bound⟩ := hC₀ u hu_mem
  have hS₂_ae : (fun y : EuclideanSpace ℝ (Fin d) =>
      ∑ p : Fin d × Fin d,
        a p.1 p.2 y *
          iterWeakPartial (d := d) 2 2
            (fun q : Fin 2 => if q = 0 then p.1 else p.2) u Ω y) =ᵐ[
        volume.restrict Ω]
      (fun y : EuclideanSpace ℝ (Fin d) =>
        ∑ p : Fin d × Fin d,
          a p.1 p.2 y *
            iterClassicalPartial (d := d) 2
              (fun q : Fin 2 => if q = 0 then p.1 else p.2) u y) := by
    have hsum : ∀ᶠ y in ae (volume.restrict Ω), ∀ p : Fin d × Fin d,
        a p.1 p.2 y *
          iterWeakPartial (d := d) 2 2
            (fun q : Fin 2 => if q = 0 then p.1 else p.2) u Ω y =
        a p.1 p.2 y *
          iterClassicalPartial (d := d) 2
            (fun q : Fin 2 => if q = 0 then p.1 else p.2) u y := by
      rw [Filter.eventually_all]
      intro p
      exact Filter.EventuallyEq.rfl.mul
        (iterWeakPartial_smooth_ae_eq_iterClassicalPartial (d := d) hp hΩ 2
          (fun q : Fin 2 => if q = 0 then p.1 else p.2) hu_smooth hu_compact hu_support)
    filter_upwards [hsum] with y hy
    exact Finset.sum_congr rfl (fun p _ => hy p)
  have hS₁_ae : (fun y : EuclideanSpace ℝ (Fin d) =>
      ∑ i : Fin d,
        b i y * iterWeakPartial (d := d) 2 1 (fun _ : Fin 1 => i) u Ω y) =ᵐ[
        volume.restrict Ω]
      (fun y : EuclideanSpace ℝ (Fin d) =>
        ∑ i : Fin d,
          b i y * fderiv ℝ u y (EuclideanSpace.single i 1)) := by
    have hsum : ∀ᶠ y in ae (volume.restrict Ω), ∀ i : Fin d,
        b i y * iterWeakPartial (d := d) 2 1 (fun _ : Fin 1 => i) u Ω y =
        b i y * fderiv ℝ u y (EuclideanSpace.single i 1) := by
      rw [Filter.eventually_all]
      intro i
      filter_upwards [iterWeakPartial_smooth_ae_eq_iterClassicalPartial (d := d) hp hΩ 1
        (fun _ : Fin 1 => i) hu_smooth hu_compact hu_support] with y hy
      simpa [iterClassicalPartial_succ] using congrArg (fun z => b i y * z) hy
    filter_upwards [hsum] with y hy
    exact Finset.sum_congr rfl (fun i _ => hy i)
  have hS₀_ae : (fun y : EuclideanSpace ℝ (Fin d) =>
      ∑ _ : Unit,
        c y * iterWeakPartial (d := d) 2 0 (fun i : Fin 0 => i.elim0) u Ω y) =ᵐ[
        volume.restrict Ω]
      (fun y : EuclideanSpace ℝ (Fin d) => c y * u y) := by
    simp
  have hL_ae : L u =ᵐ[volume.restrict Ω]
      ((fun y : EuclideanSpace ℝ (Fin d) =>
        ∑ p : Fin d × Fin d,
          a p.1 p.2 y *
            iterClassicalPartial (d := d) 2
              (fun q : Fin 2 => if q = 0 then p.1 else p.2) u y) +
       (fun y : EuclideanSpace ℝ (Fin d) =>
        ∑ i : Fin d, b i y * fderiv ℝ u y (EuclideanSpace.single i 1)) +
       (fun y : EuclideanSpace ℝ (Fin d) => c y * u y)) := by
    refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
    exact Filter.Eventually.of_forall (fun y hy => hL u y hy)
  have h_ae : L u =ᵐ[volume.restrict Ω]
      ((fun y : EuclideanSpace ℝ (Fin d) =>
        ∑ p : Fin d × Fin d,
          a p.1 p.2 y *
            iterWeakPartial (d := d) 2 2
              (fun q : Fin 2 => if q = 0 then p.1 else p.2) u Ω y) +
       (fun y : EuclideanSpace ℝ (Fin d) =>
        ∑ i : Fin d,
          b i y * iterWeakPartial (d := d) 2 1 (fun _ : Fin 1 => i) u Ω y) +
       (fun y : EuclideanSpace ℝ (Fin d) =>
        ∑ _ : Unit,
          c y * iterWeakPartial (d := d) 2 0 (fun i : Fin 0 => i.elim0) u Ω y)) := by
    filter_upwards [hL_ae, hS₂_ae, hS₁_ae, hS₀_ae] with y hL_y h₂ h₁ h₀
    simp only [Pi.add_apply] at hL_y ⊢
    rw [hL_y, h₂, h₁, h₀]
  have h_mem : MemWkp (d := d) k 2
      ((fun y : EuclideanSpace ℝ (Fin d) =>
        ∑ p : Fin d × Fin d,
          a p.1 p.2 y *
            iterWeakPartial (d := d) 2 2
              (fun q : Fin 2 => if q = 0 then p.1 else p.2) u Ω y) +
       (fun y : EuclideanSpace ℝ (Fin d) =>
        ∑ i : Fin d,
          b i y * iterWeakPartial (d := d) 2 1 (fun _ : Fin 1 => i) u Ω y) +
       (fun y : EuclideanSpace ℝ (Fin d) =>
        ∑ _ : Unit,
          c y * iterWeakPartial (d := d) 2 0 (fun i : Fin 0 => i.elim0) u Ω y)) Ω :=
    MemWkp.add (d := d) hp hΩ
      (MemWkp.add (d := d) hp hΩ hS₂_mem hS₁_mem) hS₀_mem
  have h_norm_le :
      iteratedWeakSobolevNorm (d := d) k 2 (L u) Ω ≤
        ENNReal.ofReal (C₂ + C₁ + C₀ + 1) *
          iteratedWeakSobolevNorm (d := d) (k + 2) 2 u Ω := by
    rw [wkpNorm_congr_ae (d := d) hp hΩ h_ae]
    refine (wkpNorm_add_le (d := d) hp hΩ
      (MemWkp.add (d := d) hp hΩ hS₂_mem hS₁_mem) hS₀_mem).trans ?_
    have h_triangle :
        iteratedWeakSobolevNorm (d := d) k 2
            ((fun y : EuclideanSpace ℝ (Fin d) =>
              ∑ p : Fin d × Fin d,
                a p.1 p.2 y *
                  iterWeakPartial (d := d) 2 2
                    (fun q : Fin 2 => if q = 0 then p.1 else p.2) u Ω y) +
             (fun y : EuclideanSpace ℝ (Fin d) =>
              ∑ i : Fin d,
                b i y * iterWeakPartial (d := d) 2 1 (fun _ : Fin 1 => i) u Ω y)) Ω +
          iteratedWeakSobolevNorm (d := d) k 2
            (fun y : EuclideanSpace ℝ (Fin d) =>
              ∑ _ : Unit,
                c y * iterWeakPartial (d := d) 2 0 (fun i : Fin 0 => i.elim0) u Ω y) Ω ≤
        (ENNReal.ofReal C₂ + ENNReal.ofReal C₁) *
            iteratedWeakSobolevNorm (d := d) (k + 2) 2 u Ω +
          ENNReal.ofReal C₀ * iteratedWeakSobolevNorm (d := d) (k + 2) 2 u Ω := by
      refine add_le_add ?_ hS₀_bound
      refine (wkpNorm_add_le (d := d) hp hΩ hS₂_mem hS₁_mem).trans ?_
      calc
        iteratedWeakSobolevNorm (d := d) k 2
            (fun y : EuclideanSpace ℝ (Fin d) =>
              ∑ p : Fin d × Fin d,
                a p.1 p.2 y *
                  iterWeakPartial (d := d) 2 2
                    (fun q : Fin 2 => if q = 0 then p.1 else p.2) u Ω y) Ω +
          iteratedWeakSobolevNorm (d := d) k 2
            (fun y : EuclideanSpace ℝ (Fin d) =>
              ∑ i : Fin d,
                b i y * iterWeakPartial (d := d) 2 1 (fun _ : Fin 1 => i) u Ω y) Ω
            ≤ ENNReal.ofReal C₂ * iteratedWeakSobolevNorm (d := d) (k + 2) 2 u Ω +
              ENNReal.ofReal C₁ * iteratedWeakSobolevNorm (d := d) (k + 2) 2 u Ω :=
              add_le_add hS₂_bound hS₁_bound
        _ = (ENNReal.ofReal C₂ + ENNReal.ofReal C₁) *
              iteratedWeakSobolevNorm (d := d) (k + 2) 2 u Ω := by
              rw [add_mul]
    refine h_triangle.trans ?_
    rw [← add_mul]
    have hcoef : ENNReal.ofReal C₂ + ENNReal.ofReal C₁ + ENNReal.ofReal C₀ ≤
        ENNReal.ofReal (C₂ + C₁ + C₀ + 1) := by
      rw [← ENNReal.ofReal_add hC₂_pos.le hC₁_pos.le,
        ← ENNReal.ofReal_add (by positivity) hC₀_pos.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact mul_le_mul_of_nonneg_right hcoef bot_le
  exact h_norm_le

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
