import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolevQuant
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_wkpNorm_add_two_le_of_iterated_partials
    {m : ℕ} {Ω : Set E} :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : E → ℝ)
        (F : (j : ℕ) → (Fin j → Fin d) → E → ℝ),
        F 0 Fin.elim0 = u →
        (∀ (j : ℕ) (α : Fin j → Fin d) (a : Fin d),
          F (j + 1) (Fin.snoc α a) =
            chosenWeakPartialOrZero (d := d) 2 a (F j α) Ω) →
        (∀ (j : ℕ), j ≤ m → ∀ α : Fin j → Fin d,
          MemWkp (d := d) 1 2 (F j α) Ω) →
        (∀ α : Fin m → Fin d,
          MemWkp (d := d) 2 2 (F m α) Ω) →
        iteratedWeakSobolevNorm (d := d) (m + 2) 2 u Ω ≤
          ENNReal.ofReal C *
            ((∑ j ∈ Finset.range (m + 1),
                ∑ α : Fin j → Fin d,
                  iteratedWeakSobolevNorm (d := d) 1 2 (F j α) Ω) +
              ∑ α : Fin m → Fin d,
                iteratedWeakSobolevNorm (d := d) 2 2 (F m α) Ω) := by
  classical
  let W1 : ℝ≥0∞ :=
    ∑ j ∈ Finset.range (m + 1),
      ∑ α : Fin j → Fin d,
        iteratedWeakSobolevNorm (d := d) 1 2
          (fun _ => (0 : ℝ)) Ω
  let W2 : ℝ≥0∞ :=
    ∑ α : Fin m → Fin d,
      iteratedWeakSobolevNorm (d := d) 2 2
        (fun _ => (0 : ℝ)) Ω
  have hbase_nn : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  refine ⟨((d : ℝ) + 1) ^ m, pow_pos hbase_nn m, ?_⟩
  intro u F h0 hrec h1 h2
  let W1' : ℝ≥0∞ :=
    ∑ j ∈ Finset.range (m + 1),
      ∑ α : Fin j → Fin d,
        iteratedWeakSobolevNorm (d := d) 1 2 (F j α) Ω
  let W2' : ℝ≥0∞ :=
    ∑ α : Fin m → Fin d,
      iteratedWeakSobolevNorm (d := d) 2 2 (F m α) Ω
  let T : ℝ≥0∞ := W1' + W2'
  have hgap : ∀ (gap j : ℕ), j + gap = m → ∀ α : Fin j → Fin d,
      MemWkp (d := d) (gap + 2) 2 (F j α) Ω ∧
        iteratedWeakSobolevNorm (d := d) (gap + 2) 2 (F j α) Ω ≤
          ((d : ℝ≥0∞) + 1) ^ gap * T := by
    intro gap
    induction gap with
    | zero =>
        intro j hj α
        subst hj
        refine ⟨h2 α, ?_⟩
        have hsingle : iteratedWeakSobolevNorm (d := d) 2 2 (F j α) Ω ≤ W2' :=
          Finset.single_le_sum
            (f := fun β : Fin j → Fin d =>
              iteratedWeakSobolevNorm (d := d) 2 2 (F j β) Ω)
            (fun _ _ => zero_le) (Finset.mem_univ α)
        refine hsingle.trans ?_
        rw [pow_zero, one_mul]
        exact le_add_self
    | succ gap ih =>
        intro j hj α
        have hj_le : j ≤ m := by omega
        have hj1 : (j + 1) + gap = m := by omega
        have h1α : MemWkp (d := d) 1 2 (F j α) Ω := h1 j hj_le α
        have hnext : ∀ a : Fin d,
            MemWkp (d := d) (gap + 2) 2 (F (j + 1) (Fin.snoc α a)) Ω :=
          fun a => (ih (j + 1) hj1 (Fin.snoc α a)).1
        have hmem : MemWkp (d := d) (gap + 1 + 2) 2 (F j α) Ω := by
          rw [show gap + 1 + 2 = (gap + 2) + 1 by omega, MemWkp_succ]
          refine ⟨?_, ?_⟩
          · rw [MemWkp.one_iff_memW1p] at h1α
            exact h1α
          · intro a
            have h := hnext a
            rw [hrec j α a] at h
            exact h
        refine ⟨by simpa only [show gap + 1 + 2 = (gap + 1) + 2 by omega] using hmem, ?_⟩
        have hrec_norm :
            iteratedWeakSobolevNorm (d := d) (gap + 1 + 2) 2 (F j α) Ω ≤
              eLpNorm (F j α) 2 (volume.restrict Ω) +
                ∑ a : Fin d,
                  iteratedWeakSobolevNorm (d := d) (gap + 1 + 1) 2
                    (chosenWeakPartialOrZero (d := d) 2 a (F j α) Ω) Ω := by
          have h := wkpNorm_succ_le (d := d) (gap + 1 + 1) 2 Ω (F j α)
          simpa only [show gap + 1 + 1 + 1 = gap + 1 + 2 by omega] using h
        have hlow : eLpNorm (F j α) 2 (volume.restrict Ω) ≤ W1' := by
          have hsingle : iteratedWeakSobolevNorm (d := d) 1 2 (F j α) Ω ≤ W1' := by
            have hrange :
                (∑ β : Fin j → Fin d,
                  iteratedWeakSobolevNorm (d := d) 1 2 (F j β) Ω) ≤ W1' :=
              Finset.single_le_sum
                (f := fun j' : ℕ => ∑ β : Fin j' → Fin d,
                  iteratedWeakSobolevNorm (d := d) 1 2 (F j' β) Ω)
                (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega))
            have hsingle₂ : iteratedWeakSobolevNorm (d := d) 1 2 (F j α) Ω ≤
                ∑ β : Fin j → Fin d,
                  iteratedWeakSobolevNorm (d := d) 1 2 (F j β) Ω :=
              Finset.single_le_sum
                (f := fun β : Fin j → Fin d =>
                  iteratedWeakSobolevNorm (d := d) 1 2 (F j β) Ω)
                (fun _ _ => zero_le) (Finset.mem_univ α)
            exact hsingle₂.trans hrange
          exact (eLpNorm_le_wkpNorm (d := d) 1 2 Ω (F j α)).trans hsingle
        have hlowT : eLpNorm (F j α) 2 (volume.restrict Ω) ≤ T :=
          hlow.trans (le_add_right le_rfl)
        have hnext_bound : ∀ a : Fin d,
            iteratedWeakSobolevNorm (d := d) (gap + 1 + 1) 2
              (chosenWeakPartialOrZero (d := d) 2 a (F j α) Ω) Ω ≤
              ((d : ℝ≥0∞) + 1) ^ gap * T := by
          intro a
          have h := (ih (j + 1) hj1 (Fin.snoc α a)).2
          rw [hrec j α a] at h
          simpa only [show gap + 1 + 1 = gap + 2 by omega] using h
        have hchain :
            iteratedWeakSobolevNorm (d := d) (gap + 1 + 2) 2 (F j α) Ω ≤
              ((d : ℝ≥0∞) + 1) ^ gap * T +
                ∑ _a : Fin d, ((d : ℝ≥0∞) + 1) ^ gap * T := by
          refine hrec_norm.trans (add_le_add ?_ ?_)
          · refine hlowT.trans ?_
            refine le_mul_of_one_le_left (zero_le) ?_
            exact one_le_pow₀ (le_add_of_nonneg_left (zero_le))
          · exact Finset.sum_le_sum (fun a _ => hnext_bound a)
        refine hchain.trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          pow_succ]
        ring
  have hmain := hgap m 0 (by omega) Fin.elim0
  have hnorm := hmain.2
  have hcast :
      ENNReal.ofReal (((d : ℝ) + 1) ^ m) =
        ((d : ℝ≥0∞) + 1) ^ m := by
    rw [ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [ENNReal.ofReal_add (by positivity) (by norm_num),
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [← h0]
  refine hnorm.trans (le_of_eq ?_)
  rw [hcast]

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
