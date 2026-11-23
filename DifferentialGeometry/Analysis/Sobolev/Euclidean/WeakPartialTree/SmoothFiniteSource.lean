module

public import DifferentialGeometry.Analysis.Calculus.TimeJet.Commutation
public import DifferentialGeometry.Analysis.Integration.Lp.ContinuousOn
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.FiniteWeakPartialSource
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

section

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace (ℝ × E)] [OpensMeasurableSpace (ℝ × E)]

theorem exists_spatial_derivative_tree_of_contDiffOn
    {I : Set ℝ} {Ω : Set E} (hI : UniqueDiffOn ℝ I) (hΩ : IsOpen Ω)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (I ×ˢ Ω))
    {K : Set (ℝ × E)} (hK : IsCompact K) (hKI : K ⊆ I ×ˢ Ω)
    (μ : Measure (ℝ × E)) (v : ι → E) :
    ∃ A : ∀ n : ℕ, (Fin n → ι) → ℝ × E → F,
      A 0 (fun i => Fin.elim0 i) = f ∧
      (∀ n α, ContDiffOn ℝ (⊤ : ℕ∞) (A n α) (I ×ˢ Ω)) ∧
      (∀ n α, MemLp (A n α) ∞ (μ.restrict K)) ∧
      ∀ n α i, A (n + 1) (Fin.cons i α) =
        fun p => fderiv ℝ (fun x => A n α (p.1, x)) p.2 (v i) := by
  let A : ∀ n : ℕ, (Fin n → ι) → ℝ × E → F := fun n =>
    Nat.rec (motive := fun n => (Fin n → ι) → ℝ × E → F) (fun _ => f)
      (fun _ B α p => fderiv ℝ (fun x => B (Fin.tail α) (p.1, x)) p.2 (v (α 0))) n
  have hA : ∀ n α, ContDiffOn ℝ (⊤ : ℕ∞) (A n α) (I ×ˢ Ω) := by
    intro n
    induction n with
    | zero => intro α; simpa only [A, Nat.rec_zero] using hf
    | succ n ih =>
        intro α
        simpa only [A, Nat.rec_add_one, Function.uncurry] using
          (spatialFDeriv_contDiffOn (G := fun t x => A n (Fin.tail α) (t, x))
          hI hΩ (ih (Fin.tail α))).clm_apply (contDiffOn_const (c := v (α 0)))
  refine ⟨A, ?_, hA, ?_, ?_⟩
  · simp only [A, Nat.rec_zero]
  · intro n α
    exact ((hA n α).continuousOn.mono hKI).memLp_top_of_isCompact hK hK.measurableSet
  · intro n α i
    simp only [A, Fin.tail_cons, Fin.cons_zero]

end DifferentialGeometry.Analysis
end
end

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_lp_weak_partial_tree_of_smooth_finite_sum
    {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {I T : Set ℝ} (hI : UniqueDiffOn ℝ I) (hT : IsCompact T) (hTI : T ⊆ I)
    {O Ω : Set E} (hO : IsOpen O) (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hΩO : closure Ω ⊆ O) (K : ℕ)
    (f : Lp ℝ p ((volume.restrict T).prod (volume.restrict Ω)))
    (A : ι → ℝ × E → ℝ)
    (Y : ι → ∀ n : ℕ, (Fin n → Fin d) →
      Lp ℝ p ((volume.restrict T).prod (volume.restrict Ω)))
    (hAsmooth : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (A j) (I ×ˢ O))
    (hYweak : ∀ j n, n < K → ∀ α i, ∀ᵐ t ∂volume.restrict T,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => Y j (n + 1) (Fin.cons i α) (t, x))
        (fun x => Y j n α (t, x)) Ω)
    (hf : f =ᵐ[(volume.restrict T).prod (volume.restrict Ω)] fun q =>
      ∑ j, A j q * Y j 0 (fun i => Fin.elim0 i) q) :
    ∃ F : ∀ n : ℕ, (Fin n → Fin d) →
        Lp ℝ p ((volume.restrict T).prod (volume.restrict Ω)),
      F 0 (fun i => Fin.elim0 i) = f ∧
        ∀ n, n < K → ∀ α i, ∀ᵐ t ∂volume.restrict T,
          DeGiorgi.HasWeakPartialDeriv i
            (fun x => F (n + 1) (Fin.cons i α) (t, x))
            (fun x => F n α (t, x)) Ω := by
  classical
  choose B hBroot hBsmooth hBLp hBD using fun j =>
    DifferentialGeometry.Analysis.exists_spatial_derivative_tree_of_contDiffOn
      hI hO (hAsmooth j) (hT.prod hΩc) (prod_mono hTI hΩO)
      ((volume : Measure ℝ).prod volume) (fun i : Fin d => EuclideanSpace.single i 1)
  have hB (j : ι) (n : ℕ) (α : Fin n → Fin d) :
      MemLp (B j n α) ∞ ((volume.restrict T).prod (volume.restrict Ω)) := by
    rw [Measure.prod_restrict]
    exact (hBLp j n α).mono_measure
      (Measure.restrict_mono_set _ (prod_mono Subset.rfl subset_closure))
  have hBslice (j : ι) (n : ℕ) (α : Fin n → Fin d) :
      ∀ᵐ t ∂volume.restrict T, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B j n α (t, x)) Ω := by
    filter_upwards [ae_restrict_mem hT.measurableSet] with t ht
    exact (hBsmooth j n α).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x hx => ⟨hTI ht, hΩO (subset_closure hx)⟩)
  apply exists_lp_weak_partial_tree_of_finite_sum hp hΩ K f B
    (fun j n α q => Y j n α q) (fun j n _ α => hB j n α)
    (fun j n _ α => Lp.memLp (Y j n α)) (fun j n _ α => hBslice j n α)
    (fun j n _ α i => Filter.EventuallyEq.of_eq (hBD j n α i)) hYweak
  simpa only [hBroot] using hf

end DifferentialGeometry.Analysis.Sobolev.Euclidean
