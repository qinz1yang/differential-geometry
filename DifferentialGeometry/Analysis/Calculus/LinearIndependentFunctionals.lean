module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

noncomputable section

namespace DifferentialGeometry

theorem surjective_prod_of_linearIndependent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L1 L2 : E →L[ℝ] ℝ) (h : LinearIndependent ℝ ![L1, L2]) :
    Function.Surjective fun x : E => (L1 x, L2 x) := by
  have hpair : ∀ α β : ℝ, α • L1 + β • L2 = 0 → α = 0 ∧ β = 0 :=
    LinearIndependent.pair_iff.mp h
  have hL1 : L1 ≠ 0 := by
    intro h0
    have hz := hpair 1 0 (by simp [h0])
    norm_num at hz
  obtain ⟨u, hu⟩ : ∃ u, L1 u ≠ 0 := by
    by_contra hnone
    apply hL1
    ext x
    by_contra hx
    exact hnone ⟨x, hx⟩
  have hex : ∃ w, L1 w = 0 ∧ L2 w ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hfac : L2 = (L2 u / L1 u) • L1 := by
      ext x
      have hz : L1 (x - (L1 x / L1 u) • u) = 0 := by
        simp [map_sub, map_smul, div_mul_cancel₀ (L1 x) hu]
      have hzw := hnone _ hz
      change L2 (x - (L1 x / L1 u) • u) = 0 at hzw
      rw [map_sub, map_smul, smul_eq_mul] at hzw
      calc
        L2 x = L2 x - (L1 x / L1 u) * L2 u + (L1 x / L1 u) * L2 u := by ring
        _ = (L1 x / L1 u) * L2 u := by rw [hzw]; ring
        _ = (L2 u / L1 u) * L1 x := by ring
    have hrel : (-(L2 u / L1 u)) • L1 + (1 : ℝ) • L2 = 0 := by
      ext x
      have hx := congrArg (fun L : E →L[ℝ] ℝ => L x) hfac
      simp only [smul_apply, smul_eq_mul] at hx
      simp only [add_apply, smul_apply, one_smul, smul_eq_mul,
        zero_apply]
      change -(L2 u / L1 u) * L1 x + L2 x = 0
      rw [hx]
      ring
    have hone := (hpair (-(L2 u / L1 u)) 1 hrel).2
    norm_num at hone
  obtain ⟨w, hw1, hw2⟩ := hex
  intro q
  refine ⟨(q.1 / L1 u) • u + ((q.2 - (q.1 / L1 u) * L2 u) / L2 w) • w, ?_⟩
  change (L1 ((q.1 / L1 u) • u + ((q.2 - (q.1 / L1 u) * L2 u) / L2 w) • w),
    L2 ((q.1 / L1 u) • u + ((q.2 - (q.1 / L1 u) * L2 u) / L2 w) • w)) = q
  apply Prod.ext
  · simp [map_add, map_smul, hw1, div_mul_cancel₀ (q.1) hu]
  · simp [map_add, map_smul, hw2]

theorem linearIndependent_of_surjective_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L1 L2 : E →L[ℝ] ℝ)
    (h : Function.Surjective fun x : E => (L1 x, L2 x)) :
    LinearIndependent ℝ ![L1, L2] := by
  rw [LinearIndependent.pair_iff]
  intro α β hrel
  constructor
  · obtain ⟨x, hx⟩ := h (1, 0)
    have hx1 : L1 x = 1 := by simpa using congrArg Prod.fst hx
    have hx2 : L2 x = 0 := by simpa using congrArg Prod.snd hx
    have hx' := congrArg (fun L : E →L[ℝ] ℝ => L x) hrel
    simpa [hx1, hx2] using hx'
  · obtain ⟨x, hx⟩ := h (0, 1)
    have hx1 : L1 x = 0 := by simpa using congrArg Prod.fst hx
    have hx2 : L2 x = 1 := by simpa using congrArg Prod.snd hx
    have hx' := congrArg (fun L : E →L[ℝ] ℝ => L x) hrel
    simpa [hx1, hx2] using hx'

end DifferentialGeometry
