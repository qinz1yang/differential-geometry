module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import DifferentialGeometry.Analysis.Calculus.Compactness.SmoothMap
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.BumpMul

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter Set
open scoped ContDiff _root_.Topology

theorem exists_chart_smooth_convergence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (F : ℕ → E → ℝ)
    (hF : ∀ k : ℕ, ContDiffOn ℝ ∞ (F k) U)
    (hFbd : ∀ r : ℕ, ∀ L : Set E, IsCompact L → L ⊆ U →
      ∃ M : ℝ, ∀ k : ℕ, ∀ x ∈ L, ‖iteratedFDeriv ℝ r (F k) x‖ ≤ M)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (φ : ℕ → ℕ) (Φinf χ : E → ℝ),
      StrictMono φ ∧ ContDiff ℝ ∞ Φinf ∧ ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ U ∧ (∀ y ∈ K, χ y = 1) ∧
      (∀ k : ℕ, ContDiff ℝ ∞ (fun x : E => χ x * F k x)) ∧
      (∀ r : ℕ, ∃ M : ℝ, ∀ k : ℕ, ∀ x : E,
        ‖iteratedFDeriv ℝ r (fun y : E => χ y * F k y) x‖ ≤ M) ∧
      MapCInfConvergenceOnCompacts (Set.univ : Set E)
        (fun k => fun x : E => χ x * F (φ k) x) Φinf := by
  classical
  obtain ⟨χ, hχcd, hχcpt, hχone, hχsupp, -⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact hK hU hKU
  have hχK : ∀ y ∈ K, χ y = 1 := fun y hy => hχone.self_of_nhdsSet hy
  obtain ⟨χ1, hχ1cd, hχ1cpt, hχ1one, hχ1supp, -⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact hχcpt hU hχsupp
  have hχ1K : ∀ y ∈ tsupport χ, χ1 y = 1 :=
    fun y hy => hχ1one.self_of_nhdsSet hy
  let G : ℕ → E → ℝ := fun k x => χ1 x * F k x
  have hGcd : ∀ k : ℕ, ContDiff ℝ ∞ (G k) := fun k =>
    bumpMul_contDiff hU hχ1cd hχ1supp (hF k)
  have hΦcd : ∀ k : ℕ, ContDiff ℝ ∞ (fun x : E => χ x * F k x) := fun k =>
    bumpMul_contDiff hU hχcd hχsupp (hF k)
  have hGbd : ∀ r : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ∀ x ∈ tsupport χ,
      ∀ j : ℕ, j ≤ r → ‖iteratedFDeriv ℝ j (G k) x‖ ≤ M := by
    intro r
    let Mj : ℕ → ℝ := fun j =>
      Classical.choose (hFbd j (tsupport χ) hχcpt hχsupp)
    have hMj : ∀ j : ℕ, ∀ k : ℕ, ∀ x ∈ tsupport χ,
        ‖iteratedFDeriv ℝ j (F k) x‖ ≤ Mj j := fun j k x hx =>
      (Classical.choose_spec (hFbd j (tsupport χ) hχcpt hχsupp)) k x hx
    refine ⟨∑ j ∈ Finset.range (r + 1), max (Mj j) 0,
      Finset.sum_nonneg (fun j _ => le_max_right _ _), ?_⟩
    intro k x hx j hj
    have hgerm : G k =ᶠ[nhds x] F k := by
      filter_upwards [hχ1one.filter_mono (nhds_le_nhdsSet hx)] with z hz
      simp [G, hz]
    rw [(hgerm.iteratedFDeriv ℝ j).eq_of_nhds]
    exact (hMj j k x hx).trans
      ((le_max_left _ _).trans
        (Finset.single_le_sum (fun i _ => le_max_right (Mj i) 0)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hj))))
  have hχbd : ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ tsupport χ, ∀ i : ℕ, i ≤ r →
      ‖iteratedFDeriv ℝ i χ x‖ ≤ B := by
    intro r
    have hbd : ∀ i : ℕ, ∃ Bi : ℝ, ∀ x ∈ tsupport χ,
        ‖iteratedFDeriv ℝ i χ x‖ ≤ Bi := by
      intro i
      obtain ⟨Bi, hBi⟩ := hχcpt.bddAbove_image
        ((hχcd.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).continuousOn
      exact ⟨Bi, fun x hx => hBi ⟨x, hx, rfl⟩⟩
    choose Bi hBi using hbd
    refine ⟨∑ i ∈ Finset.range (r + 1), max (Bi i) 0,
      Finset.sum_nonneg (fun i _ => le_max_right _ _), ?_⟩
    intro x hx i hir
    exact (hBi i x hx).trans
      ((le_max_left _ _).trans
        (Finset.single_le_sum (fun j _ => le_max_right (Bi j) 0)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hir))))
  have hbasebd : ∀ r : ℕ, ∃ M : ℝ, ∀ k : ℕ, ∀ x : E,
      ‖iteratedFDeriv ℝ r (fun y : E => χ y * F k y) x‖ ≤ M := by
    intro r
    obtain ⟨Bχ, hBχ0, hBχ⟩ := hχbd r
    obtain ⟨Bg, hBg0, hBg⟩ := hGbd r
    refine ⟨2 ^ r * Bχ * Bg, fun k x => ?_⟩
    have hgbd : ∀ z ∈ tsupport χ, ∀ j : ℕ, j ≤ r →
        ‖iteratedFDeriv ℝ j (G k) z‖ ≤ Bg := fun z hz j hj =>
      hBg k z hz j hj
    have hprod : (fun y : E => χ y * F k y) = fun y : E => χ y * G k y := by
      funext y
      by_cases hy : y ∈ tsupport χ
      · simp [G, hχ1K y hy]
      · have hχy : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [G, hχy]
    rw [hprod]
    exact norm_iteratedFDeriv_mul_le_of_tsupport_bound r hχcd (hGcd k)
      hBχ0 hBg0 hBχ hgbd x
  obtain ⟨φ, Φinf, hφ, hΦinf, hconv⟩ :=
    exists_cInf_subseq (Φ := fun k => fun x : E => χ x * F k x) hΦcd
      (fun r L _ => by
        obtain ⟨M, hM⟩ := hbasebd r
        exact ⟨M, fun k x _ => hM k x⟩)
  exact ⟨φ, Φinf, χ, hφ, hΦinf, hχcd, hχsupp, hχK, hΦcd, hbasebd, hconv⟩

end CheegerGromovCompactness
end DifferentialGeometry
