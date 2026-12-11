module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import DifferentialGeometry.Analysis.Calculus.Compactness.SmoothMap
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Calculus.Compactness


open Filter Set
open scoped ContDiff _root_.Topology

theorem norm_iteratedFDeriv_mul_le_of_tsupport_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ gg : E → ℝ} (r : ℕ) (hχ : ContDiff ℝ ∞ χ) (hgg : ContDiff ℝ ∞ gg)
    {Bχ Bg : ℝ} (hBχ0 : 0 ≤ Bχ) (hBg0 : 0 ≤ Bg)
    (hχbd : ∀ x ∈ tsupport χ, ∀ i : ℕ, i ≤ r → ‖iteratedFDeriv ℝ i χ x‖ ≤ Bχ)
    (hgbd : ∀ x ∈ tsupport χ, ∀ j : ℕ, j ≤ r → ‖iteratedFDeriv ℝ j gg x‖ ≤ Bg)
    (x : E) :
    ‖iteratedFDeriv ℝ r (fun y : E => χ y * gg y) x‖ ≤ 2 ^ r * Bχ * Bg := by
  refine le_trans (norm_iteratedFDeriv_mul_le hχ hgg x (by exact_mod_cast le_top)) ?_
  have hterm : ∀ i ∈ Finset.range (r + 1),
      (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖
          * ‖iteratedFDeriv ℝ (r - i) gg x‖
        ≤ (r.choose i : ℝ) * (Bχ * Bg) := by
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    by_cases hx : x ∈ tsupport χ
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul (hχbd x hx i hir) (hgbd x hx (r - i) (Nat.sub_le r i))
        (norm_nonneg _) hBχ0
    · have hχx : iteratedFDeriv ℝ i χ x = 0 := by
        have heq : χ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        rw [(heq.iteratedFDeriv ℝ i).eq_of_nhds]
        simp [iteratedFDeriv_fun_zero]
      rw [hχx]
      simp only [norm_zero, mul_zero, zero_mul]
      positivity
  refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  ring

theorem bumpMul_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hχ : ContDiff ℝ ∞ χ) (htsupp : tsupport χ ⊆ U)
    (hg : ContDiffOn ℝ ∞ g U) :
    ContDiff ℝ ∞ (fun x : E => χ x * g x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact (hχ.contDiffAt).mul (hg.contDiffAt (hU.mem_nhds hx))
  · have hx' : x ∉ tsupport χ := fun h => hx (htsupp h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx'] with z hz
    have hχz : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [hχz]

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
      MapConvergence.MapCInfConvergenceOnCompacts (Set.univ : Set E)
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


end DifferentialGeometry.Analysis.Calculus.Compactness
