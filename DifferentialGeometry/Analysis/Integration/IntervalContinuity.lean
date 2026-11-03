module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

noncomputable section

open Set Filter MeasureTheory

open scoped Topology Interval

namespace DifferentialGeometry.Analysis

theorem continuousOn_intervalIntegral_of_local {X : Type*} [TopologicalSpace X]
    {x₀ : X} {f : X → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hloc : ∀ s₀ ∈ Icc a b, ∃ V : Set X, IsOpen V ∧ x₀ ∈ V ∧ ∃ K : Set ℝ, IsOpen K ∧
      s₀ ∈ K ∧ ∀ r₁ r₂, r₁ < r₂ → Icc r₁ r₂ ⊆ K ∩ Icc a b →
        ContinuousOn (fun x => ∫ r in r₁..r₂, f x r) V ∧
          ∀ x ∈ V, IntervalIntegrable (f x) volume r₁ r₂) :
    ∃ V : Set X, IsOpen V ∧ x₀ ∈ V ∧ ContinuousOn (fun x => ∫ r in a..b, f x r) V := by
  classical
  rcases hab.eq_or_lt with rfl | hlt
  · refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
    simpa using (continuousOn_const (c := (0 : ℝ)) :
      ContinuousOn (fun _ : X => (0 : ℝ)) (univ : Set X))
  choose! V hV hx₀V K hK hsK hgood using hloc
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := Icc a b)
    (c := fun i : Icc a b => K i) isCompact_Icc (fun i => hK i i.2)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hsK x hx⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := (div_pos (sub_pos.2 hlt) hδ).trans hN
    exact_mod_cast this
  set h : ℝ := (b - a) / N with hhdef
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hh : 0 < h := div_pos (sub_pos.2 hlt) hNr
  have hhδ : h < δ := by
    rw [hhdef, div_lt_iff₀ hNr]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  let pt : ℕ → ℝ := fun i => a + i * h
  have hpt0 : pt 0 = a := by simp [pt]
  have hptN : pt N = b := by
    simp only [pt, hhdef]
    field_simp
    ring
  have hptI : ∀ i ≤ N, pt i ∈ Icc a b := by
    intro i hi
    have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
    refine ⟨by simp only [pt]; nlinarith, ?_⟩
    have : (i : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right hi' hh.le
    have hNh : (N : ℝ) * h = b - a := by
      simp only [hhdef]
      field_simp
    simp only [pt]
    linarith
  have hsel : ∀ i : ℕ, ∃ s : ℝ, i < N → s ∈ Icc a b ∧ Metric.ball (pt i) δ ⊆ K s := by
    intro i
    by_cases hi : i < N
    · obtain ⟨s, hs⟩ := hball (pt i) (hptI i hi.le)
      exact ⟨s, fun _ => ⟨s.2, hs⟩⟩
    · exact ⟨a, fun h' => absurd h' hi⟩
  choose s hs using hsel
  have hsub : ∀ i < N, Icc (pt i) (pt (i + 1)) ⊆ K (s i) ∩ Icc a b := by
    intro i hi r hr
    refine ⟨(hs i hi).2 ?_, (hptI i hi.le).1.trans hr.1, hr.2.trans (hptI (i + 1) hi).2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : pt (i + 1) = pt i + h := by
      simp only [pt]
      push_cast
      ring
    constructor <;> linarith [hr.1, hr.2]
  have hlt' : ∀ i, pt i < pt (i + 1) := fun i => by
    simp only [pt]
    push_cast
    nlinarith
  refine ⟨⋂ i ∈ Finset.range N, V (s i), ?_, ?_, ?_⟩
  · exact isOpen_biInter_finset fun i hi => hV (s i) (hs i (Finset.mem_range.1 hi)).1
  · exact mem_iInter₂.2 fun i hi => hx₀V (s i) (hs i (Finset.mem_range.1 hi)).1
  have hcont : ContinuousOn (fun x => ∑ i ∈ Finset.range N,
      ∫ r in pt i..pt (i + 1), f x r) (⋂ i ∈ Finset.range N, V (s i)) := by
    refine continuousOn_finsetSum _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    exact (hgood (s i) (hs i hi').1 (pt i) (pt (i + 1)) (hlt' i) (hsub i hi')).1.mono
      (biInter_subset_of_mem hi)
  refine hcont.congr fun x hx => ?_
  have hx' : ∀ i < N, x ∈ V (s i) := fun i hi =>
    mem_iInter₂.1 hx i (Finset.mem_range.2 hi)
  change (∫ r in a..b, f x r) =
    ∑ i ∈ Finset.range N, ∫ r in pt i..pt (i + 1), f x r
  rw [intervalIntegral.sum_integral_adjacent_intervals
    (fun i hi => (hgood (s i) (hs i hi).1 (pt i) (pt (i + 1)) (hlt' i) (hsub i hi)).2 x (hx' i hi)),
    hpt0, hptN]

end DifferentialGeometry.Analysis
