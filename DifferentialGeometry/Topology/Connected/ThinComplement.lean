module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

set_option autoImplicit false

open Set Filter

theorem isPathConnected_ball_sdiff_of_thin {m d : ℕ} (hdm : d + 2 ≤ m)
    {Z : Set (Fin m → ℝ)}
    (hZ : ∃ (ι : Type) (_ : Countable ι) (U : ι → Set (Fin d → ℝ))
      (g : ι → (Fin d → ℝ) → (Fin m → ℝ)),
      (∀ i, IsOpen (U i)) ∧ (∀ i, ContDiffOn ℝ 1 (g i) (U i)) ∧ Z ⊆ ⋃ i, g i '' U i)
    (x : Fin m → ℝ) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball x r \ Z) := by
  obtain ⟨ι, hι, U, g, hU, hg, hZU⟩ := hZ
  let S : (Fin m → ℝ) → Set (Fin m → ℝ) := fun p =>
    ⋃ i, (fun q : (Fin d → ℝ) × ℝ => p + q.2 • (g i q.1 - p)) '' (U i ×ˢ univ)
  have hSdim : ∀ p, dimH (S p) ≤ ((d + 1 : ℕ) : ENNReal) := by
    intro p
    rw [dimH_iUnion]
    refine iSup_le fun i => ?_
    have hdiff : DifferentiableOn ℝ (fun q : (Fin d → ℝ) × ℝ => p + q.2 • (g i q.1 - p))
        (U i ×ˢ univ) := by
      have hgi : DifferentiableOn ℝ (g i) (U i) := (hg i).differentiableOn one_ne_zero
      have h1 : DifferentiableOn ℝ (fun q : (Fin d → ℝ) × ℝ => g i q.1) (U i ×ˢ univ) :=
        hgi.comp differentiableOn_fst (fun q hq => hq.1)
      exact (differentiableOn_const p).add (differentiableOn_snd.smul (h1.sub_const p))
    refine (hdiff.dimH_image_le).trans ((dimH_mono (subset_univ _)).trans ?_)
    rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_self]
  have hdense : ∀ p q, Dense (S p ∪ S q)ᶜ := by
    intro p q
    apply dense_compl_of_dimH_lt_finrank
    rw [dimH_union, Module.finrank_fin_fun]
    have hlt : ((d + 1 : ℕ) : ENNReal) < (m : ENNReal) := by
      exact_mod_cast (show d + 1 < m by omega)
    exact max_lt ((hSdim p).trans_lt hlt) ((hSdim q).trans_lt hlt)
  have hZS : ∀ p, Z ⊆ S p := by
    intro p z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hZU hz)
    obtain ⟨u, hu, rfl⟩ := hi
    refine mem_iUnion.2 ⟨i, ⟨(u, 1), ⟨hu, mem_univ _⟩, ?_⟩⟩
    simp
  have hB : (Metric.ball x r).Nonempty := ⟨x, Metric.mem_ball_self hr⟩
  have hpick : ∀ p q, ∃ w ∈ Metric.ball x r, w ∉ S p ∧ w ∉ S q := by
    intro p q
    obtain ⟨w, hw, hwB⟩ := (hdense p q).exists_mem_open Metric.isOpen_ball hB
    simp only [mem_compl_iff, mem_union, not_or] at hw
    exact ⟨w, hwB, hw.1, hw.2⟩
  have hseg : ∀ p w, p ∈ Metric.ball x r \ Z → w ∈ Metric.ball x r → w ∉ S p →
      JoinedIn (Metric.ball x r \ Z) p w := by
    intro p w hp hw hwS
    apply JoinedIn.of_segment_subset
    intro y hy
    refine ⟨(convex_ball x r).segment_subset hp.1 hw hy, ?_⟩
    intro hyZ
    rw [segment_eq_image'] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hZU hyZ)
    obtain ⟨u, hu, hgu⟩ := hi
    have ht0 : t ≠ 0 := by
      rintro rfl
      apply hp.2
      simpa using hyZ
    apply hwS
    refine mem_iUnion.2 ⟨i, ⟨(u, t⁻¹), ⟨hu, mem_univ _⟩, ?_⟩⟩
    simp only
    rw [hgu, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht0, one_smul,
      add_sub_cancel]
  refine isPathConnected_iff.2 ⟨?_, ?_⟩
  · obtain ⟨w, hwB, hw, -⟩ := hpick x x
    exact ⟨w, hwB, fun hwZ => hw (hZS x hwZ)⟩
  · intro p hp q hq
    obtain ⟨w, hwB, hwp, hwq⟩ := hpick p q
    exact (hseg p w hp hwB hwp).trans (hseg q w hq hwB hwq).symm
