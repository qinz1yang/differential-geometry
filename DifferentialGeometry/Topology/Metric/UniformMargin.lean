module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_uniform_negative_cthickening
    {X Z : Type*} [MetricSpace X] [TopologicalSpace Z]
    {C O : Set X} (hC : IsClosed C) (hO : IsOpen O) (hCO : C ⊆ O)
    {base : Z → X} (hbase : Continuous base) {A : Set Z} {f : Z → ℝ}
    (hf : ContinuousOn f (base ⁻¹' O)) (hneg : ∀ z ∈ A, base z ∈ C → f z < 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubseq : ∀ z : ℕ → Z, (∀ k, base (z k) ∈ cthickening δ C) → (∀ k, z k ∈ A) →
      ∃ p ∈ A, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 p)) :
    ∃ α : ℝ, 0 < α ∧ ∃ δ' : ℝ, 0 < δ' ∧ δ' < δ ∧
      ∀ z ∈ A, base z ∈ cthickening δ' C → f z ≤ -(2 * α) := by
  classical
  by_contra hcon
  have hseq : ∀ k : ℕ, ∃ z : Z, base z ∈ cthickening (δ / ((k : ℝ) + 2)) C ∧
      z ∈ A ∧ -(2 * (1 / ((k : ℝ) + 1))) < f z := by
    intro k
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 :=
      lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
        (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) k))
    by_contra hk
    apply hcon
    refine ⟨1 / ((k : ℝ) + 1),
      one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one),
      δ / ((k : ℝ) + 2), div_pos hδ (zero_lt_one.trans hk2),
      div_lt_self hδ hk2, ?_⟩
    intro z hz hzC
    by_contra hbad
    exact hk ⟨z, hzC, hz, lt_of_not_ge hbad⟩
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice hseq
  have hzK : ∀ k, base (z k) ∈ cthickening δ C := fun k =>
    cthickening_mono (div_le_self hδ.le
      ((by norm_num : (1 : ℝ) ≤ 2).trans
        (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) k)))) C (hz k).1
  obtain ⟨p, hpA, φ, hφ, hlim⟩ := hsubseq z hzK (fun k => (hz k).2.1)
  have hφt := hφ.tendsto_atTop
  have hplim : Tendsto (fun k => base (z (φ k))) atTop (𝓝 (base p)) :=
    (hbase.tendsto p).comp hlim
  have hδlim : Tendsto (fun k : ℕ => δ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hpC : base p ∈ C := by
    rw [← hC.closure_eq, closure_eq_iInter_cthickening]
    refine mem_iInter₂.mpr fun ε hε => ?_
    apply isClosed_cthickening.mem_of_tendsto hplim
    filter_upwards [(hδlim.comp hφt).eventually (ge_mem_nhds hε)] with k hk
    exact cthickening_mono hk C (hz (φ k)).1
  have hlimf : Tendsto (fun k => f (z (φ k))) atTop (𝓝 (f p)) :=
    (hf.continuousAt ((hO.preimage hbase).mem_nhds (hCO hpC))).tendsto.comp hlim
  have hlow : Tendsto (fun k => -(2 * (1 / ((φ k : ℝ) + 1)))) atTop (𝓝 0) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).neg.comp hφt
    rw [mul_zero, neg_zero] at h
    exact h
  have h0 : 0 ≤ f p :=
    le_of_tendsto_of_tendsto' hlow hlimf fun k => (hz (φ k)).2.2.le
  exact absurd (hneg p hpA hpC) (not_lt.mpr h0)

end DifferentialGeometry.Topology
