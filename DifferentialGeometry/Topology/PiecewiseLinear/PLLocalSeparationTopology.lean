/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Connected.LimitSeparation
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

section ToleranceControlBody

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_pos_forall_mem_lt {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (s : Finset ι) : ∃ c : ℝ, 0 < c ∧ ∀ i ∈ s, c < a i := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert j s _ ih =>
      obtain ⟨c, hc, hcs⟩ := ih
      have hmin : 0 < min c (a j) := lt_min hc (ha j)
      refine ⟨min c (a j) / 2, by linarith, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with hij | hi
      · subst hij
        exact (half_lt_self hmin).trans_le (min_le_right _ _)
      · exact (half_lt_self hmin).trans ((min_le_left _ _).trans_lt (hcs i hi))

theorem exists_continuous_pos_lt_forall_lt_of_locallyFinite {ι X : Type*} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] {A : ι → Set X} (hA : LocallyFinite A) {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) {φ : X → ℝ} (hφ : Continuous φ) (hφpos : ∀ x, 0 < φ x) :
    ∃ ψ : X → ℝ, Continuous ψ ∧ (∀ x, 0 < ψ x) ∧ (∀ x, ψ x < φ x) ∧
      ∀ i, ∀ x ∈ A i, ψ x < a i := by
  classical
  have hconv : ∀ x : X,
      Convex ℝ (Ioo (0 : ℝ) (φ x) ∩ ⋂ i ∈ {i | x ∈ A i}, Iio (a i)) := fun x =>
    (convex_Ioo 0 (φ x)).inter (convex_iInter₂ fun i _ => convex_Iio (a i))
  have hlocal : ∀ x : X, ∃ c : ℝ,
      ∀ᶠ y in 𝓝 x, c ∈ Ioo (0 : ℝ) (φ y) ∩ ⋂ i ∈ {i | y ∈ A i}, Iio (a i) := by
    intro x
    obtain ⟨V, hV, hVfin⟩ := hA x
    obtain ⟨c, hc, hcs⟩ := exists_pos_forall_mem_lt ha hVfin.toFinset
    have hpos : 0 < min (φ x / 2) c := lt_min (by linarith [hφpos x]) hc
    have hW : {y | φ x / 2 < φ y} ∈ 𝓝 x :=
      (isOpen_lt continuous_const hφ).mem_nhds (half_lt_self (hφpos x))
    refine ⟨min (φ x / 2) c, ?_⟩
    filter_upwards [hV, hW] with y hyV hyW
    refine ⟨⟨hpos, (min_le_left _ _).trans_lt hyW⟩, mem_iInter₂.mpr fun i hi => ?_⟩
    exact (min_le_right _ _).trans_lt (hcs i (hVfin.mem_toFinset.mpr ⟨y, hi, hyV⟩))
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const hconv hlocal
  exact ⟨g, g.continuous, fun x => (hg x).1.1, fun x => (hg x).1.2,
    fun i x hx => mem_iInter₂.mp (hg x).2 i hx⟩

theorem exists_continuous_pos_lt_of_forall_eventually_le {X : Type*} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] {ρ : X → ℝ}
    (hρ : ∀ x : X, ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, c ≤ ρ y) :
    ∃ ψ : X → ℝ, Continuous ψ ∧ (∀ x, 0 < ψ x) ∧ ∀ x, ψ x < ρ x := by
  have hconv : ∀ x : X, Convex ℝ (Ioo (0 : ℝ) (ρ x)) := fun x => convex_Ioo 0 (ρ x)
  have hlocal : ∀ x : X, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ Ioo (0 : ℝ) (ρ y) := by
    intro x
    obtain ⟨c, hc, hcy⟩ := hρ x
    refine ⟨c / 2, ?_⟩
    filter_upwards [hcy] with y hy
    exact ⟨by linarith, (half_lt_self hc).trans_le hy⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const hconv hlocal
  exact ⟨g, g.continuous, fun x => (hg x).1, fun x => (hg x).2⟩

theorem dist_lt_of_image_subset_of_diam_lt {ι X Y : Type*} [PseudoMetricSpace Y] {K : Set X}
    {P : ι → Set X} {W : ι → Set Y} {F h : X → Y} {φ : X → ℝ} (hcover : K ⊆ ⋃ i, P i)
    (hW : ∀ i, Bornology.IsBounded (W i)) (hh : ∀ i, h '' P i ⊆ W i)
    (hF : ∀ i, F '' P i ⊆ W i) (hdiam : ∀ i, ∀ x ∈ P i, Metric.diam (W i) < φ x) :
    ∀ x ∈ K, dist (F x) (h x) < φ x := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
  exact (Metric.dist_le_diam_of_mem (hW i) (hF i ⟨x, hi, rfl⟩)
    (hh i ⟨x, hi, rfl⟩)).trans_lt (hdiam i x hi)

theorem isLocallyClosed_of_forall_exists_isCompact_mem_nhdsWithin {X : Type*}
    [TopologicalSpace X] [T2Space X] {K : Set X}
    (hK : ∀ x ∈ K, ∃ N ⊆ K, IsCompact N ∧ N ∈ 𝓝[K] x) : IsLocallyClosed K := by
  refine isLocallyClosed_iff_isLocallyClosedAt.mpr fun x hx => ?_
  apply isLocallyClosedAt_iff_exists_inter_closure_subset.mpr
  obtain ⟨N, hNK, hNc, hNnhds⟩ := hK x hx
  obtain ⟨V, hVopen, hxV, hVsub⟩ := mem_nhdsWithin.mp hNnhds
  refine ⟨V, hVopen.mem_nhds hxV, fun y hy => hNK ?_⟩
  have hclosure : closure (V ∩ K) ⊆ N := by
    rw [← hNc.isClosed.closure_eq]
    exact closure_mono hVsub
  exact hclosure (hVopen.inter_closure hy)

theorem IsLocallyClosed.exists_isOpen_isClosed_preimage_val {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsLocallyClosed K) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ IsClosed (((↑) : U → X) ⁻¹' K) :=
  ⟨coborder K, hK.isOpen_coborder, subset_coborder, isClosed_preimage_val_coborder⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end ToleranceControlBody

section SeparatesOfLocallyEventuallyEqBody

open Filter Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem separates_of_locally_eventually_eq {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] {M : ℕ → Set X} {L H K : Set X} {p : X}
    (hM : ∀ n, IsClosed (M n)) (hsep : ∀ n, Separates (M n) H K) (hp : ∀ n, p ∈ M n)
    (hH : IsPreconnected H) (hK : IsPreconnected K) (hL : IsClosed L) (hpL : p ∈ L)
    (hloc : ∀ x, x ≠ p → ∃ U ∈ 𝓝 x, ∃ n₀ : ℕ, ∀ n ≥ n₀, M n ∩ U = L ∩ U) :
    Separates L H K := by
  let Z : Set X := closure {p}
  have hpZ : p ∈ Z := subset_closure (mem_singleton p)
  have hZM : ∀ n, Z ⊆ M n := fun n =>
    closure_minimal (singleton_subset_iff.mpr (hp n)) (hM n)
  have hZL : Z ⊆ L := closure_minimal (singleton_subset_iff.mpr hpL) hL
  have hstable : ∀ x ∈ Zᶜ, ∃ U ∈ 𝓝 x, ∃ N : ℕ,
      ∀ n ≥ N, ∀ y ∈ U, (y ∈ M n ↔ y ∈ M N) := by
    intro x hx
    have hxne : x ≠ p := by
      rintro rfl
      exact hx hpZ
    obtain ⟨U, hU, N, hN⟩ := hloc x hxne
    refine ⟨U, hU, N, fun n hn y hy => ?_⟩
    have heq := Set.ext_iff.mp ((hN n hn).trans (hN N le_rfl).symm) y
    simpa only [mem_inter_iff, hy, and_true] using heq
  have hopenPath : ∀ V : Set X, IsOpen V → IsConnected V → IsPathConnected V :=
    fun V hV hVconn => hV.isConnected_iff_isPathConnected.mp hVconn
  obtain ⟨Clim, -, hZlim, hcompact, hseplim⟩ :=
    exists_isClosed_separating_limit_of_locally_eventually_constant
      hopenPath M hM isClosed_closure hZM hstable hH hK hsep
  have hlim : Clim = L := by
    ext x
    by_cases hxZ : x ∈ Z
    · exact iff_of_true (hZlim hxZ) (hZL hxZ)
    · have hxne : x ≠ p := by
        rintro rfl
        exact hxZ hpZ
      obtain ⟨U, hU, N, hN⟩ := hloc x hxne
      obtain ⟨n, hn, hnN⟩ := ((hcompact {x} isCompact_singleton
        (singleton_subset_iff.mpr hxZ)).and (eventually_ge_atTop N)).exists
      have hxU : x ∈ U := mem_of_mem_nhds hU
      have hMlim : x ∈ M n ↔ x ∈ Clim := by
        simpa only [mem_inter_iff, mem_singleton_iff, and_true] using Set.ext_iff.mp hn x
      have hML : x ∈ M n ↔ x ∈ L := by
        simpa only [mem_inter_iff, hxU, and_true] using Set.ext_iff.mp (hN n hnN) x
      exact hMlim.symm.trans hML
  exact hlim ▸ hseplim

end DifferentialGeometry.Topology.PiecewiseLinear
end SeparatesOfLocallyEventuallyEqBody
