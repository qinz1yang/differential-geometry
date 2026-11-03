module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology.Flow

private theorem frequently_of_clusterPt_within {X : Type*} [TopologicalSpace X]
    {C : Set X} {F : Filter X} {z : X} (hz : ClusterPt z F) (hF : F ≤ 𝓟 C)
    {P : X → Prop} (hP : ∀ᶠ y in 𝓝[C] z, P y) : ∃ᶠ y in F, P y := by
  have hne := hz.neBot
  have h1 : 𝓝 z ⊓ F ≤ 𝓝[C] z := le_inf inf_le_left (inf_le_right.trans hF)
  exact (Eventually.frequently (h1 hP)).filter_mono inf_le_right

theorem exists_omegaLimit_subset_of_lyapunov {X : Type*} [TopologicalSpace X] [T2Space X]
    (Φ : Flow ℝ X) {C Z : Set X} (hC : IsCompact C) {L : X → ℝ}
    (hL : ContinuousOn L C)
    (hmono : ∀ x T, (∀ s ∈ Icc 0 T, Φ s x ∈ C) →
      AntitoneOn (fun t => L (Φ t x)) (Icc 0 T))
    (hstrict : ∀ x ∈ C \ Z, (∀ t, 0 ≤ t → Φ t x ∈ C) →
      ∃ t, 0 < t ∧ L (Φ t x) < L x)
    {x : X} (hcon : ∀ t, 0 ≤ t → Φ t x ∈ C) :
    ∃ Ω : Set X, Ω.Nonempty ∧ IsCompact Ω ∧ Ω ⊆ C ∩ Z ∧
      ∀ t, MapsTo (Φ t) Ω Ω := by
  set g : ℝ → ℝ := fun t => L (Φ t x) with hg
  have hanti : AntitoneOn g (Ici 0) := by
    intro s hs t ht hst
    exact hmono x t (fun u hu => hcon u hu.1) ⟨hs, hst⟩ ⟨ht, le_rfl⟩ hst
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hL
  set G : ℝ → ℝ := fun t => g (max t 0) with hG
  have hGanti : Antitone G := fun a b hab =>
    hanti (by simp) (by simp) (max_le_max hab le_rfl)
  have hGbdd : BddBelow (range G) := ⟨-B, by
    rintro _ ⟨m, rfl⟩
    have h1 := hB _ (hcon (max m 0) (le_max_right _ _))
    rw [Real.norm_eq_abs] at h1
    have := neg_abs_le (L (Φ (max m 0) x))
    change -B ≤ L (Φ (max m 0) x)
    linarith⟩
  set ℓ := ⨅ m, G m with hℓ
  have hGℓ : Tendsto G atTop (𝓝 ℓ) := tendsto_atTop_ciInf hGanti hGbdd
  have hGle : ∀ m, ℓ ≤ G m := fun m => ciInf_le hGbdd m
  have hGeq : ∀ t, 0 ≤ t → G t = L (Φ t x) := fun t ht => by
    simp only [hG, hg, max_eq_left ht]
  set Ω := omegaLimit atTop (⇑Φ) {x} with hΩ
  have himage : closure (image2 (⇑Φ) (Ici 0) {x}) ⊆ C := by
    refine closure_minimal ?_ hC.isClosed
    rintro _ ⟨t, ht, y, hy, rfl⟩
    rw [mem_singleton_iff] at hy
    subst hy
    exact hcon t ht
  have hΩC : Ω ⊆ C :=
    (omegaLimit_subset_closure_image2 atTop (⇑Φ) {x} (Ici_mem_atTop (0 : ℝ))).trans
      himage
  have hΩne : Ω.Nonempty :=
    nonempty_omegaLimit_of_isCompact_absorbing atTop (⇑Φ) {x} hC
      ⟨Ici 0, Ici_mem_atTop 0, himage⟩ (singleton_nonempty x)
  have hΩc : IsCompact Ω := hC.of_isClosed_subset (isClosed_omegaLimit _ _ _) hΩC
  have htend : ∀ t : ℝ, Tendsto (t + ·) atTop atTop := fun t =>
    tendsto_atTop_atTop.2 fun b => ⟨b - t, fun s hs => by linarith⟩
  have hinv : ∀ t, MapsTo (Φ t) Ω Ω :=
    Flow.isInvariant_omegaLimit atTop Φ {x} htend
  set u : ℝ → X := fun t => Φ t x with hu
  set F : Filter X := map u atTop with hF
  have hFC : F ≤ 𝓟 C := by
    rw [hF, le_principal_iff, mem_map]
    exact eventually_atTop.2 ⟨0, fun t ht => hcon t ht⟩
  have hΩZ : ∀ z ∈ Ω, z ∈ Z := by
    intro z hz
    have hzC : z ∈ C := hΩC hz
    by_contra hzZ
    have hzcon : ∀ t, 0 ≤ t → Φ t z ∈ C := fun t _ => hΩC (hinv t hz)
    obtain ⟨t₀, ht₀, hlt⟩ := hstrict z ⟨hzC, hzZ⟩ hzcon
    have hzF : ClusterPt z F :=
      ((mem_omegaLimit_singleton_iff_mapClusterPt atTop (⇑Φ) x z).1 hz).clusterPt
    have hLz : L z = ℓ := by
      by_contra hne
      set ε := |L z - ℓ| / 2 with hε
      have hε0 : 0 < ε := by
        have : 0 < |L z - ℓ| := abs_pos.2 (sub_ne_zero.2 hne)
        positivity
      have h1 : ∀ᶠ y in 𝓝[C] z, |L y - L z| < ε :=
        (hL z hzC).tendsto (Metric.ball_mem_nhds (L z) hε0)
      have h2 : ∀ᶠ y in F, |L y - ℓ| < ε := by
        rw [hF, eventually_map]
        filter_upwards [hGℓ (Metric.ball_mem_nhds ℓ hε0), eventually_ge_atTop 0] with t ht ht0
        rw [← hGeq t ht0]
        exact ht
      obtain ⟨y, hy1, hy2⟩ :=
        ((frequently_of_clusterPt_within hzF hFC h1).and_eventually h2).exists
      have := abs_sub_le (L z) (L y) ℓ
      rw [abs_sub_comm (L z) (L y)] at this
      linarith
    rw [hLz] at hlt
    set F' : Filter X := map (Φ t₀) F with hF'
    have hF'C : F' ≤ 𝓟 C := by
      rw [hF', hF, map_map, le_principal_iff, mem_map]
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      change Φ t₀ (Φ t x) ∈ C
      rw [← Φ.map_add]
      exact hcon _ (by positivity)
    have hzF' : ClusterPt (Φ t₀ z) F' :=
      hzF.map (Φ.continuous_toFun t₀).continuousAt tendsto_map
    have hzC' : Φ t₀ z ∈ C := by
      rw [← hC.isClosed.closure_eq, mem_closure_iff_clusterPt]
      exact hzF'.mono hF'C
    have h1 : ∀ᶠ y in 𝓝[C] (Φ t₀ z), L y < ℓ :=
      (hL _ hzC').tendsto (Iio_mem_nhds hlt)
    have h2 : ∀ᶠ y in F', ℓ ≤ L y := by
      rw [hF', hF, map_map, eventually_map]
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      change ℓ ≤ L (Φ t₀ (Φ t x))
      rw [← Φ.map_add, ← hGeq _ (by positivity)]
      exact hGle _
    obtain ⟨y, hy1, hy2⟩ :=
      ((frequently_of_clusterPt_within hzF' hF'C h1).and_eventually h2).exists
    linarith
  exact ⟨Ω, hΩne, hΩc, fun z hz => ⟨hΩC hz, hΩZ z hz⟩, hinv⟩

end DifferentialGeometry.Topology.Flow
