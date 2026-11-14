module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.HittingTime

@[expose] public section

noncomputable section

open Set Filter Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology.Flow.FlowBand (hittingTime)

variable {X : Type*} [TopologicalSpace X]

theorem mem_uIcc_or_mem_uIcc_of_mem_Icc_min_max {t t' u : ℝ} (hu : u ∈ Icc (min t t') (max t t')) :
    u ∈ uIcc 0 t ∨ u ∈ uIcc 0 t' := by
  rcases le_total 0 u with h0 | h0
  · by_cases h1 : u ≤ t
    · exact Or.inl (mem_uIcc.2 (Or.inl ⟨h0, h1⟩))
    · refine Or.inr (mem_uIcc.2 (Or.inl ⟨h0, ?_⟩))
      have h2 := hu.2
      rcases le_total t t' with h | h
      · rwa [max_eq_right h] at h2
      · rw [max_eq_left h] at h2
        exact absurd h2 h1
  · by_cases h1 : t ≤ u
    · exact Or.inl (mem_uIcc.2 (Or.inr ⟨h1, h0⟩))
    · refine Or.inr (mem_uIcc.2 (Or.inr ⟨?_, h0⟩))
      have h2 := hu.1
      rcases le_total t t' with h | h
      · rw [min_eq_left h] at h2
        exact absurd h2 h1
      · rwa [min_eq_right h] at h2

theorem mem_closure_lt_of_rate {Φ : ℝ → X → X} (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2))
    (hΦ0 : ∀ x, Φ 0 x = x) {η : X → ℝ} {U : Set X} (hU : IsOpen U) {κ : ℝ} (hκ : 0 < κ)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    {x : X} (hx : x ∈ U) : x ∈ closure {y | η x < η y} := by
  have hc : Continuous (fun t : ℝ => Φ t x) := hΦ.comp (continuous_id.prodMk continuous_const)
  have hT : Tendsto (fun t : ℝ => Φ t x) (𝓝[>] 0) (𝓝 x) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [hΦ0] using this
  have hopen : IsOpen {t : ℝ | Φ t x ∈ U} := hU.preimage hc
  have h0 : (0 : ℝ) ∈ {t : ℝ | Φ t x ∈ U} := by
    change Φ 0 x ∈ U; rw [hΦ0]; exact hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  refine mem_closure_of_tendsto hT ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hsub : ∀ s ∈ Icc 0 t, Φ s x ∈ U := fun s hs => hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt ht.2)
  have := hrate x t ht.1.le hsub
  change η x < η (Φ t x)
  nlinarith [ht.1]

theorem mem_frontier_le_of_rate {Φ : ℝ → X → X} (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2))
    (hΦ0 : ∀ x, Φ 0 x = x) {η : X → ℝ} {U : Set X} (hU : IsOpen U) {κ : ℝ} (hκ : 0 < κ)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    {x : X} (hx : x ∈ U) {a : ℝ} (hxa : η x = a) : x ∈ frontier {y | η y ≤ a} := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (show η x ≤ a from hxa.le), ?_⟩
  refine closure_mono (fun y hy => ?_) (mem_closure_lt_of_rate hΦ hΦ0 hU hκ hrate hx)
  change ¬ η y ≤ a
  have : η x < η y := hy
  linarith

omit [TopologicalSpace X] in
theorem lt_of_rate_of_lt {Φ : ℝ → X → X} (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    {η : X → ℝ} {U : Set X} {κ : ℝ} (hκ : 0 < κ)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    {x : X} {t₁ t₂ : ℝ} (h12 : t₁ < t₂) (hU : ∀ s ∈ Icc t₁ t₂, Φ s x ∈ U) :
    η (Φ t₁ x) < η (Φ t₂ x) := by
  have h := hrate (Φ t₁ x) (t₂ - t₁) (by linarith) fun s hs => by
    rw [← hΦadd]
    exact hU (s + t₁) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [← hΦadd, sub_add_cancel] at h
  nlinarith

theorem isPathConnected_level_of_hittingTime {Φ : ℝ → X → X}
    (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2)) (hΦ0 : ∀ x, Φ 0 x = x) {η : X → ℝ}
    {a b c : ℝ} (hc : c ∈ Icc a b)
    (hcont : ContinuousOn (fun p : X × ℝ => hittingTime Φ η p.1 p.2) ((η ⁻¹' Icc a b) ×ˢ Icc a b))
    (hspec : ∀ x, η x ∈ Icc a b → η (Φ (hittingTime Φ η x c) x) = c)
    (hself : ∀ x, η x = c → hittingTime Φ η x c = 0) (hne : ∃ x, η x = c)
    (hjoin : ∀ x y, η x = c → η y = c → JoinedIn (η ⁻¹' Icc a b) x y) :
    IsPathConnected {x | η x = c} := by
  refine isPathConnected_iff.2 ⟨hne, fun x hx y hy => ?_⟩
  have hJ := hjoin x y hx hy
  set γ := hJ.somePath with hγ
  have hγmem : ∀ t, γ t ∈ η ⁻¹' Icc a b := hJ.somePath_mem
  have hτ : Continuous (fun t : unitInterval => hittingTime Φ η (γ t) c) := by
    have h1 : Continuous (fun t : unitInterval => ((γ t, c) : X × ℝ)) :=
      γ.continuous.prodMk continuous_const
    exact hcont.comp_continuous h1 fun t => ⟨hγmem t, hc⟩
  refine ⟨⟨⟨fun t => Φ (hittingTime Φ η (γ t) c) (γ t), hΦ.comp (hτ.prodMk γ.continuous)⟩,
    ?_, ?_⟩, fun t => hspec (γ t) (hγmem t)⟩
  · change Φ (hittingTime Φ η (γ 0) c) (γ 0) = x
    rw [γ.source, hself x hx, hΦ0]
  · change Φ (hittingTime Φ η (γ 1) c) (γ 1) = y
    rw [γ.target, hself y hy, hΦ0]

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Topology.LevelSet

open DifferentialGeometry.Geometry.Collapse

theorem strictMonoOn_comp_hittingTime_of_rate {X : Type*} {Φ : ℝ → X → X}
    (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)) {η F : X → ℝ} {U : Set X} {κ κ' : ℝ}
    (hκ : 0 < κ) (hκ' : 0 < κ')
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    (hFrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → F x + κ' * t ≤ F (Φ t x))
    {a b : ℝ} (hU : ∀ x, η x ∈ Icc a b → x ∈ U) {p : X} (hp : η p ∈ Icc a b) {τ : ℝ → ℝ}
    (hlev : ∀ s ∈ Icc a b, η (Φ (τ s) p) = s)
    (hseg : ∀ s ∈ Icc a b, ∀ u ∈ uIcc 0 (τ s), η (Φ u p) ∈ uIcc (η p) s) :
    StrictMonoOn (fun s => F (Φ (τ s) p)) (Icc a b) := by
  intro s hs s' hs' hss'
  have hband : ∀ u ∈ Icc (min (τ s) (τ s')) (max (τ s) (τ s')), Φ u p ∈ U := by
    intro u hu
    apply hU
    rcases mem_uIcc_or_mem_uIcc_of_mem_Icc_min_max hu with h | h
    · exact uIcc_subset_Icc hp hs (hseg s hs u h)
    · exact uIcc_subset_Icc hp hs' (hseg s' hs' u h)
  have htt : τ s < τ s' := by
    by_contra hcon
    rcases (le_of_not_gt hcon).eq_or_lt with heq | hlt
    · have : s' = s := by rw [← hlev s hs, ← hlev s' hs', heq]
      exact absurd this (ne_of_gt hss')
    · have h := lt_of_rate_of_lt hΦadd hκ hrate hlt fun u hu =>
        hband u ⟨by rw [min_eq_right hlt.le]; exact hu.1, by rw [max_eq_left hlt.le]; exact hu.2⟩
      rw [hlev s hs, hlev s' hs'] at h
      exact absurd h (not_lt.2 hss'.le)
  exact lt_of_rate_of_lt hΦadd hκ' hFrate htt fun u hu =>
    hband u ⟨by rw [min_eq_left htt.le]; exact hu.1, by rw [max_eq_right htt.le]; exact hu.2⟩

end DifferentialGeometry.Topology.LevelSet
