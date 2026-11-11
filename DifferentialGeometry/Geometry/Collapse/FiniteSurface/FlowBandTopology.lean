module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.HittingTime

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.FiniteSoul (hittingTime)

variable {X : Type*} [TopologicalSpace X]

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

end DifferentialGeometry.Geometry.Collapse
