module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field
public import DifferentialGeometry.Analysis.Calculus.DistanceSmoothing.SeminormMollification
public import DifferentialGeometry.Topology.Flow.FlowBand
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.Metric.UnitTangentBundle
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.ClosedBall.UnitDisk
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Surface.Recognition.CircleOpenMap
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Topology

namespace DifferentialGeometry.Geometry.FiniteSoul

open DifferentialGeometry.Topology.Flow.FlowBand (hittingTime)

variable {X : Type*}

theorem flow_neg_apply_flow {Φ : ℝ → X → X} (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)) (t : ℝ) (x : X) : Φ (-t) (Φ t x) = x := by
  rw [← hΦadd, neg_add_cancel, hΦ0]

theorem add_mul_le_of_forall_mem_Icc {Φ : ℝ → X → X}
    (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)) {η : X → ℝ} {U : Set X} {κ : ℝ}
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    {x : X} {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) (hU : ∀ u ∈ Icc t₁ t₂, Φ u x ∈ U) :
    η (Φ t₁ x) + κ * (t₂ - t₁) ≤ η (Φ t₂ x) := by
  have h := hrate (Φ t₁ x) (t₂ - t₁) (sub_nonneg.mpr h12) (fun s hs => by
    rw [← hΦadd]
    exact hU (s + t₁) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  rwa [← hΦadd, sub_add_cancel] at h

theorem le_and_le_of_forall_mem_Icc {Φ : ℝ → X → X}
    (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)) {η : X → ℝ} {U : Set X} {κ : ℝ}
    (hκ : 0 < κ)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    {x : X} {t₁ t₂ : ℝ} (hU : ∀ u ∈ Icc t₁ t₂, Φ u x ∈ U) {u : ℝ} (hu : u ∈ Icc t₁ t₂) :
    η (Φ t₁ x) ≤ η (Φ u x) ∧ η (Φ u x) ≤ η (Φ t₂ x) := by
  have h1 := add_mul_le_of_forall_mem_Icc hΦadd hrate hu.1
    (fun v hv => hU v ⟨hv.1, hv.2.trans hu.2⟩)
  have h2 := add_mul_le_of_forall_mem_Icc hΦadd hrate hu.2
    (fun v hv => hU v ⟨hu.1.trans hv.1, hv.2⟩)
  constructor
  · nlinarith [sub_nonneg.mpr hu.1]
  · nlinarith [sub_nonneg.mpr hu.2]

theorem eq_of_forall_mem_uIcc {Φ : ℝ → X → X}
    (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)) {η : X → ℝ} {U : Set X} {κ : ℝ}
    (hκ : 0 < κ)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    {x : X} {t t' : ℝ} (hU : ∀ u ∈ uIcc t t', Φ u x ∈ U) (heq : η (Φ t x) = η (Φ t' x)) :
    t = t' := by
  rcases le_total t t' with h | h
  · have hr := add_mul_le_of_forall_mem_Icc hΦadd hrate h
      (fun u hu => hU u (by rwa [uIcc_of_le h]))
    have : κ * (t' - t) ≤ 0 := by linarith
    have : t' - t ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      linarith [mul_pos hκ hc]
    linarith
  · have hr := add_mul_le_of_forall_mem_Icc hΦadd hrate h
      (fun u hu => hU u (by rwa [uIcc_of_ge h]))
    have : κ * (t - t') ≤ 0 := by linarith
    have : t - t' ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      linarith [mul_pos hκ hc]
    linarith

theorem exists_pos_Icc_sub_add_subset {W : Set ℝ} (hW : IsOpen W) {m M : ℝ}
    (h : Icc m M ⊆ W) (hmM : m ≤ M) : ∃ δ > 0, Icc (m - δ) (M + δ) ⊆ W := by
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.mp hW m (h ⟨le_rfl, hmM⟩)
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.isOpen_iff.mp hW M (h ⟨hmM, le_rfl⟩)
  refine ⟨min ε₁ ε₂ / 2, by positivity, fun u hu => ?_⟩
  have hm1 : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
  have hm2 : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
  rcases lt_or_ge u m with hum | hum
  · apply h₁
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
    linarith [hu.1]
  · rcases le_or_gt u M with huM | huM
    · exact h ⟨hum, huM⟩
    · apply h₂
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith [hu.2]

variable [TopologicalSpace X]

section Band

variable {Φ : ℝ → X → X} {η : X → ℝ} {U : Set X} {a b κ : ℝ}

theorem exists_forward_crossing (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hη : Continuous η) (hU : IsOpen U) (hκ : 0 < κ) (hbandU : η ⁻¹' Icc a b ⊆ U)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    {x : X} (hx : η x ∈ Icc a b) {s : ℝ} (hxs : η x ≤ s) (hsb : s ≤ b) :
    ∃ t, 0 ≤ t ∧ (∀ u ∈ Icc 0 t, η (Φ u x) ∈ Icc a b) ∧ η (Φ t x) = s := by
  have hs : s ∈ Icc a b := ⟨hx.1.trans hxs, hsb⟩
  have h := (DifferentialGeometry.Topology.Flow.FlowBand.exists_hittingTime_product
    (a := a) (b := b) (c := s) hΦ hΦ0 hΦadd hη hU hκ hs hbandU hrate).2.1 x hx s hs
  set t := DifferentialGeometry.Topology.Flow.FlowBand.hittingTime Φ η x s with ht
  have h1 : η (Φ t x) = s := by rw [ht]; exact h.1
  have hspec : ∀ u ∈ uIcc 0 t, η (Φ u x) ∈ uIcc (η x) s := by
    intro u hu
    rw [ht] at hu
    exact h.2.1 u hu
  have ht0 : 0 ≤ t := by
    by_contra hneg
    have htneg : t < 0 := lt_of_not_ge hneg
    have hU' : ∀ u ∈ Icc t 0, Φ u x ∈ U := by
      intro u hu
      apply hbandU
      have hu' : u ∈ uIcc 0 t := by rw [uIcc_of_ge htneg.le]; exact hu
      have hm := hspec u hu'
      rw [uIcc_of_le hxs] at hm
      exact ⟨hx.1.trans hm.1, hm.2.trans hs.2⟩
    have hr := add_mul_le_of_forall_mem_Icc hΦadd hrate htneg.le hU'
    rw [hΦ0, h1] at hr
    have hpos : 0 < κ * (0 - t) := mul_pos hκ (by linarith)
    nlinarith
  refine ⟨t, ht0, ?_, h1⟩
  intro u hu
  have hu' : u ∈ uIcc 0 t := by rw [uIcc_of_le ht0]; exact hu
  have hm := hspec u hu'
  rw [uIcc_of_le hxs] at hm
  exact ⟨hx.1.trans hm.1, hm.2.trans hs.2⟩

theorem exists_crossing (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hη : Continuous η) (hU : IsOpen U) (hκ : 0 < κ) (hbandU : η ⁻¹' Icc a b ⊆ U)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    {x : X} (hx : η x ∈ Icc a b) {s : ℝ} (hs : s ∈ Icc a b) :
    ∃ t : ℝ, η (Φ t x) = s ∧ ∀ u ∈ uIcc 0 t, η (Φ u x) ∈ uIcc (η x) s := by
  have h := (DifferentialGeometry.Topology.Flow.FlowBand.exists_hittingTime_product
    (a := a) (b := b) (c := s) hΦ hΦ0 hΦadd hη hU hκ hs hbandU hrate).2.1 x hx s hs
  exact ⟨DifferentialGeometry.Topology.Flow.FlowBand.hittingTime Φ η x s, h.1, h.2.1⟩

theorem hittingTime_spec (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hη : Continuous η) (hU : IsOpen U) (hκ : 0 < κ) (hbandU : η ⁻¹' Icc a b ⊆ U)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    {x : X} (hx : η x ∈ Icc a b) {s : ℝ} (hs : s ∈ Icc a b) :
    η (Φ (hittingTime Φ η x s) x) = s ∧
      ∀ u ∈ uIcc 0 (hittingTime Φ η x s), η (Φ u x) ∈ uIcc (η x) s := by
  have h := (DifferentialGeometry.Topology.Flow.FlowBand.exists_hittingTime_product
    (a := a) (b := b) (c := s) hΦ hΦ0 hΦadd hη hU hκ hs hbandU hrate).2.1 x hx s hs
  exact ⟨h.1, h.2.1⟩

theorem hittingTime_eq_of_forall_mem (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hη : Continuous η) (hU : IsOpen U) (hκ : 0 < κ) (hbandU : η ⁻¹' Icc a b ⊆ U)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    {x : X} (hx : η x ∈ Icc a b) {s : ℝ} (hs : s ∈ Icc a b) {t : ℝ}
    (htU : ∀ u ∈ uIcc 0 t, Φ u x ∈ U) (hts : η (Φ t x) = s) :
    hittingTime Φ η x s = t := by
  obtain ⟨h1, h2⟩ := hittingTime_spec hΦ hΦ0 hΦadd hη hU hκ hbandU hrate hx hs
  apply eq_of_forall_mem_uIcc hΦadd hκ hrate (x := x) (fun u hu => ?_) (h1.trans hts.symm)
  rcases uIcc_subset_uIcc_union_uIcc hu with hu' | hu'
  · rw [uIcc_comm] at hu'
    exact hbandU (uIcc_subset_Icc hx hs (h2 u hu'))
  · exact htU u hu'

theorem hittingTime_self (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hη : Continuous η) (hU : IsOpen U) (hκ : 0 < κ) (hbandU : η ⁻¹' Icc a b ⊆ U)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    {x : X} (hx : η x ∈ Icc a b) : hittingTime Φ η x (η x) = 0 :=
  hittingTime_eq_of_forall_mem hΦ hΦ0 hΦadd hη hU hκ hbandU hrate hx hx
    (fun u hu => by
      rw [uIcc_self, mem_singleton_iff] at hu
      rw [hu, hΦ0]; exact hbandU hx)
    (by rw [hΦ0])

theorem hittingTime_flow_hittingTime (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hη : Continuous η) (hU : IsOpen U) (hκ : 0 < κ) (hbandU : η ⁻¹' Icc a b ⊆ U)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    {x : X} (hx : η x ∈ Icc a b) {s : ℝ} (hs : s ∈ Icc a b) :
    hittingTime Φ η (Φ (hittingTime Φ η x s) x) (η x) = -hittingTime Φ η x s := by
  set τ := hittingTime Φ η x s with hτ
  obtain ⟨h1, h2⟩ := hittingTime_spec hΦ hΦ0 hΦadd hη hU hκ hbandU hrate hx hs
  rw [← hτ] at h1 h2
  refine hittingTime_eq_of_forall_mem hΦ hΦ0 hΦadd hη hU hκ hbandU hrate
    (by rw [h1]; exact hs) hx (fun u hu => ?_) ?_
  · rw [← hΦadd]
    have hu' : u + τ ∈ uIcc 0 τ := by
      rcases le_total τ 0 with h | h
      · rw [uIcc_of_ge h]
        rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ -τ)] at hu
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · rw [uIcc_of_le h]
        rw [uIcc_of_ge (by linarith : -τ ≤ (0 : ℝ))] at hu
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact hbandU (uIcc_subset_Icc hx hs (h2 _ hu'))
  · rw [flow_neg_apply_flow hΦ0 hΦadd]

theorem mul_abs_hittingTime_le (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hη : Continuous η) (hU : IsOpen U) (hκ : 0 < κ) (hbandU : η ⁻¹' Icc a b ⊆ U)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    {x : X} (hx : η x ∈ Icc a b) {s : ℝ} (hs : s ∈ Icc a b) :
    κ * |hittingTime Φ η x s| ≤ |s - η x| := by
  have h := (DifferentialGeometry.Topology.Flow.FlowBand.exists_hittingTime_product
    (a := a) (b := b) (c := s) hΦ hΦ0 hΦadd hη hU hκ hs hbandU hrate).2.1 x hx s hs
  exact h.2.2

theorem continuousOn_hittingTime (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hη : Continuous η) (hU : IsOpen U) (hκ : 0 < κ) (hbandU : η ⁻¹' Icc a b ⊆ U)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x)) :
    ContinuousOn (fun p : X × ℝ => hittingTime Φ η p.1 p.2) ((η ⁻¹' Icc a b) ×ˢ Icc a b) := by
  by_cases hab : a ≤ b
  · exact
      (DifferentialGeometry.Topology.Flow.FlowBand.exists_hittingTime_product
        (a := a) (b := b) (c := a) hΦ hΦ0 hΦadd hη hU hκ ⟨le_rfl, hab⟩ hbandU hrate).1
  · rw [show Icc a b = ∅ from Icc_eq_empty hab]
    simp

end Band

theorem exists_hittingTime_halfBand_product {Φ : ℝ → X → X}
    (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)) {η : X → ℝ}
    (hη : Continuous η) {a c : ℝ} (hc : c ∈ Ici a)
    (hrate : ∀ b, ∃ U : Set X, IsOpen U ∧ η ⁻¹' Icc a b ⊆ U ∧ ∃ κ > 0,
      ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x)) :
    ContinuousOn (fun p : X × ℝ => hittingTime Φ η p.1 p.2) ((η ⁻¹' Ici a) ×ˢ Ici a) ∧
      (∀ x, η x ∈ Ici a → ∀ s ∈ Ici a,
        η (Φ (hittingTime Φ η x s) x) = s ∧
          ∀ u ∈ uIcc 0 (hittingTime Φ η x s), η (Φ u x) ∈ uIcc (η x) s) ∧
      ∃ e : ({x : X // η x = c} × Ici a) ≃ₜ {x : X // η x ∈ Ici a},
        (∀ p, (e p : X) = Φ (hittingTime Φ η p.1 p.2) p.1) ∧
        (∀ y, ((e.symm y).1 : X) = Φ (hittingTime Φ η y c) y) ∧
        (∀ y, ((e.symm y).2 : ℝ) = η y) ∧
        (∀ p, η (e p) = p.2) ∧
        ∀ x : {x : X // η x = c}, (e (x, ⟨c, hc⟩) : X) = x := by
  choose U hUo hUband κ hκ hrateU using hrate
  have hmem : ∀ {x : ℝ} {b : ℝ}, x ∈ Ici a → x ≤ b → x ∈ Icc a b := fun hx hxb => ⟨hx, hxb⟩
  have hspec : ∀ x, η x ∈ Ici a → ∀ s ∈ Ici a,
      η (Φ (hittingTime Φ η x s) x) = s ∧
        ∀ u ∈ uIcc 0 (hittingTime Φ η x s), η (Φ u x) ∈ uIcc (η x) s := fun x hx s hs =>
    hittingTime_spec hΦ hΦ0 hΦadd hη (hUo (max (η x) s)) (hκ _) (hUband _) (hrateU _)
      (hmem hx (le_max_left _ _)) (hmem hs (le_max_right _ _))
  have hcont : ContinuousOn (fun p : X × ℝ => hittingTime Φ η p.1 p.2) ((η ⁻¹' Ici a) ×ˢ Ici a) := by
    rintro ⟨x₀, s₀⟩ ⟨hx₀, hs₀⟩
    set b₀ := max (η x₀) s₀ + 1 with hb₀
    have hloc := continuousOn_hittingTime hΦ hΦ0 hΦadd hη (hUo b₀) (hκ b₀) (hUband b₀)
      (hrateU b₀) (x₀, s₀)
      ⟨hmem hx₀ (by linarith [le_max_left (η x₀) s₀]),
        hmem hs₀ (by linarith [le_max_right (η x₀) s₀])⟩
    refine hloc.mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ?_)
    refine ⟨{p : X × ℝ | η p.1 < b₀ ∧ p.2 < b₀}, ?_, fun p hp => ?_⟩
    · have ho : IsOpen {p : X × ℝ | η p.1 < b₀ ∧ p.2 < b₀} :=
        (isOpen_lt (hη.comp continuous_fst) continuous_const).inter
          (isOpen_lt continuous_snd continuous_const)
      exact ho.mem_nhds ⟨by change η x₀ < b₀; linarith [le_max_left (η x₀) s₀],
        by change s₀ < b₀; linarith [le_max_right (η x₀) s₀]⟩
    · exact ⟨hmem hp.2.1 hp.1.1.le, hmem hp.2.2 hp.1.2.le⟩
  refine ⟨hcont, hspec, ?_⟩
  exact
    DifferentialGeometry.Topology.Flow.FlowBand.exists_homeomorph_of_hittingTime hΦ hΦ0 hΦadd hη hc
      hcont
    (fun x hx s hs => (hspec x hx s hs).1)
    (fun x hx s hs => hittingTime_flow_hittingTime hΦ hΦ0 hΦadd hη (hUo (max (η x) s)) (hκ _)
      (hUband _) (hrateU _) (hmem hx (le_max_left _ _)) (hmem hs (le_max_right _ _)))
    (fun x hx => hittingTime_self hΦ hΦ0 hΦadd hη (hUo (η x)) (hκ _) (hUband _) (hrateU _)
      (hmem hx le_rfl))

theorem rate_of_eventually {Φ : ℝ → X → X} (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)) {η : X → ℝ}
    (hη : Continuous η) {U : Set X} {κ : ℝ}
    (hdini : ∀ x ∈ U, ∀ κ' < κ, ∀ᶠ h in 𝓝[>] (0 : ℝ), η x + κ' * h ≤ η (Φ h x)) :
    ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x) := by
  intro x t ht hU
  have hf : Continuous (fun u : ℝ => -η (Φ u x)) :=
    (hη.comp (hΦ.comp (continuous_id.prodMk continuous_const))).neg
  have key := DifferentialGeometry.Analysis.Calculus.sub_le_mul_sub_of_eventually_increment_le
    (φ := fun u : ℝ => -η (Φ u x)) (B := -κ) ht hf.continuousOn (fun s hs c hc => ?_)
  · rw [hΦ0] at key
    linarith
  have hev := hdini (Φ s x) (hU s ⟨hs.1, hs.2.le⟩) (-c) (by linarith)
  have hmap : Tendsto (fun s' : ℝ => s' - s) (𝓝[>] s) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun s' : ℝ => s' - s) (𝓝 s) (𝓝 0) := by
        have := (continuous_sub_right s).tendsto s
        rwa [sub_self] at this
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s' hs'
      exact mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hs'))
  filter_upwards [hmap.eventually hev] with s' hs'
  rw [← hΦadd, sub_add_cancel] at hs'
  linarith

theorem exists_translation_band_product :
    ∃ e : ({x : ℝ // id x = 0} × Icc (0 : ℝ) 1) ≃ₜ {x : ℝ // id x ∈ Icc (0 : ℝ) 1},
      ∀ p, (e p : ℝ) = p.2 := by
  obtain ⟨-, -, e, -, -, -, heη, -⟩ :=
    DifferentialGeometry.Topology.Flow.FlowBand.exists_hittingTime_product (X := ℝ)
      (Φ := fun t x => t + x) (continuous_fst.add continuous_snd) (fun x => zero_add x)
    (fun s t x => add_assoc s t x) (η := id) continuous_id isOpen_univ (a := 0) (b := 1) (c := 0)
    (κ := 1) one_pos ⟨le_rfl, zero_le_one⟩ (subset_univ _)
    (fun x t _ _ => by simp only [id, one_mul]; linarith)
  exact ⟨e, heη⟩

end DifferentialGeometry.Geometry.FiniteSoul
section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric Function Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.FiniteSoul

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Surface
open DifferentialGeometry.Geometry.FiniteSoul

local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

section Kernels

variable {X : Type*} [TopologicalSpace X]

theorem exists_disk_of_homeomorph_recognition {Y : Type*} [TopologicalSpace Y] (φ : X ≃ₜ Y)
    (hY : ∀ D' : Set Y, IsCompact D' → (interior D').Nonempty → ∀ c' : Circle → Y,
      Continuous c' → Injective c' → frontier D' = range c' →
        ∃ e : Disk 2 → Y, IsClosedEmbedding e ∧ range e = D' ∧ e '' diskSphere 2 = range c')
    {D : Set X} (hD : IsCompact D) (hint : (interior D).Nonempty) {c : Circle → X}
    (hc : Continuous c) (hinj : Injective c) (hfr : frontier D = range c) :
    ∃ e : Disk 2 → X, IsClosedEmbedding e ∧ range e = D ∧ e '' diskSphere 2 = range c := by
  obtain ⟨e', he', hr', hb'⟩ := hY (φ '' D) (hD.image φ.continuous)
    (by rw [← φ.image_interior]; exact hint.image φ) (φ ∘ c) (φ.continuous.comp hc)
    (φ.injective.comp hinj) (by rw [← φ.image_frontier, hfr, range_comp])
  refine ⟨φ.symm ∘ e', φ.symm.isClosedEmbedding.comp he', ?_, ?_⟩
  · rw [range_comp, hr']
    exact φ.toEquiv.symm_image_image D
  · rw [image_comp, hb', range_comp]
    exact φ.toEquiv.symm_image_image (range c)

theorem exists_homeomorph_level_of_hittingTime {Φ : ℝ → X → X}
    (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2)) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)) {η : X → ℝ} (hη : Continuous η) {U : Set X}
    (hU : IsOpen U) {κ a b : ℝ} (hκ : 0 < κ) (hbandU : η ⁻¹' Icc a b ⊆ U)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    (hcont : ContinuousOn (fun p : X × ℝ => Flow.FlowBand.hittingTime Φ η p.1 p.2) ((η ⁻¹' Icc a b) ×ˢ Icc a b))
    {s s' : ℝ} (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) :
    ∃ h : {x : X // η x = s} ≃ₜ {x : X // η x = s'},
      ∀ x, (h x : X) = Φ (Flow.FlowBand.hittingTime Φ η x s') x := by
  have hmap : ∀ {t t' : ℝ}, t ∈ Icc a b → t' ∈ Icc a b → ∀ x : {x : X // η x = t},
      η (Φ (Flow.FlowBand.hittingTime Φ η x t') x) = t' := fun ht ht' x =>
    (hittingTime_spec hΦ hΦ0 hΦadd hη hU hκ hbandU hrate (by rw [x.2]; exact ht) ht').1
  have hcont' : ∀ {t t' : ℝ}, t ∈ Icc a b → t' ∈ Icc a b →
      Continuous (fun x : {x : X // η x = t} => Φ (Flow.FlowBand.hittingTime Φ η x t') x) := by
    intro t t' ht ht'
    have h1 : Continuous (fun x : {x : X // η x = t} => Flow.FlowBand.hittingTime Φ η x t') :=
      hcont.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        fun x => ⟨by change η x ∈ Icc a b; rw [x.2]; exact ht, ht'⟩
    exact hΦ.comp (h1.prodMk continuous_subtype_val)
  have hinv : ∀ {t t' : ℝ}, t ∈ Icc a b → t' ∈ Icc a b → ∀ x : {x : X // η x = t},
      Φ (Flow.FlowBand.hittingTime Φ η (Φ (Flow.FlowBand.hittingTime Φ η x t') x) t) (Φ (Flow.FlowBand.hittingTime Φ η x t') x) = x := by
    intro t t' ht ht' x
    have h := hittingTime_flow_hittingTime hΦ hΦ0 hΦadd hη hU hκ hbandU hrate
      (by rw [x.2]; exact ht) ht'
    rw [x.2] at h
    rw [h, flow_neg_apply_flow hΦ0 hΦadd]
  refine ⟨{ toFun := fun x => ⟨Φ (Flow.FlowBand.hittingTime Φ η x s') x, hmap hs hs' x⟩
            invFun := fun y => ⟨Φ (Flow.FlowBand.hittingTime Φ η y s) y, hmap hs' hs y⟩
            left_inv := fun x => Subtype.ext (hinv hs hs' x)
            right_inv := fun y => Subtype.ext (hinv hs' hs y)
            continuous_toFun := (hcont' hs hs').subtype_mk _
            continuous_invFun := (hcont' hs' hs).subtype_mk _ }, fun x => rfl⟩

end Kernels

end DifferentialGeometry.Geometry.FiniteSoul

end

end
