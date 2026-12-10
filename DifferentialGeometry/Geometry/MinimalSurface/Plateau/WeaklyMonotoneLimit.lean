module

public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import DifferentialGeometry.Topology.LoopSpace.WeaklyMonotone

public section

set_option autoImplicit false
noncomputable section

open Set Filter Function
open DifferentialGeometry.Topology
open scoped Topology

namespace DifferentialGeometry.Geometry

theorem exists_continuous_lift (σ : C(loopCircle, loopCircle)) :
    ∃ Ψ : ℝ → ℝ, Continuous Ψ ∧ ∀ t : ℝ, (Ψ t : loopCircle) = σ (t : loopCircle) := by
  let p : ℝ → loopCircle := fun t => (t : loopCircle)
  have hcov : IsCoveringMap p := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (σ 0)
  let f : C(ℝ, loopCircle) := ⟨σ ∘ p, σ.continuous.comp hcov.continuous⟩
  obtain ⟨F, ⟨_, hFlift⟩, _⟩ := hcov.existsUnique_continuousMap_lifts f 0 a (by
    change (a : loopCircle) = σ (0 : loopCircle)
    exact ha)
  exact ⟨F, F.continuous, fun t => congrFun hFlift t⟩

theorem exists_int_abs_lt_of_norm_lt {x ε : ℝ} (h : ‖(x : loopCircle)‖ < ε) :
    ∃ m : ℤ, |x - m| < ε := by
  refine ⟨round x, ?_⟩
  simpa only [AddCircle.norm_eq, inv_one, one_mul, mul_one] using h

theorem half_le_abs_int_add_half (m m' : ℤ) : (1 / 2 : ℝ) ≤ |(m : ℝ) + 1 / 2 - m'| := by
  rcases le_or_gt m' m with h | h
  · have : (m' : ℝ) ≤ m := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem exists_int_const {d : ℝ → ℝ} (hd : Continuous d) {ε : ℝ} (hε : ε ≤ 1 / 4)
    (h : ∀ t, ∃ m : ℤ, |d t - m| < ε) : ∃ m : ℤ, ∀ t, |d t - m| < ε := by
  obtain ⟨m, hm⟩ := h 0
  refine ⟨m, fun t => ?_⟩
  obtain ⟨m', hm'⟩ := h t
  rcases lt_trichotomy m' m with hlt | heq | hgt
  · exfalso
    have hlt' : (m' : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    have h1 := abs_lt.mp hm'
    have h2 := abs_lt.mp hm
    obtain ⟨c, hc⟩ := intermediate_value_univ t 0 hd
      (show (m : ℝ) - 1 / 2 ∈ Icc (d t) (d 0) from ⟨by linarith [h1.2], by linarith [h2.1]⟩)
    obtain ⟨m'', hm''⟩ := h c
    have := half_le_abs_int_add_half (m - 1) m''
    have hcast : ((m - 1 : ℤ) : ℝ) + 1 / 2 = (m : ℝ) - 1 / 2 := by push_cast; ring
    rw [hcast, ← hc] at this
    linarith
  · subst heq
    exact hm'
  · exfalso
    have hgt' : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hgt
    have h1 := abs_lt.mp hm'
    have h2 := abs_lt.mp hm
    obtain ⟨c, hc⟩ := intermediate_value_univ 0 t hd
      (show (m : ℝ) + 1 / 2 ∈ Icc (d 0) (d t) from ⟨by linarith [h2.2], by linarith [h1.1]⟩)
    obtain ⟨m'', hm''⟩ := h c
    have := half_le_abs_int_add_half m m''
    rw [← hc] at this
    linarith

theorem monotone_of_approx {Ψ : ℝ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (ψ : ℝ → ℝ) (m : ℤ), (∀ t, |ψ t - m - Ψ t| < ε) ∧ Monotone ψ ∧
      ∀ t, ψ (t + 1) = ψ t + 1) :
    Monotone Ψ ∧ ∀ t, Ψ (t + 1) = Ψ t + 1 := by
  constructor
  · intro s t hst
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨ψ, m, hψ, hmono, -⟩ := h (ε / 2) (half_pos hε)
    have h1 := (abs_lt.mp (hψ s)).1
    have h2 := (abs_lt.mp (hψ t)).2
    have h3 := hmono hst
    linarith
  · intro t
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨ψ, m, hψ, -, hper⟩ := h (ε / 2) (half_pos hε)
    have h1 := abs_lt.mp (hψ t)
    have h2 := abs_lt.mp (hψ (t + 1))
    have h3 := hper t
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

theorem weaklyMonotoneOnce_closed_under_uniform_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {σ : ι → C(loopCircle, loopCircle)} {σ₀ : C(loopCircle, loopCircle)}
    (hσ : ∀ᶠ i in l, DifferentialGeometry.Topology.LoopSpace.IsWeaklyMonotoneOnce (σ i))
    (hlim : TendstoUniformly (fun i => (σ i : loopCircle → loopCircle)) σ₀ l) :
    DifferentialGeometry.Topology.LoopSpace.IsWeaklyMonotoneOnce σ₀ := by
  obtain ⟨Ψ, hΨc, hΨ⟩ := exists_continuous_lift σ₀
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∀ᶠ i in l, ∀ ψ : ℝ → ℝ, Continuous ψ →
      (∀ t, (ψ t : loopCircle) = σ i (t : loopCircle)) → ∃ m : ℤ, ∀ t, |ψ t - m - Ψ t| < ε := by
    intro ε hε hε4
    filter_upwards [Metric.tendstoUniformly_iff.mp hlim ε hε] with i hi ψ hψc hψ
    have hd : ∀ t, ∃ m : ℤ, |(ψ t - Ψ t) - m| < ε := by
      intro t
      apply exists_int_abs_lt_of_norm_lt
      have h1 := hi (t : loopCircle)
      rw [dist_comm, dist_eq_norm, ← hΨ t, ← hψ t, ← AddCircle.coe_sub] at h1
      exact h1
    obtain ⟨m, hm⟩ := exists_int_const (hψc.sub hΨc) hε4 hd
    refine ⟨m, fun t => ?_⟩
    have h2 := hm t
    rwa [show ψ t - m - Ψ t = (ψ t - Ψ t) - m by ring]
  by_cases hfreq : ∃ᶠ i in l, ∃ ψ : ℝ → ℝ, Continuous ψ ∧
      (∀ t, (ψ t : loopCircle) = σ i (t : loopCircle)) ∧ Monotone ψ ∧ ∀ t, ψ (t + 1) = ψ t + 1
  · have happ : ∀ ε : ℝ, 0 < ε → ∃ (ψ : ℝ → ℝ) (m : ℤ), (∀ t, |ψ t - m - Ψ t| < ε) ∧
        Monotone ψ ∧ ∀ t, ψ (t + 1) = ψ t + 1 := by
      intro ε hε
      obtain ⟨i, ⟨ψ, hψc, hψl, hmono, hper⟩, hi⟩ :=
        (hfreq.and_eventually (key (min ε (1 / 4)) (lt_min hε (by norm_num))
          (min_le_right _ _))).exists
      obtain ⟨m, hm⟩ := hi ψ hψc hψl
      exact ⟨ψ, m, fun t => (hm t).trans_le (min_le_left _ _), hmono, hper⟩
    obtain ⟨hmono, hper⟩ := monotone_of_approx happ
    exact ⟨Ψ, hΨc, hΨ, Or.inl ⟨hmono, hper⟩⟩
  · rw [not_frequently] at hfreq
    have hanti : ∀ᶠ i in l, ∃ ψ : ℝ → ℝ, Continuous ψ ∧
        (∀ t, (ψ t : loopCircle) = σ i (t : loopCircle)) ∧ Antitone ψ ∧
          ∀ t, ψ (t + 1) = ψ t - 1 := by
      filter_upwards [hσ, hfreq] with i hi hn
      obtain ⟨ψ, hc, hl, hs⟩ := hi
      rcases hs with hs | hs
      · exact absurd ⟨ψ, hc, hl, hs⟩ hn
      · exact ⟨ψ, hc, hl, hs⟩
    have happ : ∀ ε : ℝ, 0 < ε → ∃ (ψ : ℝ → ℝ) (m : ℤ),
        (∀ t, |ψ t - m - (fun s => -Ψ s) t| < ε) ∧ Monotone ψ ∧ ∀ t, ψ (t + 1) = ψ t + 1 := by
      intro ε hε
      obtain ⟨i, ⟨ψ, hψc, hψl, hanti, hper⟩, hi⟩ :=
        (hanti.and (key (min ε (1 / 4)) (lt_min hε (by norm_num))
          (min_le_right _ _))).exists
      obtain ⟨m, hm⟩ := hi ψ hψc hψl
      refine ⟨fun t => -ψ t, -m, fun t => ?_, fun s t hst => neg_le_neg (hanti hst), fun t => ?_⟩
      · have h2 := (hm t).trans_le (min_le_left _ _)
        rw [← abs_neg] at h2
        convert h2 using 2
        push_cast
        ring
      · simp only [hper]
        ring
    obtain ⟨hmono, hper⟩ := monotone_of_approx happ
    refine ⟨Ψ, hΨc, hΨ, Or.inr ⟨fun s t hst => ?_, fun t => ?_⟩⟩
    · exact neg_le_neg_iff.mp (hmono hst)
    · have h : -Ψ (t + 1) = -Ψ t + 1 := hper t
      linarith

end DifferentialGeometry.Geometry

end
