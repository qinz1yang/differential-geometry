import DifferentialGeometry.Topology.LoopSpace.AffineLift
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.MonotoneContinuity

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Topology

namespace DifferentialGeometry.Topology

private theorem norm_coe_le_abs_loopCircle (r : ℝ) : ‖(r : loopCircle)‖ ≤ |r| := by
  simpa using (QuotientAddGroup.norm_mk_le_norm (m := r))

private theorem dist_coe_eq_norm_loopCircle (a b : ℝ) :
    dist (a : loopCircle) (b : loopCircle) = ‖((b - a : ℝ) : loopCircle)‖ := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, ← norm_neg, ← AddCircle.coe_neg]
  congr 2
  ring

theorem lift_increment_lt_of_dist_lt {σ : C(loopCircle, loopCircle)} {ψ : ℝ → ℝ}
    (hψc : Continuous ψ) (hψl : ∀ t : ℝ, (ψ t : loopCircle) = σ (t : loopCircle))
    {η ε : ℝ} (hε : ε ≤ 1 / 2)
    (hmod : ∀ s t : loopCircle, dist s t < η → dist (σ s) (σ t) < ε) :
    ∀ a b : ℝ, a ≤ b → b - a < η → ψ b - ψ a < ε := by
  intro a b hab hba
  by_contra hcon
  push Not at hcon
  have hcont : ContinuousOn (fun t => ψ t - ψ a) (Icc a b) :=
    (hψc.sub continuous_const).continuousOn
  have hmem : ε ∈ Icc ((fun t => ψ t - ψ a) a) ((fun t => ψ t - ψ a) b) := by
    simp only [sub_self]
    have hε0 : 0 ≤ ε := by
      by_contra h
      push Not at h
      have := hmod (a : loopCircle) (a : loopCircle) (by
        rw [dist_self]
        linarith)
      rw [dist_self] at this
      linarith
    exact ⟨hε0, hcon⟩
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc hab hcont hmem
  simp only at hteq
  have hdt : dist (t : loopCircle) (a : loopCircle) < η := by
    rw [dist_coe_eq_norm_loopCircle]
    refine (norm_coe_le_abs_loopCircle _).trans_lt ?_
    rw [abs_of_nonpos (by linarith [ht.1])]
    linarith [ht.2]
  have hd := hmod _ _ hdt
  rw [← hψl, ← hψl, dist_coe_eq_norm_loopCircle] at hd
  have hnorm : ‖((ψ a - ψ t : ℝ) : loopCircle)‖ = ε := by
    have hx : ψ a - ψ t = -ε := by linarith
    rw [hx]
    have h0 : 0 ≤ ε := by linarith [hmem.1]
    have habs : |(-ε)| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_neg, abs_of_nonneg h0, abs_one]
      exact hε
    rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs, abs_neg,
      abs_of_nonneg h0]
  rw [hnorm] at hd
  exact lt_irrefl _ hd

theorem injective_circleMap_of_strictMono_lift {σ : C(loopCircle, loopCircle)} {a : ℝ → ℝ}
    (ha : Continuous a) (hmono : StrictMono a)
    (hperiod : ∀ t, a (t + 1) = a t + 1)
    (hlift : ∀ t : ℝ, (a t : loopCircle) = σ (t : loopCircle)) :
    Function.Injective σ := by
  let f : CircleDeg1Lift :=
    { toFun := a
      monotone' := hmono.monotone
      map_add_one' := hperiod }
  have hsur : Function.Surjective a :=
    (CircleDeg1Lift.continuous_iff_surjective f).mp ha
  let F : ℝ ≃ₜ ℝ := (hmono.orderIsoOfSurjective a hsur).toHomeomorph
  let H : loopCircle ≃ₜ loopCircle := affineCircleHomeomorph F hperiod
  have hH (θ : loopCircle) : H θ = σ θ := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    change (a t : loopCircle) = σ (t : loopCircle)
    exact hlift t
  intro θ η h
  apply H.injective
  rw [hH, hH, h]

end DifferentialGeometry.Topology
