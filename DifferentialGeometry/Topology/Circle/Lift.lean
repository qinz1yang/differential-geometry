module

public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
public import Mathlib.Order.Hom.Set
public import Mathlib.Topology.Order.MonotoneContinuity
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CourantLebesgueCircle

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Topology

namespace DifferentialGeometry.Topology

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
    rw [Geometry.dist_coe_eq_norm]
    refine (Geometry.norm_coe_le_abs _).trans_lt ?_
    rw [abs_of_nonpos (by linarith [ht.1])]
    linarith [ht.2]
  have hd := hmod _ _ hdt
  rw [← hψl, ← hψl, Geometry.dist_coe_eq_norm] at hd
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

theorem periodic_circle_coe_of_sub_one {ψ : ℝ → ℝ}
    (hinc : ∀ t, ψ (t + 1) = ψ t - 1) :
    Function.Periodic (fun t : ℝ => (ψ t : loopCircle)) 1 := by
  intro t
  change ((ψ (t + 1) : ℝ) : loopCircle) = ((ψ t : ℝ) : loopCircle)
  rw [hinc t, sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg, AddCircle.coe_period,
    neg_zero, add_zero]

theorem circleMapOfLift {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hper : Function.Periodic (fun t : ℝ => (ψ t : loopCircle)) 1) :
    ∃ σ : C(loopCircle, loopCircle),
      ∀ t : ℝ, σ (t : loopCircle) = (ψ t : loopCircle) := by
  let f : ℝ → loopCircle := fun t => (ψ t : loopCircle)
  have hf : ContinuousOn f (Icc 0 1) :=
    ((AddCircle.continuous_mk' (1 : ℝ)).comp hψ).continuousOn
  have h0 : f 0 = f 1 := by
    simpa only [f, zero_add] using (hper 0).symm
  have hlift : Continuous (AddCircle.liftIco (p := 1) 0 f) :=
    AddCircle.liftIco_zero_continuous h0 hf
  have hEq : hper.lift = AddCircle.liftIco (p := 1) 0 f := by
    funext x
    calc
      hper.lift x = f (AddCircle.equivIco (p := 1) 0 x : ℝ) := by
        conv_lhs => rw [← AddCircle.coe_equivIco (p := 1) (a := 0) (y := x)]
        rw [Function.Periodic.lift_coe]
      _ = AddCircle.liftIco (p := 1) 0 f x := by
        conv_rhs => rw [← AddCircle.coe_equivIco (p := 1) (a := 0) (y := x)]
        have hy : (AddCircle.equivIco (p := 1) 0 x : ℝ) ∈ Ico 0 1 := by
          simpa only [zero_add] using (AddCircle.equivIco (p := 1) 0 x).coe_prop
        rw [AddCircle.liftIco_zero_coe_apply (p := 1) (f := f) hy]
  refine ⟨⟨hper.lift, ?_⟩, fun t => hper.lift_coe t⟩
  rw [hEq]
  exact hlift

end DifferentialGeometry.Topology
