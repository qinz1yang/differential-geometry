/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import DifferentialGeometry.Topology.Manifold.DiskIsotopy

@[expose] public section

open Set Metric Topology Schoenflies

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.Topology.PlanarJordan

theorem exists_openPartialHomeomorph_ball_of_closedBall_embedding
    {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S]
    (e : closedBall (0 : Plane) 1 → S) (he : Continuous e) (hinj : Function.Injective e) :
    ∃ κ : OpenPartialHomeomorph Plane S, κ.source = ball 0 1 ∧
      ∀ v : closedBall (0 : Plane) 1, v.val ∈ ball (0 : Plane) 1 → κ v.val = e v := by
  classical
  let F : Plane → S := fun x =>
    if hx : x ∈ closedBall (0 : Plane) 1 then e ⟨x, hx⟩
    else e ⟨0, mem_closedBall_self zero_le_one⟩
  have hFv : ∀ v : closedBall (0 : Plane) 1, F v.val = e v := fun v => dite_eq_left v.2
  have hFc : ContinuousOn F (ball (0 : Plane) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : (ball (0 : Plane) 1).domRestrict F =
        e ∘ (fun x : ball (0 : Plane) 1 => (⟨x.val, ball_subset_closedBall x.2⟩ :
          closedBall (0 : Plane) 1)) := by
      funext x
      exact hFv ⟨x.val, ball_subset_closedBall x.2⟩
    rw [h]
    exact he.comp (continuous_subtype_val.subtype_mk _)
  have hFinj : InjOn F (ball (0 : Plane) 1) := by
    intro x hx y hy hxy
    have h := hinj ((hFv ⟨x, ball_subset_closedBall hx⟩).symm.trans
      (hxy.trans (hFv ⟨y, ball_subset_closedBall hy⟩)))
    exact congrArg (fun w : closedBall (0 : Plane) 1 => w.val) h
  let e₀ := hFinj.toPartialEquiv F (ball (0 : Plane) 1)
  have hopen : IsOpenMap ((ball (0 : Plane) 1).domRestrict F) := by
    intro V hV
    have hV' : IsOpen (Subtype.val '' V) := isOpen_ball.isOpenMap_subtype_val V hV
    have hVb : Subtype.val '' V ⊆ ball (0 : Plane) 1 := by
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    have himage : (ball (0 : Plane) 1).domRestrict F '' V = F '' (Subtype.val '' V) := by
      rw [← image_comp]
      rfl
    rw [himage]
    exact isOpen_image_of_continuousOn_injOn (E := Plane) hV' (hFc.mono hVb) (hFinj.mono hVb)
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict e₀ hFc hopen isOpen_ball, rfl,
    fun v _ => hFv v⟩

theorem exists_isotopy_closedBall_embedding_onto
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
    (e : closedBall (0 : Plane) 1 → S) (he : Continuous e) (hinj : Function.Injective e)
    {W : Set S} (hW : IsOpen W) (hDW : range e ⊆ W) :
    ∃ O : Set S, IsOpen O ∧ O.Nonempty ∧ O ⊆ W ∧
      ∀ g : closedBall (0 : Plane) 1 → S, Continuous g → Function.Injective g → range g ⊆ O →
        ∃ G : ℝ → S ≃ₜ S, Continuous (fun p : ℝ × S => G p.1 p.2) ∧
          Continuous (fun p : ℝ × S => (G p.1).symm p.2) ∧ G 0 = Homeomorph.refl S ∧
          (∃ K : Set S, IsCompact K ∧ K ⊆ W ∧ ∀ t, EqOn (G t) id Kᶜ) ∧
          G 1 '' range e = range g := by
  obtain ⟨O, hO, hOne, -, hOW, hforall⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_ambient_isotopy_closedBall_embedding e he hinj hW hDW
  exact ⟨O, hO, hOne, hOW, hforall⟩

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set Metric Topology Schoenflies

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem conjugateMap_localExtension_apply
    {S : Type*} [TopologicalSpace S] {e : closedBall (0 : Plane) 1 → S}
    {κ : OpenPartialHomeomorph Plane S}
    (hκe : ∀ v : closedBall (0 : Plane) 1, v.val ∈ κ.source → κ v.val = e v)
    (hκc : ∀ v : closedBall (0 : Plane) 1, e v ∈ κ.target → v.val ∈ κ.source)
    (σ : Plane ≃ₜ Plane) {C : Set Plane} (hCs : C ⊆ κ.source) (hσ : EqOn σ id Cᶜ)
    (v : closedBall (0 : Plane) 1) (hv : σ v.val ∈ closedBall (0 : Plane) 1) :
    κ.symm.conjugateMap σ (e v) = e ⟨σ v.val, hv⟩ := by
  by_cases h : e v ∈ κ.target
  · have hvs := hκc v h
    have hsymm : κ.symm (e v) = v.val := by
      rw [← hκe v hvs, κ.left_inv hvs]
    have hσs : σ v.val ∈ κ.source := by
      by_contra hn
      have hnC : σ v.val ∉ C := fun hc => hn (hCs hc)
      have heq : σ (σ v.val) = σ v.val := hσ hnC
      rw [σ.injective heq] at hn
      exact hn hvs
    rw [κ.symm.conjugateMap_of_mem _ (by rwa [κ.symm_source]), hsymm]
    change κ (σ v.val) = _
    exact hκe ⟨σ v.val, hv⟩ hσs
  · have hvs : v.val ∉ κ.source := fun hs => h (by rw [← hκe v hs]; exact κ.map_source hs)
    have hσv : σ v.val = v.val := hσ (fun hc => hvs (hCs hc))
    rw [κ.symm.conjugateMap_of_notMem _ (by rwa [κ.symm_source])]
    congr 1
    exact Subtype.ext hσv.symm

theorem exists_isotopy_shrink_closedBall_embedding
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
    (e : closedBall (0 : Plane) 1 → S) (he : Continuous e) (hinj : Function.Injective e)
    {W : Set S} (hW : IsOpen W) (hDW : range e ⊆ W) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∃ G : ℝ → S ≃ₜ S,
      Continuous (fun p : ℝ × S => G p.1 p.2) ∧
      Continuous (fun p : ℝ × S => (G p.1).symm p.2) ∧
      G 0 = Homeomorph.refl S ∧
      (∃ K : Set S, IsCompact K ∧ K ⊆ W ∧ ∀ t, EqOn (G t) id Kᶜ) ∧
      G 1 '' range e = e '' {v | ‖v.val‖ ≤ s} := by
  classical
  obtain ⟨O, hO, -, hzeroO, hOW, hforall⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_ambient_isotopy_closedBall_embedding
      e he hinj hW hDW
  have hnhds : e ⁻¹' O ∈ 𝓝 (0 : closedBall (0 : Plane) 1) :=
    (hO.preimage he).mem_nhds hzeroO
  obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhds_iff.mp hnhds
  set s : ℝ := min (δ / 2) (1 / 2) with hsdef
  have hs0 : 0 < s := lt_min (by linarith) (by norm_num)
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hsδ : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let D : Set (closedBall (0 : Plane) 1) := {v | ‖v.val‖ ≤ s}
  have hDsub : e '' D ⊆ O := by
    rintro y ⟨v, hv, rfl⟩
    apply hδO
    change dist v (0 : closedBall (0 : Plane) 1) < δ
    have hdist : dist v (0 : closedBall (0 : Plane) 1) = ‖v.val‖ := by
      change dist (v : Plane) (0 : Plane) = ‖(v : Plane)‖
      simp
    rw [hdist]
    exact lt_of_le_of_lt hv hsδ
  have hmem : ∀ v : closedBall (0 : Plane) 1,
      s • (v : Plane) ∈ closedBall (0 : Plane) 1 := by
    intro v
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0.le]
    calc s * ‖(v : Plane)‖ ≤ 1 * 1 :=
          mul_le_mul hs1.le (mem_closedBall_zero_iff.mp v.2) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      _ = 1 := one_mul 1
  let g : closedBall (0 : Plane) 1 → S := fun v => e ⟨s • (v : Plane), hmem v⟩
  have hΦ : Continuous (fun v : closedBall (0 : Plane) 1 =>
      (⟨s • (v : Plane), hmem v⟩ : closedBall (0 : Plane) 1)) :=
    Continuous.subtype_mk (continuous_subtype_val.const_smul s) hmem
  have hgc : Continuous g := he.comp hΦ
  have hginj : Function.Injective g := by
    intro v w hvw
    have hv := congrArg Subtype.val (hinj hvw)
    apply Subtype.ext
    have hsne : s ≠ 0 := hs0.ne'
    have hv' : s⁻¹ • (s • (v : Plane)) = s⁻¹ • (s • (w : Plane)) :=
      congrArg (fun z : Plane => s⁻¹ • z) hv
    simpa only [smul_smul, inv_mul_cancel₀ hsne, one_smul] using hv'
  have hgrange : range g = e '' D := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      let w : closedBall (0 : Plane) 1 := ⟨s • (v : Plane), hmem v⟩
      refine ⟨w, ?_, rfl⟩
      change ‖(s • (v : Plane))‖ ≤ s
      rw [norm_smul, Real.norm_of_nonneg hs0.le]
      calc s * ‖(v : Plane)‖ ≤ s * 1 :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp v.2) hs0.le
        _ = s := mul_one s
    · rintro ⟨w, hw, rfl⟩
      change ‖(w : Plane)‖ ≤ s at hw
      let v : closedBall (0 : Plane) 1 := ⟨s⁻¹ • (w : Plane), by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le]
        rw [inv_mul_le_iff₀ hs0]
        simpa [mul_one] using hw⟩
      refine ⟨v, ?_⟩
      apply congrArg e
      apply Subtype.ext
      change s • (s⁻¹ • (w : Plane)) = (w : Plane)
      rw [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
  have hsubg : range g ⊆ O := by
    rw [hgrange]
    exact hDsub
  obtain ⟨G, hGc, hGci, hG0, hK, hGimg⟩ := hforall g hgc hginj hsubg
  refine ⟨s, hs0, hs1, G, hGc, hGci, hG0, hK, ?_⟩
  rw [hGimg, hgrange]
end DifferentialGeometry.Topology.PiecewiseLinear

end
