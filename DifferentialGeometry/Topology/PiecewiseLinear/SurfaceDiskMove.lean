/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.Homeomorph.Alexander
import DifferentialGeometry.Topology.Homeomorph.JordanDiskMove
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceDiskShrink
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.DiskIsotopy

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
