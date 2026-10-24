/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.Homeomorph.ConjugateFamily
import DifferentialGeometry.Topology.PiecewiseLinear.RadialBandPush
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceDiskLocalExtension
import DifferentialGeometry.Topology.PiecewiseLinear.Surface.AnnulusShrink

open Set Schoenflies

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_localExtension_of_halfAnnulus_embedding
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
    (e : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} → S) (he : Continuous e)
    (hinj : Function.Injective e) (u : Plane) (hu : ‖u‖ = 1) :
    ∃ κ : OpenPartialHomeomorph Plane S, u ∈ κ.source ∧
      (∀ v : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, v.val ∈ κ.source → κ v.val = e v) ∧
      ∀ v : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, e v ∈ κ.target → v.val ∈ κ.source :=
  exists_openPartialHomeomorph_eqOn_halfAnnulus e he hinj u hu

theorem exists_isotopy_shrink_halfAnnulus_outer
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
    (e : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} → S) (he : Continuous e)
    (hinj : Function.Injective e) :
    ∃ s : ℝ, 1 / 2 < s ∧ s < 1 ∧ ∃ G : ℝ → S ≃ₜ S,
      Continuous (fun p : ℝ × S => G p.1 p.2) ∧
      Continuous (fun p : ℝ × S => (G p.1).symm p.2) ∧
      G 0 = Homeomorph.refl S ∧
      G 1 '' range e = e '' {v | ‖v.val‖ ≤ s} :=
  exists_isotopy_image_eq_closedBall e he hinj

theorem exists_isotopy_shrink_halfAnnulus
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
    (e : {x : Plane // 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} → S) (he : Continuous e)
    (hinj : Function.Injective e) :
    ∃ a b : ℝ, 1 / 2 < a ∧ a < b ∧ b < 1 ∧ ∃ G : ℝ → S ≃ₜ S,
      Continuous (fun p : ℝ × S => G p.1 p.2) ∧
      Continuous (fun p : ℝ × S => (G p.1).symm p.2) ∧ G 0 = Homeomorph.refl S ∧
      G 1 '' range e = e '' {v | a ≤ ‖v.val‖ ∧ ‖v.val‖ ≤ b} :=
  exists_isotopy_image_eq_radialAnnulus e he hinj

end DifferentialGeometry.Topology.PiecewiseLinear
