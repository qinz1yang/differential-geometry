/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import DifferentialGeometry.External.Schoenflies.CrosscutCells

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PlanarJordan

open Schoenflies

theorem isArcBetween_image (e : Plane ≃ₜ Plane) {A : Set Plane} {p q : Plane}
    (hA : IsArcBetween A p q) : IsArcBetween (e '' A) (e p) (e q) := by
  obtain ⟨f, hfc, hfi, hf, hp, hq⟩ := hA
  refine ⟨e ∘ f, e.continuous.comp_continuousOn hfc,
    fun _ hx _ hy hxy => hfi hx hy (e.injective hxy), ?_, ?_, ?_⟩
  · rw [image_comp, hf]
  · exact congrArg e hp
  · exact congrArg e hq

theorem isJordanCurve_image (e : Plane ≃ₜ Plane) {C : Set Plane}
    (hC : IsJordanCurve C) : IsJordanCurve (e '' C) := by
  obtain ⟨f, hf, himage⟩ := hC
  refine ⟨e ∘ f, ⟨e.continuous.comp_continuousOn hf.continuousOn,
    congrArg e hf.closes, fun _ hx _ hy hxy => hf.injOn hx hy (e.injective hxy)⟩, ?_⟩
  rw [image_comp, himage]

private theorem mapsTo_inside (e : Plane ≃ₜ Plane) (C : Set Plane) :
    MapsTo e (inside C) (inside (e '' C)) := by
  intro x hx
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, hxy⟩
    exact hx.1 (e.injective hxy ▸ hy)
  · rw [← e.image_compl, ← e.image_connectedComponentIn hx.1]
    exact ((Metric.isCompact_of_isClosed_isBounded isClosed_closure hx.2.closure).image
      e.continuous).isBounded.subset (image_mono subset_closure)

end DifferentialGeometry.Topology.PlanarJordan
