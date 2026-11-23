/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Connected.TwoComponentPartition
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleIntersection

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem levelPolygons_union_of_fiber_inter_subset_singleton
    {A B : Set E} (hA : IsClosed A) (hB : IsClosed B) (f : E → ℝ) (r : ℝ) (p : E)
    (hinter : (A ∩ B) ∩ {x | f x = r} ⊆ {p}) :
    levelPolygons (A ∪ B) f r = levelPolygons A f r ∪ levelPolygons B f r := by
  apply levelPolygons_union_of_inter_eq hA hB f r rfl p
  intro T hT _ x hx
  exact hinter ⟨hx.2, (hT.2 hx.1).2⟩

theorem disjoint_levelPolygons_of_fiber_inter_subset_singleton
    {A B : Set E} {f : E → ℝ} {r : ℝ} {p : E}
    (hinter : (A ∩ B) ∩ {x | f x = r} ⊆ {p}) :
    Disjoint (levelPolygons A f r) (levelPolygons B f r) := by
  apply Set.disjoint_left.mpr
  intro T hTA hTB
  have hsub : T ⊆ {p} := by
    intro x hx
    exact hinter ⟨⟨(hTA.2 hx).1, (hTB.2 hx).1⟩, (hTA.2 hx).2⟩
  obtain ⟨x, hxT⟩ := hTA.1.nonempty
  obtain ⟨y, hyT, hyx⟩ := (hTA.1.isConnected_sdiff_singleton_one x).nonempty
  exact hyx ((hsub hyT).trans (hsub hxT).symm)

theorem encard_levelPolygons_union_of_fiber_inter_subset_singleton
    {A B : Set E} (hA : IsClosed A) (hB : IsClosed B) (f : E → ℝ) (r : ℝ) (p : E)
    (hinter : (A ∩ B) ∩ {x | f x = r} ⊆ {p}) :
    (levelPolygons (A ∪ B) f r).encard =
      (levelPolygons A f r).encard + (levelPolygons B f r).encard := by
  rw [levelPolygons_union_of_fiber_inter_subset_singleton hA hB f r p hinter]
  exact Set.encard_union_eq
    (disjoint_levelPolygons_of_fiber_inter_subset_singleton hinter)

theorem levelPolygons_union_cap_of_fiber_subset_singleton
    {A D : Set E} (hA : IsClosed A) (f : E → ℝ) (r : ℝ) (p : E)
    (hcap : D ∩ {x | f x = r} ⊆ {p}) :
    levelPolygons (A ∪ D) f r = levelPolygons A f r := by
  ext T
  constructor
  · intro hT
    have hsub : T \ {p} ⊆ A := by
      intro x hx
      obtain ⟨hxA | hxD, hxf⟩ := hT.2 hx.1
      · exact hxA
      · exact (hx.2 (hcap ⟨hxD, hxf⟩)).elim
    have hTA : T ⊆ A := (hT.1.closure_sdiff_singleton_one p).symm.subset.trans
      (closure_minimal hsub hA)
    exact ⟨hT.1, fun x hx => ⟨hTA hx, (hT.2 hx).2⟩⟩
  · intro hT
    exact ⟨hT.1, fun x hx => ⟨Or.inl (hT.2 hx).1, (hT.2 hx).2⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem encard_levelPolygons_triangle_cap_pair_add_eq
    {A B D S : Set E} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∩ B ⊆ D) (hunion : A ∪ B = S) (H : E ≃ₜ E)
    (f : E → ℝ) (p : E)
    (hcap : ∀ x ∈ H '' D \ {H p}, f (H p) < f x) :
    (levelPolygons (H '' (A ∪ D)) f (f (H p))).encard +
        (levelPolygons (H '' (B ∪ D)) f (f (H p))).encard =
      (levelPolygons (H '' S) f (f (H p))).encard := by
  have hHA : IsClosed (H '' A) := H.isClosedMap A hA
  have hHB : IsClosed (H '' B) := H.isClosedMap B hB
  have hcapfiber : (H '' D) ∩ {x | f x = f (H p)} ⊆ {H p} := by
    intro x hx
    by_cases hxp : x = H p
    · exact hxp
    · exact ((hcap x ⟨hx.1, hxp⟩).ne hx.2.symm).elim
  have hinter : ((H '' A) ∩ (H '' B)) ∩ {x | f x = f (H p)} ⊆ {H p} := by
    intro x hx
    apply hcapfiber
    refine ⟨?_, hx.2⟩
    obtain ⟨a, ha, hax⟩ := hx.1.1
    obtain ⟨b, hb, hbx⟩ := hx.1.2
    have hab : a = b := H.injective (hax.trans hbx.symm)
    exact ⟨a, hAB ⟨ha, hab ▸ hb⟩, hax⟩
  have hAD : levelPolygons (H '' (A ∪ D)) f (f (H p)) =
      levelPolygons (H '' A) f (f (H p)) :=
    (congrArg (fun X => levelPolygons X f (f (H p))) (image_union H A D)).trans
      (levelPolygons_union_cap_of_fiber_subset_singleton hHA f (f (H p)) (H p) hcapfiber)
  have hBD : levelPolygons (H '' (B ∪ D)) f (f (H p)) =
      levelPolygons (H '' B) f (f (H p)) :=
    (congrArg (fun X => levelPolygons X f (f (H p))) (image_union H B D)).trans
      (levelPolygons_union_cap_of_fiber_subset_singleton hHB f (f (H p)) (H p) hcapfiber)
  have hsum : (levelPolygons (H '' (A ∪ D)) f (f (H p))).encard +
        (levelPolygons (H '' (B ∪ D)) f (f (H p))).encard =
      (levelPolygons (H '' A) f (f (H p))).encard +
        (levelPolygons (H '' B) f (f (H p))).encard :=
    (congrArg (fun Z : Set (Set E) => Z.encard +
        (levelPolygons (H '' (B ∪ D)) f (f (H p))).encard) hAD).trans
      (congrArg (fun Z : Set (Set E) =>
        (levelPolygons (H '' A) f (f (H p))).encard + Z.encard) hBD)
  have hsplit : (levelPolygons ((H '' A) ∪ (H '' B)) f (f (H p))).encard =
      (levelPolygons (H '' A) f (f (H p))).encard +
        (levelPolygons (H '' B) f (f (H p))).encard :=
    encard_levelPolygons_union_of_fiber_inter_subset_singleton
      hHA hHB f (f (H p)) (H p) hinter
  have hS : (levelPolygons ((H '' A) ∪ (H '' B)) f (f (H p))).encard =
      (levelPolygons (H '' S) f (f (H p))).encard :=
    congrArg (fun X => (levelPolygons X f (f (H p))).encard)
      ((image_union H A B).symm.trans (congrArg (fun X => H '' X) hunion))
  exact hsum.trans (hsplit.symm.trans hS)

end DifferentialGeometry.Topology.PiecewiseLinear

end
