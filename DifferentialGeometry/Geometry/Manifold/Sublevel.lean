module

public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section

open Set Function
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Manifold

variable {E H W T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace W] [ChartedSpace H W]
  [TopologicalSpace T] [ConnectedSpace T]

theorem isPreconnected_sublevel_interior_of_product [IsManifold I ∞ W]
    {f : W → ℝ} {X : Set W} {a r c : ℝ}
    (D : T × Icc a r → {x : W // f x ≤ r}) (hDc : Continuous D) (hDs : Surjective D)
    (hDF : ∀ p, f (D p) = p.2)
    (hDX : ∀ p, (D p : W) ∈ X ↔ (p.2 : ℝ) = a) (hac : a < c) (hcr : c ≤ r)
    (hXW : ∀ y ∈ X, ¬ I.IsInteriorPoint y)
    (hbd : ∀ y, f y ≤ r → ¬ I.IsInteriorPoint y → y ∈ X) :
    IsPreconnected {x : {x : W // I.IsInteriorPoint x} | f x < c} := by
  have har : a ≤ r := hac.le.trans hcr
  rw [← (Topology.IsEmbedding.subtypeVal (p := fun x : W => I.IsInteriorPoint x)).isInducing.isPreconnected_image]
  have himage : (Subtype.val : {x : W // I.IsInteriorPoint x} → W) ''
      {x : {x : W // I.IsInteriorPoint x} | f x < c} =
      (fun q : T × ℝ => (D (q.1, Set.projIcc a r har q.2) : W)) ''
        (univ ×ˢ Ioo a c) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : f (x : W) < c := hx
      obtain ⟨p, hp⟩ := hDs ⟨x, hx'.le.trans hcr⟩
      have hfp : f (x : W) = p.2 := by rw [← hDF p, hp]
      have hnX : (D p : W) ∉ X := by
        rw [hp]
        exact fun h => hXW _ h x.property
      have hpa : (p.2 : ℝ) ≠ a := fun h => hnX ((hDX p).mpr h)
      refine ⟨(p.1, (p.2 : ℝ)), ⟨mem_univ _, lt_of_le_of_ne p.2.2.1 (Ne.symm hpa),
        by rw [← hfp]; exact hx'⟩, ?_⟩
      change (D (p.1, Set.projIcc a r har (p.2 : ℝ)) : W) = x
      rw [Set.projIcc_val, Prod.mk.eta, hp]
    · rintro ⟨q, ⟨-, hq1, hq2⟩, rfl⟩
      have hp2 : ((Set.projIcc a r har q.2 : Icc a r) : ℝ) = q.2 := by
        rw [Set.projIcc_of_mem har ⟨hq1.le, hq2.le.trans hcr⟩]
      have hint : I.IsInteriorPoint (D (q.1, Set.projIcc a r har q.2) : W) := by
        by_contra h
        have hX := (hDX _).mp (hbd _ (D (q.1, Set.projIcc a r har q.2)).2 h)
        change ((Set.projIcc a r har q.2 : Icc a r) : ℝ) = a at hX
        rw [hp2] at hX
        exact (ne_of_gt hq1) hX
      refine ⟨⟨_, hint⟩, ?_, rfl⟩
      change f (D (q.1, Set.projIcc a r har q.2) : W) < c
      rw [hDF]
      change ((Set.projIcc a r har q.2 : Icc a r) : ℝ) < c
      rw [hp2]
      exact hq2
  have hcont : Continuous fun q : T × ℝ => (D (q.1, Set.projIcc a r har q.2) : W) :=
    continuous_subtype_val.comp (hDc.comp (continuous_fst.prodMk
      (continuous_projIcc.comp continuous_snd)))
  have h := (isPreconnected_univ.prod (isPreconnected_Ioo (a := a) (b := c))).image _
    hcont.continuousOn
  rw [← himage] at h
  exact h

end DifferentialGeometry.Geometry.Manifold
