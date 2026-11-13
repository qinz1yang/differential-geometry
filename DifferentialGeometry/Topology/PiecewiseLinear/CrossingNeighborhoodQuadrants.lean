module

public import DifferentialGeometry.Topology.PiecewiseLinear.CrossingNeighborhoodQuadrantsSigns

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def crossingQuadrant (a b : Bool) : Set (ℝ × ℝ) :=
  (if a then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0) ×ˢ
    (if b then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0)

theorem crossing_quadrant_subset_square (a b : Bool) :
    crossingQuadrant a b ⊆ spliceSquare := by
  cases a <;> cases b <;>
    rintro ⟨x, y⟩ ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem IsCylindricalDiagram.crossing_neighborhood_quadrant_images
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {C X Y : Set E}
    (hf : IsCylindricalDiagram f spliceSquare C)
    (hends : ∀ x ∈ spliceSquare, f (x, 0) = f (x, 1))
    (hfirst : f '' (markedRibbon 0 ∪ markedRibbon 2) = C ∩ frontier X)
    (hsecond : f '' (markedRibbon 1 ∪ markedRibbon 3) = C ∩ frontier Y)
    (hpages : ∀ i : Fin 4, f '' markedRibbon i = C ∩
      ![frontier X ∩ Y, frontier Y ∩ X, frontier X \ interior Y, frontier Y \ interior X] i)
    (hX : IsClosed X) (hY : IsClosed Y) (a b : Bool) :
    f '' (crossingQuadrant a b ×ˢ Icc (0 : ℝ) 1) =
      C ∩ (if b then X else (interior X)ᶜ) ∩ (if a then Y else (interior Y)ᶜ) := by
  have hread := hf.crossing_neighborhood_sign_readings hends hfirst hsecond hpages hX hY
  have hmem (p : (ℝ × ℝ) × ℝ) (hp : p ∈ spliceCylinder) :
      p.1 ∈ crossingQuadrant a b ↔
        f p ∈ (if b then X else (interior X)ᶜ) ∩
          (if a then Y else (interior Y)ᶜ) := by
    have h := hread p hp
    cases a <;> cases b <;>
      simp only [crossingQuadrant, Bool.false_eq_true, ↓reduceIte,
        mem_prod, mem_Icc, mem_inter_iff, mem_compl_iff, h.1, h.2.1, h.2.2.1, h.2.2.2,
        not_lt] <;>
      constructor <;> intro hh
    all_goals first
      | exact ⟨hh.2.2, hh.1.2⟩
      | exact ⟨hh.2.1, hh.1.2⟩
      | exact ⟨hh.2.2, hh.1.1⟩
      | exact ⟨hh.2.1, hh.1.1⟩
      | exact ⟨⟨hp.1.1.1, hh.2⟩, hp.1.2.1, hh.1⟩
      | exact ⟨⟨hp.1.1.1, hh.2⟩, hh.1, hp.1.2.2⟩
      | exact ⟨⟨hh.2, hp.1.1.2⟩, hp.1.2.1, hh.1⟩
      | exact ⟨⟨hh.2, hp.1.1.2⟩, hh.1, hp.1.2.2⟩
  apply Subset.antisymm
  · rintro y ⟨p, hp, rfl⟩
    have hpC : p ∈ spliceCylinder :=
      ⟨crossing_quadrant_subset_square a b hp.1, hp.2⟩
    exact ⟨⟨hf.image_eq ▸ mem_image_of_mem f hpC, ((hmem p hpC).mp hp.1).1⟩,
      ((hmem p hpC).mp hp.1).2⟩
  · rintro y ⟨⟨hyC, hyX⟩, hyY⟩
    obtain ⟨p, hp, rfl⟩ := hf.image_eq.symm.subset hyC
    exact ⟨p, ⟨(hmem p hp).mpr ⟨hyX, hyY⟩, hp.2⟩, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear
