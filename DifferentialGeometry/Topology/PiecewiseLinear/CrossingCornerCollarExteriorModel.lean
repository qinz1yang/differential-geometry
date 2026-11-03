module

public import DifferentialGeometry.Topology.PiecewiseLinear.CrossingCornerCollarModel

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def section34CornerExteriorPush (a b : Bool) (z : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  section34CornerPush a b (z.1, -z.2)

theorem section34_corner_exterior_push_zero (a b : Bool) (p : ℝ × ℝ) :
    section34CornerExteriorPush a b (p, 0) = p := by
  simp [section34CornerExteriorPush, section34_corner_push_zero]

theorem section34_corner_exterior_push_injOn (a b : Bool) :
    InjOn (section34CornerExteriorPush a b) (section34CornerBase a b ×ˢ Icc (0 : ℝ) 1) := by
  intro z hz w hw hzw
  have hx := congrArg Prod.fst hzw
  have hy := congrArg Prod.snd hzw
  cases a <;> cases b <;>
    rcases hz with ⟨⟨hzx, hzy⟩ | ⟨hzx, hzy⟩, hzt⟩ <;>
    rcases hw with ⟨⟨hwx, hwy⟩ | ⟨hwx, hwy⟩, hwt⟩ <;>
    simp only [section34CornerExteriorPush, section34CornerPush,
      Bool.false_eq_true, ↓reduceIte] at hx hy <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
    apply Prod.ext <;> first
    | apply Prod.ext <;> linarith
    | linarith

theorem section34_corner_exterior_push_mapsTo (a b : Bool) :
    MapsTo (section34CornerExteriorPush a b) (section34CornerBase a b ×ˢ Icc (0 : ℝ) 1)
      spliceSquare := by
  cases a <;> cases b <;>
    rintro ⟨⟨x, y⟩, t⟩ ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, ht⟩ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
    exact ⟨⟨by dsimp [section34CornerExteriorPush, section34CornerPush]; linarith,
      by dsimp [section34CornerExteriorPush, section34CornerPush]; linarith⟩,
      by dsimp [section34CornerExteriorPush, section34CornerPush]; linarith,
      by dsimp [section34CornerExteriorPush, section34CornerPush]; linarith⟩

theorem section34_corner_exterior_push_mem_quadrant (a b : Bool) {p : ℝ × ℝ} {t : ℝ}
    (hp : p ∈ section34CornerBase a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    section34CornerExteriorPush a b (p, t) ∈ section34CrossingQuadrant a b ↔ t = 0 := by
  constructor
  · intro h
    cases a <;> cases b <;> rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
      dsimp [section34CornerExteriorPush, section34CornerPush, section34CrossingQuadrant] at h <;>
      rcases h with ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩ <;>
      linarith
  · rintro rfl
    rw [section34_corner_exterior_push_zero]
    exact section34_corner_base_subset a b hp

theorem section34_corner_exterior_push_sheet_contacts (a b : Bool) (p : ℝ × ℝ) (t : ℝ) :
    ((section34CornerExteriorPush a b (p, t)).1 = 0 ↔
      p.1 = (if a then t / 2 else -t / 2)) ∧
      ((section34CornerExteriorPush a b (p, t)).2 = 0 ↔
        p.2 = (if b then t / 2 else -t / 2)) := by
  cases a <;> cases b <;>
    simp only [section34CornerExteriorPush, section34CornerPush,
      Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> constructor <;> intro h <;> linarith

theorem section34_corner_exterior_push_isPLHomeomorphOn (a b : Bool) :
    IsPLHomeomorphOn (section34CornerExteriorPush a b)
      (section34CornerBase a b ×ˢ Icc (0 : ℝ) 1)
      (section34CornerExteriorPush a b '' (section34CornerBase a b ×ˢ Icc (0 : ℝ) 1)) := by
  have hadd (d : Bool) (x y t u : ℝ) :
      (x + y) + (if d then -(t + u) / 2 else -(-(t + u)) / 2) =
        (x + (if d then -t / 2 else -(-t) / 2)) +
          (y + (if d then -u / 2 else -(-u) / 2)) := by
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_add, add_div,
      add_assoc, add_left_comm]
  have hsmul (d : Bool) (c x t : ℝ) :
      c * x + (if d then -(c * t) / 2 else -(-(c * t)) / 2) =
        c * (x + (if d then -t / 2 else -(-t) / 2)) := by
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, mul_add,
      ← mul_div_assoc, mul_neg]
  let L : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := section34CornerExteriorPush a b
      map_add' := by
        intro z w
        exact Prod.ext (hadd a z.1.1 w.1.1 z.2 w.2) (hadd b z.1.2 w.1.2 z.2 w.2)
      map_smul' := by
        intro c z
        exact Prod.ext (hsmul a c z.1.1 z.2) (hsmul b c z.1.2 z.2) }
  have hP : IsPolyhedron (section34CornerBase a b ×ˢ Icc (0 : ℝ) 1) :=
    (section34_corner_base_isPolyhedron a b).prod isHPolytope_Icc.isPolyhedron
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
    ((isPiecewiseAffineOn_of_affine L.toAffineMap isOpen_univ).mono_of_isPolyhedron hP
      (subset_univ _)) (section34_corner_exterior_push_injOn a b).bijOn_image

end DifferentialGeometry.Topology.PiecewiseLinear
