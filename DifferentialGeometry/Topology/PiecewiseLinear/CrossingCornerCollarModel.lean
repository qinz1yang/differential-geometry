module

public import DifferentialGeometry.Topology.PiecewiseLinear.CrossingNeighborhoodQuadrants

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

def cornerBase (a b : Bool) : Set (ℝ × ℝ) :=
  ((if a then Icc (0 : ℝ) (1 / 2) else Icc (-1 / 2 : ℝ) 0) ×ˢ {0}) ∪
    ({0} ×ˢ (if b then Icc (0 : ℝ) (1 / 2) else Icc (-1 / 2 : ℝ) 0))

noncomputable def cornerPush (a b : Bool) (z : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  (z.1.1 + (if a then z.2 / 2 else -z.2 / 2),
    z.1.2 + (if b then z.2 / 2 else -z.2 / 2))

theorem corner_base_isPolyhedron (a b : Bool) :
    IsPolyhedron (cornerBase a b) := by
  cases a <;> cases b <;>
    exact (isHPolytope_Icc.isPolyhedron.prod (isHPolytope_singleton _).isPolyhedron).union
      ((isHPolytope_singleton _).isPolyhedron.prod isHPolytope_Icc.isPolyhedron)

theorem corner_base_subset (a b : Bool) :
    cornerBase a b ⊆ crossingQuadrant a b := by
  cases a <;> cases b <;> rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
    rcases (by assumption : _ ∧ _) with ⟨h₀, h₁⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem corner_push_zero (a b : Bool) (p : ℝ × ℝ) :
    cornerPush a b (p, 0) = p := by simp [cornerPush]

theorem corner_push_injOn (a b : Bool) :
    InjOn (cornerPush a b) (cornerBase a b ×ˢ Icc (0 : ℝ) 1) := by
  intro z hz w hw hzw
  have hx := congrArg Prod.fst hzw
  have hy := congrArg Prod.snd hzw
  cases a <;> cases b <;>
    rcases hz with ⟨⟨hzx, hzy⟩ | ⟨hzx, hzy⟩, hzt⟩ <;>
    rcases hw with ⟨⟨hwx, hwy⟩ | ⟨hwx, hwy⟩, hwt⟩ <;>
    simp only [cornerPush, Bool.false_eq_true, ↓reduceIte] at hx hy <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
    apply Prod.ext <;> first
    | apply Prod.ext <;> linarith
    | linarith

theorem corner_push_mapsTo (a b : Bool) :
    MapsTo (cornerPush a b) (cornerBase a b ×ˢ Icc (0 : ℝ) 1)
      (crossingQuadrant a b) := by
  cases a <;> cases b <;>
    rintro ⟨⟨x, y⟩, t⟩ ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, ht⟩ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
    exact ⟨⟨by dsimp [cornerPush]; linarith,
      by dsimp [cornerPush]; linarith⟩,
      by dsimp [cornerPush]; linarith,
      by dsimp [cornerPush]; linarith⟩

theorem corner_push_sheet_contacts (a b : Bool) {p : ℝ × ℝ} {t : ℝ}
    (hp : p ∈ cornerBase a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((cornerPush a b (p, t)).1 = 0 ↔ p.1 = 0 ∧ t = 0) ∧
      ((cornerPush a b (p, t)).2 = 0 ↔ p.2 = 0 ∧ t = 0) := by
  cases a <;> cases b <;> rcases hp with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc, mem_singleton_iff] at * <;>
    constructor <;> constructor
  all_goals first
    | intro h; constructor <;> dsimp [cornerPush] at h <;> linarith
    | rintro ⟨h, rfl⟩; simpa only [corner_push_zero] using h

theorem corner_push_isPLHomeomorphOn (a b : Bool) :
    IsPLHomeomorphOn (cornerPush a b)
      (cornerBase a b ×ˢ Icc (0 : ℝ) 1)
      (cornerPush a b '' (cornerBase a b ×ˢ Icc (0 : ℝ) 1)) := by
  let L : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := cornerPush a b
      map_add' := by
        intro z w
        cases a <;> cases b <;> apply Prod.ext <;>
          dsimp [cornerPush] <;>
          simp only [neg_add, add_div] <;>
          exact add_add_add_comm _ _ _ _
      map_smul' := by
        intro c z
        cases a <;> cases b <;> apply Prod.ext <;>
          dsimp [cornerPush] <;>
          simp only [div_eq_mul_inv, mul_add, mul_assoc, mul_neg, neg_mul] }
  have hP : IsPolyhedron (cornerBase a b ×ˢ Icc (0 : ℝ) 1) :=
    (corner_base_isPolyhedron a b).prod isHPolytope_Icc.isPolyhedron
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
    ((isPiecewiseAffineOn_of_affine L.toAffineMap isOpen_univ).mono_of_isPolyhedron hP
      (subset_univ _)) (corner_push_injOn a b).bijOn_image

end DifferentialGeometry.Topology.PiecewiseLinear
