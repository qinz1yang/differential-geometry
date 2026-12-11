module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsFold

@[expose] public section

set_option autoImplicit false

noncomputable section

open UpperHalfPlane Matrix
open scoped MatrixGroups

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

theorem cuspHeight_zero_eq (z : ℂ) :
    cuspHeight 0 z = z.im / (4 * ((z.re - 1 / 2) ^ 2 + z.im ^ 2)) := by
  rw [cuspHeight, cuspCoord_zero_im, show (4 * z.re - 2) ^ 2 + (4 * z.im) ^ 2 =
    4 * (4 * ((z.re - 1 / 2) ^ 2 + z.im ^ 2)) by ring, mul_div_mul_left _ _ four_ne_zero]

theorem cuspHeight_one_eq (z : ℂ) : cuspHeight 1 z = z.im / (4 * (z.re ^ 2 + z.im ^ 2)) := by
  rw [cuspHeight, cuspCoord_one_im, show (4 * z.re) ^ 2 + (4 * z.im) ^ 2 =
    4 * (4 * (z.re ^ 2 + z.im ^ 2)) by ring, mul_div_mul_left _ _ four_ne_zero]

theorem cuspHeight_two_eq (z : ℂ) : cuspHeight 2 z = z.im := by
  rw [cuspHeight, cuspCoord_two_im]

theorem le_cuspHeight_zero_iff {h : ℝ} (z : ℍ) :
    h ≤ cuspHeight 0 z ↔ 4 * h * ((z.re - 1 / 2) ^ 2 + z.im ^ 2) ≤ z.im := by
  have hp : 0 < 4 * ((z.re - 1 / 2) ^ 2 + z.im ^ 2) := by have := z.im_pos; positivity
  rw [cuspHeight_zero_eq, coe_re, coe_im, le_div_iff₀ hp]
  constructor <;> intro h' <;> linarith

theorem le_cuspHeight_one_iff {h : ℝ} (z : ℍ) :
    h ≤ cuspHeight 1 z ↔ 4 * h * (z.re ^ 2 + z.im ^ 2) ≤ z.im := by
  have hp : 0 < 4 * (z.re ^ 2 + z.im ^ 2) := by have := z.im_pos; positivity
  rw [cuspHeight_one_eq, coe_re, coe_im, le_div_iff₀ hp]
  constructor <;> intro h' <;> linarith

theorem cuspHeight_le_zero_iff {h : ℝ} (z : ℍ) :
    cuspHeight 0 z ≤ h ↔ z.im ≤ 4 * h * ((z.re - 1 / 2) ^ 2 + z.im ^ 2) := by
  have hp : 0 < 4 * ((z.re - 1 / 2) ^ 2 + z.im ^ 2) := by have := z.im_pos; positivity
  rw [cuspHeight_zero_eq, coe_re, coe_im, div_le_iff₀ hp]
  constructor <;> intro h' <;> linarith

theorem cuspHeight_le_one_iff {h : ℝ} (z : ℍ) :
    cuspHeight 1 z ≤ h ↔ z.im ≤ 4 * h * (z.re ^ 2 + z.im ^ 2) := by
  have hp : 0 < 4 * (z.re ^ 2 + z.im ^ 2) := by have := z.im_pos; positivity
  rw [cuspHeight_one_eq, coe_re, coe_im, div_le_iff₀ hp]
  constructor <;> intro h' <;> linarith

private theorem disjoint_inf {h y a : ℝ} (hh : 1 / 2 < h) (hy : 0 < y) (h1 : h ≤ y)
    (h2 : 4 * h * (a ^ 2 + y ^ 2) ≤ y) : False := by
  have : 4 * h * y ^ 2 ≤ y := by nlinarith [sq_nonneg a]
  have : 4 * h * y ≤ 1 := by nlinarith
  nlinarith

private theorem disjoint_fin {h x y : ℝ} (hh : 1 / 2 < h)
    (h1 : 4 * h * ((x - 1 / 2) ^ 2 + y ^ 2) ≤ y) (h2 : 4 * h * (x ^ 2 + y ^ 2) ≤ y) : False := by
  have hs : 4 * h * (2 * y ^ 2 + 1 / 8) ≤ 2 * y := by nlinarith [sq_nonneg (x - 1 / 4)]
  have h8 := mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ 8 * h)
  nlinarith [sq_nonneg (8 * h * y - 1)]

theorem cuspHeight_disjoint {h : ℝ} (hh : 1 / 2 < h) {i j : Fin 3} (hij : i ≠ j) (z : ℍ) :
    ¬ (h ≤ cuspHeight i z ∧ h ≤ cuspHeight j z) := by
  rintro ⟨hi, hj⟩
  have hy := z.im_pos
  have A0 : h ≤ cuspHeight 0 z → 4 * h * ((z.re - 1 / 2) ^ 2 + z.im ^ 2) ≤ z.im :=
    (le_cuspHeight_zero_iff z).1
  have A0' : h ≤ cuspHeight 0 z → 4 * h * ((1 / 2 - z.re) ^ 2 + z.im ^ 2) ≤ z.im :=
    fun H => by nlinarith [A0 H]
  have A1 : h ≤ cuspHeight 1 z → 4 * h * (z.re ^ 2 + z.im ^ 2) ≤ z.im :=
    (le_cuspHeight_one_iff z).1
  have A2 : h ≤ cuspHeight 2 z → h ≤ z.im := fun H => by rwa [cuspHeight_two_eq] at H
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hij rfl
    | exact disjoint_fin hh (A0 hi) (A1 hj)
    | exact disjoint_fin hh (A0 hj) (A1 hi)
    | exact disjoint_inf hh hy (A2 hj) (A0' hi)
    | exact disjoint_inf hh hy (A2 hi) (A0' hj)
    | exact disjoint_inf hh hy (A2 hj) (A1 hi)
    | exact disjoint_inf hh hy (A2 hi) (A1 hj)

def pantsCollar (h : ℝ) (j : Fin 3) : Set ℍ :=
  {z | z ∈ Geometry.Hyperbolic.idealTriangle ∧ h ≤ cuspHeight j z}

def pantsHexagon (h : ℝ) : Set ℍ :=
  {z | z ∈ Geometry.Hyperbolic.idealTriangle ∧ ∀ j, cuspHeight j z ≤ h}

theorem idealTriangle_eq_union (h : ℝ) :
    Geometry.Hyperbolic.idealTriangle = pantsHexagon h ∪ ⋃ j, pantsCollar h j := by
  ext z
  simp only [Set.mem_union, Set.mem_iUnion, pantsHexagon, pantsCollar, Set.mem_ofPred_eq]
  constructor
  · intro hz
    by_cases hj : ∀ j, cuspHeight j z ≤ h
    · exact Or.inl ⟨hz, hj⟩
    · push Not at hj
      obtain ⟨j, hj⟩ := hj
      exact Or.inr ⟨j, hz, hj.le⟩
  · rintro (⟨hz, -⟩ | ⟨j, hz, -⟩) <;> exact hz

theorem pantsCollar_disjoint {h : ℝ} (hh : 1 / 2 < h) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (pantsCollar h i) (pantsCollar h j) :=
  Set.disjoint_left.2 fun z hi hj => cuspHeight_disjoint hh hij z ⟨hi.2, hj.2⟩

theorem mem_pantsHexagon_iff (h : ℝ) (z : ℍ) : z ∈ pantsHexagon h ↔
    0 ≤ z.re ∧ z.re ≤ 1 / 2 ∧ 0 ≤ z.re ^ 2 + z.im ^ 2 - z.re / 2 ∧
      z.im ≤ 4 * h * ((z.re - 1 / 2) ^ 2 + z.im ^ 2) ∧ z.im ≤ 4 * h * (z.re ^ 2 + z.im ^ 2) ∧
        z.im ≤ h := by
  constructor
  · rintro ⟨⟨a, b, c⟩, hj⟩
    refine ⟨a, b, ?_, (cuspHeight_le_zero_iff z).1 (hj 0), (cuspHeight_le_one_iff z).1 (hj 1),
      ?_⟩
    · rw [← Geometry.Hyperbolic.wallSide_two]
      exact (Geometry.Hyperbolic.quarter_le_norm_iff z).1 c
    · have := hj 2
      rwa [cuspHeight_two_eq] at this
  · rintro ⟨a, b, c, d, e, f⟩
    refine ⟨⟨a, b, (Geometry.Hyperbolic.quarter_le_norm_iff z).2 (by rw [Geometry.Hyperbolic.wallSide_two]; exact c)⟩, fun j => ?_⟩
    fin_cases j
    · exact (cuspHeight_le_zero_iff z).2 d
    · exact (cuspHeight_le_one_iff z).2 e
    · change cuspHeight 2 z ≤ h
      rwa [cuspHeight_two_eq]

private theorem hexagon_im_bound {h x y : ℝ} (hh : 1 / 2 ≤ h) (hy : 0 < y) (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / 4) (hw : 0 ≤ x ^ 2 + y ^ 2 - x / 2) (hc : y ≤ 4 * h * (x ^ 2 + y ^ 2)) :
    1 / (8 * h) ≤ y := by
  by_contra H
  push Not at H
  have hh8 : 0 < 8 * h := by linarith
  have hy8 : 8 * h * y < 1 := by rwa [lt_div_iff₀ hh8, mul_comm] at H
  have hy4 : y ≤ 1 / 4 := by nlinarith
  have hx4 : x ≤ 4 * y ^ 2 := by nlinarith
  have hx2 : x ^ 2 ≤ y ^ 2 := by nlinarith
  have h2 : y ≤ 8 * h * y ^ 2 := by nlinarith
  nlinarith

theorem one_div_le_im_of_mem_pantsHexagon {h : ℝ} (hh : 1 / 2 ≤ h) {z : ℍ}
    (hz : z ∈ pantsHexagon h) : 1 / (8 * h) ≤ z.im := by
  obtain ⟨a, b, c, d, e, -⟩ := (mem_pantsHexagon_iff h z).1 hz
  rcases le_total z.re (1 / 4) with hx | hx
  · exact hexagon_im_bound hh z.im_pos a hx c e
  · have c' : 0 ≤ (1 / 2 - z.re) ^ 2 + z.im ^ 2 - (1 / 2 - z.re) / 2 := by
      have : (1 / 2 - z.re) ^ 2 + z.im ^ 2 - (1 / 2 - z.re) / 2 =
          z.re ^ 2 + z.im ^ 2 - z.re / 2 := by ring
      rw [this]
      exact c
    have d' : z.im ≤ 4 * h * ((1 / 2 - z.re) ^ 2 + z.im ^ 2) := by
      rw [show (1 / 2 - z.re) ^ 2 = (z.re - 1 / 2) ^ 2 by ring]
      exact d
    exact hexagon_im_bound hh z.im_pos (by linarith) (by linarith) c' d'

def hexagonSet (h : ℝ) : Set ℂ :=
  {w | 1 / (8 * h) ≤ w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1 / 2 ∧ 0 ≤ w.re ^ 2 + w.im ^ 2 - w.re / 2 ∧
    w.im ≤ 4 * h * ((w.re - 1 / 2) ^ 2 + w.im ^ 2) ∧ w.im ≤ 4 * h * (w.re ^ 2 + w.im ^ 2) ∧
      w.im ≤ h}

theorem coe_image_pantsHexagon {h : ℝ} (hh : 1 / 2 ≤ h) :
    ((↑) : ℍ → ℂ) '' pantsHexagon h = hexagonSet h := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, b, c, d, e, f⟩ := (mem_pantsHexagon_iff h z).1 hz
    exact ⟨one_div_le_im_of_mem_pantsHexagon hh hz, a, b, c, d, e, f⟩
  · rintro ⟨hy, a, b, c, d, e, f⟩
    have hp : 0 < w.im := lt_of_lt_of_le (by positivity) hy
    exact ⟨⟨w, hp⟩, (mem_pantsHexagon_iff h _).2 ⟨a, b, c, d, e, f⟩, rfl⟩

theorem isCompact_hexagonSet (h : ℝ) : IsCompact (hexagonSet h) := by
  have hbox : IsCompact (Set.Icc (0 : ℝ) (1 / 2) ×ℂ Set.Icc (1 / (8 * h)) h) :=
    isCompact_Icc.reProdIm isCompact_Icc
  refine hbox.of_isClosed_subset ?_ fun w hw => ⟨⟨hw.2.1, hw.2.2.1⟩, ⟨hw.1, hw.2.2.2.2.2.2⟩⟩
  have hre : Continuous fun w : ℂ => w.re := Complex.continuous_re
  have him : Continuous fun w : ℂ => w.im := Complex.continuous_im
  have hq : Continuous fun w : ℂ => w.re ^ 2 + w.im ^ 2 - w.re / 2 := by fun_prop
  have h0 : Continuous fun w : ℂ => 4 * h * ((w.re - 1 / 2) ^ 2 + w.im ^ 2) := by fun_prop
  have h1 : Continuous fun w : ℂ => 4 * h * (w.re ^ 2 + w.im ^ 2) := by fun_prop
  rw [hexagonSet]
  simp only [Set.ofPred_and]
  exact (isClosed_le continuous_const him).inter ((isClosed_le continuous_const hre).inter
    ((isClosed_le hre continuous_const).inter ((isClosed_le continuous_const hq).inter
    ((isClosed_le him h0).inter ((isClosed_le him h1).inter (isClosed_le him continuous_const))))))

theorem isCompact_pantsHexagon {h : ℝ} (hh : 1 / 2 ≤ h) : IsCompact (pantsHexagon h) := by
  rw [isEmbedding_coe.isInducing.isCompact_iff, coe_image_pantsHexagon hh]
  exact isCompact_hexagonSet h

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
