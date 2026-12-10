module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCircleChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereEdge
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.CycleIncidence
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.CycleRim
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NeckBox
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.CycleBalls
import all DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.CycleRim
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section
section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.ThreeManifold
open scoped ContDiff Manifold Topology InnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

abbrev Decomposition.E2 := EuclideanSpace ℝ (Fin 2)
abbrev Decomposition.E3 := EuclideanSpace ℝ (Fin 3)
abbrev Decomposition.S2 := sphere (0 : GraphManifold.Decomposition.E3) 1

attribute [local instance] EuclideanSpace.instFactEqNatFinrankFin

def cycleOuterRadius : PartialDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ where
  toFun t := 4 / (1 + t)
  invFun r := 4 / r - 1
  source := Ioi (-1)
  target := Ioi 0
  map_source' t ht := by
    change -1 < t at ht
    change 0 < 4 / (1 + t)
    exact div_pos (by norm_num) (by linarith)
  map_target' r hr := by
    change 0 < r at hr
    change -1 < 4 / r - 1
    have h : 0 < (4 : ℝ) / r := div_pos (by norm_num) hr
    linarith
  left_inv' t ht := by
    change -1 < t at ht
    have hn : 1 + t ≠ 0 := by linarith [ht]
    change 4 / (4 / (1 + t)) - 1 = t
    field_simp [hn]
    ring
  right_inv' r hr := by
    change 0 < r at hr
    have hn : r ≠ 0 := ne_of_gt hr
    change 4 / (1 + (4 / r - 1)) = r
    field_simp [hn]
    ring
  open_source := isOpen_Ioi
  open_target := isOpen_Ioi
  contMDiffOn_toFun := ((contDiffOn_const.div (contDiffOn_const.add contDiffOn_id)
    (by intro t ht; change -1 < t at ht; change 1 + t ≠ 0; linarith)) :
      ContDiffOn ℝ ∞ (fun t : ℝ => 4 / (1 + t)) (Ioi (-1))).contMDiffOn
  contMDiffOn_invFun := ((contDiffOn_const.div contDiffOn_id
    (by intro r hr; exact ne_of_gt (show 0 < r from hr))).sub contDiffOn_const :
      ContDiffOn ℝ ∞ (fun r : ℝ => 4 / r - 1) (Ioi 0)).contMDiffOn

def cycleInnerRadius : ℝ ≃ₘ[ℝ] ℝ where
  toFun t := 1 + t
  invFun r := r - 1
  left_inv t := by dsimp; ring
  right_inv r := by dsimp; ring
  contMDiff_toFun := contMDiff_const.add contMDiff_id
  contMDiff_invFun := contMDiff_id.sub contMDiff_const

def cycleNeckRadiusPD (b e : Bool) :
    PartialDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ :=
  if Bool.xor b e then cycleOuterRadius else cycleInnerRadius.toPartialDiffeomorph

def cycleNeckDirection (b : Bool) : PartialDiffeomorph (𝓡 2) (𝓡 2) GraphManifold.Decomposition.E2 GraphManifold.Decomposition.S2 ∞ :=
  (Handle.stereoChart northPole).symm.trans
    (if b then sphereAntipodalDiffeomorph.toPartialDiffeomorph else
      (Diffeomorph.refl (𝓡 2) GraphManifold.Decomposition.S2 ∞).toPartialDiffeomorph)

def cycleNeckFull (b e : Bool) : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
    (GraphManifold.Decomposition.E2 × ℝ) (Geometrization.carrier standardThreeSphereLift.{0}).Carrier ∞ :=
  ((DifferentialGeometry.Topology.PartialDiffeomorph.prod (cycleNeckDirection b)
    (cycleNeckRadiusPD b e)).trans (spherePolarChart (n := 2) southPole)).trans
      (cycleBallAmbient false)

private theorem cycleNeckFull_mem (b e : Bool) {p : GraphManifold.Decomposition.E2 × ℝ}
    (hp : p ∈ neckDomain (1 / 16)) : p ∈ (cycleNeckFull b e).source := by
  have ht : -1 < p.2 := by have h := (abs_lt.mp hp.2).1; linarith
  have ha : p.1 ∈ (cycleNeckDirection b).source := by
    have h : p.1 ∈ (Handle.stereoChart northPole).target := by
      rw [Handle.stereoChart_target]
      exact mem_univ _
    cases b <;> exact ⟨h, trivial⟩
  have hr : p.2 ∈ (cycleNeckRadiusPD b e).source ∧ 0 < cycleNeckRadiusPD b e p.2 := by
    cases b <;> cases e
    · change True ∧ 0 < 1 + p.2
      exact ⟨trivial, by linarith⟩
    · change -1 < p.2 ∧ 0 < 4 / (1 + p.2)
      exact ⟨ht, div_pos (by norm_num) (by linarith)⟩
    · change -1 < p.2 ∧ 0 < 4 / (1 + p.2)
      exact ⟨ht, div_pos (by norm_num) (by linarith)⟩
    · change True ∧ 0 < 1 + p.2
      exact ⟨trivial, by linarith⟩
  change ((p.1 ∈ (cycleNeckDirection b).source ∧
    p.2 ∈ (cycleNeckRadiusPD b e).source) ∧ 0 < cycleNeckRadiusPD b e p.2) ∧ _
  refine ⟨⟨⟨ha, hr.1⟩, hr.2⟩, ?_⟩
  change spherePolarChart (n := 2) southPole
    (cycleNeckDirection b p.1, cycleNeckRadiusPD b e p.2) ∈ (cycleBallAmbient false).source
  rw [cycleBallAmbient_source]
  exact mem_univ _

def cycleNeck (b e : Bool) : PartialDiffeomorph 𝓘(ℝ, GraphManifold.Decomposition.E2 × ℝ) (𝓡 3)
    (GraphManifold.Decomposition.E2 × ℝ) (Geometrization.carrier standardThreeSphereLift.{0}).Carrier ∞ := by
  have D := restrictNeck (cycleNeckFull b e) (neckDomain (1 / 16)) (isOpen_neckDomain _)
  exact
    { toPartialEquiv := D.toPartialEquiv
      open_source := D.open_source
      open_target := D.open_target
      contMDiffOn_toFun := by
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        exact D.contMDiffOn_toFun
      contMDiffOn_invFun := by
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        exact D.contMDiffOn_invFun }

theorem cycleNeck_source (b e : Bool) : (cycleNeck b e).source = neckDomain (1 / 16) := by
  exact restrictNeck_source_of_subset (cycleNeckFull b e) (isOpen_neckDomain (1 / 16))
    (fun p hp => cycleNeckFull_mem b e hp)

private theorem cycleNeck_apply (b e : Bool) (p : GraphManifold.Decomposition.E2 × ℝ) :
    cycleNeck b e p = cycleBallAmbient false
      (cycleNeckRadiusPD b e p.2 • (cycleNeckDirection b p.1 : GraphManifold.Decomposition.E3)) := rfl

private theorem cycleNeckDirection_apply (b : Bool) (x : GraphManifold.Decomposition.E2) :
    cycleNeckDirection b x = if b then -(Handle.stereoChart northPole).symm x else
      (Handle.stereoChart northPole).symm x := by
  cases b <;> rfl

private theorem cycleNeckDirection_negative {x : GraphManifold.Decomposition.E2} (hx : ‖x‖ < 9 / 8) :
    ⟪((Handle.stereoChart northPole).symm x : GraphManifold.Decomposition.E3), (northPole : GraphManifold.Decomposition.E3)⟫_ℝ < 0 := by
  rw [Handle.inner_stereoChart_symm]
  apply div_neg_of_neg_of_pos
  · nlinarith [norm_nonneg x]
  · positivity

private theorem cycleNeckRadius_positive (b e : Bool) {p : GraphManifold.Decomposition.E2 × ℝ}
    (hp : p ∈ neckDomain (1 / 16)) : 0 < cycleNeckRadiusPD b e p.2 := by
  have hl := (abs_lt.mp hp.2).1
  cases b <;> cases e
  · change 0 < 1 + p.2
    linarith
  · change 0 < 4 / (1 + p.2)
    exact div_pos (by norm_num) (by linarith)
  · change 0 < 4 / (1 + p.2)
    exact div_pos (by norm_num) (by linarith)
  · change 0 < 1 + p.2
    linarith

private theorem cycleNeckRadius_band (b e : Bool) {p : GraphManifold.Decomposition.E2 × ℝ}
    (hp : p ∈ neckDomain (1 / 16)) :
    if Bool.xor b e then 3 < cycleNeckRadiusPD b e p.2 else
      cycleNeckRadiusPD b e p.2 < 2 := by
  have hl := (abs_lt.mp hp.2).1
  have hu := (abs_lt.mp hp.2).2
  cases b <;> cases e
  · change 1 + p.2 < 2
    linarith
  · change 3 < 4 / (1 + p.2)
    rw [lt_div_iff₀ (by linarith : 0 < 1 + p.2)]
    linarith
  · change 3 < 4 / (1 + p.2)
    rw [lt_div_iff₀ (by linarith : 0 < 1 + p.2)]
    linarith
  · change 1 + p.2 < 2
    linarith

theorem cycleNeck_disjoint {b e b' e' : Bool} (h : (b, e) ≠ (b', e')) :
    Disjoint (cycleNeck b e).target (cycleNeck b' e').target := by
  rw [Set.disjoint_left]
  intro z hz hz'
  let p := (cycleNeck b e).symm z
  let q := (cycleNeck b' e').symm z
  have hp : p ∈ neckDomain (1 / 16) := by
    rw [← cycleNeck_source b e]
    exact (cycleNeck b e).map_target hz
  have hq : q ∈ neckDomain (1 / 16) := by
    rw [← cycleNeck_source b' e']
    exact (cycleNeck b' e').map_target hz'
  have hm : cycleNeck b e p = cycleNeck b' e' q :=
    ((cycleNeck b e).right_inv hz).trans ((cycleNeck b' e').right_inv hz').symm
  rw [cycleNeck_apply, cycleNeck_apply] at hm
  have hc := (cycleBallAmbient false).injOn
    (by rw [cycleBallAmbient_source]; exact mem_univ _)
    (by rw [cycleBallAmbient_source]; exact mem_univ _) hm
  have hrp := cycleNeckRadius_positive b e hp
  have hrq := cycleNeckRadius_positive b' e' hq
  by_cases hbb : b = b'
  · subst b'
    have hn := congrArg norm hc
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrp,
      norm_eq_of_mem_sphere, mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos hrq,
      norm_eq_of_mem_sphere, mul_one] at hn
    have hb := cycleNeckRadius_band b e hp
    have hb' := cycleNeckRadius_band b e' hq
    cases b <;> cases e <;> cases e'
    all_goals first
      | exact (h rfl).elim
      | simp [Bool.xor] at hb hb'; linarith
  · have hd := congrArg (sphereDirection southPole) hc
    rw [sphereDirection_pos_smul southPole (cycleNeckDirection b p.1) hrp,
      sphereDirection_pos_smul southPole (cycleNeckDirection b' q.1) hrq] at hd
    rw [cycleNeckDirection_apply, cycleNeckDirection_apply] at hd
    have hi := congrArg (fun θ : GraphManifold.Decomposition.S2 => ⟪(θ : GraphManifold.Decomposition.E3), (northPole : GraphManifold.Decomposition.E3)⟫_ℝ) hd
    have hp' := cycleNeckDirection_negative (show ‖p.1‖ < 9 / 8 by linarith [hp.1])
    have hq' := cycleNeckDirection_negative (show ‖q.1‖ < 9 / 8 by linarith [hq.1])
    cases b <;> cases b'
    · exact (hbb rfl).elim
    · change ⟪((Handle.stereoChart northPole).symm p.1 : GraphManifold.Decomposition.E3), (northPole : GraphManifold.Decomposition.E3)⟫_ℝ =
        ⟪-((Handle.stereoChart northPole).symm q.1 : GraphManifold.Decomposition.E3), (northPole : GraphManifold.Decomposition.E3)⟫_ℝ at hi
      rw [inner_neg_left] at hi
      linarith
    · change ⟪-((Handle.stereoChart northPole).symm p.1 : GraphManifold.Decomposition.E3), (northPole : GraphManifold.Decomposition.E3)⟫_ℝ =
        ⟪((Handle.stereoChart northPole).symm q.1 : GraphManifold.Decomposition.E3), (northPole : GraphManifold.Decomposition.E3)⟫_ℝ at hi
      rw [inner_neg_left] at hi
      linarith
    · exact (hbb rfl).elim

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
end
end

section

noncomputable section

open Set Function Metric Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := sphere (0 : E3) 1

def cycleRimChart (b e : Bool) :
    PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 3)
      (Circle × (ℝ × ℝ)) (Geometrization.carrier standardThreeSphereLift.{0}).Carrier ∞ :=
  standardCycleRim.trans (cycleNeck b e)

private theorem cycleRimChart_neck_mem (b e : Bool) {p : Circle × (ℝ × ℝ)}
    (hp : p ∈ standardCycleRim.source) : standardCycleRim p ∈ (cycleNeck b e).source := by
  rw [cycleNeck_source]
  have ht := standardCycleRim.map_source hp
  change ‖(standardCycleRim p).1‖ < 1 + 2 * (1 / 16) ∧
    |(standardCycleRim p).2| < 2 * (1 / 16)
  change 7 / 8 < ‖(standardCycleRim p).1‖ ∧ ‖(standardCycleRim p).1‖ < 9 / 8 ∧
    |(standardCycleRim p).2| < 1 / 8 at ht
  constructor <;> linarith [ht.2.1, ht.2.2]

theorem cycleRimChart_source (b e : Bool) :
    (cycleRimChart b e).source = univ ×ˢ rimBox 2 := by
  ext p
  change (p ∈ standardCycleRim.source ∧ standardCycleRim p ∈ (cycleNeck b e).source) ↔ _
  constructor
  · exact fun hp => hp.1
  · exact fun hp => ⟨hp, cycleRimChart_neck_mem b e hp⟩

theorem cycleRimChart_disjoint {b e b' e' : Bool} (h : (b, e) ≠ (b', e')) :
    Disjoint (cycleRimChart b e).target (cycleRimChart b' e').target :=
  (cycleNeck_disjoint h).mono
    (fun z hz => show z ∈ (cycleNeck b e).target from hz.1)
    (fun z hz => show z ∈ (cycleNeck b' e').target from hz.1)

private theorem cycleRimChart_apply (b e : Bool) (p : Circle × (ℝ × ℝ)) :
    cycleRimChart b e p = cycleBallAmbient false
      ((if Bool.xor b e then 4 / (1 + (1 / 16 : ℝ) * p.2.2) else
          1 + (1 / 16 : ℝ) * p.2.2) •
        ((if b then -(Handle.stereoChart northPole).symm
            ((1 + (1 / 16 : ℝ) * p.2.1) • planeOfCircle p.1) else
          (Handle.stereoChart northPole).symm
            ((1 + (1 / 16 : ℝ) * p.2.1) • planeOfCircle p.1)) : E3)) := by
  cases b <;> cases e <;> rfl

theorem cycleRimChart_ball {b e : Bool} {p : Circle × (ℝ × ℝ)}
    (hp : p ∈ (cycleRimChart b e).source) :
    cycleRimChart b e p ∈ range (cycleBallPiece (Bool.xor b e)).map ↔ p.2.2 ≤ 0 := by
  have hy : |p.2.2| < 2 := by
    rw [cycleRimChart_source] at hp
    exact hp.2.2
  have hden : 0 < 1 + (1 / 16 : ℝ) * p.2.2 := by
    have hl := (abs_lt.mp hy).1
    linarith
  have hun : ∀ θ : S2, ‖(θ : E3)‖ = 1 := by
    intro θ
    exact mem_sphere_zero_iff_norm.mp θ.property
  rw [cycleRimChart_apply]
  cases b <;> cases e <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.false_eq_true, Bool.not_false,
      Bool.not_true, ↓reduceIte]
  · change _ ∈ range (cycleBallPiece false).map ↔ p.2.2 ≤ 0
    rw [cycleBall_false_mem, norm_smul, hun, mul_one, Real.norm_of_nonneg hden.le]
    constructor <;> intro h <;> linarith
  · change _ ∈ range (cycleBallPiece true).map ↔ p.2.2 ≤ 0
    rw [cycleBall_true_mem, norm_smul, hun, mul_one,
      Real.norm_of_nonneg (div_pos (by norm_num) hden).le]
    rw [le_div_iff₀ hden]
    constructor <;> intro h <;> linarith
  · change _ ∈ range (cycleBallPiece true).map ↔ p.2.2 ≤ 0
    rw [cycleBall_true_mem, norm_smul, norm_neg, hun, mul_one,
      Real.norm_of_nonneg (div_pos (by norm_num) hden).le]
    rw [le_div_iff₀ hden]
    constructor <;> intro h <;> linarith
  · change _ ∈ range (cycleBallPiece false).map ↔ p.2.2 ≤ 0
    rw [cycleBall_false_mem, norm_smul, norm_neg, hun, mul_one, Real.norm_of_nonneg hden.le]
    constructor <;> intro h <;> linarith

private theorem cycleRimChart_eq_handle {b e : Bool} {p : Circle × (ℝ × ℝ)}
    (hp : p ∈ (cycleRimChart b e).source) :
    cycleRimChart b e p = cycleHandleChart b
      ((standardCycleRim p).1, endCoord e (standardCycleRim p).2) := by
  have hy : |p.2.2| < 2 := by rw [cycleRimChart_source] at hp; exact hp.2.2
  have hl := (abs_lt.mp hy).1
  have hu := (abs_lt.mp hy).2
  rw [cycleRimChart_apply, cycleHandleChart_apply]
  cases b <;> cases e
  · change cycleBallAmbient false ((1 + (1 / 16 : ℝ) * p.2.2) •
      ((Handle.stereoChart northPole).symm (standardCycleRim p).1 : E3)) =
        cycleBallAmbient false (cycleHandleRadius ((1 / 16 : ℝ) * p.2.2) •
          ((Handle.stereoChart northPole).symm (standardCycleRim p).1 : E3))
    rw [cycleHandleRadius_inner (by linarith)]
  · change cycleBallAmbient false ((4 / (1 + (1 / 16 : ℝ) * p.2.2)) •
      ((Handle.stereoChart northPole).symm (standardCycleRim p).1 : E3)) =
        cycleBallAmbient false (cycleHandleRadius (1 - (1 / 16 : ℝ) * p.2.2) •
          ((Handle.stereoChart northPole).symm (standardCycleRim p).1 : E3))
    rw [cycleHandleRadius_outer (by linarith)]
    congr 2
    congr 1
    ring
  · change cycleBallAmbient false ((4 / (1 + (1 / 16 : ℝ) * p.2.2)) •
      (-((Handle.stereoChart northPole).symm (standardCycleRim p).1 : E3))) =
        cycleBallAmbient false (cycleHandleRadius (1 - (1 / 16 : ℝ) * p.2.2) •
          (-((Handle.stereoChart northPole).symm (standardCycleRim p).1 : E3)))
    rw [cycleHandleRadius_outer (by linarith)]
    congr 2
    congr 1
    ring
  · change cycleBallAmbient false ((1 + (1 / 16 : ℝ) * p.2.2) •
      (-((Handle.stereoChart northPole).symm (standardCycleRim p).1 : E3))) =
        cycleBallAmbient false (cycleHandleRadius (1 -
          (1 - (1 / 16 : ℝ) * p.2.2)) •
            (-((Handle.stereoChart northPole).symm (standardCycleRim p).1 : E3)))
    have he : 1 - (1 - (1 / 16 : ℝ) * p.2.2) = (1 / 16 : ℝ) * p.2.2 := by ring
    rw [he, cycleHandleRadius_inner (by linarith)]

private theorem cycleRimHandle_source {b e : Bool} {p : Circle × (ℝ × ℝ)}
    (hp : p ∈ (cycleRimChart b e).source) :
    ((standardCycleRim p).1, endCoord e (standardCycleRim p).2) ∈
      (cycleHandleChart b).source := by
  rw [cycleHandleChart_source]
  have hy : |p.2.2| < 2 := by rw [cycleRimChart_source] at hp; exact hp.2.2
  have hl := (abs_lt.mp hy).1
  have hu := (abs_lt.mp hy).2
  cases e
  · change True ∧ -1 / 2 < (1 / 16 : ℝ) * p.2.2 ∧
      (1 / 16 : ℝ) * p.2.2 < 3 / 2
    exact ⟨trivial, by constructor <;> linarith⟩
  · change True ∧ -1 / 2 < 1 - (1 / 16 : ℝ) * p.2.2 ∧
      1 - (1 / 16 : ℝ) * p.2.2 < 3 / 2
    exact ⟨trivial, by constructor <;> linarith⟩

private theorem cycleRimPlane_norm {p : Circle × (ℝ × ℝ)}
    (hp : p ∈ standardCycleRim.source) :
    ‖(standardCycleRim p).1‖ = 1 + (1 / 16 : ℝ) * p.2.1 := by
  change ‖(1 + (1 / 16 : ℝ) * p.2.1) • planeOfCircle p.1‖ = _
  have hl := (abs_lt.mp hp.2.1).1
  rw [norm_smul, Real.norm_of_nonneg (by linarith), planeOfCircle,
    LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one]

theorem cycleRimChart_handle {b e : Bool} {p : Circle × (ℝ × ℝ)}
    (hp : p ∈ (cycleRimChart b e).source) :
    cycleRimChart b e p ∈ range (cycleS3Handle b).map ↔
      0 ≤ p.2.2 ∧ p.2.1 ≤ 0 := by
  have hpr : p ∈ standardCycleRim.source := by
    rw [cycleRimChart_source] at hp
    exact hp
  have ha := cycleRimPlane_norm hpr
  have hy := (abs_lt.mp hpr.2.2)
  constructor
  · rintro ⟨x, hx⟩
    change cycleHandleChart b (x.1.val, x.2.val) = cycleRimChart b e p at hx
    rw [cycleRimChart_eq_handle hp] at hx
    have he := (cycleHandleChart b).injOn
      (by rw [cycleHandleChart_source]; exact ⟨trivial, by
        constructor <;> linarith [x.2.property.1, x.2.property.2]⟩)
      (cycleRimHandle_source hp) hx
    have hx0 := congrArg Prod.fst he
    have ht0 := congrArg Prod.snd he
    have ha1 : ‖(standardCycleRim p).1‖ ≤ 1 := by
      rw [← hx0]
      exact x.1.property
    constructor
    · cases e
      · change x.2.val = (1 / 16 : ℝ) * p.2.2 at ht0
        linarith [x.2.property.1]
      · change x.2.val = 1 - (1 / 16 : ℝ) * p.2.2 at ht0
        linarith [x.2.property.2]
    · linarith [ha1, ha]
  · intro hh
    let x : ClosedCell 2 := ⟨(standardCycleRim p).1, by rw [ha]; linarith [hh.2]⟩
    have ht : endCoord e (standardCycleRim p).2 ∈ Icc (0 : ℝ) 1 := by
      cases e
      · change 0 ≤ (1 / 16 : ℝ) * p.2.2 ∧ (1 / 16 : ℝ) * p.2.2 ≤ 1
        constructor <;> linarith [hh.1, hy.1, hy.2]
      · change 0 ≤ 1 - (1 / 16 : ℝ) * p.2.2 ∧ 1 - (1 / 16 : ℝ) * p.2.2 ≤ 1
        constructor <;> linarith [hh.1, hy.1, hy.2]
    exact ⟨(x, ⟨endCoord e (standardCycleRim p).2, ht⟩),
      (cycleRimChart_eq_handle hp).symm⟩

theorem cycleRimChart_label (b e : Bool) :
    cycleRimChart b e '' {p | p.2 = (0, 0)} =
      (fun x : ClosedCell 2 => (cycleS3Handle b).map (x, iccEnd e)) '' diskRim := by
  have hplane : ∀ θ : Circle, ‖planeOfCircle θ‖ = 1 := by
    intro θ
    rw [planeOfCircle, LinearIsometryEquiv.norm_map, Circle.norm_coe]
  have heq : ∀ θ : Circle, cycleRimChart b e (θ, (0, 0)) =
      (cycleS3Handle b).map (⟨planeOfCircle θ, (hplane θ).le⟩, iccEnd e) := by
    intro θ
    have hp : (θ, ((0 : ℝ), (0 : ℝ))) ∈ (cycleRimChart b e).source := by
      rw [cycleRimChart_source]
      exact ⟨trivial, by constructor <;> norm_num⟩
    rw [cycleRimChart_eq_handle hp]
    change cycleHandleChart b
      ((standardCycleRim (θ, (0, 0))).1, endCoord e (standardCycleRim (θ, (0, 0))).2) =
        cycleHandleChart b (planeOfCircle θ, (iccEnd e).val)
    congr 1
    cases e <;> simp [standardCycleRim, neckRim, endCoord, iccEnd]
  ext z
  constructor
  · rintro ⟨⟨θ, v⟩, hv, rfl⟩
    change v = (0, 0) at hv
    subst v
    refine ⟨⟨planeOfCircle θ, (hplane θ).le⟩, ?_, (heq θ).symm⟩
    change (⟨planeOfCircle θ, (hplane θ).le⟩ : ClosedCell 2) ∈
      (𝓡∂ 2).boundary (ClosedCell 2)
    rw [closedCell_boundary_eq_sphere 1]
    exact hplane θ
  · rintro ⟨x, hx, rfl⟩
    have hnx : ‖x.val‖ = 1 := by
      change x ∈ (𝓡∂ 2).boundary (ClosedCell 2) at hx
      rw [closedCell_boundary_eq_sphere 1] at hx
      exact hx
    let w : ℂ := Complex.orthonormalBasisOneI.repr.symm x.val
    have hnw : ‖w‖ = 1 := by
      change ‖Complex.orthonormalBasisOneI.repr.symm x.val‖ = 1
      rw [LinearIsometryEquiv.norm_map, hnx]
    let θ : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hnw⟩
    have hθ : planeOfCircle θ = x.val := by
      change Complex.orthonormalBasisOneI.repr
        (Complex.orthonormalBasisOneI.repr.symm x.val) = x.val
      exact LinearIsometryEquiv.apply_symm_apply _ _
    refine ⟨(θ, (0, 0)), rfl, ?_⟩
    rw [heq]
    congr 2
    exact Subtype.ext hθ

private theorem cycleRimChart_other_handle {b e : Bool} {p : Circle × (ℝ × ℝ)}
    (hp : p ∈ (cycleRimChart b e).source) :
    cycleRimChart b e p ∉ range (cycleS3Handle (!b)).map := by
  have hpr : p ∈ standardCycleRim.source := by
    rw [cycleRimChart_source] at hp
    exact hp
  have hn := standardCycleRim.map_source hpr
  change 7 / 8 < ‖(standardCycleRim p).1‖ ∧
    ‖(standardCycleRim p).1‖ < 9 / 8 ∧ |(standardCycleRim p).2| < 1 / 8 at hn
  have hs : ∀ a : E2, ‖a‖ < 2 →
      ⟪((Handle.stereoChart northPole).symm a : E3), (northPole : E3)⟫_ℝ < 0 := by
    intro a ha
    rw [Handle.inner_stereoChart_symm]
    apply div_neg_of_neg_of_pos
    · nlinarith [norm_nonneg a]
    · positivity
  have hs0 := hs (standardCycleRim p).1 (by linarith [hn.2.1])
  change ⟪((Handle.stereoChart northPole).symm
    ((1 + (1 / 16 : ℝ) * p.2.1) • planeOfCircle p.1) : E3),
      (northPole : E3)⟫_ℝ < 0 at hs0
  have hy := abs_lt.mp hpr.2.2
  have hr : 0 < 1 + (1 / 16 : ℝ) * p.2.2 := by linarith [hy.1]
  rintro ⟨q, hq⟩
  have hqs := hs q.1.val (by linarith [q.1.property])
  have ht : (if !b then 1 - q.2.val else q.2.val) ∈ Icc (0 : ℝ) 1 := by
    cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · constructor <;> linarith [q.2.property.1, q.2.property.2]
    · exact q.2.property
  have hrad : 0 < cycleHandleRadius (if !b then 1 - q.2.val else q.2.val) := by
    have hh := cycleHandleRadius_strictMono.monotoneOn
      (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num) ht ht.1
    rw [cycleHandleRadius_inner (by norm_num)] at hh
    linarith
  change cycleHandleChart (!b) (q.1.val, q.2.val) = cycleRimChart b e p at hq
  rw [cycleHandleChart_apply, cycleRimChart_apply] at hq
  have he := (cycleBallAmbient false).injOn
    (by rw [cycleBallAmbient_source]; exact mem_univ _)
    (by rw [cycleBallAmbient_source]; exact mem_univ _) hq
  have hinner := congrArg (fun v : E3 => ⟪v, (northPole : E3)⟫_ℝ) he
  cases b <;> cases e <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_xor, Bool.true_xor,
      Bool.false_eq_true, ↓reduceIte] at hinner hrad
  · change ⟪cycleHandleRadius (1 - q.2.val) •
      (-((Handle.stereoChart northPole).symm q.1.val : E3)), (northPole : E3)⟫_ℝ =
        ⟪(1 + (1 / 16 : ℝ) * p.2.2) •
          ((Handle.stereoChart northPole).symm
            ((1 + (1 / 16 : ℝ) * p.2.1) • planeOfCircle p.1) : E3),
          (northPole : E3)⟫_ℝ at hinner
    simp only [inner_smul_left, inner_neg_left, starRingEnd_apply, star_trivial] at hinner
    nlinarith
  · change ⟪cycleHandleRadius (1 - q.2.val) •
      (-((Handle.stereoChart northPole).symm q.1.val : E3)), (northPole : E3)⟫_ℝ =
        ⟪(4 / (1 + (1 / 16 : ℝ) * p.2.2)) •
          ((Handle.stereoChart northPole).symm
            ((1 + (1 / 16 : ℝ) * p.2.1) • planeOfCircle p.1) : E3),
          (northPole : E3)⟫_ℝ at hinner
    simp only [inner_smul_left, inner_neg_left, starRingEnd_apply, star_trivial] at hinner
    have hdiv : 0 < 4 / (1 + (1 / 16 : ℝ) * p.2.2) := div_pos (by norm_num) hr
    nlinarith
  · change ⟪cycleHandleRadius q.2.val •
      ((Handle.stereoChart northPole).symm q.1.val : E3), (northPole : E3)⟫_ℝ =
        ⟪(4 / (1 + (1 / 16 : ℝ) * p.2.2)) •
          (-((Handle.stereoChart northPole).symm
            ((1 + (1 / 16 : ℝ) * p.2.1) • planeOfCircle p.1) : E3)),
          (northPole : E3)⟫_ℝ at hinner
    simp only [inner_smul_left, inner_neg_left, starRingEnd_apply, star_trivial] at hinner
    have hdiv : 0 < 4 / (1 + (1 / 16 : ℝ) * p.2.2) := div_pos (by norm_num) hr
    nlinarith
  · change ⟪cycleHandleRadius q.2.val •
      ((Handle.stereoChart northPole).symm q.1.val : E3), (northPole : E3)⟫_ℝ =
        ⟪(1 + (1 / 16 : ℝ) * p.2.2) •
          (-((Handle.stereoChart northPole).symm
            ((1 + (1 / 16 : ℝ) * p.2.1) • planeOfCircle p.1) : E3)),
          (northPole : E3)⟫_ℝ at hinner
    simp only [inner_smul_left, inner_neg_left, starRingEnd_apply, star_trivial] at hinner
    nlinarith

private theorem cycleRimChart_other_ball {b e : Bool} {p : Circle × (ℝ × ℝ)}
    (hp : p ∈ (cycleRimChart b e).source) :
    cycleRimChart b e p ∉ range (cycleBallPiece (!(Bool.xor b e))).map := by
  have hy : |p.2.2| < 2 := by rw [cycleRimChart_source] at hp; exact hp.2.2
  have hl := (abs_lt.mp hy).1
  have hu := (abs_lt.mp hy).2
  have hr : 0 < 1 + (1 / 16 : ℝ) * p.2.2 := by linarith
  have hun : ∀ θ : S2, ‖(θ : E3)‖ = 1 := by
    intro θ
    exact mem_sphere_zero_iff_norm.mp θ.property
  rw [cycleRimChart_apply]
  cases b <;> cases e <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · change _ ∉ range (cycleBallPiece true).map
    rw [cycleBall_true_mem, norm_smul, hun, mul_one, Real.norm_of_nonneg hr.le]
    linarith
  · change _ ∉ range (cycleBallPiece false).map
    rw [cycleBall_false_mem, norm_smul, hun, mul_one,
      Real.norm_of_nonneg (div_pos (by norm_num) hr).le]
    intro h
    have hh := (div_le_iff₀ hr).mp h
    linarith
  · change _ ∉ range (cycleBallPiece false).map
    rw [cycleBall_false_mem, norm_smul, norm_neg, hun, mul_one,
      Real.norm_of_nonneg (div_pos (by norm_num) hr).le]
    intro h
    have hh := (div_le_iff₀ hr).mp h
    linarith
  · change _ ∉ range (cycleBallPiece true).map
    rw [cycleBall_true_mem, norm_smul, norm_neg, hun, mul_one, Real.norm_of_nonneg hr.le]
    linarith

theorem cycleRimChart_quadrant {b e : Bool} {p : Circle × (ℝ × ℝ)}
    (hp : p ∈ (cycleRimChart b e).source) (hx : 0 < p.2.1) (hy : 0 < p.2.2) :
    cycleRimChart b e p ∉
      (⋃ v : Bool, range (cycleBallPiece v).map) ∪
        ⋃ a : Bool, range (cycleS3Handle a).map := by
  rintro (hball | hhandle)
  · obtain ⟨v, hv⟩ := mem_iUnion.mp hball
    by_cases h : v = Bool.xor b e
    · subst v
      have hh := (cycleRimChart_ball hp).mp hv
      linarith
    · have he : v = !(Bool.xor b e) := by
        cases v <;> cases b <;> cases e <;> simp_all
      subst v
      exact cycleRimChart_other_ball hp hv
  · obtain ⟨a, ha⟩ := mem_iUnion.mp hhandle
    by_cases h : a = b
    · subst a
      have hh := (cycleRimChart_handle hp).mp ha
      linarith [hh.2]
    · have he : a = !b := by cases a <;> cases b <;> simp_all
      subst a
      exact cycleRimChart_other_handle hp ha

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
end
end

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem cycleRimChart_false_false_apply (p : Circle × (ℝ × ℝ)) :
    cycleRimChart false false p = cycleBallAmbient false ((1 + (1 / 16 : ℝ) * p.2.2) •
      ((Handle.stereoChart northPole).symm ((1 + (1 / 16 : ℝ) * p.2.1) • planeOfCircle p.1) :
        E3)) := by
  rfl

private theorem cycleRimChart_false_false_eq_handle (θ : Circle) (x : ℝ) :
    cycleRimChart false false (θ, (x, 0)) =
      cycleHandleChart false ((1 + (1 / 16 : ℝ) * x) • planeOfCircle θ, 0) := by
  rw [cycleRimChart_false_false_apply, cycleHandleChart_eq]
  simp only [mul_zero, add_zero, one_smul, Bool.false_eq_true, ↓reduceIte]
  rw [cycleHandleRadius_inner (by norm_num), add_zero, one_smul]

private theorem edgeHeightR_cycleRimChart (θ : Circle) {x : ℝ} (hx : |x| < 2) :
    edgeHeightR (cycleRimChart false false (θ, (x, 0))) = (1 + (1 / 16 : ℝ) * x) ^ 2 := by
  have hpos : 0 < 1 + (1 / 16 : ℝ) * x := by
    have hx' := (abs_lt.1 hx).1
    linarith only [hx']
  have hbox : ((1 + (1 / 16 : ℝ) * x) • planeOfCircle θ, (0 : ℝ)) ∈ edgeBox := by
    refine ⟨?_, by norm_num, by norm_num⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul_planeOfCircle hpos]
    have hx' := (abs_lt.1 hx).2
    linarith only [hx']
  rw [cycleRimChart_false_false_eq_handle, edgeHeightR_chart hbox,
    norm_smul_planeOfCircle hpos]

private theorem not_linear_height_cycleRimChart (lam : ℝ) :
    ¬ ∀ p ∈ (cycleRimChart false false).source,
      ∃ hx : cycleRimChart false false p ∈ sphereEdgeBundle.source,
        sphereEdgeBundle.height ⟨cycleRimChart false false p, hx⟩ - sphereEdgeBundle.level =
          lam * p.2.1 := by
  intro h
  have hmem : ∀ x : ℝ, |x| < 2 →
      ((1 : Circle), (x, (0 : ℝ))) ∈ (cycleRimChart false false).source := fun x hx => by
      rw [cycleRimChart_source]
      exact ⟨mem_univ _, hx, by norm_num⟩
  have hval : ∀ x : ℝ, |x| < 2 → (1 + (1 / 16 : ℝ) * x) ^ 2 - 1 = lam * x := by
    intro x hx
    obtain ⟨hx', heq⟩ := h _ (hmem x hx)
    change edgeHeightR (cycleRimChart false false ((1 : Circle), (x, (0 : ℝ)))) - 1 = lam * x at heq
    rw [edgeHeightR_cycleRimChart 1 hx] at heq
    exact heq
  have h1 := hval 1 (by norm_num)
  have h2 := hval (-1) (by norm_num)
  have hsum := congrArg₂ (fun a b : ℝ => a + b) h1 h2
  norm_num at hsum

def sphereSouthHandle : Fin sphereEdgeLayer.handleCount :=
  (0 : Fin 2)

theorem isEmpty_labelled_cycleRimChart {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori sphereW n}
    (Pr : Prepared sphereW E) (hP : Pr.rows.edge = sphereEdgeBundle)
    {circ : CircleRegion sphereW} (K : RimChartLayer sphereW sphereEdgeLayer circ)
    (hK : K.rimChart sphereSouthHandle false = cycleRimChart false false) :
    IsEmpty (LabelledCornerCompatibility Pr sphereEdgeLayer circ K) := by
  refine ⟨fun L => ?_⟩
  have key := L.height_eq sphereSouthHandle false
  rw [hK, hP] at key
  exact not_linear_height_cycleRimChart _ key

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
