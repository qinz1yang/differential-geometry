module

public import Mathlib.Analysis.Complex.Convex
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Collision.BlockedThickening

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Geometry

def slabSec (τj : ℂ → ℝ) (b : Bool) (p : ℂ × ℝ) : ℂ × ℝ :=
  (p.1, p.2 + Topology.boolSign b * τj p.1)

theorem continuous_slabSec {τj : ℂ → ℝ} (hτ : Continuous τj) (b : Bool) :
    Continuous (slabSec τj b) :=
  continuous_fst.prodMk (continuous_snd.add (continuous_const.mul (hτ.comp continuous_fst)))

theorem bsgn_true : Topology.boolSign true = 1 := rfl

theorem bsgn_false : Topology.boolSign false = -1 := rfl

section Model

variable {ι : Type*} {g τ : ι → ℂ → ℝ} {W : Set ℂ} {Nb : Set (ℂ × ℝ)} {R : ℂ × ℝ → ℂ × ℝ}

private theorem sideSection_eq_slabSec_F4C0 (τj : ℂ → ℝ) (b : Bool) :
    DifferentialGeometry.Topology.sideSection τj b = slabSec τj b := by
  funext p
  cases b <;> rfl

theorem twoSided_of_thicknessRule (hM : IsSlabBlockModel g τ W Nb R) (j : ι)
    {V : Set ℂ} (hVW : V ⊆ W) (hV : IsPreconnected V) :
    DifferentialGeometry.Topology.IsTwoSidedFace Nb R (sheetGraph (g j) V)
      (fun b => slabSec (τ j) b '' sheetGraph (g j) V) := by
  simpa [DifferentialGeometry.Topology.IsTwoSidedFace, sheetGraph,
    Set.graphOn, sideSection_eq_slabSec_F4C0] using
    @DifferentialGeometry.Topology.isTwoSidedFace_graph_of_thicknessRule
      ℂ _ ι hM.finite g τ W Nb R hM.W_open
      (fun j => (hM.g_cont j).continuousOn) (fun j => (hM.tau_cont j).continuousOn)
      hM.rule hM.Nb_closed hM.Nb_face hM.R_face hM.R_base j V hVW hV

end Model

theorem crossBlock_twoSided {a κ τ₀ : ℝ} (h : crossRule a κ τ₀) (b : Bool)
    {V : Set ℂ} (hVW : V ⊆ crossFace κ) (hV : IsPreconnected V) :
    DifferentialGeometry.Topology.IsTwoSidedFace (crossNb a τ₀) (crossProj a)
      (sheetGraph (crossSheet a b) V)
      (fun s => slabSec (fun _ => τ₀) s '' sheetGraph (crossSheet a b) V) :=
  twoSided_of_thicknessRule (crossBlock_slabModel h) b hVW hV

def slabProj2 (g τ : Bool → ℂ → ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (q.1, if |q.2 - g false q.1| ≤ τ false q.1 then g false q.1 else g true q.1)

theorem twoSheet_slabModel {g τ : Bool → ℂ → ℝ} {W : Set ℂ} (hW : IsOpen W)
    (hg : ∀ b, Continuous (g b)) (hτ : ∀ b, Continuous (τ b))
    (hrule : thicknessRule g τ W) :
    IsSlabBlockModel g τ W (⋃ b, slab (g b) (τ b)) (slabProj2 g τ) where
  finite := inferInstance
  W_open := hW
  g_cont := hg
  tau_cont := hτ
  rule := hrule
  Nb_closed := isClosed_iUnion_of_finite fun b => isClosed_slab (hg b) (hτ b)
  Nb_face := rfl
  R_face := by
    intro b q hq hqW
    have hq' : |q.2 - g b q.1| ≤ τ b q.1 := hq
    cases b
    · change (q.1, if |q.2 - g false q.1| ≤ τ false q.1 then g false q.1 else g true q.1) =
        (q.1, g false q.1)
      simp [hq']
    · have hn : ¬ |q.2 - g false q.1| ≤ τ false q.1 := by
        intro h0
        have hs := (hrule q.1 hqW).2 false true (by decide)
        have htri : |g false q.1 - g true q.1| ≤
            |q.2 - g true q.1| + |q.2 - g false q.1| := by
          calc |g false q.1 - g true q.1| = |(q.2 - g true q.1) - (q.2 - g false q.1)| := by
                congr 1
                ring
            _ ≤ |q.2 - g true q.1| + |q.2 - g false q.1| := abs_sub _ _
        linarith
      change (q.1, if |q.2 - g false q.1| ≤ τ false q.1 then g false q.1 else g true q.1) =
        (q.1, g true q.1)
      simp [hn]
  R_base := fun _ _ hq => hq

def tangencySheet (b : Bool) (u : ℂ) : ℝ := if b then (u ^ 2).re else 0

theorem tangencySheet_false : tangencySheet false = fun _ => 0 := rfl

theorem tangencySheet_true : tangencySheet true = fun u => (u ^ 2).re := rfl

def tangencyFace (η : ℝ) : Set ℂ := {u | η * ‖u‖ ^ 2 < |(u ^ 2).re|}

theorem tangency_slabModel {η : ℝ} (hη : 0 < η) :
    IsSlabBlockModel tangencySheet (fun _ u => η / 4 * ‖u‖ ^ 2) (tangencyFace η)
      (⋃ b, slab (tangencySheet b) (fun u => η / 4 * ‖u‖ ^ 2))
      (slabProj2 tangencySheet (fun _ u => η / 4 * ‖u‖ ^ 2)) := by
  have hcont : ∀ b, Continuous (tangencySheet b) := by
    intro b
    cases b
    · rw [tangencySheet_false]
      exact continuous_const
    · rw [tangencySheet_true]
      exact Complex.continuous_re.comp (continuous_pow 2)
  refine twoSheet_slabModel (isOpen_lt (continuous_const.mul (continuous_norm.pow 2))
    (Complex.continuous_re.comp (continuous_pow 2)).abs) hcont
    (fun _ => continuous_const.mul (continuous_norm.pow 2)) ?_
  refine thicknessRule_of_powerBound (r := fun u => ‖u‖) (m := 2) (c := η) ?_ ?_
  · intro u hu j k hjk
    have hu' : η * ‖u‖ ^ 2 < |(u ^ 2).re| := hu
    cases j <;> cases k
    · exact absurd rfl hjk
    · change η * ‖u‖ ^ 2 ≤ |0 - (u ^ 2).re|
      rw [zero_sub, abs_neg]
      exact hu'.le
    · change η * ‖u‖ ^ 2 ≤ |(u ^ 2).re - 0|
      rw [sub_zero]
      exact hu'.le
    · exact absurd rfl hjk
  · intro u hu _
    have hu' : η * ‖u‖ ^ 2 < |(u ^ 2).re| := hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu'
    have hn : 0 < ‖u‖ ^ 2 := by positivity
    constructor
    · positivity
    · nlinarith

theorem convex_sector : Convex ℝ {u : ℂ | 2 * |u.im| < u.re} := by
  intro x hx y hy a b ha hb hab
  have hx' : 2 * |x.im| < x.re := hx
  have hy' : 2 * |y.im| < y.re := hy
  change 2 * |(a • x + b • y).im| < (a • x + b • y).re
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have h1 : |a * x.im + b * y.im| ≤ a * |x.im| + b * |y.im| := by
    calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hxa : a * (2 * |x.im|) ≤ a * x.re := mul_le_mul_of_nonneg_left hx'.le ha
  have hyb : b * (2 * |y.im|) ≤ b * y.re := mul_le_mul_of_nonneg_left hy'.le hb
  rcases ha.lt_or_eq with ha' | ha'
  · have := mul_lt_mul_of_pos_left hx' ha'
    linarith
  · have hb' : 0 < b := by linarith
    have := mul_lt_mul_of_pos_left hy' hb'
    linarith

theorem sector_subset_tangencyFace :
    {u : ℂ | 2 * |u.im| < u.re} ⊆ tangencyFace (1 / 2) := by
  intro u hu
  have hu' : 2 * |u.im| < u.re := hu
  have h0 : 0 ≤ |u.im| := abs_nonneg _
  have hsq : u.im ^ 2 = |u.im| ^ 2 := (sq_abs _).symm
  have hre : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by
    rw [pow_two, Complex.mul_re]
    ring
  have hn : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hprod : 0 < (u.re - 2 * |u.im|) * (u.re + 2 * |u.im|) :=
    mul_pos (sub_pos.mpr hu') (by linarith)
  have hpos : 0 < u.re ^ 2 - u.im ^ 2 := by nlinarith
  change 1 / 2 * ‖u‖ ^ 2 < |(u ^ 2).re|
  rw [hre, abs_of_pos hpos, hn]
  nlinarith

theorem tangency_twoSided :
    DifferentialGeometry.Topology.IsTwoSidedFace
      (⋃ b, slab (tangencySheet b) (fun u => 1 / 2 / 4 * ‖u‖ ^ 2))
      (slabProj2 tangencySheet (fun _ u => 1 / 2 / 4 * ‖u‖ ^ 2))
      (sheetGraph (tangencySheet false) {u : ℂ | 2 * |u.im| < u.re})
      (fun s => slabSec (fun u => 1 / 2 / 4 * ‖u‖ ^ 2) s ''
        sheetGraph (tangencySheet false) {u : ℂ | 2 * |u.im| < u.re}) :=
  twoSided_of_thicknessRule (tangency_slabModel (by norm_num)) false
    sector_subset_tangencyFace convex_sector.isPreconnected

end DifferentialGeometry.Geometry
