module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedSideModelNested
public import DifferentialGeometry.Analysis.Calculus.Cutoff.SmoothTransition
public import DifferentialGeometry.Analysis.Complex.Circle

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Function Metric Filter
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedSideModelFamily

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def vBlend (ρ : ℝ) : ℝ := Real.smoothTransition (ρ - 1)

def vRadius (l : Fin 3) (ρ : ℝ) : ℝ :=
  if l.val = 0 then (21 - ρ) / 6 else (1 - vBlend ρ) * (7 - ρ) + vBlend ρ * (6 / ρ)

theorem vRadius_zero_eq (l : Fin 3) {ρ : ℝ} (hl : l.val = 0) : vRadius l ρ = (21 - ρ) / 6 := by
  simp [vRadius, hl]

def sideBlend (ρ : ℝ) : ℝ := Real.smoothTransition (2 * ρ - 4)

def polarDeriv (l : Fin 3) (ρ : ℝ) : ℝ := if l.val = 0 then -(1 / 3) else -(3 / ρ ^ 2)

structure CollarData (l : Fin 3) where
  C : ℝ → ℂ
  R : ℝ → ℝ
  a : ℝ → ℝ
  turn : ℝ
  C' : ℝ → ℂ
  R' : ℝ → ℝ
  smoothC : ContDiffOn ℝ ∞ C (Ioo 1 4)
  smoothR : ContDiffOn ℝ ∞ R (Ioo 1 4)
  smootha : ContDiffOn ℝ ∞ a (Ioo 1 4)
  hasDerivC : ∀ ρ ∈ Ioo (1 : ℝ) 4, HasDerivAt C (C' ρ) ρ
  hasDerivR : ∀ ρ ∈ Ioo (1 : ℝ) 4, HasDerivAt R (R' ρ) ρ
  margin : ∀ ρ ∈ Icc (2 : ℝ) 3, ‖C' ρ‖ ≤ -R' ρ - 1 / 200
  inside : ∀ ρ ∈ Icc (2 : ℝ) 3, ‖C ρ‖ + R ρ ≤ vRadius l (2 * ρ)
  R_pos : ∀ ρ ∈ Icc (2 : ℝ) 3, 0 < R ρ
  a_lt : ∀ ρ ∈ Ioo (2 : ℝ) 4, |a ρ| < 1

namespace CollarData

variable {l : Fin 3} (D : CollarData l)

def famC (ρ : ℝ) : ℂ := (sideBlend ρ : ℂ) * D.C ρ

def famR (ρ : ℝ) : ℝ := (1 - sideBlend ρ) * vRadius l (2 * ρ) + sideBlend ρ * D.R ρ

def famA (ρ : ℝ) : ℝ := sideBlend ρ * D.a ρ

def famMu (ρ : ℝ) : Circle := Circle.exp (Real.pi * (sideBlend ρ * D.turn))

def point (q : Circle × ℝ) : ℂ := nestedPoint D.famC D.famR D.famMu D.famA q

def famC' (ρ : ℝ) : ℂ :=
  ((2 * deriv Real.smoothTransition (2 * ρ - 4) : ℝ) : ℂ) * D.C ρ + (sideBlend ρ : ℂ) * D.C' ρ

def famR' (ρ : ℝ) : ℝ :=
  -(2 * deriv Real.smoothTransition (2 * ρ - 4)) * vRadius l (2 * ρ) +
    (1 - sideBlend ρ) * polarDeriv l ρ +
    ((2 * deriv Real.smoothTransition (2 * ρ - 4)) * D.R ρ + sideBlend ρ * D.R' ρ)

end CollarData

section Data

def collarDepth (ρ : ℝ) : ℝ := 2 * (3 - ρ) / 3

def zeroData (l : Fin 3) (hl : l.val = 0) (c : ℝ) (hc : |c| = 3 / 2) : CollarData l where
  C _ := (c : ℂ)
  R ρ := 1 + (-1 / 6) * ρ
  a _ := 0
  turn := 0
  C' _ := 0
  R' _ := -1 / 6
  smoothC := contDiffOn_const
  smoothR := (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  smootha := contDiffOn_const
  hasDerivC ρ _ := hasDerivAt_const ρ _
  hasDerivR ρ _ := by
    simpa using ((hasDerivAt_id ρ).const_mul (-1 / 6 : ℝ)).const_add 1
  margin ρ _ := by norm_num
  inside ρ hρ := by
    rw [vRadius_zero_eq l hl, Complex.norm_real, Real.norm_eq_abs, hc]
    linarith [hρ.2]
  R_pos ρ hρ := by linarith [hρ.2]
  a_lt ρ _ := by norm_num

end Data

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MoveSplitCappedSideModelFamily
