module

public import DifferentialGeometry.Geometry.Euclidean.TwoCircle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeFoldPolar
public import DifferentialGeometry.Analysis.Calculus.TwoCircleAngle

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Filter
open DifferentialGeometry.Geometry.Euclidean
open scoped ComplexConjugate ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem twoCircle_swap (a b A B w P : ℝ) : twoCircle a b A B w P = twoCircle b a B A w P := by
  by_cases hab : a = b
  · subst hab
    apply Complex.ext <;> simp
  · have hd : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have hd' : a - b ≠ 0 := sub_ne_zero.2 hab
    apply Complex.ext
    · simp only [twoCircle_re]
      field_simp
      ring
    · simp only [twoCircle_im, abs_sub_comm]

theorem hasDerivAt_halfArg_twoCircle' {a b A₀ : ℝ} {B w P : ℝ → ℝ} {κ w' t₀ : ℝ}
    (hab : a ≠ b) (hA₀ : 0 < A₀) (hB : HasDerivAt B (w t₀ * κ) t₀) (hw : HasDerivAt w w' t₀)
    (hP : DifferentiableAt ℝ P t₀) (hP0 : ∀ᶠ t in 𝓝 t₀, 0 < P t)
    (hH : ∀ᶠ t in 𝓝 t₀,
      ((A₀ + B t) ^ 2 - (b - a) ^ 2) * ((b - a) ^ 2 - (A₀ - B t) ^ 2) = w t ^ 2 * P t)
    (hpos : 0 < A₀ + ((twoCircle a b A₀ (B t₀) (w t₀) (P t₀)).re - a)) :
    HasDerivAt (fun t => halfArg A₀ ((twoCircle a b A₀ (B t) (w t) (P t)).re - a)
        (twoCircle a b A₀ (B t) (w t) (P t)).im)
      (if w t₀ = 0 then w' * Real.sqrt (P t₀) / (2 * |b - a| * A₀)
        else 2 * |b - a| * B t₀ * κ / ((b - a) * Real.sqrt (P t₀))) t₀ := by
  refine (DifferentialGeometry.Analysis.hasDerivAt_halfArg_twoCircle hab hA₀ hB hw hP hP0 hH hpos).congr_deriv ?_
  split_ifs with h0
  · rfl
  · have hd : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have hs : Real.sqrt (P t₀) ≠ 0 := (Real.sqrt_pos.2 hP0.self_of_nhds).ne'
    field_simp

theorem hasDerivAt_negHalfArg_twoCircle' {a b A₀ : ℝ} {B w P : ℝ → ℝ} {κ w' t₀ : ℝ}
    (hab : a ≠ b) (hA₀ : 0 < A₀) (hB : HasDerivAt B (w t₀ * κ) t₀) (hw : HasDerivAt w w' t₀)
    (hP : DifferentiableAt ℝ P t₀) (hP0 : ∀ᶠ t in 𝓝 t₀, 0 < P t)
    (hH : ∀ᶠ t in 𝓝 t₀,
      ((A₀ + B t) ^ 2 - (b - a) ^ 2) * ((b - a) ^ 2 - (A₀ - B t) ^ 2) = w t ^ 2 * P t)
    (hpos : 0 < A₀ - ((twoCircle a b A₀ (B t₀) (w t₀) (P t₀)).re - a)) :
    HasDerivAt (fun t => negHalfArg A₀ ((twoCircle a b A₀ (B t) (w t) (P t)).re - a)
        (twoCircle a b A₀ (B t) (w t) (P t)).im)
      (if w t₀ = 0 then -(w' * Real.sqrt (P t₀) / (2 * |b - a| * A₀))
        else 2 * |b - a| * B t₀ * κ / ((b - a) * Real.sqrt (P t₀))) t₀ := by
  refine (DifferentialGeometry.Analysis.hasDerivAt_negHalfArg_twoCircle hab hA₀ hB hw hP hP0 hH hpos).congr_deriv ?_
  split_ifs with h0
  · rfl
  · have hd : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have hs : Real.sqrt (P t₀) ≠ 0 := (Real.sqrt_pos.2 hP0.self_of_nhds).ne'
    field_simp

end DifferentialGeometry.Topology.ThreeManifold.Seifert
