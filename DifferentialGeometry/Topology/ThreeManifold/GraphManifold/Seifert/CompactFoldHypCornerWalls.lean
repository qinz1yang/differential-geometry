module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypCorners
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSphPolar
public import DifferentialGeometry.Geometry.Euclidean.TwoCircle
public import DifferentialGeometry.Analysis.Complex.Polar
public import DifferentialGeometry.Analysis.Complex.NormSq
public import DifferentialGeometry.Analysis.Complex.CircleRotation

public section

set_option autoImplicit false

noncomputable section

open Complex Set Filter
open scoped ComplexConjugate ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert



variable {σ : CompactShape}

section Hyp

variable (h : σ.curv = .hyperbolic)
include h

theorem rotTwo_refl_zero (z : ℂ) :
    σ.rotTwo (σ.refl 0 z) = exp (2 * (σ.θ₂ : ℂ) * I) * conj (σ.rotTwo z) := by
  change σ.rotTwo (conj z) = _
  have e : Complex.diskMoebius σ.vertexTwo (conj z) = conj (Complex.diskMoebius σ.vertexTwo z) := by
    rw [σ.vertexTwo_eq_real, ← Complex.diskMoebius_conj_conj, Complex.conj_ofReal]
  rw [CompactFoldHypShape.rotTwo_eq_mul_mob h, CompactFoldHypShape.rotTwo_eq_mul_mob h, e, map_mul, map_neg, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [show -exp ((σ.θ₂ : ℂ) * I) * conj (Complex.diskMoebius σ.vertexTwo z) =
      exp (2 * (σ.θ₂ : ℂ) * I) * (-exp ((σ.θ₂ : ℂ) * -I) * conj (Complex.diskMoebius σ.vertexTwo z)) by
    rw [← mul_assoc, mul_neg, ← Complex.exp_add]
    ring_nf]

theorem rotOne_refl_one (z : ℂ) : σ.rotOne (σ.refl 1 z) = conj (σ.rotOne z) := by
  change σ.rotOne (exp (2 * (σ.θ₃ : ℂ) * I) * conj z) = _
  set u := exp ((σ.θ₃ : ℂ) * I) with hu
  have hu1 : ‖u‖ = 1 := _root_.Complex.norm_exp_ofReal_mul_I _
  have hv : σ.vertexOne = u * (CompactShape.sideTanOne σ : ℂ) := by rw [σ.vertexOne_eq_ray, mul_comm]
  have hcu : conj u = exp (-((σ.θ₃ : ℂ) * I)) := by
    rw [hu, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have e1 : exp (2 * (σ.θ₃ : ℂ) * I) * conj z = u * conj (exp (-((σ.θ₃ : ℂ) * I)) * z) := by
    rw [map_mul, ← hcu, Complex.conj_conj, ← mul_assoc, hu, ← Complex.exp_add]
    ring_nf
  have e2 : z = u * (exp (-((σ.θ₃ : ℂ) * I)) * z) := by
    rw [← mul_assoc, hu, Geometry.Euclidean.EuclidShape.exp_mul_I_mul_exp_neg, one_mul]
  have hc : Complex.diskMoebius (CompactShape.sideTanOne σ : ℂ) (conj (exp (-((σ.θ₃ : ℂ) * I)) * z)) =
      conj (Complex.diskMoebius (CompactShape.sideTanOne σ : ℂ) (exp (-((σ.θ₃ : ℂ) * I)) * z)) := by
    rw [← Complex.diskMoebius_conj_conj, Complex.conj_ofReal]
  rw [CompactFoldHypShape.rotOne_eq_mul_mob h, CompactFoldHypShape.rotOne_eq_mul_mob h, hv, e1, Complex.diskMoebius_mul_mul hu1, hc]
  conv_rhs => rw [e2, Complex.diskMoebius_mul_mul hu1]
  rw [map_mul, map_mul, ← hcu, map_neg, Complex.conj_conj]
  ring

theorem rotOne_refl_two {z : ℂ} (hz : ‖z‖ < 1) :
    σ.rotOne (σ.refl 2 z) = exp (2 * (σ.θ₁ : ℂ) * I) * conj (σ.rotOne z) := by
  rw [CompactFoldHypShape.rotOne_eq_mob_rotTwo h (CompactFoldHypTriangle.norm_refl_lt_one h 2 hz), CompactFoldHypTriangle.rotTwo_refl_two h hz,
    CompactFoldHypShape.rotOne_eq_mob_rotTwo h hz]
  have hc : Complex.diskMoebius (CompactShape.sphTOneTwo σ : ℂ) (conj (σ.rotTwo z)) =
      conj (Complex.diskMoebius (CompactShape.sphTOneTwo σ : ℂ) (σ.rotTwo z)) := by
    rw [← Complex.diskMoebius_conj_conj, Complex.conj_ofReal]
  rw [hc, map_mul, map_neg, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [show exp (2 * (σ.θ₁ : ℂ) * I) * (-exp ((σ.θ₁ : ℂ) * -I) *
      conj (Complex.diskMoebius (CompactShape.sphTOneTwo σ : ℂ) (σ.rotTwo z))) =
      -(exp (2 * (σ.θ₁ : ℂ) * I) * exp ((σ.θ₁ : ℂ) * -I)) *
        conj (Complex.diskMoebius (CompactShape.sphTOneTwo σ : ℂ) (σ.rotTwo z)) by ring, ← Complex.exp_add]
  ring_nf

theorem psiOne_refl_one (z : ℂ) : psiOne σ (σ.refl 1 z) = -psiOne σ z := by
  rw [psiOne, rotOne_refl_one h, Geometry.Euclidean.EuclidShape.discAngle_conj, psiOne]

theorem psiOne_refl_two {z : ℂ} (hz : ‖z‖ < 1) (hψ : 0 < ‖σ.rotOne z‖ + (σ.rotOne z).re)
    (h1 : -Real.pi < 2 * σ.θ₁ - psiOne σ z) (h2 : 2 * σ.θ₁ - psiOne σ z < Real.pi) :
    psiOne σ (σ.refl 2 z) = 2 * σ.θ₁ - psiOne σ z := by
  rw [psiOne, rotOne_refl_two h hz, Complex.two_mul_ofReal_mul_I]
  exact Geometry.Euclidean.EuclidShape.discAngle_exp_mul_conj hψ h1 h2

theorem psiTwo_refl_two {z : ℂ} (hz : ‖z‖ < 1) : psiTwo σ (σ.refl 2 z) = -psiTwo σ z := by
  rw [psiTwo, CompactFoldHypTriangle.rotTwo_refl_two h hz, Geometry.Euclidean.EuclidShape.discAngle_conj, psiTwo]

theorem psiTwo_refl_zero {z : ℂ} (hψ : 0 < ‖σ.rotTwo z‖ + (σ.rotTwo z).re)
    (h1 : -Real.pi < 2 * σ.θ₂ - psiTwo σ z) (h2 : 2 * σ.θ₂ - psiTwo σ z < Real.pi) :
    psiTwo σ (σ.refl 0 z) = 2 * σ.θ₂ - psiTwo σ z := by
  rw [psiTwo, rotTwo_refl_zero h, Complex.two_mul_ofReal_mul_I]
  exact Geometry.Euclidean.EuclidShape.discAngle_exp_mul_conj hψ h1 h2

theorem modOne_refl_one (z : ℂ) : CompactFoldHypBridges.modOne σ (σ.refl 1 z) = CompactFoldHypBridges.modOne σ z := by
  rw [CompactFoldHypBridges.modOne, CompactFoldHypBridges.modOne, CompactFoldHypBridges.canon_eq_of_hd (CompactFoldHypBridges.hd_refl_one_zero h z)]

theorem modOne_refl_two {z : ℂ} (hz : ‖z‖ < 1) : CompactFoldHypBridges.modOne σ (σ.refl 2 z) = CompactFoldHypBridges.modOne σ z := by
  rw [CompactFoldHypBridges.modOne, CompactFoldHypBridges.modOne, CompactFoldHypBridges.canon_eq_of_hd (CompactFoldHypBridges.hd_refl_two_zero h hz)]

theorem modTwo_refl_two {z : ℂ} (hz : ‖z‖ < 1) : CompactFoldHypBridges.modTwo σ (σ.refl 2 z) = CompactFoldHypBridges.modTwo σ z := by
  rw [CompactFoldHypBridges.modTwo, CompactFoldHypBridges.modTwo, CompactFoldHypBridges.canon_eq_of_hd (CompactFoldHypBridges.hd_refl_two_one h hz)]

theorem modTwo_refl_zero (z : ℂ) : CompactFoldHypBridges.modTwo σ (σ.refl 0 z) = CompactFoldHypBridges.modTwo σ z := by
  rw [CompactFoldHypBridges.modTwo, CompactFoldHypBridges.modTwo, CompactFoldHypBridges.canon_eq_of_hd (CompactFoldHypBridges.hd_refl_zero_one h z)]

theorem modThree_refl_zero (z : ℂ) : CompactFoldHypBridges.modThree σ (σ.refl 0 z) = CompactFoldHypBridges.modThree σ z := by
  rw [CompactFoldHypBridges.modThree, CompactFoldHypBridges.modThree, CompactFoldHypBridges.canon_eq_of_hd (CompactFoldHypBridges.hd_refl_zero_two h z)]

theorem modThree_refl_one (z : ℂ) : CompactFoldHypBridges.modThree σ (σ.refl 1 z) = CompactFoldHypBridges.modThree σ z := by
  rw [CompactFoldHypBridges.modThree, CompactFoldHypBridges.modThree, CompactFoldHypBridges.canon_eq_of_hd (CompactFoldHypBridges.hd_refl_one_two h z)]

theorem angleOneAtOne_refl_one (z : ℂ) :
    angleOneAtOne σ (σ.refl 1 z) = -angleOneAtOne σ z := by
  rw [angleOneAtOne, angleOneAtOne, modOne_refl_one h, CompactFoldHypBridges.bridgeOne_refl_one h, conj_re, conj_im,
    Analysis.Complex.halfArg_neg]

theorem angleOneAtThree_refl_one (z : ℂ) :
    angleOneAtThree σ (σ.refl 1 z) = -angleOneAtThree σ z := by
  rw [angleOneAtThree, angleOneAtThree, modThree_refl_one h, CompactFoldHypBridges.bridgeOne_refl_one h, conj_re,
    conj_im, Analysis.Complex.halfArg_neg]

theorem angleTwoAtOne_refl_two {z : ℂ} (hz : ‖z‖ < 1) :
    angleTwoAtOne σ (σ.refl 2 z) = 2 * Real.pi - angleTwoAtOne σ z := by
  rw [angleTwoAtOne, angleTwoAtOne, modOne_refl_two h hz, CompactFoldHypBridges.bridgeTwo_refl_two h hz, conj_re,
    conj_im, Analysis.Complex.negHalfArg_neg]

theorem angleTwoAtTwo_refl_two {z : ℂ} (hz : ‖z‖ < 1) :
    angleTwoAtTwo σ (σ.refl 2 z) = -angleTwoAtTwo σ z := by
  rw [angleTwoAtTwo, angleTwoAtTwo, modTwo_refl_two h hz, CompactFoldHypBridges.bridgeTwo_refl_two h hz, conj_re,
    conj_im, Analysis.Complex.halfArg_neg]

theorem angleZeroAtTwo_refl_zero (z : ℂ) :
    angleZeroAtTwo σ (σ.refl 0 z) = 2 * Real.pi - angleZeroAtTwo σ z := by
  rw [angleZeroAtTwo, angleZeroAtTwo, modTwo_refl_zero h, CompactFoldHypBridges.bridgeZero_refl_zero h, conj_re,
    conj_im, Analysis.Complex.negHalfArg_neg]

theorem angleZeroAtThree_refl_zero (z : ℂ) :
    angleZeroAtThree σ (σ.refl 0 z) = 2 * Real.pi - angleZeroAtThree σ z := by
  rw [angleZeroAtThree, angleZeroAtThree, modThree_refl_zero h, CompactFoldHypBridges.bridgeZero_refl_zero h, conj_re,
    conj_im, Analysis.Complex.negHalfArg_neg]

theorem cornerOne_refl_one (a b β β' : ℝ) {z : ℂ}
    (hc : Analysis.Parabolic.Energy.timeCutoff a b (CompactFoldHypRadii.hd σ 0 z) = 0 ∨
      (lensSwitch σ β β' z = 1 ∧ lensSwitch σ β β' (σ.refl 1 z) = 1)) :
    cornerOne σ a b β β' (σ.refl 1 z) = conj (cornerOne σ a b β β' z) := by
  have hn : CompactFoldHypRadii.hd σ 0 (σ.refl 1 z) = CompactFoldHypRadii.hd σ 0 z := CompactFoldHypBridges.hd_refl_one_zero h z
  have hΘ : angleCornerOne σ a b β β' (σ.refl 1 z) = -angleCornerOne σ a b β β' z := by
    rw [angleCornerOne, angleCornerOne, hn, psiOne_refl_one h, angleOneAtOne_refl_one h]
    rcases hc with hc | ⟨h1, h2⟩
    · rw [hc]
      ring
    · rw [h1, h2]
      ring
  rw [cornerOne, cornerOne, hn, hΘ, Complex.conj_polar]

theorem cornerOne_refl_two (a b β β' : ℝ) {z : ℂ} (hz : ‖z‖ < 1)
    (hψ : 0 < ‖σ.rotOne z‖ + (σ.rotOne z).re)
    (h1 : -Real.pi < 2 * σ.θ₁ - psiOne σ z) (h2 : 2 * σ.θ₁ - psiOne σ z < Real.pi)
    (hc : Analysis.Parabolic.Energy.timeCutoff a b (CompactFoldHypRadii.hd σ 0 z) = 0 ∨
      (lensSwitch σ β β' z = 0 ∧ lensSwitch σ β β' (σ.refl 2 z) = 0)) :
    cornerOne σ a b β β' (σ.refl 2 z) = conj (cornerOne σ a b β β' z) := by
  have hn : CompactFoldHypRadii.hd σ 0 (σ.refl 2 z) = CompactFoldHypRadii.hd σ 0 z := CompactFoldHypBridges.hd_refl_two_zero h hz
  have hp : (σ.p₁ : ℝ) * σ.θ₁ = Real.pi := by rw [mul_comm]; exact _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape.θ₁_mul_sph σ
  have hΘ : angleCornerOne σ a b β β' (σ.refl 2 z) =
      2 * Real.pi - angleCornerOne σ a b β β' z := by
    rw [angleCornerOne, angleCornerOne, hn, psiOne_refl_two h hz hψ h1 h2,
      angleTwoAtOne_refl_two h hz]
    rcases hc with hc | ⟨h3, h4⟩
    · rw [hc]
      linear_combination 2 * hp
    · rw [h3, h4]
      linear_combination 2 * (1 - Analysis.Parabolic.Energy.timeCutoff a b (CompactFoldHypRadii.hd σ 0 z)) * hp
  rw [cornerOne, cornerOne, hn, hΘ, Complex.conj_polar]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg, sub_mul, neg_mul,
    Complex.exp_periodic.sub_eq']

theorem cornerTwo_refl_two (a b β β' : ℝ) {z : ℂ} (hz : ‖z‖ < 1)
    (hc : Analysis.Parabolic.Energy.timeCutoff a b (CompactFoldHypRadii.hd σ 1 z) = 0 ∨
      (lensSwitch σ β β' z = 0 ∧ lensSwitch σ β β' (σ.refl 2 z) = 0)) :
    cornerTwo σ a b β β' (σ.refl 2 z) = conj (cornerTwo σ a b β β' z) := by
  have hn : CompactFoldHypRadii.hd σ 1 (σ.refl 2 z) = CompactFoldHypRadii.hd σ 1 z := CompactFoldHypBridges.hd_refl_two_one h hz
  have hΘ : angleCornerTwo σ a b β β' (σ.refl 2 z) = -angleCornerTwo σ a b β β' z := by
    rw [angleCornerTwo, angleCornerTwo, hn, psiTwo_refl_two h hz, angleTwoAtTwo_refl_two h hz]
    rcases hc with hc | ⟨h1, h2⟩
    · rw [hc]
      ring
    · rw [h1, h2]
      ring
  rw [cornerTwo, cornerTwo, hn, hΘ, Complex.conj_polar]

theorem cornerTwo_refl_zero (a b β β' : ℝ) {z : ℂ}
    (hψ : 0 < ‖σ.rotTwo z‖ + (σ.rotTwo z).re)
    (h1 : -Real.pi < 2 * σ.θ₂ - psiTwo σ z) (h2 : 2 * σ.θ₂ - psiTwo σ z < Real.pi)
    (hc : Analysis.Parabolic.Energy.timeCutoff a b (CompactFoldHypRadii.hd σ 1 z) = 0 ∨
      (lensSwitch σ β β' z = 1 ∧ lensSwitch σ β β' (σ.refl 0 z) = 1)) :
    cornerTwo σ a b β β' (σ.refl 0 z) = conj (cornerTwo σ a b β β' z) := by
  have hn : CompactFoldHypRadii.hd σ 1 (σ.refl 0 z) = CompactFoldHypRadii.hd σ 1 z := CompactFoldHypBridges.hd_refl_zero_one h z
  have hp : (σ.p₂ : ℝ) * σ.θ₂ = Real.pi := by rw [mul_comm]; exact CompactShape.θ₂_mul_sph σ
  have hΘ : angleCornerTwo σ a b β β' (σ.refl 0 z) =
      2 * Real.pi - angleCornerTwo σ a b β β' z := by
    rw [angleCornerTwo, angleCornerTwo, hn, psiTwo_refl_zero h hψ h1 h2,
      angleZeroAtTwo_refl_zero h]
    rcases hc with hc | ⟨h3, h4⟩
    · rw [hc]
      linear_combination 2 * hp
    · rw [h3, h4]
      linear_combination 2 * (1 - Analysis.Parabolic.Energy.timeCutoff a b (CompactFoldHypRadii.hd σ 1 z)) * hp
  rw [cornerTwo, cornerTwo, hn, hΘ, Complex.conj_polar]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg, sub_mul, neg_mul,
    Complex.exp_periodic.sub_eq']

theorem cornerThree_refl_zero (a b w δ : ℝ) {z : ℂ}
    (hc : Analysis.Parabolic.Energy.timeCutoff a b ‖z‖ = 0 ∨ (nuThree σ w δ z = 0 ∧ nuThree σ w δ (σ.refl 0 z) = 0)) :
    cornerThree σ a b w δ (σ.refl 0 z) = conj (cornerThree σ a b w δ z) := by
  have hn : ‖σ.refl 0 z‖ = ‖z‖ := Complex.norm_conj z
  have hΘ : angleCornerThree σ a b w δ (σ.refl 0 z) =
      2 * Real.pi - angleCornerThree σ a b w δ z := by
    rw [angleCornerThree, angleCornerThree, hn, CompactShape.sphPsiThree_refl_zero,
      angleZeroAtThree_refl_zero h]
    rcases hc with hc | ⟨h1, h2⟩
    · rw [hc]
      ring
    · rw [h1, h2]
      ring
  rw [cornerThree, cornerThree, hn, hΘ, Complex.conj_polar]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg, sub_mul, neg_mul,
    Complex.exp_periodic.sub_eq']

theorem cornerThree_refl_one (a b w δ : ℝ) {z : ℂ} (hψ : 0 < ‖z‖ + z.re)
    (h1 : -Real.pi < 2 * σ.θ₃ - discAngle z) (h2 : 2 * σ.θ₃ - discAngle z < Real.pi)
    (hc : Analysis.Parabolic.Energy.timeCutoff a b ‖z‖ = 0 ∨ (nuThree σ w δ z = 1 ∧ nuThree σ w δ (σ.refl 1 z) = 1)) :
    cornerThree σ a b w δ (σ.refl 1 z) = conj (cornerThree σ a b w δ z) := by
  have hn : ‖σ.refl 1 z‖ = ‖z‖ := by
    change ‖exp (2 * (σ.θ₃ : ℂ) * I) * conj z‖ = ‖z‖
    rw [norm_mul, Complex.norm_exp_two_mul_ofReal_mul_I, one_mul, Complex.norm_conj]
  have hp : (σ.p₃ : ℝ) * σ.θ₃ = Real.pi := by rw [mul_comm]; exact _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape.θ₃_mul σ
  have hΘ : angleCornerThree σ a b w δ (σ.refl 1 z) = -angleCornerThree σ a b w δ z := by
    rw [angleCornerThree, angleCornerThree, hn, CompactShape.sphPsiThree_refl_one hψ h1 h2,
      angleOneAtThree_refl_one h]
    rcases hc with hc | ⟨h3, h4⟩
    · rw [hc]
      linear_combination (-2) * hp
    · rw [h3, h4]
      linear_combination (-2) * (1 - Analysis.Parabolic.Energy.timeCutoff a b ‖z‖) * hp
  rw [cornerThree, cornerThree, hn, hΘ, Complex.conj_polar]

theorem three_halves_lt_re_bridgeOne {z : ℂ} (hz : ‖z‖ < 1) :
    3 / 2 < (CompactFoldHypBridges.bridgeOne σ z).re := by
  have hA := CompactFoldHypBridges.modThree_mem h hz
  have hB := CompactFoldHypBridges.modOne_mem h hz
  rw [CompactFoldHypBridges.bridgeOne, DifferentialGeometry.Geometry.Euclidean.twoCircle_re]
  have : 9 / 2 < CompactFoldHypBridges.modThree σ z ^ 2 - CompactFoldHypBridges.modOne σ z ^ 2 + (3 / 2 - 0) ^ 2 := by nlinarith
  have h2 : (3 / 2 : ℝ) * (2 * (3 / 2 - 0)) <
      CompactFoldHypBridges.modThree σ z ^ 2 - CompactFoldHypBridges.modOne σ z ^ 2 + (3 / 2 - 0) ^ 2 := by nlinarith
  have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2 * (3 / 2 - 0))).2 h2
  linarith

theorem re_bridgeZero_lt {z : ℂ} (hz : ‖z‖ < 1) : (CompactFoldHypBridges.bridgeZero σ z).re < -(3 / 2) := by
  have hA := CompactFoldHypBridges.modThree_mem h hz
  have hB := CompactFoldHypBridges.modTwo_mem h hz
  rw [CompactFoldHypBridges.bridgeZero, DifferentialGeometry.Geometry.Euclidean.twoCircle_re]
  have h2 : (3 / 2 : ℝ) * 3 < CompactFoldHypBridges.modThree σ z ^ 2 - CompactFoldHypBridges.modTwo σ z ^ 2 + (-(3 / 2) - 0) ^ 2 := by
    nlinarith
  have e : (CompactFoldHypBridges.modThree σ z ^ 2 - CompactFoldHypBridges.modTwo σ z ^ 2 + (-(3 / 2) - 0) ^ 2) / (2 * (-(3 / 2) - 0)) =
      -((CompactFoldHypBridges.modThree σ z ^ 2 - CompactFoldHypBridges.modTwo σ z ^ 2 + (-(3 / 2) - 0) ^ 2) / 3) := by ring
  rw [e]
  have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2 h2
  linarith

theorem abs_re_bridgeTwo_lt {z : ℂ} (hz : z ∈ CompactFoldHypRadii.domOneTwo σ) : |(CompactFoldHypBridges.bridgeTwo σ z).re| < 3 / 2 :=
  lt_of_le_of_lt (Complex.abs_re_le_norm _) (CompactFoldHypBridges.norm_bridgeTwo_lt h hz)

theorem angleOneAtOne_le_angleTwoAtOne {z : ℂ} (hz1 : z ∈ CompactFoldHypRadii.domOneThree σ)
    (hz2 : z ∈ CompactFoldHypRadii.domOneTwo σ) (hpos1 : 0 < CompactFoldHypBridges.modOne σ z + ((CompactFoldHypBridges.bridgeOne σ z).re - 3 / 2))
    (hpos2 : 0 < CompactFoldHypBridges.modOne σ z - ((CompactFoldHypBridges.bridgeTwo σ z).re - 3 / 2))
    (hw1 : 0 ≤ σ.wallSide 1 z) (hw2 : 0 ≤ CompactFoldHypBridges.sideTwo σ z) :
    angleOneAtOne σ z ≤ angleTwoAtOne σ z := by
  have hz := CompactFoldHypBridges.norm_lt_one_of_domOneThree hz1
  have hn1 : ‖CompactFoldHypBridges.bridgeOne σ z - ((3 / 2 : ℝ) : ℂ)‖ = CompactFoldHypBridges.modOne σ z := by
    rw [show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by push_cast; ring]; exact (CompactFoldHypBridges.norm_bridgeOne h hz1).2
  have hn2 : ‖CompactFoldHypBridges.bridgeTwo σ z - ((3 / 2 : ℝ) : ℂ)‖ = CompactFoldHypBridges.modOne σ z := by
    rw [show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by push_cast; ring]; exact (CompactFoldHypBridges.norm_bridgeTwo h hz2).1
  have hr1 := three_halves_lt_re_bridgeOne h hz
  have hr2 := abs_lt.1 (abs_re_bridgeTwo_lt h hz2)
  exact Analysis.Complex.halfArg_le_negHalfArg (by linarith [(CompactFoldHypBridges.modOne_mem h hz).1]) hpos1 hpos2
    (Complex.sq_of_norm_sub hn1) (Complex.sq_of_norm_sub hn2) (by rw [CompactFoldHypBridges.bridgeOne, DifferentialGeometry.Geometry.Euclidean.twoCircle_im]; positivity)
    (by rw [CompactFoldHypBridges.bridgeTwo, DifferentialGeometry.Geometry.Euclidean.twoCircle_im]; positivity) (by linarith)

theorem angleTwoAtTwo_le_angleZeroAtTwo {z : ℂ} (hz2 : z ∈ CompactFoldHypRadii.domOneTwo σ)
    (hz0 : z ∈ CompactFoldHypRadii.domZeroThree σ) (hpos2 : 0 < CompactFoldHypBridges.modTwo σ z + ((CompactFoldHypBridges.bridgeTwo σ z).re + 3 / 2))
    (hpos0 : 0 < CompactFoldHypBridges.modTwo σ z - ((CompactFoldHypBridges.bridgeZero σ z).re + 3 / 2))
    (hw2 : 0 ≤ CompactFoldHypBridges.sideTwo σ z) (hw0 : 0 ≤ σ.wallSide 0 z) :
    angleTwoAtTwo σ z ≤ angleZeroAtTwo σ z := by
  have hz := CompactFoldHypBridges.norm_lt_one_of_domOneTwo hz2
  have hn2 : ‖CompactFoldHypBridges.bridgeTwo σ z - ((-(3 / 2) : ℝ) : ℂ)‖ = CompactFoldHypBridges.modTwo σ z := by
    rw [show ((-(3 / 2) : ℝ) : ℂ) = -(3 / 2) by push_cast; ring, sub_neg_eq_add]
    exact (CompactFoldHypBridges.norm_bridgeTwo h hz2).2
  have hn0 : ‖CompactFoldHypBridges.bridgeZero σ z - ((-(3 / 2) : ℝ) : ℂ)‖ = CompactFoldHypBridges.modTwo σ z := by
    rw [show ((-(3 / 2) : ℝ) : ℂ) = -(3 / 2) by push_cast; ring, sub_neg_eq_add]
    exact (CompactFoldHypBridges.norm_bridgeZero h hz0).2
  have hr0 := re_bridgeZero_lt h hz
  have hr2 := abs_lt.1 (abs_re_bridgeTwo_lt h hz2)
  have := Analysis.Complex.halfArg_le_negHalfArg (by linarith [(CompactFoldHypBridges.modTwo_mem h hz).1])
    (by rw [sub_neg_eq_add]; exact hpos2) (by rw [sub_neg_eq_add]; exact hpos0)
    (Complex.sq_of_norm_sub hn2) (Complex.sq_of_norm_sub hn0) (by rw [CompactFoldHypBridges.bridgeTwo, DifferentialGeometry.Geometry.Euclidean.twoCircle_im]; positivity)
    (by rw [CompactFoldHypBridges.bridgeZero, DifferentialGeometry.Geometry.Euclidean.twoCircle_im]; positivity) (by linarith)
  rw [sub_neg_eq_add, sub_neg_eq_add] at this
  exact this

theorem angleOneAtThree_le_angleZeroAtThree {z : ℂ} (hz1 : z ∈ CompactFoldHypRadii.domOneThree σ)
    (hz0 : z ∈ CompactFoldHypRadii.domZeroThree σ) (hpos1 : 0 < CompactFoldHypBridges.modThree σ z + (CompactFoldHypBridges.bridgeOne σ z).re)
    (hpos0 : 0 < CompactFoldHypBridges.modThree σ z - (CompactFoldHypBridges.bridgeZero σ z).re)
    (hw1 : 0 ≤ σ.wallSide 1 z) (hw0 : 0 ≤ σ.wallSide 0 z) :
    angleOneAtThree σ z ≤ angleZeroAtThree σ z := by
  have hz := CompactFoldHypBridges.norm_lt_one_of_domOneThree hz1
  have hn1 : ‖CompactFoldHypBridges.bridgeOne σ z - ((0 : ℝ) : ℂ)‖ = CompactFoldHypBridges.modThree σ z := by
    rw [ofReal_zero, sub_zero]; exact (CompactFoldHypBridges.norm_bridgeOne h hz1).1
  have hn0 : ‖CompactFoldHypBridges.bridgeZero σ z - ((0 : ℝ) : ℂ)‖ = CompactFoldHypBridges.modThree σ z := by
    rw [ofReal_zero, sub_zero]; exact (CompactFoldHypBridges.norm_bridgeZero h hz0).1
  have hr1 := CompactFoldHypBridges.re_bridgeOne_pos h hz
  have hr0 := CompactFoldHypBridges.re_bridgeZero_neg h hz
  have := Analysis.Complex.halfArg_le_negHalfArg (by linarith [(CompactFoldHypBridges.modThree_mem h hz).1])
    (by rw [sub_zero]; exact hpos1) (by rw [sub_zero]; exact hpos0)
    (Complex.sq_of_norm_sub hn1) (Complex.sq_of_norm_sub hn0) (by rw [CompactFoldHypBridges.bridgeOne, DifferentialGeometry.Geometry.Euclidean.twoCircle_im]; positivity)
    (by rw [CompactFoldHypBridges.bridgeZero, DifferentialGeometry.Geometry.Euclidean.twoCircle_im]; positivity) (by linarith)
  rw [sub_zero, sub_zero] at this
  exact this

end Hyp



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
