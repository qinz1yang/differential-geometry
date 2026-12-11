module

public import Mathlib.Algebra.Order.Field.Basic
public import DifferentialGeometry.Analysis.Integration.L2.Pairing.Defs
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.SobolevScaleSummability
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Equivalence
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Interpolation
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bochner.LaplacianIterateLadder
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.LaplacianPairing

public section

noncomputable section

open scoped Manifold Topology ContDiff BigOperators

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

namespace DifferentialGeometry.Analysis.Estimates

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
theorem fourth_order_energy_pairing_bound_of_h2_polynomial_bound
    (g : SmoothRiemannianMetric I M)
    (T Y : SmoothCcTensor g 0 2)
    {eta D R : ℝ}
    (heta : 0 < eta) (hR1 : R ≤ 1)
    (hT2 : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R)
    (hY :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        D * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
          (1 + ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2)) :
    2 * |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmooth (I := I) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2 T)).toFun
        (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
      eta * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
        (eta / 2)⁻¹ * D ^ 2 *
          (‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
            ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) := by
  let x : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let y : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let z : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  let e : ℝ := eta / 2
  let LT : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 T
  let L2T : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 LT
  let LY : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 Y
  have hx : 0 ≤ x := norm_nonneg _
  have he : 0 < e := by
    dsimp only [e]
    positivity
  have hxR : x ≤ R := by simpa only [x] using hT2
  have hx1 : x ≤ 1 := hxR.trans hR1
  have hxy : x ≤ y := by
    let S3 := TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T
    have hinc := Tensor.SobolevScale.Embedding.tensorHsInclusion_norm_le (I := I) (M := M)
      (g := g) (r := 0) (s := 2) (show (2 : ℝ) ≤ 3 by norm_num) S3
    have heq :
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ 3 by norm_num) S3 =
          TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T := by
      ext i
      simp only [S3, Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, TensorHilbert.CovariantJet.ccTensorToHs_coeff]
    simpa only [x, y, S3, heq] using hinc
  have hL2T : ‖L2T‖ = z := by
    have heven := smoothCcToTensorHs_even_norm_eq_toL2_iter
      (I := I) (M := M) g 2 T
    change ‖smoothCcToTensorHs (I := I) (M := M) g (4 : ℝ) T‖ =
      ‖SmoothCcTensor.toL2 L2T‖ at heven
    rw [SmoothCcTensor.norm_toL2] at heven
    simpa only [z, norm_ccHs_eq_smoothHs] using heven.symm
  have hLY : ‖LY‖ =
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ := by
    have heven := smoothCcToTensorHs_even_norm_eq_toL2_iter
      (I := I) (M := M) g 1 Y
    change ‖smoothCcToTensorHs (I := I) (M := M) g (2 : ℝ) Y‖ =
      ‖SmoothCcTensor.toL2 LY‖ at heven
    rw [SmoothCcTensor.norm_toL2] at heven
    simpa only [norm_ccHs_eq_smoothHs] using heven.symm
  have hpair :
      |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤
        ‖L2T‖ * ‖LY‖ := by
    rw [← SmoothCcTensor.inner_def (I := I) (M := M) L2T LY]
    exact abs_real_inner_le_norm L2T LY
  have hY' :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        D * x + D * x * y ^ 2 := by
    simpa only [x, y] using hY.trans_eq (by ring)
  have hfirst : 2 * z * (D * x) ≤
      e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
    have hsq := pow_le_pow_left₀ hx hxy 2
    have hprod : (D * x) ^ 2 ≤ D ^ 2 * y ^ 2 := by
      have hfac := mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hsq)
      nlinarith
    calc
      2 * z * (D * x) ≤ e * z ^ 2 + e⁻¹ * (D * x) ^ 2 :=
        two_mul_le_add_mul_sq he
      _ ≤ e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
        simpa only [mul_assoc] using add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr he.le))
  have hsecond : 2 * z * (D * x * y ^ 2) ≤
      e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 4 := by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hprod : (D * x * y ^ 2) ^ 2 ≤ D ^ 2 * y ^ 4 := by
      have hfac := mul_nonneg (mul_nonneg (sq_nonneg D) (sq_nonneg (y ^ 2)))
        (sub_nonneg.mpr hx2)
      nlinarith [sq_nonneg y]
    calc
      2 * z * (D * x * y ^ 2) ≤
          e * z ^ 2 + e⁻¹ * (D * x * y ^ 2) ^ 2 :=
        two_mul_le_add_mul_sq he
      _ ≤ e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 4 := by
        simpa only [mul_assoc] using add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr he.le))
  change
    2 * |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤ _
  calc
    2 * |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤
        2 * (z * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖) := by
      rw [← hL2T, ← hLY]
      exact mul_le_mul_of_nonneg_left hpair (by norm_num)
    _ ≤ 2 * z * (D * x + D * x * y ^ 2) := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hY'
          (mul_nonneg (by norm_num) (norm_nonneg _))
    _ = 2 * z * (D * x) + 2 * z * (D * x * y ^ 2) := by ring
    _ ≤ (e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2) +
          (e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 4) :=
      add_le_add hfirst hsecond
    _ = eta * z ^ 2 + (eta / 2)⁻¹ * D ^ 2 * (y ^ 2 + y ^ 4) := by
      dsimp only [e]
      ring

omit [BoundarylessManifold I M] in
theorem fourth_order_energy_pairing_bound_of_h2_action_bound
    (g : SmoothRiemannianMetric I M)
    (T Y : SmoothCcTensor g 0 2)
    {eta C D R : ℝ}
    (heta : 0 < eta) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hR1 : R ≤ 1)
    (hT2 : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R)
    (hY :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        D * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
            (1 + ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) +
          C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
            ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ *
            (1 + ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖)) :
    2 * |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmooth (I := I) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2 T)).toFun
        (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
      eta * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
        ((eta / 2)⁻¹ * (D ^ 2 + (D + C) ^ 2)) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
        2 * C * R ^ 2 *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 := by
  let x : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let y : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let z : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  let e : ℝ := eta / 2
  let LT : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 T
  let L2T : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 LT
  let LY : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 Y
  have hx : 0 ≤ x := norm_nonneg _
  have hz : 0 ≤ z := norm_nonneg _
  have he : 0 < e := by
    dsimp only [e]
    positivity
  have hxR : x ≤ R := by simpa only [x] using hT2
  have hx1 : x ≤ 1 := hxR.trans hR1
  have hxy : x ≤ y := by
    let S3 := TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T
    have hinc := Tensor.SobolevScale.Embedding.tensorHsInclusion_norm_le (I := I) (M := M)
      (g := g) (r := 0) (s := 2) (show (2 : ℝ) ≤ 3 by norm_num) S3
    have heq :
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ 3 by norm_num) S3 =
          TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T := by
      ext i
      simp only [S3, Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, TensorHilbert.CovariantJet.ccTensorToHs_coeff]
    simpa only [x, y, S3, heq] using hinc
  have hinterp : y ^ 2 ≤ x * z := by
    dsimp only [x, y, z]
    exact ccTensorToHs_norm_three_sq_le_norm_two_mul_norm_four
      (I := I) (M := M) g 2 T
  have hL2T : ‖L2T‖ = z := by
    have heven := smoothCcToTensorHs_even_norm_eq_toL2_iter
      (I := I) (M := M) g 2 T
    change ‖smoothCcToTensorHs (I := I) (M := M) g (4 : ℝ) T‖ =
      ‖SmoothCcTensor.toL2 L2T‖ at heven
    rw [SmoothCcTensor.norm_toL2] at heven
    simpa only [z, norm_ccHs_eq_smoothHs] using heven.symm
  have hLY : ‖LY‖ =
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ := by
    have heven := smoothCcToTensorHs_even_norm_eq_toL2_iter
      (I := I) (M := M) g 1 Y
    change ‖smoothCcToTensorHs (I := I) (M := M) g (2 : ℝ) Y‖ =
      ‖SmoothCcTensor.toL2 LY‖ at heven
    rw [SmoothCcTensor.norm_toL2] at heven
    simpa only [norm_ccHs_eq_smoothHs] using heven.symm
  have hpair :
      |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤
        ‖L2T‖ * ‖LY‖ := by
    rw [← SmoothCcTensor.inner_def (I := I) (M := M) L2T LY]
    exact abs_real_inner_le_norm L2T LY
  have hY' :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        D * x + (D + C) * x * y + C * x * y ^ 2 := by
    simpa only [x, y] using hY.trans_eq (by ring)
  have hfirst : 2 * z * (D * x) ≤
      e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
    have hsq := pow_le_pow_left₀ hx hxy 2
    have hprod : (D * x) ^ 2 ≤ D ^ 2 * y ^ 2 := by
      have hfac := mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hsq)
      nlinarith
    calc
      2 * z * (D * x) ≤ e * z ^ 2 + e⁻¹ * (D * x) ^ 2 :=
        two_mul_le_add_mul_sq he
      _ ≤ e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
        simpa only [mul_assoc] using add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr he.le))
  have hsecond : 2 * z * ((D + C) * x * y) ≤
      e * z ^ 2 + e⁻¹ * (D + C) ^ 2 * y ^ 2 := by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hcore : ((D + C) * x * y) ^ 2 ≤
        (D + C) ^ 2 * y ^ 2 := by
      have hfac := mul_nonneg
        (mul_nonneg (sq_nonneg (D + C)) (sq_nonneg y))
        (sub_nonneg.mpr hx2)
      nlinarith
    calc
      2 * z * ((D + C) * x * y) ≤
          e * z ^ 2 + e⁻¹ * ((D + C) * x * y) ^ 2 :=
        two_mul_le_add_mul_sq he
      _ ≤ e * z ^ 2 + e⁻¹ * (D + C) ^ 2 * y ^ 2 := by
        simpa only [mul_assoc] using add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hcore (inv_nonneg.mpr he.le))
  have hthird : 2 * z * (C * x * y ^ 2) ≤
      2 * C * R ^ 2 * z ^ 2 := by
    have hxy2 : x * y ^ 2 ≤ R ^ 2 * z := by
      calc
        x * y ^ 2 ≤ x * (x * z) :=
          mul_le_mul_of_nonneg_left hinterp hx
        _ ≤ R ^ 2 * z := by
          have hx2 : x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hx hxR 2
          nlinarith
    nlinarith [mul_nonneg hC hz, mul_nonneg hR hR]
  change
    2 * |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤ _
  calc
    2 * |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤
        2 * (z * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖) := by
      rw [← hL2T, ← hLY]
      exact mul_le_mul_of_nonneg_left hpair (by norm_num)
    _ ≤ 2 * z * (D * x + (D + C) * x * y + C * x * y ^ 2) := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hY' (mul_nonneg (by norm_num) hz)
    _ = 2 * z * (D * x) + 2 * z * ((D + C) * x * y) +
          2 * z * (C * x * y ^ 2) := by ring
    _ ≤ (e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2) +
          (e * z ^ 2 + e⁻¹ * (D + C) ^ 2 * y ^ 2) +
          2 * C * R ^ 2 * z ^ 2 := by
      exact add_le_add (add_le_add hfirst hsecond) hthird
    _ = eta * z ^ 2 +
          (eta / 2)⁻¹ * (D ^ 2 + (D + C) ^ 2) * y ^ 2 +
          2 * C * R ^ 2 * z ^ 2 := by
      dsimp only [e]
      ring

omit [BoundarylessManifold I M] in
theorem fourth_order_energy_pairing_bound_of_affine_h2_action_bound
    (g : SmoothRiemannianMetric I M)
    (T Y : SmoothCcTensor g 0 2)
    {eta C D R : ℝ}
    (heta : 0 < eta) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hR1 : R ≤ 1)
    (hT2 : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R)
    (hY :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        D * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
            (1 + ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) +
          C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ *
            (1 + ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖)) :
    2 * |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmooth (I := I) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2 T)).toFun
        (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
      eta * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
        ((eta / 2)⁻¹ * (D ^ 2 + 2 * (D ^ 2 + C ^ 2))) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
        2 * C * R *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 := by
  let x : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let y : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let z : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  let e : ℝ := eta / 2
  let LT : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 T
  let L2T : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 LT
  let LY : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 Y
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hz : 0 ≤ z := norm_nonneg _
  have he : 0 < e := by
    dsimp only [e]
    positivity
  have hxR : x ≤ R := by simpa only [x] using hT2
  have hx1 : x ≤ 1 := hxR.trans hR1
  have hxy : x ≤ y := by
    let S3 := TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T
    have hinc := Tensor.SobolevScale.Embedding.tensorHsInclusion_norm_le (I := I) (M := M)
      (g := g) (r := 0) (s := 2) (show (2 : ℝ) ≤ 3 by norm_num) S3
    have heq :
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ 3 by norm_num) S3 =
          TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T := by
      ext i
      simp only [S3, Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, TensorHilbert.CovariantJet.ccTensorToHs_coeff]
    simpa only [x, y, S3, heq] using hinc
  have hinterp : y ^ 2 ≤ x * z := by
    dsimp only [x, y, z]
    exact ccTensorToHs_norm_three_sq_le_norm_two_mul_norm_four
      (I := I) (M := M) g 2 T
  have hL2T : ‖L2T‖ = z := by
    have heven := smoothCcToTensorHs_even_norm_eq_toL2_iter
      (I := I) (M := M) g 2 T
    change ‖smoothCcToTensorHs (I := I) (M := M) g (4 : ℝ) T‖ =
      ‖SmoothCcTensor.toL2 L2T‖ at heven
    rw [SmoothCcTensor.norm_toL2] at heven
    simpa only [z, norm_ccHs_eq_smoothHs] using heven.symm
  have hLY : ‖LY‖ =
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ := by
    have heven := smoothCcToTensorHs_even_norm_eq_toL2_iter
      (I := I) (M := M) g 1 Y
    change ‖smoothCcToTensorHs (I := I) (M := M) g (2 : ℝ) Y‖ =
      ‖SmoothCcTensor.toL2 LY‖ at heven
    rw [SmoothCcTensor.norm_toL2] at heven
    simpa only [norm_ccHs_eq_smoothHs] using heven.symm
  have hpair :
      |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤
        ‖L2T‖ * ‖LY‖ := by
    rw [← SmoothCcTensor.inner_def (I := I) (M := M) L2T LY]
    exact abs_real_inner_le_norm L2T LY
  have hY' :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        D * x + (D * x + C) * y + C * y ^ 2 := by
    simpa only [x, y] using hY.trans_eq (by ring)
  have hfirst : 2 * z * (D * x) ≤
      e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
    have hsq := pow_le_pow_left₀ hx hxy 2
    have hprod : (D * x) ^ 2 ≤ D ^ 2 * y ^ 2 := by
      have hfac := mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hsq)
      nlinarith
    calc
      2 * z * (D * x) ≤ e * z ^ 2 + e⁻¹ * (D * x) ^ 2 :=
        two_mul_le_add_mul_sq he
      _ ≤ e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
        simpa only [mul_assoc] using add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr he.le))
  have hsecond : 2 * z * ((D * x + C) * y) ≤
      e * z ^ 2 + e⁻¹ * (2 * (D ^ 2 + C ^ 2)) * y ^ 2 := by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hcoef : (D * x + C) ^ 2 ≤ 2 * (D ^ 2 + C ^ 2) := by
      nlinarith [sq_nonneg (D * x - C),
        mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hx2)]
    have hcore : ((D * x + C) * y) ^ 2 ≤
        2 * (D ^ 2 + C ^ 2) * y ^ 2 := by
      calc
        ((D * x + C) * y) ^ 2 = (D * x + C) ^ 2 * y ^ 2 := by ring
        _ ≤ 2 * (D ^ 2 + C ^ 2) * y ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg y)
    calc
      2 * z * ((D * x + C) * y) ≤
          e * z ^ 2 + e⁻¹ * ((D * x + C) * y) ^ 2 :=
        two_mul_le_add_mul_sq he
      _ ≤ e * z ^ 2 + e⁻¹ * (2 * (D ^ 2 + C ^ 2)) * y ^ 2 := by
        simpa only [mul_assoc] using add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hcore (inv_nonneg.mpr he.le))
  have hthird : 2 * z * (C * y ^ 2) ≤
      2 * C * R * z ^ 2 := by
    have hy2 : y ^ 2 ≤ R * z := hinterp.trans (by
      exact mul_le_mul_of_nonneg_right hxR hz)
    nlinarith [mul_nonneg hC hz, mul_nonneg hR hz]
  change
    2 * |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤ _
  calc
    2 * |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤
        2 * (z * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖) := by
      rw [← hL2T, ← hLY]
      exact mul_le_mul_of_nonneg_left hpair (by norm_num)
    _ ≤ 2 * z * (D * x + (D * x + C) * y + C * y ^ 2) := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hY' (mul_nonneg (by norm_num) hz)
    _ = 2 * z * (D * x) + 2 * z * ((D * x + C) * y) +
          2 * z * (C * y ^ 2) := by ring
    _ ≤ (e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2) +
          (e * z ^ 2 + e⁻¹ * (2 * (D ^ 2 + C ^ 2)) * y ^ 2) +
          2 * C * R * z ^ 2 := by
      exact add_le_add (add_le_add hfirst hsecond) hthird
    _ = eta * z ^ 2 +
          (eta / 2)⁻¹ * (D ^ 2 + 2 * (D ^ 2 + C ^ 2)) * y ^ 2 +
          2 * C * R * z ^ 2 := by
      dsimp only [e]
      ring

omit [BoundarylessManifold I M] in
theorem fourth_order_energy_pairing_bound_of_linear_quadratic_h2_action_bound
    (g : SmoothRiemannianMetric I M)
    (T Y : SmoothCcTensor g 0 2)
    {eta C D E R : ℝ}
    (heta : 0 < eta) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hR1 : R ≤ 1)
    (hT2 : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R)
    (hY :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        D * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
            (1 + ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) +
          E * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ +
          C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2) :
    2 * |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmooth (I := I) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2 T)).toFun
        (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
      eta * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
        ((eta / 3)⁻¹ * (2 * D ^ 2 + E ^ 2)) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
        2 * C * R *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 := by
  let x : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let y : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let z : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  let e : ℝ := eta / 3
  let LT : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 T
  let L2T : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 LT
  let LY : SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 Y
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hz : 0 ≤ z := norm_nonneg _
  have he : 0 < e := by
    dsimp only [e]
    positivity
  have hxR : x ≤ R := by simpa only [x] using hT2
  have hx1 : x ≤ 1 := hxR.trans hR1
  have hxy : x ≤ y := by
    let S3 := TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T
    have hinc := Tensor.SobolevScale.Embedding.tensorHsInclusion_norm_le (I := I) (M := M)
      (g := g) (r := 0) (s := 2) (show (2 : ℝ) ≤ 3 by norm_num) S3
    have heq :
        Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ 3 by norm_num) S3 =
          TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T := by
      ext i
      simp only [S3, Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, TensorHilbert.CovariantJet.ccTensorToHs_coeff]
    simpa only [x, y, S3, heq] using hinc
  have hinterp : y ^ 2 ≤ x * z := by
    dsimp only [x, y, z]
    exact ccTensorToHs_norm_three_sq_le_norm_two_mul_norm_four
      (I := I) (M := M) g 2 T
  have hL2T : ‖L2T‖ = z := by
    have heven := smoothCcToTensorHs_even_norm_eq_toL2_iter
      (I := I) (M := M) g 2 T
    change ‖smoothCcToTensorHs (I := I) (M := M) g (4 : ℝ) T‖ =
      ‖SmoothCcTensor.toL2 L2T‖ at heven
    rw [SmoothCcTensor.norm_toL2] at heven
    simpa only [z, norm_ccHs_eq_smoothHs] using heven.symm
  have hLY : ‖LY‖ =
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ := by
    have heven := smoothCcToTensorHs_even_norm_eq_toL2_iter
      (I := I) (M := M) g 1 Y
    change ‖smoothCcToTensorHs (I := I) (M := M) g (2 : ℝ) Y‖ =
      ‖SmoothCcTensor.toL2 LY‖ at heven
    rw [SmoothCcTensor.norm_toL2] at heven
    simpa only [norm_ccHs_eq_smoothHs] using heven.symm
  have hpair :
      |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤
        ‖L2T‖ * ‖LY‖ := by
    rw [← SmoothCcTensor.inner_def (I := I) (M := M) L2T LY]
    exact abs_real_inner_le_norm L2T LY
  have hY' :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        D * x + D * x * y + E * y + C * y ^ 2 := by
    simpa only [x, y] using hY.trans_eq (by ring)
  have hfirst : 2 * z * (D * x) ≤
      e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
    have hsq := pow_le_pow_left₀ hx hxy 2
    have hprod : (D * x) ^ 2 ≤ D ^ 2 * y ^ 2 := by
      have hfac := mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hsq)
      nlinarith
    calc
      2 * z * (D * x) ≤ e * z ^ 2 + e⁻¹ * (D * x) ^ 2 :=
        two_mul_le_add_mul_sq he
      _ ≤ e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
        simpa only [mul_assoc] using add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr he.le))
  have hsecond : 2 * z * (D * x * y) ≤
      e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hprod : (D * x * y) ^ 2 ≤ D ^ 2 * y ^ 2 := by
      have hfac := mul_nonneg (mul_nonneg (sq_nonneg D) (sq_nonneg y))
        (sub_nonneg.mpr hx2)
      nlinarith
    calc
      2 * z * (D * x * y) ≤ e * z ^ 2 + e⁻¹ * (D * x * y) ^ 2 :=
        two_mul_le_add_mul_sq he
      _ ≤ e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2 := by
        simpa only [mul_assoc] using add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr he.le))
  have hthird : 2 * z * (E * y) ≤
      e * z ^ 2 + e⁻¹ * E ^ 2 * y ^ 2 := by
    simpa only [mul_pow, mul_assoc] using
      two_mul_le_add_mul_sq (a := z) (b := E * y) he
  have hfourth : 2 * z * (C * y ^ 2) ≤
      2 * C * R * z ^ 2 := by
    have hy2 : y ^ 2 ≤ R * z := hinterp.trans
      (mul_le_mul_of_nonneg_right hxR hz)
    nlinarith [mul_nonneg hC hz, mul_nonneg hR hz]
  change
    2 * |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤ _
  calc
    2 * |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 L2T.toFun LY.toFun| ≤
        2 * (z * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖) := by
      rw [← hL2T, ← hLY]
      exact mul_le_mul_of_nonneg_left hpair (by norm_num)
    _ ≤ 2 * z * (D * x + D * x * y + E * y + C * y ^ 2) := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hY' (mul_nonneg (by norm_num) hz)
    _ = 2 * z * (D * x) + 2 * z * (D * x * y) +
          2 * z * (E * y) + 2 * z * (C * y ^ 2) := by ring
    _ ≤ (e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2) +
          (e * z ^ 2 + e⁻¹ * D ^ 2 * y ^ 2) +
          (e * z ^ 2 + e⁻¹ * E ^ 2 * y ^ 2) +
          2 * C * R * z ^ 2 := by
      exact add_le_add (add_le_add (add_le_add hfirst hsecond) hthird) hfourth
    _ = eta * z ^ 2 + (eta / 3)⁻¹ * (2 * D ^ 2 + E ^ 2) * y ^ 2 +
          2 * C * R * z ^ 2 := by
      dsimp only [e]
      ring
omit [BoundarylessManifold I M] in
theorem fifth_order_energy_pairing_bound_of_h3_action_bound
    (g : SmoothRiemannianMetric I M)
    (T Y : SmoothCcTensor g 0 2) {eta D : ℝ}
    (heta : 0 < eta)
    (hT2 : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ 1)
    (hY : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) Y‖ ≤
      D *
        (‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ +
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
            ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ +
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
            ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ *
            ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖)) :
    2 * |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmooth (I := I) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2
            (oneMinusConnLapSmooth (I := I) g 0 2 T))).toFun
        (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
      eta * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
        8 * eta⁻¹ * D ^ 2 *
          (‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
            ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 *
              ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2) := by
  let x : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let y : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let q : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖
  let z : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖
  let P : ℝ := y + x * q + x * y * q
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hz : 0 ≤ z := norm_nonneg _
  have hxone : x ≤ 1 := by simpa only [x] using hT2
  have hyq : y ≤ q := by
    dsimp only [y, q]
    exact TensorHilbert.CovariantJet.ccToHs_norm_mono (I := I) (M := M) g 2 (by norm_num) T
  have hPsmall : P ≤ 2 * q + y * q := by
    dsimp only [P]
    have hxq : x * q ≤ q := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hxone hq
    have hxyq : x * y * q ≤ y * q := by
      have hxy : x * y ≤ y := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hxone hy
      exact mul_le_mul_of_nonneg_right hxy hq
    linarith
  have hP2 : P ^ 2 ≤ 8 * (q ^ 2 + y ^ 2 * q ^ 2) := by
    have hP0 : 0 ≤ P := by dsimp only [P]; positivity
    have hs := pow_le_pow_left₀ hP0 hPsmall 2
    nlinarith [hs, sq_nonneg (2 * q - y * q),
      mul_nonneg (sq_nonneg y) (sq_nonneg q)]
  have hpair := oneMinusConnLapSmooth_pair_h5_h3
    (I := I) (M := M) g T Y
  have hraw :
      2 * |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2
            (oneMinusConnLapSmooth (I := I) g 0 2
              (oneMinusConnLapSmooth (I := I) g 0 2 T))).toFun
          (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
        2 * z * (D * P) := by
    calc
      _ ≤ 2 * (z *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) Y‖) :=
        mul_le_mul_of_nonneg_left (by simpa only [z] using hpair) (by norm_num)
      _ ≤ 2 * (z * (D * P)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by simpa only [P, x, y, q] using hY) hz)
          (by norm_num)
      _ = 2 * z * (D * P) := by ring
  have hinv : 0 ≤ eta⁻¹ := inv_nonneg.mpr heta.le
  have hDP2 : (D * P) ^ 2 ≤
      8 * D ^ 2 * (q ^ 2 + y ^ 2 * q ^ 2) := by
    calc
      (D * P) ^ 2 = D ^ 2 * P ^ 2 := by ring
      _ ≤ D ^ 2 * (8 * (q ^ 2 + y ^ 2 * q ^ 2)) :=
        mul_le_mul_of_nonneg_left hP2 (sq_nonneg D)
      _ = 8 * D ^ 2 * (q ^ 2 + y ^ 2 * q ^ 2) := by ring
  have hyoung : 2 * z * (D * P) ≤
      eta * z ^ 2 + eta⁻¹ * (D * P) ^ 2 := by
    have hs := mul_nonneg hinv (sq_nonneg (eta * z - D * P))
    have hexpand : eta⁻¹ * (eta * z - D * P) ^ 2 =
        eta * z ^ 2 - 2 * z * (D * P) + eta⁻¹ * (D * P) ^ 2 := by
      field_simp [ne_of_gt heta]
      ring
    rw [hexpand] at hs
    linarith
  calc
    _ ≤ 2 * z * (D * P) := hraw
    _ ≤ eta * z ^ 2 + eta⁻¹ * (D * P) ^ 2 := hyoung
    _ ≤ eta * z ^ 2 +
        eta⁻¹ * (8 * D ^ 2 * (q ^ 2 + y ^ 2 * q ^ 2)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hDP2 hinv)
    _ = eta * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (5 : ℝ) T‖ ^ 2 +
        8 * eta⁻¹ * D ^ 2 *
          (‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
            ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 *
              ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2) := by
      dsimp only [z, y, q]
      ring
end DifferentialGeometry.Analysis.Estimates

end
