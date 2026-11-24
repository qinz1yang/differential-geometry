module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace Complex

def diskMoebius (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

theorem diskMoebius_eq_zero_iff {a z : ℂ} (h : 1 - conj a * z ≠ 0) :
    diskMoebius a z = 0 ↔ z = a := by
  rw [diskMoebius, div_eq_zero_iff]
  constructor
  · rintro (hzero | hden)
    · exact sub_eq_zero.mp hzero
    · exact absurd hden h
  · intro hza
    exact Or.inl (sub_eq_zero.mpr hza)

theorem diskMoebius_zero_apply (a : ℂ) : diskMoebius a 0 = -a := by
  simp [diskMoebius]

theorem diskMoebius_self (a : ℂ) : diskMoebius a a = 0 := by
  simp [diskMoebius]

theorem diskMoebius_denominator_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj a * z ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have ht : ‖conj a * z‖ < 1 := by
    rw [norm_mul, norm_conj]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hz) ha
  rw [← h, norm_one] at ht
  exact (lt_irrefl 1) ht

theorem one_sub_conj_mul_ofReal_mul_exp_ne_zero {a u : ℂ} (ha : ‖a‖ ≤ 1) (hu : ‖u‖ = 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (φ : ℝ) :
    1 - conj a * (u * ((ρ : ℂ) * exp ((φ : ℂ) * I))) ≠ 0 := by
  intro h0
  rw [sub_eq_zero] at h0
  have hn := congrArg norm h0
  rw [norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_conj, hu,
    _root_.Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hρ0] at hn
  nlinarith [norm_nonneg a]

theorem one_sub_ne_zero_of_norm_lt_one {w : ℂ} (h : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h0
  have : w = 1 := by linear_combination -h0
  rw [this] at h
  simp at h

theorem normSq_diskMoebius_identity (a z : ℂ) :
    normSq (1 - conj a * z) - normSq (z - a) =
      (1 - normSq a) * (1 - normSq z) := by
  simp only [normSq_apply, sub_re, sub_im, one_re, one_im, mul_re, mul_im, conj_re, conj_im]
  ring

theorem norm_diskMoebius_le_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖diskMoebius a z‖ ≤ 1 := by
  have hden := diskMoebius_denominator_ne_zero ha hz
  have ha' : normSq a < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have hz' : normSq z ≤ 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have hi := Complex.normSq_diskMoebius_identity a z
  have hn : normSq (z - a) ≤ normSq (1 - conj a * z) := by nlinarith
  have hsq : normSq (diskMoebius a z) ≤ 1 := by
    rw [diskMoebius, normSq_div, div_le_one (normSq_pos.mpr hden)]
    exact hn
  rw [normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (diskMoebius a z)]

theorem norm_diskMoebius_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖diskMoebius a z‖ < 1 := by
  have hden := diskMoebius_denominator_ne_zero ha hz.le
  have ha' : normSq a < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have hz' : normSq z < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have hi := Complex.normSq_diskMoebius_identity a z
  have hn : normSq (z - a) < normSq (1 - conj a * z) := by nlinarith
  have hsq : normSq (diskMoebius a z) < 1 := by
    rw [diskMoebius, normSq_div, div_lt_one (normSq_pos.mpr hden)]
    exact hn
  rw [normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (diskMoebius a z)]

theorem norm_lt_one_of_norm_diskMoebius_lt_one {a z : ℂ} (ha : ‖a‖ < 1)
    (hne : 1 - conj a * z ≠ 0) (hm : ‖diskMoebius a z‖ < 1) : ‖z‖ < 1 := by
  have h2 : 0 < 1 - normSq a := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg a]
  have h3 : 0 < normSq (1 - conj a * z) := normSq_pos.2 hne
  have hm' : normSq (diskMoebius a z) < 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg (diskMoebius a z)]
  have hpos : normSq (z - a) < normSq (1 - conj a * z) := by
    rw [diskMoebius, normSq_div] at hm'
    exact (div_lt_one h3).mp hm'
  have hi := Complex.normSq_diskMoebius_identity a z
  have h4 : 0 < (1 - normSq a) * (1 - normSq z) := by
    nlinarith
  have h5 : 0 < 1 - normSq z := pos_of_mul_pos_right h4 h2.le
  rw [← Complex.sq_norm] at h5
  nlinarith [norm_nonneg z]

theorem diskMoebius_denominator_re_pos {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    0 < (1 - conj a * z).re := by
  have hnorm : ‖conj a * z‖ < 1 := by
    rw [norm_mul, norm_conj]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hz) ha
  have h := re_le_norm (conj a * z)
  simp only [sub_re, one_re]
  linarith

theorem norm_diskMoebius_eq_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖diskMoebius a z‖ = 1 := by
  have hden := diskMoebius_denominator_ne_zero ha hz.le
  have hz' : normSq z = 1 := by rw [normSq_eq_norm_sq, hz]; norm_num
  have hi := Complex.normSq_diskMoebius_identity a z
  rw [hz'] at hi
  have hn : normSq (z - a) = normSq (1 - conj a * z) := by linarith
  have hsq : normSq (diskMoebius a z) = 1 := by
    rw [diskMoebius, normSq_div, hn, div_self (ne_of_gt (normSq_pos.mpr hden))]
  rw [normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (diskMoebius a z)]

theorem diskMoebius_eq_mul_conj_div {a z : ℂ} (hz : ‖z‖ = 1) :
    diskMoebius a z = z * conj (1 - conj a * z) / (1 - conj a * z) := by
  unfold diskMoebius
  congr 1
  have hc : z * conj z = 1 := by rw [mul_conj, normSq_eq_norm_sq, hz]; norm_num
  simp only [map_sub, map_one, map_mul, conj_conj]
  calc
    z - a = z - a * (z * conj z) := by rw [hc, mul_one]
    _ = z * (1 - a * conj z) := by ring

theorem diskMoebius_neg_apply {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    diskMoebius (-a) (diskMoebius a z) = z := by
  have hden := diskMoebius_denominator_ne_zero ha hz
  have ha' : ‖-a‖ < 1 := by simpa using ha
  have hinv := diskMoebius_denominator_ne_zero ha' (norm_diskMoebius_le_one ha hz)
  unfold diskMoebius at hinv ⊢
  simp only [map_neg, sub_neg_eq_add, neg_mul] at hinv ⊢
  apply (div_eq_iff hinv).mpr
  have hden' : 1 - z * conj a ≠ 0 := by simpa only [mul_comm] using hden
  field_simp [hden, hden']
  ring

theorem hasDerivAt_diskMoebius {a z : ℂ} (hz : 1 - conj a * z ≠ 0) :
    HasDerivAt (diskMoebius a) ((1 - normSq a) / (1 - conj a * z) ^ 2) z := by
  have hn : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
  have hd : HasDerivAt (fun w : ℂ => 1 - conj a * w) (-conj a) z := by
    convert! (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul (conj a)) using 1
    simp
  have h := hn.div hd hz
  convert! h using 1
  rw [← mul_conj a]
  ring

theorem hasDerivAt_const_mul_diskMoebius (η : ℂ) {a z : ℂ} (hz : 1 - conj a * z ≠ 0) :
    HasDerivAt (fun w => η * diskMoebius a w)
      (η * ((1 - normSq a) / (1 - conj a * z) ^ 2)) z :=
  (hasDerivAt_diskMoebius hz).const_mul η

theorem diskMoebius_sub {a z w : ℂ} (hz : 1 - conj a * z ≠ 0) (hw : 1 - conj a * w ≠ 0) :
    diskMoebius a z - diskMoebius a w =
      (1 - normSq a) * (z - w) / ((1 - conj a * z) * (1 - conj a * w)) := by
  unfold diskMoebius
  rw [← mul_conj a]
  have hz' : 1 - z * conj a ≠ 0 := by simpa only [mul_comm] using hz
  have hw' : 1 - w * conj a ≠ 0 := by simpa only [mul_comm] using hw
  field_simp [hz, hw, hz', hw']
  ring

theorem conj_one_sub_conj_mul (v a : ℂ) : conj (1 - conj v * a) = 1 - v * conj a := by
  simp [map_sub, map_mul]

theorem norm_one_sub_mul_conj {v a : ℂ} :
    ‖1 - v * conj a‖ = ‖1 - conj v * a‖ := by
  rw [← Complex.norm_conj]
  simp [map_sub, map_mul]

theorem one_sub_conj_diskMoebius_mul_diskMoebius {v a z : ℂ}
    (ha : 1 - conj v * a ≠ 0) (hz : 1 - conj v * z ≠ 0) :
    1 - conj (diskMoebius v a) * diskMoebius v z =
      (1 - normSq v) * (1 - conj a * z) / ((1 - v * conj a) * (1 - conj v * z)) := by
  have ha' : 1 - v * conj a ≠ 0 := by
    rw [← conj_one_sub_conj_mul]
    exact (map_ne_zero (starRingEnd ℂ)).2 ha
  rw [diskMoebius, diskMoebius, map_div₀, conj_one_sub_conj_mul, eq_div_iff (mul_ne_zero ha' hz),
    normSq_eq_conj_mul_self, sub_mul, one_mul, div_mul_div_comm,
    div_mul_cancel₀ _ (mul_ne_zero ha' hz)]
  simp only [map_sub]
  ring

theorem diskMoebius_cocycle {v a z : ℂ} (hv : normSq v ≠ 1)
    (ha : 1 - conj v * a ≠ 0) (hz : 1 - conj v * z ≠ 0) (haz : 1 - conj a * z ≠ 0) :
    diskMoebius (diskMoebius v a) (diskMoebius v z) =
      diskMoebius a z * ((1 - v * conj a) / (1 - conj v * a)) := by
  have hv' : (1 : ℂ) - (normSq v : ℂ) ≠ 0 := by
    intro h
    apply hv
    exact_mod_cast (sub_eq_zero.1 h).symm
  have ha' : 1 - v * conj a ≠ 0 := by
    rw [← conj_one_sub_conj_mul]
    exact (map_ne_zero (starRingEnd ℂ)).2 ha
  rw [show diskMoebius (diskMoebius v a) (diskMoebius v z) =
      (diskMoebius v z - diskMoebius v a) / (1 - conj (diskMoebius v a) * diskMoebius v z) from rfl,
    diskMoebius_sub hz ha, one_sub_conj_diskMoebius_mul_diskMoebius ha hz, diskMoebius,
    div_div_div_eq, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hz ha) (mul_ne_zero hv' haz))
      (mul_ne_zero haz ha)]
  ring

theorem norm_diskMoebius_cocycle {v a z : ℂ} (hv : normSq v ≠ 1)
    (ha : 1 - conj v * a ≠ 0) (hz : 1 - conj v * z ≠ 0) (haz : 1 - conj a * z ≠ 0) :
    ‖diskMoebius (diskMoebius v a) (diskMoebius v z)‖ = ‖diskMoebius a z‖ := by
  rw [diskMoebius_cocycle hv ha hz haz, norm_mul, norm_div, norm_one_sub_mul_conj,
    div_self (norm_ne_zero_iff.2 ha), mul_one]

theorem diskMoebius_mul_mul {u : ℂ} (hu : ‖u‖ = 1) (a z : ℂ) :
    diskMoebius (u * a) (u * z) = u * diskMoebius a z := by
  have hcu : conj u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have e : 1 - conj (u * a) * (u * z) = 1 - conj a * z := by
    rw [map_mul]
    linear_combination (-(conj a * z)) * hcu
  rw [diskMoebius, diskMoebius, e, ← mul_sub, mul_div_assoc]

theorem diskMoebius_conj_conj (a z : ℂ) :
    diskMoebius (conj a) (conj z) = conj (diskMoebius a z) := by
  simp [diskMoebius, map_div₀, map_sub, map_mul]

theorem norm_diskMoebius_ofReal_conj (t : ℝ) (W : ℂ) :
    ‖diskMoebius (t : ℂ) (conj W)‖ = ‖diskMoebius (t : ℂ) W‖ := by
  have e := diskMoebius_conj_conj (t : ℂ) W
  rw [conj_ofReal] at e
  rw [e, norm_conj]

theorem norm_diskMoebius_comm (a z : ℂ) : ‖diskMoebius a z‖ = ‖diskMoebius z a‖ := by
  rw [diskMoebius, diskMoebius, norm_div, norm_div, ← norm_neg (z - a), neg_sub]
  congr 1
  rw [← Complex.norm_conj (1 - conj z * a)]
  simp [map_sub, map_mul, mul_comm]

theorem one_sub_norm_le_norm_diskMoebius_denominator {a z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - ‖a‖ ≤ ‖1 - conj a * z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (conj a * z)
  rw [norm_one, norm_mul, norm_conj] at h
  have hm := mul_le_of_le_one_right (norm_nonneg a) hz
  linarith

theorem dist_diskMoebius_le {a z w : ℂ} (ha : ‖a‖ < 1)
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    dist (diskMoebius a z) (diskMoebius a w) ≤ (1 + ‖a‖) / (1 - ‖a‖) * dist z w := by
  have hzden := diskMoebius_denominator_ne_zero ha hz
  have hwden := diskMoebius_denominator_ne_zero ha hw
  have hza := one_sub_norm_le_norm_diskMoebius_denominator (a := a) hz
  have hwa := one_sub_norm_le_norm_diskMoebius_denominator (a := a) hw
  have ha0 := norm_nonneg a
  have hp : 0 < 1 - ‖a‖ := sub_pos.mpr ha
  have hs : 0 ≤ 1 - normSq a := by rw [normSq_eq_norm_sq]; nlinarith
  rw [dist_eq_norm, diskMoebius_sub hzden hwden, norm_div, norm_mul, norm_mul,
    ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
    normSq_eq_norm_sq, dist_eq_norm]
  have hd : (1 - ‖a‖)^2 ≤ ‖1 - conj a * z‖ * ‖1 - conj a * w‖ := by
    nlinarith [mul_le_mul hza hwa hp.le (norm_nonneg (1 - conj a * z))]
  calc
    (1 - ‖a‖ ^ 2) * ‖z - w‖ / (‖1 - conj a * z‖ * ‖1 - conj a * w‖) ≤
        (1 - ‖a‖ ^ 2) * ‖z - w‖ / (1 - ‖a‖)^2 :=
      div_le_div_of_nonneg_left (mul_nonneg (by nlinarith) (norm_nonneg _)) (sq_pos_of_pos hp) hd
    _ = (1 + ‖a‖) / (1 - ‖a‖) * ‖z - w‖ := by field_simp; ring

def diskAutomorphism (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1) :
    Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 where
  toFun z := ⟨η * diskMoebius a z, by
    rw [mem_closedBall_zero_iff, norm_mul, hη, one_mul]
    exact norm_diskMoebius_le_one ha (mem_closedBall_zero_iff.mp z.property)⟩
  invFun z := ⟨diskMoebius (-a) (conj η * z), by
    rw [mem_closedBall_zero_iff]
    apply norm_diskMoebius_le_one (by simpa using ha)
    rw [norm_mul, norm_conj, hη, one_mul]
    exact mem_closedBall_zero_iff.mp z.property⟩
  left_inv z := by
    apply Subtype.ext
    dsimp
    have hc : conj η * η = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, hη]; norm_num
    rw [← mul_assoc, hc, one_mul]
    exact diskMoebius_neg_apply ha (mem_closedBall_zero_iff.mp z.property)
  right_inv z := by
    apply Subtype.ext
    dsimp
    have hnorm : ‖conj η * (z : ℂ)‖ ≤ 1 := by
      rw [norm_mul, norm_conj, hη, one_mul]
      exact mem_closedBall_zero_iff.mp z.property
    have hinv := diskMoebius_neg_apply (a := -a) (by simpa using ha) hnorm
    simp only [neg_neg] at hinv
    rw [hinv, ← mul_assoc, mul_conj, normSq_eq_norm_sq, hη]
    norm_num
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_const.mul
    apply Continuous.div
    · exact continuous_subtype_val.sub continuous_const
    · exact continuous_const.sub (continuous_const.mul continuous_subtype_val)
    · intro z
      exact diskMoebius_denominator_ne_zero ha (mem_closedBall_zero_iff.mp z.property)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.div
    · exact (continuous_const.mul continuous_subtype_val).sub continuous_const
    · exact continuous_const.sub
        (continuous_const.mul (continuous_const.mul continuous_subtype_val))
    · intro z
      apply diskMoebius_denominator_ne_zero (by simpa using ha)
      rw [norm_mul, norm_conj, hη, one_mul]
      exact mem_closedBall_zero_iff.mp z.property

theorem coe_diskAutomorphism_apply (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1)
    (z : Metric.closedBall (0 : ℂ) 1) :
    (diskAutomorphism a η ha hη z : ℂ) = η * diskMoebius a z := rfl

theorem lipschitz_diskAutomorphism (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1) :
    LipschitzWith ⟨(1 + ‖a‖) / (1 - ‖a‖), by positivity⟩ (diskAutomorphism a η ha hη) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  change dist (η * diskMoebius a z) (η * diskMoebius a w) ≤ _
  rw [dist_eq_norm, ← mul_sub, norm_mul, hη, one_mul, ← dist_eq_norm]
  exact dist_diskMoebius_le ha (mem_closedBall_zero_iff.mp z.property)
    (mem_closedBall_zero_iff.mp w.property)

theorem lipschitz_diskAutomorphism_symm (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1) :
    LipschitzWith ⟨(1 + ‖a‖) / (1 - ‖a‖), by positivity⟩ (diskAutomorphism a η ha hη).symm := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have hnorm (v : Metric.closedBall (0 : ℂ) 1) : ‖conj η * (v : ℂ)‖ ≤ 1 := by
    rw [norm_mul, norm_conj, hη, one_mul]
    exact mem_closedBall_zero_iff.mp v.property
  have h := dist_diskMoebius_le (a := -a) (by simpa using ha) (hnorm z) (hnorm w)
  change dist (diskMoebius (-a) (conj η * (z : ℂ)))
    (diskMoebius (-a) (conj η * (w : ℂ))) ≤ (1 + ‖a‖) / (1 - ‖a‖) * dist (z : ℂ) (w : ℂ)
  convert! h using 1
  simp only [norm_neg, dist_eq_norm, ← mul_sub, norm_mul, norm_conj, hη, one_mul]

def diskAutomorphismCircle (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1) : Circle ≃ₜ Circle where
  toFun z := ⟨η * diskMoebius a z, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_mul, hη, one_mul]
    exact norm_diskMoebius_eq_one ha (Circle.norm_coe z)⟩
  invFun z := ⟨diskMoebius (-a) (conj η * z), by
    apply mem_sphere_zero_iff_norm.mpr
    apply norm_diskMoebius_eq_one (by simpa using ha)
    rw [norm_mul, norm_conj, hη, Circle.norm_coe, one_mul]⟩
  left_inv z := by
    apply Subtype.ext
    dsimp
    have hc : conj η * η = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, hη]; norm_num
    rw [← mul_assoc, hc, one_mul]
    exact diskMoebius_neg_apply ha (Circle.norm_coe z).le
  right_inv z := by
    apply Subtype.ext
    dsimp
    have hn : ‖conj η * (z : ℂ)‖ ≤ 1 := by rw [norm_mul, norm_conj, hη, Circle.norm_coe, one_mul]
    have hi := diskMoebius_neg_apply (a := -a) (by simpa using ha) hn
    simp only [neg_neg] at hi
    rw [hi, ← mul_assoc, mul_conj, normSq_eq_norm_sq, hη]
    norm_num
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_const.mul
    apply Continuous.div
    · exact continuous_subtype_val.sub continuous_const
    · exact continuous_const.sub (continuous_const.mul continuous_subtype_val)
    · intro z
      exact diskMoebius_denominator_ne_zero ha (Circle.norm_coe z).le
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.div
    · exact (continuous_const.mul continuous_subtype_val).sub continuous_const
    · exact continuous_const.sub
        (continuous_const.mul (continuous_const.mul continuous_subtype_val))
    · intro z
      apply diskMoebius_denominator_ne_zero (by simpa using ha)
      rw [norm_mul, norm_conj, hη, Circle.norm_coe, one_mul]

theorem coe_diskAutomorphismCircle_apply (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1)
    (z : Circle) : (diskAutomorphismCircle a η ha hη z : ℂ) = η * diskMoebius a z := rfl

theorem norm_diskMoebius_mul_exp_lt {v z : ℂ} (hv : ‖v‖ < 1) (hz : ‖z‖ < 1) (t : ℝ) :
    ‖diskMoebius v z * exp ((t : ℂ) * I)‖ < 1 := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact norm_diskMoebius_lt_one hv hz

theorem one_sub_conj_mul_self_ne_zero {a : ℂ} (ha : normSq a ≠ 1) : (1 : ℂ) - conj a * a ≠ 0 := by
  rw [mul_comm, Complex.mul_conj]
  intro h
  apply ha
  have := congrArg Complex.re h
  simp at this
  linarith

theorem diskMoebius_zero (z : ℂ) : diskMoebius 0 z = z := by
  simp [diskMoebius]

theorem diskMoebius_mul_normSq {a z : ℂ} (h : 1 - conj a * z ≠ 0) :
    diskMoebius a z * (normSq (1 - conj a * z) : ℂ) = (z - a) * conj (1 - conj a * z) := by
  rw [diskMoebius, Complex.normSq_eq_conj_mul_self, div_mul_eq_mul_div, mul_div_assoc,
    mul_div_cancel_right₀ _ h]

theorem diskMoebius_im_mul_normSq (a z : ℂ) :
    (diskMoebius a z).im * normSq (1 - conj a * z) = ((z - a) * conj (1 - conj a * z)).im := by
  by_cases h : 1 - conj a * z = 0
  · simp [h]
  · rw [← diskMoebius_mul_normSq h, Complex.mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]

theorem diskMoebius_re_mul_normSq (a z : ℂ) :
    (diskMoebius a z).re * normSq (1 - conj a * z) = ((z - a) * conj (1 - conj a * z)).re := by
  by_cases h : 1 - conj a * z = 0
  · simp [h]
  · rw [← diskMoebius_mul_normSq h, Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]

theorem one_add_conj_mul_diskMoebius {a z : ℂ} (h : 1 - conj a * z ≠ 0) :
    1 + conj a * diskMoebius a z = (1 - normSq a) / (1 - conj a * z) := by
  rw [diskMoebius, Complex.normSq_eq_conj_mul_self]
  field_simp
  ring

theorem diskMoebius_im_ofReal_mul_normSq (t : ℝ) (W : ℂ) :
    (diskMoebius (t : ℂ) W).im * normSq (1 - (t : ℂ) * W) = (1 - t ^ 2) * W.im := by
  have e := diskMoebius_im_mul_normSq (t : ℂ) W
  rw [Complex.conj_ofReal] at e
  rw [e]
  simp only [mul_im, mul_re, sub_re, sub_im, ofReal_re, ofReal_im, conj_re, conj_im, one_re,
    one_im, map_sub, map_one, map_mul, Complex.conj_ofReal]
  ring

theorem diskMoebius_re_ofReal (t : ℝ) (W : ℂ) :
    (diskMoebius (t : ℂ) W).re * normSq (1 - (t : ℂ) * W) =
      (W.re - t) * (1 - t * W.re) - t * W.im ^ 2 := by
  have e := diskMoebius_re_mul_normSq (t : ℂ) W
  rw [Complex.conj_ofReal] at e
  rw [e]
  simp only [mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, conj_re, conj_im, one_re,
    one_im, map_sub, map_one, map_mul, Complex.conj_ofReal]
  ring

theorem diskMoebius_ofReal_neg_conj (t : ℝ) (Z : ℂ) :
    diskMoebius (t : ℂ) (-conj Z) = -conj (diskMoebius (-(t : ℂ)) Z) := by
  simp only [diskMoebius, map_neg, Complex.conj_ofReal, map_div₀, sub_neg_eq_add, neg_mul,
    map_add, map_one, map_mul]
  rw [← neg_div]
  congr 1 <;> ring

theorem norm_diskMoebius_ofReal_neg_conj (t : ℝ) (Z : ℂ) :
    ‖diskMoebius (t : ℂ) (-conj Z)‖ = ‖diskMoebius (-(t : ℂ)) Z‖ := by
  rw [diskMoebius_ofReal_neg_conj, norm_neg, Complex.norm_conj]

theorem diskMoebius_re_ofReal_neg_conj (t : ℝ) (Z : ℂ) :
    (diskMoebius (t : ℂ) (-conj Z)).re = -(diskMoebius (-(t : ℂ)) Z).re := by
  rw [diskMoebius_ofReal_neg_conj, neg_re, Complex.conj_re]

theorem im_exp_mul_diskMoebius (θ τ : ℝ) (Z : ℂ) :
    (-exp ((θ : ℂ) * I) * diskMoebius (τ : ℂ) Z).im * normSq (1 - (τ : ℂ) * Z) =
      (τ * (1 + Z.re ^ 2 + Z.im ^ 2) - Z.re * (1 + τ ^ 2)) * Real.sin θ -
        Z.im * (1 - τ ^ 2) * Real.cos θ := by
  have hrw : (1 : ℂ) - τ * Z = 1 - conj (τ : ℂ) * Z := by rw [Complex.conj_ofReal]
  by_cases h0 : (1 : ℂ) - τ * Z = 0
  · have hτ : τ ≠ 0 := by
      intro ht; rw [ht] at h0; simp at h0
    have hτc : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
    have hZ : Z = 1 / τ := by
      rw [eq_div_iff hτc]
      linear_combination -h0
    have hre : Z.re = 1 / τ := by rw [hZ]; simp
    have him : Z.im = 0 := by rw [hZ]; simp
    rw [h0, map_zero, mul_zero, hre, him]
    field_simp
    ring
  · have e := diskMoebius_mul_normSq (a := (τ : ℂ)) (z := Z) (by rw [← hrw]; exact h0)
    rw [← hrw] at e
    have : (-exp ((θ : ℂ) * I) * diskMoebius (τ : ℂ) Z).im * normSq (1 - (τ : ℂ) * Z) =
        (-exp ((θ : ℂ) * I) * (diskMoebius (τ : ℂ) Z * (normSq (1 - (τ : ℂ) * Z) : ℂ))).im := by
      rw [← mul_assoc, Complex.im_mul_ofReal]
    rw [this, e, Complex.exp_ofReal_mul_I]
    simp only [mul_im, mul_re, neg_re, neg_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im,
      map_sub, map_one, map_mul, Complex.conj_ofReal, conj_re, conj_im, add_re, add_im, one_re,
      one_im]
    ring

theorem im_exp_mul_diskMoebius_neg (θ τ : ℝ) (Z : ℂ) :
    (exp (-((θ : ℂ) * I)) * diskMoebius (-(τ : ℂ)) Z).im * normSq (1 + (τ : ℂ) * Z) =
      Z.im * (1 - τ ^ 2) * Real.cos θ -
        (Z.re * (1 + τ ^ 2) + τ * (1 + Z.re ^ 2 + Z.im ^ 2)) * Real.sin θ := by
  have hrw : (1 : ℂ) + τ * Z = 1 - conj (-(τ : ℂ)) * Z := by
    rw [map_neg, Complex.conj_ofReal]; ring
  by_cases h0 : (1 : ℂ) + τ * Z = 0
  · have hZ : Z = -1 / τ := by
      have hτ : (τ : ℂ) ≠ 0 := by
        intro ht; rw [ht] at h0; simp at h0
      field_simp
      linear_combination h0
    have hre : Z.re = -1 / τ := by rw [hZ]; simp
    have him : Z.im = 0 := by rw [hZ]; simp
    have hτ : τ ≠ 0 := by
      intro ht; rw [ht] at h0; simp at h0
    rw [h0, map_zero, mul_zero, hre, him]
    field_simp
    ring
  · have e := diskMoebius_mul_normSq (a := -(τ : ℂ)) (z := Z) (by rw [← hrw]; exact h0)
    rw [← hrw] at e
    have hexp : exp (-((θ : ℂ) * I)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
      rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    have : (exp (-((θ : ℂ) * I)) * diskMoebius (-(τ : ℂ)) Z).im * normSq (1 + (τ : ℂ) * Z) =
        (exp (-((θ : ℂ) * I)) * (diskMoebius (-(τ : ℂ)) Z * (normSq (1 + (τ : ℂ) * Z) : ℂ))).im := by
      rw [← mul_assoc, Complex.im_mul_ofReal]
    rw [this, e, hexp]
    simp only [mul_im, mul_re, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im, map_add,
      map_one, map_mul, Complex.conj_ofReal, conj_re, conj_im, add_re, add_im, one_re, one_im,
      sub_neg_eq_add]
    ring

theorem diskMoebius_cocycle_neg_ofReal {a b : ℝ} {Z : ℂ} (hb : 1 + (b : ℂ) * Z ≠ 0)
    (hd : (1 + (b : ℂ) * Z) - a * (Z + b) ≠ 0)
    (hc : 1 - (((a - b) / (1 - a * b) : ℝ) : ℂ) * Z ≠ 0) (hab : 1 - a * b ≠ 0) :
    diskMoebius (a : ℂ) (diskMoebius (-(b : ℂ)) Z) =
      diskMoebius (((a - b) / (1 - a * b) : ℝ) : ℂ) Z := by
  have hm : diskMoebius (-(b : ℂ)) Z = (Z + b) / (1 + b * Z) := by
    simp only [diskMoebius, map_neg, Complex.conj_ofReal, sub_neg_eq_add, neg_mul]
  have hW : (Z + b) / (1 + b * Z) * (1 + b * Z) = Z + b := div_mul_cancel₀ _ hb
  rw [hm, diskMoebius, Complex.conj_ofReal]
  set W := (Z + b) / (1 + b * Z) with hWdef
  have h1aW : 1 - (a : ℂ) * W ≠ 0 := by
    intro h0
    apply hd
    linear_combination (1 + (b : ℂ) * Z) * h0 + (a : ℂ) * hW
  rw [div_eq_div_iff h1aW hd |>.mpr (by linear_combination (1 - (a : ℂ) ^ 2) * hW :
    (W - a) * ((1 + (b : ℂ) * Z) - a * (Z + b)) = ((Z + b) - a * (1 + b * Z)) * (1 - a * W))]
  have hab' : (1 : ℂ) - a * b ≠ 0 := by exact_mod_cast hab
  have hcdef : ((((a - b) / (1 - a * b) : ℝ) : ℂ)) * (1 - a * b) = a - b := by
    push_cast
    field_simp
  rw [diskMoebius, Complex.conj_ofReal, div_eq_div_iff hd hc]
  linear_combination (1 - Z ^ 2) * hcdef

theorem norm_diskMoebius_I_sq {k : ℝ} {Z : ℂ} (hk : |k| < 1) (hZ : ‖Z‖ < 1) :
    ‖diskMoebius ((k : ℂ) * I) Z‖ ^ 2 * ((1 - k * Z.im) ^ 2 + (k * Z.re) ^ 2) =
      Z.re ^ 2 + (Z.im - k) ^ 2 := by
  have hk' : ‖(k : ℂ) * I‖ < 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hk
  have hne := diskMoebius_denominator_ne_zero hk' hZ.le
  have hN : normSq (1 - conj ((k : ℂ) * I) * Z) ≠ 0 := normSq_eq_zero.not.2 hne
  have e1 : normSq (1 - conj ((k : ℂ) * I) * Z) = (1 - k * Z.im) ^ 2 + (k * Z.re) ^ 2 := by
    rw [normSq_apply]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, sub_re, sub_im, one_re, one_im,
      mul_re, mul_im, ofReal_re, ofReal_im, neg_re, neg_im, I_re, I_im]
    ring
  have hsq : normSq (diskMoebius ((k : ℂ) * I) Z) * normSq (1 - conj ((k : ℂ) * I) * Z) =
      normSq (Z - (k : ℂ) * I) := by
    rw [diskMoebius, map_div₀, div_mul_cancel₀ _ hN]
  have e2 : normSq (Z - (k : ℂ) * I) = Z.re ^ 2 + (Z.im - k) ^ 2 := by
    rw [normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  rw [Complex.sq_norm, ← e1, hsq, e2]

theorem norm_diskMoebius_ofReal_sq {t : ℝ} {W : ℂ} (h : 1 - (t : ℂ) * W ≠ 0) :
    ‖diskMoebius (t : ℂ) W‖ ^ 2 * ((1 - t * W.re) ^ 2 + t ^ 2 * W.im ^ 2) =
      (W.re - t) ^ 2 + W.im ^ 2 := by
  have hN : normSq (1 - (t : ℂ) * W) ≠ 0 := normSq_eq_zero.not.2 h
  have hsq : normSq (diskMoebius (t : ℂ) W) * normSq (1 - (t : ℂ) * W) =
      normSq (W - (t : ℂ)) := by
    rw [diskMoebius, map_div₀, Complex.conj_ofReal, div_mul_cancel₀ _ hN]
  have eN : normSq (1 - (t : ℂ) * W) = (1 - t * W.re) ^ 2 + t ^ 2 * W.im ^ 2 := by
    rw [normSq_apply]
    simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
      sub_zero, zero_sub]
    ring
  have eW : normSq (W - (t : ℂ)) = (W.re - t) ^ 2 + W.im ^ 2 := by
    rw [normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    ring
  rw [Complex.sq_norm, ← eN, hsq, eW]

theorem norm_diskMoebius_mul_one_add_norm_le {τ : ℝ} {Z : ℂ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hZ : ‖Z‖ < 1) :
    ‖diskMoebius (τ : ℂ) Z‖ * (1 + τ * ‖Z‖) ≤ τ + ‖Z‖ := by
  have hXr := Complex.abs_re_le_norm Z
  rw [abs_le] at hXr
  have hD0 : 0 < 1 - τ * Z.re := by nlinarith [norm_nonneg Z]
  have hne : 1 - (τ : ℂ) * Z ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      zero_re] at this
    linarith only [this, hD0]
  have hsq := norm_diskMoebius_ofReal_sq hne
  have hr : ‖Z‖ ^ 2 = Z.re ^ 2 + Z.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; ring
  have hD : 0 < (1 - τ * Z.re) ^ 2 + τ ^ 2 * Z.im ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos hD0 2) (mul_nonneg (sq_nonneg τ) (sq_nonneg Z.im))
  have hid : (τ + ‖Z‖) ^ 2 * ((1 - τ * Z.re) ^ 2 + τ ^ 2 * Z.im ^ 2) -
      ((Z.re - τ) ^ 2 + Z.im ^ 2) * (1 + τ * ‖Z‖) ^ 2 =
        (1 - τ ^ 2) * (1 - ‖Z‖ ^ 2) * (2 * τ * (‖Z‖ + Z.re)) := by
    have hzi : Z.im ^ 2 = ‖Z‖ ^ 2 - Z.re ^ 2 := by linarith only [hr]
    rw [hzi]; ring
  have hnn : 0 ≤ (1 - τ ^ 2) * (1 - ‖Z‖ ^ 2) * (2 * τ * (‖Z‖ + Z.re)) := by
    have h1 : 0 ≤ 1 - τ ^ 2 := by nlinarith only [hτ0, hτ1]
    have h2 : 0 ≤ 1 - ‖Z‖ ^ 2 := by nlinarith only [hZ, norm_nonneg Z]
    have h3 : 0 ≤ 2 * τ * (‖Z‖ + Z.re) :=
      mul_nonneg (mul_nonneg (by norm_num) hτ0) (by linarith only [hXr.1])
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have e2 : (‖diskMoebius (τ : ℂ) Z‖ * (1 + τ * ‖Z‖)) ^ 2 *
      ((1 - τ * Z.re) ^ 2 + τ ^ 2 * Z.im ^ 2) =
      ((Z.re - τ) ^ 2 + Z.im ^ 2) * (1 + τ * ‖Z‖) ^ 2 := by
    rw [← hsq]; ring
  have key : (‖diskMoebius (τ : ℂ) Z‖ * (1 + τ * ‖Z‖)) ^ 2 ≤ (τ + ‖Z‖) ^ 2 := by
    have : (‖diskMoebius (τ : ℂ) Z‖ * (1 + τ * ‖Z‖)) ^ 2 *
        ((1 - τ * Z.re) ^ 2 + τ ^ 2 * Z.im ^ 2) ≤
        (τ + ‖Z‖) ^ 2 * ((1 - τ * Z.re) ^ 2 + τ ^ 2 * Z.im ^ 2) := by
      linarith only [e2, hid, hnn]
    exact le_of_mul_le_mul_right this hD
  have h0 : 0 ≤ τ + ‖Z‖ := add_nonneg hτ0 (norm_nonneg Z)
  exact le_of_pow_le_pow_left₀ two_ne_zero h0 key

theorem im_diskMoebius_div_one_sub_normSq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {W : ℂ}
    (hW : ‖W‖ < 1) :
    2 * (diskMoebius (t : ℂ) W).im / (1 - normSq (diskMoebius (t : ℂ) W)) =
      2 * W.im / (1 - normSq W) := by
  have htabs : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht1
  have hne := diskMoebius_denominator_ne_zero htabs hW.le
  rw [Complex.conj_ofReal] at hne
  have hN : normSq (1 - (t : ℂ) * W) ≠ 0 := normSq_eq_zero.not.2 hne
  have him := diskMoebius_im_ofReal_mul_normSq t W
  have hsq : normSq (diskMoebius (t : ℂ) W) * normSq (1 - (t : ℂ) * W) =
      normSq (W - (t : ℂ)) := by
    rw [diskMoebius, map_div₀, Complex.conj_ofReal, div_mul_cancel₀ _ hN]
  have hnum : 1 - normSq (diskMoebius (t : ℂ) W) =
      (1 - normSq (t : ℂ)) * (1 - normSq W) / normSq (1 - (t : ℂ) * W) := by
    rw [eq_div_iff hN, sub_mul, hsq, one_mul]
    have h := normSq_diskMoebius_identity (t : ℂ) W
    rw [Complex.conj_ofReal] at h
    exact h
  have him' : (diskMoebius (t : ℂ) W).im =
      (1 - t ^ 2) * W.im / normSq (1 - (t : ℂ) * W) := by
    rw [eq_div_iff hN]
    linear_combination him
  have hW2 : 1 - normSq W ≠ 0 := by
    have h : normSq W < 1 := by
      rw [← Complex.sq_norm]
      nlinarith [norm_nonneg W]
    linarith
  have ht2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  rw [hnum, him', normSq_ofReal]
  field_simp

end Complex

end
