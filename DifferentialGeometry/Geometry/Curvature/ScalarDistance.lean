import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Distance.Path

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def localScalarPinching (g : SmoothRiemannianMetric I M) (C2 : ℝ) (x : M) : Prop :=
  ∀ z ∈ riemannianBallOf (I := I) g x (Real.sqrt (metricScalarAt g x))⁻¹,
    C2⁻¹ * metricScalarAt g x ≤ metricScalarAt g z ∧
      metricScalarAt g z ≤ C2 * metricScalarAt g x

private theorem sum_range_succ_inv_sqrt_pow (C2 : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Real.sqrt C2 ^ k)⁻¹ =
      (Real.sqrt C2)⁻¹ * ∑ k ∈ Finset.range n, (Real.sqrt C2 ^ k)⁻¹ + 1 := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ, mul_inv, pow_zero, inv_one]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem one_le_sum_range_inv_sqrt_pow (C2 : ℝ) {n : ℕ} (hn : 0 < n) :
    1 ≤ ∑ k ∈ Finset.range n, (Real.sqrt C2 ^ k)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add, sum_range_succ_inv_sqrt_pow]
  have : 0 ≤ (Real.sqrt C2)⁻¹ * ∑ k ∈ Finset.range m, (Real.sqrt C2 ^ k)⁻¹ :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun k _ => inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) k))
  linarith

private theorem exists_le_sum_range_inv_sqrt_pow {C2 A : ℝ} (hC2 : 1 ≤ C2)
    (hA : A * (Real.sqrt C2 - 1) < Real.sqrt C2) :
    ∃ n : ℕ, A ≤ ∑ k ∈ Finset.range n, (Real.sqrt C2 ^ k)⁻¹ := by
  have hs : 1 ≤ Real.sqrt C2 := Real.one_le_sqrt.mpr hC2
  rcases hs.eq_or_lt with heq | hlt
  · obtain ⟨n, hn⟩ := exists_nat_ge A
    refine ⟨n, ?_⟩
    rw [← heq]
    simpa using hn
  · set s := Real.sqrt C2 with hsdef
    have hs0 : 0 < s := zero_lt_one.trans hlt
    set r := s⁻¹ with hr
    have hr0 : 0 ≤ r := inv_nonneg.mpr hs0.le
    have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hlt
    have hAr : A * (1 - r) < 1 := by
      have h1 : A * (1 - r) = (A * (s - 1)) / s := by
        rw [hr]
        field_simp
      rw [h1, div_lt_one hs0]
      exact hA
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hAr) hr1
    refine ⟨n, ?_⟩
    have hsum : ∑ k ∈ Finset.range n, (s ^ k)⁻¹ = (1 - r ^ n) / (1 - r) := by
      have hgeom := geom_sum_eq hr1.ne n
      have hrew : ∑ k ∈ Finset.range n, (s ^ k)⁻¹ = ∑ k ∈ Finset.range n, r ^ k :=
        Finset.sum_congr rfl fun k _ => by rw [hr, inv_pow]
      rw [hrew, hgeom]
      have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
      have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
      field_simp
      ring
    rw [hsum, le_div_iff₀ (sub_pos.mpr hr1)]
    linarith

theorem scalar_bounds_of_riemannianEDistOf_lt_of_local_scalar_pinching [T2Space M]
    {g : SmoothRiemannianMetric I M} {q C2 : ℝ} (hq : 0 ≤ q) (hC2 : 1 ≤ C2)
    (hpinch : ∀ x, q < metricScalarAt g x → localScalarPinching (I := I) g C2 x) :
    ∀ (n : ℕ) {y z : M}, C2 ^ n * q < metricScalarAt g y →
      riemannianEDistOf (I := I) g y z < ENNReal.ofReal
        ((∑ k ∈ Finset.range n, (Real.sqrt C2 ^ k)⁻¹) / Real.sqrt (metricScalarAt g y)) →
      (C2 ^ n)⁻¹ * metricScalarAt g y ≤ metricScalarAt g z ∧
        metricScalarAt g z ≤ C2 ^ n * metricScalarAt g y := by
  intro n
  induction n with
  | zero =>
    intro y z _ hz
    simp at hz
  | succ n ih =>
    intro y z hy hz
    have hqy : q < metricScalarAt g y :=
      (le_mul_of_one_le_left hq (one_le_pow₀ hC2)).trans_lt hy
    have hRy : 0 < metricScalarAt g y := hq.trans_lt hqy
    have hC2pos : 0 < C2 := zero_lt_one.trans_le hC2
    have hs : 0 < Real.sqrt C2 := Real.sqrt_pos.mpr hC2pos
    have hsy : 0 < Real.sqrt (metricScalarAt g y) := Real.sqrt_pos.mpr hRy
    rw [sum_range_succ_inv_sqrt_pow] at hz
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have hz' : z ∈ riemannianBallOf (I := I) g y (Real.sqrt (metricScalarAt g y))⁻¹ := by
        change riemannianEDistOf (I := I) g y z < _
        simpa using hz
      simpa using hpinch y hqy z hz'
    · set S := ∑ k ∈ Finset.range n, (Real.sqrt C2 ^ k)⁻¹ with hS
      have hS1 : 1 ≤ S := one_le_sum_range_inv_sqrt_pow C2 hn
      have hr₂ : 0 < (Real.sqrt C2)⁻¹ * S / Real.sqrt (metricScalarAt g y) :=
        div_pos (mul_pos (inv_pos.mpr hs) (zero_lt_one.trans_le hS1)) hsy
      have hsplit : ((Real.sqrt C2)⁻¹ * S + 1) / Real.sqrt (metricScalarAt g y) =
          (Real.sqrt (metricScalarAt g y))⁻¹ +
            (Real.sqrt C2)⁻¹ * S / Real.sqrt (metricScalarAt g y) := by
        field_simp
        ring
      rw [hsplit] at hz
      obtain ⟨w, hyw, hwz⟩ :=
        exists_riemannianEDistOf_lt_of_lt_add g (inv_pos.mpr hsy) hr₂ hz
      obtain ⟨hwl, hwu⟩ := hpinch y hqy w hyw
      have hqw : C2 ^ n * q < metricScalarAt g w := by
        have h1 : C2 ^ n * q = C2⁻¹ * (C2 ^ (n + 1) * q) := by
          rw [pow_succ]
          field_simp
        rw [h1]
        exact (mul_lt_mul_of_pos_left hy (inv_pos.mpr hC2pos)).trans_le hwl
      have hRw : 0 < metricScalarAt g w := (mul_nonneg (pow_nonneg hC2pos.le n) hq).trans_lt hqw
      have hsw : 0 < Real.sqrt (metricScalarAt g w) := Real.sqrt_pos.mpr hRw
      have hradius : (Real.sqrt C2)⁻¹ * S / Real.sqrt (metricScalarAt g y) ≤
          S / Real.sqrt (metricScalarAt g w) := by
        have hsq : Real.sqrt (metricScalarAt g w) ≤
            Real.sqrt C2 * Real.sqrt (metricScalarAt g y) := by
          rw [← Real.sqrt_mul hC2pos.le]
          exact Real.sqrt_le_sqrt hwu
        rw [mul_div_assoc, inv_mul_eq_div, div_div, div_le_div_iff_of_pos_left
          (zero_lt_one.trans_le hS1) (mul_pos hsy hs) hsw, mul_comm]
        exact hsq
      obtain ⟨hzl, hzu⟩ := ih hqw (hwz.trans_le (ENNReal.ofReal_le_ofReal hradius))
      have hpow : (0 : ℝ) < C2 ^ n := pow_pos hC2pos n
      constructor
      · calc
          (C2 ^ (n + 1))⁻¹ * metricScalarAt g y =
              (C2 ^ n)⁻¹ * (C2⁻¹ * metricScalarAt g y) := by
            rw [pow_succ, mul_inv, mul_assoc]
          _ ≤ (C2 ^ n)⁻¹ * metricScalarAt g w :=
            mul_le_mul_of_nonneg_left hwl (inv_nonneg.mpr hpow.le)
          _ ≤ _ := hzl
      · calc
          metricScalarAt g z ≤ C2 ^ n * metricScalarAt g w := hzu
          _ ≤ C2 ^ n * (C2 * metricScalarAt g y) := mul_le_mul_of_nonneg_left hwu hpow.le
          _ = C2 ^ (n + 1) * metricScalarAt g y := by rw [pow_succ, mul_assoc]

theorem exists_scalar_bound_at_distance_of_local_scalar_pinching {C2 A : ℝ} (hC2 : 1 ≤ C2)
    (hA : A * (Real.sqrt C2 - 1) < Real.sqrt C2) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [T2Space M] (g : SmoothRiemannianMetric I M) (q : ℝ), 0 ≤ q →
      (∀ x : M, q < metricScalarAt g x → localScalarPinching (I := I) g C2 x) →
      ∀ y : M, Q * q < metricScalarAt g y →
      ∀ z ∈ riemannianBallOf (I := I) g y (A / Real.sqrt (metricScalarAt g y)),
        Q⁻¹ * metricScalarAt g y ≤ metricScalarAt g z ∧
          metricScalarAt g z ≤ Q * metricScalarAt g y := by
  obtain ⟨n, hn⟩ := exists_le_sum_range_inv_sqrt_pow hC2 hA
  refine ⟨C2 ^ n, one_le_pow₀ hC2, ?_⟩
  intro M _ _ _ _ g q hq hpinch y hy z hz
  exact scalar_bounds_of_riemannianEDistOf_lt_of_local_scalar_pinching hq hC2 hpinch n hy
    (hz.trans_le (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hn (Real.sqrt_nonneg _))))

end DifferentialGeometry.Geometry.Curvature
