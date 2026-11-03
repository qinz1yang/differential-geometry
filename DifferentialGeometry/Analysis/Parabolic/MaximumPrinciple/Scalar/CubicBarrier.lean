module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


def cubicReaction (c0 a : Real) : Real :=
  c0 * (a * Real.sqrt a)

def cubicBarrier (c0 Q0 t : Real) : Real :=
  Q0 ^ 2 / ((1 - c0 * Q0 * t / 2) * (1 - c0 * Q0 * t / 2))

def cubicDoublingTime (c0 Q0 : Real) : Real :=
  1 / (c0 * Q0)

private theorem cube_sub_le_of_le
    {r p q : Real} (hq0 : 0 ≤ q) (hqp : q ≤ p) (hpr : p ≤ r) :
    p * p * p - q * q * q ≤ 3 * r * (p * p - q * q) := by
  have hp0 : (0 : Real) ≤ p := le_trans hq0 hqp
  have hpq : (0 : Real) ≤ p - q := sub_nonneg.mpr hqp
  have hqq : q * q ≤ p * p := mul_le_mul hqp hqp hq0 hp0
  have hpq0 : (0 : Real) ≤ p + q := by linarith
  have h1 : 3 * p * (p + q) ≤ 3 * r * (p + q) := by
    linarith [mul_nonneg hpq0 (sub_nonneg.mpr hpr)]
  have h2 : p * p + p * q + q * q ≤ 3 * p * (p + q) := by
    linarith [mul_nonneg hp0 hq0, mul_self_nonneg p]
  have hkey : p * p + p * q + q * q ≤ 3 * r * (p + q) := by linarith
  calc
    p * p * p - q * q * q = (p - q) * (p * p + p * q + q * q) := by ring
    _ ≤ (p - q) * (3 * r * (p + q)) := mul_le_mul_of_nonneg_left hkey hpq
    _ = 3 * r * (p * p - q * q) := by ring

private theorem mul_sqrt_self_le_of_le {a b : Real} (hba : b ≤ a) :
    b * Real.sqrt b ≤ a * Real.sqrt a := by
  rcases le_total a 0 with ha | ha
  · have hb : b ≤ 0 := le_trans hba ha
    rw [Real.sqrt_eq_zero_of_nonpos ha, Real.sqrt_eq_zero_of_nonpos hb]
    simp
  · rcases le_total b 0 with hb | hb
    · rw [Real.sqrt_eq_zero_of_nonpos hb]
      have hnn : (0 : Real) ≤ a * Real.sqrt a :=
        mul_nonneg ha (Real.sqrt_nonneg a)
      linarith
    · exact mul_le_mul hba (Real.sqrt_le_sqrt hba) (Real.sqrt_nonneg b) ha

private theorem mul_sqrt_self_sub_le
    {R a b : Real} (hba : b ≤ a) (haR : a ≤ R) :
    a * Real.sqrt a - b * Real.sqrt b ≤ 3 * Real.sqrt R * (a - b) := by
  have hsR : (0 : Real) ≤ Real.sqrt R := Real.sqrt_nonneg R
  rcases le_total a 0 with ha | ha
  · have hb : b ≤ 0 := le_trans hba ha
    rw [Real.sqrt_eq_zero_of_nonpos ha, Real.sqrt_eq_zero_of_nonpos hb]
    have hnn : (0 : Real) ≤ 3 * Real.sqrt R * (a - b) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · have hsa : Real.sqrt a ≤ Real.sqrt R := Real.sqrt_le_sqrt haR
    rcases le_total b 0 with hb | hb
    · rw [Real.sqrt_eq_zero_of_nonpos hb]
      have h1 : a * Real.sqrt a ≤ a * Real.sqrt R :=
        mul_le_mul_of_nonneg_left hsa ha
      have h2 : a * Real.sqrt R ≤ 3 * Real.sqrt R * (a - b) := by
        linarith [mul_nonneg hsR (by linarith : (0 : Real) ≤ 2 * a - 3 * b)]
      linarith
    · have hpa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha
      have hpb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb
      have hsab : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hba
      have hcube := cube_sub_le_of_le (r := Real.sqrt R)
        (Real.sqrt_nonneg b) hsab hsa
      rw [hpa, hpb] at hcube
      exact hcube

theorem cubicReaction_monotone
    {c0 : Real} (hc0 : 0 ≤ c0) {a b : Real} (hba : b ≤ a) :
    cubicReaction c0 b ≤ cubicReaction c0 a := by
  unfold cubicReaction
  exact mul_le_mul_of_nonneg_left (mul_sqrt_self_le_of_le hba) hc0

theorem lipschitzOnWith_cubicReaction
    {c0 R : Real} (hc0 : 0 ≤ c0) :
    LipschitzOnWith (Real.toNNReal (3 * c0 * Real.sqrt R))
      (fun a : Real => cubicReaction c0 a) (Set.Iic R) := by
  have hcoe : ((Real.toNNReal (3 * c0 * Real.sqrt R) : NNReal) : Real) =
      3 * c0 * Real.sqrt R :=
    Real.coe_toNNReal _ (by positivity)
  have key : ∀ p q : Real, q ≤ p → p ≤ R →
      cubicReaction c0 p - cubicReaction c0 q ≤
        3 * c0 * Real.sqrt R * (p - q) := by
    intro p q hqp hpR
    have h := mul_sqrt_self_sub_le hqp hpR
    have h2 : c0 * (p * Real.sqrt p - q * Real.sqrt q) ≤
        c0 * (3 * Real.sqrt R * (p - q)) := mul_le_mul_of_nonneg_left h hc0
    unfold cubicReaction
    nlinarith [h2]
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a ha b hb
  have ha' : a ≤ R := ha
  have hb' : b ≤ R := hb
  rw [Real.dist_eq, Real.dist_eq, hcoe]
  rcases le_total b a with hab | hab
  · have h1 := key a b hab ha'
    have h2 := cubicReaction_monotone hc0 hab
    rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr hab)]
    exact h1
  · have h1 := key b a hab hb'
    have h2 := cubicReaction_monotone hc0 hab
    rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith

theorem cubicBarrier_zero (c0 Q0 : Real) :
    cubicBarrier c0 Q0 0 = Q0 ^ 2 := by
  unfold cubicBarrier
  norm_num

theorem cubicDoublingTime_mul_le_one
    {c0 Q0 t : Real} (hc0 : 0 < c0) (hQ0 : 0 < Q0)
    (ht : t ≤ cubicDoublingTime c0 Q0) :
    c0 * Q0 * t ≤ 1 := by
  have hc0' : c0 ≠ 0 := ne_of_gt hc0
  have hQ0' : Q0 ≠ 0 := ne_of_gt hQ0
  have hpos : (0 : Real) < c0 * Q0 := mul_pos hc0 hQ0
  have hmul : c0 * Q0 * t ≤ c0 * Q0 * cubicDoublingTime c0 Q0 :=
    mul_le_mul_of_nonneg_left ht (le_of_lt hpos)
  have heq : c0 * Q0 * cubicDoublingTime c0 Q0 = 1 := by
    unfold cubicDoublingTime
    field_simp
  linarith [heq.symm.le, heq.le]

theorem cubicBarrier_denominator_pos
    {c0 Q0 t : Real} (hc0 : 0 < c0) (hQ0 : 0 < Q0)
    (ht : t ≤ cubicDoublingTime c0 Q0) :
    (1 : Real) / 2 ≤ 1 - c0 * Q0 * t / 2 :=
  by linarith [cubicDoublingTime_mul_le_one hc0 hQ0 ht]

theorem cubicBarrier_hasDerivWithinAt
    (s : Set Real) {c0 Q0 t : Real} (hc0 : 0 < c0) (hQ0 : 0 < Q0)
    (ht : t ≤ cubicDoublingTime c0 Q0) :
    HasDerivWithinAt (cubicBarrier c0 Q0)
      (cubicReaction c0 (cubicBarrier c0 Q0 t)) s t := by
  have hhalf : (1 : Real) / 2 ≤ 1 - c0 * Q0 * t / 2 :=
    cubicBarrier_denominator_pos hc0 hQ0 ht
  have hwpos : (0 : Real) < 1 - c0 * Q0 * t / 2 := by linarith
  have hwne : (1 - c0 * Q0 * t / 2) ≠ 0 := ne_of_gt hwpos
  have hlin : HasDerivAt (fun r : Real => 1 - c0 * Q0 * r / 2) (-(c0 * Q0 / 2)) t := by
    have h1 : HasDerivAt (fun r : Real => c0 * Q0 * r / 2) (c0 * Q0 / 2) t := by
      simpa using ((hasDerivAt_id t).const_mul (c0 * Q0)).div_const 2
    simpa using h1.const_sub 1
  have hden : HasDerivAt
      (fun r : Real => (1 - c0 * Q0 * r / 2) * (1 - c0 * Q0 * r / 2))
      (-(c0 * Q0 / 2) * (1 - c0 * Q0 * t / 2) +
        (1 - c0 * Q0 * t / 2) * -(c0 * Q0 / 2)) t := hlin.mul hlin
  have hnum : HasDerivAt (fun _ : Real => Q0 ^ 2) 0 t := hasDerivAt_const t (Q0 ^ 2)
  have hquot : HasDerivAt
      (fun r : Real => Q0 ^ 2 / ((1 - c0 * Q0 * r / 2) * (1 - c0 * Q0 * r / 2)))
      ((0 * ((1 - c0 * Q0 * t / 2) * (1 - c0 * Q0 * t / 2)) -
          Q0 ^ 2 * (-(c0 * Q0 / 2) * (1 - c0 * Q0 * t / 2) +
            (1 - c0 * Q0 * t / 2) * -(c0 * Q0 / 2))) /
        ((1 - c0 * Q0 * t / 2) * (1 - c0 * Q0 * t / 2)) ^ 2) t :=
    hnum.div hden (mul_ne_zero hwne hwne)
  have hsqrt : Real.sqrt (cubicBarrier c0 Q0 t) =
      Q0 / (1 - c0 * Q0 * t / 2) := by
    have hrw : cubicBarrier c0 Q0 t = (Q0 / (1 - c0 * Q0 * t / 2)) ^ 2 := by
      unfold cubicBarrier
      rw [div_pow, pow_two (1 - c0 * Q0 * t / 2)]
    rw [hrw, Real.sqrt_sq (le_of_lt (div_pos hQ0 hwpos))]
  have hvalue :
      ((0 * ((1 - c0 * Q0 * t / 2) * (1 - c0 * Q0 * t / 2)) -
          Q0 ^ 2 * (-(c0 * Q0 / 2) * (1 - c0 * Q0 * t / 2) +
            (1 - c0 * Q0 * t / 2) * -(c0 * Q0 / 2))) /
        ((1 - c0 * Q0 * t / 2) * (1 - c0 * Q0 * t / 2)) ^ 2) =
      cubicReaction c0 (cubicBarrier c0 Q0 t) := by
    unfold cubicReaction
    rw [hsqrt]
    unfold cubicBarrier
    field_simp
    ring
  have hfinal : HasDerivWithinAt
      (fun r : Real => Q0 ^ 2 / ((1 - c0 * Q0 * r / 2) * (1 - c0 * Q0 * r / 2)))
      (cubicReaction c0 (cubicBarrier c0 Q0 t)) s t := by
    rw [← hvalue]
    exact hquot.hasDerivWithinAt
  exact hfinal

theorem cubicBarrier_continuousOn
    {c0 Q0 T : Real} (hc0 : 0 < c0) (hQ0 : 0 < Q0)
    (hT : T ≤ cubicDoublingTime c0 Q0) :
    ContinuousOn (cubicBarrier c0 Q0) (Set.Icc 0 T) := by
  intro t ht
  exact (cubicBarrier_hasDerivWithinAt (Set.Icc 0 T) hc0 hQ0
    (le_trans ht.2 hT)).continuousWithinAt

theorem cubicBarrier_le_four_mul_sq
    {c0 Q0 t : Real} (hc0 : 0 < c0) (hQ0 : 0 < Q0)
    (ht : t ≤ cubicDoublingTime c0 Q0) :
    cubicBarrier c0 Q0 t ≤ 4 * Q0 ^ 2 := by
  have hhalf : (1 : Real) / 2 ≤ 1 - c0 * Q0 * t / 2 :=
    cubicBarrier_denominator_pos hc0 hQ0 ht
  have hwpos : (0 : Real) < 1 - c0 * Q0 * t / 2 := by linarith
  have hprodpos : (0 : Real) <
      (1 - c0 * Q0 * t / 2) * (1 - c0 * Q0 * t / 2) := mul_pos hwpos hwpos
  have hsq : (1 : Real) / 4 ≤ (1 - c0 * Q0 * t / 2) * (1 - c0 * Q0 * t / 2) := by
    nlinarith
  have hQsq : (0 : Real) ≤ Q0 ^ 2 := sq_nonneg Q0
  unfold cubicBarrier
  rw [div_le_iff₀ hprodpos]
  nlinarith [mul_nonneg (by linarith : (0 : Real) ≤ 4 * Q0 ^ 2)
    (by linarith : (0 : Real) ≤
      (1 - c0 * Q0 * t / 2) * (1 - c0 * Q0 * t / 2) - 1 / 4)]


theorem heat_subsolution_le_of_cubic_reaction
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    {c0 Q0 T : Real} (hc0 : 0 < c0) (hQ0 : 0 < Q0)
    (hT0 : 0 ≤ T) (hTspan : T ≤ cubicDoublingTime c0 Q0)
    (u : Real -> M -> Real)
    (hsub : IsHeatPotSubsolutionOn (RealTimeInterval.closed 0 T hT0) G
      (fun t x => c0 * Real.sqrt (u t x)) u)
    (hinit : ∀ x : M, u 0 x ≤ Q0 ^ 2) :
    ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M,
      u t x ≤ cubicBarrier c0 Q0 t := by
  classical
  have hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) T) := hsub.jointCont
  have hc_cont : ContinuousOn (cubicBarrier c0 Q0) (Set.Icc 0 T) :=
    cubicBarrier_continuousOn hc0 hQ0 hTspan
  have hvs : IsCompact
      (scalarWeakMaximumPrincipleValueSet (M := M) T u (cubicBarrier c0 Q0)) :=
    scalarWeakMaximumPrincipleValueSet_isCompact (M := M) T u
      (cubicBarrier c0 Q0) hu_cont hc_cont
  obtain ⟨R, hR⟩ := hvs.bddAbove
  have hsubset :
      scalarWeakMaximumPrincipleValueSet (M := M) T u (cubicBarrier c0 Q0) ⊆
        Set.Iic R := fun a ha => hR ha
  have hlip : ∀ t : Real, t ∈ Set.Icc 0 T ->
      LipschitzOnWith (Real.toNNReal (3 * c0 * Real.sqrt R))
        (fun a : Real => cubicReaction c0 a)
        (scalarWeakMaximumPrincipleValueSet (M := M) T u
          (cubicBarrier c0 Q0)) := by
    intro t _
    exact (lipschitzOnWith_cubicReaction (le_of_lt hc0)).mono hsubset
  have hc_time : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t ->
      DifferentiableWithinAt Real (cubicBarrier c0 Q0) (Set.Icc 0 T) t := by
    intro t ht _
    exact (cubicBarrier_hasDerivWithinAt (Set.Icc 0 T) hc0 hQ0
      (le_trans ht.2 hTspan)).differentiableWithinAt
  have hF_ge : ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M,
      (fun t x => c0 * Real.sqrt (u t x)) t x * u t x ≤
        (fun a _t : Real => cubicReaction c0 a) (u t x) t := by
    intro t _ x
    unfold cubicReaction
    exact le_of_eq (by ring)
  have hode : ∀ t : Real, t ∈ Set.Icc 0 T -> 0 < t ->
      derivWithin (cubicBarrier c0 Q0) (Set.Icc 0 T) t =
        (fun a _t : Real => cubicReaction c0 a)
          (cubicBarrier c0 Q0 t) t := by
    intro t ht htpos
    have hTpos : (0 : Real) < T := lt_of_lt_of_le htpos ht.2
    exact (cubicBarrier_hasDerivWithinAt (Set.Icc 0 T) hc0 hQ0
      (le_trans ht.2 hTspan)).derivWithin ((uniqueDiffOn_Icc hTpos) t ht)
  have hinit' : ∀ x : M, u 0 x ≤ cubicBarrier c0 Q0 0 := by
    intro x
    rw [cubicBarrier_zero]
    exact hinit x
  exact scalar_weak_maximum_principle_ode_compare_subsolution_of_heat_pot
    (I := I) G T hT0 u (cubicBarrier c0 Q0)
    (fun a _t : Real => cubicReaction c0 a)
    (Real.toNNReal (3 * c0 * Real.sqrt R))
    (fun t x => c0 * Real.sqrt (u t x)) hsub hc_cont hc_time hF_ge hode hinit' hlip


end DifferentialGeometry.Analysis.Parabolic
