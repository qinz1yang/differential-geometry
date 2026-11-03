module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Instances.Sign
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Data.Set.Card
public import DifferentialGeometry.Topology.LocalDegree.ComplexPower
public import DifferentialGeometry.Topology.LocalDegree.ComplexPowerCovering

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Topology.Covering

open DifferentialGeometry.LocalDegree

theorem exists_nsheeted_covering_of_complex_power_expansion
    {F : ℂ → ℂ} {a : ℂ} {n : ℕ} {C R0 : ℝ}
    (hn : 0 < n) (hR0 : 0 < R0) (hC : 0 ≤ C)
    (hF : ContDiffOn ℝ 1 F (Metric.ball a R0))
    (hreg : ∀ z ∈ Metric.ball a R0, z ≠ a →
      (fderiv ℝ F z).IsInvertible)
    (hexp : ∀ z ∈ Metric.ball a R0,
      ‖F z - F a - (z - a) ^ n / (n : ℂ)‖ ≤
        C * ‖z - a‖ ^ (n + 1)) :
    ∃ r δ : ℝ, 0 < r ∧ r < R0 ∧ 0 < δ ∧
      (∀ z ∈ Metric.closedBall a r, F z = F a ↔ z = a) ∧
      (∀ z ∈ Metric.sphere a r, δ < ‖F z - F a‖) ∧
      let f : Metric.closedBall a r → ℂ := fun z => F z.val
      let S : Set ℂ := Metric.ball (F a) δ \ {F a}
      IsCoveringMapOn f S ∧
        ∀ y ∈ S, (f ⁻¹' {y}).encard = (n : ℕ∞) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < (C + 1) * (2 * (n : ℝ)) := by positivity
  obtain ⟨r, hr, hrsmall⟩ := exists_between
    (lt_min hR0 (div_pos zero_lt_one hden))
  have hrR : r < R0 := hrsmall.trans_le (min_le_left _ _)
  have hcoef : C * r < 1 / (2 * (n : ℝ)) := by
    have ht := (lt_div_iff₀ hden).mp (hrsmall.trans_le (min_le_right _ _))
    apply (lt_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mpr
    nlinarith [mul_pos hr hnR]
  have hclosed : closedBall a r ⊆ ball a R0 := closedBall_subset_ball hrR
  let δ : ℝ := r ^ n / (2 * (n : ℝ))
  have hδ : 0 < δ := div_pos (pow_pos hr _) (by positivity)
  have herr (z : ℂ) (hz : z ∈ closedBall a r) :
      ‖F z - F a - (z - a) ^ n / (n : ℂ)‖ ≤
        (C * r) * ‖z - a‖ ^ n := by
    calc
      _ ≤ C * ‖z - a‖ ^ (n + 1) := hexp z (hclosed hz)
      _ = (C * ‖z - a‖) * ‖z - a‖ ^ n := by rw [pow_succ]; ring
      _ ≤ (C * r) * ‖z - a‖ ^ n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) hC)
          (pow_nonneg (norm_nonneg _) _)
  have hcenter (z : ℂ) (hz : z ∈ closedBall a r) : F z = F a ↔ z = a := by
    constructor
    · intro hzero
      by_contra hza
      have hpow : 0 < ‖z - a‖ ^ n :=
        pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hza)) _
      have hb := herr z hz
      rw [hzero, sub_self, zero_sub, norm_neg, norm_div, norm_pow,
        Complex.norm_natCast] at hb
      have hs := mul_lt_mul_of_pos_right hcoef hpow
      have hninv : 0 < 1 / (2 * (n : ℝ)) := by positivity
      have hid : ‖z - a‖ ^ n / (n : ℝ) =
          2 * ((1 / (2 * (n : ℝ))) * ‖z - a‖ ^ n) := by
        field_simp [hnR.ne']
      nlinarith [mul_pos hninv hpow]
    · rintro rfl
      rfl
  have hsphere_error (z : ℂ) (hz : z ∈ sphere a r) :
      ‖F z - F a - (z - a) ^ n / (n : ℂ)‖ < δ := by
    have hnorm : ‖z - a‖ = r := mem_sphere_iff_norm.mp hz
    calc
      _ ≤ (C * r) * ‖z - a‖ ^ n := herr z (sphere_subset_closedBall hz)
      _ = (C * r) * r ^ n := by rw [hnorm]
      _ < (1 / (2 * (n : ℝ))) * r ^ n :=
        mul_lt_mul_of_pos_right hcoef (pow_pos hr _)
      _ = δ := by dsimp [δ]; ring
  let V := EuclideanSpace ℝ (Fin 2)
  let e : ℂ ≃ₗᵢ[ℝ] V := Complex.orthonormalBasisOneI.repr
  have hzero : isolatedZero (fun z : ℂ => F z - F a) a := by
    refine ⟨r, hr, ?_, ?_⟩
    · exact (hF.continuousOn.mono hclosed).sub continuousOn_const
    · intro z hz
      rw [sub_eq_zero]
      exact hcenter z hz
  let G : V → V := fun x => e (F (e.symm x) - F a)
  have hcoord (x : V) : dist (e.symm x) a = dist x (e a) := by
    simpa only [LinearIsometryEquiv.symm_apply_apply] using e.symm.dist_map x (e a)
  have hGc : ContinuousOn G (closedBall (e a) r) := by
    intro x hx
    have hz : e.symm x ∈ closedBall a r := by
      simpa only [mem_closedBall, hcoord] using hx
    exact (e.continuous.continuousAt.comp
      (((hF.contDiffAt (isOpen_ball.mem_nhds (hclosed hz))).continuousAt.comp
        e.symm.continuous.continuousAt).sub continuousAt_const)).continuousWithinAt
  have hRG : IsolatingRadius G (e a) r :=
    { pos := hr
      continuousOn := hGc
      zero_iff := by
        intro x hx
        change e (F (e.symm x) - F a) = 0 ↔ x = e a
        rw [e.map_eq_zero_iff, sub_eq_zero]
        have hx' : e.symm x ∈ closedBall a r := by
          simpa only [mem_closedBall, hcoord] using hx
        rw [hcenter (e.symm x) hx']
        constructor
        · intro h
          calc
            x = e (e.symm x) := (e.apply_symm_apply x).symm
            _ = e a := by rw [h]
        · intro h
          subst x
          simp }
  let gc : C(closedBall (e a) r, V) := ⟨fun x => G x.val, hGc.domRestrict⟩
  let model := (normalizedComplexPower a n).restrict (closedBall (e a) r)
  obtain ⟨hbmodel, hdegmodel⟩ := euclideanBallDegree_normalizedComplexPower a n hn r hr
  have hclose : ∀ x : closedBall (e a) r, x.val ∈ sphere (e a) r →
      ‖gc x - model x‖ < ‖model x‖ := by
    intro x hx
    have hz : e.symm x.val ∈ sphere a r := by
      simpa only [mem_sphere, hcoord] using hx
    have hnorm : ‖e.symm x.val - a‖ = r := mem_sphere_iff_norm.mp hz
    change ‖e (F (e.symm x.val) - F a) - e ((e.symm x.val - a) ^ n / (n : ℂ))‖ <
      ‖e ((e.symm x.val - a) ^ n / (n : ℂ))‖
    rw [← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
      norm_div, norm_pow, Complex.norm_natCast, hnorm]
    have hhalf : δ < r ^ n / (n : ℝ) := by
      have htwo : r ^ n / (n : ℝ) = 2 * δ := by dsimp [δ]; ring
      rw [htwo]
      linarith
    exact lt_trans (hsphere_error (e.symm x.val) hz) hhalf
  obtain ⟨hbG, hcmp⟩ := euclideanBallDegree_eq_of_norm_sub_lt hr model hbmodel gc hclose
  have hdegree : euclideanBallDegree (d := 1) hr gc hbG = (n : ℤ) :=
    hcmp.symm.trans hdegmodel
  have hzeroSetG : {x ∈ closedBall (e a) r | G x = 0} = {e a} := by
    ext x
    constructor
    · intro hx
      exact (hRG.zero_iff x hx.1).mp hx.2
    · intro hx
      rw [mem_singleton_iff] at hx
      subst x
      exact ⟨mem_closedBall_self hr.le, hRG.zero⟩
  have hfiniteZeroG : {x ∈ closedBall (e a) r | G x = 0}.Finite := by
    rw [hzeroSetG]
    exact Set.finite_singleton (e a)
  have hboundaryG : ∀ x ∈ sphere (e a) r, G x ≠ 0 := by
    intro x hx hx0
    refine hRG.nonzero x (sphere_subset_closedBall hx) ?_ hx0
    intro hxa
    have hdist := mem_sphere.mp hx
    rw [hxa, dist_self] at hdist
    exact hr.ne' hdist.symm
  have hballLocal : euclideanBallDegree hr
      (⟨fun x => G x.val, hGc.domRestrict⟩ : C(closedBall (e a) r, V))
      (fun x hx => hboundaryG x.val hx) = euclideanLocalDegree G (e a) ⟨r, hRG⟩ := by
    rw [euclideanBallDegree_eq_finsum_localDegrees hr hGc hfiniteZeroG hboundaryG]
    have ha : e a ∈ {x ∈ closedBall (e a) r | G x = 0} :=
      ⟨mem_closedBall_self hr.le, hRG.zero⟩
    rw [finsum_eq_single _ (⟨e a, ha⟩ : {x ∈ closedBall (e a) r | G x = 0})]
    · intro x hx
      exfalso
      apply hx
      apply Subtype.ext
      exact (hRG.zero_iff x.val x.property.1).mp x.property.2
  have hdegreeG : euclideanLocalDegree G (e a) ⟨r, hRG⟩ = (n : ℤ) := by
    rw [← hballLocal]
    change euclideanBallDegree (d := 1) hr gc hbG = (n : ℤ)
    exact hdegree
  have hdeg : complexLocalDegree F a hzero = (n : ℤ) := by
    change euclideanLocalDegree G (e a) ⟨r, hRG⟩ = (n : ℤ)
    exact hdegreeG
  obtain ⟨rt, δt, hrt, hrtR, hδt, hcovert, hcardt⟩ :=
    isCoveringMapOn_punctured_ball_of_localDegree hn hr
      (hF.mono (ball_subset_ball hrR.le))
      (fun z hz hza => hreg z (ball_subset_ball hrR.le hz) hza) hzero hdeg
  have hrtR0 : rt < R0 := hrtR.trans hrR
  have hcenterSmall : ∀ z ∈ closedBall a rt, F z = F a ↔ z = a :=
    fun z hz => hcenter z (closedBall_subset_closedBall hrtR.le hz)
  have hgapExists : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ sphere a rt, ε ≤ ‖F z - F a‖ := by
    apply (isCompact_sphere a rt).exists_forall_le'
    · exact (((hF.continuousOn.mono (closedBall_subset_ball hrtR0)).sub
        continuousOn_const).mono sphere_subset_closedBall).norm
    · intro z hz
      have hzr : z ∈ closedBall a r := closedBall_subset_closedBall hrtR.le (sphere_subset_closedBall hz)
      have hne : F z - F a ≠ 0 := by
        intro h0
        have hza : z = a := (hcenter z hzr).mp (sub_eq_zero.mp h0)
        have hdist := mem_sphere.mp hz
        rw [hza, dist_self] at hdist
        exact hrt.ne' hdist.symm
      exact norm_pos_iff.mpr hne
  obtain ⟨ε, hε, hεle⟩ := hgapExists
  let δ' : ℝ := min δt (ε / 2)
  have hδ' : 0 < δ' := lt_min hδt (half_pos hε)
  have hmono : ball (F a) δ' \ {F a} ⊆ ball (F a) δt \ {F a} := by
    intro y hy
    exact ⟨lt_of_lt_of_le hy.1 (min_le_left δt (ε / 2)), hy.2⟩
  refine ⟨rt, δ', hrt, hrtR0, hδ', hcenterSmall, ?_, hcovert.mono hmono, ?_⟩
  · intro z hz
    exact lt_of_le_of_lt (min_le_right δt (ε / 2)) (lt_of_lt_of_le (half_lt_self hε) (hεle z hz))
  · intro y hy
    exact hcardt y (hmono hy)

end DifferentialGeometry.Topology.Covering
