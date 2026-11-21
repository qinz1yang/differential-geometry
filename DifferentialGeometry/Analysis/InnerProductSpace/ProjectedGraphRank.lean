module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic.Linarith

@[expose] public section

section

set_option autoImplicit false
open scoped InnerProductSpace
namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem surjective_and_lower_bound_of_adjoint (P : E →L[ℝ] F) {a : ℝ}
    (ha : 0 < a) (hl : ∀ w, a * ‖w‖ ≤ ‖P.adjoint w‖) :
    Function.Surjective P ∧ ∀ v ∈ P.kerᗮ, a * ‖v‖ ≤ ‖P v‖ := by
  have hk : P.adjoint.ker = ⊥ := by
    ext w
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hw
      change P.adjoint w = 0 at hw
      have hh := hl w
      rw [hw, norm_zero] at hh
      have hz : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
      exact norm_eq_zero.mp hz
    · intro hw
      simp only [hw, map_zero]
  have hrange : P.range = ⊤ := Submodule.orthogonal_eq_bot_iff.mp (P.orthogonal_range.trans hk)
  refine ⟨LinearMap.range_eq_top.mp hrange, ?_⟩
  intro v hv
  have hker : P.kerᗮ = P.adjoint.range := by
    simpa only [P.adjoint_toLinearMap] using P.toLinearMap.orthogonal_ker
  rw [hker] at hv
  obtain ⟨w, rfl⟩ := hv
  change a * ‖P.adjoint w‖ ≤ ‖P (P.adjoint w)‖
  have hh := hl w
  have hi : ‖P.adjoint w‖ ^ 2 = ⟪P (P.adjoint w), w⟫_ℝ := by
    rw [← P.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hc := real_inner_le_norm (P (P.adjoint w)) w
  rw [← hi] at hc
  by_cases hz : ‖P.adjoint w‖ = 0
  · simp only [hz, mul_zero, norm_nonneg]
  have hp : 0 < ‖P.adjoint w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  have h1 := mul_le_mul_of_nonneg_left hc ha.le
  have h2 := mul_le_mul_of_nonneg_left hh (norm_nonneg (P (P.adjoint w)))
  nlinarith

theorem adjoint_lower_bound_of_norm_sub_le (P A : E →L[ℝ] F) {a e : ℝ}
    (hA : ∀ w, a * ‖w‖ ≤ ‖A.adjoint w‖) (herror : ‖P - A‖ ≤ e) :
    ∀ w, (a - e) * ‖w‖ ≤ ‖P.adjoint w‖ := by
  intro w
  have hd := (P.adjoint - A.adjoint).le_opNorm w
  have hn : ‖P.adjoint - A.adjoint‖ = ‖P - A‖ := by
    rw [← map_sub]
    exact LinearIsometryEquiv.norm_map _ _
  rw [hn] at hd
  have he := mul_le_mul_of_nonneg_right herror (norm_nonneg w)
  have ht := norm_sub_le (P.adjoint w) ((P.adjoint - A.adjoint) w)
  have ht' : ‖A.adjoint w‖ ≤ ‖P.adjoint w‖ + ‖(P.adjoint - A.adjoint) w‖ := by
    simpa only [sub_apply, sub_sub_cancel] using ht
  nlinarith [hA w]

theorem surjective_of_adjoint_margin (P A : E →L[ℝ] F) {a e : ℝ}
    (hA : ∀ w, a * ‖w‖ ≤ ‖A.adjoint w‖) (herror : ‖P - A‖ ≤ e) (he : e < a) :
    Function.Surjective P ∧ ∀ v ∈ P.kerᗮ, (a - e) * ‖v‖ ≤ ‖P v‖ :=
  P.surjective_and_lower_bound_of_adjoint (sub_pos.mpr he)
    (P.adjoint_lower_bound_of_norm_sub_le A hA herror)

end ContinuousLinearMap

end

set_option autoImplicit false
open scoped InnerProductSpace
namespace ContinuousLinearMap

variable {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H]

theorem norm_le_adjoint_of_surjective_norm_le (T : F →L[ℝ] H)
    (hs : Function.Surjective T) (hl : ∀ x, ‖x‖ ≤ ‖T x‖) :
    ∀ y, ‖y‖ ≤ ‖T.adjoint y‖ := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  have hinner : ‖T x‖ ^ 2 = ⟪x, T.adjoint (T x)⟫_ℝ := by
    rw [T.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have h := real_inner_le_norm x (T.adjoint (T x))
  rw [← hinner] at h
  have hh := mul_le_mul_of_nonneg_right (hl x) (norm_nonneg (T.adjoint (T x)))
  by_cases hz : ‖T x‖ = 0
  · rw [hz]
    exact norm_nonneg _
  have hp : 0 < ‖T x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  nlinarith

omit [FiniteDimensional ℝ H] in
theorem projected_range_surjective_of_approximation (T : F →L[ℝ] H)
    (L : E →L[ℝ] F) (D : E →L[ℝ] H) {a e b l : ℝ}
    (ha : 0 < a) (he : e < a) (hl : ∀ z, a * ‖z‖ ≤ ‖L.adjoint z‖)
    (hTlower : ∀ z, ‖z‖ ≤ ‖T z‖) (hT : ‖T‖ ≤ b) (hL : ‖L‖ ≤ l)
    (herror : ‖D - T.comp L‖ ≤ e) :
    let P := T.range.orthogonalProjectionOnto.comp D
    Function.Surjective P ∧ ‖D - T.range.subtypeL.comp P‖ ≤ e ∧
      ∀ v ∈ P.kerᗮ, (a - e) * ‖v‖ ≤ ‖P v‖ ∧ ‖P v‖ ≤ (b * l + e) * ‖v‖ := by
  let Q := T.range
  let TQ : F →L[ℝ] Q := T.rangeRestrict
  let P : E →L[ℝ] Q := Q.orthogonalProjectionOnto.comp D
  have hTQ : ∀ z, ‖z‖ ≤ ‖TQ z‖ := hTlower
  have hsTQ : Function.Surjective TQ := by
    rintro ⟨y, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  have hTadj := TQ.norm_le_adjoint_of_surjective_norm_le hsTQ hTQ
  have htarget : ∀ w, a * ‖w‖ ≤ ‖(TQ.comp L).adjoint w‖ := by
    intro w
    rw [adjoint_comp, comp_apply]
    exact (mul_le_mul_of_nonneg_left (hTadj w) ha.le).trans (hl _)
  have hprojT : Q.orthogonalProjectionOnto.comp T = TQ := by
    apply ContinuousLinearMap.ext
    intro z
    apply Subtype.ext
    exact Q.starProjection_mem_subspace_eq_self ⟨T z, ⟨z, rfl⟩⟩
  have hdiff : P - TQ.comp L = Q.orthogonalProjectionOnto.comp (D - T.comp L) := by
    rw [comp_sub, ← comp_assoc, hprojT]
  have herr : ‖P - TQ.comp L‖ ≤ e := by
    rw [hdiff]
    exact ((opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right Q.orthogonalProjectionOnto_norm_le (norm_nonneg _))).trans
        (by simpa only [one_mul] using herror)
  have hsurj := P.surjective_of_adjoint_margin (TQ.comp L) htarget herr he
  have he0 : 0 ≤ e := (norm_nonneg _).trans herror
  have hnormal : ‖D - Q.subtypeL.comp P‖ ≤ e := by
    apply opNorm_le_bound _ he0
    intro v
    change ‖D v - Q.starProjection (D v)‖ ≤ e * ‖v‖
    have h := Metric.infDist_le_dist_of_mem (show T (L v) ∈ Q from ⟨L v, rfl⟩) (x := D v)
    rw [← Q.dist_starProjection_eq_infDist, dist_eq_norm, dist_eq_norm] at h
    exact h.trans (((D - T.comp L).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right herror (norm_nonneg _)))
  have hupper : ‖P‖ ≤ b * l + e := by
    have hP : ‖P‖ ≤ ‖D‖ := ((opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right Q.orthogonalProjectionOnto_norm_le (norm_nonneg D))).trans_eq
        (one_mul _)
    have hd := norm_sub_le (D - T.comp L) (-(T.comp L))
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at hd
    have hTL := (opNorm_comp_le T L).trans
      (mul_le_mul hT hL (norm_nonneg _) ((norm_nonneg _).trans hT))
    linarith
  exact ⟨hsurj.1, hnormal, fun v hv => ⟨hsurj.2 v hv,
    (P.le_opNorm v).trans (mul_le_mul_of_nonneg_right hupper (norm_nonneg v))⟩⟩

end ContinuousLinearMap
