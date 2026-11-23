module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import DifferentialGeometry.Analysis.LinearAlgebra.BoundedPreimage

@[expose] public section

set_option autoImplicit false

noncomputable section

open Function

namespace DifferentialGeometry.Analysis

theorem retained_coordinate_lower_bound_of_pp {V H E : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : V → ℝ) (π : H →L[ℝ] E) (hπ : ‖π‖ ≤ 1) (T : E →L[ℝ] H) (hπT : ∀ y, π (T y) = y)
    {Ω e : ℝ} (hT : ∀ y, ‖T y‖ ≤ Ω * ‖y‖) (D : V →ₗ[ℝ] H) (Dη : V →ₗ[ℝ] E)
    (hrough : ∀ w, ‖D w - T (Dη w)‖ ≤ e * N w) (L : Set H)
    (hpre : ∀ v ∈ L, ∃ w, ‖D w - v‖ ≤ 2 * e * ‖v‖ ∧ N w ≤ 2 * ‖v‖)
    (hΩ : 1 ≤ Ω) (he : 0 ≤ e) (hsmall : 8 * e * (1 + Ω) ≤ 1) :
    ∀ v ∈ L, ‖v‖ ≤ 2 * Ω * ‖π v‖ := by
  intro v hv
  obtain ⟨w, hw1, hw2⟩ := hpre v hv
  have hvn := norm_nonneg v
  have hclose : ‖v - T (Dη w)‖ ≤ 4 * e * ‖v‖ := by
    have h1 : ‖v - T (Dη w)‖ ≤ ‖D w - v‖ + ‖D w - T (Dη w)‖ := by
      have := norm_sub_le (D w - T (Dη w)) (D w - v)
      rw [show D w - T (Dη w) - (D w - v) = v - T (Dη w) by abel] at this
      linarith
    have h2 : e * N w ≤ e * (2 * ‖v‖) := mul_le_mul_of_nonneg_left hw2 he
    linarith [hrough w]
  have hDη : (1 - 4 * e) * ‖v‖ ≤ Ω * ‖Dη w‖ := by
    have h1 : ‖v‖ ≤ ‖T (Dη w)‖ + ‖v - T (Dη w)‖ := by
      have := norm_add_le (T (Dη w)) (v - T (Dη w))
      rwa [add_sub_cancel] at this
    linarith [hT (Dη w)]
  have hπv : ‖Dη w‖ - 4 * e * ‖v‖ ≤ ‖π v‖ := by
    have h1 : π v = Dη w + π (v - T (Dη w)) := by
      rw [map_sub, hπT]
      abel
    have h2 : ‖π (v - T (Dη w))‖ ≤ 4 * e * ‖v‖ :=
      (π.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hπ).trans hclose)
    have h3 : ‖Dη w‖ ≤ ‖π v‖ + ‖π (v - T (Dη w))‖ := by
      have := norm_sub_le (π v) (π (v - T (Dη w)))
      rwa [show π v - π (v - T (Dη w)) = Dη w by rw [h1]; abel] at this
    linarith
  have hΩ0 : 0 < Ω := by linarith
  have key : Ω * (‖Dη w‖ - 4 * e * ‖v‖) ≤ Ω * ‖π v‖ := mul_le_mul_of_nonneg_left hπv hΩ0.le
  nlinarith

theorem exists_bounded_preimage_line {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : Submodule ℝ H) (hL : Module.finrank ℝ L = 1)
    (Pm D : V →ₗ[ℝ] H) (hPL : ∀ w, Pm w ∈ L) (N : V → ℝ) (hN : ∀ (t : ℝ) w, N (t • w) = |t| * N w)
    {e : ℝ} (w₀ : V) (hN₀ : N w₀ = 1) (hP₀ : 1 / 2 ≤ ‖Pm w₀‖) (hD₀ : ‖D w₀ - Pm w₀‖ ≤ e) :
    ∀ v ∈ L, ∃ w, Pm w = v ∧ N w ≤ 2 * ‖v‖ ∧ ‖D w - Pm w‖ ≤ e * N w := by
  have hne : (⟨Pm w₀, hPL w₀⟩ : L) ≠ 0 := by
    intro h
    have h' : Pm w₀ = 0 := congrArg Subtype.val h
    rw [h', norm_zero] at hP₀
    linarith
  intro v hv
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' (⟨Pm w₀, hPL w₀⟩ : L) hne).mp hL ⟨v, hv⟩
  have hvt : t • Pm w₀ = v := congrArg Subtype.val ht
  refine ⟨t • w₀, by rw [map_smul, hvt], ?_, ?_⟩
  · rw [hN, hN₀, mul_one, ← hvt, norm_smul, Real.norm_eq_abs]
    have := abs_nonneg t
    nlinarith
  · rw [map_smul, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, hN, hN₀, mul_one]
    have := abs_nonneg t
    nlinarith

theorem retained_coordinate_of_pp_line {H E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Submodule ℝ H)
    [L.HasOrthogonalProjection] (hL : Module.finrank ℝ L = 1) (pr : H →L[ℝ] E) (hpr : ‖pr‖ ≤ 1)
    (Tm : E →L[ℝ] H) (hprT : ∀ y, pr (Tm y) = y) {e Ω : ℝ} (hT : ∀ y, ‖Tm y‖ ≤ Ω * ‖y‖)
    (d0 : H) (y0 : E) (hv : 1 / 2 ≤ ‖L.starProjection d0‖)
    (hclose : ‖d0 - L.starProjection d0‖ < e) (hrough : ‖d0 - Tm y0‖ < e) (hΩ : 1 ≤ Ω)
    (hsmall : 8 * e * (1 + Ω) ≤ 1) :
    ∀ v ∈ L, ‖v‖ ≤ 2 * Ω * ‖pr v‖ := by
  set v₀ := L.starProjection d0 with hv₀
  have hv₀L : v₀ ∈ L := Submodule.starProjection_apply_mem L d0
  have he : 0 < e := lt_of_le_of_lt (norm_nonneg _) hclose
  have hclose2 : ‖v₀ - Tm y0‖ < 2 * e := by
    have h := norm_sub_le (d0 - Tm y0) (d0 - v₀)
    rw [show d0 - Tm y0 - (d0 - v₀) = v₀ - Tm y0 by abel] at h
    linarith
  have hpr0 : ‖y0‖ - 2 * e ≤ ‖pr v₀‖ := by
    have h1 : pr v₀ = y0 + pr (v₀ - Tm y0) := by rw [map_sub, hprT]; abel
    have h2 : ‖pr (v₀ - Tm y0)‖ ≤ 2 * e :=
      (pr.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hpr).trans hclose2.le)
    have h3 : ‖y0‖ ≤ ‖pr v₀‖ + ‖pr (v₀ - Tm y0)‖ := by
      have := norm_sub_le (pr v₀) (pr (v₀ - Tm y0))
      rwa [show pr v₀ - pr (v₀ - Tm y0) = y0 by rw [h1]; abel] at this
    linarith
  have hv₀up : ‖v₀‖ ≤ Ω * ‖y0‖ + 2 * e := by
    have h := norm_add_le (Tm y0) (v₀ - Tm y0)
    rw [add_sub_cancel] at h
    linarith [hT y0]
  have hΩ0 : 0 < Ω := by linarith
  have key : ‖v₀‖ ≤ 2 * Ω * ‖pr v₀‖ := by
    have h1 : Ω * (‖y0‖ - 2 * e) ≤ Ω * ‖pr v₀‖ := mul_le_mul_of_nonneg_left hpr0 hΩ0.le
    nlinarith
  have hne : (⟨v₀, hv₀L⟩ : L) ≠ 0 := by
    intro h
    have h' : v₀ = 0 := congrArg Subtype.val h
    rw [h', norm_zero] at hv
    linarith
  intro v hv
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v₀, hv₀L⟩ : L) hne).mp hL ⟨v, hv⟩
  have hvt : v = t • v₀ := (congrArg Subtype.val ht).symm
  rw [hvt, norm_smul, map_smul, norm_smul]
  have := norm_nonneg t
  nlinarith

theorem retained_coordinate_of_pp_rescaled {V H E : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [FiniteDimensional ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : V →L[ℝ] H) (Bf : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hBpos : ∀ v, v ≠ 0 → 0 < Bf v v)
    (L : Submodule ℝ H) {ci cj e Ω : ℝ} (hci : 0 < ci) (hcj : 0 < cj) (he : 0 ≤ e)
    (hsurj : Surjective (L.orthogonalProjectionOnto.comp (ci⁻¹ • A)))
    (hnorm : ∀ v, ‖ci⁻¹ • A v - (L.orthogonalProjectionOnto.comp (ci⁻¹ • A) v : H)‖ ≤
      e * Real.sqrt (ci⁻¹ ^ 2 * Bf v v))
    (hlow : ∀ v, (∀ k, L.orthogonalProjectionOnto.comp (ci⁻¹ • A) k = 0 → Bf v k = 0) →
      1 / 2 * Real.sqrt (ci⁻¹ ^ 2 * Bf v v) ≤ ‖L.orthogonalProjectionOnto.comp (ci⁻¹ • A) v‖)
    (pr : H →L[ℝ] E) (hpr : ‖pr‖ ≤ 1) (Tm : E →L[ℝ] H) (hprT : ∀ y, pr (Tm y) = y)
    (hT : ∀ y, ‖Tm y‖ ≤ Ω * ‖y‖) (Aη : V →L[ℝ] E)
    (hrough : ∀ w, ‖cj⁻¹ • A w - Tm (Aη w)‖ ≤ e * Real.sqrt (cj⁻¹ ^ 2 * Bf w w))
    (hΩ : 1 ≤ Ω) (hsmall : 8 * e * (1 + Ω) ≤ 1) :
    ∀ v ∈ L, ‖v‖ ≤ 2 * Ω * ‖pr v‖ := by
  have hbp := exists_bounded_preimage_of_pairing_bound Bf hBpos
    ((L.orthogonalProjectionOnto.comp (ci⁻¹ • A) : V →L[ℝ] L) : V →ₗ[ℝ] L) hsurj
    (fun w => Real.sqrt (ci⁻¹ ^ 2 * Bf w w)) (fun w hw => by
      have h := hlow w hw
      rw [ContinuousLinearMap.coe_coe]
      linarith)
  have hpre : ∀ v ∈ (L : Set H), ∃ w, ‖(cj⁻¹ • (A : V →ₗ[ℝ] H)) w - v‖ ≤ 2 * e * ‖v‖ ∧
      Real.sqrt (cj⁻¹ ^ 2 * Bf w w) ≤ 2 * ‖v‖ := by
    intro v hv
    obtain ⟨w', hw', hN'⟩ := hbp ⟨v, hv⟩
    have hPw : ((L.orthogonalProjectionOnto.comp (ci⁻¹ • A)) w' : H) = v := by
      have h := congrArg Subtype.val hw'
      exact h
    have hv' : ‖(⟨v, hv⟩ : L)‖ = ‖v‖ := rfl
    rw [hv'] at hN'
    refine ⟨(cj / ci) • w', ?_, ?_⟩
    · have hD : (cj⁻¹ • (A : V →ₗ[ℝ] H)) ((cj / ci) • w') = ci⁻¹ • A w' := by
        rw [LinearMap.smul_apply, map_smul, ContinuousLinearMap.coe_coe, smul_smul]
        congr 1
        field_simp
      rw [hD]
      have h1 := hnorm w'
      rw [hPw] at h1
      nlinarith
    · have hg : Bf ((cj / ci) • w') ((cj / ci) • w') = (cj / ci) ^ 2 * Bf w' w' := by
        rw [LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul]
        ring
      have hsc : cj⁻¹ ^ 2 * ((cj / ci) ^ 2 * Bf w' w') = ci⁻¹ ^ 2 * Bf w' w' := by
        field_simp
      rw [hg, hsc]
      exact hN'
  intro v hv
  refine retained_coordinate_lower_bound_of_pp (fun w => Real.sqrt (cj⁻¹ ^ 2 * Bf w w)) pr hpr
    Tm hprT hT (cj⁻¹ • (A : V →ₗ[ℝ] H)) (Aη : V →ₗ[ℝ] E) (fun w => ?_) (L : Set H) hpre hΩ he
    hsmall v hv
  rw [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
  exact hrough w

def euclidBilin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => v.1 * w.1 + v.2 * w.2)
    (fun v v' w => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c v w => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun v w w' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c v w => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem exists_bounded_preimage_fst (y : ℝ) :
    ∃ w : ℝ × ℝ, w.1 = y ∧ |w.1| + |w.2| ≤ 2 * ‖y‖ := by
  have hpos : ∀ v : ℝ × ℝ, v ≠ 0 → 0 < euclidBilin v v := by
    intro v hv
    simp only [euclidBilin, LinearMap.mk₂_apply]
    rcases v with ⟨a, b⟩
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hv (by simp [h.1, h.2])
    rcases hab with ha | hb
    · have := mul_self_pos.mpr ha
      nlinarith [mul_self_nonneg b]
    · have := mul_self_pos.mpr hb
      nlinarith [mul_self_nonneg a]
  have hsurj : Function.Surjective (LinearMap.fst ℝ ℝ ℝ) := fun y => ⟨(y, 0), rfl⟩
  have hlow : ∀ v : ℝ × ℝ, (∀ k, LinearMap.fst ℝ ℝ ℝ k = 0 → euclidBilin v k = 0) →
      |v.1| + |v.2| ≤ 2 * ‖LinearMap.fst ℝ ℝ ℝ v‖ := by
    intro v hv
    have h := hv (0, 1) rfl
    simp only [euclidBilin, LinearMap.mk₂_apply, mul_zero, mul_one, zero_add] at h
    simp only [LinearMap.fst_apply, h, abs_zero, add_zero, Real.norm_eq_abs]
    linarith [abs_nonneg v.1]
  obtain ⟨w, hw, hN⟩ := exists_bounded_preimage_of_pairing_bound euclidBilin hpos
    (LinearMap.fst ℝ ℝ ℝ) hsurj (fun v => |v.1| + |v.2|) hlow y
  exact ⟨w, hw, hN⟩

theorem retained_coordinate_tilted_line :
    ∀ v ∈ Set.range (fun t : ℝ => ((t, t / 16) : ℝ × ℝ)),
      ‖v‖ ≤ 2 * 1 * ‖ContinuousLinearMap.fst ℝ ℝ ℝ v‖ := by
  let D : ℝ →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun w => (w, w / 16)
      map_add' := fun w w' => by ext <;> simp; ring
      map_smul' := fun r w => by ext <;> simp; ring }
  have hD : ∀ w, D w = (w, w / 16) := fun w => rfl
  have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul, ContinuousLinearMap.coe_fst', Prod.norm_def]
      exact le_max_left _ _
  have hT : ∀ y : ℝ, ‖ContinuousLinearMap.inl ℝ ℝ ℝ y‖ ≤ 1 * ‖y‖ := by
    intro y
    simp [Prod.norm_def]
  have hπT : ∀ y : ℝ, ContinuousLinearMap.fst ℝ ℝ ℝ (ContinuousLinearMap.inl ℝ ℝ ℝ y) = y :=
    fun y => rfl
  have hrough : ∀ w : ℝ,
      ‖D w - ContinuousLinearMap.inl ℝ ℝ ℝ ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) w)‖ ≤ 1 / 16 * |w| := by
    intro w
    have h : D w - ContinuousLinearMap.inl ℝ ℝ ℝ ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) w) =
        (0, w / 16) := by
      rw [hD, LinearMap.id_apply, ContinuousLinearMap.inl_apply, Prod.mk_sub_mk, sub_self,
        sub_zero]
    rw [h, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_div,
      max_eq_right (by positivity)]
    norm_num
    linarith [abs_nonneg w]
  have hpre : ∀ v ∈ Set.range (fun t : ℝ => ((t, t / 16) : ℝ × ℝ)),
      ∃ w, ‖D w - v‖ ≤ 2 * (1 / 16) * ‖v‖ ∧ |w| ≤ 2 * ‖v‖ := by
    rintro v ⟨t, rfl⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hD, sub_self, norm_zero]
      positivity
    · have h1 : |t| ≤ ‖((t, t / 16) : ℝ × ℝ)‖ := by
        rw [Prod.norm_def, ← Real.norm_eq_abs]
        exact le_max_left _ _
      linarith [abs_nonneg t]
  exact retained_coordinate_lower_bound_of_pp (fun w : ℝ => |w|)
    (ContinuousLinearMap.fst ℝ ℝ ℝ) hfst
    (ContinuousLinearMap.inl ℝ ℝ ℝ) hπT hT D LinearMap.id hrough _ hpre le_rfl (by norm_num)
    (by norm_num)

end DifferentialGeometry.Analysis
