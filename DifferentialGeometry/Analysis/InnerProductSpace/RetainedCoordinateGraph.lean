module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import DifferentialGeometry.Analysis.InnerProductSpace.ProjectionGap
public import DifferentialGeometry.Analysis.Calculus.Inverse.RetainedCoordinate

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

section Graph

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem retained_coordinate_lower_bound_on_graph (L : Submodule ℝ H) (π : H →L[ℝ] F)
    (hπ : ‖π‖ ≤ 1) {m a R : ℝ} (hm : ∀ v ∈ L, m * ‖v‖ ≤ ‖π v‖) (g : L → H)
    (hg : ∀ t ∈ Metric.ball (0 : L) R, DifferentiableAt ℝ g t)
    (hDg : ∀ t ∈ Metric.ball (0 : L) R, ‖fderiv ℝ g t‖ ≤ a) (x : H) {t₁ t₂ : L}
    (h₁ : t₁ ∈ Metric.ball (0 : L) R) (h₂ : t₂ ∈ Metric.ball (0 : L) R) :
    (m - a) * ‖t₁ - t₂‖ ≤ ‖π (x + t₁ + g t₁) - π (x + t₂ + g t₂)‖ := by
  exact DifferentialGeometry.Analysis.Calculus.retainedCoordinate_expanding
    L π hπ hm g hg hDg x h₁ h₂

theorem injOn_retained_coordinate_graph (L : Submodule ℝ H) (π : H →L[ℝ] F)
    (hπ : ‖π‖ ≤ 1) {m a R : ℝ} (hm : ∀ v ∈ L, m * ‖v‖ ≤ ‖π v‖) (hma : a < m) (g : L → H)
    (hg : ∀ t ∈ Metric.ball (0 : L) R, DifferentiableAt ℝ g t)
    (hDg : ∀ t ∈ Metric.ball (0 : L) R, ‖fderiv ℝ g t‖ ≤ a) (x : H) :
    Set.InjOn (fun t : L => π (x + t + g t)) (Metric.ball 0 R) := by
  exact DifferentialGeometry.Analysis.Calculus.injOn_retained_coordinate_graph
    L π hπ hm hma g hg hDg x

theorem retained_coordinate_fderiv_lower_bound (L : Submodule ℝ H) (π : H →L[ℝ] F)
    (hπ : ‖π‖ ≤ 1) {m a : ℝ} (hm : ∀ v ∈ L, m * ‖v‖ ≤ ‖π v‖) (A : L →L[ℝ] H) (hA : ‖A‖ ≤ a)
    (v : L) : (m - a) * ‖v‖ ≤ ‖π ((v : H) + A v)‖ := by
  have hv : v ∈ Metric.ball (0 : L) (‖v‖ + 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have h0 : (0 : L) ∈ Metric.ball (0 : L) (‖v‖ + 1) := by
    rw [Metric.mem_ball, dist_zero_right, norm_zero]
    positivity
  have h := DifferentialGeometry.Analysis.Calculus.retainedCoordinate_expanding
    L π hπ hm (fun t : L => A t) (fun _ _ => A.differentiableAt)
    (fun t _ => by simpa using hA) 0 (t₁ := v) (t₂ := 0) hv h0
  simpa using h

end Graph

section Criterion

variable {X E H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem retained_coordinate_lower_bound_of_reference_graph (π : H →L[ℝ] E) (hπ : ‖π‖ ≤ 1)
    (T : E →L[ℝ] H) (hπT : π.comp T = ContinuousLinearMap.id ℝ E) {Ω e ν : ℝ} (hT : ‖T‖ ≤ Ω)
    (D : X →L[ℝ] H) (Dη : X →L[ℝ] E) (B : E →L[ℝ] X)
    (hB : Dη.comp B = ContinuousLinearMap.id ℝ E) (hBn : ‖B‖ ≤ 2) (hD : ‖D - T.comp Dη‖ ≤ e)
    (L : Submodule ℝ H) (hdim : Module.finrank ℝ L = Module.finrank ℝ E)
    (hν : ‖Lᗮ.starProjection.comp D‖ ≤ ν) (hΩ : 1 ≤ Ω) (he : 0 ≤ e) (hν0 : 0 ≤ ν)
    (hsmall : ν + e ≤ 1 / (48 * Ω)) :
    ∀ v ∈ L, ‖v‖ ≤ 2 * Ω * ‖π v‖ := by
  have hπTz (z : E) : π (T z) = z := by
    simpa using congrArg (fun A : E →L[ℝ] E => A z) hπT
  have hBz (z : E) : Dη (B z) = z := by
    simpa using congrArg (fun A : E →L[ℝ] E => A z) hB
  have hΩ0 : 0 < Ω := by linarith
  have hsmall' : ν + e ≤ 1 / 48 := hsmall.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  set P : Submodule ℝ H := LinearMap.range (T : E →ₗ[ℝ] H) with hP
  have hTinj : Function.Injective T := by
    intro z₁ z₂ h
    rw [← hπTz z₁, ← hπTz z₂, h]
  have hPdim : Module.finrank ℝ P = Module.finrank ℝ L := by
    rw [hdim, hP, LinearMap.finrank_range_of_inj hTinj]
  have hbound : ∀ u ∈ P, ‖u - L.starProjection u‖ ≤ (2 * (e + ν)) * ‖u‖ := by
    intro u hu
    obtain ⟨z, rfl⟩ := hu
    change ‖T z - L.starProjection (T z)‖ ≤ (2 * (e + ν)) * ‖T z‖
    have horth : T z - L.starProjection (T z) = Lᗮ.starProjection (T z) := by
      rw [← Submodule.starProjection_add_starProjection_orthogonal (K := L) (T z)]
      simp
    have hdecomp : Lᗮ.starProjection (T z) =
        Lᗮ.starProjection ((T.comp Dη - D) (B z)) + (Lᗮ.starProjection.comp D) (B z) := by
      rw [ContinuousLinearMap.comp_apply, ← map_add]
      congr 1
      simp only [sub_apply, ContinuousLinearMap.comp_apply, hBz,
        sub_add_cancel]
    have hz : ‖z‖ ≤ ‖T z‖ := by
      calc ‖z‖ = ‖π (T z)‖ := by rw [hπTz]
        _ ≤ ‖π‖ * ‖T z‖ := π.le_opNorm _
        _ ≤ ‖T z‖ := mul_le_of_le_one_left (norm_nonneg _) hπ
    have hBz' : ‖B z‖ ≤ 2 * ‖z‖ :=
      (B.le_opNorm z).trans (mul_le_mul_of_nonneg_right hBn (norm_nonneg z))
    have h1 : ‖Lᗮ.starProjection ((T.comp Dη - D) (B z))‖ ≤ e * ‖B z‖ := by
      refine (Lᗮ.norm_starProjection_apply_le _).trans ?_
      refine ((T.comp Dη - D).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rwa [norm_sub_rev]
    have h2 : ‖(Lᗮ.starProjection.comp D) (B z)‖ ≤ ν * ‖B z‖ :=
      ((Lᗮ.starProjection.comp D).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hν (norm_nonneg _))
    rw [horth, hdecomp]
    refine (norm_add_le _ _).trans ?_
    have hnB := norm_nonneg (B z)
    nlinarith
  have hgap := Submodule.norm_starProjection_sub_le_three_mul_of_one_sided_bound P L hPdim
    (by positivity) (by linarith) hbound
  intro v hv
  set v₀ := P.starProjection v with hv₀
  have hv₀P : v₀ ∈ P := P.starProjection_apply_mem v
  obtain ⟨z₀, hz₀⟩ := hv₀P
  have hz₀' : T z₀ = v₀ := hz₀
  have hv₀norm : ‖v₀‖ ≤ Ω * ‖π v₀‖ := by
    rw [← hz₀', hπTz]
    exact (T.le_opNorm z₀).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg z₀))
  have hLv : L.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hv
  have hdiff : ‖v - v₀‖ ≤ 6 * (e + ν) * ‖v‖ := by
    have h := (P.starProjection - L.starProjection).le_opNorm v
    rw [sub_apply, hLv, ← hv₀, norm_sub_rev] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))
  have hv₀low : (1 - 6 * (e + ν)) * ‖v‖ ≤ ‖v₀‖ := by
    have := norm_sub_norm_le v (v - v₀)
    rw [sub_sub_cancel] at this
    nlinarith [norm_nonneg v]
  have hπdiff : ‖π v - π v₀‖ ≤ 6 * (e + ν) * ‖v‖ := by
    rw [← map_sub]
    exact (π.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hπ).trans hdiff)
  have hπv₀ : ‖π v₀‖ ≤ ‖π v‖ + 6 * (e + ν) * ‖v‖ := by
    have := norm_sub_norm_le (π v₀) (π v)
    rw [norm_sub_rev] at this
    linarith
  have hθΩ : 6 * (e + ν) * (1 + Ω) ≤ 1 / 4 := by
    have h48 : (ν + e) * (48 * Ω) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at hsmall
    nlinarith
  have hvn := norm_nonneg v
  nlinarith [mul_le_mul_of_nonneg_left hπv₀ hΩ0.le]

end Criterion

end DifferentialGeometry.Analysis
