import DifferentialGeometry.Analysis.InnerProductSpace.OrthogonalErrorCoordinates
import DifferentialGeometry.Analysis.InnerProductSpace.RetainedCoordinateGraphRow

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

section Graph

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ H] in
theorem orthogonalGraph_apply_BPRE (L : Submodule ℝ H) (g : L → Lᗮ) (x : H) (t : L) :
    x + orthogonalCoordinateSum L (t, g t) = x + (t : H) + ((g t : Lᗮ) : H) := by
  change x + ((t : H) + ((g t : Lᗮ) : H)) = _
  rw [add_assoc]

omit [FiniteDimensional ℝ H] in
theorem norm_fderiv_coe_le_BPRE (L : Submodule ℝ H) (g : L → Lᗮ) {t : L}
    (hg : DifferentiableAt ℝ g t) :
    ‖fderiv ℝ (fun s : L => ((g s : Lᗮ) : H)) t‖ ≤ ‖fderiv ℝ g t‖ := by
  have h : HasFDerivAt (fun s : L => ((g s : Lᗮ) : H)) (Lᗮ.subtypeL.comp (fderiv ℝ g t)) t :=
    Lᗮ.subtypeL.hasFDerivAt.comp t hg.hasFDerivAt
  rw [h.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Submodule.norm_subtypeL_le _))

omit [FiniteDimensional ℝ H] in
theorem norm_fderiv_le_of_iteratedFDeriv_one_BPRE {L : Submodule ℝ H} (g : L → Lᗮ) {ε r : ℝ}
    (hr : 0 < r) {t : L} (hjet : ‖iteratedFDeriv ℝ 1 g t‖ ≤ (ε / 3) * r * (r⁻¹) ^ 1) :
    ‖fderiv ℝ g t‖ ≤ ε / 3 := by
  rw [norm_iteratedFDeriv_one, pow_one, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one] at hjet
  exact hjet

theorem cgp06_orthogonal_graph_BPRE (L : Submodule ℝ H) (π : H →L[ℝ] F) (hπ : ‖π‖ ≤ 1)
    {m a R : ℝ} (hm : ∀ v ∈ L, m * ‖v‖ ≤ ‖π v‖) (hma : a < m)
    (hdim : Module.finrank ℝ L = Module.finrank ℝ F)
    (g : L → Lᗮ) (hg : ContDiffOn ℝ ∞ g (ball 0 R))
    (hDg : ∀ t ∈ ball (0 : L) R, ‖fderiv ℝ g t‖ ≤ a) (x : H) :
    InjOn (fun t : L => π (x + orthogonalCoordinateSum L (t, g t))) (ball 0 R) ∧
    (∀ t ∈ ball (0 : L) R, ∃ T : L ≃L[ℝ] F,
      HasFDerivAt (fun t : L => π (x + orthogonalCoordinateSum L (t, g t))) (T : L →L[ℝ] F) t) ∧
    IsOpen ((fun t : L => π (x + orthogonalCoordinateSum L (t, g t))) '' ball 0 R) ∧
    ∃ σ : F → L,
      InvOn σ (fun t : L => π (x + orthogonalCoordinateSum L (t, g t))) (ball 0 R)
        ((fun t : L => π (x + orthogonalCoordinateSum L (t, g t))) '' ball 0 R) ∧
      ContDiffOn ℝ ∞ σ ((fun t : L => π (x + orthogonalCoordinateSum L (t, g t))) '' ball 0 R) := by
  have hfun : (fun t : L => π (x + orthogonalCoordinateSum L (t, g t))) =
      fun t : L => π (x + (t : H) + ((g t : Lᗮ) : H)) := by
    funext t
    rw [orthogonalGraph_apply_BPRE]
  have hg' : ContDiffOn ℝ ∞ (fun s : L => ((g s : Lᗮ) : H)) (ball 0 R) :=
    Lᗮ.subtypeL.contDiff.comp_contDiffOn hg
  have hDg' : ∀ t ∈ ball (0 : L) R, ‖fderiv ℝ (fun s : L => ((g s : Lᗮ) : H)) t‖ ≤ a := by
    intro t ht
    have hgd : DifferentiableAt ℝ g t :=
      (hg.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt (by simp)
    exact (norm_fderiv_coe_le_BPRE L g hgd).trans (hDg t ht)
  rw [hfun]
  exact cgp06_retained_coordinate_graph L π hπ hm hma hdim _ hg' hDg' x

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ F] in
theorem hasFDerivAt_orthogonalGraph_BPRE (L : Submodule ℝ H) (g : L → Lᗮ) (x : H) {t : L}
    (hg : DifferentiableAt ℝ g t) :
    HasFDerivAt (fun s : L => x + orthogonalCoordinateSum L (s, g s))
      (L.subtypeL + Lᗮ.subtypeL.comp (fderiv ℝ g t)) t := by
  have hfun : (fun s : L => x + orthogonalCoordinateSum L (s, g s)) =
      fun s : L => x + (s : H) + ((g s : Lᗮ) : H) := by
    funext s
    rw [orthogonalGraph_apply_BPRE]
  rw [hfun]
  have h1 : HasFDerivAt (fun s : L => x + (s : H)) L.subtypeL t := by
    have h := (hasFDerivAt_const x t).add L.subtypeL.hasFDerivAt
    rw [zero_add] at h
    exact h
  exact h1.add (Lᗮ.subtypeL.hasFDerivAt.comp t hg.hasFDerivAt)

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ F] in
theorem coframe_range_fderiv_orthogonalGraph_BPRE (L : Submodule ℝ H) (π : H →L[ℝ] F)
    (hπ : ‖π‖ ≤ 1) {m a : ℝ} (hm : ∀ v ∈ L, m * ‖v‖ ≤ ‖π v‖) (hma : a ≤ m)
    (g : L → Lᗮ) (x : H) {t : L} (hg : DifferentiableAt ℝ g t) (hDg : ‖fderiv ℝ g t‖ ≤ a) :
    ∀ w ∈ LinearMap.range
        (fderiv ℝ (fun s : L => x + orthogonalCoordinateSum L (s, g s)) t : L →ₗ[ℝ] H),
      (m - a) * ‖w‖ ≤ (1 + a) * ‖π w‖ := by
  rintro w ⟨v, rfl⟩
  rw [(hasFDerivAt_orthogonalGraph_BPRE L g x hg).fderiv]
  set A : L →L[ℝ] H := Lᗮ.subtypeL.comp (fderiv ℝ g t) with hA
  have hAn : ‖A‖ ≤ a := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (Submodule.norm_subtypeL_le _)).trans hDg)
  have ha0 : 0 ≤ a := (norm_nonneg _).trans hAn
  have hw : ((L.subtypeL + A : L →L[ℝ] H) : L →ₗ[ℝ] H) v = (v : H) + A v := rfl
  rw [hw]
  have hlow := retained_coordinate_fderiv_lower_bound L π hπ hm A hAn v
  have hup : ‖(v : H) + A v‖ ≤ (1 + a) * ‖v‖ := by
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖A v‖ ≤ a * ‖v‖ := (A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hAn (norm_nonneg v))
    rw [Submodule.norm_coe]
    linarith
  have hma' : 0 ≤ m - a := sub_nonneg.mpr hma
  calc (m - a) * ‖(v : H) + A v‖ ≤ (m - a) * ((1 + a) * ‖v‖) :=
        mul_le_mul_of_nonneg_left hup hma'
    _ = (1 + a) * ((m - a) * ‖v‖) := by ring
    _ ≤ (1 + a) * ‖π ((v : H) + A v)‖ := mul_le_mul_of_nonneg_left hlow (by linarith)

end Graph

section Criterion

variable {X E H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem cgp06_row_orthogonal_graph_BPRE (π : H →L[ℝ] E) (hπ : ‖π‖ ≤ 1)
    (T : E →L[ℝ] H) (hπT : π.comp T = ContinuousLinearMap.id ℝ E) {Ω e ν : ℝ} (hT : ‖T‖ ≤ Ω)
    (D : X →L[ℝ] H) (Dη : X →L[ℝ] E) (B : E →L[ℝ] X)
    (hB : Dη.comp B = ContinuousLinearMap.id ℝ E) (hBn : ‖B‖ ≤ 2) (hD : ‖D - T.comp Dη‖ ≤ e)
    (L : Submodule ℝ H) (hdim : Module.finrank ℝ L = Module.finrank ℝ E)
    (hν : ‖Lᗮ.starProjection.comp D‖ ≤ ν) (hΩ : 1 ≤ Ω) (he : 0 ≤ e) (hν0 : 0 ≤ ν)
    (hsmall : ν + e ≤ 1 / (48 * Ω)) {a R : ℝ} (ha : a < 1 / (2 * Ω))
    (g : L → Lᗮ) (hg : ContDiffOn ℝ ∞ g (ball 0 R))
    (hDg : ∀ t ∈ ball (0 : L) R, ‖fderiv ℝ g t‖ ≤ a) (x : H) :
    InjOn (fun t : L => π (x + orthogonalCoordinateSum L (t, g t))) (ball 0 R) ∧
    (∀ t ∈ ball (0 : L) R, ∃ S : L ≃L[ℝ] E,
      HasFDerivAt (fun t : L => π (x + orthogonalCoordinateSum L (t, g t))) (S : L →L[ℝ] E) t) ∧
    IsOpen ((fun t : L => π (x + orthogonalCoordinateSum L (t, g t))) '' ball 0 R) ∧
    (∃ σ : E → L,
      InvOn σ (fun t : L => π (x + orthogonalCoordinateSum L (t, g t))) (ball 0 R)
        ((fun t : L => π (x + orthogonalCoordinateSum L (t, g t))) '' ball 0 R) ∧
      ContDiffOn ℝ ∞ σ ((fun t : L => π (x + orthogonalCoordinateSum L (t, g t))) '' ball 0 R)) ∧
    ∀ t ∈ ball (0 : L) R, ∀ w ∈ LinearMap.range
        (fderiv ℝ (fun s : L => x + orthogonalCoordinateSum L (s, g s)) t : L →ₗ[ℝ] H),
      (1 / (2 * Ω) - a) * ‖w‖ ≤ (1 + a) * ‖π w‖ := by
  have hcrit := retained_coordinate_lower_bound_of_reference_graph π hπ T hπT hT D Dη B hB hBn
    hD L hdim hν hΩ he hν0 hsmall
  have hΩpos : 0 < Ω := zero_lt_one.trans_le hΩ
  have hm : ∀ v ∈ L, 1 / (2 * Ω) * ‖v‖ ≤ ‖π v‖ := by
    intro v hv
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    linarith [hcrit v hv]
  obtain ⟨h1, h2, h3, h4⟩ := cgp06_orthogonal_graph_BPRE L π hπ hm ha hdim g hg hDg x
  refine ⟨h1, h2, h3, h4, fun t ht => ?_⟩
  have hgd : DifferentiableAt ℝ g t :=
    (hg.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt (by simp)
  exact coframe_range_fderiv_orthogonalGraph_BPRE L π hπ hm ha.le g x hgd (hDg t ht)

end Criterion

end DifferentialGeometry.Analysis
