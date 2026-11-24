module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import DifferentialGeometry.Analysis.Calculus.Retraction.Ball

@[expose] public section

open DifferentialGeometry.Analysis.Calculus
noncomputable section

open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

section Normed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {Z : Type*} [NormedAddCommGroup Z]

theorem dense_le_of_cont {W : Type*} [TopologicalSpace W]
    {D : Set W} (hD : Dense D) {f q : W → ℝ}
    (hf : Continuous f) (hq : Continuous q)
    (hDle : ∀ w ∈ D, f w ≤ q w) : ∀ w, f w ≤ q w := by
  intro w
  have hclosed : IsClosed {z | f z ≤ q z} := isClosed_le hf hq
  have hsub : D ⊆ {z | f z ≤ q z} := fun z hz ↦ hDle z hz
  exact closure_minimal hsub hclosed (hD w)

theorem norm_map_ball_le {R : ℝ} (hR : 0 ≤ R) (J : X →L[ℝ] Y) (x : X) :
    ‖J (ballRetraction R x)‖ ≤ ‖J x‖ := by
  have hfac0 : 0 ≤ min 1 (R / ‖x‖) :=
    le_min zero_le_one (div_nonneg hR (norm_nonneg x))
  have hfac1 : min 1 (R / ‖x‖) ≤ 1 := min_le_left _ _
  rw [ballRetraction, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hfac0]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hfac1 (norm_nonneg (J x))

end Normed

section RadialMixed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {Z : Type*} [NormedAddCommGroup Z]

private theorem radial_mixed_of_ball_bound
    (J : X →L[ℝ] Y) (N : X → Z)
    {R A B cH cL κ : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcL : 0 ≤ cL)
    (x y sx sy : X)
    (hJx : ‖J sx‖ ≤ cL * ‖J x‖)
    (hJy : ‖J sy‖ ≤ cL * ‖J y‖)
    (hhigh : ‖sx - sy‖ ≤ cH * ‖x - y‖)
    (hlow : ‖J (sx - sy)‖ ≤ cL * ‖J (x - y)‖)
    (hdistBall :
      ‖ballRetraction R sx - ballRetraction R sy‖ ≤
        κ * (cH * ‖x - y‖))
    (hbase :
      ‖N (ballRetraction R sx) - N (ballRetraction R sy)‖ ≤
        A * max ‖J (ballRetraction R sx)‖ ‖J (ballRetraction R sy)‖ *
            ‖ballRetraction R sx - ballRetraction R sy‖ +
          B * ‖J (ballRetraction R sx - ballRetraction R sy)‖) :
    ‖N (ballRetraction R sx) - N (ballRetraction R sy)‖ ≤
      (A * cL * κ * cH + B * (1 / R) * cL * cH) *
          max ‖J x‖ ‖J y‖ * ‖x - y‖ +
        (B * cL) * ‖J (x - y)‖ := by
  have hRinv : 0 ≤ 1 / R := by positivity
  have hmax0 : 0 ≤ max ‖J x‖ ‖J y‖ :=
    le_trans (norm_nonneg _) (le_max_left _ _)
  have hmax : max ‖J sx‖ ‖J sy‖ ≤ cL * max ‖J x‖ ‖J y‖ := by
    apply max_le
    · exact hJx.trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hcL)
    · exact hJy.trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hcL)
  have hmaxBall :
      max ‖J (ballRetraction R sx)‖ ‖J (ballRetraction R sy)‖ ≤
        cL * max ‖J x‖ ‖J y‖ := by
    apply max_le
    · exact (norm_map_ball_le hR.le J sx).trans
        (hJx.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hcL))
    · exact (norm_map_ball_le hR.le J sy).trans
        (hJy.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hcL))
  have hcorr :
      (1 / R) * max ‖J sx‖ ‖J sy‖ * ‖sx - sy‖ ≤
        (1 / R) * (cL * max ‖J x‖ ‖J y‖) *
          (cH * ‖x - y‖) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hmax hRinv
    · exact hhigh
    · exact norm_nonneg _
    · exact mul_nonneg hRinv (mul_nonneg hcL hmax0)
  have hlowBall :
      ‖J (ballRetraction R sx - ballRetraction R sy)‖ ≤
        cL * ‖J (x - y)‖ +
          (1 / R) * (cL * max ‖J x‖ ‖J y‖) *
            (cH * ‖x - y‖) := by
    exact (norm_map_ballRetraction_sub_le hR J sx sy).trans
      (add_le_add hlow hcorr)
  have hfirst :
      A * max ‖J (ballRetraction R sx)‖ ‖J (ballRetraction R sy)‖ *
          ‖ballRetraction R sx - ballRetraction R sy‖ ≤
        A * (cL * max ‖J x‖ ‖J y‖) *
          (κ * (cH * ‖x - y‖)) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hmaxBall hA
    · exact hdistBall
    · exact norm_nonneg _
    · exact mul_nonneg hA (mul_nonneg hcL hmax0)
  calc
    ‖N (ballRetraction R sx) - N (ballRetraction R sy)‖
        ≤ A * max ‖J (ballRetraction R sx)‖ ‖J (ballRetraction R sy)‖ *
              ‖ballRetraction R sx - ballRetraction R sy‖ +
            B * ‖J (ballRetraction R sx - ballRetraction R sy)‖ := hbase
    _ ≤ A * (cL * max ‖J x‖ ‖J y‖) *
          (κ * (cH * ‖x - y‖)) +
          B * (cL * ‖J (x - y)‖ +
            (1 / R) * (cL * max ‖J x‖ ‖J y‖) *
              (cH * ‖x - y‖)) :=
      add_le_add hfirst (mul_le_mul_of_nonneg_left hlowBall hB)
    _ = (A * cL * κ * cH + B * (1 / R) * cL * cH) *
          max ‖J x‖ ‖J y‖ * ‖x - y‖ +
        (B * cL) * ‖J (x - y)‖ := by ring

theorem radial_mixed
    (J : X →L[ℝ] Y) (N : X → Z)
    {R A B cH cL : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcL : 0 ≤ cL)
    (x y sx sy : X)
    (hJx : ‖J sx‖ ≤ cL * ‖J x‖)
    (hJy : ‖J sy‖ ≤ cL * ‖J y‖)
    (hhigh : ‖sx - sy‖ ≤ cH * ‖x - y‖)
    (hlow : ‖J (sx - sy)‖ ≤ cL * ‖J (x - y)‖)
    (hbase :
      ‖N (ballRetraction R sx) - N (ballRetraction R sy)‖ ≤
        A * max ‖J (ballRetraction R sx)‖ ‖J (ballRetraction R sy)‖ *
            ‖ballRetraction R sx - ballRetraction R sy‖ +
          B * ‖J (ballRetraction R sx - ballRetraction R sy)‖) :
    ‖N (ballRetraction R sx) - N (ballRetraction R sy)‖ ≤
      (2 * A * cL * cH + B * (1 / R) * cL * cH) *
          max ‖J x‖ ‖J y‖ * ‖x - y‖ +
        (B * cL) * ‖J (x - y)‖ := by
  have hdist :
      ‖ballRetraction R sx - ballRetraction R sy‖ ≤
        2 * (cH * ‖x - y‖) := by
    have hret :=
      (lipschitzWith_ballRetraction (X := X) hR.le).dist_le_mul sx sy
    rw [dist_eq_norm, dist_eq_norm] at hret
    exact hret.trans
      (mul_le_mul_of_nonneg_left hhigh (by norm_num))
  have h := radial_mixed_of_ball_bound J N hR hA hB hcL
    x y sx sy hJx hJy hhigh hlow hdist hbase
  convert h using 1 ; ring

end RadialMixed

section Hilbert

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {Z : Type*} [NormedAddCommGroup Z]

theorem radial_mixed_one
    (J : X →L[ℝ] Y) (N : X → Z)
    {R A B cH cL : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcL : 0 ≤ cL)
    (x y sx sy : X)
    (hJx : ‖J sx‖ ≤ cL * ‖J x‖)
    (hJy : ‖J sy‖ ≤ cL * ‖J y‖)
    (hhigh : ‖sx - sy‖ ≤ cH * ‖x - y‖)
    (hlow : ‖J (sx - sy)‖ ≤ cL * ‖J (x - y)‖)
    (hbase :
      ‖N (ballRetraction R sx) - N (ballRetraction R sy)‖ ≤
        A * max ‖J (ballRetraction R sx)‖ ‖J (ballRetraction R sy)‖ *
            ‖ballRetraction R sx - ballRetraction R sy‖ +
          B * ‖J (ballRetraction R sx - ballRetraction R sy)‖) :
    ‖N (ballRetraction R sx) - N (ballRetraction R sy)‖ ≤
      (A * cL * cH + B * (1 / R) * cL * cH) *
          max ‖J x‖ ‖J y‖ * ‖x - y‖ +
        (B * cL) * ‖J (x - y)‖ := by
  have hdist :
      ‖ballRetraction R sx - ballRetraction R sy‖ ≤
        1 * (cH * ‖x - y‖) := by
    have hret :=
      (lipschitzWith_one_ballRetraction (X := X) hR.le).dist_le_mul sx sy
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hret
    simpa only [one_mul] using hret.trans hhigh
  have h := radial_mixed_of_ball_bound J N hR hA hB hcL
    x y sx sy hJx hJy hhigh hlow hdist hbase
  convert h using 1 ; ring

end Hilbert

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end

section Approximation

noncomputable section

open Set Metric
open scoped ENNReal

namespace DifferentialGeometry.Analysis

variable {F Q : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [PseudoEMetricSpace Q] [CompactSpace Q]

theorem exists_uniform_retraction_radius {e : Q → F} {r : F → Q} {U : Set F}
    (he : Continuous e) (hU : IsOpen U) (heU : range e ⊆ U)
    (hr : ContinuousOn r U) (hleft : ∀ q, r (e q) = q)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q z, dist z (e q) < δ → z ∈ U ∧ edist (r z) q < ε := by
  have hS : IsCompact (range e) := isCompact_range he
  obtain ⟨η, hη, hηU⟩ := hS.exists_cthickening_subset_open hU heU
  obtain ⟨ρ, hρ, hρK⟩ := hS.exists_isCompact_cthickening
  let d := min η ρ
  have hd : 0 < d := lt_min hη hρ
  let K := cthickening d (range e)
  have hKU : K ⊆ U := (cthickening_mono (min_le_left η ρ) _).trans hηU
  have hK : IsCompact K := hρK.of_isClosed_subset isClosed_cthickening
    (cthickening_mono (min_le_right η ρ) _)
  have hur := hK.uniformContinuousOn_of_continuous (hr.mono hKU)
  obtain ⟨τ, hτ, hτr⟩ := EMetric.uniformContinuousOn_iff.mp hur ε hε
  obtain ⟨a, ha, haτ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hτ
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha
  refine ⟨min d (a : ℝ), lt_min hd ha0, ?_⟩
  intro q z hz
  have hzK : z ∈ K := mem_cthickening_of_dist_le z (e q) d (range e)
    (mem_range_self q) (hz.trans_le (min_le_left _ _)).le
  have hqK : e q ∈ K := self_subset_cthickening (range e) (mem_range_self q)
  refine ⟨hKU hzK, ?_⟩
  rw [← hleft q]
  apply hτr hzK hqK
  apply lt_trans _ haτ
  rw [edist_dist]
  simpa only [ENNReal.ofReal_coe_nnreal] using
    (ENNReal.ofReal_lt_ofReal_iff ha0).mpr (hz.trans_le (min_le_right _ _))

end DifferentialGeometry.Analysis
end

end Approximation

section Normalization

noncomputable section

open NormedSpace
open scoped NNReal

namespace DifferentialGeometry.Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem normalize_dist_le {a : ℝ} (ha : 0 < a) {x y : V}
    (hx : a ≤ ‖x‖) (hy : a ≤ ‖y‖) :
    dist (normalize x) (normalize y) ≤ (2 / a) * dist x y := by
  have hxpos : 0 < ‖x‖ := ha.trans_le hx
  have hypos : 0 < ‖y‖ := ha.trans_le hy
  have hy0 : y ≠ 0 := norm_pos_iff.mp hypos
  have heq : normalize x - normalize y =
      ‖x‖⁻¹ • ((x - y) + (‖y‖ - ‖x‖) • normalize y) := by
    rw [smul_add, smul_sub, sub_smul, norm_smul_normalize, smul_sub,
      smul_smul, inv_mul_cancel₀ hxpos.ne', one_smul]
    simp only [NormedSpace.normalize]
    module
  rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hxpos, dist_eq_norm]
  have hb : ‖(x - y) + (‖y‖ - ‖x‖) • normalize y‖ ≤ 2 * ‖x - y‖ := by
    calc
      _ ≤ ‖x - y‖ + ‖(‖y‖ - ‖x‖) • normalize y‖ := norm_add_le _ _
      _ = ‖x - y‖ + |‖y‖ - ‖x‖| := by
        rw [norm_smul, Real.norm_eq_abs, norm_normalize hy0, mul_one]
      _ ≤ 2 * ‖x - y‖ := by
        have h := abs_norm_sub_norm_le y x
        rw [norm_sub_rev y x] at h
        linarith
  calc
    _ ≤ ‖x‖⁻¹ * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hxpos.le)
    _ ≤ a⁻¹ * (2 * ‖x - y‖) :=
      mul_le_mul_of_nonneg_right (inv_anti₀ ha hx) (by positivity)
    _ = _ := by ring

end DifferentialGeometry.Analysis
end

end Normalization
