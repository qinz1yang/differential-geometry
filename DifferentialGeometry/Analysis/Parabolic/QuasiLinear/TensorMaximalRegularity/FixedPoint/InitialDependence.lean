module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.FixedPoint.Stability
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.AffineMajorant
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

@[expose] public section

section

open MeasureTheory Filter
open scoped NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem quasilinear_forcing_shift_sub_norm_le
    {𝕜 A X Y Z : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    {T : ℝ} {S : Set Z}
    (m : A →L[𝕜] Y →L[𝕜] Y) (Q : X →L[𝕜] Y) (J : X →L[𝕜] Z)
    (alpha : ℝ → Z → A) (reaction : ℝ → Z → Y) (offset : ℝ → Y)
    (f g : X) (w : timeL2 X T) (F G : timeL2 Y T)
    {a : ℝ} (ha : 0 ≤ a) {Lalpha Lreaction : ℝ≥0}
    (halpha : ∀ᵐ t ∂(timeMeasure T), LipschitzOnWith Lalpha (alpha t) S)
    (hreaction : ∀ᵐ t ∂(timeMeasure T), LipschitzOnWith Lreaction (reaction t) S)
    (hstatef : ∀ᵐ t ∂(timeMeasure T), J (f + w t) ∈ S)
    (hstateg : ∀ᵐ t ∂(timeMeasure T), J (g + w t) ∈ S)
    (hbound : ∀ᵐ t ∂(timeMeasure T), ‖alpha t (J (f + w t))‖ ≤ a)
    (hF : F =ᵐ[timeMeasure T] fun t =>
      m (alpha t (J (f + w t))) (Q (f + w t)) +
        reaction t (J (f + w t)) - offset t)
    (hG : G =ᵐ[timeMeasure T] fun t =>
      m (alpha t (J (g + w t))) (Q (g + w t)) +
        reaction t (J (g + w t)) - offset t) :
    ‖F - G‖ ≤ Real.sqrt T * ‖m‖ * a * ‖Q (f - g)‖ +
      (‖m‖ * Lalpha * (Real.sqrt T * ‖Q g‖ + ‖Q‖ * ‖w‖) +
        Real.sqrt T * Lreaction) * ‖J (f - g)‖ := by
  let K : ℝ := ‖m‖ * Lalpha * ‖Q‖ * ‖J (f - g)‖
  let D : ℝ := ‖m‖ * a * ‖Q (f - g)‖ +
    (‖m‖ * Lalpha * ‖Q g‖ + Lreaction) * ‖J (f - g)‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hpoint : ∀ᵐ t ∂(timeMeasure T), ‖(F - G) t‖ ≤ K * ‖w t‖ + D := by
    filter_upwards [Lp.coeFn_sub F G, hF, hG, halpha, hreaction,
      hstatef, hstateg, hbound] with t hsub hFt hGt hat hBt hft hgt hab
    have hJ : J (f + w t) - J (g + w t) = J (f - g) := by
      simp only [map_add, map_sub, add_sub_add_right_eq_sub]
    have hdiffa : ‖alpha t (J (f + w t)) - alpha t (J (g + w t))‖ ≤
        Lalpha * ‖J (f - g)‖ := by
      simpa only [dist_eq_norm, hJ] using hat.dist_le_mul _ hft _ hgt
    have hdiffB : ‖reaction t (J (f + w t)) - reaction t (J (g + w t))‖ ≤
        Lreaction * ‖J (f - g)‖ := by
      simpa only [dist_eq_norm, hJ] using hBt.dist_le_mul _ hft _ hgt
    have hQ : ‖Q (g + w t)‖ ≤ ‖Q g‖ + ‖Q‖ * ‖w t‖ := by
      rw [map_add]
      calc
        ‖Q g + Q (w t)‖ ≤ ‖Q g‖ + ‖Q (w t)‖ := norm_add_le _ _
        _ ≤ ‖Q g‖ + ‖Q‖ * ‖w t‖ := add_le_add_right (Q.le_opNorm _) _
    have heq :
        (m (alpha t (J (f + w t))) (Q (f + w t)) +
          reaction t (J (f + w t)) - offset t) -
        (m (alpha t (J (g + w t))) (Q (g + w t)) +
          reaction t (J (g + w t)) - offset t) =
        m (alpha t (J (f + w t))) (Q (f - g)) +
          m (alpha t (J (f + w t)) - alpha t (J (g + w t))) (Q (g + w t)) +
          (reaction t (J (f + w t)) - reaction t (J (g + w t))) := by
      simp only [map_add, map_sub, sub_apply]
      module
    rw [hsub, Pi.sub_apply, hFt, hGt, heq]
    calc
      _ ≤ ‖m (alpha t (J (f + w t))) (Q (f - g))‖ +
          ‖m (alpha t (J (f + w t)) - alpha t (J (g + w t))) (Q (g + w t))‖ +
          ‖reaction t (J (f + w t)) - reaction t (J (g + w t))‖ :=
        (norm_add₃_le : ‖m (alpha t (J (f + w t))) (Q (f - g)) +
          m (alpha t (J (f + w t)) - alpha t (J (g + w t))) (Q (g + w t)) +
          (reaction t (J (f + w t)) - reaction t (J (g + w t)))‖ ≤ _)
      _ ≤ ‖m‖ * a * ‖Q (f - g)‖ +
          ‖m‖ * (Lalpha * ‖J (f - g)‖) * (‖Q g‖ + ‖Q‖ * ‖w t‖) +
          Lreaction * ‖J (f - g)‖ := by
        exact add_le_add (add_le_add
          (m.le_of_opNorm₂_le_of_le le_rfl hab le_rfl)
          (m.le_of_opNorm₂_le_of_le le_rfl hdiffa hQ)) hdiffB
      _ = K * ‖w t‖ + D := by dsimp only [K, D]; ring
  have h := timeL2_norm_le_of_ae_affine_bound (F - G) w hK hD hpoint
  calc
    ‖F - G‖ ≤ K * ‖w‖ + Real.sqrt T * D := h
    _ = _ := by dsimp only [K, D]; ring

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem quasilinear_fixed_forcing_initial_sub_norm_le
    {Acoef : Type*} [SeminormedAddCommGroup Acoef] [NormedSpace ℝ Acoef]
    {T R ρ H P : ℝ} {S : Set X} {V : Set Z}
    (hzero : (0 : X) ∈ S) (hR : 0 ≤ R)
    (m : Acoef →L[ℝ] Y →L[ℝ] Y) (Q : X →L[ℝ] Y) (J : X →L[ℝ] Z)
    (hstate : ∀ u : S, ‖J (u : X)‖ ≤ R)
    (alpha : ℝ → Z → Acoef) (reaction : ℝ → Z → Y) (offset : ℝ → X → Y)
    (f g : X) (N : ℝ → S → Y)
    (hN : ∀ᵐ t ∂(timeMeasure T), ∀ u : S,
      N t u = m (alpha t (J (f + u))) (Q (f + u)) +
        reaction t (J (f + u)) - offset t u)
    (A B C : ℝ≥0) (D : ℝ) (hD : 0 ≤ D)
    (hzeroN : ∀ᵐ t ∂(timeMeasure T), ‖N t ⟨0, hzero⟩‖ ≤ D)
    (htame : ∀ᵐ t ∂(timeMeasure T), ∀ u v : S,
      ‖N t u - N t v‖ ≤
        (A : ℝ) * R * ‖(u : X) - (v : X)‖ +
        (B : ℝ) * ‖J ((u : X) - (v : X))‖ +
        (C : ℝ) * (‖(u : X)‖ + ‖(v : X)‖) *
          ‖J ((u : X) - (v : X))‖)
    (L : timeL2 Y T →L[ℝ] timeL2 X T)
    (hL : ∀ F, ‖L F‖ ≤ H * ‖F‖) (hH : 0 ≤ H) (hP : 0 ≤ P)
    (hpoint : ∀ F, ∀ᵐ t ∂(timeMeasure T), ‖J (L F t)‖ ≤ P * ‖F‖)
    (F G : timeL2 Y T)
    (hstateF : ∀ᵐ t ∂(timeMeasure T), L F t ∈ S)
    (hstateG : ∀ᵐ t ∂(timeMeasure T), L G t ∈ S)
    (hF : F =ᵐ[timeMeasure T] fun t => N t (aeSetLift hzero (L F) t))
    (hG : G =ᵐ[timeMeasure T] fun t =>
      m (alpha t (J (g + L G t))) (Q (g + L G t)) +
        reaction t (J (g + L G t)) - offset t (L G t))
    (hmeasG : AEStronglyMeasurable
      (fun t => N t (aeSetLift hzero (L G) t)) (timeMeasure T))
    {a : ℝ} (ha : 0 ≤ a) {Lalpha Lreaction : ℝ≥0}
    (halpha : ∀ᵐ t ∂(timeMeasure T), LipschitzOnWith Lalpha (alpha t) V)
    (hreaction : ∀ᵐ t ∂(timeMeasure T), LipschitzOnWith Lreaction (reaction t) V)
    (hstatef : ∀ᵐ t ∂(timeMeasure T), J (f + L G t) ∈ V)
    (hstateg : ∀ᵐ t ∂(timeMeasure T), J (g + L G t) ∈ V)
    (hbound : ∀ᵐ t ∂(timeMeasure T), ‖alpha t (J (f + L G t))‖ ≤ a)
    {κ : ℝ}
    (hκ : (A : ℝ) * R * H + (B : ℝ) * Real.sqrt T * P +
      2 * (C : ℝ) * ρ * P * H ≤ κ)
    (hρF : ‖F‖ ≤ ρ) (hρG : ‖G‖ ≤ ρ) (hκlt : κ < 1) :
    ‖F - G‖ ≤ (Real.sqrt T * ‖m‖ * a * ‖Q‖ +
      (‖m‖ * Lalpha * (Real.sqrt T * ‖Q g‖ + ‖Q‖ * (H * ρ)) +
        Real.sqrt T * Lreaction) * ‖J‖) / (1 - κ) * ‖f - g‖ := by
  let NG := timeNemyTame hzero hR J hstate N A B C D hD hzeroN htame (L G)
    hstateG hmeasG
  have hNG : NG =ᵐ[timeMeasure T] fun t =>
      m (alpha t (J (f + L G t))) (Q (f + L G t)) +
        reaction t (J (f + L G t)) - offset t (L G t) := by
    filter_upwards [timeNemyTame_ae hzero hR J hstate N A B C D hD hzeroN htame
      (L G) hstateG hmeasG, hN, hstateG] with t ht hn hgt
    exact ht.trans (by simpa only [aeSetLift, dite_eq_left hgt] using hn ⟨L G t, hgt⟩)
  have hshift := quasilinear_forcing_shift_sub_norm_le m Q J alpha reaction
    (fun t => offset t (L G t)) f g (L G) NG G ha halpha hreaction
      hstatef hstateg hbound hNG hG
  have hLG : ‖L G‖ ≤ H * ρ :=
    (hL G).trans (mul_le_mul_of_nonneg_left hρG hH)
  have hcoef : 0 ≤ ‖m‖ * Lalpha * (Real.sqrt T * ‖Q g‖ + ‖Q‖ * (H * ρ)) +
        Real.sqrt T * Lreaction :=
    add_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg m) Lalpha.coe_nonneg)
        (add_nonneg (mul_nonneg (Real.sqrt_nonneg T) (norm_nonneg (Q g)))
          (mul_nonneg (norm_nonneg Q)
            (mul_nonneg hH ((norm_nonneg G).trans hρG)))))
      (mul_nonneg (Real.sqrt_nonneg T) Lreaction.coe_nonneg)
  have hshift' : ‖NG - G‖ ≤
      (Real.sqrt T * ‖m‖ * a * ‖Q‖ +
        (‖m‖ * Lalpha * (Real.sqrt T * ‖Q g‖ + ‖Q‖ * (H * ρ)) +
          Real.sqrt T * Lreaction) * ‖J‖) * ‖f - g‖ := by
    calc
      ‖NG - G‖ ≤ Real.sqrt T * ‖m‖ * a * ‖Q (f - g)‖ +
          (‖m‖ * Lalpha * (Real.sqrt T * ‖Q g‖ + ‖Q‖ * ‖L G‖) +
            Real.sqrt T * Lreaction) * ‖J (f - g)‖ := hshift
      _ ≤ Real.sqrt T * ‖m‖ * a * (‖Q‖ * ‖f - g‖) +
          (‖m‖ * Lalpha * (Real.sqrt T * ‖Q g‖ + ‖Q‖ * (H * ρ)) +
            Real.sqrt T * Lreaction) * (‖J‖ * ‖f - g‖) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (Q.le_opNorm _)
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg T) (norm_nonneg m)) ha))
          (mul_le_mul
            (add_le_add
              (mul_le_mul_of_nonneg_left
                (add_le_add (le_refl (Real.sqrt T * ‖Q g‖))
                  (mul_le_mul_of_nonneg_left hLG (norm_nonneg Q)))
                (mul_nonneg (norm_nonneg m) Lalpha.coe_nonneg))
              le_rfl)
            (J.le_opNorm _) (norm_nonneg _) hcoef)
      _ = _ := by ring
  have h := tame_fixed_forcing_sub_norm_le hzero hR J hstate N A B C D hD hzeroN
    htame L hL hH hP hpoint F G hstateF hstateG hF hmeasG hshift' hκ hρF hρG hκlt
  convert h using 1
  · ring
end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
