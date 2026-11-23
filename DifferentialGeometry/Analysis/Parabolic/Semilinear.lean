module

public import Mathlib.Topology.MetricSpace.Contracting
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Regularity.C1Representative
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeOperatorH1

@[expose] public section

section

noncomputable section

open MeasureTheory Filter Set

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {T : ℝ}

theorem timeH1.exists_timeH1_deriv_of_eq_timeOp
    (u : timeH1 Y T) (v : timeH1 X T) (f : timeH1 Y T)
    (A : ℝ → X →L[ℝ] Y) (hA : ContDiffOn ℝ 1 A (Icc (0 : ℝ) T))
    (hAm : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal) (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (heq : u.deriv = timeOp A hAm C hC v.toFunL2 + f.toFunL2) :
    ∃ w : timeH1 Y T,
      w.toFunL2 = u.deriv ∧
      (∀ t ∈ Icc (0 : ℝ) T, w.toFun t = A t (v.toFun t) + f.toFun t) ∧
      (w.deriv =ᵐ[timeMeasure T]
        fun t => _root_.deriv A t (v.toFun t) + A t (v.deriv t) + f.deriv t) ∧
      ContDiffOn ℝ 1 u.toFun (Icc (0 : ℝ) T) ∧
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt u.toFun
        (A t (v.toFun t) + f.toFun t) (Icc (0 : ℝ) T) t) := by
  let w := timeOpH1 A hA v + f
  have hw : w.toFunL2 = u.deriv := by
    have hp := congrArg (fun L : timeH1 X T →L[ℝ] timeL2 Y T => L v)
      (toTimeL2_comp_timeOpH1 A hA hAm C hC)
    change (timeOpH1 A hA v).toFunL2 = timeOp A hAm C hC v.toFunL2 at hp
    change timeH1.toTimeL2 Y T (timeOpH1 A hA v + f) = _
    rw [map_add, timeH1.toTimeL2_apply, timeH1.toTimeL2_apply, hp, heq]
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      w.toFun t = A t (v.toFun t) + f.toFun t := by
    rw [timeH1.toFun_add _ _ ht, timeOpH1_toFun A hA v ht]
  have hrep : u.deriv =ᵐ[timeMeasure T] w.toFun := by
    rw [← hw]
    exact coeFn_ofContinuousOn w.continuousOn_toFun
  have hC1 : ContDiffOn ℝ 1 u.toFun (Icc (0 : ℝ) T) := by
    rcases lt_trichotomy T 0 with hT | rfl | hT
    · rw [Icc_eq_empty (not_le.mpr hT)]
      exact contDiffOn_empty
    · intro t ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst t
      simpa only [Icc_self] using
        (contDiffWithinAt_singleton : ContDiffWithinAt ℝ 1 u.toFun {0} 0)
    · exact (toFun_c1_of_rep hT u w.toFun w.continuousOn_toFun hrep).1
  refine ⟨w, hw, hpoint, ?_, hC1, ?_⟩
  · change (timeOpH1 A hA v).deriv + f.deriv =ᵐ[timeMeasure T] _
    filter_upwards [Lp.coeFn_add (timeOpH1 A hA v).deriv f.deriv,
      timeOpH1_deriv_ae A hA v] with t hsum ht
    rw [hsum, Pi.add_apply, ht]
  · intro t ht
    rw [← hpoint t ht]
    exact u.hasDerivWithinAt_toFun_of_continuousOn w.continuousOn_toFun hrep ht

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end

end

noncomputable section

open MeasureTheory Set Filter

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {E F₂ F₁ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]

private theorem norm_comp_sub_le
    (B : F₂ →L[ℝ] E) {C r d : ℝ} (hB : ‖B‖ ≤ C) (hC : 0 ≤ C)
    (x y : F₂) (hxy : ‖x - y‖ ≤ r * d) :
    ‖B x - B y‖ ≤ C * r * d := by
  rw [← map_sub]
  calc
    ‖B (x - y)‖ ≤ ‖B‖ * ‖x - y‖ := B.le_opNorm _
    _ ≤ C * ‖x - y‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
    _ ≤ C * (r * d) := mul_le_mul_of_nonneg_left hxy hC
    _ = C * r * d := (mul_assoc C r d).symm

theorem dist_semilinearForcingMap_le
    (B₂ : F₂ →L[ℝ] E) (B₁ : F₁ →L[ℝ] E)
    (U₂ : E → F₂) (U₁ : E → F₁)
    {C₂ C₁ : NNReal}
    (hB₂ : ‖B₂‖ ≤ (C₂ : ℝ)) (hB₁ : ‖B₁‖ ≤ (C₁ : ℝ))
    {T : ℝ}
    (hU₂ : ∀ f f', ‖U₂ f - U₂ f'‖ ≤ (1 + T) * ‖f - f'‖)
    (hU₁ : ∀ f f', ‖U₁ f - U₁ f'‖ ≤ 2 * Real.sqrt T * ‖f - f'‖)
    (f f' : E) :
    dist (B₂ (U₂ f) + B₁ (U₁ f)) (B₂ (U₂ f') + B₁ (U₁ f')) ≤
      ((C₂ : ℝ) * (1 + T) + (C₁ : ℝ) * (2 * Real.sqrt T)) * dist f f' := by
  have h₂ : ‖B₂ (U₂ f) - B₂ (U₂ f')‖ ≤
      (C₂ : ℝ) * (1 + T) * ‖f - f'‖ :=
    norm_comp_sub_le B₂ hB₂ C₂.coe_nonneg (U₂ f) (U₂ f') (hU₂ f f')
  have h₁ : ‖B₁ (U₁ f) - B₁ (U₁ f')‖ ≤
      (C₁ : ℝ) * (2 * Real.sqrt T) * ‖f - f'‖ :=
    norm_comp_sub_le B₁ hB₁ C₁.coe_nonneg (U₁ f) (U₁ f') (hU₁ f f')
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(B₂ (U₂ f) + B₁ (U₁ f)) - (B₂ (U₂ f') + B₁ (U₁ f'))‖ ≤ _
  rw [add_sub_add_comm]
  calc
    ‖(B₂ (U₂ f) - B₂ (U₂ f')) + (B₁ (U₁ f) - B₁ (U₁ f'))‖ ≤
        ‖B₂ (U₂ f) - B₂ (U₂ f')‖ + ‖B₁ (U₁ f) - B₁ (U₁ f')‖ := norm_add_le _ _
    _ ≤ (C₂ : ℝ) * (1 + T) * ‖f - f'‖ +
        (C₁ : ℝ) * (2 * Real.sqrt T) * ‖f - f'‖ := add_le_add h₂ h₁
    _ = ((C₂ : ℝ) * (1 + T) + (C₁ : ℝ) * (2 * Real.sqrt T)) * ‖f - f'‖ :=
      (add_mul _ _ _).symm

theorem contractingWith_semilinearForcingMap
    (B₂ : F₂ →L[ℝ] E) (B₁ : F₁ →L[ℝ] E)
    (U₂ : E → F₂) (U₁ : E → F₁)
    {C₂ C₁ : NNReal}
    (hB₂ : ‖B₂‖ ≤ (C₂ : ℝ)) (hB₁ : ‖B₁‖ ≤ (C₁ : ℝ))
    {T : ℝ} (hT : 0 ≤ T)
    (hU₂ : ∀ f f', ‖U₂ f - U₂ f'‖ ≤ (1 + T) * ‖f - f'‖)
    (hU₁ : ∀ f f', ‖U₁ f - U₁ f'‖ ≤ 2 * Real.sqrt T * ‖f - f'‖)
    (hsmall : (C₂ : ℝ) * (1 + T) + (C₁ : ℝ) * (2 * Real.sqrt T) < 1) :
    ContractingWith
      (NNReal.mk ((C₂ : ℝ) * (1 + T) + (C₁ : ℝ) * (2 * Real.sqrt T))
        (add_nonneg
          (mul_nonneg C₂.coe_nonneg (by linarith))
          (mul_nonneg C₁.coe_nonneg (by positivity))))
      (fun f : E => B₂ (U₂ f) + B₁ (U₁ f)) := by
  refine ⟨?_, ?_⟩
  · rw [← NNReal.coe_lt_coe]
    simpa only [NNReal.coe_mk, NNReal.coe_one] using hsmall
  · refine LipschitzWith.of_dist_le_mul (fun f f' => ?_)
    simpa only [NNReal.coe_mk] using
      dist_semilinearForcingMap_le B₂ B₁ U₂ U₁ hB₂ hB₁ hU₂ hU₁ f f'

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem exists_semilinear_timeH1_solution
    {T : ℝ} (hT : 0 < T)
    (L : Y →L[ℝ] X)
    (ι₂ : Y →L[ℝ] X) (ι₁ : Z →L[ℝ] X)
    (A₂ : ℝ → Y →L[ℝ] X)
    (hA₂ : ∀ y, AEStronglyMeasurable (fun t => A₂ t y) (timeMeasure T))
    (C₂ : NNReal) (hC₂ : ∀ᵐ t ∂timeMeasure T, ‖A₂ t‖ ≤ (C₂ : ℝ))
    (A₁ : ℝ → Z →L[ℝ] X)
    (hA₁ : ∀ z, AEStronglyMeasurable (fun t => A₁ t z) (timeMeasure T))
    (C₁ : NNReal) (hC₁ : ∀ᵐ t ∂timeMeasure T, ‖A₁ t‖ ≤ (C₁ : ℝ))
    (U₂ : timeL2 X T → timeL2 Y T)
    (U₁ : timeL2 X T → timeL2 Z T)
    (sol : timeL2 X T → timeH1 X T)
    (u₀ : Z) (f₀ : timeL2 X T)
    (hinit : ∀ f, (sol f).initial = ι₁ u₀)
    (hderiv : ∀ f, (sol f).deriv =
      L.compLpL 2 (timeMeasure T) (U₂ f) + f)
    (hU₂ : ∀ f f', ‖U₂ f - U₂ f'‖ ≤ (1 + T) * ‖f - f'‖)
    (hU₁ : ∀ f f', ‖U₁ f - U₁ f'‖ ≤ 2 * Real.sqrt T * ‖f - f'‖)
    (hdom₂ : ∀ f, (fun t => ι₂ (U₂ f t)) =ᵐ[timeMeasure T] (sol f).toFun)
    (hdom₁ : ∀ f, (fun t => ι₁ (U₁ f t)) =ᵐ[timeMeasure T] (sol f).toFun)
    (hsmall : (C₂ : ℝ) * (1 + T) + (C₁ : ℝ) * (2 * Real.sqrt T) < 1) :
    ∃! u : timeH1 X T,
      u.initial = ι₁ u₀ ∧
      ∃ f : timeL2 X T,
        u = sol f ∧
        f = Lp.multiplicationOperator A₂ hA₂ C₂ hC₂ (U₂ f) +
          Lp.multiplicationOperator A₁ hA₁ C₁ hC₁ (U₁ f) + f₀ ∧
        (fun t => ι₂ (U₂ f t)) =ᵐ[timeMeasure T] u.toFun ∧
        (fun t => ι₁ (U₁ f t)) =ᵐ[timeMeasure T] u.toFun ∧
        u.deriv =ᵐ[timeMeasure T] fun t =>
          L (U₂ f t) + A₂ t (U₂ f t) + A₁ t (U₁ f t) + f₀ t := by
  let B₂ : timeL2 Y T →L[ℝ] timeL2 X T :=
    Lp.multiplicationOperator A₂ hA₂ C₂ hC₂
  let B₁ : timeL2 Z T →L[ℝ] timeL2 X T :=
    Lp.multiplicationOperator A₁ hA₁ C₁ hC₁
  let F : timeL2 X T → timeL2 X T :=
    fun f => B₂ (U₂ f) + B₁ (U₁ f) + f₀
  have hbase : ContractingWith
      (NNReal.mk ((C₂ : ℝ) * (1 + T) + (C₁ : ℝ) * (2 * Real.sqrt T))
        (add_nonneg
          (mul_nonneg C₂.coe_nonneg (by linarith [hT.le]))
          (mul_nonneg C₁.coe_nonneg (by positivity))))
      (fun f : timeL2 X T => B₂ (U₂ f) + B₁ (U₁ f)) :=
    contractingWith_semilinearForcingMap B₂ B₁ U₂ U₁
      (Lp.multiplicationOperator_norm_le A₂ hA₂ C₂ hC₂)
      (Lp.multiplicationOperator_norm_le A₁ hA₁ C₁ hC₁) hT.le hU₂ hU₁ hsmall
  have hcontr : ContractingWith
      (NNReal.mk ((C₂ : ℝ) * (1 + T) + (C₁ : ℝ) * (2 * Real.sqrt T))
        (add_nonneg
          (mul_nonneg C₂.coe_nonneg (by linarith [hT.le]))
          (mul_nonneg C₁.coe_nonneg (by positivity)))) F := by
    refine ⟨hbase.1, ?_⟩
    refine LipschitzWith.of_dist_le_mul (fun f f' => ?_)
    change dist (B₂ (U₂ f) + B₁ (U₁ f) + f₀)
      (B₂ (U₂ f') + B₁ (U₁ f') + f₀) ≤
        ((C₂ : ℝ) * (1 + T) + (C₁ : ℝ) * (2 * Real.sqrt T)) * dist f f'
    rw [dist_add_right]
    exact hbase.2.dist_le_mul f f'
  let fstar := ContractingWith.fixedPoint F hcontr
  have hfix : F fstar = fstar := ContractingWith.fixedPoint_isFixedPt hcontr
  have hfstar : fstar = B₂ (U₂ fstar) + B₁ (U₁ fstar) + f₀ := by
    simpa only [F] using hfix.symm
  have hderiv_star : (sol fstar).deriv =ᵐ[timeMeasure T] fun t =>
      L (U₂ fstar t) + A₂ t (U₂ fstar t) + A₁ t (U₁ fstar t) + f₀ t := by
    have hd : (sol fstar).deriv =
        L.compLpL 2 (timeMeasure T) (U₂ fstar) + fstar := hderiv fstar
    have hd' : (sol fstar).deriv =
        L.compLpL 2 (timeMeasure T) (U₂ fstar) +
          (B₂ (U₂ fstar) + B₁ (U₁ fstar) + f₀) := by
      rw [hd]
      exact congrArg
        (fun z => L.compLpL 2 (timeMeasure T) (U₂ fstar) + z) hfstar
    rw [hd']
    filter_upwards [Lp.coeFn_add (L.compLpL 2 (timeMeasure T) (U₂ fstar))
        (B₂ (U₂ fstar) + B₁ (U₁ fstar) + f₀),
      ContinuousLinearMap.coeFn_compLpL L (U₂ fstar),
      Lp.multiplicationOperator_apply_ae A₂ hA₂ C₂ hC₂ (U₂ fstar),
      Lp.multiplicationOperator_apply_ae A₁ hA₁ C₁ hC₁ (U₁ fstar),
      Lp.coeFn_add (B₂ (U₂ fstar)) (B₁ (U₁ fstar)),
      Lp.coeFn_add (B₂ (U₂ fstar) + B₁ (U₁ fstar)) f₀]
      with t hsum hL h₂ h₁ hsum21 hsum0
    rw [hsum, Pi.add_apply, hsum0, Pi.add_apply, hsum21, Pi.add_apply, hL, h₂, h₁]
    abel
  refine ⟨sol fstar, ⟨hinit fstar, fstar, rfl, hfstar, hdom₂ fstar,
    hdom₁ fstar, hderiv_star⟩, ?_⟩
  intro u hu
  obtain ⟨-, f, huf, hf, -, -, -⟩ := hu
  have hff : f = fstar := by
    apply hcontr.fixedPoint_unique'
    · change F f = f
      simpa only [F] using hf.symm
    · change F fstar = fstar
      exact hfix
  rw [huf, hff]

theorem exists_timeH1_deriv_of_semilinear_equation
    {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {T : ℝ}
    (u : timeH1 X T) (v : timeH1 Y T) (F : timeH1 X T)
    (L : Y →L[ℝ] X) (A : ℝ → Y →L[ℝ] X)
    (B : ℝ → Y →L[ℝ] X)
    (hB : ContDiffOn ℝ 1 B (Set.Icc (0 : ℝ) T))
    (hBm : AEStronglyMeasurable B (timeMeasure T))
    (D : NNReal) (hD : ∀ᵐ t ∂timeMeasure T, ‖B t‖ ≤ (D : ℝ))
    (hB_eq : ∀ t, B t = L + A t)
    (hu : u.deriv = timeOp B hBm D hD v.toFunL2 + F.toFunL2) :
    ∃ w : timeH1 X T,
      w.toFunL2 = u.deriv ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, w.toFun t =
        L (v.toFun t) + A t (v.toFun t) + F.toFun t) ∧
      (w.deriv =ᵐ[timeMeasure T] fun t =>
        L (v.deriv t) + _root_.deriv A t (v.toFun t) +
          A t (v.deriv t) + F.deriv t) ∧
      ContDiffOn ℝ 1 u.toFun (Set.Icc (0 : ℝ) T) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt u.toFun
        (L (v.toFun t) + A t (v.toFun t) + F.toFun t)
        (Set.Icc (0 : ℝ) T) t) := by
  obtain ⟨w, hw, hwp, hwd, hC1, hpoint⟩ :=
    u.exists_timeH1_deriv_of_eq_timeOp v F B hB hBm D hD hu
  refine ⟨w, hw, ?_, ?_, hC1, ?_⟩
  · intro t ht
    rw [hwp t ht, hB_eq t, add_apply]
  · filter_upwards [hwd] with t ht
    rw [ht]
    have hderivB : _root_.deriv B t = _root_.deriv A t := by
      have hBfun : B = fun s => L + A s := funext hB_eq
      rw [hBfun]
      exact _root_.deriv_const_add (f := A) L
    rw [hderivB, hB_eq t, add_apply]
    abel
  · intro t ht
    have hval : B t (v.toFun t) + F.toFun t =
        L (v.toFun t) + A t (v.toFun t) + F.toFun t := by
      rw [hB_eq t, add_apply]
    rw [← hval]
    exact hpoint t ht

end Parabolic
end Analysis
end DifferentialGeometry
