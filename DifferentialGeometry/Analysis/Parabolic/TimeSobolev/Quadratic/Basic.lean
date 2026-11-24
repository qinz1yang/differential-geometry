module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Operator.Basic
public import DifferentialGeometry.Analysis.InnerProductSpace.QuadraticForm
public import DifferentialGeometry.Analysis.Calculus.Variations.MomentumPrimitive

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {T : ℝ}

noncomputable def timeQuad
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (u : timeL2 X T) : ℝ :=
  inner ℝ (timeOp A hA C hC u) u

omit [CompleteSpace X] in
theorem timeQuad_int
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (hT : 0 ≤ T)
    (u : timeL2 X T) :
    IntervalIntegrable (fun t ↦ inner ℝ (A t (u t)) (u t)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  change Integrable (fun t ↦ inner ℝ (A t (u t)) (u t)) (timeMeasure T)
  refine (L2.integrable_inner (timeOp A hA C hC u) u).congr ?_
  filter_upwards [timeOp_apply_ae A hA C hC u] with t ht
  rw [ht]

omit [CompleteSpace X] in
theorem timeQuad_eq_integral
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (hT : 0 ≤ T)
    (u : timeL2 X T) :
    timeQuad A hA C hC u =
      ∫ t in (0 : ℝ)..T, inner ℝ (A t (u t)) (u t) := by
  rw [timeQuad, MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le hT,
    ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [timeOp_apply_ae A hA C hC u] with t ht
  rw [ht]

omit [CompleteSpace X] in
theorem isBoundedUnder_norm_timeQuad {ι : Type*} {l : Filter ι}
    (A : ι → ℝ → X →L[ℝ] X)
    (hA : ∀ n, AEStronglyMeasurable (A n) (timeMeasure T))
    (C : ι → NNReal)
    (hC : ∀ n, ∀ᵐ t ∂timeMeasure T, ‖A n t‖ ≤ (C n : ℝ))
    (B : NNReal) (hB : ∀ᶠ n in l, ∀ᵐ t ∂timeMeasure T, ‖A n t‖ ≤ (B : ℝ))
    (u : ι → timeL2 X T)
    (hu : IsBoundedUnder (· ≤ ·) l (fun n ↦ ‖u n‖)) :
    IsBoundedUnder (· ≤ ·) l
      (fun n ↦ ‖timeQuad (A n) (hA n) (C n) (hC n) (u n)‖) := by
  obtain ⟨D₀, hD₀⟩ := hu
  let D : ℝ := max D₀ 0
  have hD : 0 ≤ D := le_max_right _ _
  have hnorm : ∀ᶠ n in l, ‖u n‖ ≤ D :=
    hD₀.mono fun _ hn ↦ hn.trans (le_max_left _ _)
  refine ⟨(B : ℝ) * D * D, ?_⟩
  change ∀ᶠ n in l, ‖timeQuad (A n) (hA n) (C n) (hC n) (u n)‖ ≤ _
  filter_upwards [hB, hnorm] with n hn hun
  have hop : timeOp (A n) (hA n) (C n) (hC n) = timeOp (A n) (hA n) B hn := by
    ext f
    filter_upwards [timeOp_apply_ae (A n) (hA n) (C n) (hC n) f,
      timeOp_apply_ae (A n) (hA n) B hn f] with t ht ht'
    exact ht.trans ht'.symm
  rw [timeQuad, hop]
  calc
    ‖inner ℝ (timeOp (A n) (hA n) B hn (u n)) (u n)‖ ≤
        ‖timeOp (A n) (hA n) B hn (u n)‖ * ‖u n‖ := norm_inner_le_norm _ _
    _ ≤ ((B : ℝ) * ‖u n‖) * ‖u n‖ := by
      exact mul_le_mul_of_nonneg_right
        (((timeOp (A n) (hA n) B hn).le_opNorm (u n)).trans
          (mul_le_mul_of_nonneg_right (timeOp_norm_le _ _ _ _) (norm_nonneg _)))
        (norm_nonneg _)
    _ ≤ (B : ℝ) * D * D :=
      mul_le_mul (mul_le_mul_of_nonneg_left hun B.coe_nonneg) hun
        (norm_nonneg _) (mul_nonneg B.coe_nonneg hD)

omit [CompleteSpace X] in
private theorem timeOp_nonneg
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (hpos : ∀ᵐ t ∂timeMeasure T, ∀ x, 0 ≤ inner ℝ (A t x) x)
    (u : timeL2 X T) :
    0 ≤ inner ℝ (timeOp A hA C hC u) u := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [timeOp_apply_ae A hA C hC u, hpos] with t hu ht
  rw [hu]
  exact ht (u t)

theorem timeOp_positive
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (hself : ∀ᵐ t ∂timeMeasure T, IsSelfAdjoint (A t))
    (hpos : ∀ᵐ t ∂timeMeasure T, ∀ x, 0 ≤ inner ℝ (A t x) x) :
    (timeOp A hA C hC).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨?_, ?_⟩
  · intro u v
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [timeOp_apply_ae A hA C hC u,
      timeOp_apply_ae A hA C hC v, hself] with t hu hv ht
    change inner ℝ ((timeOp A hA C hC u) t) (v t) =
      inner ℝ (u t) ((timeOp A hA C hC v) t)
    rw [hu, hv]
    exact ht.isSymmetric (u t) (v t)
  · intro u
    exact timeOp_nonneg A hA C hC hpos u

private theorem quad_convex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E →L[ℝ] E) (hL : L.IsPositive) :
    ConvexOn ℝ univ (fun x ↦ inner ℝ (L x) x) := by
  exact DifferentialGeometry.Analysis.InnerProductSpace.convexOn_quadraticForm L hL

private theorem weak_lsc_of_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ConvexOn ℝ univ f) (hc : Continuous f) :
    LowerSemicontinuous (fun x : WeakSpace ℝ E ↦ f ((toWeakSpace ℝ E).symm x)) := by
  exact DifferentialGeometry.Analysis.InnerProductSpace.lowerSemicontinuous_weakSpace hf hc

omit [CompleteSpace X] in
theorem timeQuad_nonneg
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (hpos : ∀ᵐ t ∂timeMeasure T, ∀ x, 0 ≤ inner ℝ (A t x) x)
    (u : timeL2 X T) :
    0 ≤ timeQuad A hA C hC u :=
  timeOp_nonneg A hA C hC hpos u

theorem timeQuad_convex
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (hself : ∀ᵐ t ∂timeMeasure T, IsSelfAdjoint (A t))
    (hpos : ∀ᵐ t ∂timeMeasure T, ∀ x, 0 ≤ inner ℝ (A t x) x) :
    ConvexOn ℝ univ (timeQuad A hA C hC) := by
  exact quad_convex _ (timeOp_positive A hA C hC hself hpos)

theorem timeQuad_weak_lsc
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (hself : ∀ᵐ t ∂timeMeasure T, IsSelfAdjoint (A t))
    (hpos : ∀ᵐ t ∂timeMeasure T, ∀ x, 0 ≤ inner ℝ (A t x) x) :
    LowerSemicontinuous
      (fun u : WeakSpace ℝ (timeL2 X T) ↦
        timeQuad A hA C hC ((toWeakSpace ℝ (timeL2 X T)).symm u)) := by
  apply weak_lsc_of_convex
  · exact timeQuad_convex A hA C hC hself hpos
  · exact DifferentialGeometry.Analysis.InnerProductSpace.continuous_quadraticForm (timeOp A hA C hC)

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {T : ℝ}

theorem mom_primitive
    (hT : 0 < T)
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (u : timeH1 X T) (F : timeL2 X T)
    (hEuler : ∀ v : timeH1 X T, v.initial = 0 → v.toFun T = 0 →
      2 * inner ℝ (timeOp A hA C hC u.deriv) v.deriv +
        inner ℝ F v.toFunL2 = 0) :
    ∃ c : X, (fun t ↦ (2 : ℝ) • A t (u.deriv t))
      =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
        fun t ↦ c + ∫ r in (0 : ℝ)..t, F r := by
  have hFint : IntegrableOn (fun t ↦ F t) (Icc (0 : ℝ) T) volume :=
    (Lp.memLp F).integrable (by norm_num)
  have hEulerInt : ∀ v : timeH1 X T, v.initial = 0 → v.toFun T = 0 →
      2 * inner ℝ (timeOp A hA C hC u.deriv) v.deriv +
        ∫ t in Icc (0 : ℝ) T, inner ℝ (F t) (v.toFun t) = 0 := by
    intro v hv0 hvT
    have h := hEuler v hv0 hvT
    have hinner : inner ℝ F v.toFunL2 =
        ∫ t in Icc (0 : ℝ) T, inner ℝ (F t) (v.toFun t) := by
      rw [MeasureTheory.L2.inner_def]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [show v.toFunL2 =ᵐ[volume.restrict (Icc (0 : ℝ) T)] v.toFun by
        simpa only [timeMeasure, timeH1.toFunL2] using
          (TimeSobolev.coeFn_ofContinuousOn v.continuousOn_toFun)] with t ht
      rw [ht]
    rw [hinner] at h
    exact h
  exact DifferentialGeometry.Analysis.Calculus.Variations.exists_primitive_of_weak_euler
    hT A hA C hC u (fun t ↦ F t) hFint hEulerInt

theorem mom_rep_cont
    (hT : 0 < T)
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (u : timeH1 X T) (F : timeL2 X T)
    (hEuler : ∀ v : timeH1 X T, v.initial = 0 → v.toFun T = 0 →
      2 * inner ℝ (timeOp A hA C hC u.deriv) v.deriv +
        inner ℝ F v.toFunL2 = 0) :
    ∃ c : X,
      ((fun t ↦ (2 : ℝ) • A t (u.deriv t))
        =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
          fun t ↦ c + ∫ r in (0 : ℝ)..t, F r) ∧
      ContinuousOn (fun t ↦ c + ∫ r in (0 : ℝ)..t, F r)
        (Icc (0 : ℝ) T) := by
  obtain ⟨c, hc⟩ := mom_primitive hT A hA C hC u F hEuler
  refine ⟨c, hc, continuousOn_const.add ?_⟩
  have hFIcc : IntegrableOn (fun t ↦ F t) (Icc (0 : ℝ) T) volume :=
    (Lp.memLp F).integrable (by norm_num)
  have hcont := continuousOn_primitive_interval (a := (0 : ℝ)) (b := T)
    (f := fun t ↦ F t) (μ := volume) (by
      rw [uIcc_of_le hT.le]
      exact hFIcc)
  rwa [uIcc_of_le hT.le] at hcont

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end
