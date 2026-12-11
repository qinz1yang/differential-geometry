module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Integration
public import DifferentialGeometry.Topology.Manifold.AddCircle

@[expose] public section

section

noncomputable section

open MeasureTheory Set

namespace MeasureTheory

theorem exists_pos_forall_integral_le_mul_integral_mul {a b : ℝ} (hab : a ≤ b)
    {J : ℝ → ℝ} (hJ : ContinuousOn J (Icc a b))
    (hJpos : ∀ x ∈ Icc a b, 0 < J x) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ → ℝ, 0 ≤ w →
      (∫ x in a..b, w x) ≤ C * ∫ x in a..b, J x * w x := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hJ
  have hJ0 : 0 < J x₀ := hJpos x₀ hx₀
  refine ⟨(J x₀)⁻¹, inv_pos.2 hJ0, ?_⟩
  intro w hw
  by_cases hwi : IntervalIntegrable w volume a b
  · have hJuIcc : ContinuousOn J (uIcc a b) := by
      simpa only [uIcc_of_le hab] using hJ
    have hJwi : IntervalIntegrable (fun x : ℝ => J x * w x) volume a b :=
      hwi.continuousOn_mul hJuIcc
    have hCwi : IntervalIntegrable (fun x : ℝ => (J x₀)⁻¹ * (J x * w x)) volume a b :=
      hJwi.const_mul (J x₀)⁻¹
    calc
      (∫ x in a..b, w x) ≤
          ∫ x in a..b, (J x₀)⁻¹ * (J x * w x) := by
        apply intervalIntegral.integral_mono_on hab hwi hCwi
        intro x hx
        have hle : J x₀ ≤ J x := hmin hx
        have hw0 : 0 ≤ w x := hw x
        calc
          w x = (J x₀)⁻¹ * (J x₀ * w x) := by
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hJ0), one_mul]
          _ ≤ (J x₀)⁻¹ * (J x * w x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hw0)
              (inv_nonneg.mpr hJ0.le)
      _ = (J x₀)⁻¹ * ∫ x in a..b, J x * w x := by
        rw [intervalIntegral.integral_const_mul]
  · have hJwi : ¬ IntervalIntegrable (fun x : ℝ => J x * w x) volume a b := by
      intro h
      have hJinv : ContinuousOn (fun x : ℝ => (J x)⁻¹) (Icc a b) :=
        ContinuousOn.inv₀ hJ fun x hx => ne_of_gt (hJpos x hx)
      have hprod : IntegrableOn (fun x : ℝ => (J x)⁻¹ * (J x * w x))
          (Ioc a b) volume :=
        IntegrableOn.continuousOn_mul_of_subset hJinv h.1 isCompact_Icc
          measurableSet_Ioc Ioc_subset_Icc_self
      have heq : (fun x : ℝ => (J x)⁻¹ * (J x * w x)) =ᵐ[volume.restrict (Ioc a b)] w := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hxJ : J x ≠ 0 := ne_of_gt (hJpos x (Ioc_subset_Icc_self hx))
        rw [← mul_assoc, inv_mul_cancel₀ hxJ, one_mul]
      have hw_on : IntegrableOn w (Ioc a b) volume := hprod.congr_fun_ae heq
      exact hwi ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hw_on)
    rw [intervalIntegral.integral_undef hwi, intervalIntegral.integral_undef hJwi, mul_zero]

end MeasureTheory

end

end

noncomputable section

open MeasureTheory Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Integration.Measure

private local instance : MeasurableSpace (AddCircle (1 : ℝ)) := borel _
private local instance : BorelSpace (AddCircle (1 : ℝ)) := ⟨rfl⟩

private theorem circle_paramDensity_pos
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (x : ℝ) :
    0 < Parametric.paramDensity g (fun t : ℝ => (t : AddCircle (1 : ℝ))) x := by
  unfold Parametric.paramDensity Parametric.paramGramMatrix
  have hdim : Module.finrank ℝ ℝ = 1 := by simp
  let _ : Unique (Fin (Module.finrank ℝ ℝ)) := Equiv.unique (finCongr hdim)
  rw [Matrix.det_unique]
  apply Real.sqrt_pos.mpr
  apply g.pos
  exact fun h => (Multilinear.Coordinates.chartModelBasis ℝ).ne_zero default
    ((AddCircle.bijective_mfderiv_coe x).1 (h.trans (map_zero _).symm))

theorem exists_integral_comp_coe_le_mul_riemannianVolumeMeasure
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : AddCircle (1 : ℝ) → ℝ,
      Continuous φ → (∀ z, 0 ≤ φ z) →
      (∫ x in Icc (0 : ℝ) 1, φ (x : AddCircle (1 : ℝ))) ≤
        C * ∫ z, φ z ∂Riemannian.riemannianVolumeMeasure (I := 𝓘(ℝ, ℝ))
          (M := AddCircle (1 : ℝ)) g := by
  let J := Parametric.paramDensity g (fun t : ℝ => (t : AddCircle (1 : ℝ)))
  have hJ : Continuous J := by
    exact continuousOn_univ.mp (Parametric.continuousOn_paramDensity g isOpen_univ
      (AddCircle.contMDiff_coe.of_le (by decide)).contMDiffOn)
  have hJpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < J x :=
    fun x _ => circle_paramDensity_pos g x
  obtain ⟨C₀, hC₀pos, hC₀⟩ := exists_pos_forall_integral_le_mul_integral_mul
    (a := (0 : ℝ)) (b := 1) zero_le_one hJ.continuousOn hJpos
  let c := Measure.addHaarScalarFactor (Chart.modelHaar (E := ℝ)) (volume : Measure ℝ)
  have hc : (0 : ℝ) < c := by
    exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (Chart.modelHaar (E := ℝ)) (volume : Measure ℝ)
  refine ⟨C₀ / c, div_pos hC₀pos hc, ?_⟩
  intro φ hφ hφ0
  have hφnonneg : ∀ x : ℝ, 0 ≤ φ (x : AddCircle (1 : ℝ)) := fun x => hφ0 _
  have hmain := hC₀ (fun x : ℝ => φ (x : AddCircle (1 : ℝ))) hφnonneg
  have heq : (∫ z, φ z ∂Riemannian.riemannianVolumeMeasure (I := 𝓘(ℝ, ℝ))
      (M := AddCircle (1 : ℝ)) g) =
      (c : ℝ) * ∫ x in Ioc (0 : ℝ) 1, J x * φ (x : AddCircle (1 : ℝ)) := by
    have he := Analysis.Measure.Parametric.integral_image_eq_integral_paramDensity_smul g isOpen_univ
      measurableSet_Ioc (subset_univ _)
      (AddCircle.contMDiff_coe.of_le (by decide)).contMDiffOn
      (show InjOn (fun t : ℝ => (t : AddCircle (1 : ℝ))) (Ioc 0 1) from by
        intro x hx y hy hxy
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (1 : ℝ)) (a := 0)
          (by simpa using hx) (by simpa using hy)).mp hxy)
      φ hφ.aestronglyMeasurable
    rw [show (fun t : ℝ => (t : AddCircle (1 : ℝ))) '' Ioc 0 1 = univ by
      simpa only [zero_add] using AddCircle.coe_image_Ioc_eq (1 : ℝ) (0 : ℝ),
      Measure.restrict_univ] at he
    rw [(Chart.modelHaar (E := ℝ)).isAddLeftInvariant_eq_smul (volume : Measure ℝ),
      Measure.restrict_smul, integral_smul_nnreal_measure] at he
    exact he
  rw [integral_Icc_eq_integral_Ioc, heq]
  have hmain' : (∫ x in Ioc (0 : ℝ) 1, φ (x : AddCircle (1 : ℝ))) ≤
      C₀ * ∫ x in Ioc (0 : ℝ) 1, J x * φ (x : AddCircle (1 : ℝ)) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using hmain
  calc
    (∫ x in Ioc (0 : ℝ) 1, φ (x : AddCircle (1 : ℝ))) ≤
        C₀ * ∫ x in Ioc (0 : ℝ) 1, J x * φ (x : AddCircle (1 : ℝ)) := hmain'
    _ = (C₀ / c) * (c * ∫ x in Ioc (0 : ℝ) 1,
        J x * φ (x : AddCircle (1 : ℝ))) := by
      field_simp [ne_of_gt hc]

end DifferentialGeometry.Analysis.Integration.Measure
