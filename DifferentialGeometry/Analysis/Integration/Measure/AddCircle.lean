module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Integration
public import DifferentialGeometry.Topology.Manifold.AddCircle
public import DifferentialGeometry.Analysis.Integration.Measure.DensityComparison

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace (AddCircle (1 : ℝ)) := borel _
private local instance : BorelSpace (AddCircle (1 : ℝ)) := ⟨rfl⟩

private theorem circle_paramDensity_pos
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (x : ℝ) :
    0 < paramDensity g (fun t : ℝ => (t : AddCircle (1 : ℝ))) x := by
  unfold paramDensity paramGramMatrix
  have hdim : Module.finrank ℝ ℝ = 1 := by simp
  let _ : Unique (Fin (Module.finrank ℝ ℝ)) := Equiv.unique (finCongr hdim)
  rw [Matrix.det_unique]
  apply Real.sqrt_pos.mpr
  apply g.pos
  exact fun h => (Tensor.Coordinates.chartModelBasis ℝ).ne_zero default
    ((AddCircle.bijective_mfderiv_coe x).1 (h.trans (map_zero _).symm))

theorem exists_integral_comp_coe_le_mul_riemannianVolumeMeasure
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : AddCircle (1 : ℝ) → ℝ,
      Continuous φ → (∀ z, 0 ≤ φ z) →
      (∫ x in Icc (0 : ℝ) 1, φ (x : AddCircle (1 : ℝ))) ≤
        C * ∫ z, φ z ∂riemannianVolumeMeasure (I := 𝓘(ℝ, ℝ))
          (M := AddCircle (1 : ℝ)) g := by
  let J := paramDensity g (fun t : ℝ => (t : AddCircle (1 : ℝ)))
  have hJ : Continuous J := by
    exact continuousOn_univ.mp (continuousOn_paramDensity g isOpen_univ
      (AddCircle.contMDiff_coe.of_le (by decide)).contMDiffOn)
  have hJpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < J x :=
    fun x _ => circle_paramDensity_pos g x
  obtain ⟨C₀, hC₀pos, hC₀⟩ := exists_pos_forall_integral_le_mul_integral_mul
    (a := (0 : ℝ)) (b := 1) zero_le_one hJ.continuousOn hJpos
  let c := Measure.addHaarScalarFactor (modelHaar (E := ℝ)) (volume : Measure ℝ)
  have hc : (0 : ℝ) < c := by
    exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (modelHaar (E := ℝ)) (volume : Measure ℝ)
  refine ⟨C₀ / c, div_pos hC₀pos hc, ?_⟩
  intro φ hφ hφ0
  have hφnonneg : ∀ x : ℝ, 0 ≤ φ (x : AddCircle (1 : ℝ)) := fun x => hφ0 _
  have hmain := hC₀ (fun x : ℝ => φ (x : AddCircle (1 : ℝ))) hφnonneg
  have heq : (∫ z, φ z ∂riemannianVolumeMeasure (I := 𝓘(ℝ, ℝ))
      (M := AddCircle (1 : ℝ)) g) =
      (c : ℝ) * ∫ x in Ioc (0 : ℝ) 1, J x * φ (x : AddCircle (1 : ℝ)) := by
    have he := integral_image_eq_integral_paramDensity_smul g isOpen_univ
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
    rw [(modelHaar (E := ℝ)).isAddLeftInvariant_eq_smul (volume : Measure ℝ),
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

end DifferentialGeometry.Integral.Measure
