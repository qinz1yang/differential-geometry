module

public import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.Regularization.Defs

@[expose] public section

section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem tendsto_integral_mul_of_bounded_tendsto_ae
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : X → ℝ} {w : ℝ → X → ℝ}
    (hwm : ∀ ε, Measurable (w ε))
    (hwb : ∀ ε, ∀ᵐ x ∂μ, 0 ≤ w ε x ∧ w ε x ≤ 1)
    (hwt : ∀ᵐ x ∂μ, Tendsto (fun ε => w ε x) (𝓝 0) (𝓝 (if a x = 0 then 0 else 1)))
    (hb : Integrable b μ) :
    Tendsto (fun ε => ∫ x, w ε x * b x ∂μ) (𝓝 0)
      (𝓝 (∫ x, if a x = 0 then 0 else b x ∂μ)) := by
  have hD := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := 𝓝 (0 : ℝ))
    (F := fun ε x => w ε x * b x)
    (f := fun x => (if a x = 0 then (0 : ℝ) else 1) * b x)
    (fun x => ‖b x‖)
    (Eventually.of_forall fun ε => (hwm ε).aestronglyMeasurable.mul hb.aestronglyMeasurable)
    (Eventually.of_forall fun ε => by
      filter_upwards [hwb ε] with x hx
      rw [norm_mul, Real.norm_of_nonneg hx.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hx.2)
    hb.norm
    (by
      filter_upwards [hwt] with x hx
      simpa only [ite_mul, zero_mul, one_mul] using hx.mul_const (b x))
  have hEq : (∫ x, (if a x = 0 then (0 : ℝ) else 1) * b x ∂μ) =
      ∫ x, if a x = 0 then 0 else b x ∂μ := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : a x = 0 <;> simp [h]
  rwa [hEq] at hD

end DifferentialGeometry.Analysis

end

end

section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem regularizedConformalWeight_zero (a f : ℂ → ℝ) (z : ℂ) :
    regularizedConformalWeight a f 0 z = if a z = 0 then 0 else 1 := by
  by_cases ha : a z = 0 <;>
    simp [regularizedConformalWeight, regularizedConformalCoefficient, ha]

theorem regularizedConformalWeight_mem_Icc_all {a f : ℂ → ℝ} {z : ℂ}
    (ha : 0 ≤ a z) (ε : ℝ) : regularizedConformalWeight a f ε z ∈ Set.Icc 0 1 := by
  by_cases hε : ε = 0
  · subst ε
    rw [regularizedConformalWeight_zero]
    split_ifs <;> constructor <;> norm_num
  · exact regularizedConformalWeight_mem_Icc ha hε

theorem tendsto_regularizedConformalWeight (a f : ℂ → ℝ) (z : ℂ) :
    Tendsto (fun ε : ℝ => regularizedConformalWeight a f ε z) (𝓝 0)
      (𝓝 (if a z = 0 then 0 else 1)) := by
  by_cases ha : a z = 0
  · simp [regularizedConformalWeight, regularizedConformalCoefficient, ha]
  · have h : ContinuousAt (fun ε : ℝ => regularizedConformalWeight a f ε z) 0 := by
      unfold regularizedConformalWeight regularizedConformalCoefficient
      exact continuousAt_const.div
        (continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const)) (by simpa)
    change Tendsto _ _ (𝓝 (regularizedConformalWeight a f 0 z)) at h
    simpa only [regularizedConformalWeight_zero] using h

theorem tendsto_integral_regularizedConformalWeight_comp
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : X → ℂ} {a f : ℂ → ℝ} {b : X → ℝ}
    (hc : Measurable c) (ha : Measurable a) (hf : Measurable f) (han : ∀ᵐ z ∂μ, 0 ≤ a (c z))
    (hb : Integrable b μ) :
    Tendsto (fun ε : ℝ => ∫ z, regularizedConformalWeight a f ε (c z) * b z ∂μ) (𝓝 0)
      (𝓝 (∫ z, if a (c z) = 0 then 0 else b z ∂μ)) := by
  have hw (ε : ℝ) : Measurable (fun z => regularizedConformalWeight a f ε (c z)) :=
    (ha.div (ha.add (measurable_const.mul ((measurable_const.mul hf).exp)))).comp hc
  exact tendsto_integral_mul_of_bounded_tendsto_ae
    (w := fun ε z => regularizedConformalWeight a f ε (c z)) hw
    (fun ε => by
      filter_upwards [han] with z hz
      exact regularizedConformalWeight_mem_Icc_all (f := f) hz ε)
    (Eventually.of_forall fun z => tendsto_regularizedConformalWeight a f (c z)) hb

theorem tendsto_integral_regularizedConformalWeight
    {μ : Measure ℂ} {a f b : ℂ → ℝ}
    (ha : Measurable a) (hf : Measurable f) (han : ∀ᵐ z ∂μ, 0 ≤ a z)
    (hb : Integrable b μ) :
    Tendsto (fun ε : ℝ => ∫ z, regularizedConformalWeight a f ε z * b z ∂μ) (𝓝 0)
      (𝓝 (∫ z, if a z = 0 then 0 else b z ∂μ)) :=
  tendsto_integral_regularizedConformalWeight_comp (c := id) measurable_id ha hf han hb

end DifferentialGeometry.Analysis

end

end

noncomputable section

open MeasureTheory Filter

namespace DifferentialGeometry.Analysis

theorem integrable_regularizedConformalWeight_comp_mul
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : X → ℂ} {a f : ℂ → ℝ} {b : X → ℝ}
    (hc : Measurable c) (ha : Measurable a) (hf : Measurable f)
    (han : ∀ᵐ z ∂μ, 0 ≤ a (c z)) (hb : Integrable b μ) (ε : ℝ) :
    Integrable (fun z => regularizedConformalWeight a f ε (c z) * b z) μ := by
  have hw : Measurable (regularizedConformalWeight a f ε) :=
    ha.div (ha.add (measurable_const.mul ((measurable_const.mul hf).exp)))
  apply hb.norm.mono' ((hw.comp hc).aestronglyMeasurable.mul hb.aestronglyMeasurable)
  filter_upwards [han] with z hz
  have hbound := regularizedConformalWeight_mem_Icc_all (f := f) hz ε
  change ‖regularizedConformalWeight a f ε (c z) * b z‖ ≤ ‖b z‖
  rw [norm_mul, Real.norm_of_nonneg hbound.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hbound.2

end DifferentialGeometry.Analysis
