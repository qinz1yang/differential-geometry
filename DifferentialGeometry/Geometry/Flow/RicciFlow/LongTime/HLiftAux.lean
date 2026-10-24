import Mathlib
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EmbeddingInverseComparison
import DifferentialGeometry.Geometry.Metric.LocalIsometryCovering
import DifferentialGeometry.Geometry.Metric.Path.Composition
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Geometry.Metric.Path.LengthComparison

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem isPathLiftOn_contMDiffOn_C1_S86 {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    {F : X → Y} (hF : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ F) {γ : ℝ → Y}
    {z : X} {a t : ℝ} {η : ℝ → X} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a t))
    (hη : IsPathLiftOn F γ z a t η) : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 η (Icc a t) := by
  exact DifferentialGeometry.IsPathLiftOn.contMDiffOn_one hF hγ hη

theorem pathELength_le_comp {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [∀ x : X, ENorm (TangentSpace (𝓡 3) x)] [∀ y : Y, ENorm (TangentSpace (𝓡 3) y)]
    (F : X → Y) {η : ℝ → X} {a b : ℝ} (C : NNReal)
    (hη : ∀ᵐ t ∂MeasureTheory.volume.restrict (Ioo a b), MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) η t)
    (hF : ∀ᵐ t ∂MeasureTheory.volume.restrict (Ioo a b), MDifferentiableAt (𝓡 3) (𝓡 3) F (η t))
    (hnorm : ∀ᵐ t ∂MeasureTheory.volume.restrict (Ioo a b),
      ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 3) η t 1‖ₑ ≤
        (C : ENNReal) * ‖mfderiv (𝓡 3) (𝓡 3) F (η t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) η t 1)‖ₑ) :
    pathELength (𝓡 3) η a b ≤ (C : ENNReal) * pathELength (𝓡 3) (F ∘ η) a b := by
  exact Manifold.pathELength_le_comp_of_enorm_mfderiv_le F C hη hF hnorm

theorem ofReal_sqrt_le_two_mul (a b : ℝ) (h : a ≤ 2 * b) :
    ENNReal.ofReal (Real.sqrt a) ≤ ((2 : NNReal) : ENNReal) * ENNReal.ofReal (Real.sqrt b) := by
  have h1 : Real.sqrt a ≤ 2 * Real.sqrt b := by
    calc Real.sqrt a ≤ Real.sqrt (2 * b) := Real.sqrt_le_sqrt h
      _ = Real.sqrt 2 * Real.sqrt b := Real.sqrt_mul (by norm_num) b
      _ ≤ 2 * Real.sqrt b := by
        gcongr
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
  calc ENNReal.ofReal (Real.sqrt a) ≤ ENNReal.ofReal (2 * Real.sqrt b) :=
        ENNReal.ofReal_le_ofReal h1
    _ = ((2 : NNReal) : ENNReal) * ENNReal.ofReal (Real.sqrt b) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        simp

end DifferentialGeometry.RicciFlow.LongTime
