import Mathlib.Topology.Sequences
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ScalarNorm
import DifferentialGeometry.Analysis.Integration.Measure.AddCircle
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Compactness.Basic
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.ScalarContinuous
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleDerivative
import DifferentialGeometry.Analysis.Sobolev.AddCircle.Holder

noncomputable section

open scoped Manifold ContDiff Topology InnerProductSpace
open Set MeasureTheory Filter

namespace AddCircle

open DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem exists_scalarH1ToContinuous_coe_sub_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : TensorHs g 0 0 1) (x y : ℝ),
      x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      |(scalarH1ToContinuous g u) (x : AddCircle (1 : ℝ)) -
        (scalarH1ToContinuous g u) (y : AddCircle (1 : ℝ))| ≤
        C * ‖u‖ * Real.sqrt |x - y| := by
  exact exists_norm_representative_sub_le_sqrt_dist g

theorem exists_scalarH1PiToContinuous_coe_sub_le {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : PiLp 2 (fun _ : ι => TensorHs g 0 0 1)) (x y : ℝ),
      x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      ‖scalarH1PiToContinuous g u (x : AddCircle (1 : ℝ)) -
        scalarH1PiToContinuous g u (y : AddCircle (1 : ℝ))‖ ≤
        C * ‖u‖ * Real.sqrt |x - y| := by
  obtain ⟨C, hC, hscalar⟩ := exists_norm_representative_sub_le_sqrt_dist g
  refine ⟨C, hC, ?_⟩
  intro u x y hx hy
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change |scalarH1ToContinuous g (u i) (x : AddCircle (1 : ℝ)) -
    scalarH1ToContinuous g (u i) (y : AddCircle (1 : ℝ))| ≤ _
  exact (hscalar (u i) x y hx hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u i) hC) (Real.sqrt_nonneg _))

end AddCircle

end
