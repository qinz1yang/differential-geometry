module

public import DifferentialGeometry.Analysis.Complex.BoundaryLens.Geometry
public import DifferentialGeometry.Analysis.Complex.CircleRotation
public import DifferentialGeometry.Topology.LoopSpace.WeaklyMonotone
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

section

noncomputable section

open Set MeasureTheory

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem quadratic_sum_comp_rotation
    (B : F →L[ℝ] F →L[ℝ] ℝ) (L : ℂ →L[ℝ] F) (ζ : Circle) :
    B (L (rotation ζ 1)) (L (rotation ζ 1)) +
      B (L (rotation ζ Complex.I)) (L (rotation ζ Complex.I)) =
        B (L 1) (L 1) + B (L Complex.I) (L Complex.I) := by
  have hζ : (ζ : ℂ) = (ζ : ℂ).re • (1 : ℂ) + (ζ : ℂ).im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im (ζ : ℂ)).symm
  have hζI : (ζ : ℂ) * Complex.I = -(ζ : ℂ).im • (1 : ℂ) + (ζ : ℂ).re • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hs : (ζ : ℂ).re ^ 2 + (ζ : ℂ).im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (ζ : ℂ)
    simp only [Complex.normSq_apply, Circle.norm_coe, one_pow] at h
    nlinarith
  have hL1 := congrArg L hζ
  have hLI := congrArg L hζI
  simp only [map_add, map_smul] at hL1 hLI
  rw [rotation_apply, rotation_apply, mul_one, hL1, hLI]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  calc
    _ = ((ζ : ℂ).re ^ 2 + (ζ : ℂ).im ^ 2) *
      (B (L 1) (L 1) + B (L Complex.I) (L Complex.I)) := by ring
    _ = _ := by rw [hs, one_mul]

theorem integral_quadratic_fderiv_comp_rotation_preimage
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (f : ℂ → F) (ζ : Circle) (s : Set ℂ) :
    (∫ z in rotation ζ ⁻¹' s,
      (A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z 1)
          (fderiv ℝ (f ∘ rotation ζ) z 1) +
        A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z Complex.I)
          (fderiv ℝ (f ∘ rotation ζ) z Complex.I)) / 2) =
      ∫ z in s,
        (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
          A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2 := by
  let e := rotation ζ
  have hd (z : ℂ) : fderiv ℝ (f ∘ rotation ζ) z =
      (fderiv ℝ f (rotation ζ z)).comp (rotation ζ).toContinuousLinearMap :=
    e.toContinuousLinearEquiv.comp_right_fderiv (f := f) (x := z)
  have hp (z : ℂ) :
      (A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z 1)
          (fderiv ℝ (f ∘ rotation ζ) z 1) +
        A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z Complex.I)
          (fderiv ℝ (f ∘ rotation ζ) z Complex.I)) / 2 =
      (A (f (rotation ζ z)) (fderiv ℝ f (rotation ζ z) 1) (fderiv ℝ f (rotation ζ z) 1) +
        A (f (rotation ζ z)) (fderiv ℝ f (rotation ζ z) Complex.I)
          (fderiv ℝ f (rotation ζ z) Complex.I)) / 2 := by
    rw [hd]
    change (A (f (rotation ζ z)) (fderiv ℝ f (rotation ζ z) (rotation ζ 1))
      (fderiv ℝ f (rotation ζ z) (rotation ζ 1)) +
      A (f (rotation ζ z)) (fderiv ℝ f (rotation ζ z) (rotation ζ Complex.I))
        (fderiv ℝ f (rotation ζ z) (rotation ζ Complex.I))) / 2 = _
    rw [quadratic_sum_comp_rotation (A (f (rotation ζ z)))
      (fderiv ℝ f (rotation ζ z)) ζ]
  simp_rw [hp]
  exact e.measurePreserving.setIntegral_preimage_emb e.toMeasurableEquiv.measurableEmbedding
    (fun z : ℂ => (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
      A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2) s

theorem integral_quadratic_fderiv_comp_rotation_closedBall
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (f : ℂ → F) (ζ : Circle) (R : ℝ) :
    (∫ z in Metric.closedBall (0 : ℂ) R,
      (A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z 1)
          (fderiv ℝ (f ∘ rotation ζ) z 1) +
        A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z Complex.I)
          (fderiv ℝ (f ∘ rotation ζ) z Complex.I)) / 2) =
      ∫ z in Metric.closedBall (0 : ℂ) R,
        (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
          A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2 := by
  have hs : rotation ζ ⁻¹' Metric.closedBall (0 : ℂ) R = Metric.closedBall (0 : ℂ) R := by
    ext z
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right,
      LinearIsometryEquiv.norm_map]
  simpa only [hs] using integral_quadratic_fderiv_comp_rotation_preimage A f ζ
    (Metric.closedBall (0 : ℂ) R)

end DifferentialGeometry.Analysis

end

end

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Topology
open scoped NNReal

namespace CircleDeg1Lift

theorem continuous_mul_translate (ψ : CircleDeg1Lift) (hψ : Continuous ψ) (d : ℝ) :
    Continuous (ψ * (CircleDeg1Lift.translate (Multiplicative.ofAdd d) : CircleDeg1Lift)) := by
  change Continuous (fun t : ℝ => ψ (d + t))
  exact hψ.comp (continuous_const.add continuous_id)

theorem sub_le_two_thirds_mul_translate (ψ : CircleDeg1Lift)
    (h₁ : ψ (1 / 3 : ℝ) = ψ 0 + 1 / 3)
    (h₂ : ψ (2 / 3 : ℝ) = ψ 0 + 2 / 3) (d : ℝ)
    {a b : ℝ} (hab : b - a ≤ 1 / 3) :
    (ψ * (CircleDeg1Lift.translate (Multiplicative.ofAdd d) : CircleDeg1Lift)) b -
      (ψ * (CircleDeg1Lift.translate (Multiplicative.ofAdd d) : CircleDeg1Lift)) a ≤ 2 / 3 := by
  change ψ (d + b) - ψ (d + a) ≤ 2 / 3
  exact ψ.sub_le_two_thirds_of_map_thirds h₁ h₂ (by linarith)

end CircleDeg1Lift

namespace DifferentialGeometry.Analysis

theorem preimage_rotated_boundaryLens (ζ : Circle) (r : ℝ) :
    rotation ζ ⁻¹' (Metric.closedBall (rotation ζ (-1)) r ∩ Metric.closedBall (0 : ℂ) 1) =
      boundaryLens r := by
  ext z
  simp only [boundaryLens, mem_preimage, mem_inter_iff, Metric.mem_closedBall,
    dist_zero_right, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.dist_map]

theorem preimage_rotated_annular_cap (ζ : Circle) (r R : ℝ) :
    rotation ζ ⁻¹' ({z : ℂ | dist z (rotation ζ (-1)) ∈ Icc r R} ∩
      Metric.closedBall (0 : ℂ) 1) =
      {z : ℂ | dist z (-1) ∈ Icc r R} ∩ Metric.closedBall (0 : ℂ) 1 := by
  ext z
  simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, Metric.mem_closedBall,
    dist_zero_right, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.dist_map]

theorem lipschitzWith_comp_rotation {M : Type*} [PseudoEMetricSpace M]
    {f : ℂ → M} {K : ℝ≥0} (hf : LipschitzWith K f) (ζ : Circle) :
    LipschitzWith K (f ∘ rotation ζ) := by
  simpa only [mul_one] using hf.comp (rotation ζ).isometry.lipschitzWith

theorem mapsTo_comp_rotation_closedDisk {M : Type*} {f : ℂ → M} {S : Set M}
    (hf : MapsTo f (Metric.closedBall (0 : ℂ) 1) S) (ζ : Circle) :
    MapsTo (f ∘ rotation ζ) (Metric.closedBall (0 : ℂ) 1) S := by
  intro z hz
  apply hf
  simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hz

theorem circle_trace_comp_rotation {M : Type*} (f : ℂ → M) (Γ : loopCircle → M)
    (ψ : ℝ → ℝ)
    (htrace : ∀ t : ℝ, f (circleMap 0 1 (2 * Real.pi * t)) = Γ (ψ t : loopCircle))
    (d t : ℝ) :
    (f ∘ rotation (Circle.exp (2 * Real.pi * d))) (circleMap 0 1 (2 * Real.pi * t)) =
      Γ (ψ (d + t) : loopCircle) := by
  rw [Function.comp_apply, rotation_exp_circleMap,
    show 2 * Real.pi * d + 2 * Real.pi * t = 2 * Real.pi * (d + t) by ring, htrace]

theorem circle_lift_trace_comp_rotation {M : Type*} (f : ℂ → M) (Γ : loopCircle → M)
    (ψ : CircleDeg1Lift)
    (htrace : ∀ t : ℝ, f (circleMap 0 1 (2 * Real.pi * t)) = Γ (ψ t : loopCircle))
    (d t : ℝ) :
    (f ∘ rotation (Circle.exp (2 * Real.pi * d))) (circleMap 0 1 (2 * Real.pi * t)) =
      Γ ((ψ * (CircleDeg1Lift.translate (Multiplicative.ofAdd d) :
        CircleDeg1Lift)) t : loopCircle) :=
  circle_trace_comp_rotation f Γ ψ htrace d t

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integral_quadratic_fderiv_comp_rotation_boundaryLens
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (f : ℂ → F) (ζ : Circle) (r : ℝ) :
    (∫ z in boundaryLens r,
      (A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z 1)
          (fderiv ℝ (f ∘ rotation ζ) z 1) +
        A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z Complex.I)
          (fderiv ℝ (f ∘ rotation ζ) z Complex.I)) / 2) =
      ∫ z in Metric.closedBall (rotation ζ (-1)) r ∩ Metric.closedBall (0 : ℂ) 1,
        (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
          A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2 := by
  simpa only [preimage_rotated_boundaryLens] using
    integral_quadratic_fderiv_comp_rotation_preimage A f ζ
      (Metric.closedBall (rotation ζ (-1)) r ∩ Metric.closedBall (0 : ℂ) 1)

theorem integral_quadratic_fderiv_comp_rotation_annular_cap
    (A : F → F →L[ℝ] F →L[ℝ] ℝ) (f : ℂ → F) (ζ : Circle) (r R : ℝ) :
    (∫ z in {z : ℂ | dist z (-1) ∈ Icc r R} ∩ Metric.closedBall (0 : ℂ) 1,
      (A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z 1)
          (fderiv ℝ (f ∘ rotation ζ) z 1) +
        A (f (rotation ζ z)) (fderiv ℝ (f ∘ rotation ζ) z Complex.I)
          (fderiv ℝ (f ∘ rotation ζ) z Complex.I)) / 2) =
      ∫ z in {z : ℂ | dist z (rotation ζ (-1)) ∈ Icc r R} ∩ Metric.closedBall (0 : ℂ) 1,
        (A (f z) (fderiv ℝ f z 1) (fderiv ℝ f z 1) +
          A (f z) (fderiv ℝ f z Complex.I) (fderiv ℝ f z Complex.I)) / 2 := by
  simpa only [preimage_rotated_annular_cap] using
    integral_quadratic_fderiv_comp_rotation_preimage A f ζ
      ({z : ℂ | dist z (rotation ζ (-1)) ∈ Icc r R} ∩ Metric.closedBall (0 : ℂ) 1)

end DifferentialGeometry.Analysis

end
