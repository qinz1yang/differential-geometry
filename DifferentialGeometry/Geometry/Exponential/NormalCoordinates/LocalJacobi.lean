module

public import DifferentialGeometry.Analysis.ODE.Gronwall.SecondOrder
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit.Basic
public import DifferentialGeometry.Geometry.Exponential.Radial
public import DifferentialGeometry.Geometry.TensorField.Defs
public import Mathlib.Geometry.Manifold.Riemannian.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open _root_.Bundle Set _root_.Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [PseudoEMetricSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_uniform_gronwall_scale (n : ℕ) (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 0 < K → ∀ s : ℝ,
      0 ≤ s → s ≤ c / Real.sqrt K →
        gronwallBound 0 (max (Real.sqrt (n : ℝ) * K * s ^ 2) 1)
          (Real.sqrt (n : ℝ) * K * s ^ 2) 1 ≤ 1 / 4 := by
  obtain ⟨κ, B, hκ, hB, hsmall⟩ :=
    exists_gron_smallK (D := 1) (B₀ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hnR : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hdiv : 0 < κ / Real.sqrt (n : ℝ) := div_pos hκ hnR
  refine ⟨Real.sqrt (κ / Real.sqrt (n : ℝ)), Real.sqrt_pos.mpr hdiv, ?_⟩
  intro K hK s hs0 hs
  have hKpos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hs2 : s ^ 2 ≤ (Real.sqrt (κ / Real.sqrt (n : ℝ)) / Real.sqrt K) ^ 2 :=
    (sq_le_sq₀ hs0 (div_nonneg (Real.sqrt_nonneg _) hKpos.le)).2 hs
  have hquot : (Real.sqrt (κ / Real.sqrt (n : ℝ)) / Real.sqrt K) ^ 2 =
      κ / Real.sqrt (n : ℝ) / K := by
    rw [div_pow, Real.sq_sqrt hdiv.le, Real.sq_sqrt hK.le]
  have hkey : Real.sqrt (n : ℝ) * K * s ^ 2 ≤ κ := by
    have h3 : K * s ^ 2 ≤ κ / Real.sqrt (n : ℝ) :=
      (mul_le_mul_of_nonneg_left (hs2.trans_eq hquot) hK.le).trans_eq (by
        field_simp)
    calc Real.sqrt (n : ℝ) * K * s ^ 2
        = Real.sqrt (n : ℝ) * (K * s ^ 2) := by ring
      _ ≤ Real.sqrt (n : ℝ) * (κ / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 hnR.le
      _ = κ := by field_simp
  have hnonneg : 0 ≤ Real.sqrt (n : ℝ) * K * s ^ 2 :=
    mul_nonneg (mul_nonneg hnR.le hK.le) (sq_nonneg s)
  have hbound := hsmall hnonneg hkey
  simp only [mul_one] at hbound
  linarith

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
