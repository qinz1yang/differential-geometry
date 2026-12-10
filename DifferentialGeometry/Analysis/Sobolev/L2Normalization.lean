module

public import DifferentialGeometry.Analysis.Integration.LpNorm
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import DifferentialGeometry.Geometry.Operator.Laplacian.Basic

public section

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration

noncomputable section

open MeasureTheory Set Bundle Manifold Function
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_l2_normalized_smul
    (g : SmoothRiemannianMetric I M) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hφpos : 0 < eLpNorm φ 2 (riemannianVolumeMeasure I M g))
    (hgrad : MemLp (fun x : M => Real.sqrt (g.inner x
      (gradFun (I := I) g φ x) (gradFun (I := I) g φ x))) 2
        (riemannianVolumeMeasure I M g)) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ v ∧
      support v ⊆ support φ ∧
      (∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1 ∧
      Integrable (fun x => g.inner x (gradFun (I := I) g v x)
        (gradFun (I := I) g v x)) (riemannianVolumeMeasure I M g) ∧
      (∫ x, g.inner x (gradFun (I := I) g v x)
          (gradFun (I := I) g v x)
          ∂(riemannianVolumeMeasure I M g)) =
        (eLpNorm (fun x : M => Real.sqrt (g.inner x
          (gradFun (I := I) g φ x) (gradFun (I := I) g φ x))) 2
            (riemannianVolumeMeasure I M g)).toReal ^ 2 /
          (eLpNorm φ 2 (riemannianVolumeMeasure I M g)).toReal ^ 2 := by
  classical
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  let N : ℝ := (eLpNorm φ 2 μ).toReal
  let c : ℝ := N⁻¹
  let v : M → ℝ := c • φ
  have hφmem : MemLp φ 2 μ :=
    hφ.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hNpos : 0 < N := by
    exact ENNReal.toReal_pos hφpos.ne' hφmem.eLpNorm_ne_top
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have hvsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ v := by
    rw [show v = (fun _ : M => c) • φ by
      funext x
      rfl]
    exact (contMDiff_const (I := I) (I' := 𝓘(ℝ, ℝ)) (c := c)).smul
      (I := 𝓘(ℝ, ℝ)) hφ
  refine ⟨v, hvsmooth, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply Function.mem_support.mpr
    intro hφx
    apply Function.mem_support.mp hx
    simp only [v, Pi.smul_apply, smul_eq_mul, hφx, mul_zero]
  · have hφsq := integral_sq_eq_l2 hφmem
    calc
      (∫ x, v x ^ 2 ∂μ) = ∫ x, c ^ 2 * φ x ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [v, Pi.smul_apply, smul_eq_mul]
        ring
      _ = c ^ 2 * ∫ x, φ x ^ 2 ∂μ := by
        rw [integral_const_mul]
      _ = 1 := by
        rw [hφsq]
        dsimp only [c, N]
        rw [inv_pow]
        exact inv_mul_cancel₀ (pow_ne_zero 2 hNne)
  · let gp : M → ℝ := fun x => Real.sqrt (g.inner x
      (gradFun (I := I) g φ x) (gradFun (I := I) g φ x))
    have hgp_sq : ∀ x : M, gp x ^ 2 =
        g.inner x (gradFun (I := I) g φ x) (gradFun (I := I) g φ x) := by
      intro x
      dsimp only [gp]
      rw [sq, Real.mul_self_sqrt]
      by_cases hzero : gradFun (I := I) g φ x = 0
      · rw [hzero, map_zero]
      · exact (g.pos x _ hzero).le
    have hgrad_v : ∀ x : M, gradFun (I := I) g v x =
        c • gradFun (I := I) g φ x := by
      intro x
      exact Operator.gradFun_const_smul (I := I) g c
        (hφ.mdifferentiableAt (by norm_num))
    have henergy : ∀ x : M,
        g.inner x (gradFun (I := I) g v x) (gradFun (I := I) g v x) =
          c ^ 2 * gp x ^ 2 := by
      intro x
      rw [hgrad_v x, (g.inner x).map_smul, smul_apply,
        (g.inner x (gradFun (I := I) g φ x)).map_smul, smul_eq_mul,
        smul_eq_mul, hgp_sq x]
      ring
    have hgp_int := integral_sq_eq_l2 hgrad
    have henergy_int : Integrable (fun x =>
        g.inner x (gradFun (I := I) g v x) (gradFun (I := I) g v x)) μ :=
      (hgrad.integrable_sq.const_mul (c ^ 2)).congr
        (Filter.Eventually.of_forall fun x => (henergy x).symm)
    exact henergy_int
  · let gp : M → ℝ := fun x => Real.sqrt (g.inner x
      (gradFun (I := I) g φ x) (gradFun (I := I) g φ x))
    have hgp_sq : ∀ x : M, gp x ^ 2 =
        g.inner x (gradFun (I := I) g φ x) (gradFun (I := I) g φ x) := by
      intro x
      dsimp only [gp]
      rw [sq, Real.mul_self_sqrt]
      by_cases hzero : gradFun (I := I) g φ x = 0
      · rw [hzero, map_zero]
      · exact (g.pos x _ hzero).le
    have hgrad_v : ∀ x : M, gradFun (I := I) g v x =
        c • gradFun (I := I) g φ x := by
      intro x
      exact Operator.gradFun_const_smul (I := I) g c
        (hφ.mdifferentiableAt (by norm_num))
    have henergy : ∀ x : M,
        g.inner x (gradFun (I := I) g v x) (gradFun (I := I) g v x) =
          c ^ 2 * gp x ^ 2 := by
      intro x
      rw [hgrad_v x, (g.inner x).map_smul, smul_apply,
        (g.inner x (gradFun (I := I) g φ x)).map_smul, smul_eq_mul,
        smul_eq_mul, hgp_sq x]
      ring
    have hgp_int := integral_sq_eq_l2 hgrad
    calc
      (∫ x, g.inner x (gradFun (I := I) g v x)
          (gradFun (I := I) g v x) ∂μ) = ∫ x, c ^ 2 * gp x ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        exact henergy x
      _ = c ^ 2 * ∫ x, gp x ^ 2 ∂μ := by
        rw [integral_const_mul]
      _ = (eLpNorm gp 2 μ).toReal ^ 2 /
          (eLpNorm φ 2 μ).toReal ^ 2 := by
        rw [hgp_int]
        dsimp only [c, N]
        rw [div_eq_mul_inv, inv_pow]
        ring

end DifferentialGeometry.Analysis.Sobolev
