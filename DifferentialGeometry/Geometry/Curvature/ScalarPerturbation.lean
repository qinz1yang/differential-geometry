module

public import DifferentialGeometry.Geometry.Curvature.RicciSharpUniformPerturbation
public import DifferentialGeometry.Geometry.Curvature.ScalarTrace
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.GradientFormula

@[expose] public section

noncomputable section
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
theorem abs_scalar_curvature_sub_le_of_ricci_operator_difference
    (g h gRef : SmoothRiemannianMetric I M) (x : M) (C : ℝ)
    (hRicci : ∀ v : TangentSpace I x,
      let d := ricciSharp g x v - ricciSharp h x v
      Real.sqrt (gRef.inner x d d) ≤ C * Real.sqrt (gRef.inner x v v)) :
    |metricScalarAt g x - metricScalarAt h x| ≤ (Module.finrank ℝ E : ℝ) * C :=
  let C₀ := (gRef.toRiemannianMetric).toCore x
  letI : NormedAddCommGroup (TangentSpace I x) :=
    C₀.toNormedAddCommGroupOfTopology
      (gRef.toRiemannianMetric.continuousAt x)
      (gRef.toRiemannianMetric.isVonNBounded x)
  letI : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology C₀
      (gRef.toRiemannianMetric.continuousAt x)
      (gRef.toRiemannianMetric.isVonNBounded x)
  by
  classical
  let A : TangentSpace I x →L[ℝ] TangentSpace I x := ricciSharp g x - ricciSharp h x
  have htrace : metricScalarAt g x - metricScalarAt h x =
      LinearMap.trace ℝ (TangentSpace I x) A.toLinearMap := by
    rw [metricScalar_eq_trace_ricciSharp, metricScalar_eq_trace_ricciSharp, ← map_sub]
    rfl
  have hinner : ∀ a c : TangentSpace I x, inner ℝ a c = gRef.inner x a c :=
    fun a c => rfl
  have hnorm : ∀ a : TangentSpace I x, ‖a‖ = Real.sqrt (gRef.inner x a a) := by
    intro a
    rw [norm_eq_sqrt_real_inner, hinner]
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound : ‖A‖ ≤ M := by
    apply A.opNorm_le_bound hM
    intro v
    calc
      ‖A v‖ = Real.sqrt (gRef.inner x (A v) (A v)) := hnorm _
      _ ≤ C * Real.sqrt (gRef.inner x v v) := by
        simpa only [A, sub_apply] using hRicci v
      _ ≤ M * ‖v‖ := by
        rw [hnorm v]
        exact mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _)
  have hmain : |metricScalarAt g x - metricScalarAt h x| ≤
      (Module.finrank ℝ E : ℝ) * M := by
    calc
      _ = |LinearMap.trace ℝ (TangentSpace I x) A.toLinearMap| := by rw [htrace]
      _ ≤ (Module.finrank ℝ (TangentSpace I x) : ℝ) * ‖A‖ :=
        DifferentialGeometry.Analysis.InnerProductSpace.abs_trace_le_finrank_mul_opNorm A
      _ ≤ (Module.finrank ℝ E : ℝ) * M := by
        rw [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl]
        exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
  by_cases hn : Module.finrank ℝ E = 0
  · simpa [hn] using hmain
  · have hpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hn
    have hpos' : 0 < Module.finrank ℝ (TangentSpace I x) := by
      rw [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl]
      exact hpos
    let b := Module.finBasis ℝ (TangentSpace I x)
    let v : TangentSpace I x := b ⟨0, hpos'⟩
    have hv : v ≠ 0 := b.ne_zero ⟨0, hpos'⟩
    have hvpos : 0 < Real.sqrt (gRef.inner x v v) :=
      Real.sqrt_pos.mpr (gRef.pos x v hv)
    have hC : 0 ≤ C := by
      have hric := hRicci v
      have hnn : 0 ≤ Real.sqrt (gRef.inner x
          (ricciSharp g x v - ricciSharp h x v)
          (ricciSharp g x v - ricciSharp h x v)) := Real.sqrt_nonneg _
      have hCP : 0 ≤ C * Real.sqrt (gRef.inner x v v) :=
        hnn.trans (by simpa only using hric)
      exact (mul_nonneg_iff_of_pos_right hvpos).mp hCP
    rw [show M = C by simp only [M, max_eq_left hC]] at hmain
    exact hmain
omit [NeZero (Module.finrank ℝ E)] in
theorem abs_scalar_curvature_sub_le_of_small_metric_derivatives
    (g gRef : SmoothRiemannianMetric I M) (x : M) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (hsmall : ∀ k : ℕ, k ≤ 2 → metricDerivNorm k g gRef gRef x ≤ ε)
    (K : ℝ) (hRicci : ∀ v : TangentSpace I x,
      Real.sqrt (gRef.inner x (ricciSharp gRef x v) (ricciSharp gRef x v)) ≤
        K * Real.sqrt (gRef.inner x v v)) :
    |metricScalarAt g x - metricScalarAt gRef x| ≤
      (Module.finrank ℝ E : ℝ) *
        ((240 * (Module.finrank ℝ E : ℝ) * ε + ε * K) / (1 - ε)) := by
  apply abs_scalar_curvature_sub_le_of_ricci_operator_difference g gRef gRef x
  intro v
  have hε0 : 0 ≤ ε := (Real.sqrt_nonneg _).trans (hsmall 0 (by norm_num))
  have hdenom : 0 < 1 - ε := by linarith
  have h := ricciSharp_difference_bound_of_small_metric_derivatives g gRef x ε hε hsmall v
  dsimp only at h ⊢
  apply h.trans
  calc
    _ ≤ (240 * (Module.finrank ℝ E : ℝ) * ε * Real.sqrt (gRef.inner x v v) +
        ε * (K * Real.sqrt (gRef.inner x v v))) / (1 - ε) :=
      div_le_div_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hRicci v) hε0)) hdenom.le
    _ = _ := by ring

end DifferentialGeometry.Geometry.Curvature
