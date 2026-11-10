module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
public import DifferentialGeometry.Analysis.InnerProductSpace.TraceNorm

@[expose] public section

noncomputable section
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

local instance instLC017_DifferentialGeometry_Geometry_Curvature_RicciTraceEstimate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative (leviCivitaConnection (I := I) g) ∞ :=
  LeviCivita_isContMDiff g

theorem abs_ricci_difference_le_of_riemann_difference
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M]
    (g h gRef : SmoothRiemannianMetric I M) (x : M) (C : ℝ)
    (hR : ∀ u v w : TangentSpace I x,
      let d := riemannOp (leviCivitaConnection g) x u v w - riemannOp (leviCivitaConnection h) x u v w
      Real.sqrt (gRef.inner x d d) ≤
        C * Real.sqrt (gRef.inner x u u) * Real.sqrt (gRef.inner x v v) *
          Real.sqrt (gRef.inner x w w)) (v w : TangentSpace I x) :
    |ricciTensor g x v w - ricciTensor h x v w| ≤
      (Module.finrank ℝ E : ℝ) * C *
        Real.sqrt (gRef.inner x v v) * Real.sqrt (gRef.inner x w w) :=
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
  obtain ⟨b, hb⟩ := exists_orthonormal_basis gRef x
  have hinv := metricInverseInBasis_of_orthonormal gRef b hb
  let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    ricciEndo g x v w - ricciEndo h x v w
  let Ac : TangentSpace I x →L[ℝ] TangentSpace I x := A.toContinuousLinearMap
  have htraceSum : ricciTensor g x v w - ricciTensor h x v w =
      ∑ i, b.repr (A (b i)) i := by
    rw [ricciTensor_apply, ricciTensor_apply, ← map_sub,
      LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    rfl
  have htrace : ricciTensor g x v w - ricciTensor h x v w =
      LinearMap.trace ℝ (TangentSpace I x) A := by
    rw [htraceSum, LinearMap.trace_eq_matrix_trace ℝ b A]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  have hinner : ∀ a c : TangentSpace I x, inner ℝ a c = gRef.inner x a c :=
    fun a c => rfl
  have hnorm : ∀ a : TangentSpace I x, ‖a‖ = Real.sqrt (gRef.inner x a a) := by
    intro a
    rw [norm_eq_sqrt_real_inner, hinner]
  let M : ℝ := C * Real.sqrt (gRef.inner x v v) * Real.sqrt (gRef.inner x w w)
  have hM_nonneg : 0 ≤ M := by
    by_cases hv : v = 0
    · simp [M, hv]
    by_cases hw : w = 0
    · simp [M, hw]
    have hvpos : 0 < Real.sqrt (gRef.inner x v v) :=
      Real.sqrt_pos.mpr (gRef.pos x v hv)
    have hwpos : 0 < Real.sqrt (gRef.inner x w w) :=
      Real.sqrt_pos.mpr (gRef.pos x w hw)
    let d := riemannOp (leviCivitaConnection g) x v v w - riemannOp (leviCivitaConnection h) x v v w
    have hnn : 0 ≤ Real.sqrt (gRef.inner x d d) := Real.sqrt_nonneg _
    have hbd : Real.sqrt (gRef.inner x d d) ≤
        C * Real.sqrt (gRef.inner x v v) * Real.sqrt (gRef.inner x v v) *
          Real.sqrt (gRef.inner x w w) := by
      simpa only [d] using hR v v w
    have hprod : 0 < Real.sqrt (gRef.inner x v v) *
        Real.sqrt (gRef.inner x v v) * Real.sqrt (gRef.inner x w w) :=
      mul_pos (mul_pos hvpos hvpos) hwpos
    have hCP : 0 ≤ C * (Real.sqrt (gRef.inner x v v) *
        Real.sqrt (gRef.inner x v v) * Real.sqrt (gRef.inner x w w)) :=
      hnn.trans (by simpa only [mul_assoc] using hbd)
    have hC : 0 ≤ C := (mul_nonneg_iff_of_pos_right hprod).mp hCP
    simp only [M]
    exact mul_nonneg (mul_nonneg hC hvpos.le) hwpos.le
  have hbound : ‖Ac‖ ≤ M := by
    apply Ac.opNorm_le_bound hM_nonneg
    intro u
    calc
      ‖Ac u‖ = Real.sqrt (gRef.inner x (Ac u) (Ac u)) := hnorm _
      _ = Real.sqrt (gRef.inner x
          (riemannOp (leviCivitaConnection g) x u v w - riemannOp (leviCivitaConnection h) x u v w)
          (riemannOp (leviCivitaConnection g) x u v w - riemannOp (leviCivitaConnection h) x u v w)) := by
        rw [show Ac u = riemannOp (leviCivitaConnection g) x u v w -
          riemannOp (leviCivitaConnection h) x u v w from rfl]
      _ ≤ C * Real.sqrt (gRef.inner x u u) * Real.sqrt (gRef.inner x v v) *
            Real.sqrt (gRef.inner x w w) := by
        simpa only using hR u v w
      _ = M * ‖u‖ := by
        rw [hnorm u]
        simp only [M]
        ring
  calc
    _ = |LinearMap.trace ℝ (TangentSpace I x) A| := by rw [htrace]
    _ = |LinearMap.trace ℝ (TangentSpace I x) Ac.toLinearMap| := rfl
    _ ≤ (Module.finrank ℝ (TangentSpace I x) : ℝ) * ‖Ac‖ :=
      DifferentialGeometry.Analysis.InnerProductSpace.abs_trace_le_finrank_mul_opNorm Ac
    _ ≤ (Module.finrank ℝ E : ℝ) *
        (C * Real.sqrt (gRef.inner x v v) * Real.sqrt (gRef.inner x w w)) := by
      rw [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl]
      exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
    _ = (Module.finrank ℝ E : ℝ) * C *
        Real.sqrt (gRef.inner x v v) * Real.sqrt (gRef.inner x w w) := by ring

end DifferentialGeometry.Geometry.Curvature
