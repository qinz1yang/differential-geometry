module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Analysis.InnerProductSpace.Perturbation
public import DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section

noncomputable section

open Bundle Set ContinuousLinearMap
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def metricCauchySchwarzBound
    (g : SmoothRiemannianMetric I M)
    (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (δ : ℝ) : Prop :=
  ∀ (x : M) (v w : TangentSpace I x),
    |h x v w| ≤ δ * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)
omit [Module.Finite ℝ E] in
theorem metricCauchySchwarzBound_mono
    (g : SmoothRiemannianMetric I M)
    (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {δ δ' : ℝ} (hle : δ ≤ δ') (hb : metricCauchySchwarzBound g h δ) :
    metricCauchySchwarzBound g h δ' := by
  intro x
  exact DifferentialGeometry.Analysis.InnerProductSpace.metricCauchySchwarzBound_mono
    (g.inner x) (h x) hle (hb x)
omit [Module.Finite ℝ E] in
theorem metricCauchySchwarzBound_min
    (g : SmoothRiemannianMetric I M)
    (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {δ δ' : ℝ} (hδ : metricCauchySchwarzBound g h δ)
    (hδ' : metricCauchySchwarzBound g h δ') :
    metricCauchySchwarzBound g h (min δ δ') := by
  intro x
  exact DifferentialGeometry.Analysis.InnerProductSpace.metricCauchySchwarzBound_min
    (g.inner x) (h x) (hδ x) (hδ' x)
abbrev gFibreOpBound
    (g : SmoothRiemannianMetric I M)
    (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (δ : ℝ) : Prop :=
  metricCauchySchwarzBound g h δ
noncomputable def perturbedInner
    (g : SmoothRiemannianMetric I M)
    (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  g.inner x + h x
omit [Module.Finite ℝ E] in
@[simp] lemma perturbedInner_apply
    (g : SmoothRiemannianMetric I M)
    (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (v w : TangentSpace I x) :
    perturbedInner g h x v w = g.inner x v w + h x v w := by
  simp only [perturbedInner, add_apply]
omit [Module.Finite ℝ E] in
theorem perturbedInner_symm
    (g : SmoothRiemannianMetric I M)
    (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hsymm : ∀ (x : M) (v w : TangentSpace I x), h x v w = h x w v)
    (x : M) (v w : TangentSpace I x) :
    perturbedInner g h x v w = perturbedInner g h x w v := by
  rw [perturbedInner_apply, perturbedInner_apply, g.symm x v w, hsymm x v w]
omit [Module.Finite ℝ E] in
private lemma abs_h_diag_le
    (g : SmoothRiemannianMetric I M)
    (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {δ : ℝ} (hδ : metricCauchySchwarzBound g h δ)
    (x : M) (v : TangentSpace I x) :
    |h x v v| ≤ δ * g.inner x v v := by
  have hnn : 0 ≤ g.inner x v v := metric_inner_self_nonneg (I := I) (M := M) g x v
  have hbound := hδ x v v
  have hsq : Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x v v) = g.inner x v v := by
    rw [← Real.sqrt_mul hnn, Real.sqrt_mul_self hnn]
  calc |h x v v|
      ≤ δ * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x v v) := hbound
    _ = δ * (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x v v)) := by ring
    _ = δ * g.inner x v v := by rw [hsq]
omit [Module.Finite ℝ E] in
theorem perturbedInner_self_lower_bound
    (g : SmoothRiemannianMetric I M)
    (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {δ : ℝ} (hδ : metricCauchySchwarzBound g h δ)
    (x : M) (v : TangentSpace I x) :
    (1 - δ) * g.inner x v v ≤ perturbedInner g h x v v := by
  have hgen :=
    DifferentialGeometry.Analysis.InnerProductSpace.perturbedInner_self_lower_bound
      (g.inner x) (h x) (fun u => metric_inner_self_nonneg (I := I) (M := M) g x u)
      (fun u w => hδ x u w) v
  simpa [perturbedInner, DifferentialGeometry.Analysis.InnerProductSpace.perturbedInner,
    add_apply] using hgen
omit [Module.Finite ℝ E] in
theorem perturbedInner_pos_of_metricCauchySchwarzBound
    (g : SmoothRiemannianMetric I M)
    (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ : metricCauchySchwarzBound g h δ)
    (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < perturbedInner g h x v v := by
  have hgen :=
    DifferentialGeometry.Analysis.InnerProductSpace.perturbedInner_pos_of_metricCauchySchwarzBound
      (g.inner x) (h x) (fun u hu => g.pos x u hu) hδ_lt (fun u w => hδ x u w) v hv
  simpa [perturbedInner, DifferentialGeometry.Analysis.InnerProductSpace.perturbedInner,
    add_apply] using hgen.1
omit [Module.Finite ℝ E] in
theorem perturbedInner_pos_of_gOpBound
    (g : SmoothRiemannianMetric I M)
    (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ : gFibreOpBound g h δ)
    (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < perturbedInner g h x v v :=
  perturbedInner_pos_of_metricCauchySchwarzBound g h hδ_lt hδ x v hv
omit [Module.Finite ℝ E] in
private lemma gSublevel_isVonNBounded
    (g : SmoothRiemannianMetric I M) (x : M) {r : ℝ} (hr : 0 < r) :
    Bornology.IsVonNBounded ℝ
      {v : TangentSpace I x | g.inner x v v < r} := by
  exact DifferentialGeometry.Analysis.InnerProductSpace.isVonNBounded_sublevel_smul
    (g.inner x) hr (g.isVonNBounded x)
omit [Module.Finite ℝ E] in
theorem perturbedInner_isVonNBounded
    (g : SmoothRiemannianMetric I M)
    (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ : metricCauchySchwarzBound g h δ)
    (x : M) :
    Bornology.IsVonNBounded ℝ
      {v : TangentSpace I x | perturbedInner g h x v v < 1} := by
  have hgen :=
    DifferentialGeometry.Analysis.InnerProductSpace.perturbedInner_isVonNBounded
      (g.inner x) (h x)
      (fun u => metric_inner_self_nonneg (I := I) (M := M) g x u)
      hδ_lt (fun u w => hδ x u w) (g.isVonNBounded x)
  simpa [perturbedInner, DifferentialGeometry.Analysis.InnerProductSpace.perturbedInner,
    add_apply] using hgen
end DifferentialGeometry.Analysis.Spectral.MetricRealization

end
