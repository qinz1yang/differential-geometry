module

public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed


open scoped Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

def pointedMetricSeq (p : M) (gSeq : ℕ → SmoothRiemannianMetric I M) :
    PointedRiemannianSeq.{u, uE, uH} (I := I) where
  obj n :=
    { M := M
      topology := inferInstance
      charted := inferInstance
      smooth := inferInstance
      sigmaCompact := inferInstance
      t2 := inferInstance
      t2TangentBundle := inferInstance
      basepoint := p
      metric := gSeq n }

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
@[simp] theorem pointedMetricSeq_obj_M (p : M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (n : ℕ) : ((pointedMetricSeq p gSeq).obj n).M = M :=
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem pointedMetricSeq_obj_topology (p : M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (n : ℕ) : ((pointedMetricSeq p gSeq).obj n).topology = ‹TopologicalSpace M› :=
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
@[simp] theorem pointedMetricSeq_obj_basepoint (p : M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (n : ℕ) : ((pointedMetricSeq p gSeq).obj n).basepoint = p :=
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
@[simp] theorem pointedMetricSeq_obj_metric (p : M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (n : ℕ) : ((pointedMetricSeq p gSeq).obj n).metric = gSeq n :=
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
@[simp] theorem pointedMetricSeq_basepoint (p : M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (n : ℕ) : (pointedMetricSeq p gSeq).basepoint n = p :=
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
@[simp] theorem pointedMetricSeq_subseq (p : M) (gSeq : ℕ → SmoothRiemannianMetric I M)
    (f : ℕ → ℕ) : (pointedMetricSeq p gSeq).subseq f = pointedMetricSeq p (gSeq ∘ f) :=
  rfl


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
