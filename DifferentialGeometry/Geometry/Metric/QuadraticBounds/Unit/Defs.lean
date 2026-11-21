module

public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Data.Bundle
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle DifferentialGeometry.Tensor0SBundle Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]

def MetricUnitTangent (g : SmoothRiemannianMetric I M) : Type _ :=
  {p : TangentBundle I M // g.inner p.proj p.2 p.2 = 1}

instance metricUnitTop (g : SmoothRiemannianMetric I M) :
    TopologicalSpace (MetricUnitTangent (I := I) (M := M) g) :=
  inferInstanceAs (TopologicalSpace
    {p : TangentBundle I M // g.inner p.proj p.2 p.2 = 1})

namespace MetricUnitTangent

def base {g : SmoothRiemannianMetric I M}
    (p : MetricUnitTangent (I := I) (M := M) g) : M :=
  (p.1).proj

def vec {g : SmoothRiemannianMetric I M}
    (p : MetricUnitTangent (I := I) (M := M) g) :
    TangentSpace I (base (I := I) (M := M) p) :=
  (p.1).2

end MetricUnitTangent

def MetricUnitTangentSlab
    (G : Real -> SmoothRiemannianMetric I M) (t0 t1 : Real) : Type _ :=
  Σ t : {t : Real // t ∈ Set.Icc t0 t1}, MetricUnitTangent (I := I) (M := M) (G t.1)

instance metricUnitTangentSlabTop
    (G : Real -> SmoothRiemannianMetric I M) (t0 t1 : Real) :
    TopologicalSpace (MetricUnitTangentSlab (I := I) (M := M) G t0 t1) :=
  inferInstanceAs (TopologicalSpace
    (Σ t : {t : Real // t ∈ Set.Icc t0 t1},
      MetricUnitTangent (I := I) (M := M) (G t.1)))

def MetricUnitTangentTimeSlab
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real) : Type _ :=
  {q : ({t : Real // t ∈ K} × TangentBundle I M) //
    (G q.1.1).inner q.2.proj q.2.2 q.2.2 = 1}

instance metricUnitTangentTimeSlabTop
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real) :
    TopologicalSpace (MetricUnitTangentTimeSlab (I := I) (M := M) G K) :=
  inferInstanceAs (TopologicalSpace
    {q : ({t : Real // t ∈ K} × TangentBundle I M) //
      (G q.1.1).inner q.2.proj q.2.2 q.2.2 = 1})

abbrev MetricUnitTangentIccSlab
    (G : Real -> SmoothRiemannianMetric I M) (t0 t1 : Real) : Type _ :=
  MetricUnitTangentTimeSlab (I := I) (M := M) G (Set.Icc t0 t1)

namespace MetricUnitTangentTimeSlab

def time {G : Real -> SmoothRiemannianMetric I M} {K : Set Real}
    (q : MetricUnitTangentTimeSlab (I := I) (M := M) G K) : Real :=
  q.1.1.1

def bundlePoint {G : Real -> SmoothRiemannianMetric I M} {K : Set Real}
    (q : MetricUnitTangentTimeSlab (I := I) (M := M) G K) :
    TangentBundle I M :=
  q.1.2

def base {G : Real -> SmoothRiemannianMetric I M} {K : Set Real}
    (q : MetricUnitTangentTimeSlab (I := I) (M := M) G K) : M :=
  (bundlePoint (I := I) (M := M) q).proj

def vec {G : Real -> SmoothRiemannianMetric I M} {K : Set Real}
    (q : MetricUnitTangentTimeSlab (I := I) (M := M) G K) :
    TangentSpace I (base (I := I) (M := M) q) :=
  (bundlePoint (I := I) (M := M) q).2

end MetricUnitTangentTimeSlab

end DifferentialGeometry
