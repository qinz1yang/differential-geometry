import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Data.Bundle
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Evaluation
import DifferentialGeometry.Geometry.TensorField.Evaluation
import DifferentialGeometry.Geometry.Metric.UnitTangentBundle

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

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
@[simp]
theorem unit {g : SmoothRiemannianMetric I M}
    (p : MetricUnitTangent (I := I) (M := M) g) :
    g.inner (base (I := I) (M := M) p)
      (vec (I := I) (M := M) p) (vec (I := I) (M := M) p) = 1 :=
  p.2

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
@[simp]
theorem base_mk {g : SmoothRiemannianMetric I M} {x : M}
    {v : TangentSpace I x} {hunit : g.inner x v v = 1} :
    base (I := I) (M := M)
      (⟨(⟨x, v⟩ : TangentBundle I M), hunit⟩ :
        MetricUnitTangent (I := I) (M := M) g) = x :=
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
@[simp]
theorem vec_mk {g : SmoothRiemannianMetric I M} {x : M}
    {v : TangentSpace I x} {hunit : g.inner x v v = 1} :
    vec (I := I) (M := M)
      (⟨(⟨x, v⟩ : TangentBundle I M), hunit⟩ :
        MetricUnitTangent (I := I) (M := M) g) = v :=
  rfl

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

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
@[simp]
theorem time_mem {G : Real -> SmoothRiemannianMetric I M} {K : Set Real}
    (q : MetricUnitTangentTimeSlab (I := I) (M := M) G K) :
    time (I := I) (M := M) q ∈ K :=
  q.1.1.2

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

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
@[simp]
theorem unit {G : Real -> SmoothRiemannianMetric I M} {K : Set Real}
    (q : MetricUnitTangentTimeSlab (I := I) (M := M) G K) :
    (G (time (I := I) (M := M) q)).inner
      (base (I := I) (M := M) q)
      (vec (I := I) (M := M) q) (vec (I := I) (M := M) q) = 1 :=
  q.2

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
@[simp]
theorem time_mk {G : Real -> SmoothRiemannianMetric I M} {K : Set Real}
    {t : Real} {ht : t ∈ K} {x : M} {v : TangentSpace I x}
    {hunit : (G t).inner x v v = 1} :
    time (I := I) (M := M)
      (⟨(⟨t, ht⟩, (⟨x, v⟩ : TangentBundle I M)), hunit⟩ :
        MetricUnitTangentTimeSlab (I := I) (M := M) G K) = t :=
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
@[simp]
theorem bundlePoint_mk {G : Real -> SmoothRiemannianMetric I M} {K : Set Real}
    {t : Real} {ht : t ∈ K} {x : M} {v : TangentSpace I x}
    {hunit : (G t).inner x v v = 1} :
    bundlePoint (I := I) (M := M)
      (⟨(⟨t, ht⟩, (⟨x, v⟩ : TangentBundle I M)), hunit⟩ :
        MetricUnitTangentTimeSlab (I := I) (M := M) G K) =
      (⟨x, v⟩ : TangentBundle I M) :=
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
@[simp]
theorem base_mk {G : Real -> SmoothRiemannianMetric I M} {K : Set Real}
    {t : Real} {ht : t ∈ K} {x : M} {v : TangentSpace I x}
    {hunit : (G t).inner x v v = 1} :
    base (I := I) (M := M)
      (⟨(⟨t, ht⟩, (⟨x, v⟩ : TangentBundle I M)), hunit⟩ :
        MetricUnitTangentTimeSlab (I := I) (M := M) G K) = x :=
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
@[simp]
theorem vec_mk {G : Real -> SmoothRiemannianMetric I M} {K : Set Real}
    {t : Real} {ht : t ∈ K} {x : M} {v : TangentSpace I x}
    {hunit : (G t).inner x v v = 1} :
    vec (I := I) (M := M)
      (⟨(⟨t, ht⟩, (⟨x, v⟩ : TangentBundle I M)), hunit⟩ :
        MetricUnitTangentTimeSlab (I := I) (M := M) G K) = v :=
  rfl

end MetricUnitTangentTimeSlab

omit [FiniteDimensional ℝ E] in
theorem metricQuad_cont
    (g : SmoothRiemannianMetric I M) :
    Continuous (fun p : TangentBundle I M => g.inner p.proj p.2 p.2) := by
  exact DifferentialGeometry.Geometry.continuous_metric_quadraticForm (I := I) (M := M) g

omit [FiniteDimensional ℝ E] in
theorem metricUnit_closed
    (g : SmoothRiemannianMetric I M) :
    IsClosed {p : TangentBundle I M | g.inner p.proj p.2 p.2 = 1} := by
  exact DifferentialGeometry.Geometry.isClosed_unitTangentBundle (I := I) (M := M) g

theorem metricUnitOn_compact
    [T2Space M]
    (g : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) :
    IsCompact {p : MetricUnitTangent (I := I) (M := M) g |
      MetricUnitTangent.base (I := I) (M := M) p ∈ K} := by
  change IsCompact {p : {p : TangentBundle I M //
    g.inner p.proj p.2 p.2 = 1} | p.1.proj ∈ K}
  rw [Subtype.isCompact_iff]
  convert
    (DifferentialGeometry.Geometry.isCompact_unitTangentBundle_of_isCompact
      (I := I) (M := M) g hK) using 1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq, q.2⟩
  · intro hp
    exact ⟨⟨p, hp.2⟩, hp.1, rfl⟩

theorem metricUnit_compact
    [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    IsCompact (Set.univ : Set (MetricUnitTangent (I := I) (M := M) g)) := by
  change IsCompact (Set.univ : Set {p : TangentBundle I M //
    g.inner p.proj p.2 p.2 = 1})
  rw [Subtype.isCompact_iff]
  convert
    (DifferentialGeometry.Geometry.isCompact_unitTangentBundle_of_isCompact
      (I := I) (M := M) g (K := Set.univ) isCompact_univ) using 1
  ext p
  simp

theorem metricUnit_quadCont
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := ∞) 2) :
    Continuous (fun p : MetricUnitTangent (I := I) (M := M) g =>
      tensorQuadraticForm (I := I) (M := M)
        (A (MetricUnitTangent.base (I := I) (M := M) p))
        (MetricUnitTangent.vec (I := I) (M := M) p)) := by
  change Continuous (fun p : {p : TangentBundle I M //
    g.inner p.proj p.2 p.2 = 1} => tensorQuadraticForm (I := I) (M := M) (A p.1.proj) p.1.2)
  convert
    (DifferentialGeometry.Geometry.continuous_quad02_tangentBundle
      (I := I) (M := M) A).comp continuous_subtype_val using 1
  ext p
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
theorem metric_smul2
    (g : SmoothRiemannianMetric I M) {x : M}
    (a : Real) (v : TangentSpace I x) :
    g.inner x (a • v) (a • v) = a * a * g.inner x v v := by
  calc
    g.inner x (a • v) (a • v) = a * g.inner x v (a • v) := by
      simp [smul_eq_mul]
    _ = a * (a * g.inner x v v) := by
      congr 1
      simp [smul_eq_mul]
    _ = a * a * g.inner x v v := by ring

end DifferentialGeometry
