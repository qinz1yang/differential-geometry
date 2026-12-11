module

public import DifferentialGeometry.Geometry.Metric.OpenEmbeddingPullback
public import DifferentialGeometry.Geometry.Curvature.RoundCylinder

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
open scoped EuclideanSpace
namespace DifferentialGeometry.Geometry.Neck

abbrev NormalizedDatum.E3 := EuclideanSpace ℝ (Fin 3)
abbrev NormalizedDatum.S2 := Metric.sphere (0 : NormalizedDatum.E3) 1

def spherePoint : NormalizedDatum.S2 := ⟨EuclideanSpace.single 0 1, by simp⟩

def bufferedCylinder (δ : ℝ) : Opens (NormalizedDatum.S2 × ℝ) :=
  ⟨{q | q.2 ∈ Ioo (-δ⁻¹ - 1) (δ⁻¹ + 1)}, isOpen_Ioo.preimage continuous_snd⟩

def controlledCylinder (δ : ℝ) : Set (bufferedCylinder δ) :=
  {q | q.val.2 ∈ Icc (-δ⁻¹) δ⁻¹}

def cylinderCenter (δ : ℝ) (hδ : 0 < δ) : bufferedCylinder δ :=
  ⟨(spherePoint, 0), by
    change -δ⁻¹ - 1 < 0 ∧ (0 : ℝ) < δ⁻¹ + 1
    have hi := inv_pos.mpr hδ
    constructor <;> linarith⟩

def referenceMetric (δ : ℝ) : SmoothRiemannianMetric CylinderModel (bufferedCylinder δ) :=
  (roundCylinderMetric (E := NormalizedDatum.E3) (n := 2)).restrictOpen (bufferedCylinder δ)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] in
theorem cylinder_dimension_eq :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = Module.finrank ℝ E := by
  rw [show Module.finrank ℝ E = 3 from Fact.out]
  simp

structure normalizedDatum (g : SmoothRiemannianMetric I M) (x₀ : M) (δ : ℝ) (k : ℕ) where
  precision_pos : 0 < δ
  precision_lt_one : δ < 1
  map : bufferedCylinder δ → M
  smooth : ContMDiff CylinderModel I ∞ map
  injective : Injective map
  immersion : ∀ x, Injective (mfderiv CylinderModel I map x)
  center_eq : map (cylinderCenter δ precision_pos) = x₀
  scalar_pos : 0 < metricScalarAt g x₀
  error_lt : metricDerivENormSupOn (controlledCylinder δ) k
    (pullbackMetricOfInjectiveLocalDiffeomorph
      (scaleMetric (metricScalarAt g x₀) scalar_pos g) map
      (isLocalDiffeomorph_of_injective_mfderiv map smooth immersion cylinder_dimension_eq)
      injective) (referenceMetric δ) (referenceMetric δ) < ENNReal.ofReal δ
  retainedSide : Bool

namespace normalizedDatum

variable {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

def normalizedMetric (d : normalizedDatum g x₀ δ k) :
    SmoothRiemannianMetric CylinderModel (bufferedCylinder δ) :=
  pullbackMetricOfInjectiveLocalDiffeomorph
    (scaleMetric (metricScalarAt g x₀) d.scalar_pos g) d.map
    (isLocalDiffeomorph_of_injective_mfderiv d.map d.smooth d.immersion cylinder_dimension_eq)
    d.injective

theorem normalizedMetric_inner (d : normalizedDatum g x₀ δ k)
    (x : bufferedCylinder δ) (v w : TangentSpace CylinderModel x) :
    d.normalizedMetric.inner x v w = metricScalarAt g x₀ *
      g.inner (d.map x) (mfderiv CylinderModel I d.map x v) (mfderiv CylinderModel I d.map x w) := by
  rw [normalizedMetric, pullbackMetricOfInjectiveLocalDiffeomorph_inner, scaleMetric_inner]

theorem normalizedMetric_error_lt (d : normalizedDatum g x₀ δ k) :
    metricDerivENormSupOn (controlledCylinder δ) k d.normalizedMetric
      (referenceMetric δ) (referenceMetric δ) < ENNReal.ofReal δ := d.error_lt

def retainedSign (d : normalizedDatum g x₀ δ k) : ℝ := if d.retainedSide then 1 else -1

end normalizedDatum
end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 3)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Fact (Module.finrank ℝ F = 3)]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

structure datumIsometry {g : SmoothRiemannianMetric I M}
    {g' : SmoothRiemannianMetric J N} {x₀ : M} {x₀' : N} {δ : ℝ} {k : ℕ}
    (d : normalizedDatum g x₀ δ k) (d' : normalizedDatum g' x₀' δ k) where
  source : Opens M
  target : Opens N
  image_source : ∀ z, d.map z ∈ source
  image_target : ∀ z, d'.map z ∈ target
  equiv : source ≃ₘ⟮I, J⟯ target
  metric_eq : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g'.restrictOpen target) equiv =
    g.restrictOpen source
  chart_eq : ∀ z, (equiv ⟨d.map z, image_source z⟩ : N) = d'.map z
  scalar_eq : metricScalarAt g' x₀' = metricScalarAt g x₀
  retainedSide_eq : d'.retainedSide = d.retainedSide

namespace datumIsometry

variable {g : SmoothRiemannianMetric I M} {g' : SmoothRiemannianMetric J N}
  {x₀ : M} {x₀' : N} {δ : ℝ} {k : ℕ}
  {d : normalizedDatum g x₀ δ k} {d' : normalizedDatum g' x₀' δ k}

theorem center_mem_source (F : datumIsometry d d') : x₀ ∈ F.source := by
  simpa only [d.center_eq] using F.image_source (cylinderCenter δ d.precision_pos)

theorem center_mem_target (F : datumIsometry d d') : x₀' ∈ F.target := by
  simpa only [d'.center_eq] using F.image_target (cylinderCenter δ d'.precision_pos)

theorem center_eq (F : datumIsometry d d') :
    (F.equiv ⟨x₀, F.center_mem_source⟩ : N) = x₀' := by
  simpa only [d.center_eq, d'.center_eq] using
    F.chart_eq (cylinderCenter δ d.precision_pos)

end datumIsometry
end DifferentialGeometry.Geometry.Neck
