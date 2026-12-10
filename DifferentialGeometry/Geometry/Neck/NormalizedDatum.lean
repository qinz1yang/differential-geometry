module

public import DifferentialGeometry.Geometry.Curvature.RoundCylinder
public import DifferentialGeometry.Geometry.Metric.DerivativeENorm
public import DifferentialGeometry.Geometry.Metric.OpenEmbeddingPullback
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Neck.NormalizedDatum.Defs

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

theorem abs_snd_lt_three_of_mem_bufferedCylinder_half {q : NormalizedDatum.S2 × ℝ}
    (hq : q ∈ bufferedCylinder (1 / 2)) : |q.2| < 3 := by
  have h : -(1 / 2 : ℝ)⁻¹ - 1 < q.2 ∧ q.2 < (1 / 2 : ℝ)⁻¹ + 1 := hq
  norm_num at h
  exact abs_lt.mpr h

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace normalizedDatum

variable {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

theorem isOpenEmbedding_map (d : normalizedDatum g x₀ δ k) :
    _root_.Topology.IsOpenEmbedding d.map :=
  isOpenEmbedding_of_injective_immersion d.map d.smooth d.injective d.immersion
    cylinder_dimension_eq

theorem retainedSign_sq (d : normalizedDatum g x₀ δ k) : d.retainedSign ^ 2 = 1 := by
  unfold retainedSign
  split_ifs <;> norm_num
end normalizedDatum
end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck

def roundCylinderDatum (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (k : ℕ)
    (side : Bool) : normalizedDatum (roundCylinderMetric (E := NormalizedDatum.E3) (n := 2))
      (spherePoint, 0) δ k := by
  let φ : bufferedCylinder δ → NormalizedDatum.S2 × ℝ := Subtype.val
  have hs : ContMDiff CylinderModel CylinderModel ∞ φ := contMDiff_subtype_val
  have hi : Injective φ := Subtype.val_injective
  have hm : ∀ x, Injective (mfderiv CylinderModel CylinderModel φ x) := by
    intro x v w hvw
    simpa only [φ, mfderiv_subtype_val, ContinuousLinearMap.id_apply] using! hvw
  have hscalar : metricScalarAt (roundCylinderMetric (E := NormalizedDatum.E3) (n := 2))
      (spherePoint, 0) = 1 := by
    rw [metricScalarAt_roundCylinder]
    norm_num
  have hp : 0 < metricScalarAt (roundCylinderMetric (E := NormalizedDatum.E3) (n := 2))
      (spherePoint, 0) := by rw [hscalar]; norm_num
  have hloc := isLocalDiffeomorph_of_injective_mfderiv φ hs hm (by rfl)
  have he : pullbackMetricOfInjectiveLocalDiffeomorph
      (scaleMetric _ hp (roundCylinderMetric (E := NormalizedDatum.E3) (n := 2))) φ hloc hi =
        referenceMetric δ := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [pullbackMetricOfInjectiveLocalDiffeomorph_inner, scaleMetric_inner, hscalar,
      one_mul, mfderiv_subtype_val]
    rfl
  refine
    { precision_pos := hδ
      precision_lt_one := hδ1
      map := φ
      smooth := hs
      injective := hi
      immersion := hm
      center_eq := rfl
      scalar_pos := hp
      retainedSide := side
      error_lt := ?_ }
  change metricDerivENormSupOn (controlledCylinder δ) k
    (pullbackMetricOfInjectiveLocalDiffeomorph
      (scaleMetric _ hp (roundCylinderMetric (E := NormalizedDatum.E3) (n := 2))) φ hloc hi)
        (referenceMetric δ) (referenceMetric δ) < ENNReal.ofReal δ
  rw [he, metricDerivENormSupOn_self]
  exact ENNReal.ofReal_pos.mpr hδ

theorem roundCylinderDatum_map (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (k : ℕ)
    (side : Bool) (x : bufferedCylinder δ) :
    (roundCylinderDatum δ hδ hδ1 k side).map x = x.val := rfl

theorem roundCylinderDatum_retainedSide (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (k : ℕ) (side : Bool) :
    (roundCylinderDatum δ hδ hδ1 k side).retainedSide = side := rfl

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

namespace datumIsometry

variable {g : SmoothRiemannianMetric I M} {g' : SmoothRiemannianMetric J N}
  {x₀ : M} {x₀' : N} {δ : ℝ} {k : ℕ}
  {d : normalizedDatum g x₀ δ k} {d' : normalizedDatum g' x₀' δ k}

protected def refl (d : normalizedDatum g x₀ δ k) : datumIsometry d d where
  source := ⊤
  target := ⊤
  image_source := fun _ => Set.mem_univ _
  image_target := fun _ => Set.mem_univ _
  equiv := Diffeomorph.refl I (⊤ : Opens M) ∞
  metric_eq := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    change (g.restrictOpen ⊤).inner x (mfderiv I I id x v) (mfderiv I I id x w) = _
    rw [mfderiv_id]
    rfl
  chart_eq := fun _ => rfl
  scalar_eq := rfl
  retainedSide_eq := rfl

end datumIsometry
end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck

theorem isCompact_controlledCylinder (δ : ℝ) : IsCompact (controlledCylinder δ) := by
  rw [Subtype.isCompact_iff]
  have he : (Subtype.val : bufferedCylinder δ → NormalizedDatum.S2 × ℝ) '' controlledCylinder δ =
      (univ : Set NormalizedDatum.S2) ×ˢ Icc (-δ⁻¹) δ⁻¹ := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_univ _, hx⟩
    · intro hq
      have hb : q ∈ bufferedCylinder δ := by
        change -δ⁻¹ - 1 < q.2 ∧ q.2 < δ⁻¹ + 1
        constructor <;> linarith [hq.2.1, hq.2.2]
      exact ⟨⟨q, hb⟩, hq.2, rfl⟩
  rw [he]
  exact isCompact_univ.prod isCompact_Icc

theorem cylinderCenter_mem_controlledCylinder (δ : ℝ) (hδ : 0 < δ) :
    cylinderCenter δ hδ ∈ controlledCylinder δ := by
  change -δ⁻¹ ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ δ⁻¹
  constructor <;> have hi := inv_pos.mpr hδ <;> linarith

end DifferentialGeometry.Geometry.Neck
