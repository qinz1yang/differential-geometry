module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.SupportAndDomain.IteratedSobolevHalfSpace
public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
public import DifferentialGeometry.Geometry.Boundary.SurfaceMeasure

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
open DifferentialGeometry.Geometry.Boundary
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

private local instance instMeasurableSpaceM : MeasurableSpace M := borel M
private local instance instBorelSpaceM : BorelSpace M := ⟨rfl⟩
local instance instMeasurableSpaceBoundary :
    MeasurableSpace
      (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (modelWithCornersEuclideanHalfSpace n) M) :=
  borel _
private local instance instBorelSpaceBoundary :
    BorelSpace
      (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (modelWithCornersEuclideanHalfSpace n) M) := ⟨rfl⟩

def boundaryRestrict (u : M → ℝ) :
    DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (modelWithCornersEuclideanHalfSpace n) M → ℝ :=
  fun x => u (x : M)

omit [IsManifold (𝓡∂ n) ∞ M] in
@[simp] lemma boundaryRestrict_apply (u : M → ℝ)
    (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (modelWithCornersEuclideanHalfSpace n) M) :
    boundaryRestrict (n := n) (M := M) u x = u (x : M) := rfl

omit [IsManifold (𝓡∂ n) ∞ M] in
@[simp] lemma boundaryRestrict_add (u v : M → ℝ) :
    boundaryRestrict (n := n) (M := M) (fun x => u x + v x) =
      fun x => boundaryRestrict (n := n) (M := M) u x +
        boundaryRestrict (n := n) (M := M) v x := rfl

omit [IsManifold (𝓡∂ n) ∞ M] in
@[simp] lemma boundaryRestrict_const_smul (c : ℝ) (u : M → ℝ) :
    boundaryRestrict (n := n) (M := M) (fun x => c * u x) =
      fun x => c * boundaryRestrict (n := n) (M := M) u x := rfl

omit [IsManifold (𝓡∂ n) ∞ M] in
@[simp] lemma boundaryRestrict_zero :
    boundaryRestrict (n := n) (M := M) (fun _ : M => (0 : ℝ)) =
      fun _ => (0 : ℝ) := rfl

theorem boundaryRestrict_aestronglyMeasurable
    [T2Space M] [SigmaCompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric
      (modelWithCornersEuclideanHalfSpace n) M)
    {u : M → ℝ} (hu : Continuous u) :
    AEStronglyMeasurable (boundaryRestrict (n := n) (M := M) u)
      (surfaceMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) :=
  ((show Continuous (boundaryRestrict (n := n) (M := M) u) from hu.comp continuous_subtype_val)).aestronglyMeasurable

instance instCompactSpaceBoundaryManifold [CompactSpace M] :
    CompactSpace
      (DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (modelWithCornersEuclideanHalfSpace n) M) := by
  have hOne : (∞ : WithTop ℕ∞) ≠ 0 := by
    intro h
    have h' : ((⊤ : ℕ∞) : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) := h
    exact ENat.top_ne_zero (WithTop.coe_eq_coe.mp h')
  exact isCompact_iff_compactSpace.mp
    ((ModelWithCorners.isClosed_boundary
      (I := modelWithCornersEuclideanHalfSpace n) (n := ∞) hOne).isCompact)

instance instIsFiniteMeasureSurfaceMeasure
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric
      (modelWithCornersEuclideanHalfSpace n) M) :
    IsFiniteMeasure
      (surfaceMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) := by
  have : IsFiniteMeasureOnCompacts
      (surfaceMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) :=
    surfaceMeasure_isFiniteMeasureOnCompacts (I := modelWithCornersEuclideanHalfSpace n)
      (M := M) g
  exact CompactSpace.isFiniteMeasure
    (μ := surfaceMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g)

def boundaryTotalMeasure
    [T2Space M] [SigmaCompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric
      (modelWithCornersEuclideanHalfSpace n) M) : ℝ≥0∞ :=
  (surfaceMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g)
    Set.univ

theorem boundaryTotalMeasure_lt_top
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric
      (modelWithCornersEuclideanHalfSpace n) M) :
    boundaryTotalMeasure (n := n) (M := M) g < ⊤ := by
  let := surfaceMeasure_isFiniteMeasureOnCompacts
    (I := modelWithCornersEuclideanHalfSpace n) (M := M) g
  let := MeasureTheory.CompactSpace.isFiniteMeasure
    (μ := surfaceMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g)
  exact measure_lt_top _ _

theorem boundaryTotalMeasure_ne_top
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric
      (modelWithCornersEuclideanHalfSpace n) M) :
    boundaryTotalMeasure (n := n) (M := M) g ≠ ⊤ :=
  (boundaryTotalMeasure_lt_top (n := n) (M := M) g).ne

private theorem exists_continuous_bound_of_compact
    [CompactSpace M] {u : M → ℝ} (hu : Continuous u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M, ‖u x‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_range hu.norm).bddAbove
  refine ⟨max 0 C₀, le_max_left _ _, fun x => ?_⟩
  exact (hC₀ (show ‖u x‖ ∈ Set.range (fun x : M => ‖u x‖) from ⟨x, rfl⟩)).trans
    (le_max_right _ _)

theorem boundaryRestrict_memLp_of_continuous
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric
      (modelWithCornersEuclideanHalfSpace n) M)
    (p : ℝ≥0∞)
    {u : M → ℝ} (hu : Continuous u) :
    MemLp (boundaryRestrict (n := n) (M := M) u) p
      (surfaceMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) := by
  let := surfaceMeasure_isFiniteMeasureOnCompacts
    (I := modelWithCornersEuclideanHalfSpace n) (M := M) g
  let := MeasureTheory.CompactSpace.isFiniteMeasure
    (μ := surfaceMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g)
  obtain ⟨C, _hC_nonneg, hC⟩ :=
    exists_continuous_bound_of_compact (M := M) hu
  exact MemLp.of_bound
    (boundaryRestrict_aestronglyMeasurable (n := n) (M := M) g hu) C
    (Filter.Eventually.of_forall fun x => hC (x : M))

theorem boundaryRestrict_eLpNorm_le_of_bound
    [T2Space M] [SigmaCompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric
      (modelWithCornersEuclideanHalfSpace n) M)
    (p : ℝ≥0∞)
    {u : M → ℝ} {C : ℝ}
    (hu : AEStronglyMeasurable (boundaryRestrict (n := n) (M := M) u)
      (surfaceMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g))
    (hC : ∀ x : M, ‖u x‖ ≤ C) :
    eLpNorm (boundaryRestrict (n := n) (M := M) u) p
        (surfaceMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) ≤
      boundaryTotalMeasure (n := n) (M := M) g ^ p.toReal⁻¹ *
        ENNReal.ofReal C := by
  exact eLpNorm_le_of_ae_bound hu
    (Filter.Eventually.of_forall fun x => hC (x : M))

theorem boundaryRestrict_eLpNorm_le_of_continuous
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric
      (modelWithCornersEuclideanHalfSpace n) M)
    (p : ℝ≥0∞)
    {u : M → ℝ} (hu : Continuous u) :
    ∃ C : ℝ, 0 ≤ C ∧
      eLpNorm (boundaryRestrict (n := n) (M := M) u) p
          (surfaceMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) ≤
        boundaryTotalMeasure (n := n) (M := M) g ^ p.toReal⁻¹ *
          ENNReal.ofReal C := by
  obtain ⟨C, hC_nonneg, hC⟩ :=
    exists_continuous_bound_of_compact (M := M) hu
  exact ⟨C, hC_nonneg,
    boundaryRestrict_eLpNorm_le_of_bound (n := n) (M := M) g p
      (boundaryRestrict_aestronglyMeasurable (n := n) (M := M) g hu) hC⟩

def boundaryTrace (u : M → ℝ) :
    DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (modelWithCornersEuclideanHalfSpace n) M → ℝ :=
  boundaryRestrict (n := n) (M := M) u

omit [IsManifold (𝓡∂ n) ∞ M] in
@[simp] lemma boundaryTrace_apply (u : M → ℝ)
    (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (modelWithCornersEuclideanHalfSpace n) M) :
    boundaryTrace (n := n) (M := M) u x = u (x : M) := rfl

omit [IsManifold (𝓡∂ n) ∞ M] in
@[simp] lemma boundaryTrace_eq_boundaryRestrict (u : M → ℝ) :
    boundaryTrace (n := n) (M := M) u =
      boundaryRestrict (n := n) (M := M) u := rfl

omit [IsManifold (𝓡∂ n) ∞ M] in
theorem boundaryTrace_eq_restrict_of_continuous
    {u : M → ℝ} :
    boundaryTrace (n := n) (M := M) u =
      fun x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (modelWithCornersEuclideanHalfSpace n) M =>
        u (x : M) := rfl

omit [IsManifold (𝓡∂ n) ∞ M] in
@[simp] lemma boundaryTrace_add (u v : M → ℝ) :
    boundaryTrace (n := n) (M := M) (fun x => u x + v x) =
      fun x => boundaryTrace (n := n) (M := M) u x +
        boundaryTrace (n := n) (M := M) v x := rfl

omit [IsManifold (𝓡∂ n) ∞ M] in
@[simp] lemma boundaryTrace_const_smul (c : ℝ) (u : M → ℝ) :
    boundaryTrace (n := n) (M := M) (fun x => c * u x) =
      fun x => c * boundaryTrace (n := n) (M := M) u x := rfl

omit [IsManifold (𝓡∂ n) ∞ M] in
@[simp] lemma boundaryTrace_zero :
    boundaryTrace (n := n) (M := M) (fun _ : M => (0 : ℝ)) =
      fun _ => (0 : ℝ) := rfl

theorem boundaryTrace_memLp_of_continuous
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric
      (modelWithCornersEuclideanHalfSpace n) M)
    (p : ℝ≥0∞)
    {u : M → ℝ} (hu : Continuous u) :
    MemLp (boundaryTrace (n := n) (M := M) u) p
      (surfaceMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) :=
  boundaryRestrict_memLp_of_continuous (n := n) (M := M) g p hu

theorem boundaryTrace_eLpNorm_le_of_continuous
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric
      (modelWithCornersEuclideanHalfSpace n) M)
    (p : ℝ≥0∞)
    {u : M → ℝ} (hu : Continuous u) :
    ∃ C : ℝ, 0 ≤ C ∧
      eLpNorm (boundaryTrace (n := n) (M := M) u) p
          (surfaceMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) ≤
        boundaryTotalMeasure (n := n) (M := M) g ^ p.toReal⁻¹ *
          ENNReal.ofReal C :=
  boundaryRestrict_eLpNorm_le_of_continuous (n := n) (M := M) g p hu

theorem boundaryTrace_eLpNorm_le_of_bound
    [T2Space M] [SigmaCompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric
      (modelWithCornersEuclideanHalfSpace n) M)
    (p : ℝ≥0∞)
    {u : M → ℝ} {C : ℝ}
    (hu : AEStronglyMeasurable (boundaryTrace (n := n) (M := M) u)
      (surfaceMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g))
    (hC : ∀ x : M, ‖u x‖ ≤ C) :
    eLpNorm (boundaryTrace (n := n) (M := M) u) p
        (surfaceMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) ≤
      boundaryTotalMeasure (n := n) (M := M) g ^ p.toReal⁻¹ *
        ENNReal.ofReal C :=
  boundaryRestrict_eLpNorm_le_of_bound (n := n) (M := M) g p hu hC

theorem boundaryTrace_memLp_of_contMDiff
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric
      (modelWithCornersEuclideanHalfSpace n) M)
    (p : ℝ≥0∞)
    {u : M → ℝ}
    (hu : ContMDiff (modelWithCornersEuclideanHalfSpace n)
      (modelWithCornersSelf ℝ ℝ) ∞ u) :
    MemLp (boundaryTrace (n := n) (M := M) u) p
      (surfaceMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) :=
  boundaryTrace_memLp_of_continuous (n := n) (M := M) g p hu.continuous

theorem boundaryTrace_eLpNorm_le_of_contMDiff
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric
      (modelWithCornersEuclideanHalfSpace n) M)
    (p : ℝ≥0∞)
    {u : M → ℝ}
    (hu : ContMDiff (modelWithCornersEuclideanHalfSpace n)
      (modelWithCornersSelf ℝ ℝ) ∞ u) :
    ∃ C : ℝ, 0 ≤ C ∧
      eLpNorm (boundaryTrace (n := n) (M := M) u) p
          (surfaceMeasure (I := modelWithCornersEuclideanHalfSpace n) (M := M) g) ≤
        boundaryTotalMeasure (n := n) (M := M) g ^ p.toReal⁻¹ *
          ENNReal.ofReal C :=
  boundaryTrace_eLpNorm_le_of_continuous (n := n) (M := M) g p hu.continuous

@[reducible]
def boundaryHyperplaneEuclid : Set (EuclideanSpace ℝ (Fin n)) :=
  DifferentialGeometry.Analysis.Sobolev.Euclidean.boundaryHyperplane (d := n)

@[reducible]
def closedHalfSpaceEuclid : Set (EuclideanSpace ℝ (Fin n)) :=
  DifferentialGeometry.Analysis.Sobolev.Euclidean.closedHalfSpace (d := n)

@[reducible]
def openHalfSpaceEuclid : Set (EuclideanSpace ℝ (Fin n)) :=
  DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace (d := n)

@[reducible]
def interiorHalfSpaceEuclid (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace
    (d := n) Ω

theorem zero_on_boundary_of_tsupport_subset_openHalfSpace
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h_support : tsupport u ⊆ openHalfSpaceEuclid (n := n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ boundaryHyperplaneEuclid (n := n)) :
    u y = 0 := by
  have h_y_not_in_open :
      y ∉ DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace
            (d := n) := by
    intro h_in
    have h_pos : (0 : ℝ) < y 0 := h_in
    rw [show y 0 = 0 from hy] at h_pos
    exact lt_irrefl _ h_pos
  have h_y_not_in_support : y ∉ tsupport u := fun hy_support =>
    h_y_not_in_open (h_support hy_support)
  exact image_eq_zero_of_notMem_tsupport h_y_not_in_support

theorem zero_on_boundaryHyperplane_of_tsupport_subset_interiorHalfSpace
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h_support :
      tsupport u ⊆ interiorHalfSpaceEuclid (n := n) Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ boundaryHyperplaneEuclid (n := n)) :
    u y = 0 := by
  have h_support' :
      tsupport u ⊆
        DifferentialGeometry.Analysis.Sobolev.Euclidean.openHalfSpace
          (d := n) := by
    intro x hx
    exact
      DifferentialGeometry.Analysis.Sobolev.Euclidean.interiorHalfSpace_subset_openHalfSpace
        (d := n) Ω (h_support hx)
  exact zero_on_boundary_of_tsupport_subset_openHalfSpace
    (n := n) (u := u) h_support' hy

theorem inclEuclidean_apply_eq_zero_of_tsupport_subset_openHalfSpace
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h_support :
      tsupport u ⊆ openHalfSpaceEuclid (n := n))
    (x' : EuclideanSpace ℝ (Fin (n - 1))) :
    u
        (DifferentialGeometry.Geometry.Boundary.Model.inclEuclidean
          n x') =
      0 := by
  refine zero_on_boundary_of_tsupport_subset_openHalfSpace
    (n := n) h_support ?_
  change
    (DifferentialGeometry.Geometry.Boundary.Model.inclEuclidean
        n x') 0 = 0
  exact
    DifferentialGeometry.Geometry.Boundary.Model.inclEuclidean_zero_coord
      n x'

theorem inclEuclidean_apply_eq_zero_of_tsupport_subset_interiorHalfSpace
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h_support :
      tsupport u ⊆ interiorHalfSpaceEuclid (n := n) Ω)
    (x' : EuclideanSpace ℝ (Fin (n - 1))) :
    u
        (DifferentialGeometry.Geometry.Boundary.Model.inclEuclidean
          n x') =
      0 := by
  refine zero_on_boundaryHyperplane_of_tsupport_subset_interiorHalfSpace
    (n := n) (Ω := Ω) (u := u) h_support ?_
  change
    (DifferentialGeometry.Geometry.Boundary.Model.inclEuclidean
        n x') 0 = 0
  exact
    DifferentialGeometry.Geometry.Boundary.Model.inclEuclidean_zero_coord
      n x'

theorem eLpNorm_trace_eq_zero_of_tsupport_subset_openHalfSpace
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h_support :
      tsupport u ⊆ openHalfSpaceEuclid (n := n))
    (p : ℝ≥0∞)
    (μ : Measure (EuclideanSpace ℝ (Fin (n - 1)))) :
    eLpNorm
        (fun x' : EuclideanSpace ℝ (Fin (n - 1)) =>
          u
            (DifferentialGeometry.Geometry.Boundary.Model.inclEuclidean
              n x'))
        p μ = 0 := by
  have h_zero :
      (fun x' : EuclideanSpace ℝ (Fin (n - 1)) =>
        u
          (DifferentialGeometry.Geometry.Boundary.Model.inclEuclidean
            n x')) =
      (fun _ : EuclideanSpace ℝ (Fin (n - 1)) => (0 : ℝ)) :=
    funext fun x' =>
      inclEuclidean_apply_eq_zero_of_tsupport_subset_openHalfSpace
        (n := n) h_support x'
  rw [h_zero]
  exact eLpNorm_zero

end WithBoundary
end Sobolev
end Analysis
end DifferentialGeometry
