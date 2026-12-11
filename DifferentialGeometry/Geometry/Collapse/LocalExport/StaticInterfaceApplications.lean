module

public import DifferentialGeometry.Geometry.Collapse.GraphManifold
public import DifferentialGeometry.Geometry.Collapse.UniformDerivativeBounds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalization

public section

section StaticInterface

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Collapse
universe u

theorem exists_common_control_closedCollapseHypotheses_iff (K : ℕ)
    (ι : ℕ → Type*) [∀ j, Finite (ι j)]
    (W : (j : ℕ) → ι j → CompactCarrier.{u})
    (g : (j : ℕ) → (i : ι j) → SmoothRiemannianMetric (W j i).model (W j i).Carrier)
    (eventual_bound : ∀ w : ℝ, 0 < w → w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume →
      ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ j, N ≤ j → ∀ (i : ι j) (p : (W j i).Carrier) (r : ℝ), 0 < r →
          ENNReal.ofReal r < CurvatureRadius.curvatureRadius (g j i) p →
          ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (g j i) p r →
          ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf (g j i) p r,
            curvatureDerivativeNorm (g j i) k q ≤ C * (r ^ (k + 2))⁻¹) :
    ∃ A : ℝ → ℝ, (∀ w, 0 < w → 0 < A w) ∧
      ∀ j (i : ι j) (w₀ : ℝ), 0 < w₀ →
        (closedCollapseHypotheses (W j i) (g j i) K A w₀ ↔
          (W j i).model.boundary (W j i).Carrier = ∅ ∧
            ∀ p, CurvatureRadius.VolumeScale.volumeCollapsedAtCurvatureScale (g j i) w₀ p) := by
  obtain ⟨A, hA, hcontrol⟩ :=
    exists_common_curvature_derivative_bound_of_eventual K ι W g eventual_bound
  refine ⟨A, hA, fun j i w₀ hw₀ => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩⟩
  exact hcontrol j i w₀ hw₀

theorem exists_threshold_closed_components_rawGraph (K : ℕ)
    (ι : ℕ → Type*) [∀ j, Finite (ι j)]
    (W : (j : ℕ) → ι j → CompactCarrier.{u}) [∀ j i, ConnectedSpace (W j i).Carrier]
    (g : (j : ℕ) → (i : ι j) → SmoothRiemannianMetric (W j i).model (W j i).Carrier)
    (eventual_bound : ∀ w : ℝ, 0 < w → w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume →
      ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ j, N ≤ j → ∀ (i : ι j) (p : (W j i).Carrier) (r : ℝ), 0 < r →
          ENNReal.ofReal r < CurvatureRadius.curvatureRadius (g j i) p →
          ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (g j i) p r →
          ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf (g j i) p r,
            curvatureDerivativeNorm (g j i) k q ≤ C * (r ^ (k + 2))⁻¹)
    (static : ∀ A : ℝ → ℝ, (∀ w, 0 < w → w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
        ∀ (V : CompactCarrier.{u}) [ConnectedSpace V.Carrier]
          (h : SmoothRiemannianMetric V.model V.Carrier),
          closedCollapseHypotheses V h K A w₀ → Nonempty (Geometrization.GraphPresentation.RawGraphPresentation V)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ j (i : ι j), (W j i).model.boundary (W j i).Carrier = ∅ →
        (∀ p, CurvatureRadius.VolumeScale.volumeCollapsedAtCurvatureScale (g j i) w₀ p) →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (W j i)) := by
  obtain ⟨A, hA, hiff⟩ := exists_common_control_closedCollapseHypotheses_iff K ι W g eventual_bound
  obtain ⟨w₀, hw₀, hwc, hstatic⟩ := static A fun w hw _ => hA w hw
  exact ⟨w₀, hw₀, hwc, fun j i hb hv =>
    hstatic (W j i) (g j i) ((hiff j i w₀ hw₀).mpr ⟨hb, hv⟩)⟩

end DifferentialGeometry.Geometry.Collapse

end

end StaticInterface

section StaticInterfaceApplications

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Collapse
universe u

theorem boundary_localization_of_hyperbolic_plane (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) {i x : W.Carrier} {r : ℝ} (hr : 0 < r)
    (v w : TangentSpace W.model x)
    (hplane : 0 < g.inner x v v * g.inner x w w - g.inner x v w ^ 2)
    (hlower : Comparison.SectionalBoundedBelowAt g x (-(1 / (60 * r) ^ 2)))
    (hcusp : metricRm04StandardAt (I := W.model) (M := W.Carrier) g x v w w v =
      -(1 / 4) * (g.inner x v v * g.inner x w w - g.inner x v w ^ 2))
    (hi : ENNReal.ofReal boundaryBufferDistance < distanceToBoundary W g i) :
    r < 1 / 20 ∧ ∀ y ∈ riemannianBallOf g i r, ENNReal.ofReal 9 < distanceToBoundary W g y := by
  have hmono := hcusp.trans_le (show -(1 / 4) * (g.inner x v v * g.inner x w w - g.inner x v w ^ 2) ≤
      -(1 / 8) * (g.inner x v v * g.inner x w w - g.inner x v w ^ 2) from by linarith only [hplane])
  exact (boundary_localization W g hr v w hplane hlower hmono hi).2

theorem eventual_bound_of_fixed_family (K : ℕ) (ι : Type*) [Finite ι]
    (W : ι → CompactCarrier.{u}) (g : (i : ι) → SmoothRiemannianMetric (W i).model (W i).Carrier) :
    ∀ w : ℝ, 0 < w → w < euclideanThreeUnitBallVolume →
      ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ j : ℕ, N ≤ j → ∀ (i : ι) (p : (W i).Carrier) (r : ℝ), 0 < r →
          ENNReal.ofReal r < CurvatureRadius.curvatureRadius (g i) p →
          ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (g i) p r →
          ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf (g i) p r,
            curvatureDerivativeNorm (g i) k q ≤ C * (r ^ (k + 2))⁻¹ := by
  classical
  intro w hw _
  have := Fintype.ofFinite ι
  choose B hB hbound using fun i => exists_bound_curvatureDerivativeNorm_of_compactSpace (g i) K
  choose R hR hradius using fun i => exists_radius_bound_of_volume_lower (W i) (g i) w hw
  let D : ι → ℝ := fun i => B i * (max 1 (R i)) ^ (K + 2)
  have hD : ∀ i, 0 ≤ D i := fun i =>
    mul_nonneg (hB i) (pow_nonneg ((zero_le_one).trans (le_max_left _ _)) _)
  refine ⟨0, 1 + ∑ i, D i, by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hD i); linarith, ?_⟩
  intro j _ i p r hr _ hv k hk q _
  have hrk : 0 < r ^ (k + 2) := pow_pos hr _
  rw [le_mul_inv_iff₀ hrk]
  have hr1 : r ≤ max 1 (R i) := (hradius i p r hr hv).trans (le_max_right _ _)
  have hpow : r ^ (k + 2) ≤ (max 1 (R i)) ^ (K + 2) :=
    (pow_le_pow_left₀ hr.le hr1 _).trans (pow_le_pow_right₀ (le_max_left _ _) (by omega))
  have hDi : B i * r ^ (k + 2) ≤ D i := mul_le_mul_of_nonneg_left hpow (hB i)
  have hsum : D i ≤ ∑ l, D l := Finset.single_le_sum (fun l _ => hD l) (Finset.mem_univ i)
  have hq := mul_le_mul_of_nonneg_right (hbound i k hk q) hrk.le
  linarith

theorem exists_threshold_fixed_closed_family_rawGraph (K : ℕ) (ι : Type*) [Finite ι]
    (W : ι → CompactCarrier.{u}) [∀ i, ConnectedSpace (W i).Carrier]
    (g : (i : ι) → SmoothRiemannianMetric (W i).model (W i).Carrier)
    (static : ∀ A : ℝ → ℝ, (∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
        ∀ (V : CompactCarrier.{u}) [ConnectedSpace V.Carrier]
          (h : SmoothRiemannianMetric V.model V.Carrier),
          closedCollapseHypotheses V h K A w₀ → Nonempty (Geometrization.GraphPresentation.RawGraphPresentation V)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ i : ι, (W i).model.boundary (W i).Carrier = ∅ →
        (∀ p, volumeCollapsedAtCurvatureScale (g i) w₀ p) →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (W i)) := by
  obtain ⟨w₀, hw₀, hwc, h⟩ := exists_threshold_closed_components_rawGraph K (fun _ => ι)
    (fun _ i => W i) (fun _ i => g i) (eventual_bound_of_fixed_family K ι W g) static
  exact ⟨w₀, hw₀, hwc, fun i => h 0 i⟩

end DifferentialGeometry.Geometry.Collapse

end

end StaticInterfaceApplications
