import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CompactClassification
import DifferentialGeometry.Geometry.Collapse.Inhabitants.DihedralCurvature
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SphericalMetric
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceFormCovering
import DifferentialGeometry.Geometry.Thurston.ConstantCurvatureAtlas
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Sectional

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature

universe u

theorem sectionalBoundedBelow_zero_of_rm04_eq_mul_gram74
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (x : M) (X Y : TangentSpace I x), metricRm04StandardAt g x X Y Y X =
      κ * (g.inner x X X * g.inner x Y Y - g.inner x X Y * g.inner x X Y)) :
    SectionalBoundedBelow g 0 := by
  intro x v w
  rw [zero_mul, h x v w]
  refine mul_nonneg hκ (sub_nonneg.mpr ?_)
  simpa only [pow_two] using SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x v w

theorem exists_nonneg_metric_sphericalSpaceForm74 (G : SphericalSpaceFormGroup) :
    ∃ g : SmoothRiemannianMetric (𝓡 3) G.manifold.Carrier, SectionalBoundedBelow g 0 :=
  ⟨DifferentialGeometry.Geometry.sphericalMetric (sphericalSpaceFormQuotientModelOfSphericalSpaceFormGroup G),
    sectionalBoundedBelow_zero_of_rm04_eq_mul_gram74 _ zero_le_one (fun x X Y =>
      (DifferentialGeometry.Geometry.sphericalMetric_sectional_one _ x X Y).trans (one_mul _).symm)⟩

theorem exists_nonneg_metric_dihedral74 :
    ∃ g : SmoothRiemannianMetric (𝓡 3)
      (connectedSum projectiveThreeSpaceLift.{0} projectiveThreeSpaceLift.{0}).Carrier,
      SectionalBoundedBelow g 0 :=
  ⟨dihedralMetric 1 1 one_pos one_pos,
    fun x => dihedralMetric_sectional_nonneg 1 1 one_pos one_pos x⟩

theorem sectionalBoundedBelow_zero_of_euclidean74 {P : ConnectedClosedOrientedManifold.{u} 3}
    (G : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hG : G.model = .euclidean) :
    SectionalBoundedBelow G.metric 0 := by
  have hA : DifferentialGeometry.Geometry.HasThurstonAtlas G.metric .euclidean :=
    Eq.mp (congrArg (DifferentialGeometry.Geometry.HasThurstonAtlas G.metric) hG) G.atlas
  have hc := (DifferentialGeometry.Geometry.hasConstantSectionalCurvature_iff G.metric 0).mp
    (DifferentialGeometry.Geometry.hasConstantSectionalCurvature_of_hasThurstonAtlas_euclidean hA)
  intro x v w
  simpa only [pow_two] using (hc x v w).ge

section SphereTwoTimesCircle

local instance sphereTwoDim74 : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩

local instance sphereOneDim74 : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨by simp⟩

def sphereTwoTimesCircleMetric74 :
    SmoothRiemannianMetric ((𝓡 2).prod (𝓡 1)) SphereTwoTimesCircle :=
  (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).prod
    (roundMetric (E := EuclideanSpace ℝ (Fin 2)) (n := 1))

theorem metricRm04At_round_nonneg74 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (x : Metric.sphere (0 : E) 1) (b : Fin 4 → TangentSpace (𝓡 n) x) (h03 : b 0 = b 3)
    (h12 : b 1 = b 2) : 0 ≤ metricRm04At (roundMetric (E := E) (n := n)) x b := by
  have hb : b = vec4 (b 0) (b 1) (b 2) (b 3) := by
    ext k
    fin_cases k <;> rfl
  rw [hb, ← metricRm04StandardAt_apply, ← h03, ← h12, roundMetric_sec_value]
  refine sub_nonneg.mpr ?_
  simpa only [pow_two] using
    SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq (roundMetric (E := E) (n := n)) x
      (b 0) (b 1)

theorem sphereTwoTimesCircleMetric74_nonneg :
    SectionalBoundedBelow sphereTwoTimesCircleMetric74 0 := by
  intro x v w
  rw [zero_mul, metricRm04StandardAt_apply, sphereTwoTimesCircleMetric74,
    metricRm04At_productMetric_apply]
  exact add_nonneg
    (metricRm04At_round_nonneg74 (E := EuclideanSpace ℝ (Fin 3)) (n := 2) x.1 _ rfl rfl)
    (metricRm04At_round_nonneg74 (E := EuclideanSpace ℝ (Fin 2)) (n := 1) x.2 _ rfl rfl)

end SphereTwoTimesCircle

theorem exists_nonneg_metric_of_isCompactNonnegativeType74
    (P : ConnectedClosedOrientedManifold.{0} 3) (h : IsCompactNonnegativeType P) :
    ∃ g : SmoothRiemannianMetric (𝓡 3) P.Carrier, SectionalBoundedBelow g 0 := by
  rcases h with ⟨Γ, ⟨F⟩⟩ | ⟨⟨Φ⟩⟩ | ⟨⟨Φ⟩⟩ | ⟨⟨G, hG⟩, -⟩
  · obtain ⟨g, hg⟩ := exists_nonneg_metric_sphericalSpaceForm74 Γ
    exact exists_sectionalBoundedBelow_of_diffeomorph F.1 g hg
  · exact exists_sectionalBoundedBelow_of_diffeomorph Φ _ sphereTwoTimesCircleMetric74_nonneg
  · obtain ⟨g, hg⟩ := exists_nonneg_metric_dihedral74
    exact exists_sectionalBoundedBelow_of_diffeomorph Φ g hg
  · exact ⟨G.metric, sectionalBoundedBelow_zero_of_euclidean74 G hG⟩

end DifferentialGeometry.Geometry.Collapse
