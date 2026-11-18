module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalAlternativeTransport
public import DifferentialGeometry.Geometry.Neck.PositiveComponent
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

open DifferentialGeometry.Geometry.Curvature.DimensionThree

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle

universe u

section ScaledEigenvalue

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem canonicalAlternative_transport_positive_of_scaled_eigenvalue_lower_bound
    {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P]
    {D : RealTimeInterval} {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D}
    {x : M} {t : ℝ} {eps C : ℝ} {U : Set P}
    (data : Neck.PositiveComponent (M := P) U) (e : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel P M ∞)
    (he : U ⊆ e.source) (hwhole : e '' U = connectedComponent x)
    (hQ : 0 < S.scalar t x) {c : ℝ} (hc : C⁻¹ ≤ c)
    (h : ∀ y ∈ e '' U, c ≤ leastCurvatureOperatorEigenvalueAt (I := Topology.Manifold.ThreeSpaceModel)
      (scaleMetric (I := Topology.Manifold.ThreeSpaceModel) (S.scalar t x) hQ (S.base.metric t)) y
      (metricAlgebraicCurvatureTensorAt (I := Topology.Manifold.ThreeSpaceModel) (M := M)
        (scaleMetric (I := Topology.Manifold.ThreeSpaceModel) (S.scalar t x) hQ (S.base.metric t)) y)) :
    Nonempty (CanonicalAlternative S eps C x t (connectedComponent x)) :=
  canonicalAlternative_transport_positive data e he hwhole
    (secLower_of_scaleInvariant_lower_bound S hQ hc h)

end ScaledEigenvalue

theorem _root_.DifferentialGeometry.Geometry.Curvature.secLower_scaleMetric_roundMetricSphereThree {a : ℝ} (ha : 0 < a) :
    SecLower (M := Sphere 3)
      (scaleMetric (I := Topology.Manifold.ThreeSpaceModel) a ha
        (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3))) a⁻¹ Set.univ :=
  (secLower_scaleMetric_iff ha (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3))
    Set.univ).mpr (by
      rw [inv_mul_cancel₀ ha.ne']
      exact DifferentialGeometry.Geometry.Neck.secLower_roundMetricSphereThree)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.DifferentialGeometry.Manifold ContDiff

universe u

variable {M N : Type u}
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ N] [T2Space N]

theorem _root_.DifferentialGeometry.Geometry.Curvature.secLower_image_of_openPullbackMetric
    (F : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel N M ∞) {U : Set N} (hU : U ⊆ F.source)
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M) {c : ℝ}
    (h : SecLower (openPullbackMetric F (sourceOpen F) (sourceOpen_subset F) g) c
      (Subtype.val ⁻¹' U)) :
    SecLower g c (F '' U) := by
  rintro z ⟨y, hy, rfl⟩ v w
  let Ω := sourceOpen F
  let V : TopologicalSpace.Opens M :=
    ⟨F '' (Ω : Set N), image_opens_isOpen F (sourceOpen_subset F)⟩
  let Φ : Ω ≃ₘ⟮Topology.Manifold.ThreeSpaceModel, Topology.Manifold.ThreeSpaceModel⟯ V := PartialDiffeomorph.toOpensDiffeo F (sourceOpen_subset F)
  let y' : Ω := ⟨y, hU hy⟩
  have hderiv (a : TangentSpace Topology.Manifold.ThreeSpaceModel y') :
      Φ.mfderivToContinuousLinearEquiv (by simp) y' a = mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F y a := by
    have he := congrArg (fun L : TangentSpace Topology.Manifold.ThreeSpaceModel y' →L[ℝ] TangentSpace Topology.Manifold.ThreeSpaceModel (Φ y') => L a)
      (Diffeomorph.mfderivToContinuousLinearEquiv_coe Φ (by simp) (x := y'))
    exact he.trans (PartialDiffeomorph.mfderiv_toOpensDiffeo F (sourceOpen_subset F) y' a)
  obtain ⟨a, ha⟩ := (Φ.mfderivToContinuousLinearEquiv (by simp) y').surjective v
  obtain ⟨b, hb⟩ := (Φ.mfderivToContinuousLinearEquiv (by simp) y').surjective w
  have ha : mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F y a = v := (hderiv a).symm.trans ha
  have hb : mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F y b = w := (hderiv b).symm.trans hb
  have hab := h y' hy a b
  rw [openPullbackMetric_inner, openPullbackMetric_inner, openPullbackMetric_inner,
    ha, hb] at hab
  have hcurv := metricRm04StandardAt_pullback_localDiffeo g V Ω Φ y' a b b a
  dsimp only [Φ] at hcurv
  rw [PartialDiffeomorph.mfderiv_toOpensDiffeo F (sourceOpen_subset F) y' a,
    PartialDiffeomorph.mfderiv_toOpensDiffeo F (sourceOpen_subset F) y' b] at hcurv
  change metricRm04StandardAt (openPullbackMetric F Ω (sourceOpen_subset F) g) y' a b b a =
    metricRm04StandardAt g (F y) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F y a) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F y b)
      (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F y b) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel F y a) at hcurv
  rw [ha, hb] at hcurv
  have htuple {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P]
      (p : P) (a b : TangentSpace Topology.Manifold.ThreeSpaceModel p) :
      vec4 (I := Topology.Manifold.ThreeSpaceModel) (x := p) a b b a = (fun i : Fin 4 => ![a, b, b, a] i) := by
    ext i
    fin_cases i <;> rfl
  simp only [metricRm04StandardAt_apply] at hcurv
  rw [htuple, htuple] at hcurv
  exact hcurv ▸ hab

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
