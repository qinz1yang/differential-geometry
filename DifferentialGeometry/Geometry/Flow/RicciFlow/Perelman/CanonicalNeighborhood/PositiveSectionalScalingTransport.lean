module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalAlternativeTransport
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section


set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

section ScaledEigenvalue

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem canonicalAlternative_transport_positive_of_scaled_eigenvalue_lower_bound
    {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P]
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
    {x : M} {t : ℝ} {eps C : ℝ} {U : Set P}
    (data : Neck.PositiveComponent (M := P) U) (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P M ∞)
    (he : U ⊆ e.source) (hwhole : e '' U = connectedComponent x)
    (hQ : 0 < S.scalar t x) {c : ℝ} (hc : C⁻¹ ≤ c)
    (h : ∀ y ∈ e '' U, c ≤ leastCurvatureOperatorEigenvalueAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      (scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.scalar t x) hQ (S.metric t)) y
      (metricAlgebraicCurvatureTensorAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)
        (scaleMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.scalar t x) hQ (S.metric t)) y)) :
    Nonempty (CanonicalAlternative S D eps C x t (connectedComponent x)) :=
  canonicalAlternative_transport_positive data e he hwhole
    (secLower_of_scaleInvariant_lower_bound S hQ hc h)

end ScaledEigenvalue

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.DifferentialGeometry.Manifold ContDiff

universe u

variable {M N : Type u}
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N]

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.secLower_image_of_openPullbackMetric
    (F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞) {U : Set N} (hU : U ⊆ F.source)
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) {c : ℝ}
    (h : SecLower (openPullbackMetric F (sourceOpen F) (sourceOpen_subset F) g) c
      (Subtype.val ⁻¹' U)) :
    SecLower g c (F '' U) := by
  rintro z ⟨y, hy, rfl⟩ v w
  let Ω := sourceOpen F
  let V : TopologicalSpace.Opens M :=
    ⟨F '' (Ω : Set N), image_opens_isOpen F (sourceOpen_subset F)⟩
  let Φ : Ω ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ V := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo F (sourceOpen_subset F)
  let y' : Ω := ⟨y, hU hy⟩
  have hderiv (a : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y') :
      Φ.mfderivToContinuousLinearEquiv (by simp) y' a = mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y a := by
    have he := congrArg (fun L : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y' →L[ℝ] TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Φ y') => L a)
      (Diffeomorph.mfderivToContinuousLinearEquiv_coe Φ (by simp) (x := y'))
    exact he.trans (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo F (sourceOpen_subset F) y' a)
  obtain ⟨a, ha⟩ := (Φ.mfderivToContinuousLinearEquiv (by simp) y').surjective v
  obtain ⟨b, hb⟩ := (Φ.mfderivToContinuousLinearEquiv (by simp) y').surjective w
  have ha : mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y a = v := (hderiv a).symm.trans ha
  have hb : mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y b = w := (hderiv b).symm.trans hb
  have hab := h y' hy a b
  rw [openPullbackMetric_inner, openPullbackMetric_inner, openPullbackMetric_inner,
    ha, hb] at hab
  have hcurv := metricRm04StandardAt_pullback_localDiffeo g V Ω Φ y' a b b a
  dsimp only [Φ] at hcurv
  rw [DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo F (sourceOpen_subset F) y' a,
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo F (sourceOpen_subset F) y' b] at hcurv
  change metricRm04StandardAt (openPullbackMetric F Ω (sourceOpen_subset F) g) y' a b b a =
    metricRm04StandardAt g (F y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y a) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y b)
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y b) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y a) at hcurv
  rw [ha, hb] at hcurv
  have htuple {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P]
      (p : P) (a b : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel p) :
      vec4 (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (x := p) a b b a = (fun i : Fin 4 => ![a, b, b, a] i) := by
    ext i
    fin_cases i <;> rfl
  simp only [metricRm04StandardAt_apply] at hcurv
  rw [htuple, htuple] at hcurv
  exact hcurv ▸ hab

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
