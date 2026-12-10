module

public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.ConstCurvature
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Diffeomorph

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

noncomputable def _root_.DifferentialGeometry.Geometry.Neck.positiveComponentOfDiffeomorphSphereThree
    (e : Diffeomorph (𝓡 3) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Sphere 3) M ∞) :
    Geometry.Neck.PositiveComponent (M := M) Set.univ :=
  Geometry.Neck.PositiveComponent.sphere e.toPartialDiffeomorph
    (by simp [Diffeomorph.toPartialDiffeomorph]) (by simp [Diffeomorph.toPartialDiffeomorph])

noncomputable def _root_.DifferentialGeometry.Geometry.Neck.positiveComponentOfDiffeomorphProjective
    (Z : Type u) [TopologicalSpace Z] [ChartedSpace ThreeSpace Z] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Z]
    [T2Space Z] [CompactSpace Z] (P : DifferentialGeometry.Topology.ThreeManifold.ProjectivePresentation Z)
    (e : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z M ∞) :
    Geometry.Neck.PositiveComponent (M := M) Set.univ :=
  Geometry.Neck.PositiveComponent.projective Z P e.toPartialDiffeomorph
    (by simp [Diffeomorph.toPartialDiffeomorph]) (by simp [Diffeomorph.toPartialDiffeomorph])

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.Geometry.Neck

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff

theorem nonempty_positiveComponent_sphereThree :
    Nonempty (PositiveComponent (M := Sphere 3) Set.univ) :=
  ⟨positiveComponentOfDiffeomorphSphereThree
    (Diffeomorph.refl (𝓡 3) (Sphere 3) ∞)⟩

private theorem trans_target_private {n : WithTop ℕ∞}
    {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
    (F : PartialDiffeomorph I J M N n) (e : PartialDiffeomorph J K N P n) :
    (F.trans e).target = e '' (e.source ∩ F.target) := by
  rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_toPartialEquiv,
    PartialEquiv.trans_target'']
  rfl

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]

private theorem curvatureFormat_eq_vec4 {x : M} (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    (fun i : Fin 4 => ![v, w, w, v] i) = vec4 v w w v := by
  funext i
  fin_cases i <;> simp [vec4]

theorem secLower_roundMetricSphereThree :
    SecLower (M := Sphere 3)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) 1 Set.univ := by
  intro x _ v w
  rw [one_mul, curvatureFormat_eq_vec4 v w,
    ← metricRm04StandardAt_apply (I := 𝓡 3) (M := Sphere 3)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) x v w w v,
    roundMetric_sec_value (E := EuclideanSpace ℝ (Fin 4)) (n := 3) x v w]
  exact le_of_eq (by ring)

theorem nonempty_positiveComponent_of_univ_eq {U : Set M} (h : Set.univ = U)
    (hP : Nonempty (PositiveComponent (M := M) Set.univ)) :
    Nonempty (PositiveComponent (M := M) U) :=
  h ▸ hP

theorem _root_.DifferentialGeometry.Geometry.Neck.nonempty_positiveComponent_transport_sphereThree
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
      DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
      (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3) M ∞)
    (hsrc : e.source = Set.univ) :
    Nonempty (Geometry.Neck.PositiveComponent (M := M) (e '' Set.univ)) := by
  let F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
      DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
      (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3)
      (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3) ∞ :=
    (Diffeomorph.refl (𝓡 3) (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3) ∞).toPartialDiffeomorph
  have hFsrc : F.source = Set.univ := rfl
  have hFtgt : F.target = Set.univ := rfl
  refine ⟨Geometry.Neck.PositiveComponent.sphere (PartialDiffeomorph.trans F e) ?_ ?_⟩
  · rw [PartialDiffeomorph.trans_source, hFsrc, hsrc]
    simp
  · rw [trans_target_private, hFtgt, hsrc, Set.univ_inter]

end DifferentialGeometry.Geometry.Neck
