module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public import DifferentialGeometry.Geometry.Curvature.Metric.Conditions
public import DifferentialGeometry.Geometry.Curvature.Metric.ConstantSectional
public import DifferentialGeometry.Geometry.Curvature.Metric.ConstantRicci
public import DifferentialGeometry.Geometry.Metric.Sphere.Isometry.OrthogonalAction
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.Shape
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

public section

open Bundle Manifold
open scoped ContDiff

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Metric Module
open scoped Manifold Topology ContDiff RealInnerProductSpace

open DifferentialGeometry.Geometry.Curvature.CovariantDerivative

namespace DifferentialGeometry
namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} [Fact (finrank ℝ E = n + 1)] [NeZero n]

omit [NeZero n] in
theorem metricRm04_round_invariant
    (e : E ≃ₗᵢ[ℝ] E) (x : sphere (0 : E) 1)
    (X Y Z W : TangentSpace (𝓡 n) x) :
    metricRm04StandardAt (roundMetric (E := E) (n := n)) x X Y Z W
      = metricRm04StandardAt (roundMetric (E := E) (n := n)) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e x)
          (mfderiv (𝓡 n) (𝓡 n) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e) x X)
          (mfderiv (𝓡 n) (𝓡 n) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e) x Y)
          (mfderiv (𝓡 n) (𝓡 n) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e) x Z)
          (mfderiv (𝓡 n) (𝓡 n) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e) x W) := by
  by_cases hn : n = 0
  · subst n
    let : Subsingleton (TangentSpace (𝓡 0) x) := by
      change Subsingleton (EuclideanSpace ℝ (Fin 0))
      infer_instance
    let : Subsingleton (TangentSpace (𝓡 0) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 0) e x)) := by
      change Subsingleton (EuclideanSpace ℝ (Fin 0))
      infer_instance
    have hX : X = 0 := Subsingleton.elim _ _
    have hY : Y = 0 := Subsingleton.elim _ _
    have hZ : Z = 0 := Subsingleton.elim _ _
    have hW : W = 0 := Subsingleton.elim _ _
    subst X
    subst Y
    subst Z
    subst W
    have hvx : vec4 (I := 𝓡 0) (0 : TangentSpace (𝓡 0) x) 0 0 0 = 0 := by
      funext i
      exact Subsingleton.elim _ _
    have hvy : vec4 (I := 𝓡 0)
        (0 : TangentSpace (𝓡 0) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 0) e x)) 0 0 0 = 0 := by
      funext i
      exact Subsingleton.elim _ _
    have hmf : mfderiv (𝓡 0) (𝓡 0) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 0) e) x
        (0 : TangentSpace (𝓡 0) x) = 0 :=
      (mfderiv (𝓡 0) (𝓡 0) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 0) e) x).map_zero
    unfold metricRm04StandardAt tensor04StandardAt
    rw [hmf, hvx, hvy]
    exact ((metricRm04At (I := 𝓡 0) (M := sphere (0 : E) 1)
      (roundMetric (E := E) (n := 0)) x).map_coord_zero 0 rfl).trans
        ((metricRm04At (I := 𝓡 0) (M := sphere (0 : E) 1)
          (roundMetric (E := E) (n := 0)) (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 0) e x)).map_coord_zero 0 rfl).symm
  · let : NeZero n := ⟨hn⟩
    have : NeZero (finrank ℝ (EuclideanSpace ℝ (Fin n))) := by
      rw [finrank_euclideanSpace_fin]
      infer_instance
    have : IsManifold (𝓡 n) 1 (sphere (0 : E) 1) :=
      EuclideanSpace.instIsManifoldSphere.of_le le_top
    have : IsManifold (𝓡 n) ((∞ : WithTop ℕ∞) + 1) (sphere (0 : E) 1) :=
      EuclideanSpace.instIsManifoldSphere.of_le le_top
    have h := metricRm04Standard_pullback (roundMetric (E := E) (n := n))
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e) x X Y Z W
    rwa [pullbackMetric_round_eq] at h

omit [NeZero n] in
omit [FiniteDimensional ℝ E] in
theorem roundMetric_sec_value (x : sphere (0 : E) 1) (X Y : TangentSpace (𝓡 n) x) :
    metricRm04StandardAt (roundMetric (E := E) (n := n)) x X Y Y X
      = (roundMetric (E := E) (n := n)).inner x X X * (roundMetric (E := E) (n := n)).inner x Y Y
        - (roundMetric (E := E) (n := n)).inner x X Y * (roundMetric (E := E) (n := n)).inner x X
          Y := by
  have : IsManifold (𝓡 n) ∞ (sphere (0 : E) 1) :=
    EuclideanSpace.instIsManifoldSphere.of_le le_top
  obtain ⟨Xc, hXc, hXcx⟩ :=
    exists_contMDiffSection_eventuallyEq_tangentConstAt (I := 𝓡 n) x X
  obtain ⟨Yc, hYc, hYcx⟩ :=
    exists_contMDiffSection_eventuallyEq_tangentConstAt (I := 𝓡 n) x Y
  rw [metricRm04StandardAt_apply,
    show metricRm04At (roundMetric (E := E) (n := n)) x
        = riemannCurvature04At (roundMetric (E := E) (n := n))
            (metricCov (roundMetric (E := E) (n := n)))
            (metricCov_smooth (roundMetric (E := E) (n := n))) x from rfl,
    riemannCurvature04At_apply_const,
    connectionRiemannCurvatureField_eq_smooth_of_eventuallyEq_tangentConst
      (metricCov (roundMetric (E := E) (n := n)))
      (metricCov_smooth (roundMetric (E := E) (n := n))) X Y Y Xc Yc Yc hXc hYc hYc,
    roundMetric_inner, real_inner_comm,
    dIncl_curv_inner Yc Xc Yc x X
      (ambDeriv_section_mdiffAt Yc Yc x) (ambDeriv_section_mdiffAt Yc Xc x),
    hXcx, hYcx]
  simp only [roundInner_apply, roundMetric_inner,
    real_inner_comm (dIncl (n := n) x Y) (dIncl (n := n) x X)]
  ring

omit [NeZero n]
  [FiniteDimensional ℝ E] in
theorem roundMetric_constPosSec :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : sphere (0 : E) 1) (X Y : TangentSpace (𝓡 n) x),
      metricRm04StandardAt (roundMetric (E := E) (n := n)) x X Y Y X
        = c * ((roundMetric (E := E) (n := n)).inner x X X * (roundMetric (E := E) (n := n)).inner x
          Y Y
            - (roundMetric (E := E) (n := n)).inner x X Y * (roundMetric (E := E) (n := n)).inner x
              X Y) :=
  ⟨1, one_pos, fun x X Y => by rw [one_mul]; exact roundMetric_sec_value x X Y⟩

omit [NeZero n] [FiniteDimensional ℝ E] in
theorem round_riemann_one (x : sphere (0 : E) 1)
    (X Y Z : TangentSpace (𝓡 n) x) :
    riemannOp (leviCivitaConnection (I := 𝓡 n) (roundMetric (E := E) (n := n))) x X Y Z =
      (roundMetric (E := E) (n := n)).inner x Y Z • X -
        (roundMetric (E := E) (n := n)).inner x X Z • Y := by
  by_cases hn : n = 0
  · subst n
    let : Subsingleton (TangentSpace (𝓡 0) x) := by
      change Subsingleton (EuclideanSpace ℝ (Fin 0))
      infer_instance
    have hX : X = 0 := Subsingleton.elim _ _
    have hY : Y = 0 := Subsingleton.elim _ _
    have hZ : Z = 0 := Subsingleton.elim _ _
    subst X
    subst Y
    subst Z
    simp
  · let : NeZero n := ⟨hn⟩
    have : IsManifold (𝓡 n) 1 (sphere (0 : E) 1) :=
      EuclideanSpace.instIsManifoldSphere.of_le le_top
    have : IsManifold (𝓡 n) 2 (sphere (0 : E) 1) :=
      EuclideanSpace.instIsManifoldSphere.of_le le_top
    have : IsManifold (𝓡 n) 3 (sphere (0 : E) 1) :=
      EuclideanSpace.instIsManifoldSphere.of_le le_top
    have : IsManifold (𝓡 n) ((∞ : WithTop ℕ∞) + 1) (sphere (0 : E) 1) :=
      EuclideanSpace.instIsManifoldSphere.of_le le_top
    have hRm :
        ∀ A B C D : TangentSpace (𝓡 n) x,
          metricRm04StandardAt (roundMetric (E := E) (n := n)) x A B C D =
            1 * ((roundMetric (E := E) (n := n)).inner x B C *
                (roundMetric (E := E) (n := n)).inner x A D -
              (roundMetric (E := E) (n := n)).inner x A C *
                (roundMetric (E := E) (n := n)).inner x B D) := by
      exact metricRm_of_sec (I := 𝓡 n)
        (M := sphere (0 : E) 1) (roundMetric (E := E) (n := n)) x 1
          (fun A B => by
            simpa only [one_mul] using roundMetric_sec_value (E := E) (n := n) x A B)
    simpa only [one_smul] using
      riemannOp_of_rm (I := 𝓡 n)
        (M := sphere (0 : E) 1) (roundMetric (E := E) (n := n)) x 1 hRm X Y Z

omit [FiniteDimensional ℝ E] in
theorem roundMetric_ricciTensor
    (x : sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) x) :
    ricciTensor (I := 𝓡 n) (roundMetric (E := E) (n := n)) x v w =
      ((n : ℝ) - 1) * (roundMetric (E := E) (n := n)).inner x v w := by
  have h := Curvature.ricci_of_op (I := 𝓡 n)
    (roundMetric (E := E) (n := n)) x 1
    (fun X Y Z => by
      simpa only [one_smul] using round_riemann_one (E := E) (n := n) x X Y Z)
    v w
  simpa [finrank_euclideanSpace_fin] using h

namespace Metric.Sphere.Round

theorem constantPositiveSectionalCurvatureMetric_roundMetric_sphereThree :
    constantPositiveSectionalCurvatureMetric
      (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) := by
  apply (constantPositiveSectionalCurvatureMetric_iff _).2
  refine ⟨1, one_pos, fun x v w hLI => ?_⟩
  have hden : 0 < (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).inner x v v *
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).inner x w w -
      ((roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).inner x v w) ^ 2 := by
    simpa only [DifferentialGeometry.Geometry.Curvature.Riemann.sectionalCurvatureDenominator_def]
      using Riemann.sectionalCurvatureDenominator_pos_of_linearIndependent
        (I := 𝓡 3) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) x v w hLI
  rw [DifferentialGeometry.Geometry.Curvature.Riemann.sectionalCurvature_eq_metricRm04StandardAt_div,
    DifferentialGeometry.Geometry.roundMetric_sec_value]
  field_simp [ne_of_gt hden]

end Metric.Sphere.Round

end Geometry
end DifferentialGeometry
