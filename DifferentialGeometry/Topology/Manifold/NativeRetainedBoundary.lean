import DifferentialGeometry.Topology.Manifold.Attachment.RadialInducedBoundaryOrientation
import DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary

set_option autoImplicit false
noncomputable section
open Set Function Module Filter Manifold
open DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev ER := E2 × E1
private abbrev IH := ModelProd E2 (EuclideanHalfSpace 1)
private abbrev IR := (𝓡 2).prod (𝓡∂ 1)
private abbrev S2 := Metric.sphere (0 : E3) 1
private abbrev Collar (B : ℝ) := S2 × Ico (0 : ℝ) B
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
private local instance : HasSmoothBoundary ER IH IR := productHalfSpaceBoundaryModel
private local instance : Nonempty (HasSmoothBoundary.boundaryH IR) := show Nonempty E2 from inferInstance
private local instance {M : Type*} [TopologicalSpace M] [ChartedSpace IH M]
    [IsManifold IR ∞ M] : ChartedSpace E2 (BoundaryManifold IR M) := BoundaryManifold.chartedSpace (I := IR)
private local instance {M : Type*} [TopologicalSpace M] [ChartedSpace IH M]
    [IsManifold IR ∞ M] : IsManifold (𝓡 2) ∞ (BoundaryManifold IR M) := BoundaryManifold.isManifold (I := IR)
private def nativeFaceForward {B : ℝ} (hB : 0 < B) :
    letI := halfClosedIntervalChartedSpace hB
    BoundaryManifold IR (Collar B) → retainedFace B := by
  let := halfClosedIntervalChartedSpace hB
  exact fun b => ⟨b.val, (Set.ext_iff.mp (retainedCylinder_boundary_eq hB) b.val).mp b.property⟩
private def nativeFaceInverse {B : ℝ} (hB : 0 < B) :
    letI := halfClosedIntervalChartedSpace hB
    retainedFace B → BoundaryManifold IR (Collar B) := by
  let := halfClosedIntervalChartedSpace hB
  exact fun q => ⟨q.val, (Set.ext_iff.mp (retainedCylinder_boundary_eq hB) q.val).mpr q.property⟩
private theorem nativeFaceForward_smooth {B : ℝ} (hB : 0 < B) :
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    letI := retainedFaceChartedSpace hB
    ContMDiff (𝓡 2) (𝓡 2) ∞ (nativeFaceForward hB) := by
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  have hp : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun b : BoundaryManifold IR (Collar B) => b.val.1) :=
    contMDiff_fst.comp (boundaryInclusion_contMDiff (I := IR) (M := Collar B))
  have he : nativeFaceForward hB =
      (fun b : BoundaryManifold IR (Collar B) => retainedFaceDiffeomorph hB b.val.1) := by
    funext b
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact (nativeFaceForward hB b).property
  rw [he]
  exact (retainedFaceDiffeomorph hB).contMDiff.comp hp
private theorem nativeFaceInverse_smooth {B : ℝ} (hB : 0 < B) :
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    letI := retainedFaceChartedSpace hB
    ContMDiff (𝓡 2) (𝓡 2) ∞ (nativeFaceInverse hB) := by
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  exact contMDiff_into_boundary (nativeFaceInverse hB) (retainedFaceInclusion_contMDiff hB)

def retainedBoundaryFaceDiffeomorph {B : ℝ} (hB : 0 < B) :
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    letI := retainedFaceChartedSpace hB
    BoundaryManifold IR (Collar B) ≃ₘ⟮𝓡 2, 𝓡 2⟯ retainedFace B := by
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  exact
    { toFun := nativeFaceForward hB
      invFun := nativeFaceInverse hB
      left_inv := fun _ => by apply Subtype.ext; rfl
      right_inv := fun _ => by apply Subtype.ext; rfl
      contMDiff_toFun := nativeFaceForward_smooth hB
      contMDiff_invFun := nativeFaceInverse_smooth hB }

theorem retainedBoundaryFaceDiffeomorph_apply {B : ℝ} (hB : 0 < B) :
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    letI := retainedFaceChartedSpace hB
    ∀ b : BoundaryManifold IR (Collar B), (retainedBoundaryFaceDiffeomorph hB b).val = b.val := by
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  intro b
  rfl

theorem retainedBoundaryFaceDiffeomorph_symm_apply {B : ℝ} (hB : 0 < B) :
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    letI := retainedFaceChartedSpace hB
    ∀ q : retainedFace B, ((retainedBoundaryFaceDiffeomorph hB).symm q).val = q.val := by
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  intro q
  rfl
end DifferentialGeometry.Topology.Manifold
