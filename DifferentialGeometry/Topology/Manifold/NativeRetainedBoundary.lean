module

public import DifferentialGeometry.Topology.Manifold.Attachment.RadialInducedBoundaryOrientation
public import DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Module Filter Manifold
open DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold

abbrev NativeRetainedBoundary.E3 := EuclideanSpace ℝ (Fin 3)
abbrev NativeRetainedBoundary.E2 := EuclideanSpace ℝ (Fin 2)
abbrev NativeRetainedBoundary.E1 := EuclideanSpace ℝ (Fin 1)
abbrev NativeRetainedBoundary.ER := NativeRetainedBoundary.E2 × NativeRetainedBoundary.E1
abbrev NativeRetainedBoundary.IH := ModelProd NativeRetainedBoundary.E2 (EuclideanHalfSpace 1)
abbrev NativeRetainedBoundary.IR := (𝓡 2).prod (𝓡∂ 1)
abbrev NativeRetainedBoundary.S2 := Metric.sphere (0 : NativeRetainedBoundary.E3) 1
abbrev Collar (B : ℝ) := NativeRetainedBoundary.S2 × Ico (0 : ℝ) B
private local instance : Fact (Module.finrank ℝ NativeRetainedBoundary.E3 = 2 + 1) := ⟨by simp⟩
local instance NativeRetainedBoundary.instHasSmoothBoundaryERIHIR : HasSmoothBoundary NativeRetainedBoundary.ER IH IR := productHalfSpaceBoundaryModel
private local instance : Nonempty (HasSmoothBoundary.boundaryH NativeRetainedBoundary.IR) := show Nonempty NativeRetainedBoundary.E2 from inferInstance
local instance NativeRetainedBoundary.instChartedSpaceE2BoundaryManifoldProdEuclideanSpaceRealFinOfNatNatModelProdEuclideanHalfSpaceIROfIsManifoldSomeENatTop {M : Type*} [TopologicalSpace M] [ChartedSpace NativeRetainedBoundary.IH M]
    [IsManifold NativeRetainedBoundary.IR ∞ M] : ChartedSpace NativeRetainedBoundary.E2 (BoundaryManifold IR M) := BoundaryManifold.chartedSpace (I := IR)
private local instance {M : Type*} [TopologicalSpace M] [ChartedSpace NativeRetainedBoundary.IH M]
    [IsManifold NativeRetainedBoundary.IR ∞ M] : IsManifold (𝓡 2) ∞ (BoundaryManifold NativeRetainedBoundary.IR M) := BoundaryManifold.isManifold (I := NativeRetainedBoundary.IR)
def nativeFaceForward {B : ℝ} (hB : 0 < B) :
    letI := halfClosedIntervalChartedSpace hB
    BoundaryManifold NativeRetainedBoundary.IR (Collar B) → retainedFace B := by
  let := halfClosedIntervalChartedSpace hB
  exact fun b => ⟨b.val, (Set.ext_iff.mp (retainedCylinder_boundary_eq hB) b.val).mp b.property⟩
def nativeFaceInverse {B : ℝ} (hB : 0 < B) :
    letI := halfClosedIntervalChartedSpace hB
    retainedFace B → BoundaryManifold NativeRetainedBoundary.IR (Collar B) := by
  let := halfClosedIntervalChartedSpace hB
  exact fun q => ⟨q.val, (Set.ext_iff.mp (retainedCylinder_boundary_eq hB) q.val).mpr q.property⟩
theorem nativeFaceForward_smooth {B : ℝ} (hB : 0 < B) :
    letI := halfClosedIntervalChartedSpace hB
    letI := halfClosedInterval_isManifold hB
    letI := retainedFaceChartedSpace hB
    ContMDiff (𝓡 2) (𝓡 2) ∞ (nativeFaceForward hB) := by
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let := retainedFaceChartedSpace hB
  have hp : ContMDiff (𝓡 2) (𝓡 2) ∞ (fun b : BoundaryManifold NativeRetainedBoundary.IR (Collar B) => b.val.1) :=
    contMDiff_fst.comp (boundaryInclusion_contMDiff (I := NativeRetainedBoundary.IR) (M := Collar B))
  have he : nativeFaceForward hB =
      (fun b : BoundaryManifold NativeRetainedBoundary.IR (Collar B) => retainedFaceDiffeomorph hB b.val.1) := by
    funext b
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact (nativeFaceForward hB b).property
  rw [he]
  exact (retainedFaceDiffeomorph hB).contMDiff.comp hp
theorem nativeFaceInverse_smooth {B : ℝ} (hB : 0 < B) :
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
    BoundaryManifold NativeRetainedBoundary.IR (Collar B) ≃ₘ⟮𝓡 2, 𝓡 2⟯ retainedFace B := by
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
    ∀ b : BoundaryManifold NativeRetainedBoundary.IR (Collar B), (retainedBoundaryFaceDiffeomorph hB b).val = b.val := by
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
