import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.TensorAction.UnitEvaluation
import DifferentialGeometry.Geometry.Connection.TensorNabla.Curvature.TensorRS
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.Tensor.FiberNorm
import Mathlib.Topology.Order.Compact
open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor0SNabla
    DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance tensor0SModelNormedSpace_local2 {s : ℕ} :
    NormedSpace ℝ (Tensor0SModel s ℝ E) :=
  Tensor0SBundle.tensor0SModelNormedSpace s

private local instance tensorRSModelFiniteDimensional_local2 {r s : ℕ} :
    FiniteDimensional ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModel_finiteDimensional r s

private local instance tensor0SModelFiniteDimensional_local2 {s : ℕ} :
    FiniteDimensional ℝ (Tensor0SModel s ℝ E) :=
  continuousMultilinearMap_finiteDimensional s

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_inner_self_nonneg2 (g : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) : 0 ≤ g.inner x v v := by
  rcases eq_or_ne v 0 with hv0 | hv0
  · rw [hv0]; simp
  · exact (g.pos x v hv0).le

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma exists_smooth_tensorRS_section_eq (r s : ℕ) (x : M) (T₀ : TensorRSSpace r s I x) :
    ∃ A : Π b : M, TensorRSSpace r s I b, A x = T₀ ∧
      ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun b => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) b (A b)) := by
  let : TopologicalSpace (TotalSpace (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y)) := tensorRSBundleTopology r s
  let : FiberBundle (TensorRSModel r s ℝ E) (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundleFiber r s
  let : VectorBundle ℝ (TensorRSModel r s ℝ E) (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundle_vector r s
  let : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) I := tensorRSBundle_smooth ∞ r s
  exact ⟨smoothExtensionFiber (I := I) (F := TensorRSModel r s ℝ E)
      (V := fun b => TensorRSSpace r s I b) x T₀,
    smoothExtensionFiber_eq (I := I) (F := TensorRSModel r s ℝ E)
      (V := fun b => TensorRSSpace r s I b) x T₀,
    smoothExtensionFiber_contMDiff (I := I) (F := TensorRSModel r s ℝ E)
      (V := fun b => TensorRSSpace r s I b) x T₀⟩

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma exists_smooth_tensor0S_section_eq2 (r : ℕ) (x : M) (Y₀ : Tensor0SSpace r I x) :
    ∃ A : Π b : M, Tensor0SSpace r I b, A x = Y₀ ∧
      ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E)) ∞
        (fun b => TotalSpace.mk' (Tensor0SModel r ℝ E)
          (E := fun z : M => Tensor0SSpace r I z) b (A b)) := by
  let : TopologicalSpace (TotalSpace (Tensor0SModel r ℝ E) (fun y : M => Tensor0SSpace r I y)) :=
    tensor0SBundleTopology r
  let : FiberBundle (Tensor0SModel r ℝ E) (fun y : M => Tensor0SSpace r I y) :=
    tensor0SBundleFiber r
  let : VectorBundle ℝ (Tensor0SModel r ℝ E) (fun y : M => Tensor0SSpace r I y) :=
    tensor0SBundle_vector r
  let : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (Tensor0SModel r ℝ E)
      (fun y : M => Tensor0SSpace r I y) I := tensor0SBundle_smooth ∞ r
  exact ⟨smoothExtensionFiber (I := I) (F := Tensor0SModel r ℝ E)
      (V := fun b => Tensor0SSpace r I b) x Y₀,
    smoothExtensionFiber_eq (I := I) (F := Tensor0SModel r ℝ E)
      (V := fun b => Tensor0SSpace r I b) x Y₀,
    smoothExtensionFiber_contMDiff (I := I) (F := Tensor0SModel r ℝ E)
      (V := fun b => Tensor0SSpace r I b) x Y₀⟩

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem riemannOp_tensorCovRS_apply_eval
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) (v w : TangentSpace I x)
    (T : TensorRSSpace r s I x) (Y₀ : Tensor0SSpace r I x) (u : Fin s → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
            riemannOp (tensorCov (I := I) g r s) x v w T) Y₀) u =
      Tensor0SSpace.toModel
          (riemannOp (tensor0SCovariantDerivative I M s (LeviCivita (I := I) g)) x v w
            ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T) Y₀)) u -
        Tensor0SSpace.toModel
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T)
            (riemannOp (tensor0SCovariantDerivative I M r (LeviCivita (I := I) g)) x v w Y₀))
              u := by
  classical
  let : TopologicalSpace (TotalSpace (Tensor0SModel r ℝ E)
      (fun y : M => Tensor0SSpace r I y)) := tensor0SBundleTopology r
  let : FiberBundle (Tensor0SModel r ℝ E) (fun y : M => Tensor0SSpace r I y) :=
    tensor0SBundleFiber r
  let : VectorBundle ℝ (Tensor0SModel r ℝ E) (fun y : M => Tensor0SSpace r I y) :=
    tensor0SBundle_vector r
  let : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (Tensor0SModel r ℝ E)
      (fun y : M => Tensor0SSpace r I y) I := tensor0SBundle_smooth ∞ r
  let : TopologicalSpace (TotalSpace (Tensor0SModel s ℝ E)
      (fun y : M => Tensor0SSpace s I y)) := tensor0SBundleTopology s
  let : FiberBundle (Tensor0SModel s ℝ E) (fun y : M => Tensor0SSpace s I y) :=
    tensor0SBundleFiber s
  let : VectorBundle ℝ (Tensor0SModel s ℝ E) (fun y : M => Tensor0SSpace s I y) :=
    tensor0SBundle_vector s
  let : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (Tensor0SModel s ℝ E)
      (fun y : M => Tensor0SSpace s I y) I := tensor0SBundle_smooth ∞ s
  let : TopologicalSpace (TotalSpace (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y)) := tensorRSBundleTopology r s
  let : FiberBundle (TensorRSModel r s ℝ E) (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundleFiber r s
  let : VectorBundle ℝ (TensorRSModel r s ℝ E) (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundle_vector r s
  let : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) I := tensorRSBundle_smooth ∞ r s
  set X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (smoothExtensionTangent (I := I) x v)
      (smoothExtensionTangent_contMDiff (I := I) x v) with hX_def
  set W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (smoothExtensionTangent (I := I) x w)
      (smoothExtensionTangent_contMDiff (I := I) x w) with hW_def
  have hXx : (X : Π b : M, TangentSpace I b) x = v := smoothExtensionTangent_eq (I := I) x v
  have hWx : (W : Π b : M, TangentSpace I b) x = w := smoothExtensionTangent_eq (I := I) x w
  have hX_smooth := smoothExtensionTangent_contMDiff (I := I) x v
  have hW_smooth := smoothExtensionTangent_contMDiff (I := I) x w
  obtain ⟨A, hAx, hA_smooth⟩ := exists_smooth_tensorRS_section_eq (I := I) (M := M) r s x T
  set τ : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯ :=
    ContMDiffSection.mk A hA_smooth with hτ_def
  obtain ⟨B, hBx, hB_smooth⟩ := exists_smooth_tensor0S_section_eq2 (I := I) (M := M) r x Y₀
  set Y : Cₛ^∞⟮I; Tensor0SModel r ℝ E, (fun x : M => Tensor0SSpace r I x)⟯ :=
    ContMDiffSection.mk B hB_smooth with hY_def
  have hτx : (τ : Π b : M, TensorRSSpace r s I b) x = T := hAx
  have hYx : (Y : Π b : M, Tensor0SSpace r I b) x = Y₀ := hBx
  have hkey := riemannSec_tensorCov_apply_eval (I := I) (M := M) g r s X W τ Y x u
  have hLHS : (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
        riemannOp (tensorCov (I := I) g r s) x v w T) Y₀ =
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
        riemannSec (tensorCov (I := I) g r s) (fun b => X b) (fun b => W b)
          (fun b => τ b) x) (Y x) := by
    have hop := riemannOp_apply_smooth (cov := tensorCov (I := I) g r s)
      (X := fun b => X b) (Y := fun b => W b) (Z := fun b => τ b) (x := x)
      hX_smooth hW_smooth hA_smooth
    simpa only [hXx, hWx, hτx, hYx] using
      congrArg (fun Q : TensorRSSpace r s I x =>
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Q) (Y x)) hop
  have hpaired_smooth : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
      (T% (fun b : M => (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from τ b) (Y b))) := by
    have hϕ : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E)) ∞
        (fun b : M => TotalSpace.mk' (Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E)
          (E := fun y : M => Tensor0SSpace r I y →L[ℝ] Tensor0SSpace s I y) b
          (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from A b)) := hA_smooth
    exact ContMDiff.clm_bundle_apply (b := id) hϕ hB_smooth
  have hCov : riemannSec (tensor0SCovariantDerivative I M s (LeviCivita (I := I) g))
        (fun b => X b) (fun b => W b)
        (fun b => (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from τ b) (Y b)) x =
      riemannOp (tensor0SCovariantDerivative I M s (LeviCivita (I := I) g)) x v w
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from T) Y₀) := by
    simpa only [hXx, hWx, hτx, hYx] using riemannSec_eq_riemannOp_smooth
      (cov := tensor0SCovariantDerivative I M s (LeviCivita (I := I) g))
      (X := fun b => X b) (Y := fun b => W b)
      (Z := fun b => (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from τ b) (Y b))
      (x := x) hX_smooth hW_smooth hpaired_smooth
  have hContra : riemannSec (tensor0SCovariantDerivative I M r (LeviCivita (I := I) g))
        (fun b => X b) (fun b => W b) (fun b => Y b) x =
      riemannOp (tensor0SCovariantDerivative I M r (LeviCivita (I := I) g)) x v w Y₀ := by
    simpa only [hXx, hWx, hYx] using riemannSec_eq_riemannOp_smooth
      (cov := tensor0SCovariantDerivative I M r (LeviCivita (I := I) g))
      (X := fun b => X b) (Y := fun b => W b) (Z := fun b => Y b)
      (x := x) hX_smooth hW_smooth hB_smooth
  calc
    _ = Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
            riemannSec (tensorCov (I := I) g r s) (fun b => X b) (fun b => W b)
              (fun b => τ b) x) (Y x)) u :=
      congrArg (fun Q : Tensor0SSpace s I x => Tensor0SSpace.toModel Q u) hLHS
    _ = _ := by simpa only [hCov, hContra, hτx] using hkey

end Curvature
end Geometry
end DifferentialGeometry

end
