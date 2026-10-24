import DifferentialGeometry.Topology.Manifold.PartialChartEmbedding
import DifferentialGeometry.Topology.Manifold.ProductSectionEmbedding
import DifferentialGeometry.Topology.Manifold.ImmersionCriterion
import Mathlib.Topology.Maps.Basic

noncomputable section

open Set Topology Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]

namespace PartialDiffeomorph

theorem isSmoothEmbedding_slice
    (φ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (B × ℝ) M ∞)
    (c : ℝ) (hsource : ∀ x : B, (x, c) ∈ φ.source) :
    IsSmoothEmbedding I J ∞ (fun x : B => φ (x, c)) := by
  have hsection : IsSmoothEmbedding I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun x : B => (x, c)) :=
    _root_.Manifold.isSmoothEmbedding_prodMk_const c
  have hc : ContMDiff I J ∞ (fun x : B => φ (x, c)) :=
    contMDiffOn_univ.mp (φ.contMDiffOn_toFun.comp hsection.contMDiff.contMDiffOn
      (fun x _ => hsource x))
  have hemb : IsEmbedding (fun x : B => φ (x, c)) := by
    let f' : B → φ.source := fun x => ⟨(x, c), hsource x⟩
    have hf' : IsEmbedding f' := by
      apply IsEmbedding.subtypeVal.of_comp_iff.mp
      convert hsection.isEmbedding using 1
      ext x <;> simp [f']
    exact φ.toOpenPartialHomeomorph.isOpenEmbedding_restrict.isEmbedding.comp hf'
  refine ⟨?_, hemb⟩
  apply isImmersion_of_injective_mfderiv (by decide) hc
  intro x
  have hl := φ.isLocalDiffeomorphAt (I.prod 𝓘(ℝ, ℝ)) J ∞ (hsource x)
  change Function.Injective (mfderiv I J (φ.toPartialEquiv ∘ fun x : B => (x, c)) x)
  rw [mfderiv_comp x (hl.contMDiffAt.mdifferentiableAt (by simp))
    (hsection.contMDiff.mdifferentiableAt (by simp))]
  exact (hl.mfderivToContinuousLinearEquiv (by simp)).injective.comp
    ((hsection.isImmersion.isImmersionAt x).mfderiv_injective (by simp))

end PartialDiffeomorph

end DifferentialGeometry.Topology.Manifold
