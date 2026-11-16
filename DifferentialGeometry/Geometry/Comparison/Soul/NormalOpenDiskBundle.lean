module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Dynamics.Flow
public import DifferentialGeometry.Geometry.Bundle.TotalSpaceSmul
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalBundleCompactness
public import DifferentialGeometry.Geometry.Bundle.TotalSpaceOpenDisk

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry.Comparison.Soul

section SoulNormalBundle

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem exists_soul_normal_openDisk_partialDiffeomorph
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {S : Set M} (hconv : IsTotallyConvex g S) (hB : relBoundary I S = ∅) :
    let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
    let _ := embeddedSliceChartedSpace hS
    let a := normalBundlePrebundle g hEnorm hconv hB
    let _ := a.totalSpaceTopology
    let _ := a.toFiberBundle
    let _ := a.toVectorBundle
    ∃ Ψ : PartialDiffeomorph
        ((𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
          𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ))
        ((𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
          𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ))
        (TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ) (normalBundleFiber g S))
        (TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ) (normalBundleFiber g S)) ∞,
      Ψ.source = {z | g.inner z.proj.1 z.snd.1 z.snd.1 < 1} ∧ Ψ.target = univ ∧
      ∀ z, Ψ z = ⟨z.proj, (Real.sqrt (1 - g.inner z.proj.1 z.snd.1 z.snd.1))⁻¹ • z.snd⟩ := by
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let _ := embeddedSlice_isManifold hS
  let a := normalBundlePrebundle g hEnorm hconv hB
  let _ := a.totalSpaceTopology
  let _ := a.toFiberBundle
  let _ := a.toVectorBundle
  let _ := normalBundle_isContMDiff g hEnorm hconv hB
  have hQ : ContMDiff ((𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
        𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
        (normalBundleFiber g S) => g.inner z.proj.1 z.snd.1 z.snd.1) :=
    (tangentSquaredLength_contMDiff g).comp (normalBundleInclusion_contMDiff g hEnorm hconv hB)
  obtain ⟨Ψ, hs, ht, hΨ, -⟩ := DifferentialGeometry.VectorBundle.exists_openDisk_partialDiffeomorph
    (fun z : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
      (normalBundleFiber g S) => g.inner z.proj.1 z.snd.1 z.snd.1) hQ
    (fun z => gInner_self_nonneg g z.proj.1 z.snd.1)
    (fun c z => by
      change g.inner z.proj.1 (c • z.snd.1) (c • z.snd.1) = _
      rw [SmoothRiemannianMetric.metric_inner_smul_self])
  exact ⟨Ψ, hs, ht, hΨ⟩

end SoulNormalBundle
end DifferentialGeometry.Geometry.Comparison.Soul
