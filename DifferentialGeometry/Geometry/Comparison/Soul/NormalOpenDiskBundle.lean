module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Dynamics.Flow
public import DifferentialGeometry.Geometry.Bundle.TotalSpaceSmul
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalBundleCompactness
public import DifferentialGeometry.Geometry.Bundle.TotalSpaceOpenDisk
public import DifferentialGeometry.Topology.VectorBundle.SphereBundleEnds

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
    (fun z => DifferentialGeometry.metric_inner_self_nonneg g z.proj.1 z.snd.1)
    (fun c z => by
      change g.inner z.proj.1 (c • z.snd.1) (c • z.snd.1) = _
      rw [SmoothRiemannianMetric.metric_inner_smul_self])
  exact ⟨Ψ, hs, ht, hΨ⟩

end SoulNormalBundle
end DifferentialGeometry.Geometry.Comparison.Soul

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry.Comparison.Soul

section Radial

variable {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {V : B → Type*} [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

theorem connectedSpace_outside_iff {Q : TotalSpace F V → ℝ}
    (hQ : ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞ Q)
    (hQsmul : ∀ (c : ℝ) (z : TotalSpace F V), Q ⟨z.proj, c • z.snd⟩ = c ^ 2 * Q z)
    {R : ℝ} (hR : 0 < R) :
    ConnectedSpace {z : TotalSpace F V // R ^ 2 < Q z} ↔
      ConnectedSpace {z : TotalSpace F V // Q z = 1} := by
  obtain ⟨Θ, -, -⟩ := DifferentialGeometry.Topology.VectorBundle.exists_homeomorph_outside_disc Q hQ hQsmul hR
  have : ConnectedSpace (Ioi R) := Subtype.connectedSpace isConnected_Ioi
  have : Nonempty (Ioi R) := ⟨⟨R + 1, by simp⟩⟩
  constructor
  · intro h
    have : ConnectedSpace ({z : TotalSpace F V // Q z = 1} × Ioi R) :=
      Θ.surjective.connectedSpace Θ.continuous
    exact (Prod.fst_surjective (α := {z : TotalSpace F V // Q z = 1}) (β := Ioi R)).connectedSpace
      continuous_fst
  · intro h
    exact Θ.symm.surjective.connectedSpace Θ.symm.continuous

end Radial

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

theorem exists_soul_normal_radialProduct_homeomorph
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {S : Set M} (hconv : IsTotallyConvex g S) (hB : relBoundary I S = ∅) {R : ℝ} (hR : 0 < R) :
    let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
    let _ := embeddedSliceChartedSpace hS
    let a := normalBundlePrebundle g hEnorm hconv hB
    let _ := a.totalSpaceTopology
    let _ := a.toFiberBundle
    let _ := a.toVectorBundle
    ∃ Θ : {z : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
          (normalBundleFiber g S) // R ^ 2 < g.inner z.proj.1 z.snd.1 z.snd.1} ≃ₜ
        {z : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
          (normalBundleFiber g S) // g.inner z.proj.1 z.snd.1 z.snd.1 = 1} × Ioi R,
      ∀ u t, ((Θ.symm (u, t)) : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
          (normalBundleFiber g S)) = ⟨u.1.proj, (t : ℝ) • u.1.snd⟩ := by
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
  obtain ⟨Θ, -, hΘ⟩ := DifferentialGeometry.Topology.VectorBundle.exists_homeomorph_outside_disc
    (fun z : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
      (normalBundleFiber g S) => g.inner z.proj.1 z.snd.1 z.snd.1) hQ
    (fun c z => by
      change g.inner z.proj.1 (c • z.snd.1) (c • z.snd.1) = _
      rw [SmoothRiemannianMetric.metric_inner_smul_self]) hR
  exact ⟨Θ, hΘ⟩

end SoulNormalBundle

end DifferentialGeometry.Geometry.Comparison.Soul

end

end
