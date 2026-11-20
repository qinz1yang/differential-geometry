module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.Riemannian
public import DifferentialGeometry.Geometry.Comparison.Soul.Defs
public import DifferentialGeometry.Geometry.Curvature.Nonnegative
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalFlowOpenCore

@[expose] public section

set_option autoImplicit false

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Topology

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

namespace DifferentialGeometry.Geometry

def cheegerGromollSoulTheorem {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric I M) : Prop :=
  ConnectedSpace M → NoncompactSpace M → BoundarylessManifold I M →
    RiemannianMetricComplete g → hasNonnegativeSectionalCurvature g →
    ∃ (S : Set M) (d : ℕ) (c : ChartedSpace (EuclideanSpace ℝ (Fin d)) S),
      letI := c
      let IS := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      ∃ (m : IsManifold IS ∞ S),
        letI := m
        ∃ (gS : SmoothRiemannianMetric IS S),
          Nonempty (Soul gS g (Subtype.val : S → M)) ∧
          (let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - d))
           let ν : S → Type _ := fun x ↦ Submanifold.normalSpaceAt IS g (Subtype.val : S → M) x
           ∃ (t : TopologicalSpace (TotalSpace F ν)),
             letI := t
             ∃ (b : FiberBundle F ν),
               letI := b
               ∃ (v : VectorBundle ℝ F ν),
                 letI := v
                 ContMDiffVectorBundle ∞ F ν IS ∧
                   IsSmoothEmbedding (IS.prod 𝓘(ℝ, F)) I.tangent ∞
                     (fun z : TotalSpace F ν ↦
                       (⟨(z.proj : M), z.snd.val⟩ : TangentBundle I M)) ∧
                   ∃ Phi : TotalSpace F ν ≃ₘ⟮IS.prod 𝓘(ℝ, F), I⟯ M,
                     ∀ x : S, Phi (Bundle.zeroSection F ν x) = (x : M))


section SoulNormalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem exists_outward_field_and_proper_function [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ S : Set M, IsCompact S ∧ ∃ V : Cₛ^∞⟮I; E, TangentSpace I⟯, ∃ ℓ : ℝ, 0 < ℓ ∧
      ∃ u : M → ℝ, Continuous u ∧ (∀ T, IsCompact {x | u x ≤ T}) ∧ (∀ q ∈ S, u q = 0) ∧
        ∀ T₀, ℓ < T₀ → ∃ Wu : Set M, IsOpen Wu ∧ {x | T₀ ≤ u x} ⊆ Wu ∧
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u Wu ∧
          ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) Wu ∧
          ∀ x, T₀ ≤ u x → 0 < mvfderiv (I := I) u x (V x) := by
  obtain ⟨S, -, -, -, hScomp, V, -, ℓ, hℓ, -, -, -, -, -, -, u, hu, hucpt, -, hzero, hsmooth,
    hdu, -⟩ := exists_point_outward_normalFlow_radius g hEnorm hsec p
  refine ⟨S, hScomp, V, ℓ, hℓ, u, hu, hucpt, hzero, fun T₀ hT₀ => ?_⟩
  refine ⟨{x | 0 < u x}, isOpen_lt continuous_const hu, fun x hx => ?_, hsmooth,
    V.contMDiff.contMDiffOn, fun x hx => ?_⟩
  · exact lt_of_lt_of_le (lt_trans hℓ hT₀) hx
  · rw [hdu x (lt_of_lt_of_le hT₀ hx)]
    exact one_pos

end SoulNormalFlow

section SoulNormalFlowDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M] [NoncompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

theorem exists_soul_normal_diffeomorph_outward_rays
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ (S : Set M) (hconv : DifferentialGeometry.Geometry.Topology.IsTotallyConvex g S) (hB : relBoundary I S = ∅),
      S.Nonempty ∧ IsCompact S ∧
      ∃ V : Cₛ^∞⟮I; E, TangentSpace I⟯, ∃ ϕ : Flow ℝ M, ∃ ℓ : ℝ, 0 < ℓ ∧ ∃ A₂ : ℝ, 0 < A₂ ∧
        (∀ q, IsMIntegralCurve (fun t => ϕ t q) V) ∧
        (∀ q, A₂ ≤ dist p q → ∀ w ∈ DifferentialGeometry.Geometry.Collapse.inwardMinimizingDirections (I := I) g hEnorm p q,
          g.inner q (V q) w ≤ -(1 / 4)) ∧
        let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
        let _ := embeddedSliceChartedSpace hS
        let a := normalBundlePrebundle g hEnorm hconv hB
        let _ := a.totalSpaceTopology
        let _ := a.toFiberBundle
        let _ := a.toVectorBundle
        ∃ e : TotalSpace (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)
            (normalBundleFiber g S) ≃ₘ⟮
              (𝓘(ℝ, Fin (maxSliceDim I S) → ℝ)).prod
                𝓘(ℝ, Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ), I⟯ M,
          (∀ q : S, e ⟨q, 0⟩ = q.1) ∧
          ∀ (q : S) (v : normalBundleFiber (I := I) g S q), g.inner q.1 v.1 v.1 = 1 →
            ∀ t : ℝ, ℓ < t → e ⟨q, t • v⟩ = ϕ (t - ℓ) (e ⟨q, ℓ • v⟩) := by
  let ⟨S, hconv, hB, hSne, hScomp, V, ϕ, ℓ, hℓ, A₂, hA₂, _, _, hIntegral, hpoint, e, he,
    hezero⟩ := exists_point_outward_normalFlow_diffeomorph (I := I) g hEnorm hsec p
  refine ⟨S, hconv, hB, hSne, hScomp, V, ϕ, ℓ, hℓ, A₂, hA₂, hIntegral, hpoint, e, hezero, ?_⟩
  intro q v hv t ht
  rw [he, he]
  exact normalFlowMap_ray (I := I) g hEnorm S ϕ hℓ.le ht q v hv

end SoulNormalFlowDiffeomorph

end DifferentialGeometry.Geometry
