module

public import DifferentialGeometry.Geometry.Collapse.SublevelCore.PointOutwardNormalFlow
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalBundleRiemannian
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalFlowOpenCore
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreTransport

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology.VectorBundle

section Generic

variable {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {Vb : B → Type*} [TopologicalSpace (TotalSpace F Vb)]
  [∀ b, NormedAddCommGroup (Vb b)] [∀ b, InnerProductSpace ℝ (Vb b)]
  [FiberBundle F Vb] [VectorBundle ℝ F Vb]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

variable [IsContMDiffRiemannianBundle IB ∞ F Vb]

theorem continuous_discCoreRadius_of_isContMDiffRiemannianBundle
    (e : Diffeomorph (IB.prod 𝓘(ℝ, F)) IN (TotalSpace F Vb) N ∞) :
    Continuous (fun x : N => ‖(e.symm x).2‖) := by
  have h := (contMDiff_fiberRadiusSquared.comp e.symm.contMDiff).continuous.sqrt
  simpa only [Function.comp_def, fiberRadiusSquared, ← norm_eq_sqrt_real_inner] using h

end Generic

open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator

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

omit [I.Boundaryless] [IsManifold I ∞ M] [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)] in
theorem normalBundle_totalSpace_finrank (S : Set M) :
    Module.finrank ℝ ((Fin (maxSliceDim I S) → ℝ) ×
      (Fin (Module.finrank ℝ E - maxSliceDim I S) → ℝ)) = (Module.finrank ℝ E - 1) + 1 := by
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have h1 := maxSliceDim_le (I := I) S
  have h2 := Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  omega

theorem exists_point_outward_normalFlow_radius [NoncompactSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (hsec : ∀ x : M, metricRm04At (I := I) g x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M)) (p : M) :
    ∃ (S : Set M) (hconv : IsTotallyConvex g S) (hB : relBoundary I S = ∅),
      S.Nonempty ∧ IsCompact S ∧
      ∃ V : Cₛ^∞⟮I; E, TangentSpace I⟯, ∃ ϕ : Flow ℝ M, ∃ ℓ : ℝ, 0 < ℓ ∧ ∃ A₂ : ℝ, 0 < A₂ ∧
        (∀ q, g.inner q (V q) (V q) ≤ 4) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => ϕ z.1 z.2) ∧
        (∀ q, IsMIntegralCurve (fun t => ϕ t q) V) ∧
        (∀ q, A₂ ≤ dist p q → ∀ w ∈ inwardMinimizingDirections (I := I) g hEnorm p q,
          g.inner q (V q) w ≤ -(1 / 4)) ∧
        ∃ u : M → ℝ, Continuous u ∧ (∀ T, IsCompact {x | u x ≤ T}) ∧ (∀ x, 0 ≤ u x) ∧
          (∀ q ∈ S, u q = 0) ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u {x | 0 < u x} ∧
          (∀ x, ℓ < u x → mvfderiv (I := I) u x (V x) = 1) ∧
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
            (∀ z, e z = normalFlowMap (I := I) g hEnorm S ϕ ℓ z) ∧
            (∀ q : S, e ⟨q, 0⟩ = q.1) ∧ ∀ x, u x = ‖(e.symm x).2‖ := by
  obtain ⟨S, hconv, hB, hSne, hScomp, V, ϕ, ℓ, hℓ, A₂, hA₂, hVB, hϕ, hIntegral, hVdir, hdata⟩ :=
    exists_point_outward_normalFlow_data g hEnorm hsec p
  refine ⟨S, hconv, hB, hSne, hScomp, V, ϕ, ℓ, hℓ, A₂, hA₂, hVB, hϕ, hIntegral, hVdir, ?_⟩
  let hS := isEmbeddedSlice_of_relBoundary_eq_empty hEnorm hconv hB
  let _ := embeddedSliceChartedSpace hS
  let a := normalBundlePrebundle g hEnorm hconv hB
  let _ := a.totalSpaceTopology
  let _ := a.toFiberBundle
  let _ := a.toVectorBundle
  obtain ⟨e, he, hezero⟩ := hdata
  obtain ⟨hcont, hcpt, hsmooth, hdu⟩ :=
    normalFlow_radius_core_data g hEnorm hconv hB hScomp V ϕ hℓ.le hIntegral e he
  refine ⟨fun x => ‖(e.symm x).2‖, hcont, hcpt, fun x => norm_nonneg _, ?_, hsmooth, hdu, ?_⟩
  · intro q hq
    change ‖(e.symm (⟨q, hq⟩ : S).1).2‖ = 0
    rw [← hezero ⟨q, hq⟩, e.symm_apply_apply]
    exact norm_zero
  · exact ⟨e, he, hezero, fun x => rfl⟩

end DifferentialGeometry.Geometry.Collapse
