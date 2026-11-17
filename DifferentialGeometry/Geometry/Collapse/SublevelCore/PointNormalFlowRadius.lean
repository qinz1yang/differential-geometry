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

end DifferentialGeometry.Geometry.Collapse
