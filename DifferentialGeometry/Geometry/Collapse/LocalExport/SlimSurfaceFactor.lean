module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimProductModel
public import DifferentialGeometry.Topology.Manifold.Orientation
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Metric WithLp Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

attribute [local instance] SlimProductModel.instMetricN SlimProductModel.instChartedN
  SlimProductModel.instManifoldN SlimProductModel.instProperN SlimProductModel.instConnectedN
  SlimProductModel.instBundleN SlimProductModel.instRiemannianN SlimProductModel.instMetricW
  SlimProductModel.instCompactW

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]

structure SlimSurfaceFactor {g : SmoothRiemannianMetric 𝓘(ℝ, E3) M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {Δ σ : ℝ}
    {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
    {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β}
    {c : SlimChart g hEnorm Δ σ α} {K : ℕ} (P : SlimProductModel c K) where
  S : Type
  [instMetricS : MetricSpace S]
  [instChartedS : ChartedSpace E2 S]
  [instManifoldS : IsManifold (𝓡 2) ∞ S]
  [instBundleS : RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x)]
  [instRiemannianS : IsRiemannianManifold (𝓡 2) S]
  ψ : S ≃ᵢ P.W
  κ : ContMDiffRiemannianMetric (𝓡 2) ((K - 1 : ℕ) : ℕ∞ω) E2 (TangentSpace (𝓡 2) : S → Type _)
  enorm : ∀ (x : S) (w : TangentSpace (𝓡 2) x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (κ.inner x w w))
  sectional_nonneg : ∀ (x : S) (v w : TangentSpace (𝓡 2) x), 0 ≤ κ.sectionalCurvature x v w
  orientation : ManifoldOrientation (𝓡 2) S 2
  product_contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) K
    (fun q : ℝ × S => P.e.symm (toLp 2 (q.1, ψ q.2)))
  product_symm_contMDiff : ContMDiff 𝓘(ℝ, E3) (𝓘(ℝ, ℝ).prod (𝓡 2)) K
    (fun x : P.N => ((P.e x).fst, ψ.symm (P.e x).snd))
  product_metric : ∀ (q : ℝ × S) (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) q),
    P.G.inner (P.e.symm (toLp 2 (q.1, ψ q.2)))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3)
        (fun q : ℝ × S => P.e.symm (toLp 2 (q.1, ψ q.2))) q v)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3)
        (fun q : ℝ × S => P.e.symm (toLp 2 (q.1, ψ q.2))) q w) =
    inner ℝ v.1 w.1 + κ.inner q.2 v.2 w.2

attribute [local instance] SlimSurfaceFactor.instMetricS SlimSurfaceFactor.instChartedS
  SlimSurfaceFactor.instManifoldS SlimSurfaceFactor.instBundleS SlimSurfaceFactor.instRiemannianS

namespace SlimSurfaceFactor

variable {g : SmoothRiemannianMetric 𝓘(ℝ, E3) M}
  {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {Δ σ : ℝ}
  {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
  {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β}
  {c : SlimChart g hEnorm Δ σ α} {K : ℕ} {P : SlimProductModel c K}

theorem compactSpace (Q : SlimSurfaceFactor P) : CompactSpace Q.S :=
  Q.ψ.symm.toHomeomorph.compactSpace

theorem connectedSpace (Q : SlimSurfaceFactor P) : ConnectedSpace Q.S := by
  have hsurj : Function.Surjective (fun x : P.N => Q.ψ.symm (P.e x).snd) := by
    intro s
    refine ⟨P.e.symm (toLp 2 (0, Q.ψ s)), ?_⟩
    simp only [IsometryEquiv.apply_symm_apply]
    exact Q.ψ.symm_apply_apply s
  exact hsurj.connectedSpace
    (Q.ψ.symm.continuous.comp (continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 ℝ P.W).comp
      P.e.continuous)))

end SlimSurfaceFactor

end DifferentialGeometry.Geometry.Collapse
