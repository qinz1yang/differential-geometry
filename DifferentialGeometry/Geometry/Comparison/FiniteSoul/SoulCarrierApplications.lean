module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SoulCarrierEuler
public import DifferentialGeometry.Topology.Manifold.TransportedCarrier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.FiniteSoul

open DifferentialGeometry.Topology (TransportedCarrier)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem finiteSoul_transportedCarrier_lift_eq_zero_of_norm_le
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {B : Type*} [TopologicalSpace B] [ChartedSpace EB B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ s, NormedAddCommGroup (V s)]
    [∀ s, InnerProductSpace ℝ (V s)] [FiberBundle F V] {δ : ℝ} {prof : ℝ → ℝ} (hprof0 : ∀ τ ≤ δ, prof τ = 0)
    (z : TotalSpace F V) (hz : ‖z.snd‖ ≤ δ) :
    carrierRadialField 𝓘(ℝ, EB) prof z = 0 := by
  have hq : Real.sqrt (inner ℝ z.snd z.snd) = ‖z.snd‖ := by
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  change carrierRadialCoeff prof (inner ℝ z.snd z.snd) • _ = _
  rw [carrierRadialCoeff, hq, hprof0 _ hz, zero_div, zero_smul]

end DifferentialGeometry.Geometry.FiniteSoul
