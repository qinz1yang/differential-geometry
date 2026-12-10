module

public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimFibreGraphApplications
public import DifferentialGeometry.Geometry.Metric.Splitting.CompactCylinder
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import DifferentialGeometry.Topology.LevelSet.Graph

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Metric Bundle WithLp
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]
  [CompleteSpace N] {r : ℕ∞} {W : Type*} [MetricSpace W]

theorem compactSpace_connectedSpace_zeroLevel_of_splitting [CompactSpace W]
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : N) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) {ℓ : ℝ} (hℓ : 0 < ℓ) (V : ∀ x : N, TangentSpace I x)
    (hVdir : ∀ x, G.finiteMinimizingDirectionsTo
      {Φ.symm (toLp 2 ((Φ x).fst + ℓ, (Φ x).snd))} x = {V x})
    {X : Type*} [TopologicalSpace X] [T2Space X] (J : N → X) {b c : ℝ} (hc : 0 < c)
    (hcb : c ≤ b) (hJ : ContinuousOn J {x | |(Φ x).fst| ≤ b})
    (hJinj : InjOn J {x | |(Φ x).fst| ≤ b}) {η : X → ℝ} (hη : Continuous η)
    (hfd : ∀ x, |(Φ x).fst| ≤ b → MDifferentiableAt I 𝓘(ℝ, ℝ) (η ∘ J) x)
    (hpos : ∀ x, |(Φ x).fst| ≤ b → 0 < mvfderiv I (η ∘ J) x (V x))
    (hval : ∀ x, |(Φ x).fst| ≤ b → |η (J x) - (Φ x).fst| < c)
    {S : Set X} (hS : ∀ x, |(Φ x).fst| < b → η (J x) = 0 → J x ∈ S)
    (hencl : ∀ y ∈ S, η y = 0 → ∃ x, |(Φ x).fst| ≤ b ∧ J x = y) :
    CompactSpace {y // y ∈ S ∧ η y = 0} ∧
      (ConnectedSpace {x : N // (Φ x).fst = 0} → ConnectedSpace {y // y ∈ S ∧ η y = 0}) := by
  obtain ⟨h⟩ := DifferentialGeometry.Geometry.nonempty_homeomorph_zeroLevel_of_splitting G hr hnorm Φ hℓ V hVdir J hc hcb hJ
    hJinj hη hfd hpos hval hS hencl
  have : CompactSpace {x : N // (Φ x).fst = 0} :=
    isCompact_iff_compactSpace.mp (DifferentialGeometry.Geometry.isCompact_splitting_zeroSlice Φ)
  exact ⟨h.symm.compactSpace, h.connectedSpace_iff.mpr⟩

end DifferentialGeometry.Geometry.Collapse
