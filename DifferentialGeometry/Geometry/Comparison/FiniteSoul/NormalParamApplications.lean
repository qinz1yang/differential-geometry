module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.NormalParam
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SoulCarrierBaseApplications
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Topology.Algebra.ProperAction.Basic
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

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Function Metric
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Geometry.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem exists_normalParametrization_circle
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (hSc : IsCompact S) (hconn : IsConnected S)
    (hS : IsEmbeddedSliceOfOrder I (r : ℕ∞ω) 1 S) (htg : IsTotallyGeodesicFinite g S) :
    ∃ b : AddCircle (1 : ℝ) → M, ContMDiff 𝓘(ℝ, ℝ) I ((r - 1 : ℕ∞) : ℕ∞ω) b ∧ Injective b ∧
      range b = S ∧ ∃ (K : ℕ)
        (Phat : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K))
        (ι : AddCircle (1 : ℝ) × EuclideanSpace ℝ (Fin K) → TangentBundle I M),
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K)) ∞ Phat ∧
        (∀ s, Phat s ∘L Phat s = Phat s) ∧ (∀ s, (Phat s).adjoint = Phat s) ∧
        (∀ s, Module.finrank ℝ (LinearMap.range (Phat s : EuclideanSpace ℝ (Fin K) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin K))) = Module.finrank ℝ E - 1) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin K))) I.tangent
          ((r - 1 : ℕ∞) : ℕ∞ω) ι ∧
        (∀ s w, (ι (s, w)).proj = b s) ∧
        (∀ s w, Phat s w = w → ι (s, w) ∈ normalSetFinite g S ∧
          g.inner (ι (s, w)).proj (ι (s, w)).snd (ι (s, w)).snd = ‖w‖ ^ 2) ∧
        (∀ v ∈ normalSetFinite g S, ∃ s w, Phat s w = w ∧ ι (s, w) = v) := by
  obtain ⟨b, hb, hbinj, hbS, R, hRb, hR⟩ := soulBase_of_slice_dim_one g hr hnorm hSc hconn hS htg
  obtain ⟨K, Phat, ι, h1, h2, h3, h4, h5, h6, -, -, h9, h10⟩ :=
    exists_normalParametrization (EB := ℝ) g hr hS b hb hbS ⟨R, hRb, hR⟩
  exact ⟨b, hb, hbinj, hbS, K, Phat, ι, h1, h2, h3, h4, h5, h6, h9, h10⟩

end DifferentialGeometry.Geometry.FiniteSoul
