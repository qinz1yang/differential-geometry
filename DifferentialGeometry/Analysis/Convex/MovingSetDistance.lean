module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Topology.MetricSpace.SetDistanceContinuity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Convex

open Filter Set Metric
open scoped _root_.Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem continuousWithinAt_infDist_of_seqClosedGraph_of_approx
    [FiniteDimensional ℝ F]
    {a b : ℝ} (C : ℝ → Set F)
    (hCne : ∀ τ : ℝ, τ ∈ Set.Icc a b → (C τ).Nonempty)
    (hgraph : ∀ τ₀ : ℝ, τ₀ ∈ Set.Icc a b → ∀ q : F, ∀ (τn : ℕ → ℝ) (qn : ℕ → F),
      Tendsto τn atTop (𝓝 τ₀) → Tendsto qn atTop (𝓝 q) →
        (∀ᶠ n in atTop, τn n ∈ Set.Icc a b ∧ qn n ∈ C (τn n)) → q ∈ C τ₀)
    (happrox : ∀ τ₀ : ℝ, τ₀ ∈ Set.Icc a b → ∀ q : F, q ∈ C τ₀ → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, τ ∈ Set.Icc a b → |τ - τ₀| < δ →
        ∃ q' : F, q' ∈ C τ ∧ dist q' q < ε)
    (x₀ : ℝ × F) (hx₀ : x₀ ∈ Set.Icc a b ×ˢ (Set.univ : Set F)) :
    ContinuousWithinAt (fun q : ℝ × F => Metric.infDist q.2 (C q.1))
      (Set.Icc a b ×ˢ (Set.univ : Set F)) x₀ := by
  exact DifferentialGeometry.Topology.continuousWithinAt_infDist_of_closedGraph_of_innerApproximation
    C hCne hgraph happrox x₀ hx₀

theorem continuousOn_infDist_of_seqClosedGraph_of_approx
    [FiniteDimensional ℝ F]
    {a b : ℝ} (C : ℝ → Set F)
    (hCne : ∀ τ : ℝ, τ ∈ Set.Icc a b → (C τ).Nonempty)
    (hgraph : ∀ τ₀ : ℝ, τ₀ ∈ Set.Icc a b → ∀ q : F, ∀ (τn : ℕ → ℝ) (qn : ℕ → F),
      Tendsto τn atTop (𝓝 τ₀) → Tendsto qn atTop (𝓝 q) →
        (∀ᶠ n in atTop, τn n ∈ Set.Icc a b ∧ qn n ∈ C (τn n)) → q ∈ C τ₀)
    (happrox : ∀ τ₀ : ℝ, τ₀ ∈ Set.Icc a b → ∀ q : F, q ∈ C τ₀ → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, τ ∈ Set.Icc a b → |τ - τ₀| < δ →
        ∃ q' : F, q' ∈ C τ ∧ dist q' q < ε) :
    ContinuousOn (fun q : ℝ × F => Metric.infDist q.2 (C q.1))
      (Set.Icc a b ×ˢ (Set.univ : Set F)) := by
  intro x₀ hx₀
  exact continuousWithinAt_infDist_of_seqClosedGraph_of_approx (C := C)
    hCne hgraph happrox x₀ hx₀

end DifferentialGeometry.Analysis.Convex

end
