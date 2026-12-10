module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Compactness
public import DifferentialGeometry.Analysis.Calculus.Derivative.UniformLimit

public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits


open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

open Filter _root_.Topology Asymptotics

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

omit [Module.Finite ℝ E] [IsManifold I 2 M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem metric_limit_pde
    [Module.Finite ℝ E]
    {D : Nat → Analysis.TimeInterval.RealTimeInterval}
    (S : (k : Nat) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : ∀ k, IsSolutionOn (I := I) (S k) (D k))
    (β ψ : Real)
    (hreg : ∀ k, Set.Icc β ψ ⊆ (D k).regular)
    (gInf : Real → SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x)
    (hinner : ∀ u ∈ Set.Icc β ψ,
      Filter.Tendsto (fun k => ((S k).metric u).inner x v w)
        Filter.atTop (nhds ((gInf u).inner x v w)))
    (hRicConvergence : ∀ ε : Real, 0 < ε → ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k →
      ∀ u ∈ Set.Icc β ψ,
        |ricciTensor (I := I) ((S k).metric u) x v w
          - ricciTensor (I := I) (gInf u) x v w| < ε)
    {t : Real} (ht : t ∈ Set.Icc β ψ) :
    HasDerivWithinAt (fun s : Real => (gInf s).inner x v w)
      (-2 * ricciTensor (I := I) (gInf t) x v w) (Set.Icc β ψ) t := by
  have hkder : ∀ k : Nat, ∀ u ∈ Set.Icc β ψ,
      HasDerivWithinAt (fun s : Real => ((S k).metric s).inner x v w)
        (-2 * ricciTensor (I := I) ((S k).metric u) x v w)
        (Set.Icc β ψ) u := by
    intro k u hu
    have h0 := metric_derivWithin_eq_neg_two_ricci (I := I) (S k) (hS k)
      ⟨u, hreg k hu⟩ x v w
    have h0' : HasDerivWithinAt
        (fun s : Real => ((S k).metric s).inner x v w)
        ((-2 : Real) * (S k).ricciAt u x (vec2 v w)) (D k).carrier u := h0
    have hval : (S k).ricciAt u x (vec2 v w)
        = ricciTensor (I := I) ((S k).metric u) x v w :=
      metricRicciAt_apply_eq_ricciTensor (I := I) ((S k).metric u) x v w
    rw [hval] at h0'
    exact h0'.mono (fun r hr => (D k).regular_subset (hreg k hr))
  refine DifferentialGeometry.Geometry.Metric.Convergence.metric_limit_hasDerivWithinAt_neg_two_ricci (fun k s => (S k).metric s) β ψ gInf x v w
    ?_ hinner hRicConvergence ht
  exact ⟨0, fun k _ => hkder k⟩

omit [Module.Finite ℝ E] in
omit [IsManifold I 2 M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem metric_limit_pde_on
    [Module.Finite ℝ E]
    [NeZero (Module.finrank Real E)]
    {D : Nat → Analysis.TimeInterval.RealTimeInterval}
    (S : (k : Nat) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : ∀ k, IsSolutionOn (I := I) (S k) (D k))
    (β ψ : Real)
    (hreg : ∀ k, Set.Icc β ψ ⊆ (D k).regular)
    (gInf : Real → SmoothRiemannianMetric I M)
    (gRef : SmoothRiemannianMetric I M) (K : Set M)
    (hconv : ∀ p : Nat, ∀ ε : Real, 0 < ε → ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k →
      ∀ u ∈ Set.Icc β ψ, ∀ a : Nat, a ≤ p → ∀ z ∈ K,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a ((S k).metric u) (gInf u) gRef z < ε)
    (x : M) (hx : x ∈ K) (v w : TangentSpace I x)
    (hRicConvergence : ∀ ε : Real, 0 < ε → ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k →
      ∀ u ∈ Set.Icc β ψ,
        |ricciTensor (I := I) ((S k).metric u) x v w
          - ricciTensor (I := I) (gInf u) x v w| < ε)
    {t : Real} (ht : t ∈ Set.Icc β ψ) :
    HasDerivWithinAt (fun s : Real => (gInf s).inner x v w)
      (-2 * ricciTensor (I := I) (gInf t) x v w) (Set.Icc β ψ) t := by
  let _ := (inferInstance : (NeZero (Module.finrank ℝ E)))
  refine metric_limit_pde S hS β ψ hreg gInf x v w ?_ hRicConvergence ht
  intro u hu
  refine DifferentialGeometry.Geometry.Metric.Convergence.metricInner_tendsto (fun k => (S k).metric u) (gInf u) gRef x
    ?_ v w
  intro ε hε
  obtain ⟨k0, hk0⟩ := hconv 0 ε hε
  exact ⟨k0, fun k hk => hk0 k hk u hu 0 le_rfl x hx⟩


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
