module

public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem barrier_hasDerivWithinAt
    (s : Set ℝ) (n c0 t : ℝ)
    (hn : n ≠ 0)
    (hden : 1 - (2 / n) * c0 * t ≠ 0) :
    HasDerivWithinAt
      (fun y : ℝ => c0 / (1 - (2 / n) * c0 * y))
      ((2 / n) * (c0 / (1 - (2 / n) * c0 * t)) ^ 2) s t := by
  have hden' : 1 - ((2 / n) * c0) * t ≠ 0 := by
    simpa [mul_assoc] using hden
  have hnum : HasDerivAt (fun _ : ℝ => c0) 0 t := hasDerivAt_const t c0
  have hlin :
      HasDerivAt (fun y : ℝ => ((2 / n) * c0) * y) ((2 / n) * c0) t :=
    hasDerivAt_const_mul ((2 / n) * c0)
  have hdenDeriv :
      HasDerivAt
        (fun y : ℝ => 1 - ((2 / n) * c0) * y)
        (-((2 / n) * c0)) t := by
    simpa using hlin.const_sub 1
  have hquot :
      HasDerivAt
        (fun y : ℝ => c0 / (1 - ((2 / n) * c0) * y))
        ((0 * (1 - ((2 / n) * c0) * t) -
          c0 * (-((2 / n) * c0))) /
          (1 - ((2 / n) * c0) * t) ^ 2) t :=
    hnum.div hdenDeriv hden'
  have hwithin := hquot.hasDerivWithinAt (s := s)
  change HasDerivWithinAt
    (fun y : ℝ => c0 / (1 - ((2 / n) * c0) * y))
    ((2 / n) * (c0 / (1 - ((2 / n) * c0) * t)) ^ 2) s t
  have hderiv :
      ((0 * (1 - ((2 / n) * c0) * t) - c0 * (-((2 / n) * c0))) /
          (1 - ((2 / n) * c0) * t) ^ 2) =
        (2 / n) * (c0 / (1 - ((2 / n) * c0) * t)) ^ 2 := by
    field_simp [hden, hden', hn]
    ring_nf
  rw [← hderiv]
  exact hwithin

private theorem barrier_derivWithin
    {T n c0 t : ℝ}
    (huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 T) t)
    (hn : n ≠ 0)
    (hden : 1 - (2 / n) * c0 * t ≠ 0) :
    derivWithin (fun y : ℝ => c0 / (1 - (2 / n) * c0 * y)) (Set.Icc 0 T) t =
      (2 / n) * (c0 / (1 - (2 / n) * c0 * t)) ^ 2 :=
  (barrier_hasDerivWithinAt (s := Set.Icc 0 T) n c0 t hn hden).derivWithin huniq

theorem scalarLowerBarrier_le_of_parabolic_supersolution
    [I.Boundaryless] [CompactSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (T n c0 : ℝ) (hT : 0 < T)
    (hn : n ≠ 0)
    (X : ℝ → (x : M) → TangentSpace I x)
    (u : ℝ → M → ℝ) (K : NNReal)
    (hden : ∀ t : ℝ, t ∈ Set.Icc 0 T →
      0 < 1 - (2 / n) * c0 * t)
    (hw_cont : ContinuousOn
      (fun p : ℝ × M =>
        Real.exp (-(K : ℝ) * p.1) *
          (u p.1 p.2 - c0 / (1 - (2 / n) * c0 * p.1)))
      (spacetimeSlab (M := M) T))
    (hw_mdiff : ∀ t : ℝ, t ∈ Set.Icc 0 T →
      ∀ x : M, MDifferentiableAt I 𝓘(ℝ, ℝ)
        (fun y : M =>
          Real.exp (-(K : ℝ) * t) *
            (u t y - c0 / (1 - (2 / n) * c0 * t))) x)
    (hw_grad : ∀ t : ℝ, t ∈ Set.Icc 0 T →
      ∀ x : M, MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t)
          (fun z : M =>
            Real.exp (-(K : ℝ) * t) *
              (u t z - c0 / (1 - (2 / n) * c0 * t))) y) x)
    (hu_time : ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M,
      DifferentiableWithinAt ℝ (fun s : ℝ => u s x) (Set.Icc 0 T) t)
    (hu_space : ∀ t : ℝ, t ∈ Set.Icc 0 T →
      ∀ y : M, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y)
    (hv_space : ∀ t : ℝ, t ∈ Set.Icc 0 T →
      ∀ y : M, MDifferentiableAt I 𝓘(ℝ, ℝ)
        (fun z : M => u t z - c0 / (1 - (2 / n) * c0 * t)) y)
    (hv_grad : ∀ t : ℝ, t ∈ Set.Icc 0 T →
      ∀ x : M, MDiffAt (T% fun y : M =>
        gradientFun (I := I) (G.metric t)
          (fun z : M => u t z - c0 / (1 - (2 / n) * c0 * t)) y) x)
    (hsup : ∀ t : ℝ, t ∈ Set.Icc 0 T → 0 < t → ∀ x : M,
      (2 / n) * (u t x) ^ 2 ≤
        parabolicOperatorWithDrift (I := I) G T X u t x)
    (hinit : ∀ x : M, c0 ≤ u 0 x)
    (hF_lip : ∀ t : ℝ, t ∈ Set.Icc 0 T →
      LipschitzOnWith K (fun a : ℝ => (2 / n) * a ^ 2)
        (scalarWeakMaximumPrincipleValueSet (M := M) T u
          (fun t : ℝ => c0 / (1 - (2 / n) * c0 * t)))) :
    ∀ t : ℝ, t ∈ Set.Icc 0 T → ∀ x : M,
      c0 / (1 - (2 / n) * c0 * t) ≤ u t x := by
  refine
    scalar_weak_maximum_principle_supersolutions_of_lipschitz_on_value_set_of_regular_positive_time
      (I := I) G T (le_of_lt hT) X u
      (fun t : ℝ => c0 / (1 - (2 / n) * c0 * t))
      (fun a _t => (2 / n) * a ^ 2) K hw_cont
      (fun t ht htpos => hw_mdiff t ht)
      (fun t ht htpos => hw_grad t ht)
      (fun t ht htpos x => hu_time t ht x)
      (fun t ht htpos =>
        (barrier_hasDerivWithinAt (s := Set.Icc 0 T) n c0 t hn
          (ne_of_gt (hden t ht))).differentiableWithinAt)
      (fun t ht htpos y => hu_space t ht y)
      (fun t ht htpos y => hv_space t ht y)
      (fun t ht htpos x => hv_grad t ht x)
      hsup
      (fun t ht htpos =>
        barrier_derivWithin (T := T) (n := n) (c0 := c0) (t := t)
          (uniqueDiffOn_Icc hT t ht) hn (ne_of_gt (hden t ht)))
      (fun x => by simpa using hinit x) hF_lip

end DifferentialGeometry.Analysis.Parabolic
