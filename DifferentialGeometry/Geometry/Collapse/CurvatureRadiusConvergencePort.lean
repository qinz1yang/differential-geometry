module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u v w

theorem tendsto_curvatureRadius_of_uniform_sectional_pinching
    {ι α : Type*} {l : Filter ι} {s : Set α} {κ : ℝ} (hκ : 0 < κ)
    {E : ι → Type u} [∀ t, NormedAddCommGroup (E t)] [∀ t, NormedSpace ℝ (E t)]
    [∀ t, FiniteDimensional ℝ (E t)] {H : ι → Type v} [∀ t, TopologicalSpace (H t)]
    (I : ∀ t, ModelWithCorners ℝ (E t) (H t)) [∀ t, (I t).Boundaryless]
    {M : ι → Type w} [∀ t, TopologicalSpace (M t)] [∀ t, ChartedSpace (H t) (M t)]
    [∀ t, IsManifold (I t) ∞ (M t)] [∀ t, T2Space (M t)]
    (g : ∀ t, SmoothRiemannianMetric (I t) (M t)) (p : ∀ t, α → M t)
    (hpinch : ∀ δ > 0, δ < κ → ∀ᶠ t in l, ∀ x ∈ s,
      (∀ q ∈ riemannianBallOf (g t) (p t x) (1 / Real.sqrt κ),
        SectionalBoundedBelowAt (g t) q (-(κ + δ))) ∧
      ∃ v w : TangentSpace (I t) (p t x), LinearIndependent ℝ ![v, w] ∧
        sectionalCurvature (g t) (p t x) v w ≤ -(κ - δ)) :
    Tendsto (fun z : ι × α => curvatureRadius (g z.1) (p z.1 z.2))
      (l ×ˢ 𝓟 s) (𝓝 (ENNReal.ofReal (1 / Real.sqrt κ))) := by
  have hclose : ∀ ε > 0, ∀ᶠ t in l, ∀ x ∈ s,
      curvatureRadius (g t) (p t x) ≠ ⊤ ∧
        |(curvatureRadius (g t) (p t x)).toReal - 1 / Real.sqrt κ| < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδκ, hδclose⟩ :=
      exists_sectional_tolerance_curvatureRadius_close hκ hε
    filter_upwards [hpinch δ hδ hδκ] with t ht
    intro x hx
    exact hδclose (E t) (H t) (I t) (M t) (g t) (p t x) (ht x hx).1 (ht x hx).2
  have hreal : TendstoUniformlyOn (fun t x => (curvatureRadius (g t) (p t x)).toReal)
      (fun _ => 1 / Real.sqrt κ) l s := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hclose ε hε] with t ht
    intro x hx
    rw [Real.dist_eq, abs_sub_comm]
    exact (ht x hx).2
  have hlim : Tendsto (fun z : ι × α => (curvatureRadius (g z.1) (p z.1 z.2)).toReal)
      (l ×ˢ 𝓟 s) (𝓝 (1 / Real.sqrt κ)) := tendsto_prod_principal_iff.mpr hreal
  have hofReal : Tendsto
      (fun z : ι × α => ENNReal.ofReal (curvatureRadius (g z.1) (p z.1 z.2)).toReal)
      (l ×ˢ 𝓟 s) (𝓝 (ENNReal.ofReal (1 / Real.sqrt κ))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  apply hofReal.congr'
  change ∀ᶠ z : ι × α in l ×ˢ 𝓟 s,
    ENNReal.ofReal (curvatureRadius (g z.1) (p z.1 z.2)).toReal =
      curvatureRadius (g z.1) (p z.1 z.2)
  rw [eventually_prod_principal_iff]
  filter_upwards [hclose 1 zero_lt_one] with t ht
  intro x hx
  exact ENNReal.ofReal_toReal (ht x hx).1

end DifferentialGeometry.Geometry.Collapse
