module

public import Mathlib.Topology.Instances.Real.Lemmas
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

public section

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.RicciFlow

open _root_.Bundle _root_.Manifold Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem solution_metric_eq_of_eqOn_Ioo
    {D₁ D₂ : Analysis.TimeInterval.RealTimeInterval}
    (S₁ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (S₂ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS₁ : IsSolutionOn S₁ D₁) (hS₂ : IsSolutionOn S₂ D₂)
    {a b : ℝ} (hab : a < b)
    (hslab₁ : Set.Icc a b ⊆ D₁.carrier)
    (hslab₂ : Set.Icc a b ⊆ D₂.carrier)
    (heq : ∀ t ∈ Set.Ioo a b, S₁.metric t = S₂.metric t) :
    S₁.metric b = S₂.metric b := by
  have hin : (S₁.metric b).inner = (S₂.metric b).inner := by
    funext x
    ext v w
    have hnear₁ : D₁.carrier ∈ 𝓝[<] b :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hab) (Ioo_subset_Icc_self.trans hslab₁)
    have hnear₂ : D₂.carrier ∈ 𝓝[<] b :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hab) (Ioo_subset_Icc_self.trans hslab₂)
    have h₁ := ((hS₁.smoothMetric.coeff_cont x v w) b
      (hslab₁ ⟨hab.le, le_rfl⟩)).mono_of_mem_nhdsWithin hnear₁
    have h₂ := ((hS₂.smoothMetric.coeff_cont x v w) b
      (hslab₂ ⟨hab.le, le_rfl⟩)).mono_of_mem_nhdsWithin hnear₂
    have hev : (fun t => (S₁.metric t).inner x v w) =ᶠ[𝓝[Set.Iio b] b]
        (fun t => (S₂.metric t).inner x v w) := by
      filter_upwards [Ioo_mem_nhdsLT hab] with t ht
      rw [heq t ht]
    have h₁' : Tendsto (fun t => (S₂.metric t).inner x v w)
        (𝓝[Set.Iio b] b) (𝓝 ((S₁.metric b).inner x v w)) := h₁.congr' hev
    exact tendsto_nhds_unique h₁' h₂
  generalize S₁.metric b = g₁ at hin ⊢
  generalize S₂.metric b = g₂ at hin ⊢
  cases g₁
  cases g₂
  cases hin
  rfl

theorem solution_metric_eqOn_Icc_of_eqOn_Ico
    {D₁ D₂ : Analysis.TimeInterval.RealTimeInterval}
    (S₁ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (S₂ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS₁ : IsSolutionOn S₁ D₁) (hS₂ : IsSolutionOn S₂ D₂)
    {a b : ℝ} (hab : a < b)
    (hslab₁ : Icc a b ⊆ D₁.carrier)
    (hslab₂ : Icc a b ⊆ D₂.carrier)
    (heq : EqOn S₁.metric S₂.metric (Ico a b)) :
    EqOn S₁.metric S₂.metric (Icc a b) := by
  intro t ht
  rcases ht.2.eq_or_lt with htb | htb
  · subst t
    exact solution_metric_eq_of_eqOn_Ioo S₁ S₂ hS₁ hS₂ hab hslab₁ hslab₂
      (fun t ht => heq ⟨ht.1.le, ht.2⟩)
  · exact heq ⟨ht.1, htb⟩

end DifferentialGeometry.RicciFlow
