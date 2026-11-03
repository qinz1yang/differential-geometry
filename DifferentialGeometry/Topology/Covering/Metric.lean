module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.MetricSpace.Isometry
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import Mathlib.Algebra.Order.Ring.Star
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs
public import DifferentialGeometry.Topology.Metric.CompactUniformity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set Bundle
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry

variable {E B : Type*} [UniformSpace E] [TopologicalSpace B]

theorem eventually_mem_trivialization_source_of_cauchySeq
    {p : E → B} (hcover : IsCoveringMap p) {u : ℕ → E} {y : B}
    (_hu : CauchySeq u) (hy : Tendsto (fun n => p (u n)) atTop (𝓝 y)) :
    ∃ e : Trivialization (p ⁻¹' {y}) p,
      y ∈ e.baseSet ∧ ∀ᶠ n in atTop, u n ∈ e.source := by
  classical
  by_cases hne : Nonempty (p ⁻¹' {y})
  · let e : Trivialization (p ⁻¹' {y}) p := (hcover y).toTrivialization
    have hybase : y ∈ e.baseSet := (hcover y).mem_toTrivialization_baseSet
    refine ⟨e, hybase, ?_⟩
    filter_upwards [hy (e.open_baseSet.mem_nhds hybase)] with n hn
    exact e.mem_source.mpr hn
  · obtain ⟨_, U, hyU, hU, _hpre, H, _hH⟩ := hcover y
    obtain ⟨n, hn⟩ : ∃ n, p (u n) ∈ U :=
      Filter.Eventually.exists (hy (hU.mem_nhds hyU))
    exact (hne ⟨(H ⟨u n, hn⟩).2⟩).elim

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ G K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M]

theorem pathELength_eq_of_isRiemannianCovering
    [∀ x : N, ENorm (TangentSpace I x)]
    [∀ x : M, ENorm (TangentSpace J x)]
    {p : N → M} (_hcover : IsCoveringMap p)
    (hdiff : ∀ x : N, MDifferentiableAt I J p x)
    (hnorm : ∀ (x : N) (v : TangentSpace I x),
      ‖mfderiv I J p x v‖ₑ = ‖v‖ₑ)
    {γ : ℝ → N} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc 0 1)) :
    Manifold.pathELength J (p ∘ γ) 0 1 = Manifold.pathELength I γ 0 1 := by
  apply Manifold.pathELength_comp_eq_of_enorm_mfderiv_eq p
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hγ.mdifferentiableOn one_ne_zero t ⟨ht.1.le, ht.2.le⟩).mdifferentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  · exact Filter.Eventually.of_forall fun t => hdiff (γ t)
  · exact Filter.Eventually.of_forall fun t => hnorm _ _

end DifferentialGeometry
