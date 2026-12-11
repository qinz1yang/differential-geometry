module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.ShaveConcavity
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TotallySplit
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

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem min_le_infDist_frontier_geodesicFlow
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (hdim : Module.finrank ℝ E = 2) {C : Set M} (hCcl : IsClosed C)
    (hconv : IsTotallyConvexFinite g C) (p : TangentBundle I M) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hmaps : ∀ t ∈ Icc 0 ℓ, (g.geodesicFlow p t).proj ∈ C) {t : ℝ} (ht : t ∈ Icc 0 ℓ) :
    min (infDist (g.geodesicFlow p 0).proj (frontier C))
        (infDist (g.geodesicFlow p ℓ).proj (frontier C)) ≤
      infDist (g.geodesicFlow p t).proj (frontier C) :=
  (concaveOn_infDist_frontier_geodesicFlow g hr hnorm hsec hdim hCcl hconv p ℓ hmaps).min_le_of_mem_Icc
    (left_mem_Icc.2 hℓ) (right_mem_Icc.2 hℓ) ht

theorem infDist_frontier_expMap_eq_of_foot
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (hdim : Module.finrank ℝ E = 2) {C : Set M} (hC : IsTotallyConvexFinite g C)
    (hCcl : IsClosed C) {x : M} (hx : x ∈ interior C) {u : E} (hu : g.inner x u u = 1)
    (hfoot : g.expMap (⟨x, infDist x (frontier C) • u⟩ : TangentBundle I M) ∈ frontier C) :
    (∀ h ∈ Icc 0 (infDist x (frontier C)),
      infDist (g.expMap (⟨x, h • u⟩ : TangentBundle I M)) (frontier C) =
        infDist x (frontier C) - h) ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), infDist (g.expMap (⟨x, h • u⟩ : TangentBundle I M)) (frontier C) ≤
      infDist x (frontier C) - h * g.inner x u u :=
  ⟨fun h hh => ((dist_infDist_expMap_smul_of_foot g (le_trans (by norm_num) hr) hnorm hu hfoot).2
      h hh).2,
    infDist_frontier_step g hr hnorm hsec hdim hC hCcl hx hu hfoot hu⟩

theorem isTotallyConvexFinite_superlevel_infDist_frontier
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (hdim : Module.finrank ℝ E = 2) {C : Set M} (hCcl : IsClosed C)
    (hconv : IsTotallyConvexFinite g C) (a : ℝ) :
    IsTotallyConvexFinite g {x ∈ C | a ≤ infDist x (frontier C)} := by
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  intro p ℓ hℓ hp hpℓ t ht
  have hmaps : ∀ s ∈ Icc 0 ℓ, (g.geodesicFlow p s).proj ∈ C := hconv p ℓ hℓ hp.1 hpℓ.1
  refine ⟨hmaps t ht, ?_⟩
  have hmin := min_le_infDist_frontier_geodesicFlow g hr hnorm hsec hdim hCcl hconv p hℓ hmaps ht
  rw [g.geodesicFlow_zero hr1 p] at hmin
  exact le_trans (le_min hp.2 hpℓ.2) hmin

theorem interior_argmax_infDist_frontier_eq_empty [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hB : (frontier C).Nonempty) :
    interior {x ∈ C | ∀ y ∈ C, infDist y (frontier C) ≤ infDist x (frontier C)} = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have hxA : x ∈ {x ∈ C | ∀ y ∈ C, infDist y (frontier C) ≤ infDist x (frontier C)} :=
    interior_subset hx
  have hxC : x ∈ interior C := interior_mono (fun y hy => by exact hy.1) hx
  have hl : 0 < infDist x (frontier C) :=
    (isClosed_frontier.notMem_iff_infDist_pos hB).1 (fun hf => hf.2 hxC)
  obtain ⟨u, hu, hfoot⟩ := exists_unit_foot_frontier g hr hnorm hB x
  obtain ⟨-, hτ⟩ := dist_infDist_expMap_smul_of_foot g hr hnorm hu hfoot
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have ht0 : 0 < min (ε / 2) (infDist x (frontier C)) := lt_min (by linarith) hl
  have htl : min (ε / 2) (infDist x (frontier C)) ≤ infDist x (frontier C) := min_le_right _ _
  have htε : min (ε / 2) (infDist x (frontier C)) < ε :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨hd, hf⟩ := hτ _ ⟨ht0.le, htl⟩
  have hmem := interior_subset (hball (by rw [mem_ball, dist_comm, hd]; exact htε))
  have hle := hmem.2 x hxA.1
  rw [hf] at hle
  linarith

theorem isCompact_isTotallyConvexFinite_argmax_infDist_frontier
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (hdim : Module.finrank ℝ E = 2) {C : Set M} (hCc : IsCompact C) (hCne : C.Nonempty)
    (hconv : IsTotallyConvexFinite g C) (hB : (frontier C).Nonempty) :
    IsCompact {x ∈ C | ∀ y ∈ C, infDist y (frontier C) ≤ infDist x (frontier C)} ∧
      {x ∈ C | ∀ y ∈ C, infDist y (frontier C) ≤ infDist x (frontier C)}.Nonempty ∧
      IsTotallyConvexFinite g
        {x ∈ C | ∀ y ∈ C, infDist y (frontier C) ≤ infDist x (frontier C)} ∧
      {x ∈ C | ∀ y ∈ C, infDist y (frontier C) ≤ infDist x (frontier C)} ⊆ C ∧
      interior {x ∈ C | ∀ y ∈ C, infDist y (frontier C) ≤ infDist x (frontier C)} = ∅ := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hfc : Continuous fun x : M => infDist x (frontier C) := continuous_infDist_pt _
  obtain ⟨x₀, hx₀C, hx₀max⟩ := hCc.exists_isMaxOn hCne hfc.continuousOn
  have hmax : ∀ y ∈ C, infDist y (frontier C) ≤ infDist x₀ (frontier C) := fun y hy => hx₀max hy
  have hset : {x ∈ C | ∀ y ∈ C, infDist y (frontier C) ≤ infDist x (frontier C)} =
      {x ∈ C | infDist x₀ (frontier C) ≤ infDist x (frontier C)} := by
    ext x
    constructor
    · rintro ⟨hxC, hx⟩
      exact ⟨hxC, hx x₀ hx₀C⟩
    · rintro ⟨hxC, hx⟩
      exact ⟨hxC, fun y hy => (hmax y hy).trans hx⟩
  refine ⟨?_, ⟨x₀, hx₀C, hmax⟩, ?_, fun x hx => hx.1,
    interior_argmax_infDist_frontier_eq_empty g (le_trans (by norm_num) hr) hnorm hB⟩
  · rw [hset]
    exact hCc.inter_right (isClosed_le continuous_const hfc)
  · rw [hset]
    exact isTotallyConvexFinite_superlevel_infDist_frontier g hr hnorm hsec hdim hCc.isClosed hconv _

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

end
