module

public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartCutoffProfiles
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

section SlimProper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {Δ σ : ℝ}
  {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
  {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β}

open Classical in
def SlimChart.withFormulaCutoffProper [ProperSpace M] (c : SlimChart g hEnorm Δ σ α)
    (hΔ : 0 < Δ) :
    SlimChart g hEnorm Δ σ α :=
  have hval : ∀ x, c.formulaCutoff x = if x ∈ ball p (10 ^ 6 * Δ) then
      slimCutoffProfile (c.coord x / (10 ^ 5 * Δ)) else 0 := fun x => by
    classical
    simp only [SlimChart.formulaCutoff, indicator_apply]
  have hsupp : ∀ x, c.formulaCutoff x ≠ 0 →
      x ∈ ball p (10 ^ 6 * Δ) ∧ |c.coord x| < 89 * 10 ^ 4 * Δ := by
    intro x hx
    classical
    rw [hval] at hx
    by_cases hxW : x ∈ ball p (10 ^ 6 * Δ)
    · refine ⟨hxW, ?_⟩
      simp only [hxW, ↓reduceIte] at hx
      have hl : (-89 / 10 : ℝ) < c.coord x / (10 ^ 5 * Δ) := by
        by_contra h
        exact hx (intervalPlateauProfile_zero_left (by norm_num) (not_lt.mp h))
      have hr : c.coord x / (10 ^ 5 * Δ) < 89 / 10 := by
        by_contra h
        exact hx (intervalPlateauProfile_zero_right (by norm_num) (not_lt.mp h))
      have hpos : (0 : ℝ) < 10 ^ 5 * Δ := by positivity
      rw [lt_div_iff₀ hpos] at hl
      rw [div_lt_iff₀ hpos] at hr
      rw [abs_lt]
      constructor <;> linarith
    · simp only [hxW, ↓reduceIte] at hx
      exact absurd rfl hx
  let T : Set M := closedBall p (91 / 100 * (10 ^ 6 * Δ)) ∩ {x | |c.coord x| ≤ 89 * 10 ^ 4 * Δ}
  have hT : IsClosed T :=
    isClosed_closedBall.inter (isClosed_le (continuous_abs.comp c.lipschitz.continuous)
      continuous_const)
  have hsuppT : support c.formulaCutoff ⊆ T := by
    intro x hx
    obtain ⟨hxW, hx9⟩ := hsupp x hx
    exact ⟨(c.enclosure x hxW (by linarith)).le, hx9.le⟩
  have htsupp : tsupport c.formulaCutoff ⊆ T := closure_minimal hsuppT hT
  { c with
    cutoff := c.formulaCutoff
    contMDiff_cutoff := by
      classical
      intro x
      by_cases hxW : x ∈ ball p (10 ^ 6 * Δ)
      · have hdom : x ∈ c.domain := c.closedBall_subset_domain (ball_subset_closedBall hxW)
        have hη : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ c.coord x :=
          (c.contMDiffOn_coord x hdom).contMDiffAt (c.isOpen_domain.mem_nhds hdom)
        have hcomp : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
            (fun y => slimCutoffProfile (c.coord y / (10 ^ 5 * Δ))) x :=
          ((contDiff_intervalPlateauProfile _ _ _ _).contMDiff.contMDiffAt).comp x
            (hη.div_const _)
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds hxW] with y hy
        rw [hval]; simp only [hy, ↓reduceIte]
      · have hxT : x ∉ T := fun h => hxW (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp h.1)
          (by nlinarith)))
        refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hT.isOpen_compl.mem_nhds hxT] with y hy
        by_contra hne
        exact hy (hsuppT hne)
    hasCompactSupport_cutoff :=
      (isCompact_closedBall p (91 / 100 * (10 ^ 6 * Δ))).of_isClosed_subset
        (isClosed_tsupport _) (htsupp.trans inter_subset_left)
    cutoff_mem_Icc := by
      classical
      intro x
      rw [hval]
      by_cases hxW : x ∈ ball p (10 ^ 6 * Δ)
      · simp only [hxW, ↓reduceIte]
        exact intervalPlateauProfile_mem_Icc _ _ _ _ _
      · simp only [hxW, ↓reduceIte]
        exact ⟨le_rfl, zero_le_one⟩
    cutoff_eq_one := by
      classical
      intro x hxW hx8
      rw [hval]; simp only [hxW, ↓reduceIte]
      have hpos : (0 : ℝ) < 10 ^ 5 * Δ := by positivity
      refine intervalPlateauProfile_one (by norm_num) (by norm_num) ⟨?_, ?_⟩
      · rw [le_div_iff₀ hpos]
        linarith [(abs_le.mp hx8).1]
      · rw [div_le_iff₀ hpos]
        linarith [(abs_le.mp hx8).2]
    cutoff_ne_zero := hsupp
    tsupport_cutoff := fun x hx => ⟨mem_closedBall.mp (htsupp hx).1, (htsupp hx).2⟩ }

end SlimProper

end DifferentialGeometry.Geometry.Collapse
