import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCurvatureControl
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedSlabExistence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabJointSmoothness

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_uniform_short_time_curvature_bound
    (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧
      ∀ {finish : ℝ} (G : P.IncomingSlab 0 finish), G.flow.base.metric 0 = g →
        ∀ t ∈ Icc 0 η, t < finish → ∀ x : P.Carrier,
          Real.sqrt (normSq0S (G.flow.base.metric t) x 4
            (metricRm04 (G.flow.base.metric t) x)) ≤ K ∧
          metricScalarAt (G.flow.base.metric t) x ≤ K := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by omega⟩
  obtain ⟨K₂, _, hcurv₂⟩ := exists_normSq_metricRm04_bound g
  let K₀ := Real.sqrt K₂
  let B := Real.sqrt (2 * K₀ ^ 2 + 1)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  let c : ℝ := (Module.finrank ℝ ThreeSpace : ℝ) ^ 2
  have hc : 0 ≤ c := sq_nonneg _
  refine ⟨compactCurvatureControlTime (Module.finrank ℝ ThreeSpace) K₀, c * B + B,
    compactCurvatureControlTime_pos _ _, by positivity, ?_⟩
  intro finish G hG t ht0 htfinish x
  have hslab : Icc (0 : ℝ) t ⊆ (RealTimeInterval.closedOpen 0 finish G.lt).carrier :=
    fun u hu => ⟨hu.1, hu.2.trans_lt htfinish⟩
  have hreg : Ioo (0 : ℝ) t ⊆ (RealTimeInterval.closedOpen 0 finish G.lt).regular :=
    fun u hu => ⟨hu.1, hu.2.trans htfinish⟩
  have hRm := curvature_bound_from_initial_compact t ht0.1 K₀ ht0.2 _ G.flow G.equation hslab hreg
    (fun x₀ i j => (chartGramMatrix_joint_contMDiffOn G.flow.base.metric (Ico 0 finish)
      G.smoothUpTo.jointContMDiffOn x₀ i j).mono (prod_mono hslab subset_rfl))
    (fun y => by rw [hG]; exact Real.sqrt_le_sqrt (hcurv₂ y))
  have hN : Real.sqrt (normSq0S (G.flow.base.metric t) x 4
      (metricRm04 (G.flow.base.metric t) x)) ≤ B := by
    rw [metricRm04_apply]
    exact hRm t ⟨ht0.1, le_rfl⟩ x
  have hscal : |metricScalarAt (G.flow.base.metric t) x| ≤ c * B :=
    (scalar_abs_le_rm (G.flow.base.metric t) x).trans
      (mul_le_mul_of_nonneg_left hN hc)
  have hS : metricScalarAt (G.flow.base.metric t) x ≤ c * B := (le_abs_self _).trans hscal
  have hK : 0 ≤ c * B + B := by positivity
  exact ⟨hN.trans (le_add_of_nonneg_left (mul_nonneg hc hB)), hS.trans (le_add_of_nonneg_right hB)⟩

end DifferentialGeometry.PDE.RicciFlow
