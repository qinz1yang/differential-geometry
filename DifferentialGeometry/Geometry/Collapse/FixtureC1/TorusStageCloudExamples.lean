import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusStageCloud
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusPacketsExamples

/-!
# Consumer: the stage-0 cloud of the example torus packet is non-empty (S-FIXTURE-C1b, R1 start)

On the packet `torC1_packets_FXC1` of the example torus the origin node `π(0, 0, 0)` is a circle
centre with `η_j(j) = 0`, so the first stage core and the stage-0 cloud `gafCloud … 0` are non-empty
(the stage clauses of the chain, which quantify over this cloud, are not vacuous).
-/

set_option autoImplicit false

noncomputable section

open Set Function Metric GC.MetricGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] torMS_FXC1

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

section Centre

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}

/-- The circle coordinate `η_j` of a chart family vanishes at its own centre. -/
private lemma cgpCircleCoord_apply_center
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    {j : X} (hj : j ∈ L.circle.centres) :
    cgpCircleCoord L j hj j = 0 := by
  have hc := L.circle.chart_center j hj
  let c := L.circle.chart j hj
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  have hc' : c.center = j := hc
  have h0 := c.coord_center
  rw [hc'] at h0
  exact h0

/-- The circle coordinate is bounded by any nonnegative constant at the centre. -/
private lemma norm_cgpCircleCoord_apply_center_le
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    {j : X} (hj : j ∈ L.circle.centres) {a : ℝ} (ha : 0 ≤ a) :
    ‖cgpCircleCoord L j hj j‖ ≤ a :=
  calc ‖cgpCircleCoord L j hj j‖ = ‖(0 : EuclideanSpace ℝ (Fin 2))‖ :=
        congrArg (fun z => ‖z‖) (cgpCircleCoord_apply_center L hj)
    _ = 0 := norm_zero
    _ ≤ a := ha

end Centre

/-- The origin node is a centre of the circle family of the packet (statement for the family). -/
theorem torC1_stage0_cloud_nonempty_FXC1
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (Tor_FXC1 torPeriodsC1_FXC1) 3) :
    (gafCloud (torC1_packets_FXC1 oM).toLocalChartFamily (torC1_packets_FXC1 oM).zero 0).Nonempty :=
  have hj : torPi_FXC1 torPeriodsC1_FXC1 (torNode_FXC1 1 0 0) ∈
      torCentres_FXC1 torPeriodsC1_FXC1 1 80000000 :=
    ⟨(0, 0), ⟨by simp, by simp⟩, rfl⟩
  (gafCloud_zero_nonempty_FXC1 (torC1_packets_FXC1 oM).toLocalChartFamily
    (torC1_packets_FXC1 oM).zero
    (j := torPi_FXC1 torPeriodsC1_FXC1 (torNode_FXC1 1 0 0))
    hj
    (norm_cgpCircleCoord_apply_center_le
      (L := (torC1_packets_FXC1 oM).toLocalChartFamily)
      (j := torPi_FXC1 torPeriodsC1_FXC1 (torNode_FXC1 1 0 0))
      hj (a := 7) (by norm_num))).2

end DifferentialGeometry.Geometry.Collapse
