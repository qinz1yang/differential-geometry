module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.TorusModel.LatticeTorusRank
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusCircleChart
public import DifferentialGeometry.Geometry.Metric.FlatTorus.CircleCentres
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusCircleMultiplicity
public import DifferentialGeometry.Geometry.Collapse.LocalExport.CircleFamily
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartCutoffProfiles

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric Bundle DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

section Family

variable (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ} (hβ2 : 0 < β 2)
  (hβ2s : β 2 ≤ 1 / 10 ^ 7) (hL2 : Λ.L 2 ≤ R * β 2) (hLp : 8 * R / β 2 ≤ FlatTorus.planePeriod Λ)

include hR hβ2 hβ2s hL2 hLp in
def torCutoff (j : DifferentialGeometry.FlatTorus.Tor Λ) : DifferentialGeometry.FlatTorus.Tor Λ → ℝ :=
  letI := (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
  (torChart Λ hR hβ2 hβ2s hL2 hLp j).formulaCutoff

include hR hβ2 hβ2s hL2 hLp in
theorem torCutoff_tsupport (j : DifferentialGeometry.FlatTorus.Tor Λ) :
    tsupport (torCutoff Λ hR hβ2 hβ2s hL2 hLp j) ⊆ ball j (200 * R) := by
  intro x hx
  have key : @dist _ ((DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)).toDist x j ≤ 102 := by
    let := (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
    have h := (CircleChart.formulaCutoff_spec
      (torChart Λ hR hβ2 hβ2s hL2 hLp j)).2.2.2.2.1 hx
    exact h.1
  have h1 : R⁻¹ * dist x j ≤ 102 := key
  have h2 := (inv_mul_le_iff₀ hR).mp h1
  rw [mem_ball]
  linarith

include hR hβ2 hβ2s hL2 hLp in
theorem torCutoff_plateau (j : DifferentialGeometry.FlatTorus.Tor Λ) {x : DifferentialGeometry.FlatTorus.Tor Λ} (hx : x ∈ ball j (2 * R)) :
    torCutoff Λ hR hβ2 hβ2s hL2 hLp j x = 1 := by
  have hx' : dist x j < 2 * R := mem_ball.mp hx
  have hRi := inv_pos.mpr hR
  have hr : R⁻¹ * dist x j < 2 := by
    rw [inv_mul_lt_iff₀ hR]
    linarith
  have hb := (torEta_dist_bounds Λ hR hβ2 hβ2s hLp j x j (by linarith) (by
    rw [dist_self]
    positivity)).1
  rw [torEta_center, sub_zero] at hb
  have hb8 : ‖torEta Λ R j x‖ ≤ 8 := by linarith
  let := (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
  refine (CircleChart.formulaCutoff_spec (torChart Λ hR hβ2 hβ2s hL2 hLp j)).2.2.1 x
    ?_ hb8
  change R⁻¹ * @dist _ (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).toDist x j < 200
  linarith

variable (N : ℕ) (hL0 : Λ.L 0 = N * R) (hL1 : Λ.L 1 = N * R)

include hL0 in
theorem torCentres_pos : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · exfalso
    have := Λ.pos 0
    rw [hL0, h] at this
    simp at this
  · exact h

include hR hβ2s hL2 in
theorem torL2_le_half : Λ.L 2 ≤ R / 2 := by
  have h : R * β 2 ≤ R * (1 / 10 ^ 7) := mul_le_mul_of_nonneg_left hβ2s hR.le
  linarith

include hL0 hL1 in
theorem torCentres_dist_ge (hR : 0 < R) {j j' : DifferentialGeometry.FlatTorus.Tor Λ} (hj : j ∈ DifferentialGeometry.FlatTorus.torCentres Λ R N)
    (hj' : j' ∈ DifferentialGeometry.FlatTorus.torCentres Λ R N) (hne : j ≠ j') : R ≤ dist j j' := by
  rcases hj with ⟨⟨a, b⟩, ⟨ha, hb⟩, hj⟩
  rcases hj' with ⟨⟨a', b'⟩, ⟨ha', hb'⟩, hj'⟩
  have hab : ¬ (a = a' ∧ b = b') := by
    rintro ⟨rfl, rfl⟩
    exact hne (hj.symm.trans hj')
  rw [← hj, ← hj']
  exact DifferentialGeometry.FlatTorus.TorusPeriods.exists_sep
    (DifferentialGeometry.FlatTorus.toFlatTorusPeriods Λ) hR N hL0 hL1 ha hb ha' hb' hab

include hR hβ2 hβ2s hL2 hLp hL0 hL1 in
def torCircleFamily (hβ3 : β 3 ≤ 3 / 20) :
    CircleFamily 𝓘(ℝ, E3) (DifferentialGeometry.FlatTorus.Tor Λ) (fun _ => R) (fun _ => hR) β where
  centres := DifferentialGeometry.FlatTorus.torCentres Λ R N
  finite_centres := DifferentialGeometry.FlatTorus.torCentres_finite Λ N R
  centres_subset := by
    rw [torStratum_two_eq_univ Λ hR hβ2 (hβ2s.trans (by norm_num)) hβ3 hL2 hLp]
    exact subset_univ _
  disjoint_centres := fun j hj j' hj' hne => by
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have h := torCentres_dist_ge Λ N hL0 hL1 hR hj hj' hne
    have h1 : dist x j < R / 3 := mem_ball.mp hx
    have h2 : dist x j' < R / 3 := mem_ball.mp hx'
    have h3 := dist_triangle_left j j' x
    linarith
  covers := fun p _ => by
    have h := DifferentialGeometry.FlatTorus.TorusPeriods.exists_cover
      (DifferentialGeometry.FlatTorus.toFlatTorusPeriods Λ) hR N hL0 hL1
      (torL2_le_half Λ hR hβ2s hL2) p
    dsimp only [DifferentialGeometry.FlatTorus.toFlatTorusPeriods,
      DifferentialGeometry.FlatTorus.TorusPeriods.centres,
      DifferentialGeometry.FlatTorus.TorusPeriods.dist] at h
    rw [DifferentialGeometry.FlatTorus.torCentres_eq_image Λ R N] at h
    obtain ⟨j, hj, hd⟩ := h
    exact ⟨j, hj, ball_subset_ball' (by linarith)⟩
  chart := fun j _ => torChart Λ hR hβ2 hβ2s hL2 hLp j
  chart_center := fun _ _ => rfl
  cutoff := fun j => torCutoff Λ hR hβ2 hβ2s hL2 hLp j
  contMDiff_cutoff := fun j _ => by
    let := (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
    exact (CircleChart.formulaCutoff_spec (torChart Λ hR hβ2 hβ2s hL2 hLp j)).1
  cutoff_mem_Icc := fun j _ => by
    let := (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
    exact (CircleChart.formulaCutoff_spec (torChart Λ hR hβ2 hβ2s hL2 hLp j)).2.1
  cutoff_eq_one := fun j _ => by
    let := (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
    exact (CircleChart.formulaCutoff_spec (torChart Λ hR hβ2 hβ2s hL2 hLp j)).2.2.1
  coord_lt_of_cutoff_ne_zero := fun j _ => by
    let := (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
    exact (CircleChart.formulaCutoff_spec (torChart Λ hR hβ2 hβ2s hL2 hLp j)).2.2.2.1
  tsupport_subset_domain := fun j _ => by
    let := (DifferentialGeometry.FlatTorus.torusMetricSpace Λ).rescale R⁻¹ (inv_pos.mpr hR)
    exact (CircleChart.formulaCutoff_spec (torChart Λ hR hβ2 hβ2s hL2 hLp j)).2.2.2.2.2
  plateau := fun j _ x hx => torCutoff_plateau Λ hR hβ2 hβ2s hL2 hLp j hx
  tsupport_subset_ball := fun j _ => torCutoff_tsupport Λ hR hβ2 hβ2s hL2 hLp j
  multiplicity := fun x => by
    refine le_trans ?_ circle_multiplicity_const_ge
    have hsub : DifferentialGeometry.FlatTorus.torCentres Λ R N ∩
        {j | x ∈ tsupport (torCutoff Λ hR hβ2 hβ2s hL2 hLp j)} ⊆
        DifferentialGeometry.FlatTorus.torCentres Λ R N ∩ {j | dist x j < 200 * R} := by
      rintro j ⟨hj, hx⟩
      refine ⟨hj, ?_⟩
      have h := torCutoff_tsupport Λ hR hβ2 hβ2s hL2 hLp j hx
      rw [mem_ball] at h
      exact h
    have h1 := Set.ncard_le_ncard hsub
      ((DifferentialGeometry.FlatTorus.torCentres_finite Λ N R).subset Set.inter_subset_left)
    have h2 := h1.trans (DifferentialGeometry.FlatTorus.torCentres_ncard_le Λ N hL0 hL1 hR x)
    exact_mod_cast h2

end Family

end DifferentialGeometry.Geometry.Collapse
