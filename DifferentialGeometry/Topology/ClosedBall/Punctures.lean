module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import DifferentialGeometry.Topology.ClosedBall.Retraction

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPreconnected_closedBall_diff_finite (h : 2 ≤ Module.finrank ℝ E)
    {x : E} {r : ℝ} (hr : 0 < r) {D : Set E} (hD : D.Finite)
    (hD' : ∀ y ∈ D, ‖y - x‖ < r) : IsPreconnected (Metric.closedBall x r \ D) := by
  have hrank : 1 < Module.rank ℝ E := by
    by_contra hle
    have hfin : Module.finrank ℝ E ≤ 1 :=
      (FiniteDimensional.finrank_le_iff_rank_le (K := ℝ) (V := E) (n := 1)).mpr
        (le_of_not_gt hle)
    omega
  have hDc : IsPreconnected (Dᶜ : Set E) :=
    (hD.countable.isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected
  have himage : (fun z : E => (ClosedBall.retraction x hr.le z : E)) '' (Dᶜ : Set E) =
      Metric.closedBall x r \ D := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(ClosedBall.retraction x hr.le z).property, ?_⟩
      intro hyD
      have hyball : (ClosedBall.retraction x hr.le z : E) ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact hD' _ hyD
      have hzball : z ∈ Metric.closedBall x r := by
        by_contra hzout
        have hsphere := ClosedBall.retraction_mem_sphere_of_not_mem x hr.le hzout
        rw [Metric.mem_sphere, dist_eq_norm] at hsphere
        rw [Metric.mem_ball, dist_eq_norm] at hyball
        linarith
      have hzy : (ClosedBall.retraction x hr.le z : E) = z :=
        ClosedBall.retraction_apply_of_mem x hr.le hzball
      exact hz (hzy ▸ hyD)
    · rintro ⟨hyball, hyD⟩
      exact ⟨y, hyD, ClosedBall.retraction_apply_of_mem x hr.le hyball⟩
  have hret : IsPreconnected
      ((fun z : E => (ClosedBall.retraction x hr.le z : E)) '' (Dᶜ : Set E)) :=
    hDc.image _ ((continuous_subtype_val.comp
      (ClosedBall.retraction x hr.le).continuous).continuousOn)
  rwa [himage] at hret

end DifferentialGeometry.Topology
