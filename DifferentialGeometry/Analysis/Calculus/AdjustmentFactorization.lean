module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Support

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped ContDiff
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def adjustmentMap (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (P : H → H) (ψ : H → ℝ) : H → H :=
  fun x => x + ψ x • (P (Q.starProjection x) - Q.starProjection x)

theorem adjustmentMap_apply (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (P : H → H) (ψ : H → ℝ) (x : H) :
    adjustmentMap Q P ψ x = x + ψ x • (P (Q.starProjection x) - Q.starProjection x) := rfl

theorem norm_adjustmentMap_sub_le (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (a : H → H) (ψ : H → ℝ) (z : H) (hψ : ψ z ∈ Icc (0 : ℝ) 1) :
    ‖adjustmentMap Q (fun y => Q.starProjection (a y)) ψ z - z‖ ≤
      ‖Q.starProjection (a (Q.starProjection z)) - Q.starProjection z‖ := by
  rw [adjustmentMap_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hψ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hψ.2

theorem adjustmentMap_eq_of_notMem_tsupport (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (a : H → H) (ψ : H → ℝ) {z : H} (hz : z ∉ tsupport ψ) :
    adjustmentMap Q (fun y => Q.starProjection (a y)) ψ z = z := by
  rw [adjustmentMap_apply, image_eq_zero_of_notMem_tsupport hz, zero_smul, add_zero]

theorem adjustmentMap_starProjection_sub_mem (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (a : H → H) (ψ : H → ℝ) (z : H) :
    adjustmentMap Q (fun y => Q.starProjection (a y)) ψ z - z ∈ Q := by
  rw [adjustmentMap_apply, add_sub_cancel_left]
  exact Q.smul_mem _ (Q.sub_mem (Submodule.starProjection_apply_mem _ _)
    (Submodule.starProjection_apply_mem _ _))

theorem adjustmentMap_eq_id_of_eq_zero (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (P : H → H) {ψ : H → ℝ} (hψ : ∀ z, ψ z = 0) : adjustmentMap Q P ψ = id := by
  funext z
  rw [adjustmentMap_apply, hψ z, zero_smul, add_zero, id]

theorem adjustmentMap_starProjection_eq_id (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (ψ : H → ℝ) : adjustmentMap Q (fun y => Q.starProjection y) ψ = id := by
  funext z
  rw [adjustmentMap_apply, Submodule.starProjection_eq_self_iff.mpr
    (Submodule.starProjection_apply_mem Q z), sub_self, smul_zero, add_zero, id]

theorem adjustmentMap_of_one_of_top (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (a : H → H) (ψ : H → ℝ) (x : H)
    (hQ : ∀ y, Q.starProjection y = y) (hψ : ψ x = 1) :
    adjustmentMap Q (fun y => Q.starProjection (a y)) ψ x = a x := by
  rw [adjustmentMap_apply, hψ, one_smul, hQ, hQ]
  abel

theorem contDiffAt_adjustmentMap_of_tube (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (a : H → H) (ψ : H → ℝ) {z : H} (hψ : ContDiffAt ℝ ∞ ψ z)
    (ha : z ∈ tsupport ψ → ContDiffAt ℝ ∞ a (Q.starProjection z)) :
    ContDiffAt ℝ ∞ (adjustmentMap Q (fun y => Q.starProjection (a y)) ψ) z := by
  by_cases hz : z ∈ tsupport ψ
  · have hπ : ContDiffAt ℝ ∞ (fun y => Q.starProjection y) z :=
      Q.starProjection.contDiff.contDiffAt
    have hπa : ContDiffAt ℝ ∞ (fun y => Q.starProjection (a (Q.starProjection y))) z :=
      Q.starProjection.contDiff.contDiffAt.comp z ((ha hz).comp z hπ)
    exact contDiffAt_id.add (hψ.smul (hπa.sub hπ))
  · have hmem : (tsupport ψ)ᶜ ∈ 𝓝 z := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hz
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with w hw
    exact adjustmentMap_eq_of_notMem_tsupport Q a ψ hw

theorem adjustmentMap_eventuallyEq_id (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (P : H → H) {ψ : H → ℝ} {y : H} (hy : y ∉ tsupport ψ) :
    adjustmentMap Q P ψ =ᶠ[𝓝 y] id := by
  have h0 : ψ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
  refine h0.mono fun z hz => ?_
  rw [adjustmentMap_apply, hz]
  simp

theorem adjustmentMap_contDiffAt_of_contDiffAt_projection (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    {P : H → H} {ψ : H → ℝ} {y : H} (hP : ContDiffAt ℝ ∞ P (Q.starProjection y))
    (hψ : ContDiffAt ℝ ∞ ψ y) : ContDiffAt ℝ ∞ (adjustmentMap Q P ψ) y := by
  have hQ : ContDiffAt ℝ ∞ (fun x => Q.starProjection x) y :=
    Q.starProjection.contDiff.contDiffAt
  have hPQ : ContDiffAt ℝ ∞ (fun x => P (Q.starProjection x)) y := hP.comp y hQ
  exact contDiffAt_id.add (hψ.smul (hPQ.sub hQ))

theorem adjustmentMap_contDiffAt_of_notMem (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (P : H → H) {ψ : H → ℝ} {y : H} (hy : y ∉ tsupport ψ) :
    ContDiffAt ℝ ∞ (adjustmentMap Q P ψ) y :=
  contDiffAt_id.congr_of_eventuallyEq (adjustmentMap_eventuallyEq_id Q P hy)

theorem adjustmentMap_contDiffAt_of_notMem_tsupport_or_contDiffAt [FiniteDimensional ℝ H]
    (Q : Submodule ℝ H) (a : H → H) (ψ : H → ℝ) {z : H}
    (h : z ∉ tsupport ψ ∨ (ContDiffAt ℝ ∞ ψ z ∧ ContDiffAt ℝ ∞ a (Q.starProjection z))) :
    ContDiffAt ℝ ∞ (adjustmentMap Q (fun y => Q.starProjection (a y)) ψ) z := by
  rcases h with h | ⟨hψ, ha⟩
  · exact contDiffAt_id.congr_of_eventuallyEq (adjustmentMap_eventuallyEq_id Q _ h)
  · have hP : ContDiffAt ℝ ∞ (fun y => Q.starProjection y) z :=
      Q.starProjection.contDiff.contDiffAt
    have h1 : ContDiffAt ℝ ∞ (fun y => Q.starProjection (a (Q.starProjection y))) z :=
      Q.starProjection.contDiff.contDiffAt.comp z (ha.comp z hP)
    exact contDiffAt_id.add (hψ.smul (h1.sub hP))

end DifferentialGeometry.Analysis
