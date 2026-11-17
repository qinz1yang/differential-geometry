module

public import DifferentialGeometry.Analysis.Calculus.AdjustmentFactorization
public import DifferentialGeometry.Analysis.Calculus.AdjustmentStepPointwise
public import DifferentialGeometry.Geometry.Fibration.StageStepPoint

@[expose] public section

set_option autoImplicit false

open Filter Set Metric
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {X : Type*}

theorem stage_step_mem_ball (Q : Submodule ℝ H) [Q.HasOrthogonalProjection] (S : Set H)
    (sel : H → X) (ρ : X → ℝ) {sg E : ℝ} (hsg : 0 < sg) (hE : E ≤ 3 * sg / 10)
    (F f : X → H) {p : X} (hρp : 0 < ρ p) (hxS : Q.starProjection (F p) ∈ S)
    (hratio : ∀ x ∈ S, ∀ q, Q.starProjection (F q) = x →
      3 / 5 * ρ q ≤ ρ (sel x) ∧ ρ (sel x) ≤ 5 / 3 * ρ q)
    (hprior : ‖f p - F p‖ ≤ E * ρ p) :
    Q.starProjection (f p) ∈ ball (Q.starProjection (F p))
      (sg * ρ (sel (Q.starProjection (F p)))) := by
  obtain ⟨hr1, -⟩ := hratio _ hxS p rfl
  have hzx : ‖Q.starProjection (f p) - Q.starProjection (F p)‖ ≤ E * ρ p := by
    rw [← map_sub]
    exact (Q.norm_starProjection_apply_le _).trans hprior
  rw [mem_ball, dist_eq_norm]
  have h1 : E * ρ p ≤ 3 * sg / 10 * ρ p := mul_le_mul_of_nonneg_right hE hρp.le
  have hr1' : ρ p ≤ 5 / 3 * ρ (sel (Q.starProjection (F p))) := by linarith
  have h2 : 3 * sg / 10 * ρ p ≤ 3 * sg / 10 * (5 / 3 * ρ (sel (Q.starProjection (F p)))) :=
    mul_le_mul_of_nonneg_left hr1' (by positivity)
  have hsel0 : 0 < ρ (sel (Q.starProjection (F p))) := by linarith
  nlinarith

theorem stage_step_contDiffAt_point (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (S : Set H) (sel : H → X) (ρ : X → ℝ) (Pst : H → H) (ψ : H → ℝ) {sg E : ℝ} (hsg : 0 < sg)
    (hE : E ≤ 3 * sg / 10)
    (hPsm : ∀ x ∈ S, ∀ z ∈ ball x (sg * ρ (sel x)), ContDiffAt ℝ ∞ Pst z)
    (F f : X → H) {p : X} (hρp : 0 < ρ p)
    (hloc : f p ∈ tsupport ψ → Q.starProjection (F p) ∈ S)
    (hratio : ∀ x ∈ S, ∀ q, Q.starProjection (F q) = x →
      3 / 5 * ρ q ≤ ρ (sel x) ∧ ρ (sel x) ≤ 5 / 3 * ρ q)
    (hprior : ‖f p - F p‖ ≤ E * ρ p) (hψsm : f p ∈ tsupport ψ → ContDiffAt ℝ ∞ ψ (f p)) :
    ContDiffAt ℝ ∞ (adjustmentMap Q Pst ψ) (f p) := by
  by_cases hp : f p ∈ tsupport ψ
  · have hxS := hloc hp
    exact adjustmentMap_contDiffAt_of_contDiffAt_projection Q
      (hPsm _ hxS _ (stage_step_mem_ball Q S sel ρ hsg hE F f hρp hxS hratio hprior))
      (hψsm hp)
  · exact adjustmentMap_contDiffAt_of_notMem Q Pst hp

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners ℝ E' G} {M : Type*} [TopologicalSpace M] [ChartedSpace G M]

theorem contMDiff_comp_of_contDiffAt {f : M → H} {Ψ : H → H}
    (hf : ContMDiff I 𝓘(ℝ, H) ∞ f) (hΨ : ∀ p, ContDiffAt ℝ ∞ Ψ (f p)) :
    ContMDiff I 𝓘(ℝ, H) ∞ (Ψ ∘ f) :=
  fun p => (hΨ p).contMDiffAt.comp p (hf p)

end DifferentialGeometry.Geometry.Collapse
