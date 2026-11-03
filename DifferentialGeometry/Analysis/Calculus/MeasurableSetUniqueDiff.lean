module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology
open scoped Topology

namespace MeasureTheory

open Metric in
private theorem tangentConeAt_eq_univ_of_differentiableAt_infDist
    {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ s) (hdiff : DifferentiableAt ℝ (fun y => infDist y s) x) :
    tangentConeAt ℝ s x = univ := by
  have hmin : IsLocalMin (fun y => infDist y s) x := by
    change ∀ᶠ y in 𝓝 x, infDist x s ≤ infDist y s
    exact Eventually.of_forall fun y => by
      rw [infDist_zero_of_mem hx]
      exact infDist_nonneg
  have hd : HasFDerivAt (fun y => infDist y s) (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x := by
    simpa only [hmin.fderiv_eq_zero] using hdiff.hasFDerivAt
  apply eq_univ_of_forall
  intro v
  have hsl : Tendsto (fun t : ℝ => t⁻¹ * infDist (x + t • v) s)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_apply, infDist_zero_of_mem hx,
      sub_zero, smul_eq_mul] using (hd.hasLineDerivAt v).tendsto_slope_zero_right
  choose p hps hpd using fun t : ℝ =>
    exists_mem_closure_infDist_eq_dist (show s.Nonempty from ⟨x, hx⟩) (x + t • v)
  let e : ℝ → EuclideanSpace ℝ (Fin d) := fun t => t⁻¹ • (p t - (x + t • v))
  have he : Tendsto e (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ hsl
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    apply le_of_eq
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
      ← dist_eq_norm, dist_comm, ← hpd t]
  have halg : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (p t - x) = e t + v := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hsplit : p t - x = (p t - (x + t • v)) + t • v := by abel
    rw [hsplit, smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hc : Tendsto (fun t : ℝ => t⁻¹ • (p t - x)) (𝓝[>] 0) (𝓝 v) := by
    have h := he.add (tendsto_const_nhds : Tendsto (fun _ : ℝ => v) (𝓝[>] 0) (𝓝 v))
    have halg' : (fun t : ℝ => t⁻¹ • (p t - x)) =ᶠ[𝓝[>] 0]
        (fun t => e t + v) := halg
    simpa only [zero_add] using h.congr' halg'.symm
  have hz : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp0 : Tendsto (fun t : ℝ => p t - x) (𝓝[>] 0) (𝓝 0) := by
    have h := hz.smul hc
    simp only [zero_smul] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hcone : v ∈ tangentConeAt ℝ (closure s) x := by
    apply mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t => t⁻¹)
      (fun t => p t - x) hp0 _ hc
    exact Eventually.of_forall fun t => by
      convert hps t using 1
      abel
  simpa only [tangentConeAt_closure] using hcone

theorem ae_uniqueDiffWithinAt_of_measurableSet {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    ∀ᵐ x ∂(volume.restrict s), UniqueDiffWithinAt ℝ s x := by
  filter_upwards [ae_restrict_of_ae
    ((Metric.lipschitz_infDist_pt s).ae_differentiableAt (μ := volume)),
    ae_restrict_mem hs] with x hdiff hx
  rw [uniqueDiffWithinAt_iff,
    tangentConeAt_eq_univ_of_differentiableAt_infDist hx hdiff]
  exact ⟨by simp, subset_closure hx⟩

end MeasureTheory
