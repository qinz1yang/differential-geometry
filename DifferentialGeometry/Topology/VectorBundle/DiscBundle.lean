module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.VectorBundle.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Topology

namespace DifferentialGeometry.VectorBundle

theorem interior_closedDisc_eq_openDisc
    {B F : Type*} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : B → Type*} [TopologicalSpace (Bundle.TotalSpace F V)]
    [(b : B) → NormedAddCommGroup (V b)]
    [(b : B) → InnerProductSpace ℝ (V b)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    (hc : Continuous (fun z : Bundle.TotalSpace F V => ‖z.2‖))
    {T : ℝ} (hT : 0 < T) :
    interior {z : Bundle.TotalSpace F V | ‖z.2‖ ≤ T} =
      {z : Bundle.TotalSpace F V | ‖z.2‖ < T} := by
  apply Subset.antisymm
  · intro z hz
    have hzT' : z ∈ {z : Bundle.TotalSpace F V | ‖z.2‖ ≤ T} := interior_subset hz
    have hzT : ‖z.2‖ ≤ T := hzT'
    rcases hzT.lt_or_eq with h | h
    · exact h
    exfalso
    let γ : ℝ → Bundle.TotalSpace F V := fun s => ⟨z.proj, (1 + s) • z.2⟩
    have hγ' : Continuous (fun s : ℝ => (1 + s) • z.2) :=
      (continuous_const.add continuous_id).smul continuous_const
    have hγ : Continuous γ :=
      (FiberBundle.continuous_totalSpaceMk F V z.proj).comp hγ'
    have hγ0 : γ 0 = z := by
      change (⟨z.proj, (1 + 0 : ℝ) • z.2⟩ : Bundle.TotalSpace F V) = z
      rw [add_zero, one_smul]
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ interior {z : Bundle.TotalSpace F V | ‖z.2‖ ≤ T} :=
      hγ.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact isOpen_interior.mem_nhds hz)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hs : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    have hmem' : γ (δ / 2) ∈ {z : Bundle.TotalSpace F V | ‖z.2‖ ≤ T} := interior_subset (hball hs)
    have hmem : ‖(1 + δ / 2) • z.2‖ ≤ T := hmem'
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), h] at hmem
    nlinarith
  · exact interior_maximal (fun z (hz : ‖z.2‖ < T) => show ‖z.2‖ ≤ T from le_of_lt hz)
      (isOpen_lt hc continuous_const)

end DifferentialGeometry.VectorBundle
