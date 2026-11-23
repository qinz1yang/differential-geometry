module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

section BasicBody

set_option autoImplicit false

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis

theorem exists_lipschitzOn_with_not_lipschitzWith_two :
    ∃ f : ℝ → ℝ, LipschitzOnWith 2 f (Icc (0 : ℝ) 1) ∧ ¬ LipschitzWith 2 f := by
  refine ⟨fun x => x ^ 2, ?_, ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    have hfact : |x ^ 2 - y ^ 2| = |x - y| * |x + y| := by
      rw [← abs_mul]
      congr 1
      ring
    rw [hfact]
    have hsum : |x + y| ≤ 2 := by
      rw [abs_le]
      exact ⟨by linarith only [hx.1, hy.1], by linarith only [hx.2, hy.2]⟩
    calc |x - y| * |x + y| ≤ |x - y| * 2 :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = 2 * |x - y| := by ring
  · rw [lipschitzWith_iff_dist_le_mul]
    intro h
    have h3 := h 3 0
    rw [Real.dist_eq, Real.dist_eq] at h3
    norm_num at h3

end DifferentialGeometry.Analysis

namespace LipschitzOnWith

theorem of_abs_sub_le_mul_dist_add_dist
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X × Y → ℝ} {S : Set (X × Y)} {K : ℝ≥0}
    (h : ∀ x ∈ S, ∀ y ∈ S,
      |f x - f y| ≤ (K : ℝ) * (dist x.1 y.1 + dist x.2 y.2)) :
    LipschitzOnWith (2 * K) f S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change |f x - f y| ≤ ((2 * K : ℝ≥0) : ℝ) * dist x y
  rw [NNReal.coe_mul, NNReal.coe_ofNat, Prod.dist_eq]
  calc
    _ ≤ (K : ℝ) * (dist x.1 y.1 + dist x.2 y.2) := h x hx y hy
    _ ≤ (K : ℝ) * (max (dist x.1 y.1) (dist x.2 y.2) +
        max (dist x.1 y.1) (dist x.2 y.2)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (le_max_left _ _) (le_max_right _ _)) K.coe_nonneg
    _ = _ := by ring

end LipschitzOnWith

end

end BasicBody

set_option autoImplicit false

noncomputable section

open Set Function Filter Topology
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem abs_fderivWithin_le_of_lipschitz_convex {s : Set E} (hs : Convex ℝ s)
    (hs' : (interior s).Nonempty) {ψ : E → ℝ} {z₀ : E} (hz₀ : z₀ ∈ s)
    (hψ : ContDiffWithinAt ℝ 1 ψ s z₀) {V : Set E} (hV : V ∈ 𝓝[s] z₀) (A : E →L[ℝ] F)
    {C : ℝ} (hC : 0 ≤ C) (hlip : ∀ z ∈ V, ∀ z' ∈ V, |ψ z - ψ z'| ≤ C * ‖A (z - z')‖) (w : E) :
    |fderivWithin ℝ ψ s z₀ w| ≤ C * ‖A w‖ := by
  obtain ⟨u, hu, hz₀u, hCu⟩ := hψ.contDiffOn' le_rfl (by simp)
  rw [insert_eq_of_mem hz₀] at hCu
  have huniq : UniqueDiffOn ℝ (s ∩ u) := (uniqueDiffOn_convex hs hs').inter hu
  have hcont : ContinuousOn (fun z => fderivWithin ℝ ψ (s ∩ u) z) (s ∩ u) :=
    hCu.continuousOn_fderivWithin huniq le_rfl
  obtain ⟨O, hO, hz₀O, hOV⟩ := mem_nhdsWithin.mp hV
  have hTo : IsOpen (interior s ∩ (u ∩ O)) := isOpen_interior.inter (hu.inter hO)
  have hTsub : interior s ∩ (u ∩ O) ⊆ s ∩ u := fun z hz => ⟨interior_subset hz.1, hz.2.1⟩
  have hTV : ∀ z ∈ interior s ∩ (u ∩ O), z ∈ V := fun z hz => hOV ⟨hz.2.2, interior_subset hz.1⟩
  have hbound : ∀ z ∈ interior s ∩ (u ∩ O),
      |fderivWithin ℝ ψ (s ∩ u) z w| ≤ C * ‖A w‖ := by
    intro z hz
    have hn : s ∩ u ∈ 𝓝 z := inter_mem (mem_interior_iff_mem_nhds.mp hz.1) (hu.mem_nhds hz.2.1)
    have hd : DifferentiableAt ℝ ψ z :=
      ((hCu.differentiableOn one_ne_zero) z (hTsub hz)).differentiableAt hn
    rw [fderivWithin_of_mem_nhds hn]
    have hline : HasDerivAt (fun τ : ℝ => z + τ • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
    have hcomp : HasDerivAt (fun τ : ℝ => ψ (z + τ • w)) (fderiv ℝ ψ z w) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), z + τ • w ∈ interior s ∩ (u ∩ O) := by
      have hc : Continuous fun τ : ℝ => z + τ • w := by fun_prop
      exact hc.continuousAt.preimage_mem_nhds (by simpa using hTo.mem_nhds hz)
    have hle := hcomp.le_of_lip' (C := C * ‖A w‖) (by positivity) (by
      filter_upwards [hev] with τ hτ
      have h1 := hlip _ (hTV _ hτ) z (hTV z hz)
      have he : A (z + τ • w - z) = τ • A w := by
        rw [add_sub_cancel_left, map_smul]
      rw [he, norm_smul, Real.norm_eq_abs] at h1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, zero_smul, add_zero]
      calc |ψ (z + τ • w) - ψ z| ≤ C * (|τ| * ‖A w‖) := h1
        _ = C * ‖A w‖ * |τ| := by ring)
    simpa only [Real.norm_eq_abs] using hle
  have hclos : z₀ ∈ closure (interior s ∩ (u ∩ O)) := by
    have h1 : z₀ ∈ closure (interior s) := by
      rw [hs.closure_interior_eq_closure_of_nonempty_interior hs']
      exact subset_closure hz₀
    rw [mem_closure_iff_nhds] at h1 ⊢
    intro N hN
    obtain ⟨y, hy1, hy2⟩ :=
      h1 (N ∩ (u ∩ O)) (inter_mem hN ((hu.inter hO).mem_nhds ⟨hz₀u, hz₀O⟩))
    exact ⟨y, hy1.1, hy2, hy1.2⟩
  have hcw : ContinuousWithinAt (fun z => |fderivWithin ℝ ψ (s ∩ u) z w|)
      (interior s ∩ (u ∩ O)) z₀ :=
    (((hcont z₀ ⟨hz₀, hz₀u⟩).mono hTsub).clm_apply continuousWithinAt_const).abs
  have hfin := ContinuousWithinAt.closure_le hclos hcw continuousWithinAt_const hbound
  rwa [fderivWithin_inter (hu.mem_nhds hz₀u)] at hfin

end DifferentialGeometry.Analysis
