import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Bounds
import DifferentialGeometry.Analysis.Sobolev.Euclidean.ChainRule.CompChainRuleK
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density
import DifferentialGeometry.Analysis.Calculus.Inverse.Univalent
import DifferentialGeometry.Analysis.Calculus.ContDiff.Support
import DifferentialGeometry.Analysis.Integration.Measure.ChangeOfVariables

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

noncomputable def wkpCompositionConstantOfBounds (d k : ℕ) (p : ℝ≥0∞) (M c : ℝ) : ℝ :=
  ((Finset.range (k + 1)).sum (fun j => (Fintype.card (Fin j → Fin d) : ℝ))) *
    ((k.factorial : ℝ) * (max M 1) ^ k) *
    ((1 / c) ^ (1 / p.toReal)) *
    ((k + 1 : ℕ) : ℝ)

private lemma wkpCompositionConstantOfBounds_pos
    {k : ℕ} {p : ℝ≥0∞} {M c : ℝ}
    (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞)) (hM : 0 < M) (hc : 0 < c) :
    0 < wkpCompositionConstantOfBounds d k p M c := by
  have hp_zero : p ≠ 0 := by
    intro hpz
    rw [hpz] at hp_one
    exact absurd hp_one (by norm_num)
  have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp_zero hp_top
  have h_inv_pos : 0 < 1 / c := by positivity
  have hKchg_pos : 0 < (1 / c) ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos h_inv_pos _
  unfold wkpCompositionConstantOfBounds
  have h_zero_in : (0 : ℕ) ∈ Finset.range (k + 1) :=
    Finset.mem_range.mpr (Nat.zero_lt_succ _)
  have h_at_zero : (Fintype.card (Fin 0 → Fin d) : ℝ) = 1 := by
    have h_card : Fintype.card (Fin 0 → Fin d) = 1 := by
      rw [Fintype.card_fun]
      simp
    exact_mod_cast h_card
  have h_card_pos : 0 < (Finset.range (k + 1)).sum
      (fun j => (Fintype.card (Fin j → Fin d) : ℝ)) := by
    have h_le := Finset.single_le_sum (s := Finset.range (k + 1))
      (f := fun j => (Fintype.card (Fin j → Fin d) : ℝ))
      (fun j _ => by positivity) h_zero_in
    rw [h_at_zero] at h_le
    linarith
  have hD_pos : 0 < max M 1 := lt_max_of_lt_right zero_lt_one
  have h_kfact_D_pos : 0 < (k.factorial : ℝ) * (max M 1) ^ k := by
    refine mul_pos ?_ ?_
    · exact_mod_cast Nat.factorial_pos k
    · exact pow_pos hD_pos k
  have h_k1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.zero_lt_succ k
  positivity

private lemma norm_iteratedFDeriv_comp_le_of_bounds
    {k : ℕ} {M : ℝ}
    {Φ : E → E} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hderiv : ∀ i ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ i Φ x‖ ≤ M)
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {n : ℕ} (hn : n ≤ k) (x : E) {C : ℝ}
    (hC : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i u (Φ x)‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun y => u (Φ y)) x‖ ≤
      n.factorial * C * (max M 1) ^ n := by
  classical
  set D := max M 1 with hD_def
  have hD_ge_one : 1 ≤ D := le_max_right _ _
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge_one
  have hΦ_smooth_top : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ := by
    simpa using hΦ
  have hu_smooth_top : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u := by
    simpa using hu
  have hn_le : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    have h1 : (n : ℕ∞) ≤ (⊤ : ℕ∞) := le_top
    exact_mod_cast h1
  have hfun_eq : (fun y => u (Φ y)) = (u ∘ Φ) := rfl
  rw [hfun_eq]
  have hΦ_iter : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i Φ x‖ ≤ D ^ i := by
    intro i hi1 hin
    have hi_le_k : i ≤ k := hin.trans hn
    have hbound := hderiv i hi_le_k x
    have hbnd' : ‖iteratedFDeriv ℝ i Φ x‖ ≤ D := hbound.trans (le_max_left _ _)
    rcases i with _ | i
    · exact (Nat.lt_irrefl 0 hi1).elim
    · have h_pow_mono : D ≤ D ^ (i + 1) := by
        have hpw : 1 ≤ D ^ i := one_le_pow₀ hD_ge_one
        calc D = D * 1 := by ring
          _ ≤ D * D ^ i := mul_le_mul_of_nonneg_left hpw (by linarith)
          _ = D ^ (i + 1) := by ring
      exact hbnd'.trans h_pow_mono
  exact norm_iteratedFDeriv_comp_le (𝕜 := ℝ)
    (g := u) (f := Φ) (n := n) (N := ((⊤ : ℕ∞) : WithTop ℕ∞))
    (x := x) hu_smooth_top hΦ_smooth_top hn_le
    (C := C) (D := D) (fun i hi => hC i hi) hΦ_iter

private lemma exists_cutoff_for_comp_of_bounds
    {Ω Ω' : Set E} (hΩ : IsOpen Ω)
    {Φ : E → E} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hinj : Set.InjOn Φ Ω) (hsurj : Φ '' Ω = Ω')
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Φ x).det ≠ 0)
    {ψ : E → ℝ} (hψ_compact : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ Ω') :
    ∃ (η : E → ℝ), ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Ω ∧ ∀ x ∈ Ω, η x * ψ (Φ x) = ψ (Φ x) := by
  classical
  obtain ⟨e, hsource, htarget, heq, _he_smooth, _he_inv_smooth⟩ :=
    DifferentialGeometry.Analysis.exists_smooth_openPartialHomeomorph_of_injOn_det_ne_zero
      hΩ hΦ.contDiffOn hinj hdet
  have hsupp_target : tsupport ψ ⊆ e.target := by
    rw [htarget, hsurj]
    exact hψ_support
  let K : Set E := e.symm '' tsupport ψ
  have hK_compact : IsCompact K :=
    hψ_compact.image_of_continuousOn (e.continuousOn_symm.mono hsupp_target)
  have hK_Ω : K ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← hsource]
    exact e.map_target (hsupp_target hy)
  obtain ⟨δ, η, _hδ_pos, _hδ_subset, hη_smooth, hη_compact, _hη_range, hη_one, hη_support⟩ :=
    exists_smooth_cutoff_with_neighborhood (d := d) hK_compact hΩ hK_Ω
  refine ⟨η, hη_smooth, hη_compact, hη_support, ?_⟩
  intro x hx
  by_cases hxK : x ∈ K
  · have hx_cthick : x ∈ Metric.cthickening δ K :=
      Metric.self_subset_cthickening K hxK
    rw [hη_one x hx_cthick, one_mul]
  · have hψ_zero : ψ (Φ x) = 0 := by
      by_contra hne
      have hΦx_support : Φ x ∈ Function.support ψ := hne
      have hΦx_tsupport : Φ x ∈ tsupport ψ := subset_tsupport ψ hΦx_support
      have hxK' : x ∈ K := by
        refine ⟨Φ x, hΦx_tsupport, ?_⟩
        rw [← heq]
        exact e.left_inv (hsource ▸ hx)
      exact hxK hxK'
    rw [hψ_zero, mul_zero]


private lemma memWkp_comp_smooth_compactSupport_of_bounds
    {Ω Ω' : Set E} (hΩ : IsOpen Ω)
    {Φ : E → E} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hinj : Set.InjOn Φ Ω) (hsurj : Φ '' Ω = Ω')
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Φ x).det ≠ 0)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (k : ℕ)
    {ψ : E → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_compact : HasCompactSupport ψ) (hψ_support : tsupport ψ ⊆ Ω') :
    MemWkp (d := d) k p (fun x => ψ (Φ x)) Ω := by
  classical
  obtain ⟨η, hη_smooth, hη_compact, hη_support, hη_eq⟩ :=
    exists_cutoff_for_comp_of_bounds hΩ hΦ hinj hsurj hdet hψ_compact hψ_support
  let g : E → ℝ := fun x => η x * ψ (Φ x)
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    hη_smooth.mul (hψ_smooth.comp hΦ)
  have hg_compact : HasCompactSupport g :=
    HasCompactSupport.mul_right hη_compact
  have hg_support : tsupport g ⊆ Ω :=
    (tsupport_mul_subset_left (f := η) (g := fun x => ψ (Φ x))).trans hη_support
  have hg_mem : MemWkp (d := d) k p g Ω :=
    MemWkp_of_smooth_compactSupport (d := d) hΩ hg_smooth hg_compact hg_support hp k
  have h_ae : (fun x => ψ (Φ x)) =ᵐ[volume.restrict Ω] g := by
    refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
    refine Eventually.of_forall ?_
    intro x hx
    exact (hη_eq x hx).symm
  exact (MemWkp_congr_ae (d := d) hp hΩ h_ae).mpr hg_mem


private lemma norm_iteratedFDeriv_comp_le_sum_of_bounds
    {k : ℕ} {M : ℝ}
    {Φ : E → E} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hderiv : ∀ i ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ i Φ x‖ ≤ M)
    {ψ : E → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {j : ℕ} (hj : j ≤ k) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y => ψ (Φ y)) x‖ ≤
      j.factorial * (max M 1) ^ j *
        ∑ n ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ n ψ (Φ x)‖ := by
  classical
  set C : ℝ := ∑ n ∈ Finset.range (j + 1),
      ‖iteratedFDeriv ℝ n ψ (Φ x)‖ with hC_def
  have hC_bound : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i ψ (Φ x)‖ ≤ C := by
    intro i hi
    have hi_mem : i ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    exact Finset.single_le_sum
      (f := fun n => ‖iteratedFDeriv ℝ n ψ (Φ x)‖)
      (fun n _ => norm_nonneg _) hi_mem
  have h := norm_iteratedFDeriv_comp_le_of_bounds hΦ hderiv hψ_smooth hj x (C := C) hC_bound
  have h_rearrange : (j.factorial : ℝ) * C * (max M 1) ^ j =
      j.factorial * (max M 1) ^ j * C := by ring
  rw [h_rearrange] at h
  exact h

private lemma norm_iterClassicalPartial_comp_le_uniform_of_bounds
    {k : ℕ} {M : ℝ}
    {Φ : E → E} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hderiv : ∀ i ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ i Φ x‖ ≤ M)
    {ψ : E → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∀ (j : ℕ) (β : Fin j → Fin d), j ≤ k → ∀ x : E,
      ‖iterClassicalPartial (d := d) j β (fun y => ψ (Φ y)) x‖ ≤
        (k.factorial : ℝ) * (max M 1) ^ k *
          ∑ n ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ n ψ (Φ x)‖ := by
  classical
  intro j β hj x
  have hcomp_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => ψ (Φ y)) :=
    hψ_smooth.comp hΦ
  have h1 := norm_iterClassicalPartial_le_iteratedFDeriv (d := d) j β hcomp_smooth x
  have h2 := norm_iteratedFDeriv_comp_le_sum_of_bounds hΦ hderiv hψ_smooth hj x
  have h3 := h1.trans h2
  set D : ℝ := max M 1 with hD_def
  have hD_ge_1 : 1 ≤ D := le_max_right _ _
  have hD_nonneg : 0 ≤ D := (lt_of_lt_of_le zero_lt_one hD_ge_1).le
  have h_fact_le : (j.factorial : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hj
  have h_pow_le : D ^ j ≤ D ^ k := pow_le_pow_right₀ hD_ge_1 hj
  have h_inner_sum_le :
      ∑ n ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ n ψ (Φ x)‖ ≤
      ∑ n ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ n ψ (Φ x)‖ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      rw [Finset.mem_range] at hn ⊢
      omega
    · intro _ _ _
      exact norm_nonneg _
  have h_pow_nn : (0 : ℝ) ≤ D ^ j := pow_nonneg hD_nonneg j
  have h_sum_inner_nn : (0 : ℝ) ≤
      ∑ n ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ n ψ (Φ x)‖ :=
    Finset.sum_nonneg (fun n _ => norm_nonneg _)
  have h_left_le :
      (j.factorial : ℝ) * D ^ j ≤ (k.factorial : ℝ) * D ^ k := by
    have h_step : (j.factorial : ℝ) * D ^ j ≤ (k.factorial : ℝ) * D ^ j :=
      mul_le_mul_of_nonneg_right h_fact_le h_pow_nn
    refine h_step.trans ?_
    have h_kf_nn : (0 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.zero_le _
    exact mul_le_mul_of_nonneg_left h_pow_le h_kf_nn
  refine h3.trans ?_
  have h_left_step : (j.factorial : ℝ) * D ^ j *
      ∑ n ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ n ψ (Φ x)‖ ≤
      (k.factorial : ℝ) * D ^ k *
        ∑ n ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ n ψ (Φ x)‖ :=
    mul_le_mul_of_nonneg_right h_left_le h_sum_inner_nn
  refine h_left_step.trans ?_
  have h_outer_nn : (0 : ℝ) ≤ (k.factorial : ℝ) * D ^ k := by
    have h_kf_nn : (0 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.zero_le _
    exact mul_nonneg h_kf_nn (pow_nonneg hD_nonneg k)
  exact mul_le_mul_of_nonneg_left h_inner_sum_le h_outer_nn

private lemma iterClassicalPartial_eqOn_of_eqOn_open
    {Ω : Set E} (hΩ_open : IsOpen Ω) :
    ∀ (j : ℕ) (β : Fin j → Fin d) {g h : E → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) g → ContDiff ℝ (⊤ : ℕ∞) h →
      Set.EqOn g h Ω →
      Set.EqOn (iterClassicalPartial (d := d) j β g)
        (iterClassicalPartial (d := d) j β h) Ω := by
  intro j
  induction j with
  | zero =>
      intro β g h _ _ hgh x hx
      simpa [iterClassicalPartial_zero] using hgh hx
  | succ j ih =>
      intro β g h hg_smooth hh_smooth hgh x hx
      rw [iterClassicalPartial_succ, iterClassicalPartial_succ]
      have h_partial_eqOn :
          Set.EqOn (fun y => (fderiv ℝ g y) (EuclideanSpace.single (β 0) 1))
            (fun y => (fderiv ℝ h y) (EuclideanSpace.single (β 0) 1)) Ω := by
        intro y hy
        have hy_eq : g =ᶠ[𝓝 y] h := by
          rw [Filter.eventuallyEq_iff_exists_mem]
          exact ⟨Ω, hΩ_open.mem_nhds hy, hgh⟩
        have hfd : fderiv ℝ g y = fderiv ℝ h y := hy_eq.fderiv_eq
        simp [hfd]
      have h_inner_g_smooth : ContDiff ℝ (⊤ : ℕ∞)
          (fun y => (fderiv ℝ g y) (EuclideanSpace.single (β 0) 1)) :=
        (hg_smooth.fderiv_right (m := (⊤ : ℕ∞))
          (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).clm_apply
            contDiff_const
      have h_inner_h_smooth : ContDiff ℝ (⊤ : ℕ∞)
          (fun y => (fderiv ℝ h y) (EuclideanSpace.single (β 0) 1)) :=
        (hh_smooth.fderiv_right (m := (⊤ : ℕ∞))
          (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).clm_apply
            contDiff_const
      exact ih (fun i : Fin j => β i.succ)
        h_inner_g_smooth h_inner_h_smooth h_partial_eqOn hx

private lemma iterWeakPartial_comp_smooth_ae_eq_iterClassicalPartial_of_bounds
    {Ω Ω' : Set E} (hΩ : IsOpen Ω)
    {Φ : E → E} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hinj : Set.InjOn Φ Ω) (hsurj : Φ '' Ω = Ω')
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Φ x).det ≠ 0)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    (j : ℕ) (β : Fin j → Fin d)
    {ψ : E → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_compact : HasCompactSupport ψ) (hψ_support : tsupport ψ ⊆ Ω') :
    iterWeakPartial (d := d) p j β (fun x => ψ (Φ x)) Ω
      =ᵐ[volume.restrict Ω]
      iterClassicalPartial (d := d) j β (fun x => ψ (Φ x)) := by
  classical
  obtain ⟨η, hη_smooth, hη_compact, hη_support, hη_eq⟩ :=
    exists_cutoff_for_comp_of_bounds hΩ hΦ hinj hsurj hdet hψ_compact hψ_support
  let g : E → ℝ := fun x => η x * ψ (Φ x)
  let comp_smooth : E → ℝ := fun x => ψ (Φ x)
  have hcomp_smooth_smooth : ContDiff ℝ (⊤ : ℕ∞) comp_smooth :=
    hψ_smooth.comp hΦ
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    hη_smooth.mul hcomp_smooth_smooth
  have hg_compact : HasCompactSupport g :=
    HasCompactSupport.mul_right hη_compact
  have hg_support : tsupport g ⊆ Ω :=
    (tsupport_mul_subset_left (f := η) (g := comp_smooth)).trans hη_support
  have h_g_ae :=
    iterWeakPartial_smooth_ae_eq_iterClassicalPartial (d := d) hp_one hΩ j β
      hg_smooth hg_compact hg_support
  have h_comp_ae_g : comp_smooth =ᵐ[volume.restrict Ω] g := by
    refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
    refine Eventually.of_forall ?_
    intro x hx
    exact (hη_eq x hx).symm
  have h_weak_ae :=
    iterWeakPartial_ae_congr (d := d) hp_one hΩ j β h_comp_ae_g
  have h_classical_eqOn :
      Set.EqOn (iterClassicalPartial (d := d) j β g)
        (iterClassicalPartial (d := d) j β comp_smooth) Ω := by
    have h_g_eqOn_comp : Set.EqOn g comp_smooth Ω := by
      intro x hx
      exact hη_eq x hx
    exact iterClassicalPartial_eqOn_of_eqOn_open (d := d) hΩ j β
      hg_smooth hcomp_smooth_smooth h_g_eqOn_comp
  refine h_weak_ae.trans (h_g_ae.trans ?_)
  refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
  refine Eventually.of_forall ?_
  intro x hx
  exact h_classical_eqOn hx

private lemma eLpNorm_iterWeakPartial_comp_le_of_bounds
    {Ω Ω' : Set E} (hΩ : IsOpen Ω)
    {k : ℕ} {M : ℝ}
    {Φ : E → E} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hderiv : ∀ i ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ i Φ x‖ ≤ M)
    (hinj : Set.InjOn Φ Ω) (hsurj : Φ '' Ω = Ω')
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Φ x).det ≠ 0)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {ψ : E → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_compact : HasCompactSupport ψ) (hψ_support : tsupport ψ ⊆ Ω')
    (j : ℕ) (β : Fin j → Fin d) (hj : j ≤ k) :
    eLpNorm
        (iterWeakPartial (d := d) p j β (fun x => ψ (Φ x)) Ω) p
        (volume.restrict Ω) ≤
      ENNReal.ofReal ((k.factorial : ℝ) * (max M 1) ^ k) *
        ∑ n ∈ Finset.range (k + 1),
          eLpNorm
            (fun x => ‖iteratedFDeriv ℝ n ψ (Φ x)‖) p
            (volume.restrict Ω) := by
  classical
  have h_eq := iterWeakPartial_comp_smooth_ae_eq_iterClassicalPartial_of_bounds
    hΩ hΦ hinj hsurj hdet hp_one j β hψ_smooth hψ_compact hψ_support
  rw [eLpNorm_congr_ae h_eq]
  have h_pt := norm_iterClassicalPartial_comp_le_uniform_of_bounds
    (d := d) hΦ hderiv hψ_smooth j β hj
  set D := max M 1 with hD_def
  set Const : ℝ := (k.factorial : ℝ) * D ^ k with hConst_def
  have hConst_nonneg : 0 ≤ Const := by
    refine mul_nonneg ?_ ?_
    · exact_mod_cast Nat.zero_le _
    · exact pow_nonneg
        (lt_of_lt_of_le zero_lt_one (le_max_right M 1)).le k
  have h_eLp_le :
      eLpNorm (iterClassicalPartial (d := d) j β
          (fun x => ψ (Φ x))) p (volume.restrict Ω) ≤
        eLpNorm (fun x => Const *
          ∑ n ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ n ψ (Φ x)‖) p
          (volume.restrict Ω) := by
    refine eLpNorm_mono_ae
      (contDiff_iterClassicalPartial j β (hψ_smooth.comp hΦ)).continuous.aestronglyMeasurable ?_
    refine Eventually.of_forall ?_
    intro x
    have h_rhs_nonneg : 0 ≤ Const *
        ∑ n ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ n ψ (Φ x)‖ := by
      refine mul_nonneg hConst_nonneg ?_
      exact Finset.sum_nonneg (fun n _ => norm_nonneg _)
    rw [Real.norm_eq_abs (Const * _)]
    rw [abs_of_nonneg h_rhs_nonneg]
    exact (h_pt x).trans_eq rfl
  refine h_eLp_le.trans ?_
  have h_smul_eq : (fun x => Const *
      ∑ n ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ n ψ (Φ x)‖) =
      (Const : ℝ) • (fun x => ∑ n ∈ Finset.range (k + 1),
        ‖iteratedFDeriv ℝ n ψ (Φ x)‖) := by
    funext x
    simp [Pi.smul_apply, smul_eq_mul]
  rw [h_smul_eq, eLpNorm_const_smul]
  have hConst_norm : (‖Const‖ₑ : ℝ≥0∞) = ENNReal.ofReal Const :=
    Real.enorm_of_nonneg hConst_nonneg
  rw [hConst_norm]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le)
  have h_pointwise_eq : (fun x => ∑ n ∈ Finset.range (k + 1),
        ‖iteratedFDeriv ℝ n ψ (Φ x)‖) =
      ∑ n ∈ Finset.range (k + 1),
        (fun x => ‖iteratedFDeriv ℝ n ψ (Φ x)‖) := by
    funext x
    rw [Finset.sum_apply]
  rw [h_pointwise_eq]
  exact eLpNorm_sum_le hp_one

private lemma eLpNorm_iteratedFDeriv_comp_le_of_bounds
    {Ω Ω' : Set E} (hΩ : IsOpen Ω)
    {Φ : E → E} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hinj : Set.InjOn Φ Ω) (hsurj : Φ '' Ω = Ω')
    {c : ℝ} (hc : 0 < c)
    (hdet_lower : ∀ x ∈ Ω, c ≤ |(fderiv ℝ Φ x).det|)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    {ψ : E → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ) (n : ℕ) :
    eLpNorm (fun x => ‖iteratedFDeriv ℝ n ψ (Φ x)‖) p
        (volume.restrict Ω) ≤
      ENNReal.ofReal ((1 / c) ^ (1 / p.toReal)) *
      eLpNorm (fun y => ‖iteratedFDeriv ℝ n ψ y‖) p (volume.restrict Ω') := by
  refine DifferentialGeometry.Integral.Measure.eLpNorm_comp_le_of_jacobian_lower_bound
    (d := d) (p := p) hp_one hp_top hΩ
    (Phi := Φ) ?_ ?_ hinj hc hdet_lower
    (fun y => ‖iteratedFDeriv ℝ n ψ y‖) ?_
  · have hle : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
    exact (hΦ.of_le hle).contDiffOn
  · intro x hx
    rw [← hsurj]
    exact Set.mem_image_of_mem Φ hx
  · exact ((hψ_smooth.continuous_iteratedFDeriv
      (m := n) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).norm).aestronglyMeasurable

private lemma isOpen_image_of_injOn_det_ne_zero
    {Ω : Set E} (hΩ : IsOpen Ω)
    {Φ : E → E} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hinj : Set.InjOn Φ Ω) (hdet : ∀ x ∈ Ω, (fderiv ℝ Φ x).det ≠ 0) :
    IsOpen (Φ '' Ω) := by
  obtain ⟨e, _hsource, htarget, _heq, _he_smooth, _he_inv_smooth⟩ :=
    DifferentialGeometry.Analysis.exists_smooth_openPartialHomeomorph_of_injOn_det_ne_zero
      hΩ hΦ.contDiffOn hinj hdet
  rw [← htarget]
  exact e.open_target


theorem wkpNorm_comp_smooth_le_of_bounds
    {Ω Ω' : Set E} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    {k : ℕ} {M c : ℝ} (hM : 0 < M) (hc : 0 < c)
    {Φ : E → E} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hderiv : ∀ i ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ i Φ x‖ ≤ M)
    (hinj : Set.InjOn Φ Ω) (hsurj : Φ '' Ω = Ω')
    (hdet : ∀ x ∈ Ω, c ≤ |(fderiv ℝ Φ x).det|)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    {ψ : E → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_compact : HasCompactSupport ψ) (hψ_support : tsupport ψ ⊆ Ω') :
    iteratedWeakSobolevNorm (d := d) k p (fun x => ψ (Φ x)) Ω ≤
      ENNReal.ofReal (wkpCompositionConstantOfBounds d k p M c) *
        iteratedWeakSobolevNorm (d := d) k p ψ Ω' := by
  classical
  set D : ℝ := max M 1 with hD_def
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hD_ge_one : 1 ≤ D := le_max_right M 1
  set Comp_const : ℝ := (k.factorial : ℝ) * D ^ k with hComp_const_def
  have hComp_const_nonneg : 0 ≤ Comp_const :=
    mul_nonneg (by exact_mod_cast Nat.zero_le _)
      (pow_nonneg (lt_of_lt_of_le zero_lt_one hD_ge_one).le k)
  set Kchg : ℝ := (1 / c) ^ (1 / p.toReal) with hKchg_def
  have hKchg_nonneg : 0 ≤ Kchg := by
    have h_inv_pos : 0 < 1 / c := by positivity
    exact (Real.rpow_pos_of_pos h_inv_pos _).le
  set CardSum : ℝ := (Finset.range (k + 1)).sum
    (fun j => (Fintype.card (Fin j → Fin d) : ℝ)) with hCardSum_def
  have hCardSum_nn : 0 ≤ CardSum :=
    Finset.sum_nonneg (fun j _ => by exact_mod_cast Nat.zero_le _)
  have hdet_ne : ∀ x ∈ Ω, (fderiv ℝ Φ x).det ≠ 0 := by
    intro x hx hzero
    have hle := hdet x hx
    rw [hzero, abs_zero] at hle
    linarith
  unfold iteratedWeakSobolevNorm
  have h_each_jβ : ∀ j ∈ Finset.range (k + 1), ∀ β : Fin j → Fin d,
      eLpNorm
          (iterWeakPartial (d := d) p j β (fun x => ψ (Φ x)) Ω) p
          (volume.restrict Ω) ≤
        ENNReal.ofReal Comp_const * ENNReal.ofReal Kchg *
          iteratedWeakSobolevNorm (d := d) k p ψ Ω' := by
    intro j hj β
    have hjk : j ≤ k := by rw [Finset.mem_range] at hj; omega
    have h1 := eLpNorm_iterWeakPartial_comp_le_of_bounds
      (d := d) hΩ hΦ hderiv hinj hsurj hdet_ne hp_one
      hψ_smooth hψ_compact hψ_support j β hjk
    have h_per_n : ∀ n,
        eLpNorm (fun x => ‖iteratedFDeriv ℝ n ψ (Φ x)‖) p
            (volume.restrict Ω) ≤
          ENNReal.ofReal Kchg *
            eLpNorm (fun y => ‖iteratedFDeriv ℝ n ψ y‖) p
              (volume.restrict Ω') := fun n =>
      eLpNorm_iteratedFDeriv_comp_le_of_bounds
        (d := d) hΩ hΦ hinj hsurj hc hdet hp_one hp_top hψ_smooth n
    have h_sum_le_chg :
        ∑ n ∈ Finset.range (k + 1),
          eLpNorm (fun x => ‖iteratedFDeriv ℝ n ψ (Φ x)‖) p
            (volume.restrict Ω) ≤
          ENNReal.ofReal Kchg *
            ∑ n ∈ Finset.range (k + 1),
              eLpNorm (fun y => ‖iteratedFDeriv ℝ n ψ y‖) p
                (volume.restrict Ω') := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun n _ => h_per_n n)
    have h_iter_le := eLpNorm_iteratedFDeriv_le_wkpNorm
      (d := d) hΩ' hp_one k hψ_smooth hψ_compact hψ_support
    refine h1.trans ?_
    refine (mul_le_mul_of_nonneg_left h_sum_le_chg (zero_le)).trans ?_
    have h_step :
        ENNReal.ofReal Comp_const *
          (ENNReal.ofReal Kchg *
            ∑ n ∈ Finset.range (k + 1),
              eLpNorm (fun y => ‖iteratedFDeriv ℝ n ψ y‖) p
                (volume.restrict Ω')) ≤
          ENNReal.ofReal Comp_const *
            (ENNReal.ofReal Kchg * iteratedWeakSobolevNorm (d := d) k p ψ Ω') := by
      gcongr
    refine h_step.trans ?_
    rw [show ENNReal.ofReal Comp_const *
        (ENNReal.ofReal Kchg * iteratedWeakSobolevNorm (d := d) k p ψ Ω') =
        ENNReal.ofReal Comp_const * ENNReal.ofReal Kchg *
          iteratedWeakSobolevNorm (d := d) k p ψ Ω' from by ring]
  have h_outer :
      ∑ j ∈ Finset.range (k + 1),
        ∑ β : Fin j → Fin d,
          eLpNorm
            (iterWeakPartial (d := d) p j β (fun x => ψ (Φ x)) Ω) p
            (volume.restrict Ω) ≤
        ∑ j ∈ Finset.range (k + 1),
          ∑ _β : Fin j → Fin d,
            (ENNReal.ofReal Comp_const * ENNReal.ofReal Kchg *
              iteratedWeakSobolevNorm (d := d) k p ψ Ω') := by
    refine Finset.sum_le_sum ?_
    intro j hj
    refine Finset.sum_le_sum ?_
    intro β _
    exact h_each_jβ j hj β
  refine h_outer.trans ?_
  have h_inner_const : ∀ j ∈ Finset.range (k + 1),
      (∑ _β : Fin j → Fin d,
          (ENNReal.ofReal Comp_const * ENNReal.ofReal Kchg *
            iteratedWeakSobolevNorm (d := d) k p ψ Ω')) =
        (Fintype.card (Fin j → Fin d) : ℝ≥0∞) *
          (ENNReal.ofReal Comp_const * ENNReal.ofReal Kchg *
            iteratedWeakSobolevNorm (d := d) k p ψ Ω') := by
    intro j _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_congr rfl h_inner_const]
  rw [← Finset.sum_mul]
  have h_card_sum_eq :
      (∑ j ∈ Finset.range (k + 1),
          (Fintype.card (Fin j → Fin d) : ℝ≥0∞)) =
        ENNReal.ofReal CardSum := by
    rw [hCardSum_def]
    rw [show ((Finset.range (k + 1)).sum
          (fun j => (Fintype.card (Fin j → Fin d) : ℝ))) =
        ∑ j ∈ Finset.range (k + 1),
          (Fintype.card (Fin j → Fin d) : ℝ) from rfl]
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun j _ => by exact_mod_cast Nat.zero_le _)]
    refine Finset.sum_congr rfl ?_
    intro j _
    exact (ENNReal.ofReal_natCast _).symm
  rw [h_card_sum_eq]
  have h_wc : wkpCompositionConstantOfBounds d k p M c =
      CardSum * Comp_const * Kchg * ((k + 1 : ℕ) : ℝ) := rfl
  rw [h_wc]
  have hk1_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.zero_le _
  have h_combine :
      ENNReal.ofReal (CardSum * Comp_const * Kchg * ((k + 1 : ℕ) : ℝ)) =
      ENNReal.ofReal CardSum * ENNReal.ofReal Comp_const *
        ENNReal.ofReal Kchg * ENNReal.ofReal ((k + 1 : ℕ) : ℝ) := by
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ CardSum * Comp_const * Kchg)]
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ CardSum * Comp_const)]
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ CardSum)]
  rw [h_combine]
  have h_LHS_eq :
      ENNReal.ofReal CardSum *
        (ENNReal.ofReal Comp_const * ENNReal.ofReal Kchg *
          iteratedWeakSobolevNorm (d := d) k p ψ Ω') =
      ENNReal.ofReal CardSum * ENNReal.ofReal Comp_const *
        ENNReal.ofReal Kchg * iteratedWeakSobolevNorm (d := d) k p ψ Ω' := by ring
  rw [h_LHS_eq]
  have h_k1_ennreal : ENNReal.ofReal ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ≥0∞) :=
    ENNReal.ofReal_natCast (k + 1)
  rw [h_k1_ennreal]
  have h_one_le : (1 : ℝ≥0∞) ≤ ((k + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero k)
  set A := ENNReal.ofReal CardSum * ENNReal.ofReal Comp_const *
    ENNReal.ofReal Kchg with hA_def
  set W := iteratedWeakSobolevNorm (d := d) k p ψ Ω' with hW_def
  change A * W ≤ A * ((k + 1 : ℕ) : ℝ≥0∞) * W
  calc A * W = A * 1 * W := by ring
    _ ≤ A * ((k + 1 : ℕ) : ℝ≥0∞) * W := by gcongr

private lemma eLpNorm_comp_le_of_bounds
    {Ω Ω' : Set E} (hΩ : IsOpen Ω)
    {Φ : E → E} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hinj : Set.InjOn Φ Ω) (hsurj : Φ '' Ω = Ω')
    {c : ℝ} (hc : 0 < c)
    (hdet : ∀ x ∈ Ω, c ≤ |(fderiv ℝ Φ x).det|)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    (f : E → ℝ) (hf : AEStronglyMeasurable f (volume.restrict Ω')) :
    eLpNorm (fun x => f (Φ x)) p (volume.restrict Ω) ≤
      ENNReal.ofReal ((1 / c) ^ (1 / p.toReal)) *
        eLpNorm f p (volume.restrict Ω') := by
  have hle : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  refine DifferentialGeometry.Integral.Measure.eLpNorm_comp_le_of_jacobian_lower_bound
    (d := d) (p := p) hp_one hp_top hΩ (Phi := Φ)
    (hΦ.of_le hle).contDiffOn ?_ hinj hc hdet f hf
  · intro x hx
    rw [← hsurj]
    exact Set.mem_image_of_mem Φ hx

private lemma quasiMeasurePreserving_of_bounds
    {Ω Ω' : Set E} (hΩ : IsOpen Ω)
    {Φ : E → E} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hinj : Set.InjOn Φ Ω) (hsurj : Φ '' Ω = Ω')
    {c : ℝ} (hc : 0 < c)
    (hdet : ∀ x ∈ Ω, c ≤ |(fderiv ℝ Φ x).det|) :
    Measure.QuasiMeasurePreserving Φ (volume.restrict Ω) (volume.restrict Ω') := by
  have hle : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  exact DifferentialGeometry.Integral.Measure.quasiMeasurePreserving_of_jacobian_lower_bound
    (d := d) hΩ (hΦ.of_le hle).contDiffOn hΦ.continuous.measurable
    (by intro x hx; rw [← hsurj]; exact Set.mem_image_of_mem Φ hx)
    hinj hc hdet

theorem wkpNorm_comp_le_of_bounded_derivatives_with_constant
    {Ω Ω' : Set E} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    {k : ℕ} {M c : ℝ} (hM : 0 < M) (hc : 0 < c)
    {Φ : E → E} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hderiv : ∀ i ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ i Φ x‖ ≤ M)
    (hinj : Set.InjOn Φ Ω) (hsurj : Φ '' Ω = Ω')
    (hdet : ∀ x ∈ Ω, c ≤ |(fderiv ℝ Φ x).det|)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    {u : E → ℝ} (hu : MemWkp (d := d) k p u Ω')
    (hu_compactSupport : HasCompactSupport u)
    (hu_support : tsupport u ⊆ Ω') :
    MemWkp (d := d) k p (fun x => u (Φ x)) Ω ∧
      iteratedWeakSobolevNorm (d := d) k p (fun x => u (Φ x)) Ω ≤
        ENNReal.ofReal (wkpCompositionConstantOfBounds d k p M c) *
          iteratedWeakSobolevNorm (d := d) k p u Ω' := by
  classical
  have hdet_ne : ∀ x ∈ Ω, (fderiv ℝ Φ x).det ≠ 0 := by
    intro x hx hzero
    have hle := hdet x hx
    rw [hzero, abs_zero] at hle
    linarith
  have hqmp : Measure.QuasiMeasurePreserving Φ (volume.restrict Ω) (volume.restrict Ω') :=
    quasiMeasurePreserving_of_bounds hΩ hΦ hinj hsurj hc hdet
  set K_const : ℝ := wkpCompositionConstantOfBounds d k p M c with hK_def
  have hK_pos : 0 < K_const := by
    have hp_zero : p ≠ 0 := by
      intro hpz; rw [hpz] at hp_one
      exact absurd hp_one (by norm_num)
    have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp_zero hp_top
    have hjLB_pos : 0 < c := hc
    have hjLB_inv_pos : 0 < 1 / c := by positivity
    have hKchg_pos : 0 < (1 / c) ^ (1 / p.toReal) :=
      Real.rpow_pos_of_pos hjLB_inv_pos _
    rw [hK_def]
    unfold wkpCompositionConstantOfBounds
    have h_zero_in : (0 : ℕ) ∈ Finset.range (k + 1) :=
      Finset.mem_range.mpr (Nat.zero_lt_succ _)
    have h_at_zero : (Fintype.card (Fin 0 → Fin d) : ℝ) = 1 := by
      have h_card : Fintype.card (Fin 0 → Fin d) = 1 := by
        rw [Fintype.card_fun]; simp
      exact_mod_cast h_card
    have h_card_pos : 0 < (Finset.range (k + 1)).sum
        (fun j => (Fintype.card (Fin j → Fin d) : ℝ)) := by
      have h_le := Finset.single_le_sum (s := Finset.range (k + 1))
        (f := fun j => (Fintype.card (Fin j → Fin d) : ℝ))
        (fun j _ => by positivity) h_zero_in
      rw [h_at_zero] at h_le
      linarith
    have h_kfact_D_pos : 0 < (k.factorial : ℝ) * (max M 1) ^ k := by
      refine mul_pos ?_ ?_
      · exact_mod_cast Nat.factorial_pos k
      · exact pow_pos (lt_max_of_lt_right zero_lt_one) k
    have h_k1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.zero_lt_succ k
    positivity
  have hK_nonneg : 0 ≤ K_const := hK_pos.le
  have h_approx : ∀ n : ℕ, ∃ ψ : E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω' ∧
      iteratedWeakSobolevNorm (d := d) k p (fun x => u x - ψ x) Ω' ≤
        ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) := by
    intro n
    have h_pos : 0 < (1 : ℝ) / (n + 1 : ℝ) := by positivity
    exact MemWkp.exists_smooth_compactSupport_approx
      (d := d) hΩ' k p hp_one hp_top hu hu_compactSupport hu_support _ h_pos
  let ψ : ℕ → E → ℝ := fun n => (h_approx n).choose
  have hψ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n) := fun n =>
    (h_approx n).choose_spec.1
  have hψ_compact : ∀ n, HasCompactSupport (ψ n) := fun n =>
    (h_approx n).choose_spec.2.1
  have hψ_support : ∀ n, tsupport (ψ n) ⊆ Ω' := fun n =>
    (h_approx n).choose_spec.2.2.1
  have hψ_close : ∀ n,
      iteratedWeakSobolevNorm (d := d) k p (fun x => u x - ψ n x) Ω' ≤
        ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) := fun n =>
    (h_approx n).choose_spec.2.2.2
  have hψ_mem : ∀ n, MemWkp (d := d) k p (ψ n) Ω' := fun n =>
    MemWkp_of_smooth_compactSupport (d := d) hΩ' (hψ_smooth n) (hψ_compact n)
      (hψ_support n) hp_one k
  have hψ_comp_mem : ∀ n, MemWkp (d := d) k p (fun x => ψ n (Φ x)) Ω :=
    fun n => memWkp_comp_smooth_compactSupport_of_bounds hΩ hΦ hinj hsurj hdet_ne hp_one k (hψ_smooth n) (hψ_compact n) (hψ_support n)
  have h_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      iteratedWeakSobolevNorm (d := d) k p
        (fun x => (ψ m (Φ x)) - (ψ n (Φ x))) Ω ≤
        ENNReal.ofReal ε := by
    intro ε hε
    have hε_K_pos : 0 < ε / (2 * K_const) := by positivity
    obtain ⟨N0, hN0_real⟩ := exists_nat_gt (1 / (ε / (2 * K_const)) - 1)
    have hN1_pos : (0 : ℝ) < (N0 : ℝ) + 1 := by
      have : 0 < 1 / (ε / (2 * K_const)) := by positivity
      linarith
    have hN0_inv : (1 : ℝ) / (N0 + 1 : ℝ) ≤ ε / (2 * K_const) := by
      rw [div_le_iff₀ hN1_pos]
      have h1 : (1 : ℝ) = (ε / (2 * K_const)) * (1 / (ε / (2 * K_const))) := by
        rw [mul_one_div, div_self hε_K_pos.ne']
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ hε_K_pos.le
      linarith
    refine ⟨N0, ?_⟩
    intro m n hm hn
    let δ : E → ℝ := fun x => ψ m x - ψ n x
    have hδ_smooth : ContDiff ℝ (⊤ : ℕ∞) δ := (hψ_smooth m).sub (hψ_smooth n)
    have hδ_compact : HasCompactSupport δ := (hψ_compact m).sub (hψ_compact n)
    have hδ_support : tsupport δ ⊆ Ω' := by
      have h_support_sub : Function.support δ ⊆
          Function.support (ψ m) ∪ Function.support (ψ n) := by
        intro x hx
        by_cases hxm : x ∈ Function.support (ψ m)
        · exact Or.inl hxm
        · right
          change ψ n x ≠ 0
          intro hxn
          apply hx
          change ψ m x - ψ n x = 0
          rw [Function.notMem_support.mp hxm, hxn, sub_zero]
      have h_tsupp_sub : tsupport δ ⊆ tsupport (ψ m) ∪ tsupport (ψ n) := by
        unfold tsupport
        refine (closure_mono h_support_sub).trans ?_
        rw [closure_union]
      exact h_tsupp_sub.trans (Set.union_subset (hψ_support m) (hψ_support n))
    have hS1 := wkpNorm_comp_smooth_le_of_bounds hΩ hΩ' hM hc hΦ hderiv hinj hsurj hdet hp_one hp_top hδ_smooth hδ_compact hδ_support
    have h_uψn_mem : MemWkp (d := d) k p (fun x => u x - ψ n x) Ω' :=
      MemWkp.sub (d := d) hp_one hΩ' hu (hψ_mem n)
    have h_uψm_mem : MemWkp (d := d) k p (fun x => u x - ψ m x) Ω' :=
      MemWkp.sub (d := d) hp_one hΩ' hu (hψ_mem m)
    have h_δ_alg : δ = (fun x => (u x - ψ n x) - (u x - ψ m x)) := by
      funext x
      change ψ m x - ψ n x = u x - ψ n x - (u x - ψ m x)
      ring
    have h_δ_wkp_le :
        iteratedWeakSobolevNorm (d := d) k p δ Ω' ≤
          iteratedWeakSobolevNorm (d := d) k p (fun x => u x - ψ n x) Ω' +
            iteratedWeakSobolevNorm (d := d) k p (fun x => u x - ψ m x) Ω' := by
      rw [h_δ_alg]
      have hneg : MemWkp (d := d) k p (fun x => -(u x - ψ m x)) Ω' :=
        MemWkp.neg (d := d) hp_one hΩ' h_uψm_mem
      have h_eq :
          (fun x => u x - ψ n x - (u x - ψ m x)) =
            (fun x => (u x - ψ n x) + (-(u x - ψ m x))) := by
        funext x; ring
      rw [h_eq]
      have h_add := wkpNorm_add_le (d := d) hp_one hΩ' h_uψn_mem hneg
      refine h_add.trans ?_
      have h_neg_eq :
          iteratedWeakSobolevNorm (d := d) k p (fun x => -(u x - ψ m x)) Ω' =
            iteratedWeakSobolevNorm (d := d) k p (fun x => u x - ψ m x) Ω' := by
        have h_eq_smul : (fun x => -(u x - ψ m x)) =
            (fun x => (-1 : ℝ) * (u x - ψ m x)) := by funext x; ring
        rw [h_eq_smul, wkpNorm_const_smul (d := d) hp_one hΩ' h_uψm_mem (-1)]
        simp
      rw [h_neg_eq]
    have hψm_close := hψ_close m
    have hψn_close := hψ_close n
    have h_n_le : ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) ≤
        ENNReal.ofReal ((1 : ℝ) / (N0 + 1 : ℝ)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      apply div_le_div_of_nonneg_left zero_le_one hN1_pos
      have hN0n : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h_m_le : ENNReal.ofReal ((1 : ℝ) / (m + 1 : ℝ)) ≤
        ENNReal.ofReal ((1 : ℝ) / (N0 + 1 : ℝ)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      apply div_le_div_of_nonneg_left zero_le_one hN1_pos
      have hN0m : (N0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have h_δ_le_2N0 :
        iteratedWeakSobolevNorm (d := d) k p δ Ω' ≤
          ENNReal.ofReal (2 * ((1 : ℝ) / (N0 + 1 : ℝ))) := by
      refine h_δ_wkp_le.trans ?_
      refine (add_le_add hψn_close hψm_close).trans ?_
      refine (add_le_add h_n_le h_m_le).trans ?_
      have h2 : (2 * ((1 : ℝ) / (N0 + 1 : ℝ))) =
          ((1 : ℝ) / (N0 + 1 : ℝ)) + ((1 : ℝ) / (N0 + 1 : ℝ)) := by ring
      rw [h2]
      have h_pos : 0 ≤ (1 : ℝ) / (N0 + 1 : ℝ) := by positivity
      rw [ENNReal.ofReal_add h_pos h_pos]
    have h_δcomp_eq : (fun x => δ (Φ x)) =
        (fun x => ψ m (Φ x) - ψ n (Φ x)) := by
      funext x; rfl
    rw [h_δcomp_eq] at hS1
    refine hS1.trans ?_
    refine (mul_le_mul_of_nonneg_left h_δ_le_2N0 (zero_le)).trans ?_
    rw [← ENNReal.ofReal_mul hK_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    calc K_const * (2 * ((1 : ℝ) / (N0 + 1 : ℝ)))
        = (2 * K_const) * ((1 : ℝ) / (N0 + 1 : ℝ)) := by ring
      _ ≤ (2 * K_const) * (ε / (2 * K_const)) := by
            apply mul_le_mul_of_nonneg_left hN0_inv
            positivity
      _ = ε := by
            have h_pos : 0 < 2 * K_const := by positivity
            field_simp
  obtain ⟨vΦ, hvΦ_mem, hvΦ_tendsto⟩ :=
    MemWkp.exists_limit_of_wkpNorm_cauchy (d := d) hΩ k p hp_one
      hψ_comp_mem h_cauchy
  have h_Lp_close : ∀ n,
      eLpNorm (fun x => u (Φ x) - ψ n (Φ x)) p
        (volume.restrict Ω) ≤
        ENNReal.ofReal
            ((1 / c) ^ (1 / p.toReal)) *
          ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) := by
    intro n
    have h_chg := eLpNorm_comp_le_of_bounds hΩ hΦ hinj hsurj hc hdet hp_one hp_top
      (fun x => u x - ψ n x) (by
        exact (MemWkp.sub (d := d) hp_one hΩ' hu (hψ_mem n)).memLp.aestronglyMeasurable)
    have h_uψn_mem : MemWkp (d := d) k p (fun x => u x - ψ n x) Ω' :=
      MemWkp.sub (d := d) hp_one hΩ' hu (hψ_mem n)
    have h_eLp_le_wkp :
        eLpNorm (fun x => u x - ψ n x) p (volume.restrict Ω') ≤
          iteratedWeakSobolevNorm (d := d) k p (fun x => u x - ψ n x) Ω' := by
      have h_zero_le :
          eLpNorm (fun x => u x - ψ n x) p (volume.restrict Ω') =
            iteratedWeakSobolevNorm (d := d) 0 p (fun x => u x - ψ n x) Ω' := by
        rw [wkpNorm_zero]
      rw [h_zero_le]
      unfold iteratedWeakSobolevNorm
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj ⊢; omega
      · intros _ _ _; exact zero_le
    have h_arg_eq : (fun x => u (Φ x) - ψ n (Φ x)) =
        (fun x => (fun y => u y - ψ n y) (Φ x)) := by funext x; rfl
    rw [h_arg_eq]
    refine h_chg.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (zero_le)
    exact h_eLp_le_wkp.trans (hψ_close n)
  have h_uΦ_aestrong :
      AEStronglyMeasurable (fun x => u (Φ x)) (volume.restrict Ω) := by
    have hu_aestrong : AEStronglyMeasurable u (volume.restrict Ω') :=
      hu.memLp.aestronglyMeasurable
    exact hu_aestrong.comp_quasiMeasurePreserving hqmp
  have h_vΦ_eq_uΦ : vΦ =ᵐ[volume.restrict Ω] (fun x => u (Φ x)) := by
    have h_v_aestrong : AEStronglyMeasurable vΦ (volume.restrict Ω) :=
      hvΦ_mem.memLp.aestronglyMeasurable
    have hp_zero_ne : p ≠ 0 := by
      intro hpz; rw [hpz] at hp_one
      exact absurd hp_one (by norm_num)
    have h_zero :
        eLpNorm (fun x => vΦ x - u (Φ x)) p (volume.restrict Ω) = 0 := by
      have h_bound : ∀ n,
          eLpNorm (fun x => vΦ x - u (Φ x)) p (volume.restrict Ω) ≤
            iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ x)) Ω +
            ENNReal.ofReal
                ((1 / c) ^ (1 / p.toReal)) *
              ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) := by
        intro n
        have h_ψn_comp_aestrong : AEStronglyMeasurable
            (fun x => ψ n (Φ x)) (volume.restrict Ω) :=
          (hψ_smooth n).continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
            hqmp
        have h_decomp :
            (fun x => vΦ x - u (Φ x)) = (fun x =>
              (vΦ x - ψ n (Φ x)) + (ψ n (Φ x) - u (Φ x))) := by
          funext x; ring
        rw [h_decomp]
        have h_tri := eLpNorm_add_le
          (f := fun x => vΦ x - ψ n (Φ x))
          (g := fun x => ψ n (Φ x) - u (Φ x))
          (μ := volume.restrict Ω) hp_one
        refine h_tri.trans ?_
        have h_first :
            eLpNorm (fun x => vΦ x - ψ n (Φ x)) p (volume.restrict Ω) ≤
              iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ x)) Ω := by
          rw [show eLpNorm (fun x => vΦ x - ψ n (Φ x)) p (volume.restrict Ω) =
            iteratedWeakSobolevNorm (d := d) 0 p (fun x => vΦ x - ψ n (Φ x)) Ω from
            (wkpNorm_zero p _ _).symm]
          unfold iteratedWeakSobolevNorm
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
          · intros _ _ _; exact zero_le
        have h_second :
            eLpNorm (fun x => ψ n (Φ x) - u (Φ x)) p
                (volume.restrict Ω) ≤
              ENNReal.ofReal
                  ((1 / c) ^ (1 / p.toReal)) *
                ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) := by
          have h_eq :
              (fun x => ψ n (Φ x) - u (Φ x)) =
                (fun x => -(u (Φ x) - ψ n (Φ x))) := by
            funext x; ring
          rw [h_eq]
          have h_neg :
              eLpNorm (fun x => -(u (Φ x) - ψ n (Φ x))) p
                  (volume.restrict Ω) =
                eLpNorm (fun x => u (Φ x) - ψ n (Φ x)) p
                  (volume.restrict Ω) := by
            rw [show (fun x => -(u (Φ x) - ψ n (Φ x))) =
                fun x => -1 * (u (Φ x) - ψ n (Φ x)) from by
              funext x; ring]
            rw [show (fun x => -1 * (u (Φ x) - ψ n (Φ x))) =
                ((-1 : ℝ) • fun x => u (Φ x) - ψ n (Φ x)) from by
              funext x; simp [Pi.smul_apply, smul_eq_mul]]
            rw [eLpNorm_const_smul]
            simp
          rw [h_neg]
          exact h_Lp_close n
        exact add_le_add h_first h_second
      apply le_antisymm _ (zero_le)
      have h_tendsto_first :
          Filter.Tendsto
            (fun n => iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ x)) Ω)
            atTop (𝓝 0) := by
        have h_eq : ∀ n, (fun x => vΦ x - ψ n (Φ x)) =
            (fun x => -(ψ n (Φ x) - vΦ x)) := by
          intro n; funext x; ring
        have h_norm_eq : ∀ n,
            iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ x)) Ω =
              iteratedWeakSobolevNorm (d := d) k p (fun x => ψ n (Φ x) - vΦ x) Ω := by
          intro n
          rw [h_eq n]
          have hf_mem : MemWkp (d := d) k p
              (fun x => ψ n (Φ x) - vΦ x) Ω :=
            MemWkp.sub (d := d) hp_one hΩ (hψ_comp_mem n) hvΦ_mem
          rw [show (fun x => -(ψ n (Φ x) - vΦ x)) =
              (fun x => (-1 : ℝ) * (ψ n (Φ x) - vΦ x)) from by
            funext x; ring]
          rw [wkpNorm_const_smul (d := d) hp_one hΩ hf_mem (-1)]
          simp
        rw [show (fun n => iteratedWeakSobolevNorm (d := d) k p
              (fun x => vΦ x - ψ n (Φ x)) Ω) =
            (fun n => iteratedWeakSobolevNorm (d := d) k p
              (fun x => ψ n (Φ x) - vΦ x) Ω) from funext h_norm_eq]
        exact hvΦ_tendsto
      have h_tendsto_second :
          Filter.Tendsto
            (fun n : ℕ => ENNReal.ofReal
                ((1 / c) ^ (1 / p.toReal)) *
              ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)))
            atTop (𝓝 0) := by
        have h_inner_tendsto :
            Filter.Tendsto
              (fun n : ℕ => ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)))
              atTop (𝓝 0) := by
          have h_real : Filter.Tendsto
              (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have h_ofReal := (ENNReal.continuous_ofReal.tendsto 0).comp h_real
          rw [ENNReal.ofReal_zero] at h_ofReal
          exact h_ofReal
        set C : ℝ≥0∞ := ENNReal.ofReal
            ((1 / c) ^ (1 / p.toReal)) with hC_def
        have hC_ne_top : C ≠ ⊤ := by rw [hC_def]; exact ENNReal.ofReal_ne_top
        have h_const_mul := ENNReal.Tendsto.const_mul (a := C) (b := 0)
          h_inner_tendsto (Or.inr hC_ne_top)
        simpa using h_const_mul
      have h_tendsto_sum :
          Filter.Tendsto
            (fun n => iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ x)) Ω +
              ENNReal.ofReal
                  ((1 / c) ^ (1 / p.toReal)) *
                ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)))
            atTop (𝓝 0) := by
        have := h_tendsto_first.add h_tendsto_second
        simpa using this
      exact ge_of_tendsto h_tendsto_sum (Filter.Eventually.of_forall h_bound)
    have h_diff_zero : (fun x => vΦ x - u (Φ x)) =ᵐ[volume.restrict Ω]
        0 := by
      exact (eLpNorm_eq_zero_iff hp_zero_ne).mp h_zero
    filter_upwards [h_diff_zero] with x hx
    have : vΦ x - u (Φ x) = 0 := hx
    linarith
  have h_uΦ_eq_vΦ : (fun x => u (Φ x)) =ᵐ[volume.restrict Ω] vΦ :=
    h_vΦ_eq_uΦ.symm
  have h_norm_eq :
      iteratedWeakSobolevNorm (d := d) k p (fun x => u (Φ x)) Ω =
        iteratedWeakSobolevNorm (d := d) k p vΦ Ω :=
    wkpNorm_congr_ae (d := d) hp_one hΩ h_uΦ_eq_vΦ
  rw [h_norm_eq]
  set RHS : ℝ≥0∞ := ENNReal.ofReal K_const * iteratedWeakSobolevNorm (d := d) k p u Ω' with hRHS_def
  have h_bound2 : ∀ n,
      iteratedWeakSobolevNorm (d := d) k p vΦ Ω ≤
        iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ x)) Ω +
        ENNReal.ofReal K_const * ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) +
        RHS := by
    intro n
    have h_decomp : (fun x => vΦ x) =
        (fun x => (vΦ x - ψ n (Φ x)) + ψ n (Φ x)) := by
      funext x; ring
    have h_ψcomp_mem : MemWkp (d := d) k p (fun x => ψ n (Φ x)) Ω :=
      hψ_comp_mem n
    have h_diff_mem : MemWkp (d := d) k p (fun x => vΦ x - ψ n (Φ x)) Ω :=
      MemWkp.sub (d := d) hp_one hΩ hvΦ_mem h_ψcomp_mem
    have h_fun_eq : vΦ = fun x => (vΦ x - ψ n (Φ x)) + ψ n (Φ x) := by
      funext x; ring
    conv_lhs => rw [h_fun_eq]
    have h_tri := wkpNorm_add_le (d := d) hp_one hΩ h_diff_mem h_ψcomp_mem
    refine h_tri.trans ?_
    have h_smooth_bound := wkpNorm_comp_smooth_le_of_bounds hΩ hΩ' hM hc hΦ hderiv hinj hsurj hdet hp_one hp_top
      (hψ_smooth n) (hψ_compact n) (hψ_support n)
    have h_ψn_le_u : iteratedWeakSobolevNorm (d := d) k p (ψ n) Ω' ≤
        iteratedWeakSobolevNorm (d := d) k p u Ω' + ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) := by
      have h_neg_uψn_mem : MemWkp (d := d) k p (fun x => ψ n x - u x) Ω' := by
        have h_uψn_mem : MemWkp (d := d) k p (fun x => u x - ψ n x) Ω' :=
          MemWkp.sub (d := d) hp_one hΩ' hu (hψ_mem n)
        have h_neg : MemWkp (d := d) k p (fun x => -(u x - ψ n x)) Ω' :=
          MemWkp.neg (d := d) hp_one hΩ' h_uψn_mem
        have h_eq : (fun x => -(u x - ψ n x)) = (fun x => ψ n x - u x) := by
          funext x; ring
        rw [h_eq] at h_neg; exact h_neg
      have h_eq_norm' : iteratedWeakSobolevNorm (d := d) k p (ψ n) Ω' =
          iteratedWeakSobolevNorm (d := d) k p (fun x => u x + (ψ n x - u x)) Ω' := by
        congr 1
        funext x; ring
      rw [h_eq_norm']
      have h_tri' := wkpNorm_add_le (d := d) hp_one hΩ' hu h_neg_uψn_mem
      refine h_tri'.trans ?_
      have h_diff_norm_eq :
          iteratedWeakSobolevNorm (d := d) k p (fun x => ψ n x - u x) Ω' =
            iteratedWeakSobolevNorm (d := d) k p (fun x => u x - ψ n x) Ω' := by
        have h_uψn_mem : MemWkp (d := d) k p (fun x => u x - ψ n x) Ω' :=
          MemWkp.sub (d := d) hp_one hΩ' hu (hψ_mem n)
        have h_eq : (fun x => ψ n x - u x) =
            (fun x => (-1 : ℝ) * (u x - ψ n x)) := by funext x; ring
        rw [h_eq, wkpNorm_const_smul (d := d) hp_one hΩ' h_uψn_mem (-1)]
        simp
      rw [h_diff_norm_eq]
      exact add_le_add (le_refl _) (hψ_close n)
    have h_bound_ψn :
        iteratedWeakSobolevNorm (d := d) k p (fun x => ψ n (Φ x)) Ω ≤
          ENNReal.ofReal K_const *
            (iteratedWeakSobolevNorm (d := d) k p u Ω' + ENNReal.ofReal
              ((1 : ℝ) / (n + 1 : ℝ))) := by
      refine h_smooth_bound.trans ?_
      exact mul_le_mul_of_nonneg_left h_ψn_le_u (zero_le)
    refine le_trans (add_le_add (le_refl _) h_bound_ψn) ?_
    rw [mul_add]
    have h_eq_RHS : ENNReal.ofReal K_const * iteratedWeakSobolevNorm (d := d) k p u Ω' = RHS := rfl
    rw [h_eq_RHS]
    have h_rearr :
        iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ x)) Ω +
            (RHS + ENNReal.ofReal K_const * ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ))) =
          iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ x)) Ω +
            ENNReal.ofReal K_const * ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)) +
            RHS := by ring
    rw [h_rearr]
  have h_tendsto_first :
      Filter.Tendsto
        (fun n => iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ x)) Ω)
        atTop (𝓝 0) := by
    have h_eq : ∀ n, (fun x => vΦ x - ψ n (Φ x)) =
        (fun x => -(ψ n (Φ x) - vΦ x)) := by
      intro n; funext x; ring
    have h_norm_eq2 : ∀ n,
        iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ x)) Ω =
          iteratedWeakSobolevNorm (d := d) k p (fun x => ψ n (Φ x) - vΦ x) Ω := by
      intro n
      rw [h_eq n]
      have hf_mem : MemWkp (d := d) k p
          (fun x => ψ n (Φ x) - vΦ x) Ω :=
        MemWkp.sub (d := d) hp_one hΩ (hψ_comp_mem n) hvΦ_mem
      rw [show (fun x => -(ψ n (Φ x) - vΦ x)) =
          (fun x => (-1 : ℝ) * (ψ n (Φ x) - vΦ x)) from by
        funext x; ring]
      rw [wkpNorm_const_smul (d := d) hp_one hΩ hf_mem (-1)]
      simp
    rw [show (fun n => iteratedWeakSobolevNorm (d := d) k p
          (fun x => vΦ x - ψ n (Φ x)) Ω) =
        (fun n => iteratedWeakSobolevNorm (d := d) k p
          (fun x => ψ n (Φ x) - vΦ x) Ω) from funext h_norm_eq2]
    exact hvΦ_tendsto
  have h_tendsto_second :
      Filter.Tendsto
        (fun n : ℕ => ENNReal.ofReal K_const *
          ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)))
        atTop (𝓝 0) := by
    have h_inner_tendsto :
        Filter.Tendsto
          (fun n : ℕ => ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)))
          atTop (𝓝 0) := by
      have h_real : Filter.Tendsto
          (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h_ofReal := (ENNReal.continuous_ofReal.tendsto 0).comp h_real
      rw [ENNReal.ofReal_zero] at h_ofReal
      exact h_ofReal
    set C : ℝ≥0∞ := ENNReal.ofReal K_const with hC_def
    have hC_ne_top : C ≠ ⊤ := by rw [hC_def]; exact ENNReal.ofReal_ne_top
    have h_const_mul := ENNReal.Tendsto.const_mul (a := C) (b := 0)
      h_inner_tendsto (Or.inr hC_ne_top)
    simpa using h_const_mul
  have h_tendsto_zero :
      Filter.Tendsto
        (fun n =>
          iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ x)) Ω +
          ENNReal.ofReal K_const * ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ)))
        atTop (𝓝 0) := by
    have := h_tendsto_first.add h_tendsto_second
    simpa using this
  have h_tendsto_rhs :
      Filter.Tendsto
        (fun n =>
          (iteratedWeakSobolevNorm (d := d) k p (fun x => vΦ x - ψ n (Φ x)) Ω +
           ENNReal.ofReal K_const * ENNReal.ofReal ((1 : ℝ) / (n + 1 : ℝ))) +
          RHS)
        atTop (𝓝 (0 + RHS)) :=
    h_tendsto_zero.add tendsto_const_nhds
  rw [zero_add] at h_tendsto_rhs
  have h_norm_le : iteratedWeakSobolevNorm (d := d) k p vΦ Ω ≤
      ENNReal.ofReal K_const * iteratedWeakSobolevNorm (d := d) k p u Ω' := by
    simpa [RHS] using ge_of_tendsto h_tendsto_rhs (Filter.Eventually.of_forall h_bound2)
  have h_mem : MemWkp (d := d) k p (fun x => u (Φ x)) Ω :=
    (MemWkp_congr_ae (d := d) hp_one hΩ h_vΦ_eq_uΦ).mp hvΦ_mem
  exact ⟨h_mem, by simpa [h_norm_eq] using h_norm_le⟩

theorem wkpNorm_comp_le_of_bounded_derivatives {k : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ (⊤ : ℝ≥0∞))
    {Ω Ω' : Set E} (hΩ : IsOpen Ω)
    {Φ : E → E} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hbij : Set.BijOn Φ Ω Ω')
    {M c : ℝ} (hM : 0 < M) (hc : 0 < c)
    (hderiv : ∀ i ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ i Φ x‖ ≤ M)
    (hdet : ∀ x ∈ Ω, c ≤ |(fderiv ℝ Φ x).det|) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : E → ℝ, MemWkp (d := d) k p u Ω' → HasCompactSupport u →
        tsupport u ⊆ Ω' →
        MemWkp (d := d) k p (fun x => u (Φ x)) Ω ∧
          iteratedWeakSobolevNorm (d := d) k p (fun x => u (Φ x)) Ω ≤
            ENNReal.ofReal C * iteratedWeakSobolevNorm (d := d) k p u Ω' := by
  have hdet_ne : ∀ x ∈ Ω, (fderiv ℝ Φ x).det ≠ 0 := by
    intro x hx hzero
    have hle := hdet x hx
    rw [hzero, abs_zero] at hle
    linarith
  have hΩ' : IsOpen Ω' := by
    rw [← hbij.image_eq]
    exact isOpen_image_of_injOn_det_ne_zero hΩ hΦ hbij.injOn hdet_ne
  refine ⟨wkpCompositionConstantOfBounds d k p M c,
    wkpCompositionConstantOfBounds_pos hp1 hptop hM hc, ?_⟩
  intro u hu huc hsupp
  exact wkpNorm_comp_le_of_bounded_derivatives_with_constant
    hΩ hΩ' hM hc hΦ hderiv hbij.injOn hbij.image_eq hdet hp1 hptop hu huc hsupp

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
