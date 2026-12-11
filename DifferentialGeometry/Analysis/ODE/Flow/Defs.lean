module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Variational
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

noncomputable section

open Set Function Filter Metric Asymptotics
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

structure IsLocalFlow (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (r : ℝ≥0) (tmin tmax : ℝ)
    (Φ : E × ℝ → E) : Prop where
  minTime_le_initial : tmin ≤ t₀
  initial_le_maxTime : t₀ ≤ tmax
  apply_initial : ∀ x ∈ closedBall x₀ r, Φ ⟨x, t₀⟩ = x
  hasDerivWithinAt : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Icc tmin tmax,
    HasDerivWithinAt (fun s => Φ ⟨x, s⟩) (f t (Φ ⟨x, t⟩)) (Icc tmin tmax) t
  continuousOn : ContinuousOn Φ (closedBall x₀ r ×ˢ Icc tmin tmax)
  exists_lipschitz : ∃ L' : ℝ≥0, ∀ t ∈ Icc tmin tmax,
    LipschitzOnWith L' (fun x : E => Φ ⟨x, t⟩) (closedBall x₀ r)

namespace IsLocalFlow

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

omit [CompleteSpace E] in
lemma t₀_mem_Icc (h : IsLocalFlow f t₀ x₀ r tmin tmax Φ) : t₀ ∈ Icc tmin tmax :=
  ⟨h.minTime_le_initial, h.initial_le_maxTime⟩

omit [CompleteSpace E] in
lemma orbit_continuousOn (h : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (x : E) (hx : x ∈ closedBall x₀ r) :
    ContinuousOn (fun t : ℝ => Φ ⟨x, t⟩) (Icc tmin tmax) :=
  fun t ht => (h.hasDerivWithinAt x hx t ht).continuousWithinAt

end IsLocalFlow

omit [CompleteSpace E] in
lemma exists_isPicardLindelof_of_contDiffAt
    (f : ℝ → E → E) {t₀ : ℝ} {x₀ : E}
    (hf : ContDiffAt ℝ 1 (uncurry f) (t₀, x₀)) :
    ∃ (ε : ℝ) (hε : 0 < ε) (a r L K : ℝ≥0) (_ : 0 < r),
      IsPicardLindelof f (tmin := t₀ - ε) (tmax := t₀ + ε)
        ⟨t₀, by simp [le_of_lt hε]⟩ x₀ a r L K := by
  obtain ⟨K₀, sNhd, hsNhd, hl⟩ := hf.exists_lipschitzOnWith
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hsNhd
  set Lf := K₀ * ρ + ‖uncurry f (t₀, x₀)‖ + 1 with hLf_def
  have hLf_pos : 0 < Lf := by positivity
  have hLf_nn : 0 ≤ Lf := le_of_lt hLf_pos
  set a₀ : ℝ := ρ / 4 with ha₀_def
  have ha₀_pos : 0 < a₀ := by positivity
  have ha₀_nn : 0 ≤ a₀ := le_of_lt ha₀_pos
  have ha₀_le_half : a₀ ≤ ρ / 2 := by
    rw [ha₀_def]; linarith
  have hpair_in_sNhd :
      ∀ (p : ℝ × E), dist p (t₀, x₀) ≤ ρ / 2 → p ∈ sNhd := by
    intro p hp
    apply hρ_sub
    rw [Metric.mem_ball]
    linarith
  have hb_uncurry : ∀ (p : ℝ × E), dist p (t₀, x₀) ≤ ρ / 2 → ‖uncurry f p‖ ≤ Lf := by
    intro p hp
    have hp_in : p ∈ sNhd := hpair_in_sNhd p hp
    have h_base : (t₀, x₀) ∈ sNhd := hρ_sub (mem_ball_self hρ_pos)
    calc ‖uncurry f p‖
        ≤ ‖uncurry f p - uncurry f (t₀, x₀)‖ + ‖uncurry f (t₀, x₀)‖ := norm_le_norm_sub_add _ _
      _ ≤ K₀ * dist p (t₀, x₀) + ‖uncurry f (t₀, x₀)‖ := by
          gcongr
          rw [dist_eq_norm]
          exact hl.norm_sub_le hp_in h_base
      _ ≤ K₀ * ρ + ‖uncurry f (t₀, x₀)‖ := by gcongr; linarith
      _ ≤ Lf := le_add_of_nonneg_right zero_le_one
  have hpair_in_iff :
      ∀ (t : ℝ) (x : E), t ∈ Icc (t₀ - a₀) (t₀ + a₀) → dist x x₀ ≤ a₀ →
        dist ((t, x) : ℝ × E) (t₀, x₀) ≤ ρ / 2 := by
    intro t x ht hx
    rw [Prod.dist_eq]
    have htd : dist t t₀ ≤ a₀ := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmx : max (dist t t₀) (dist x x₀) ≤ a₀ := max_le htd hx
    linarith
  let aN : ℝ≥0 := ⟨a₀, ha₀_nn⟩
  let rN : ℝ≥0 := ⟨a₀ / 2, by positivity⟩
  let LN : ℝ≥0 := ⟨Lf, hLf_nn⟩
  have hb' : ∀ t ∈ Icc (t₀ - a₀) (t₀ + a₀), ∀ x ∈ closedBall x₀ aN, ‖f t x‖ ≤ Lf := by
    intro t ht x hx
    have hx' : dist x x₀ ≤ a₀ := by
      have : dist x x₀ ≤ (aN : ℝ) := mem_closedBall.mp hx
      change dist x x₀ ≤ a₀ at this
      exact this
    have h_dist : dist ((t, x) : ℝ × E) (t₀, x₀) ≤ ρ / 2 := hpair_in_iff t x ht hx'
    exact hb_uncurry (t, x) h_dist
  have hLip : ∀ t ∈ Icc (t₀ - a₀) (t₀ + a₀),
      LipschitzOnWith K₀ (f t) (closedBall x₀ aN) := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro x hx y hy
    have hxd : dist x x₀ ≤ a₀ := by
      have : dist x x₀ ≤ (aN : ℝ) := mem_closedBall.mp hx
      change dist x x₀ ≤ a₀ at this
      exact this
    have hyd : dist y x₀ ≤ a₀ := by
      have : dist y x₀ ≤ (aN : ℝ) := mem_closedBall.mp hy
      change dist y x₀ ≤ a₀ at this
      exact this
    have hpx_d : dist ((t, x) : ℝ × E) (t₀, x₀) ≤ ρ / 2 := hpair_in_iff t x ht hxd
    have hpy_d : dist ((t, y) : ℝ × E) (t₀, x₀) ≤ ρ / 2 := hpair_in_iff t y ht hyd
    have hpx_in : ((t, x) : ℝ × E) ∈ sNhd := hpair_in_sNhd _ hpx_d
    have hpy_in : ((t, y) : ℝ × E) ∈ sNhd := hpair_in_sNhd _ hpy_d
    have hdist : dist ((t, x) : ℝ × E) (t, y) = dist x y := by
      rw [Prod.dist_eq]; simp [dist_self]
    have hdle : dist (uncurry f (t, x)) (uncurry f (t, y)) ≤ K₀ * dist ((t, x) : ℝ × E) (t, y) :=
      hl.dist_le_mul _ hpx_in _ hpy_in
    rw [hdist] at hdle
    change dist (uncurry f (t, x)) (uncurry f (t, y)) ≤ K₀ * dist x y
    exact hdle
  have hcontT : ∀ x ∈ closedBall x₀ aN,
      ContinuousOn (fun t => f t x) (Icc (t₀ - a₀) (t₀ + a₀)) := by
    intro x hx
    have hxd : dist x x₀ ≤ a₀ := by
      have : dist x x₀ ≤ (aN : ℝ) := mem_closedBall.mp hx
      change dist x x₀ ≤ a₀ at this
      exact this
    have h_cont : ContinuousOn (uncurry f) sNhd := hl.continuousOn
    have hcomp : ContinuousOn (fun t : ℝ => (t, x)) (Icc (t₀ - a₀) (t₀ + a₀)) :=
      continuousOn_id.prodMk continuousOn_const
    have hmaps : MapsTo (fun t : ℝ => (t, x)) (Icc (t₀ - a₀) (t₀ + a₀))
        sNhd := fun t ht => hpair_in_sNhd _ (hpair_in_iff t x ht hxd)
    exact h_cont.comp hcomp hmaps
  set ε := min a₀ (a₀ / (2 * (Lf + 1))) with hε_def
  have hε_pos : 0 < ε := by
    apply lt_min ha₀_pos
    apply div_pos ha₀_pos
    have : (0 : ℝ) < Lf + 1 := by linarith
    linarith
  have hε_le_a : ε ≤ a₀ := min_le_left _ _
  have hε_le_quotient : ε ≤ a₀ / (2 * (Lf + 1)) := min_le_right _ _
  have hLf_eps : Lf * ε ≤ a₀ / 2 := by
    have h1 : Lf * ε ≤ Lf * (a₀ / (2 * (Lf + 1))) :=
      mul_le_mul_of_nonneg_left hε_le_quotient hLf_nn
    have h2 : Lf * (a₀ / (2 * (Lf + 1))) = (Lf / (Lf + 1)) * (a₀ / 2) := by
      field_simp
    have h3 : Lf / (Lf + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have h4 : (Lf / (Lf + 1)) * (a₀ / 2) ≤ 1 * (a₀ / 2) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    linarith
  have hsub_t : Icc (t₀ - ε) (t₀ + ε) ⊆ Icc (t₀ - a₀) (t₀ + a₀) := by
    intro t ht
    refine ⟨by linarith [ht.1, hε_le_a], by linarith [ht.2, hε_le_a]⟩
  refine ⟨ε, hε_pos, aN, rN, LN, K₀, ?_, ?_⟩
  · change (0 : ℝ) < a₀ / 2
    positivity
  refine
  { lipschitzOnWith := ?_,
    continuousOn := ?_,
    norm_le := ?_,
    mul_max_le := ?_ }
  · intro t ht
    exact hLip t (hsub_t ht)
  · intro x hx
    exact (hcontT x hx).mono hsub_t
  · intro t ht x hx
    exact hb' t (hsub_t ht) x hx
  · change (LN : ℝ) * max ((t₀ + ε) - t₀) (t₀ - (t₀ - ε)) ≤ (aN : ℝ) - (rN : ℝ)
    have hmax : max ((t₀ + ε) - t₀) (t₀ - (t₀ - ε)) = ε := by
      have h1 : (t₀ + ε) - t₀ = ε := by ring
      have h2 : t₀ - (t₀ - ε) = ε := by ring
      rw [h1, h2, max_self]
    have h_a_sub_r : (aN : ℝ) - (rN : ℝ) = a₀ / 2 := by
      change a₀ - a₀ / 2 = a₀ / 2; ring
    rw [hmax, h_a_sub_r]
    change Lf * ε ≤ a₀ / 2
    exact hLf_eps

omit [CompleteSpace E] in
lemma exists_isPicardLindelof_of_contDiffOn_univ
    (f : ℝ → E → E) (hf : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (t₀ : ℝ) (x₀ : E) :
    ∃ (ε : ℝ) (hε : 0 < ε) (a r L K : ℝ≥0) (_ : 0 < r),
      IsPicardLindelof f (tmin := t₀ - ε) (tmax := t₀ + ε)
        ⟨t₀, by simp [le_of_lt hε]⟩ x₀ a r L K :=
  exists_isPicardLindelof_of_contDiffAt f
    (hf.contDiffAt (IsOpen.mem_nhds isOpen_univ (mem_univ _)))

theorem exists_isLocalFlow_of_contDiffAt
    (f : ℝ → E → E) {t₀ : ℝ} {x₀ : E}
    (hf : ContDiffAt ℝ 1 (uncurry f) (t₀, x₀)) :
    ∃ (r : ℝ≥0) (ε : ℝ) (_ : 0 < r) (_ : 0 < ε) (Φ : E × ℝ → E),
      IsLocalFlow f t₀ x₀ r (t₀ - ε) (t₀ + ε) Φ := by
  obtain ⟨ε, hε, a, r, _, _, hr, hpl⟩ := exists_isPicardLindelof_of_contDiffAt f hf
  obtain ⟨Φlip, hΦ₁, L', hΦ_lip⟩ :=
    hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  set Φ : E × ℝ → E := uncurry Φlip with hΦ_def
  have hΦ_cont : ContinuousOn Φ (closedBall x₀ r ×ˢ Icc (t₀ - ε) (t₀ + ε)) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ L' _ hΦ_lip
    exact fun x hx => HasDerivWithinAt.continuousOn (hΦ₁ x hx).2
  refine ⟨r, ε, hr, hε, Φ, ?_⟩
  refine
  { minTime_le_initial := by linarith,
    initial_le_maxTime := by linarith,
    apply_initial := fun x hx => (hΦ₁ x hx).1,
    hasDerivWithinAt := fun x hx t ht => (hΦ₁ x hx).2 t ht,
    continuousOn := hΦ_cont,
    exists_lipschitz := ⟨L', hΦ_lip⟩ }

theorem exists_isLocalFlow_of_contDiffOn_univ
    (f : ℝ → E → E) (hf : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (t₀ : ℝ) (x₀ : E) :
    ∃ (r : ℝ≥0) (ε : ℝ) (_ : 0 < r) (_ : 0 < ε) (Φ : E × ℝ → E),
      IsLocalFlow f t₀ x₀ r (t₀ - ε) (t₀ + ε) Φ :=
  exists_isLocalFlow_of_contDiffAt f
    (hf.contDiffAt (IsOpen.mem_nhds isOpen_univ (mem_univ _)))

theorem exists_isIntegralCurveAt_of_contDiffAt
    {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E}
    (hf : ContDiffAt ℝ 1 (uncurry f) (t₀, x₀)) :
    ∃ γ : ℝ → E, IsIntegralCurveAt γ f t₀ ∧ γ t₀ = x₀ := by
  obtain ⟨r, ε, hr, hε, Φ, hΦ⟩ := exists_isLocalFlow_of_contDiffAt f hf
  refine ⟨fun t => Φ (x₀, t), ?_, hΦ.apply_initial x₀ (mem_closedBall_self hr.le)⟩
  apply IsIntegralCurveOn.isIntegralCurveAt (s := Icc (t₀ - ε) (t₀ + ε))
  · exact hΦ.hasDerivWithinAt x₀ (mem_closedBall_self hr.le)
  · exact Icc_mem_nhds (by linarith) (by linarith)

namespace IsLocalFlow

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

omit [CompleteSpace E] in
lemma continuousOn_fderiv_along_orbit
    (hflow : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (x : E) (hx : x ∈ closedBall x₀ r) :
    ContinuousOn (fun t => fderiv ℝ (f t) (Φ ⟨x, t⟩)) (Icc tmin tmax) := by
  have hpartial : ContinuousOn (fun p : ℝ × E => fderiv ℝ (f p.1) p.2)
      (Set.univ : Set (ℝ × E)) := by
    have h := continuousOn_partialFDeriv_uncurry (f := f)
      (s := (Set.univ : Set ℝ)) (u := (Set.univ : Set E))
      (by rwa [Set.univ_prod_univ]) isOpen_univ isOpen_univ
    rwa [Set.univ_prod_univ] at h
  have horbit : ContinuousOn (fun t : ℝ => (t, Φ ⟨x, t⟩)) (Icc tmin tmax) :=
    continuousOn_id.prodMk (hflow.orbit_continuousOn x hx)
  have hmaps : MapsTo (fun t : ℝ => (t, Φ ⟨x, t⟩)) (Icc tmin tmax) Set.univ :=
    fun _ _ => mem_univ _
  exact hpartial.comp horbit hmaps

omit [CompleteSpace E] in
lemma exists_norm_fderiv_le_along_orbit
    (hflow : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (x : E) (hx : x ∈ closedBall x₀ r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc tmin tmax, ‖fderiv ℝ (f t) (Φ ⟨x, t⟩)‖ ≤ M := by
  have hcont := hflow.continuousOn_fderiv_along_orbit hf x hx
  have hcontN : ContinuousOn (fun t => ‖fderiv ℝ (f t) (Φ ⟨x, t⟩)‖) (Icc tmin tmax) :=
    continuous_norm.comp_continuousOn hcont
  rcases isCompact_Icc.exists_isMaxOn ⟨t₀, hflow.t₀_mem_Icc⟩ hcontN with ⟨t₁, _, ht₁_max⟩
  exact ⟨‖fderiv ℝ (f t₁) (Φ ⟨x, t₁⟩)‖, norm_nonneg _, fun t ht => ht₁_max ht⟩

theorem exists_variationalSolutionOn_Ioo_along_orbit
    (hflow : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    (ht₀_Ioo : t₀ ∈ Ioo tmin tmax)
    (x : E) (hx : x ∈ closedBall x₀ r) (δ : E) :
    ∃ ε' : ℝ, 0 < ε' ∧ Ioo (t₀ - ε') (t₀ + ε') ⊆ Ioo tmin tmax ∧
      ∃ y : ℝ → E, IsVariationalSolutionOn f (fun s => Φ ⟨x, s⟩) δ t₀ y
        (Ioo (t₀ - ε') (t₀ + ε')) := by
  have hcontα : ContinuousOn (fun s : ℝ => Φ ⟨x, s⟩) (Ioo tmin tmax) :=
    (hflow.orbit_continuousOn x hx).mono Ioo_subset_Icc_self
  have hf_open : ContDiffOn ℝ 1 (uncurry f)
      ((Ioo tmin tmax) ×ˢ (Set.univ : Set E)) := hf.mono (subset_univ _)
  obtain ⟨ε', hε', hsub_s, y, hy⟩ :=
    exists_isVariationalSolutionOn_Ioo_local
      (f := f) (α := fun s => Φ ⟨x, s⟩) (s := Ioo tmin tmax) (u := Set.univ)
      hf_open isOpen_Ioo isOpen_univ hcontα (fun _ _ => mem_univ _) t₀ ht₀_Ioo δ
  exact ⟨ε', hε', hsub_s, y, hy⟩

end IsLocalFlow

end Flow
end ODE
end Analysis
end DifferentialGeometry

end

noncomputable section

namespace DifferentialGeometry.Analysis.ODE.Flow

open Set Metric Function ContinuousLinearMap
open scoped Topology NNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

private theorem hasDerivAt_line (x δ : E) :
    HasDerivAt (fun rr : ℝ => x + rr • δ) δ 0 := by
  have h1 : HasDerivAt (fun rr : ℝ => rr • δ) δ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const δ
  have h2 : HasDerivAt (fun rr : ℝ => x + rr • δ) (0 + δ) 0 :=
    (hasDerivAt_const (0 : ℝ) x).add h1
  simpa using h2

private theorem partial_spatial_fderiv_eq_comp_inl
    {x : E} {s : ℝ} (hΦdiff : DifferentiableAt ℝ Φ (x, s)) :
    fderiv ℝ (fun y => Φ (y, s)) x
      = (fderiv ℝ Φ (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
  have hslice : HasFDerivAt (fun y => Φ (y, s))
      ((fderiv ℝ Φ (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
    hΦdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x s)
  exact hslice.fderiv

private theorem flow_joint_fderiv_inr_eq
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {x : E} {s : ℝ} (hx : x ∈ closedBall x₀ r) (hs : s ∈ Ioo tmin tmax)
    (hΦdiff : DifferentiableAt ℝ Φ (x, s)) :
    fderiv ℝ Φ (x, s) (ContinuousLinearMap.inr ℝ E ℝ 1) = f s (Φ (x, s)) := by
  have hcurve : HasDerivAt (fun u => Φ (x, u))
      (fderiv ℝ Φ (x, s) (ContinuousLinearMap.inr ℝ E ℝ 1)) s := by
    have hcomp : HasDerivAt (fun u : ℝ => (x, u)) (ContinuousLinearMap.inr ℝ E ℝ 1) s := by
      have : HasDerivAt (fun u : ℝ => (x, u)) ((0 : E), (1 : ℝ)) s := by
        simpa using (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
      simpa [ContinuousLinearMap.inr_apply] using this
    exact hΦdiff.hasFDerivAt.comp_hasDerivAt s hcomp
  have hflow : HasDerivAt (fun u => Φ (x, u)) (f s (Φ (x, s))) s := by
    have hwithin := hΦ.hasDerivWithinAt x hx s (Ioo_subset_Icc_self hs)
    exact hwithin.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  exact hcurve.unique hflow

private theorem contDiffAt_of_mem {U : Set (E × ℝ)} (hUopen : IsOpen U)
    (hΦsmooth : ContDiffOn ℝ 2 Φ U) {q : E × ℝ} (hq : q ∈ U) :
    ContDiffAt ℝ 2 Φ q :=
  hΦsmooth.contDiffAt (hUopen.mem_nhds hq)

section FirstOrder

variable (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
  (hf : ContDiff ℝ 2 (uncurry f))
  {U : Set (E × ℝ)} (hUopen : IsOpen U)
  (hΦsmooth : ContDiffOn ℝ 2 Φ U)

include hΦ hf hUopen hΦsmooth in
private theorem hasDerivAt_fderiv_spatialSlice_apply
    {x : E} {s : ℝ} (hxsU : (x, s) ∈ U)
    (hx : x ∈ ball x₀ r) (hs : s ∈ Ioo tmin tmax) (δ : E) :
    HasDerivAt (fun u : ℝ => fderiv ℝ (fun y => Φ (y, u)) x δ)
      ((fderiv ℝ (f s) (Φ (x, s))) ((fderiv ℝ (fun y => Φ (y, s)) x) δ)) s := by
  have hΦ_at : ∀ q ∈ U, ContDiffAt ℝ 2 Φ q := fun q hq => contDiffAt_of_mem hUopen hΦsmooth hq
  have hΦ_xs : ContDiffAt ℝ 2 Φ (x, s) := hΦ_at _ hxsU
  have hΦ_diffOn : ∀ q ∈ U, DifferentiableAt ℝ Φ q := fun q hq =>
    (hΦ_at q hq).differentiableAt (by simp)
  have hone_one_le : (1 + 1 : WithTop ℕ∞) ≤ 2 := by decide
  have hsndDiff : DifferentiableAt ℝ (fderiv ℝ Φ) (x, s) :=
    (hΦ_xs.fderiv_right (m := 1) hone_one_le).differentiableAt (by simp)
  have hsndHas : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (x, s)) (x, s) :=
    hsndDiff.hasFDerivAt
  set B := fderiv ℝ (fderiv ℝ Φ) (x, s) with hB
  have hsymm : IsSymmSndFDerivAt ℝ Φ (x, s) := by
    refine hΦ_xs.isSymmSndFDerivAt ?_
    rw [minSmoothness_of_isRCLikeNormedField]
  set eX : E × ℝ := ContinuousLinearMap.inl ℝ E ℝ δ with heX
  set eT : E × ℝ := ContinuousLinearMap.inr ℝ E ℝ 1 with heT
  have hcurveT : HasDerivAt (fun u : ℝ => (x, u)) eT s := by
    have : HasDerivAt (fun u : ℝ => (x, u)) ((0 : E), (1 : ℝ)) s := by
      simpa using (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
    simpa [heT, ContinuousLinearMap.inr_apply] using this
  have hfderivCurve : HasDerivAt (fun u : ℝ => fderiv ℝ Φ (x, u)) (B eT) s :=
    hsndHas.comp_hasDerivAt s hcurveT
  have hslopeApply : HasDerivAt (fun u : ℝ => fderiv ℝ Φ (x, u) eX) (B eT eX) s := by
    have := (ContinuousLinearMap.apply ℝ E eX).hasFDerivAt.comp_hasDerivAt s hfderivCurve
    let h : HasDerivAt (fun u : ℝ => fderiv ℝ Φ (x, u) eX) (B eT eX) s := this
    exact h
  have hUx_open : IsOpen {u : ℝ | (x, u) ∈ U} := hUopen.preimage (by fun_prop)
  have hEvEq : (fun u : ℝ => fderiv ℝ Φ (x, u) eX)
      =ᶠ[𝓝 s] (fun u : ℝ => fderiv ℝ (fun y => Φ (y, u)) x δ) := by
    filter_upwards [hUx_open.mem_nhds (show s ∈ {u : ℝ | (x, u) ∈ U} from hxsU)] with u hu
    rw [partial_spatial_fderiv_eq_comp_inl (hΦ_diffOn _ hu)]
    simp [heX, ContinuousLinearMap.comp_apply]
  have hLHS :
      HasDerivAt (fun u : ℝ => fderiv ℝ (fun y => Φ (y, u)) x δ) (B eT eX) s :=
    hEvEq.hasDerivAt_iff.mp hslopeApply
  have hswap : B eT eX = B eX eT := hsymm eT eX
  have hlineCurve : HasDerivAt (fun rr : ℝ => (x + rr • δ, s)) eX 0 := by
    have : HasDerivAt (fun rr : ℝ => (x + rr • δ, s)) (δ, (0 : ℝ)) 0 := by
      simpa using (hasDerivAt_line x δ).prodMk (hasDerivAt_const (0 : ℝ) s)
    simpa [heX, ContinuousLinearMap.inl_apply] using this
  have hcompLine :
      HasDerivAt (fun rr : ℝ => fderiv ℝ Φ (x + rr • δ, s) eT) (B eX eT) 0 := by
    have h1 : HasDerivAt (fun rr : ℝ => fderiv ℝ Φ (x + rr • δ, s)) (B eX) 0 :=
      hsndHas.comp_hasDerivAt_of_eq 0 hlineCurve (by simp)
    have := (ContinuousLinearMap.apply ℝ E eT).hasFDerivAt.comp_hasDerivAt 0 h1
    let h : HasDerivAt (fun rr : ℝ => fderiv ℝ Φ (x + rr • δ, s) eT)
        (B eX eT) 0 := this
    exact h
  have hball_open : IsOpen {rr : ℝ | (x + rr • δ) ∈ ball x₀ (r : ℝ)} :=
    (isOpen_ball).preimage (by fun_prop)
  have hball_mem : (0 : ℝ) ∈ {rr : ℝ | (x + rr • δ) ∈ ball x₀ (r : ℝ)} := by
    simpa using hx
  have hUline_open : IsOpen {rr : ℝ | (x + rr • δ, s) ∈ U} :=
    hUopen.preimage (by fun_prop)
  have hUline_mem : (0 : ℝ) ∈ {rr : ℝ | (x + rr • δ, s) ∈ U} := by simpa using hxsU
  have hEqLine : (fun rr : ℝ => fderiv ℝ Φ (x + rr • δ, s) eT)
      =ᶠ[𝓝 0] (fun rr : ℝ => f s (Φ (x + rr • δ, s))) := by
    filter_upwards [hball_open.mem_nhds hball_mem, hUline_open.mem_nhds hUline_mem]
      with rr hrr hrrU
    have hxb : (x + rr • δ) ∈ closedBall x₀ (r : ℝ) := ball_subset_closedBall hrr
    have hdiff : DifferentiableAt ℝ Φ (x + rr • δ, s) := hΦ_diffOn _ hrrU
    simpa [heT] using flow_joint_fderiv_inr_eq hΦ hxb hs hdiff
  have hRHSline :
      HasDerivAt (fun rr : ℝ => f s (Φ (x + rr • δ, s))) (B eX eT) 0 :=
    hEqLine.hasDerivAt_iff.mp hcompLine
  have hRHSchain :
      HasDerivAt (fun rr : ℝ => f s (Φ (x + rr • δ, s)))
        (fderiv ℝ (f s) (Φ (x, s)) (fderiv ℝ (fun y => Φ (y, s)) x δ)) 0 := by
    have hfs_diff : DifferentiableAt ℝ (f s) (Φ (x, s)) := by
      have : ContDiffAt ℝ 2 (f s) (Φ (x, s)) := by
        have hcd : ContDiffAt ℝ 2 (uncurry f) (s, Φ (x, s)) :=
          hf.contDiffAt
        exact hcd.comp _ (contDiffAt_const.prodMk contDiffAt_id)
      exact this.differentiableAt (by simp)
    have hinner : HasDerivAt (fun rr : ℝ => Φ (x + rr • δ, s))
        (fderiv ℝ (fun y => Φ (y, s)) x δ) 0 := by
      have hsliceDiff : DifferentiableAt ℝ (fun y => Φ (y, s)) x :=
        (hΦ_diffOn _ hxsU).comp x (differentiableAt_id.prodMk (differentiableAt_const s))
      have hsliceHas : HasFDerivAt (fun y => Φ (y, s))
          (fderiv ℝ (fun y => Φ (y, s)) x) x := hsliceDiff.hasFDerivAt
      have := hsliceHas.comp_hasDerivAt_of_eq 0 (hasDerivAt_line x δ) (by simp)
      let h : HasDerivAt (fun rr : ℝ => Φ (x + rr • δ, s))
          (fderiv ℝ (fun y => Φ (y, s)) x δ) 0 := this
      exact h
    have := hfs_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hinner (by simp)
    let h : HasDerivAt (fun rr : ℝ => f s (Φ (x + rr • δ, s)))
        (fderiv ℝ (f s) (Φ (x, s)) (fderiv ℝ (fun y => Φ (y, s)) x δ)) 0 := this
    exact h
  have hBval : B eX eT
      = fderiv ℝ (f s) (Φ (x, s)) (fderiv ℝ (fun y => Φ (y, s)) x δ) :=
    hRHSline.unique hRHSchain
  rw [hswap, hBval] at hLHS
  exact hLHS

include hΦ hf hUopen hΦsmooth in
theorem IsLocalFlow.hasDerivAt_fderiv_spatialSlice
    {x : E} {s : ℝ} (hxsU : (x, s) ∈ U)
    (hx : x ∈ ball x₀ r) (hs : s ∈ Ioo tmin tmax) :
    HasDerivAt (fun u : ℝ => fderiv ℝ (fun y => Φ (y, u)) x)
      ((fderiv ℝ (f s) (Φ (x, s))).comp (fderiv ℝ (fun y => Φ (y, s)) x)) s := by
  have hΦ_at : ∀ q ∈ U, ContDiffAt ℝ 2 Φ q := fun q hq => contDiffAt_of_mem hUopen hΦsmooth hq
  have hΦ_xs : ContDiffAt ℝ 2 Φ (x, s) := hΦ_at _ hxsU
  have hΦ_diffOn : ∀ q ∈ U, DifferentiableAt ℝ Φ q := fun q hq =>
    (hΦ_at q hq).differentiableAt (by simp)
  set Lsp : E × ℝ → (E →L[ℝ] E) :=
    fun q => (fderiv ℝ Φ q).comp (ContinuousLinearMap.inl ℝ E ℝ) with hLsp
  have hone_one_le : (1 + 1 : WithTop ℕ∞) ≤ 2 := by decide
  have hfderivSmooth : ContDiffAt ℝ 1 (fderiv ℝ Φ) (x, s) :=
    hΦ_xs.fderiv_right (m := 1) hone_one_le
  have hLspSmooth : ContDiffAt ℝ 1 Lsp (x, s) := by
    have hpost : ContDiffAt ℝ 1
        (fun L : E × ℝ →L[ℝ] E => L.comp (ContinuousLinearMap.inl ℝ E ℝ)) (fderiv ℝ Φ (x, s)) :=
      (ContinuousLinearMap.compL ℝ E (E × ℝ) E |>.flip
        (ContinuousLinearMap.inl ℝ E ℝ)).contDiff.contDiffAt
    exact hpost.comp _ hfderivSmooth
  have hLspTime : ContDiffAt ℝ 1 (fun u : ℝ => Lsp (x, u)) s :=
    hLspSmooth.comp s (contDiffAt_const.prodMk contDiffAt_id)
  have hLspTimeDiff : DifferentiableAt ℝ (fun u : ℝ => Lsp (x, u)) s :=
    hLspTime.differentiableAt (by simp)
  set D' : E →L[ℝ] E := deriv (fun u : ℝ => Lsp (x, u)) s with hD'
  have hLspDeriv : HasDerivAt (fun u : ℝ => Lsp (x, u)) D' s := hLspTimeDiff.hasDerivAt
  have hUx_open : IsOpen {u : ℝ | (x, u) ∈ U} := hUopen.preimage (by fun_prop)
  have hSliceEq : (fun u : ℝ => Lsp (x, u))
      =ᶠ[𝓝 s] (fun u : ℝ => fderiv ℝ (fun y => Φ (y, u)) x) := by
    filter_upwards [hUx_open.mem_nhds (show s ∈ {u : ℝ | (x, u) ∈ U} from hxsU)] with u hu
    rw [hLsp, partial_spatial_fderiv_eq_comp_inl (hΦ_diffOn _ hu)]
  have hSliceDeriv : HasDerivAt (fun u : ℝ => fderiv ℝ (fun y => Φ (y, u)) x) D' s :=
    hSliceEq.hasDerivAt_iff.mp hLspDeriv
  set RHS : E →L[ℝ] E :=
    (fderiv ℝ (f s) (Φ (x, s))).comp (fderiv ℝ (fun y => Φ (y, s)) x) with hRHS
  have hDeq : D' = RHS := by
    apply ContinuousLinearMap.ext
    intro δ
    have hcurveδ : HasDerivAt (fun u : ℝ => fderiv ℝ (fun y => Φ (y, u)) x δ) (D' δ) s := by
      have := (ContinuousLinearMap.apply ℝ E δ).hasFDerivAt.comp_hasDerivAt s hSliceDeriv
      let h : HasDerivAt (fun u : ℝ => fderiv ℝ (fun y => Φ (y, u)) x δ)
          (D' δ) s := this
      exact h
    have hvarδ := hasDerivAt_fderiv_spatialSlice_apply hΦ hf hUopen hΦsmooth hxsU hx hs δ
    have := hcurveδ.unique hvarδ
    rw [this, hRHS, ContinuousLinearMap.comp_apply]
  rw [← hDeq]
  exact hSliceDeriv

end FirstOrder

end DifferentialGeometry.Analysis.ODE.Flow

end
