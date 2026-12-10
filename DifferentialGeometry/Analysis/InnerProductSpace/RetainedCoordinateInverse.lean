module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import DifferentialGeometry.Analysis.InnerProductSpace.ProjectionGap

public section

section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.InnerProductSpace

variable {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem retainedCoordinate_expanding (L : Submodule ℝ H) (π : H →L[ℝ] F)
    (hπ : ‖π‖ ≤ 1) {m a R : ℝ} (hm : ∀ v ∈ L, m * ‖v‖ ≤ ‖π v‖) (g : L → H)
    (hg : ∀ t ∈ Metric.ball (0 : L) R, DifferentiableAt ℝ g t)
    (hDg : ∀ t ∈ Metric.ball (0 : L) R, ‖fderiv ℝ g t‖ ≤ a) (x : H) {t₁ t₂ : L}
    (h₁ : t₁ ∈ Metric.ball (0 : L) R) (h₂ : t₂ ∈ Metric.ball (0 : L) R) :
    (m - a) * ‖t₁ - t₂‖ ≤ ‖π (x + t₁ + g t₁) - π (x + t₂ + g t₂)‖ := by
  have hmv : ‖g t₁ - g t₂‖ ≤ a * ‖t₁ - t₂‖ :=
    (convex_ball (0 : L) R).norm_image_sub_le_of_norm_fderiv_le hg hDg h₂ h₁
  have hsplit : π (x + t₁ + g t₁) - π (x + t₂ + g t₂) =
      π ((t₁ - t₂ : L) : H) + π (g t₁ - g t₂) := by
    simp only [map_add, map_sub, Submodule.coe_sub]
    abel
  have hlow : m * ‖t₁ - t₂‖ ≤ ‖π ((t₁ - t₂ : L) : H)‖ := by
    have := hm _ (t₁ - t₂).property
    rwa [Submodule.norm_coe] at this
  have hup : ‖π (g t₁ - g t₂)‖ ≤ a * ‖t₁ - t₂‖ :=
    (π.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hπ).trans hmv)
  rw [hsplit]
  have htri := norm_sub_norm_le (π ((t₁ - t₂ : L) : H)) (-π (g t₁ - g t₂))
  rw [sub_neg_eq_add, norm_neg] at htri
  linarith

theorem injOn_retained_coordinate_graph (L : Submodule ℝ H) (π : H →L[ℝ] F)
    (hπ : ‖π‖ ≤ 1) {m a R : ℝ} (hm : ∀ v ∈ L, m * ‖v‖ ≤ ‖π v‖) (hma : a < m) (g : L → H)
    (hg : ∀ t ∈ Metric.ball (0 : L) R, DifferentiableAt ℝ g t)
    (hDg : ∀ t ∈ Metric.ball (0 : L) R, ‖fderiv ℝ g t‖ ≤ a) (x : H) :
    Set.InjOn (fun t : L => π (x + t + g t)) (Metric.ball 0 R) := by
  intro t₁ h₁ t₂ h₂ heq
  have h := retainedCoordinate_expanding L π hπ hm g hg hDg x h₁ h₂
  simp only at heq
  rw [heq, sub_self, norm_zero] at h
  have hz : ‖t₁ - t₂‖ = 0 := le_antisymm
    (by nlinarith [norm_nonneg (t₁ - t₂)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

end DifferentialGeometry.Analysis.InnerProductSpace
end

section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

section Graph

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem retained_coordinate_lower_bound_on_graph (L : Submodule ℝ H) (π : H →L[ℝ] F)
    (hπ : ‖π‖ ≤ 1) {m a R : ℝ} (hm : ∀ v ∈ L, m * ‖v‖ ≤ ‖π v‖) (g : L → H)
    (hg : ∀ t ∈ Metric.ball (0 : L) R, DifferentiableAt ℝ g t)
    (hDg : ∀ t ∈ Metric.ball (0 : L) R, ‖fderiv ℝ g t‖ ≤ a) (x : H) {t₁ t₂ : L}
    (h₁ : t₁ ∈ Metric.ball (0 : L) R) (h₂ : t₂ ∈ Metric.ball (0 : L) R) :
    (m - a) * ‖t₁ - t₂‖ ≤ ‖π (x + t₁ + g t₁) - π (x + t₂ + g t₂)‖ := by
  exact DifferentialGeometry.Analysis.InnerProductSpace.retainedCoordinate_expanding
    L π hπ hm g hg hDg x h₁ h₂

theorem injOn_retained_coordinate_graph (L : Submodule ℝ H) (π : H →L[ℝ] F)
    (hπ : ‖π‖ ≤ 1) {m a R : ℝ} (hm : ∀ v ∈ L, m * ‖v‖ ≤ ‖π v‖) (hma : a < m) (g : L → H)
    (hg : ∀ t ∈ Metric.ball (0 : L) R, DifferentiableAt ℝ g t)
    (hDg : ∀ t ∈ Metric.ball (0 : L) R, ‖fderiv ℝ g t‖ ≤ a) (x : H) :
    Set.InjOn (fun t : L => π (x + t + g t)) (Metric.ball 0 R) := by
  exact DifferentialGeometry.Analysis.InnerProductSpace.injOn_retained_coordinate_graph
    L π hπ hm hma g hg hDg x

theorem retained_coordinate_fderiv_lower_bound (L : Submodule ℝ H) (π : H →L[ℝ] F)
    (hπ : ‖π‖ ≤ 1) {m a : ℝ} (hm : ∀ v ∈ L, m * ‖v‖ ≤ ‖π v‖) (A : L →L[ℝ] H) (hA : ‖A‖ ≤ a)
    (v : L) : (m - a) * ‖v‖ ≤ ‖π ((v : H) + A v)‖ := by
  have hv : v ∈ Metric.ball (0 : L) (‖v‖ + 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have h0 : (0 : L) ∈ Metric.ball (0 : L) (‖v‖ + 1) := by
    rw [Metric.mem_ball, dist_zero_right, norm_zero]
    positivity
  have h := DifferentialGeometry.Analysis.InnerProductSpace.retainedCoordinate_expanding
    L π hπ hm (fun t : L => A t) (fun _ _ => A.differentiableAt)
    (fun t _ => by simpa using hA) 0 (t₁ := v) (t₂ := 0) hv h0
  simpa using h

end Graph

section Criterion

variable {X E H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem retained_coordinate_lower_bound_of_reference_graph (π : H →L[ℝ] E) (hπ : ‖π‖ ≤ 1)
    (T : E →L[ℝ] H) (hπT : π.comp T = ContinuousLinearMap.id ℝ E) {Ω e ν : ℝ} (hT : ‖T‖ ≤ Ω)
    (D : X →L[ℝ] H) (Dη : X →L[ℝ] E) (B : E →L[ℝ] X)
    (hB : Dη.comp B = ContinuousLinearMap.id ℝ E) (hBn : ‖B‖ ≤ 2) (hD : ‖D - T.comp Dη‖ ≤ e)
    (L : Submodule ℝ H) (hdim : Module.finrank ℝ L = Module.finrank ℝ E)
    (hν : ‖Lᗮ.starProjection.comp D‖ ≤ ν) (hΩ : 1 ≤ Ω) (he : 0 ≤ e) (hν0 : 0 ≤ ν)
    (hsmall : ν + e ≤ 1 / (48 * Ω)) :
    ∀ v ∈ L, ‖v‖ ≤ 2 * Ω * ‖π v‖ := by
  have hπTz (z : E) : π (T z) = z := by
    simpa using congrArg (fun A : E →L[ℝ] E => A z) hπT
  have hBz (z : E) : Dη (B z) = z := by
    simpa using congrArg (fun A : E →L[ℝ] E => A z) hB
  have hΩ0 : 0 < Ω := by linarith
  have hsmall' : ν + e ≤ 1 / 48 := hsmall.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  set P : Submodule ℝ H := LinearMap.range (T : E →ₗ[ℝ] H) with hP
  have hTinj : Function.Injective T := by
    intro z₁ z₂ h
    rw [← hπTz z₁, ← hπTz z₂, h]
  have hPdim : Module.finrank ℝ P = Module.finrank ℝ L := by
    rw [hdim, hP, LinearMap.finrank_range_of_inj hTinj]
  have hbound : ∀ u ∈ P, ‖u - L.starProjection u‖ ≤ (2 * (e + ν)) * ‖u‖ := by
    intro u hu
    obtain ⟨z, rfl⟩ := hu
    change ‖T z - L.starProjection (T z)‖ ≤ (2 * (e + ν)) * ‖T z‖
    have horth : T z - L.starProjection (T z) = Lᗮ.starProjection (T z) := by
      rw [← Submodule.starProjection_add_starProjection_orthogonal (K := L) (T z)]
      simp
    have hdecomp : Lᗮ.starProjection (T z) =
        Lᗮ.starProjection ((T.comp Dη - D) (B z)) + (Lᗮ.starProjection.comp D) (B z) := by
      rw [ContinuousLinearMap.comp_apply, ← map_add]
      congr 1
      simp only [sub_apply, ContinuousLinearMap.comp_apply, hBz,
        sub_add_cancel]
    have hz : ‖z‖ ≤ ‖T z‖ := by
      calc ‖z‖ = ‖π (T z)‖ := by rw [hπTz]
        _ ≤ ‖π‖ * ‖T z‖ := π.le_opNorm _
        _ ≤ ‖T z‖ := mul_le_of_le_one_left (norm_nonneg _) hπ
    have hBz' : ‖B z‖ ≤ 2 * ‖z‖ :=
      (B.le_opNorm z).trans (mul_le_mul_of_nonneg_right hBn (norm_nonneg z))
    have h1 : ‖Lᗮ.starProjection ((T.comp Dη - D) (B z))‖ ≤ e * ‖B z‖ := by
      refine (Lᗮ.norm_starProjection_apply_le _).trans ?_
      refine ((T.comp Dη - D).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rwa [norm_sub_rev]
    have h2 : ‖(Lᗮ.starProjection.comp D) (B z)‖ ≤ ν * ‖B z‖ :=
      ((Lᗮ.starProjection.comp D).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hν (norm_nonneg _))
    rw [horth, hdecomp]
    refine (norm_add_le _ _).trans ?_
    have hnB := norm_nonneg (B z)
    nlinarith
  have hgap := Submodule.norm_starProjection_sub_le_three_mul_of_one_sided_bound P L hPdim
    (by positivity) (by linarith) hbound
  intro v hv
  set v₀ := P.starProjection v with hv₀
  have hv₀P : v₀ ∈ P := P.starProjection_apply_mem v
  obtain ⟨z₀, hz₀⟩ := hv₀P
  have hz₀' : T z₀ = v₀ := hz₀
  have hv₀norm : ‖v₀‖ ≤ Ω * ‖π v₀‖ := by
    rw [← hz₀', hπTz]
    exact (T.le_opNorm z₀).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg z₀))
  have hLv : L.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hv
  have hdiff : ‖v - v₀‖ ≤ 6 * (e + ν) * ‖v‖ := by
    have h := (P.starProjection - L.starProjection).le_opNorm v
    rw [sub_apply, hLv, ← hv₀, norm_sub_rev] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))
  have hv₀low : (1 - 6 * (e + ν)) * ‖v‖ ≤ ‖v₀‖ := by
    have := norm_sub_norm_le v (v - v₀)
    rw [sub_sub_cancel] at this
    nlinarith [norm_nonneg v]
  have hπdiff : ‖π v - π v₀‖ ≤ 6 * (e + ν) * ‖v‖ := by
    rw [← map_sub]
    exact (π.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hπ).trans hdiff)
  have hπv₀ : ‖π v₀‖ ≤ ‖π v‖ + 6 * (e + ν) * ‖v‖ := by
    have := norm_sub_norm_le (π v₀) (π v)
    rw [norm_sub_rev] at this
    linarith
  have hθΩ : 6 * (e + ν) * (1 + Ω) ≤ 1 / 4 := by
    have h48 : (ν + e) * (48 * Ω) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at hsmall
    nlinarith
  have hvn := norm_nonneg v
  nlinarith [mul_le_mul_of_nonneg_left hπv₀ hΩ0.le]

end Criterion

end DifferentialGeometry.Analysis
end

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem exists_smooth_inverse_retained_coordinate_graph
    (L : Submodule ℝ H) (π : H →L[ℝ] F) (hπ : ‖π‖ ≤ 1)
    {m a R : ℝ} (hm : ∀ v ∈ L, m * ‖v‖ ≤ ‖π v‖) (hma : a < m)
    (hdim : Module.finrank ℝ L = Module.finrank ℝ F)
    (g : L → H) (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 R))
    (hDg : ∀ t ∈ Metric.ball (0 : L) R, ‖fderiv ℝ g t‖ ≤ a) (x : H) :
    IsOpen ((fun t : L => π (x + t + g t)) '' Metric.ball 0 R) ∧
    ∃ σ : F → L,
      Set.InvOn σ (fun t : L => π (x + t + g t)) (Metric.ball 0 R)
        ((fun t : L => π (x + t + g t)) '' Metric.ball 0 R) ∧
      ContDiffOn ℝ ∞ σ ((fun t : L => π (x + t + g t)) '' Metric.ball 0 R) := by
  classical
  let f : L → F := fun t => π (x + t + g t)
  let U : Set L := Metric.ball 0 R
  have hgd (t : L) (ht : t ∈ U) : DifferentiableAt ℝ g t :=
    (hg.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt (by simp)
  have hinj : InjOn f U := injOn_retained_coordinate_graph L π hπ hm hma g hgd hDg x
  have hlocal (t : L) (ht : t ∈ U) :
      ∃ e : OpenPartialHomeomorph L F, t ∈ e.source ∧ e.source ⊆ U ∧
        (e : L → F) = f ∧ ContDiffAt ℝ ∞ e.symm (f t) := by
    have hgt := hg.contDiffAt (Metric.isOpen_ball.mem_nhds ht)
    have hft : ContDiffAt ℝ ∞ f t :=
      π.contDiff.contDiffAt.comp t ((contDiffAt_const.add L.subtypeL.contDiff.contDiffAt).add hgt)
    let A : L →L[ℝ] F := π.comp (L.subtypeL + fderiv ℝ g t)
    have hA : HasFDerivAt f A t := by
      exact π.hasFDerivAt.comp t
        (by
          convert! (((hasFDerivAt_const x t).add L.subtypeL.hasFDerivAt).add
            (hgd t ht).hasFDerivAt) using 1
          simp)
    have hAi : Function.Injective A := by
      apply (LinearMap.ker_eq_bot).mp
      apply le_antisymm _ bot_le
      intro v hv
      change A v = 0 at hv
      change v = 0
      have hl := retained_coordinate_fderiv_lower_bound L π hπ hm (fderiv ℝ g t) (hDg t ht) v
      change (m - a) * ‖v‖ ≤ ‖A v‖ at hl
      rw [hv, norm_zero] at hl
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
    have hAs : Function.Surjective A := by
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hAi
    let T : L ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr hAi) (LinearMap.range_eq_top.mpr hAs)
    have hT : HasFDerivAt f (T : L →L[ℝ] F) t := hA
    let e₀ := hft.toOpenPartialHomeomorph f hT (by simp)
    let e := e₀.restr U
    have hts : t ∈ e.source := by
      change t ∈ e₀.source ∩ interior U
      exact ⟨hft.mem_toOpenPartialHomeomorph_source hT (by simp),
        by simpa only [U, Metric.isOpen_ball.interior_eq] using ht⟩
    refine ⟨e, hts, ?_, rfl, ?_⟩
    · intro z hz
      have hz' : z ∈ interior (Metric.ball (0 : L) R) := hz.2
      rwa [Metric.isOpen_ball.interior_eq] at hz'
    · exact hft.to_localInverse hT (by simp)
  have hopen : IsOpen (f '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨t, ht, rfl⟩
    obtain ⟨e, hte, heU, he, _hes⟩ := hlocal t ht
    have hfe : f t ∈ e.target := he ▸ e.map_source hte
    apply Filter.mem_of_superset (e.open_target.mem_nhds hfe)
    intro z hz
    refine ⟨e.symm z, heU (e.map_target hz), ?_⟩
    rw [← he]
    exact e.right_inv hz
  let σ : F → L := fun y => if hy : y ∈ f '' U then (Classical.choose hy) else 0
  have hσ (y : F) (hy : y ∈ f '' U) : σ y ∈ U ∧ f (σ y) = y := by
    simpa only [σ, dite_eq_left hy] using Classical.choose_spec hy
  have hleft (t : L) (ht : t ∈ U) : σ (f t) = t :=
    hinj (hσ (f t) (mem_image_of_mem f ht)).1 ht
      (hσ (f t) (mem_image_of_mem f ht)).2
  refine ⟨hopen, σ, ⟨hleft, fun y hy => (hσ y hy).2⟩, ?_⟩
  intro y hy
  obtain ⟨e, hte, heU, he, hes⟩ := hlocal (σ y) (hσ y hy).1
  have hye : y ∈ e.target := by
    rw [← (hσ y hy).2, ← he]
    exact e.map_source hte
  have heImage : e.target ⊆ f '' U := by
    intro z hz
    refine ⟨e.symm z, heU (e.map_target hz), ?_⟩
    rw [← he]
    exact e.right_inv hz
  have hagree : σ =ᶠ[𝓝 y] e.symm := by
    filter_upwards [e.open_target.mem_nhds hye] with z hz
    apply hinj (hσ z (heImage hz)).1 (heU (e.map_target hz))
    rw [(hσ z (heImage hz)).2, ← he]
    exact (e.right_inv hz).symm
  rw [(hσ y hy).2] at hes
  exact (hes.congr_of_eventuallyEq hagree).contDiffWithinAt

end DifferentialGeometry.Analysis
