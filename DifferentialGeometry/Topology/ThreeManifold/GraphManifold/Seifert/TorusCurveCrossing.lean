module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusBigon
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusMappingClassNormal
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Analysis.Calculus.Crossing.CurveCrossing
public import DifferentialGeometry.Analysis.Calculus.Derivative.Monotonicity
public import DifferentialGeometry.Topology.Compactness.TubeLemma

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

open AnnulusStraightening

theorem torusCover_mem_of_band {U : Set Torus} (hU : IsOpen U) (hαU : range alphaCircle ⊆ U) :
    ∃ ε > 0, ∀ p : ℝ × ℝ, |p.2| < ε → torusCover p ∈ U := by
  have hα (x : ℝ) : torusCover (x, 0) = alphaCircle (cexp x) := by
    rw [torusCover_eq]
    exact Prod.ext rfl cexp_zero
  obtain ⟨ε, hε, hεU⟩ := _root_.DifferentialGeometry.Topology.exists_box_subset_of_isOpen_Icc_prod (hU.preimage continuous_torusCover)
    zero_le_one (fun p hp => by
      have hp' : p = (p.1, 0) := Prod.ext rfl hp.2
      change torusCover p ∈ U
      rw [hp', hα]
      exact hαU ⟨_, rfl⟩)
  refine ⟨ε, hε, fun p hp => ?_⟩
  rw [abs_lt] at hp
  rw [← torusCover_fract]
  exact hεU ⟨⟨by linarith [Int.fract_nonneg p.1], by linarith [Int.fract_lt_one p.1]⟩,
    ⟨hp.1, hp.2⟩⟩

theorem exists_torusMatrix_eq_shear_of_eqOn (φ : TDiff) {U : Set Torus} (hU : IsOpen U)
    (hαU : range alphaCircle ⊆ U) (hφU : ∀ p ∈ U, φ p = p) :
    ∃ n : ℤ, torusMatrix φ = !![1, n; 0, 1] := by
  obtain ⟨ε, hε, hεU⟩ := torusCover_mem_of_band hU hαU
  have h₀ : φ (torusCover 0) = torusCover 0 := hφU _ (hεU 0 (by simpa using hε))
  obtain ⟨Φ, hΦ0, hlift, hlift', hdeck⟩ := exists_torusLiftDiffeomorph φ h₀
  have hC : Convex ℝ ((univ : Set ℝ) ×ˢ Ioo (-ε) ε) := convex_univ.prod (convex_Ioo _ _)
  have hmem (q : ℝ × ℝ) : q ∈ (univ : Set ℝ) ×ˢ Ioo (-ε) ε ↔ |q.2| < ε := by
    simp [abs_lt]
  have hband : ∀ p : ℝ × ℝ, |p.2| < ε → Φ p = p := by
    have h := lift_eq_self_of_convex Φ.continuous hlift hC
      (fun q hq => hφU _ (hεU q ((hmem q).mp hq))) ((hmem 0).mpr (by simpa using hε)) hΦ0
    exact fun p hp => h p ((hmem p).mpr hp)
  set A := torusMatrix φ with hA
  have h10 := hdeck 0 1 0
  have h01 := hdeck 0 0 1
  simp only [Prod.fst_zero, Prod.snd_zero, zero_add, hΦ0, Int.cast_one, Int.cast_zero,
    mul_one, mul_zero, add_zero] at h10 h01
  have hΦ10 : Φ (1, 0) = (1, 0) := hband _ (by simpa using hε)
  rw [hΦ10] at h10
  have hA00 : A 0 0 = 1 := by
    have := h10.1
    simp only at this
    exact_mod_cast this.symm
  have hA10 : A 1 0 = 0 := by
    have := h10.2
    simp only at this
    exact_mod_cast this.symm
  have hlineinv : ∀ (x : ℝ) (k : ℤ), ∃ j : ℤ, (Φ.symm (x, k)).2 = j := by
    intro x k
    have hd : (Φ.symm (x, (0 : ℝ) + k)).2 = (Φ.symm (x, 0)).2 +
        ((torusMatrix φ.symm 1 0 * 0 + torusMatrix φ.symm 1 1 * k : ℤ) : ℝ) := by
      have hsymm : Continuous Φ.symm := Φ.symm.continuous
      have := (torusLift_add_int hsymm hlift' (x, 0) 0 k).2
      simpa using this
    have hx0 : Φ.symm (x, 0) = (x, 0) := by
      have := hband (x, 0) (by simpa using hε)
      conv_lhs => rw [← this]
      exact Φ.symm_apply_apply _
    rw [zero_add] at hd
    rw [hd, hx0]
    exact ⟨torusMatrix φ.symm 1 0 * 0 + torusMatrix φ.symm 1 1 * k, by simp⟩
  have hnotint : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ k : ℤ, (Φ (0, y)).2 ≠ k := by
    intro y hy k hk
    obtain ⟨j, hj⟩ := hlineinv (Φ (0, y)).1 k
    have he : Φ.symm ((Φ (0, y)).1, (k : ℝ)) = (0, y) := by
      rw [← hk]
      exact Φ.symm_apply_apply _
    rw [he] at hj
    have h1 : (0 : ℝ) < j := by simp only at hj; rw [← hj]; exact hy.1
    have h2 : (j : ℝ) < 1 := by simp only at hj; rw [← hj]; exact hy.2
    have h1' : 0 < j := by exact_mod_cast h1
    have h2' : j < 1 := by exact_mod_cast h2
    omega
  have hcont : Continuous fun y : ℝ => (Φ (0, y)).2 :=
    continuous_snd.comp (Φ.continuous.comp (continuous_const.prodMk continuous_id))
  set y₀ : ℝ := min (ε / 2) (1 / 2) with hy₀
  have hy₀pos : 0 < y₀ := lt_min (half_pos hε) (by norm_num)
  have hy₀lt : y₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hy₀ε : |y₀| < ε := by
    rw [abs_of_pos hy₀pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hΦy₀ : (Φ (0, y₀)).2 = y₀ := by rw [hband _ hy₀ε]
  have hin : ∀ y ∈ Icc y₀ 1, y < 1 → (Φ (0, y)).2 ∈ Ioo (0 : ℝ) 1 := by
    intro y hy hy1
    by_contra hn
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hn
    have hsub : Icc y₀ y ⊆ Ioo (0 : ℝ) 1 := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rcases hn with hn | hn
    · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hy.1 hcont.continuousOn
        ⟨hn, by rw [hΦy₀]; exact hy₀pos.le⟩
      exact hnotint u (hsub hu) 0 (by simpa using hu0)
    · obtain ⟨u, hu, hu1⟩ := intermediate_value_Icc hy.1 hcont.continuousOn
        ⟨by rw [hΦy₀]; exact hy₀lt.le, hn⟩
      exact hnotint u (hsub hu) 1 (by simpa using hu1)
  have hle : (Φ (0, 1)).2 ∈ Icc (0 : ℝ) 1 := by
    have hcl : IsClosed (Icc (0 : ℝ) 1) := isClosed_Icc
    have hseq : Filter.Tendsto (fun y : ℝ => (Φ (0, y)).2) (nhdsWithin 1 (Ico y₀ 1))
        (nhds ((Φ (0, 1)).2)) := hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hne : (nhdsWithin (1 : ℝ) (Ico y₀ 1)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hy₀lt.ne]
      exact right_mem_Icc.mpr hy₀lt.le
    refine hcl.mem_of_tendsto hseq ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact Ioo_subset_Icc_self (hin y ⟨hy.1, hy.2.le⟩ hy.2)
  rw [h01.2] at hle
  have hA11 : A 1 1 = 1 := by
    have h0 : (0 : ℤ) ≤ A 1 1 := by exact_mod_cast hle.1
    have h1 : A 1 1 ≤ 1 := by exact_mod_cast hle.2
    rcases (show A 1 1 = 0 ∨ A 1 1 = 1 by omega) with h | h
    · exfalso
      have he : Φ (0, 1) = Φ (A 0 1, 0) := by
        rw [hband (A 0 1, 0) (by simpa using hε)]
        exact Prod.ext h01.1 (by rw [h01.2, h]; simp)
      have := congrArg Prod.snd (Φ.injective he)
      simp at this
    · exact h
  refine ⟨A 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hA00, hA10, hA11]

section CircleMap

def HasSameSideArcIn (f : Circle → Circle) (s : Circle) (I : Set ℝ) : Prop :=
  ∃ (g : ℝ → ℝ) (σ t₁ t₂ : ℝ), Continuous g ∧ (∀ t, f (cexp t) = cexp (g t)) ∧ cexp σ = s ∧
    t₁ ∈ I ∧ t₂ ∈ I ∧ t₁ < t₂ ∧ g t₁ = σ ∧ g t₂ = σ ∧ ∀ t ∈ Ioo t₁ t₂, f (cexp t) ≠ s

variable {f : Circle → Circle} {g : ℝ → ℝ}

theorem cexp_eq_cexp_iff_sub {σ x : ℝ} : cexp x = cexp σ ↔ ∃ k : ℤ, x - σ = k := by
  rw [cexp_eq_cexp_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by linarith⟩

theorem deriv_ne_zero_of_mfderiv_ne_zero (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f)
    (hg : ContDiff ℝ ∞ g) (hfg : ∀ t, f (cexp t) = cexp (g t)) {t : ℝ}
    (hd : mfderiv (𝓡 1) (𝓡 1) f (cexp t) ≠ 0) : deriv g t ≠ 0 := by
  intro h0
  apply hd
  have hcomp : f ∘ cexp = cexp ∘ g := funext hfg
  have hL : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (f ∘ cexp) t
      ((mfderiv (𝓡 1) (𝓡 1) f (cexp t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) cexp t)) :=
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      (contMDiff_cexp.mdifferentiableAt (by simp)).hasMFDerivAt
  have hR : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (cexp ∘ g) t
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) cexp (g t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t)) :=
    (contMDiff_cexp.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      (hg.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hL' := hL.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hcomp.symm)
  have huniq := hasMFDerivAt_unique hL' hR
  have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t = 0 := by
    rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h0]
    simp
  obtain ⟨e, he⟩ := (isLocalDiffeomorph_cexp t).isInvertible_mfderiv (by simp)
  ext v
  have hv := DFunLike.congr_fun huniq (e.symm v)
  rw [h3] at hv
  simp only [ContinuousLinearMap.comp_apply, zero_apply, map_zero] at hv
  have hev : (e : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓡 1) (cexp t)) (e.symm v) = v :=
    e.apply_symm_apply v
  rw [← he, hev] at hv
  exact hv

theorem cross_hypotheses (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ t, f (cexp t) = cexp (g t)) {s : Circle} {σ : ℝ} (hσ : cexp σ = s)
    (hs : ∀ z, f z = s → mfderiv (𝓡 1) (𝓡 1) f z ≠ 0) {I : Set ℝ}
    (hno : ¬ HasSameSideArcIn f s I) :
    ContDiff ℝ 1 (fun x => g x - σ) ∧
      (∀ t, f (cexp t) = s ↔ ∃ k : ℤ, (fun x => g x - σ) t = k) ∧
      (∀ t (k : ℤ), (fun x => g x - σ) t = k → deriv (fun x => g x - σ) t ≠ 0) ∧
      ∀ t ∈ I, ∀ t' ∈ I, t < t' → (∃ k : ℤ, (fun x => g x - σ) t = k) →
        (∃ k : ℤ, (fun x => g x - σ) t' = k) →
        (∀ u ∈ Ioo t t', ∀ j : ℤ, (fun x => g x - σ) u ≠ j) →
        (fun x => g x - σ) t ≠ (fun x => g x - σ) t' := by
  have hcross (t : ℝ) : f (cexp t) = s ↔ ∃ k : ℤ, (fun x => g x - σ) t = k := by
    rw [hfg, ← hσ, cexp_eq_cexp_iff_sub]
  refine ⟨(hg.sub contDiff_const).of_le (by simp), hcross, fun t k hk => ?_,
    fun t ht t' ht' htt' hc _ hnoc heq => ?_⟩
  · rw [deriv_sub_const]
    exact deriv_ne_zero_of_mfderiv_ne_zero hf hg hfg (hs _ ((hcross t).mpr ⟨k, hk⟩))
  · obtain ⟨k, hk⟩ := hc
    apply hno
    refine ⟨g, σ + k, t, t', hg.continuous, hfg, by rw [cexp_add_int, hσ], ht, ht', htt',
      by simp only at hk; linarith, by simp only at hk heq; linarith, fun u hu hfu => ?_⟩
    obtain ⟨j, hj⟩ := (hcross u).mp hfu
    exact hnoc u hu j hj

end CircleMap

theorem heightOnCircle_cexp {φ : TDiff} {Φ : ℝ × ℝ → ℝ × ℝ}
    (hlift : ∀ p, φ (torusCover p) = torusCover (Φ p)) (t : ℝ) :
    heightOnCircle φ (cexp t) = cexp (Φ (t, 0)).2 := by
  have hα : alphaCircle (cexp t) = torusCover (t, 0) := by
    rw [torusCover_eq]
    exact Prod.ext rfl cexp_zero.symm
  rw [heightOnCircle, hα, hlift, torusCover_eq]

theorem forall_heightOnCircle_ne_of_not_hasSameSideArc (φ : TDiff) (h : torusMatrix φ = 1)
    {s : Circle} (hs : IsRegularHeight φ s) (hno : ¬ HasSameSideArcIn (heightOnCircle φ) s univ) :
    ∀ z, heightOnCircle φ z ≠ s := by
  obtain ⟨Φ, hΦ, hlift, hdeck⟩ := exists_torusLift φ
  set g : ℝ → ℝ := fun t => (Φ (t, 0)).2
  have hg : ContDiff ℝ ∞ g := hΦ.snd.comp (contDiff_id.prodMk contDiff_const)
  have hfg (t : ℝ) : heightOnCircle φ (cexp t) = cexp (g t) := heightOnCircle_cexp hlift t
  obtain ⟨hh, hcross, hreg, hno'⟩ := cross_hypotheses (contMDiff_heightOnCircle φ) hg hfg
    (cexp_rep s) hs hno
  have hper (t : ℝ) : (fun x => g x - rep s) (t + 1) = (fun x => g x - rep s) t := by
    have := (hdeck (t, 0) 1 0).2
    simp only [h, Int.cast_one, add_zero, Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
      Matrix.one_apply_eq, mul_one, mul_zero, Int.cast_zero] at this
    simp only [g, this]
  have hall := _root_.DifferentialGeometry.Analysis.forall_ne_int_of_periodic hh hreg hper
    (fun t t' htt' hc hc' hnoc => hno' t (mem_univ t) t' (mem_univ t') htt' hc hc' hnoc)
  intro z hz
  obtain ⟨k, hk⟩ := (hcross (rep z)).mp (by rw [cexp_rep]; exact hz)
  exact hall _ k hk

end DifferentialGeometry.Topology.ThreeManifold.Seifert
