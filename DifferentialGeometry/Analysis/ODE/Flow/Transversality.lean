module

public import DifferentialGeometry.Analysis.Calculus.Inverse.SmoothLocalInverse
public import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.ODE

private theorem exists_injOn_nhds_of_injective_mfderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {Φ : ℝ × ℝ → M} {y0 : ℝ × ℝ}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ × ℝ)) I ∞ Φ)
    (himm : Function.Injective (mfderiv (𝓘(ℝ, ℝ × ℝ)) I Φ y0)) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ y0 ∈ U ∧ InjOn Φ U := by
  let e := extChartAt I (Φ y0)
  let g : ℝ × ℝ → E := fun p => e (Φ p)
  have hΦd : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ)) I Φ y0 :=
    hΦ.mdifferentiableAt (by simp)
  have hΦc : Continuous Φ := hΦ.continuous
  have hUe : IsOpen (Φ ⁻¹' (chartAt H (Φ y0)).source) :=
    (chartAt H (Φ y0)).open_source.preimage hΦc
  have hy0Ue : y0 ∈ Φ ⁻¹' (chartAt H (Φ y0)).source := by
    rw [← extChartAt_source I (Φ y0)]
    exact mem_extChartAt_source (I := I) (Φ y0)
  have hgC : ContMDiffOn (𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, E) ∞ g
      (Φ ⁻¹' (chartAt H (Φ y0)).source) := by
    exact (contMDiffOn_extChartAt (I := I) (x := Φ y0) (n := ∞)).comp
      hΦ.contMDiffOn (fun p hp => hp)
  have hgD : ContDiffOn ℝ ∞ g (Φ ⁻¹' (chartAt H (Φ y0)).source) :=
    contMDiffOn_iff_contDiffOn.mp hgC
  have hgm : mfderiv (𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, E) g y0 =
      (mfderiv I 𝓘(ℝ, E) e (Φ y0)).comp
        (mfderiv (𝓘(ℝ, ℝ × ℝ)) I Φ y0) := by
    have hy0chart : Φ y0 ∈ (chartAt H (Φ y0)).source := by
      rw [← extChartAt_source I (Φ y0)]
      exact mem_extChartAt_source (I := I) (Φ y0)
    have hde : MDifferentiableAt I 𝓘(ℝ, E) e (Φ y0) :=
      mdifferentiableAt_extChartAt (I := I) hy0chart
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I) (I'' := 𝓘(ℝ, E))
      y0 hde hΦd
    simpa only [g, Function.comp_def] using hcomp
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := I) (x := Φ y0)
    (mem_extChartAt_source (I := I) (Φ y0))
  have hgmInj : Function.Injective (mfderiv (𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, E) g y0) := by
    rw [hgm, ← hL]
    intro a b hab
    exact himm (L.injective hab)
  have hgf : fderiv ℝ g y0 = mfderiv (𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, E) g y0 := by
    rw [mfderiv_eq_fderiv]
    rfl
  have hgi : Function.Injective (fderiv ℝ g y0) := by
    rw [hgf]
    exact hgmInj
  obtain ⟨r, U, V, hU, hfU, hV, hy0V, hVsub, hr, hleft, hcenter⟩ :=
    exists_smooth_local_leftInverse (E := ℝ × ℝ) (F := E) (f := g)
      (s := Φ ⁻¹' (chartAt H (Φ y0)).source) (x := y0) hUe hgD hy0Ue hgi
  refine ⟨V, hV, hy0V, ?_⟩
  intro a ha b hb hab
  have hga : g a = g b := congrArg e hab
  calc
    a = r (g a) := (hleft a ha).symm
    _ = r (g b) := by rw [hga]
    _ = b := hleft b hb


theorem exists_flow_box_of_transverse_curve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [I.Boundaryless]
    {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hlevel : ∀ t : ℝ, f (γ t) = 0)
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x : M => (⟨x, X x⟩ : TangentBundle I M)))
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (hXf : ∀ x : M, mfderiv I 𝓘(ℝ, ℝ) f x (X x) = 0)
    (hind : ∀ t : ℝ, LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : TangentSpace I (γ t)), X (γ t)])
    (htrans : ∀ t : ℝ, mfderiv I 𝓘(ℝ, ℝ) g (γ t) (X (γ t)) ≠ 0) (t0 : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ Φ : ℝ × ℝ → M,
      Φ = (fun p : ℝ × ℝ => curveAt X hcomplete (γ p.2) p.1) ∧
      InjOn Φ (Ioo (-ε) ε ×ˢ Ioo (t0 - ε) (t0 + ε)) ∧
      (∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (t0 - ε) (t0 + ε), f (Φ p) = 0) ∧
      (∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (t0 - ε) (t0 + ε),
        fderiv ℝ (fun q : ℝ × ℝ => g (Φ q)) p (1, 0) ≠ 0) := by
  let Φ : ℝ × ℝ → M := fun p => curveAt X hcomplete (γ p.2) p.1
  have hglobal : ContMDiff ((𝓘(ℝ, ℝ)).prod I) I ∞
      (fun q : ℝ × M => curveAt X hcomplete q.2 q.1) :=
    contMDiff_curveAt X hX hcomplete
  have hpair : ContMDiff (𝓘(ℝ, ℝ × ℝ)) ((𝓘(ℝ, ℝ)).prod I) ∞
      (fun p : ℝ × ℝ => (p.1, γ p.2)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_fst.prodMk (hγ.comp contMDiff_snd)
  have hΦs : ContMDiff (𝓘(ℝ, ℝ × ℝ)) I ∞ Φ := hglobal.comp hpair
  have hlevΦ : ∀ p : ℝ × ℝ, f (Φ p) = 0 := by
    intro p
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (Φ (s, p.2))) 0 t := by
      intro t
      have h := hasDerivAt_df_comp_integralCurve f hf X
        (curveAt_integralCurve X hcomplete (γ p.2)) t
      have hfun : (fun s : ℝ => f (Φ (s, p.2))) =
          f ∘ curveAt X hcomplete (γ p.2) := rfl
      rw [hfun]
      rw [hXf] at h
      exact h
    have hconst := is_const_of_deriv_eq_zero
      (f := fun s : ℝ => f (Φ (s, p.2)))
      (fun t => (hderiv t).differentiableAt) (fun t => (hderiv t).deriv)
    simpa [Φ, curveAt_zero, hlevel] using hconst p.1 0
  have hpartial_time : mfderiv (𝓘(ℝ, ℝ)) I (fun z : ℝ => Φ (z, t0)) 0 =
      (1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t0)) := by
    have h := curveAt_integralCurve X hcomplete (γ t0) 0
    have hfun : (fun z : ℝ => Φ (z, t0)) = curveAt X hcomplete (γ t0) := rfl
    rw [hfun]
    rw [curveAt_zero X hcomplete (γ t0)] at h
    exact h.mfderiv
  have hpartial_curve : mfderiv (𝓘(ℝ, ℝ)) I (fun z : ℝ => Φ (0, z)) t0 =
      mfderiv (𝓘(ℝ, ℝ)) I γ t0 := by
    have hfun : (fun z : ℝ => Φ (0, z)) = γ := by
      funext z
      simp [Φ, curveAt_zero]
    rw [hfun]
  have hΦd : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ)) I Φ (0, t0) :=
    hΦs.mdifferentiableAt (by simp)
  have himm : Function.Injective (mfderiv (𝓘(ℝ, ℝ × ℝ)) I Φ (0, t0)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hdecomp : mfderiv (𝓘(ℝ, ℝ × ℝ)) I Φ (0, t0) v =
        mfderiv (𝓘(ℝ, ℝ)) I (fun z : ℝ => Φ (z, t0)) 0 v.1 +
          mfderiv (𝓘(ℝ, ℝ)) I (fun z : ℝ => Φ (0, z)) t0 v.2 := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hΦd ⊢
      exact mfderiv_prod_eq_add_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I)
        (f := Φ) (p := (0, t0)) (v := v) hΦd
    have hsum : v.2 • (mfderiv (𝓘(ℝ, ℝ)) I γ t0 (1 : ℝ)) + v.1 • X (γ t0) = 0 := by
      have hpt : Φ (0, t0) = γ t0 := by simp [Φ, curveAt_zero]
      rw [hpt] at hdecomp hv
      have h0 := hdecomp.symm.trans hv
      have h0' : v.1 • X (γ t0) + (mfderiv (𝓘(ℝ, ℝ)) I γ t0) v.2 = 0 := by
        rw [hpartial_time, hpartial_curve] at h0
        change v.1 • X (γ t0) + (mfderiv (𝓘(ℝ, ℝ)) I γ t0) v.2 = 0 at h0
        exact h0
      have hγmap : (mfderiv (𝓘(ℝ, ℝ)) I γ t0) v.2 =
          v.2 • (mfderiv (𝓘(ℝ, ℝ)) I γ t0) (1 : ℝ) := by
        calc
          (mfderiv (𝓘(ℝ, ℝ)) I γ t0) v.2 =
              (mfderiv (𝓘(ℝ, ℝ)) I γ t0) (v.2 • (1 : ℝ)) :=
            congrArg (mfderiv (𝓘(ℝ, ℝ)) I γ t0) (by rw [smul_eq_mul, mul_one])
          _ = v.2 • (mfderiv (𝓘(ℝ, ℝ)) I γ t0) (1 : ℝ) :=
            map_smul (mfderiv (𝓘(ℝ, ℝ)) I γ t0) v.2 (1 : ℝ)
      rw [hγmap] at h0'
      simpa [add_comm] using h0'
    obtain ⟨h2, h1⟩ := LinearIndependent.pair_iff.1 (hind t0) v.2 v.1 hsum
    have hvpair : v = ((0 : ℝ), (0 : ℝ)) := Prod.ext h1 h2
    change v = (0 : ℝ × ℝ)
    exact hvpair
  obtain ⟨V, hV, hy0V, hVinj⟩ :=
    exists_injOn_nhds_of_injective_mfderiv (I := I) hΦs himm
  let H : ℝ × ℝ → ℝ := fun p => g (Φ p)
  have hHs : ContMDiff (𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ H := hg.comp hΦs
  have hHd : ContDiff ℝ ∞ H := hHs.contDiff
  have hHslice : HasDerivAt (fun s : ℝ => H (s, t0))
      (mfderiv I 𝓘(ℝ, ℝ) g (γ t0) (X (γ t0))) 0 := by
    have h := hasDerivAt_df_comp_integralCurve g hg X
      (curveAt_integralCurve X hcomplete (γ t0)) 0
    have hfun : (fun s : ℝ => H (s, t0)) =
        g ∘ curveAt X hcomplete (γ t0) := rfl
    rw [hfun]
    rw [curveAt_zero X hcomplete (γ t0)] at h
    exact h
  have hHslice' : HasDerivAt (fun s : ℝ => H (s, t0))
      (fderiv ℝ H (0, t0) (1, 0)) 0 := by
    have hHdiff : DifferentiableAt ℝ H (0, t0) := hHd.differentiable (by simp) (0, t0)
    simpa only [Function.comp_def] using
      hHdiff.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t0))
  have hHval : fderiv ℝ H (0, t0) (1, 0) =
      mfderiv I 𝓘(ℝ, ℝ) g (γ t0) (X (γ t0)) :=
    (hHslice.unique hHslice').symm
  have hHne : fderiv ℝ H (0, t0) (1, 0) ≠ 0 := by
    rw [hHval]
    exact htrans t0
  have hHcont : ContinuousAt (fun p : ℝ × ℝ => fderiv ℝ H p (1, 0)) (0, t0) := by
    have hfd : ContinuousAt (fderiv ℝ H) (0, t0) :=
      (hHd.contDiffAt.continuousAt_fderiv (by simp))
    exact hfd.clm_apply continuousAt_const
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, t0), fderiv ℝ H p (1, 0) ≠ 0 :=
    hHcont.eventually_ne hHne
  obtain ⟨ρV, hρV, hρVball⟩ := Metric.isOpen_iff.mp hV (0, t0) hy0V
  obtain ⟨ρN, hρN, hρNball⟩ := Metric.eventually_nhds_iff.mp hev
  let ε : ℝ := min (ρV / 2) (ρN / 2)
  have hε : 0 < ε := by
    dsimp only [ε]
    exact lt_min (half_pos hρV) (half_pos hρN)
  have hεV : ε < ρV := by
    dsimp only [ε]
    have hle : min (ρV / 2) (ρN / 2) ≤ ρV / 2 := min_le_left _ _
    linarith
  have hεN : ε < ρN := by
    dsimp only [ε]
    have hle : min (ρV / 2) (ρN / 2) ≤ ρN / 2 := min_le_right _ _
    linarith
  have hdistV : ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (t0 - ε) (t0 + ε),
      dist p (0, t0) < ρV := by
    intro p hp
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    simp only [sub_zero]
    constructor
    · exact abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    · exact abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hdistN : ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (t0 - ε) (t0 + ε),
      dist p (0, t0) < ρN := by
    intro p hp
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    simp only [sub_zero]
    constructor
    · exact abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    · exact abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  refine ⟨ε, hε, Φ, rfl, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    exact hVinj (hρVball (hdistV p hp)) (hρVball (hdistV q hq)) hpq
  · intro p hp
    exact hlevΦ p
  · intro p hp
    exact hρNball (hdistN p hp)



theorem linearIndependent_deriv_vectorField_of_transverse_coordinate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [I.Boundaryless]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : M → F} {γ : ℝ → M} {t : ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hG : ContMDiffAt I 𝓘(ℝ, F) ∞ G (γ t))
    (X : (x : M) → TangentSpace I x)
    (hlevel : HasDerivAt (fun s : ℝ => G (γ s)) 0 t)
    (hγ' : mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) ≠ 0)
    (hX : mfderiv I 𝓘(ℝ, F) G (γ t) (X (γ t)) ≠ 0) :
    LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) : TangentSpace I (γ t)), X (γ t)] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hGd : MDifferentiableAt I 𝓘(ℝ, F) G (γ t) := hG.mdifferentiableAt (by simp)
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := hγ.mdifferentiableAt (by simp)
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (G ∘ γ) t
      ((mfderiv I 𝓘(ℝ, F) G (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) I γ t)) :=
    hGd.hasMFDerivAt.comp t hγd.hasMFDerivAt
  have hlevel' : HasDerivAt (G ∘ γ) 0 t := hlevel
  have hfderiv := hasDerivAt_iff_hasFDerivAt.mp hlevel'
  have hmfzero : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (G ∘ γ) t =
      (1 : ℝ →L[ℝ] ℝ).smulRight (0 : F) := by
    rw [mfderiv_eq_fderiv, hfderiv.fderiv]
    apply ContinuousLinearMap.ext
    intro a
    rfl
  have hDzero : ((mfderiv I 𝓘(ℝ, F) G (γ t)).comp
      (mfderiv 𝓘(ℝ, ℝ) I γ t)) = 0 := by
    rw [← hcomp.mfderiv, hmfzero]
    apply ContinuousLinearMap.ext
    intro a
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
    change a • (0 : F) =
      (0 : F)
    simp
  have hdγ : (mfderiv I 𝓘(ℝ, F) G (γ t)) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 0 := by
    have h := congrArg (fun L : ℝ →L[ℝ] F => L 1) hDzero
    change (mfderiv I 𝓘(ℝ, F) G (γ t)) ((mfderiv 𝓘(ℝ, ℝ) I γ t) (1 : ℝ)) =
      (0 : F) at h
    exact h
  have hmap := congrArg (mfderiv I 𝓘(ℝ, F) G (γ t)) hab
  have hmap' : a • (mfderiv I 𝓘(ℝ, F) G (γ t)) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) +
      b • (mfderiv I 𝓘(ℝ, F) G (γ t)) (X (γ t)) = 0 := by
    simpa [map_add, map_smul] using hmap
  rw [hdγ, smul_zero, zero_add] at hmap'
  have hb : b = 0 := by
    rcases smul_eq_zero.1 hmap' with h | h
    · exact h
    · exact absurd h hX
  subst hb
  rw [zero_smul, add_zero] at hab
  have ha : a = 0 := by
    rcases smul_eq_zero.1 hab with h | h
    · exact h
    · exact absurd h hγ'
  exact ⟨ha, rfl⟩

end DifferentialGeometry.Analysis.ODE
