module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import DifferentialGeometry.Geometry.Bundle.SectionExtension
public import DifferentialGeometry.Topology.Morse.Handle.Partners.PartnerSard

public section

set_option autoImplicit false

open Set Filter Function

open scoped _root_.Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.Topology.Morse

open DifferentialGeometry.Topology.Morse.Handle.Partners
open DifferentialGeometry.Topology.Morse.Attachment.ModelCell (morseNorm morseNormalForm negPart posPart)

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
variable {f : M → ℝ} {a b : ℝ} {crit : Finset M}

theorem exists_annulus_velocity (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    {c c' : ℝ} (hcc' : c < c') (hab : a < c ∧ c' < b)
    (hband : ∀ y, f y ∈ Icc c c' → ∀ p (hp : p ∈ crit),
      y ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R')
    {A : ℝ → ℝ → M} {γ β : ℝ → M} (hA : isLevelAnnulus D c c' A γ β) :
    ∃ W₀ : ℝ → ℝ → (Fin n → ℝ),
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
        (fun z : ℝ × ℝ => (⟨A z.1 z.2, W₀ z.1 z.2⟩ : TangentBundle I M)) ∧
      (∀ θ s, W₀ (θ + 1) s = W₀ θ s) ∧
      (∀ θ, ∀ s ∈ Icc (0 : ℝ) 1,
        mfderiv I 𝓘(ℝ, ℝ) f (A θ s) (W₀ θ s : TangentSpace I (A θ s)) = 0) ∧
      (∃ η > 0, ∀ θ s, s ∈ Icc 0 η ∪ Icc (1 - η) 1 → W₀ θ s = 0) ∧
      ∀ θ s, mfderiv 𝓘(ℝ, ℝ) I (fun s' => A θ s') s (1 : ℝ) =
        (-(c' - c)) • ((show TangentSpace I (A θ s) from W₀ θ s) + D.V (A θ s)) := by
  obtain ⟨hAs, hper, hlev, -, -, η, hη, hleft, hright⟩ := hA
  set Δ : ℝ := c' - c with hΔdef
  have hΔ : Δ ≠ 0 := by rw [hΔdef]; linarith
  let Vf : M → (Fin n → ℝ) := fun x => D.V x
  let dA : ℝ → ℝ → (Fin n → ℝ) := fun θ s => mfderiv 𝓘(ℝ, ℝ) I (fun s' => A θ s') s (1 : ℝ)
  let W₀ : ℝ → ℝ → (Fin n → ℝ) := fun θ s => (-Δ⁻¹) • dA θ s - Vf (A θ s)
  have hW₀dA : ∀ θ s, dA θ s = (-Δ) • (W₀ θ s + Vf (A θ s)) := by
    intro θ s
    simp only [W₀, sub_add_cancel, smul_smul]
    rw [neg_mul_neg, mul_inv_cancel₀ hΔ, one_smul]
  have huniq : ∀ (g₁ g₂ : ℝ → M) (S : Set ℝ) (s : ℝ)
      (g₁' : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] TangentSpace I (g₁ s))
      (g₂' : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] TangentSpace I (g₂ s)),
      UniqueDiffWithinAt ℝ S s → s ∈ S → (∀ x ∈ S, g₁ x = g₂ x) →
      HasMFDerivAt 𝓘(ℝ, ℝ) I g₁ s g₁' → HasMFDerivAt 𝓘(ℝ, ℝ) I g₂ s g₂' →
      (g₁' 1 : Fin n → ℝ) = g₂' 1 := by
    intro g₁ g₂ S s g₁' g₂' hU hs heq h₁ h₂
    have h2 := (h₂.hasMFDerivWithinAt (s := S)).congr_mono (f₁ := g₁) heq (heq s hs) subset_rfl
    have := hU.uniqueMDiffWithinAt.eq h₁.hasMFDerivWithinAt h2
    rw [this]
    rfl
  have huniqR : ∀ (g₁ g₂ : ℝ → ℝ) (S : Set ℝ) (s : ℝ)
      (g₁' : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (g₁ s))
      (g₂' : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (g₂ s)),
      UniqueDiffWithinAt ℝ S s → s ∈ S → (∀ x ∈ S, g₁ x = g₂ x) →
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g₁ s g₁' → HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g₂ s g₂' →
      (g₁' 1 : ℝ) = g₂' 1 := by
    intro g₁ g₂ S s g₁' g₂' hU hs heq h₁ h₂
    have h2 := (h₂.hasMFDerivWithinAt (s := S)).congr_mono (f₁ := g₁) heq (heq s hs) subset_rfl
    have := hU.uniqueMDiffWithinAt.eq h₁.hasMFDerivWithinAt h2
    rw [this]
    rfl
  have hsl : ∀ θ, ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s' => A θ s') := fun θ =>
    show ContMDiff 𝓘(ℝ, ℝ) I ∞ (uncurry A ∘ fun s' : ℝ => (θ, s')) from
      hAs.comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id))
  have hsd : ∀ θ s, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s' => A θ s') s
      (mfderiv 𝓘(ℝ, ℝ) I (fun s' => A θ s') s) := fun θ s =>
    ((hsl θ).mdifferentiableAt (by simp)).hasMFDerivAt
  have hend : ∀ θ s, s ∈ Icc 0 η ∪ Icc (1 - η) 1 → dA θ s = (-Δ) • Vf (A θ s) := by
    intro θ s hs
    rcases hs with hs | hs
    · have hIC := (D.isMIntegralCurve_flow (γ θ)).comp_mul (-Δ) s
      have heq : ∀ x ∈ Icc 0 η, A θ x = ((fun t => D.flow t (γ θ)) ∘ fun x => x * -Δ) x := by
        intro x hx
        simp only [comp_apply, mul_neg]
        exact hleft θ x hx
      have := huniq _ _ _ s _ _ ((uniqueDiffOn_Icc hη) s hs) hs heq (hsd θ s) hIC
      refine this.trans ?_
      simp only [Pi.smul_apply, comp_apply, Vf]
      rw [mul_neg, ← hleft θ s hs]
      exact one_smul ℝ ((-Δ) • Vf (A θ s))
    · have hIC := (((D.isMIntegralCurve_flow (β θ)).comp_add Δ).comp_mul (-Δ)) s
      have heq : ∀ x ∈ Icc (1 - η) 1, A θ x =
          (((fun t => D.flow t (β θ)) ∘ fun x => x + Δ) ∘ fun x => x * -Δ) x := by
        intro x hx
        simp only [comp_apply]
        rw [hright θ x hx]
        congr 1
        ring
      have hU : UniqueDiffWithinAt ℝ (Icc (1 - η) 1) s :=
        (uniqueDiffOn_Icc (by linarith)) s hs
      have := huniq _ _ _ s _ _ hU hs heq (hsd θ s) hIC
      refine this.trans ?_
      simp only [Pi.smul_apply, comp_apply, Vf]
      rw [show D.flow (s * -Δ + Δ) (β θ) = A θ s from (heq s hs).symm]
      exact one_smul ℝ ((-Δ) • Vf (A θ s))
  refine ⟨W₀, ?_, ?_, ?_, ?_, fun θ s => hW₀dA θ s⟩
  · have hchain : ∀ θ s, mfderiv 𝓘(ℝ, ℝ × ℝ) I (uncurry A) (θ, s) ((0 : ℝ), (1 : ℝ)) = dA θ s := by
      intro θ s
      have hg : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s' : ℝ => (θ, s')) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight ((0 : ℝ), (1 : ℝ))) :=
        ((hasDerivAt_const s θ).prodMk (hasDerivAt_id s)).hasFDerivAt.hasMFDerivAt
      have hU : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (uncurry A) (θ, s)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (uncurry A) (θ, s)) :=
        (hAs.mdifferentiableAt (by simp)).hasMFDerivAt
      have hc := (hU.comp s hg).mfderiv
      simp only [dA]
      rw [show (fun s' => A θ s') = uncurry A ∘ (fun s' : ℝ => (θ, s')) from rfl, hc]
      exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I (uncurry A) (θ, s))
        (one_smul ℝ ((0 : ℝ), (1 : ℝ))).symm
    have hT : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
        (fun z : ℝ × ℝ => (⟨A z.1 z.2, dA z.1 z.2⟩ : TangentBundle I M)) := by
      have h1 := hAs.contMDiff_tangentMap (m := ∞) (by simp)
      have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
          (fun z : ℝ × ℝ => (⟨z, ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) := by
        let g : ℝ × ℝ → ModelProd (ℝ × ℝ) (ℝ × ℝ) := fun z => (z, ((0 : ℝ), (1 : ℝ)))
        have h0 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ g := by
          have hcd : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (z, ((0 : ℝ), (1 : ℝ)))) :=
            contDiff_id.prodMk contDiff_const
          have h := contMDiff_iff_contDiff.2 hcd
          rw [modelWithCornersSelf_prod] at h
          exact h
        exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h0
      refine (h1.comp h2).congr fun z => ?_
      obtain ⟨θ, s⟩ := z
      change (⟨A θ s, dA θ s⟩ : TangentBundle I M) =
        ⟨uncurry A (θ, s), mfderiv 𝓘(ℝ, ℝ × ℝ) I (uncurry A) (θ, s) ((0 : ℝ), (1 : ℝ))⟩
      rw [hchain]
      rfl
    have hVA : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
        (fun z : ℝ × ℝ => (⟨A z.1 z.2, D.V (A z.1 z.2)⟩ : TangentBundle I M)) :=
      D.smooth.comp hAs
    intro z₀
    have hT0 := Bundle.contMDiffAt_totalSpace_iff.1 (hT z₀)
    have hV0 := Bundle.contMDiffAt_totalSpace_iff.1 (hVA z₀)
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨hAs.contMDiffAt, ?_⟩
    have hev : ∀ᶠ z in 𝓝 z₀, A z.1 z.2 ∈
        (trivializationAt (Fin n → ℝ) (TangentSpace I) (A z₀.1 z₀.2)).baseSet :=
      hAs.continuous.continuousAt.preimage_mem_nhds
        ((trivializationAt (Fin n → ℝ) (TangentSpace I) (A z₀.1 z₀.2)).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt _ _ _))
    have hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun _ : ℝ × ℝ => (-Δ⁻¹ : ℝ)) z₀ :=
      contMDiffAt_const
    refine ((hc.smul hT0.2).sub hV0.2).congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    have hlin := (trivializationAt (Fin n → ℝ) (TangentSpace I) (A z₀.1 z₀.2)).linear ℝ hz
    change ((trivializationAt (Fin n → ℝ) (TangentSpace I) (A z₀.1 z₀.2))
      ⟨A z.1 z.2, (-Δ⁻¹) • (show TangentSpace I (A z.1 z.2) from dA z.1 z.2) -
        D.V (A z.1 z.2)⟩).2 = _
    rw [hlin.map_sub, hlin.map_smul]
    rfl
  · intro θ s
    have hfun : (fun s' => A (θ + 1) s') = fun s' => A θ s' := funext fun s' => hper θ s'
    simp only [W₀, dA]
    rw [hfun, hper]
  · intro θ s hs
    have hΔpos : 0 < Δ := by rw [hΔdef]; linarith
    have hfx : f (A θ s) = c + s * Δ := hlev θ s hs
    have hV1 : dfV I f D.V (A θ s) = -1 := by
      refine D.unit (A θ s) ?_ fun p hp hmem => hband (A θ s) ?_ p hp
        (D.smallBall_subset_image_ball p hp hmem)
      · rw [mem_preimage, hfx]
        constructor <;> nlinarith [hs.1, hs.2]
      · rw [hfx]
        constructor <;> nlinarith [hs.1, hs.2]
    have hfd : mfderiv I 𝓘(ℝ, ℝ) f (A θ s) (dA θ s : TangentSpace I (A θ s)) = Δ := by
      have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ fun s' => A θ s') s
          ((mfderiv I 𝓘(ℝ, ℝ) f (A θ s)).comp (mfderiv 𝓘(ℝ, ℝ) I (fun s' => A θ s') s)) :=
        ((hf.smooth.mdifferentiableAt (by simp)).hasMFDerivAt).comp s (hsd θ s)
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => c + id x * Δ) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (1 * Δ)) :=
        (((hasDerivAt_id s).mul_const Δ).const_add c).hasFDerivAt.hasMFDerivAt
      have := huniqR _ _ (Icc 0 1) s _ _ ((uniqueDiffOn_Icc zero_lt_one) s hs) hs
        (fun x hx => hlev θ x hx) h1 h2
      refine this.trans ?_
      change (1 : ℝ) • (1 * Δ) = Δ
      simp
    have hV1' : mfderiv I 𝓘(ℝ, ℝ) f (A θ s) (D.V (A θ s)) = -1 := hV1
    calc mfderiv I 𝓘(ℝ, ℝ) f (A θ s) ((-Δ⁻¹) • dA θ s - Vf (A θ s))
        = mfderiv I 𝓘(ℝ, ℝ) f (A θ s)
            ((-Δ⁻¹) • (show TangentSpace I (A θ s) from dA θ s) - D.V (A θ s)) := rfl
      _ = (-Δ⁻¹) • mfderiv I 𝓘(ℝ, ℝ) f (A θ s) (dA θ s : TangentSpace I (A θ s)) -
            mfderiv I 𝓘(ℝ, ℝ) f (A θ s) (D.V (A θ s)) := by rw [map_sub, map_smul]
      _ = 0 := by
        rw [hfd, hV1']
        change (-Δ⁻¹) * Δ - (-1) = (0 : ℝ)
        field_simp
        ring
  · refine ⟨η, hη, fun θ s hs => ?_⟩
    simp only [W₀]
    rw [hend θ s hs, smul_smul, neg_mul_neg, inv_mul_cancel₀ hΔ, one_smul, sub_self]

theorem exists_levelTangent_extension [SigmaCompactSpace M] (hf : MorseStrip I f a b)
    (D : GradientLikeStrip I f a b crit) {c c' : ℝ} (hcc' : c < c') (hab : a < c ∧ c' < b)
    (hband : ∀ y, f y ∈ Icc c c' → ∀ p (hp : p ∈ crit),
      y ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R')
    {A : ℝ → ℝ → M} {γ β : ℝ → M} (hA : isLevelAnnulus D c c' A γ β)
    {W₀ : ℝ → ℝ → (Fin n → ℝ)}
    (hW₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
      (fun z : ℝ × ℝ => (⟨A z.1 z.2, W₀ z.1 z.2⟩ : TangentBundle I M)))
    (hW₀per : ∀ θ s, W₀ (θ + 1) s = W₀ θ s)
    (hW₀f : ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1,
      mfderiv I 𝓘(ℝ, ℝ) f (A θ s) (W₀ θ s : TangentSpace I (A θ s)) = 0)
    (hW₀end : ∃ η > 0, ∀ θ s, s ∈ Icc 0 η ∪ Icc (1 - η) 1 → W₀ θ s = 0) :
    ∃ W : (x : M) → TangentSpace I x,
      ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => (⟨x, W x⟩ : TangentBundle I M)) ∧
      IsCompact (tsupport W) ∧ tsupport W ⊆ f ⁻¹' Ioo c c' ∧
      (∀ p (hp : p ∈ crit),
        Disjoint (tsupport W) ((D.chart p hp).χ '' {y | morseNorm n y ≤ D.rm p hp})) ∧
      (∀ x, mfderiv I 𝓘(ℝ, ℝ) f x (W x) = 0) ∧
      ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1, W (A θ s) = W₀ θ s := by
  obtain ⟨hAs, hAper, hAf, hAinj, hAθ, -⟩ := hA
  obtain ⟨η₁, hη₁, hW₀e⟩ := hW₀end
  have hΔ : 0 < c' - c := sub_pos.2 hcc'
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := hf.smooth
  have hrank : ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I (fun θ' => A θ' s) θ (1 : ℝ) : Fin n → ℝ),
        (mfderiv 𝓘(ℝ, ℝ) I (fun s' => A θ s') s (1 : ℝ) : Fin n → ℝ)] := by
    intro θ s hs
    have hθd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun θ' => A θ' s) θ := by
      have h1 : ContMDiff 𝓘(ℝ, ℝ) I ∞ (uncurry A ∘ fun θ' => (θ', s)) :=
        hAs.comp (contDiff_id.prodMk contDiff_const).contMDiff
      exact h1.mdifferentiableAt (by simp)
    have hsd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s' => A θ s') s := by
      have h1 : ContMDiff 𝓘(ℝ, ℝ) I ∞ (uncurry A ∘ fun s' => (θ, s')) :=
        hAs.comp (contDiff_const.prodMk contDiff_id).contMDiff
      exact h1.mdifferentiableAt (by simp)
    have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (A θ s) := hfs.mdifferentiableAt (by simp)
    have h1 : mfderiv I 𝓘(ℝ, ℝ) f (A θ s)
        (mfderiv 𝓘(ℝ, ℝ) I (fun θ' => A θ' s) θ (1 : ℝ)) = 0 := by
      have hc := mfderiv_comp θ hfd hθd
      have hconst : (f ∘ fun θ' => A θ' s) = fun _ => c + s * (c' - c) :=
        funext fun θ' => hAf θ' s hs
      rw [hconst, mfderiv_const] at hc
      have := DFunLike.congr_fun hc (1 : ℝ)
      exact this.symm.trans rfl
    have h2 : mfderiv I 𝓘(ℝ, ℝ) f (A θ s)
        (mfderiv 𝓘(ℝ, ℝ) I (fun s' => A θ s') s (1 : ℝ)) = c' - c := by
      have hc := mfderiv_comp s hfd hsd
      have hgd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ fun s' => A θ s') s := hfd.comp s hsd
      have hgd' : DifferentiableAt ℝ (f ∘ fun s' => A θ s') s :=
        mdifferentiableAt_iff_differentiableAt.1 hgd
      rw [mfderiv_eq_fderiv] at hc
      have h3 : fderiv ℝ (f ∘ fun s' => A θ s') s 1 = c' - c := by
        rw [fderiv_apply_one_eq_deriv]
        refine UniqueDiffWithinAt.eq_deriv (Icc (0 : ℝ) 1) (uniqueDiffOn_Icc zero_lt_one s hs)
          hgd'.hasDerivAt.hasDerivWithinAt ?_
        have ha : HasDerivAt (fun s' : ℝ => c + s' * (c' - c)) (c' - c) s := by
          simpa using ((hasDerivAt_id s).mul_const (c' - c)).const_add c
        exact ha.hasDerivWithinAt.congr (fun s' hs' => hAf θ s' hs') (hAf θ s hs)
      exact (DFunLike.congr_fun hc (1 : ℝ)).symm.trans h3
    rw [LinearIndependent.pair_iff]
    intro t₁ t₂ ht
    have hL := congrArg (fun v => mfderiv I 𝓘(ℝ, ℝ) f (A θ s) v) ht
    simp only [map_add, map_smul, map_zero] at hL
    rw [h1, h2] at hL
    have ht2 : t₂ = 0 := by
      have h4 : t₂ * (c' - c) = 0 := by
        rw [smul_zero, zero_add] at hL
        exact hL
      rcases mul_eq_zero.1 h4 with h | h
      · exact h
      · exact absurd h hΔ.ne'
    refine ⟨?_, ht2⟩
    rw [ht2, zero_smul, add_zero] at ht
    rcases smul_eq_zero.1 ht with h | h
    · exact h
    · exact absurd h (hAθ θ s hs)
  let O : Set M := ⋂ q : {p // p ∈ crit},
    ((D.chart q.1 q.2).χ '' {y | morseNorm n y ≤ D.rm q.1 q.2})ᶜ
  have hOo : IsOpen O := isOpen_iInter_of_finite fun q =>
    ((D.chart q.1 q.2).isCompact_image_le (D.rm_lt_R' q.1 q.2)).isClosed.isOpen_compl
  have hAO : ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1, A θ s ∈ O := by
    intro θ s hs
    simp only [O, mem_iInter, mem_compl_iff]
    intro q hq
    have hlev : f (A θ s) ∈ Icc c c' := by
      rw [hAf θ s hs]
      constructor <;> nlinarith [hs.1, hs.2]
    refine hband (A θ s) hlev q.1 q.2 ?_
    exact image_mono (fun y hy => mem_ball_of_morseNorm_lt
      (lt_of_le_of_lt hy (D.rm_lt_R' q.1 q.2))) hq
  obtain ⟨Ŵ, hŴs, hŴc, hŴO, hŴA⟩ :=
    DifferentialGeometry.Bundle.exists_compactly_supported_section_extension_along_annulus hAs hAper hAinj hrank hW₀ hW₀per hOo hAO
  set η : ℝ := min η₁ (1 / 4) with hηdef
  have hη : 0 < η := lt_min hη₁ (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hηη₁ : η ≤ η₁ := min_le_left _ _
  let bκ : ContDiffBump ((c + c') / 2) :=
    ⟨(c' - c) / 2 - η * (c' - c), (c' - c) / 2 - η * (c' - c) / 2,
      by nlinarith, by nlinarith⟩
  let κ : ℝ → ℝ := bκ
  have hκs : ContDiff ℝ ∞ κ := bκ.contDiff
  have hκ1 : ∀ t ∈ Icc (c + η * (c' - c)) (c' - η * (c' - c)), κ t = 1 := by
    intro t ht
    apply bκ.one_of_mem_closedBall
    have hr : bκ.rIn = (c' - c) / 2 - η * (c' - c) := rfl
    rw [Real.closedBall_eq_Icc, hr]
    constructor <;> linarith [ht.1, ht.2]
  have hκsupp : tsupport κ ⊆ Ioo c c' := by
    intro t ht
    have ht' : t ∈ Metric.closedBall ((c + c') / 2) bκ.rOut := bκ.tsupport_eq ▸ ht
    rw [Real.closedBall_eq_Icc] at ht'
    have hr : bκ.rOut = (c' - c) / 2 - η * (c' - c) / 2 := rfl
    rw [hr] at ht'
    constructor <;> nlinarith [ht'.1, ht'.2]
  let W' : (x : M) → TangentSpace I x := fun x => κ (f x) • Ŵ x
  have hW's : ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
      (fun x => (⟨x, W' x⟩ : TangentBundle I M)) :=
    (hκs.contMDiff.comp hfs).smul_section hŴs
  have hdf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (dfV I f W') := by
    have ht : ContMDiff I.tangent 𝓘(ℝ, ℝ).tangent ∞ (tangentMap I 𝓘(ℝ, ℝ) f) :=
      hfs.contMDiff_tangentMap (by simp)
    have hsnd : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : ModelProd ℝ ℝ => p.2) := by
      rw [← modelWithCornersSelf_prod]
      exact contDiff_snd.contMDiff
    have h1 := hsnd.comp
      (contMDiff_tangentBundleModelSpaceHomeomorph.comp (ht.comp hW's))
    refine h1.congr fun x => ?_
    rfl
  let W : (x : M) → TangentSpace I x := fun x => W' x + dfV I f W' x • D.V x
  have hWs : ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
      (fun x => (⟨x, W x⟩ : TangentBundle I M)) :=
    hW's.add_section (hdf.smul_section D.smooth)
  have hW'0 : ∀ x, W' x = 0 → W x = 0 := by
    intro x hx
    have hd : dfV I f W' x = 0 := by
      change NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, ℝ) f x (W' x)) = 0
      rw [hx, map_zero, map_zero]
    change W' x + dfV I f W' x • D.V x = 0
    rw [hd, hx, zero_smul, add_zero]
  have hsuppW : support W ⊆ support Ŵ ∩ f ⁻¹' support κ := by
    intro x hx
    have hW'x : W' x ≠ 0 := fun h => hx (hW'0 x h)
    have := smul_ne_zero_iff.1 hW'x
    exact ⟨this.2, this.1⟩
  have htsW : tsupport W ⊆ tsupport Ŵ ∩ f ⁻¹' tsupport κ :=
    closure_minimal (hsuppW.trans (inter_subset_inter subset_closure (preimage_mono subset_closure)))
      ((isClosed_tsupport _).inter ((isClosed_tsupport _).preimage hfs.continuous))
  have hnotO : ∀ x ∈ O, ∀ p (hp : p ∈ crit),
      x ∉ (D.chart p hp).χ '' {y | morseNorm n y ≤ D.rm p hp} := by
    intro x hx p hp
    simp only [O, mem_iInter, mem_compl_iff] at hx
    exact hx ⟨p, hp⟩
  refine ⟨W, hWs, hŴc.of_isClosed_subset (isClosed_tsupport _) (htsW.trans inter_subset_left),
    fun x hx => hκsupp (htsW hx).2, ?_, ?_, ?_⟩
  · intro p hp
    exact Set.disjoint_left.2 fun x hx hx' => hnotO x (hŴO (htsW hx).1) p hp hx'
  · intro x
    by_cases hx : W' x = 0
    · rw [hW'0 x hx, map_zero]
    have hW'x := smul_ne_zero_iff.1 hx
    have hfx : f x ∈ Ioo c c' := hκsupp (subset_closure hW'x.1)
    have hxO : x ∈ O := hŴO (subset_closure hW'x.2)
    have hu : NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, ℝ) f x (D.V x)) = -1 := by
      refine D.unit x ⟨by linarith [hfx.1, hab.1], by linarith [hfx.2, hab.2]⟩ ?_
      intro p hp hmem
      refine hnotO x hxO p hp (image_mono (fun y hy => ?_) hmem)
      exact le_of_lt (lt_trans hy (D.r₀_lt_rm p hp))
    have hu' : mfderiv I 𝓘(ℝ, ℝ) f x (D.V x) =
        (NormedSpace.fromTangentSpace (f x)).symm (-1) := by
      rw [← hu]
      exact ((NormedSpace.fromTangentSpace (f x)).symm_apply_apply _).symm
    change mfderiv I 𝓘(ℝ, ℝ) f x (W' x + dfV I f W' x • D.V x) = 0
    rw [map_add, map_smul (mfderiv I 𝓘(ℝ, ℝ) f x) (dfV I f W' x) (D.V x), hu']
    have hr : ∀ r : ℝ, r + r • (-1 : ℝ) = 0 := fun r => by simp
    exact hr _
  · intro θ s hs
    have hW'A : W' (A θ s) = W₀ θ s := by
      change κ (f (A θ s)) • Ŵ (A θ s) = W₀ θ s
      rw [hŴA θ s hs]
      by_cases hmid : η ≤ s ∧ s ≤ 1 - η
      · rw [hκ1 _ ?_]
        · exact one_smul ℝ (W₀ θ s)
        rw [hAf θ s hs]
        constructor <;> nlinarith [hmid.1, hmid.2]
      · have hend : s ∈ Icc 0 η₁ ∪ Icc (1 - η₁) 1 := by
          rcases not_and_or.1 hmid with h | h
          · left; exact ⟨hs.1, by linarith [not_le.1 h]⟩
          · right; exact ⟨by linarith [not_le.1 h], hs.2⟩
        rw [hW₀e θ s hend]
        exact (smul_zero (κ (f (A θ s))) : κ (f (A θ s)) • (0 : Fin n → ℝ) = 0)
    have hd : dfV I f W' (A θ s) = 0 := by
      change NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, ℝ) f (A θ s) (W' (A θ s))) = 0
      rw [hW'A, hW₀f θ s hs, map_zero]
    change W' (A θ s) + dfV I f W' (A θ s) • D.V (A θ s) = W₀ θ s
    rw [hd, zero_smul, add_zero, hW'A]

theorem exists_gradientLike_flow_eq_of_level_annulus [SigmaCompactSpace M] (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    {c c' : ℝ} (hcc' : c < c') (hab : a < c ∧ c' < b)
    (hband : ∀ y, f y ∈ Icc c c' → ∀ p (hp : p ∈ crit),
      y ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R')
    {A : ℝ → ℝ → M} {γ β : ℝ → M} (hA : isLevelAnnulus D c c' A γ β) :
    ∃ D₂ : GradientLikeStrip I f a b crit,
      (∀ p hp, (D₂.chart p hp).χ = (D.chart p hp).χ ∧ (D₂.chart p hp).k = (D.chart p hp).k ∧
        (D₂.chart p hp).R = (D.chart p hp).R ∧ (D₂.chart p hp).R' = (D.chart p hp).R' ∧
        (D₂.chart p hp).r₀ = (D.chart p hp).r₀) ∧
      (∀ p hp, D₂.rm p hp = D.rm p hp) ∧
      (∃ K : Set M, IsCompact K ∧ K ⊆ f ⁻¹' Ioo c c' ∧ ∀ x, x ∉ K → D₂.V x = D.V x) ∧
      ∀ θ, D₂.flow (c' - c) (β θ) = γ θ := by
  obtain ⟨W₀, hW₀, hW₀per, hW₀f, hW₀end, hW₀der⟩ := exists_annulus_velocity hf D hcc' hab hband hA
  obtain ⟨W, hWs, hWc, hWsupp, hWdisj, hWf, hWA⟩ :=
    exists_levelTangent_extension hf D hcc' hab hband hA hW₀ hW₀per hW₀f hW₀end
  have hdf : ∀ x, dfV I f W x = 0 := by
    intro x
    unfold dfV
    rw [hWf x, map_zero]
  have hWmodel : ∀ p (hp : p ∈ crit), ∀ y, morseNorm n y < D.rm p hp →
      W ((D.chart p hp).χ y) = 0 := by
    intro p hp y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact Set.disjoint_left.1 (hWdisj p hp) hmem ⟨y, le_of_lt hy, rfl⟩
  have hadd : ∀ x, dfV I f (fun x => D.V x + W x) x = dfV I f D.V x := by
    intro x
    rw [dfV_add, hdf x, add_zero]
  have hcomp : IsCompact (tsupport (fun x => D.V x + W x)) := by
    refine (D.compact.union hWc).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => ?_) (D.compact.union hWc).isClosed)
    by_contra h
    rw [mem_union, not_or] at h
    apply hx
    simp only
    rw [image_eq_zero_of_notMem_tsupport h.1, image_eq_zero_of_notMem_tsupport h.2]
    exact add_zero (0 : Fin n → ℝ)
  let D₂ : GradientLikeStrip I f a b crit :=
    { V := fun x => D.V x + W x
      smooth := D.smooth.add_section hWs
      compact := hcomp
      rate := fun x => by
        have h := hadd x
        unfold dfV at h
        rw [h]
        exact D.rate x
      chart := D.chart
      disjoint := D.disjoint
      inStrip := D.inStrip
      unit := fun x hx hno => by
        have h := hadd x
        unfold dfV at h
        rw [h]
        exact D.unit x hx hno
      neg := fun x hx hnc => by
        have h := hadd x
        unfold dfV at h
        rw [h]
        exact D.neg x hx hnc
      rm := D.rm
      hrm := D.hrm
      model := fun p hp y hy => by
        have hz := hWmodel p hp y hy
        change mfderiv I 𝓘(ℝ, Fin n → ℝ) (D.chart p hp).χ.symm ((D.chart p hp).χ y)
          (D.V ((D.chart p hp).χ y) + W ((D.chart p hp).χ y)) = _
        rw [hz, add_zero]
        exact D.model p hp y hy }
  have hD₂V : ∀ x, D₂.V x = D.V x + W x := fun x => rfl
  refine ⟨D₂, fun p hp => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun p hp => rfl,
    ⟨tsupport W, hWc, hWsupp, fun x hx => ?_⟩, fun θ => ?_⟩
  · rw [hD₂V, image_eq_zero_of_notMem_tsupport hx]
    exact add_zero _
  obtain ⟨η, hη, hηlo, hηhi⟩ := hA.2.2.2.2.2
  obtain ⟨η', hη', hW₀0⟩ := hW₀end
  have hΔpos : 0 < c' - c := sub_pos.2 hcc'
  set Δ := c' - c with hΔ
  set e : ℝ := min (min η η') 1 / 2 with he
  have hm0 : 0 < min (min η η') 1 := lt_min (lt_min hη hη') one_pos
  have he0 : 0 < e := by rw [he]; linarith
  have heη : e ≤ η := by
    have := (min_le_left (min η η') 1).trans (min_le_left η η')
    rw [he]; linarith
  have heη' : e ≤ η' := by
    have := (min_le_left (min η η') 1).trans (min_le_right η η')
    rw [he]; linarith
  have he1 : e < 1 := by
    have := min_le_right (min η η') 1
    rw [he]; linarith
  have hAc : Continuous (uncurry A) := hA.1.continuous
  have hσc : Continuous (fun t : ℝ => A θ (1 - t / Δ)) :=
    hAc.comp (continuous_const.prodMk (continuous_const.sub (continuous_id.div_const Δ)))
  have hstep1 : D₂.flow (e * Δ) (β θ) = D.flow (e * Δ) (β θ) := by
    apply flow_eq_of_agree_along D D₂
    intro s hs
    rw [uIcc_of_le (by positivity)] at hs
    have hs0 : 0 ≤ s / Δ := div_nonneg hs.1 hΔpos.le
    have hse : s / Δ ≤ e := by rw [div_le_iff₀ hΔpos]; linarith [hs.2]
    have hu : A θ (1 - s / Δ) = D.flow s (β θ) := by
      rw [hηhi θ (1 - s / Δ) ⟨by linarith, by linarith⟩, sub_sub_cancel,
        div_mul_cancel₀ s hΔpos.ne']
    rw [← hu, hD₂V, hWA θ _ ⟨by linarith, by linarith⟩,
      hW₀0 θ _ (Or.inr ⟨by linarith, by linarith⟩)]
    exact add_zero _
  have ht₀ : A θ (1 - e * Δ / Δ) = D₂.flow (e * Δ) (β θ) := by
    rw [hstep1, hηhi θ _ ⟨by rw [mul_div_cancel_right₀ e hΔpos.ne']; linarith,
      by rw [mul_div_cancel_right₀ e hΔpos.ne']; linarith⟩, sub_sub_cancel,
      div_mul_cancel₀ _ hΔpos.ne']
  have hgs : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s' => A θ s') :=
    hA.1.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hint : IsMIntegralCurveOn (fun t : ℝ => A θ (1 - t / Δ)) D₂.V (Ioo 0 Δ) := by
    intro t ht
    have hs0 : 0 < t / Δ := div_pos ht.1 hΔpos
    have hs1 : t / Δ < 1 := by rw [div_lt_one hΔpos]; exact ht.2
    have hh : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 1 - t / Δ) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-(1 / Δ))) := by
      apply HasFDerivAt.hasMFDerivAt
      have hd := ((hasDerivAt_id t).div_const Δ).const_sub 1
      exact hd.hasFDerivAt
    have hg := ((hgs.mdifferentiable (by simp)) (1 - t / Δ)).hasMFDerivAt
    have hc := hg.comp t hh
    have hEq : (mfderiv 𝓘(ℝ, ℝ) I (fun s' => A θ s') (1 - t / Δ)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-(1 / Δ))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (D₂.V (A θ (1 - t / Δ))) := by
      apply ContinuousLinearMap.ext_ring
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul, one_smul]
      set L := mfderiv 𝓘(ℝ, ℝ) I (fun s' => A θ s') (1 - t / Δ) with hL
      have h3 : L ((NormedSpace.fromTangentSpace (1 - t / Δ)).symm (-(1 / Δ))) = (-(1 / Δ)) • L ((NormedSpace.fromTangentSpace (1 - t / Δ)).symm 1) := by
        rw [← L.map_smul]
        congr 1
        exact (mul_one (-(1 / Δ) : ℝ)).symm
      have h5 : L ((NormedSpace.fromTangentSpace (1 - t / Δ)).symm 1) = (-Δ) • ((show TangentSpace I (A θ (1 - t / Δ)) from W₀ θ (1 - t / Δ)) +
          D.V (A θ (1 - t / Δ))) := hW₀der θ _
      change L ((NormedSpace.fromTangentSpace (1 - t / Δ)).symm (-(1 / Δ))) =
        D₂.V (A θ (1 - t / Δ))
      rw [h3, h5, smul_smul]
      have h2 : -(1 / Δ) * -Δ = 1 := by field_simp
      rw [h2, one_smul]
      change _ = D.V (A θ (1 - t / Δ)) + W (A θ (1 - t / Δ))
      rw [hWA θ _ ⟨by linarith, by linarith⟩]
      exact add_comm _ _
    exact (hc.congr_mfderiv hEq).hasMFDerivWithinAt
  have hint' : IsMIntegralCurveOn (fun t => D₂.flow t (β θ)) D₂.V (Ioo 0 Δ) :=
    fun t _ => (D₂.isMIntegralCurve_flow (β θ) t).hasMFDerivWithinAt
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (t₀ := e * Δ) ⟨by positivity, mul_lt_of_lt_one_left hΔpos he1⟩ D₂.smooth_one hint hint' ht₀
  have hcl : EqOn (fun t : ℝ => A θ (1 - t / Δ)) (fun t => D₂.flow t (β θ))
      (closure (Ioo 0 Δ)) :=
    heq.closure hσc (D₂.continuous_flow_curve (β θ))
  rw [closure_Ioo hΔpos.ne] at hcl
  have hfin := hcl (right_mem_Icc.2 hΔpos.le)
  simp only at hfin
  rw [div_self hΔpos.ne', sub_self, hηlo θ 0 ⟨le_rfl, hη.le⟩, zero_mul, neg_zero,
    GradientLikeStrip.flow_zero] at hfin
  exact hfin.symm

end

end DifferentialGeometry.Topology.Morse
