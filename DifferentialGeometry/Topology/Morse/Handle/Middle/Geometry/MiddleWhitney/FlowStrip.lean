import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleLevels
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.Def
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.TietzeExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart
  recombine)
open scoped Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.Topology
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ}

theorem exists_flowStrip (X : LevelField I f) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hinj : InjOn γ (Icc t₀ t₁))
    (hind : ∀ t ∈ Icc t₀ t₁,
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I γ t 1 : TangentSpace I (γ t)), X.Y (γ t)]) :
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) I ∞ (fun p : Fin 2 → ℝ => X.flow (p 1) (γ (p 0))) ∧
      (∀ (t : ℝ) (v : Fin 2 → ℝ),
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (fun p : Fin 2 → ℝ => X.flow (p 1) (γ (p 0))) ![t, 0] v =
          v 0 • (mfderiv 𝓘(ℝ, ℝ) I γ t 1 : TangentSpace I (γ t)) + v 1 • X.Y (γ t)) ∧
      ∃ η > 0, isInjImmersionOn I (fun p : Fin 2 → ℝ => X.flow (p 1) (γ (p 0)))
        {p | p 0 ∈ Ioo (t₀ - η) (t₁ + η) ∧ p 1 ∈ Ioo (-η) η} := by
  classical
  set F : (Fin 2 → ℝ) → M := fun p : Fin 2 → ℝ => X.flow (p 1) (γ (p 0)) with hFdef
  let Φ : ℝ × M → M := fun q => X.flow q.1 q.2
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Φ :=
    DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_compactSupport X.Y
      X.smooth X.compact
  have hΦ0 : ∀ x, X.flow 0 x = x := fun x =>
    DifferentialGeometry.Analysis.ODE.curveAt_zero _ _ x
  have hΦcurve : ∀ x, IsMIntegralCurve (fun t => X.flow t x) X.Y := fun x =>
    DifferentialGeometry.Analysis.ODE.curveAt_integralCurve _ _ x
  let π₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
  let π₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
  have hπ₀ : ∀ p, π₀ p = p 0 := fun p => rfl
  have hπ₁ : ∀ p, π₁ p = p 1 := fun p => rfl
  have hγ₀ : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) I ∞ (fun p : Fin 2 → ℝ => γ (p 0)) :=
    hγ.comp π₀.contMDiff
  have hpairS : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : Fin 2 → ℝ => (π₁ p, γ (p 0))) :=
    π₁.contMDiff.prodMk hγ₀
  have hFeq : F = Φ ∘ fun p : Fin 2 → ℝ => (π₁ p, γ (p 0)) := rfl
  have hFs : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) I ∞ F := by
    rw [hFeq]; exact hΦ.comp hpairS
  have hderiv : ∀ (t : ℝ) (v : Fin 2 → ℝ),
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) I F ![t, 0] v =
        v 0 • (mfderiv 𝓘(ℝ, ℝ) I γ t 1 : TangentSpace I (γ t)) + v 1 • X.Y (γ t) := by
    intro t v
    have hpt : (fun p : Fin 2 → ℝ => (π₁ p, γ (p 0))) ![t, 0] = ((0 : ℝ), γ t) := by simp [hπ₁]
    have hpair : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) (𝓘(ℝ, ℝ).prod I)
        (fun p : Fin 2 → ℝ => (π₁ p, γ (p 0))) ![t, 0] :=
      hpairS.mdifferentiableAt (by simp)
    have hΦd : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I Φ ((0 : ℝ), γ t) :=
      hΦ.mdifferentiable (by simp) _
    rw [hFeq]
    refine (mfderiv_comp_apply_of_eq ![t, 0] hΦd hpair hpt v).trans ?_
    rw [MDifferentiableAt.mfderiv_prod ((π₁.contMDiff (n := 1)).mdifferentiable one_ne_zero _)
      (hγ₀.mdifferentiableAt (by simp))]
    refine (mfderiv_prod_eq_add_apply hΦd).trans ?_
    have h1 : ∀ a : ℝ, (mfderiv 𝓘(ℝ, ℝ) I (fun z => Φ (z, γ t)) 0 a : Fin n → ℝ) =
        a • X.Y (γ t) := by
      intro a
      have := (hΦcurve (γ t) 0).mfderiv
      simp only [Φ]
      rw [this]
      change (1 : ℝ →L[ℝ] ℝ) a • X.Y (X.flow 0 (γ t)) = a • X.Y (γ t)
      rw [hΦ0]
      rfl
    have h2 : (fun z => Φ (0, z)) = id := funext fun z => hΦ0 z
    have h3 : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) π₁ ![t, 0] = π₁ := by
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      apply ContinuousLinearMap.ext
      intro w
      rfl
    have h4 : mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (fun p : Fin 2 → ℝ => γ (p 0)) ![t, 0] v =
        v 0 • (mfderiv 𝓘(ℝ, ℝ) I γ t 1 : TangentSpace I (γ t)) := by
      have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := hγ.mdifferentiableAt (by simp)
      have hπd : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) π₀ ![t, 0] :=
        (π₀.contMDiff (n := 1)).mdifferentiable one_ne_zero _
      have hq : π₀ ![t, 0] = t := by simp [hπ₀]
      have e1 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, Fin 2 → ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I)
        ![t, 0] (hq ▸ hγd) hπd hq v
      have e2 : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) π₀ ![t, 0] = π₀ := by
        rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
        apply ContinuousLinearMap.ext
        intro w
        rfl
      change mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (γ ∘ π₀) ![t, 0] v = _
      rw [e1, e2]
      have h5 : ∀ a : ℝ, (mfderiv 𝓘(ℝ, ℝ) I γ t a : Fin n → ℝ) =
          a • (mfderiv 𝓘(ℝ, ℝ) I γ t 1 : Fin n → ℝ) := fun a => by
        rw [← map_smul]
        exact congrArg (fun w : ℝ => (mfderiv 𝓘(ℝ, ℝ) I γ t w : Fin n → ℝ))
          (by simp : a = a • (1 : ℝ))
      rw [hπ₀]
      exact h5 (v 0)
    dsimp only
    rw [h2, mfderiv_id, h3]
    change (show Fin n → ℝ from mfderiv 𝓘(ℝ, ℝ) I (fun z => Φ (z, γ t)) 0 (π₁ v)) +
      (show Fin n → ℝ from
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (fun p : Fin 2 → ℝ => γ (p 0)) ![t, 0] v) = _
    rw [h1, h4, hπ₁, add_comm]
    rfl
  refine ⟨hFs, hderiv, ?_⟩
  let ι : ℝ → (Fin 2 → ℝ) := fun s => ![s, 0]
  have hι : Continuous ι := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  set K : Set (Fin 2 → ℝ) := ι '' Icc t₀ t₁ with hKdef
  have hK : IsCompact K := isCompact_Icc.image hι
  have hFι : ∀ s, F (ι s) = γ s := fun s => by
    simp only [hFdef, ι, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hΦ0 (γ s)
  have himmK : ∀ y ∈ K, Function.Injective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I F y) := by
    rintro _ ⟨s, hs, rfl⟩
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' := hv
    simp only [ι] at hv'
    rw [hderiv s v] at hv'
    obtain ⟨h0, h1⟩ := LinearIndependent.pair_iff.1 (hind s hs) (v 0) (v 1) hv'
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have hinjK : InjOn F K := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ hss'
    rw [hFι, hFι] at hss'
    rw [hinj hs hs' hss']
  obtain ⟨U, hUo, hKU, -, hinjU, himmU⟩ := exists_injOn_nhds_of_immersion (I := I) isOpen_univ
    ((hFs.of_le (by norm_num)).contMDiffOn) hK (subset_univ _) himmK hinjK
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hUo hKU
  have hbox : {p : Fin 2 → ℝ | p 0 ∈ Ioo (t₀ - δ) (t₁ + δ) ∧ p 1 ∈ Ioo (-δ) δ} ⊆ U := by
    rintro p ⟨⟨hp0, hp0'⟩, ⟨hp1, hp1'⟩⟩
    refine hδU (Metric.mem_thickening_iff.2 ⟨ι (max t₀ (min t₁ (p 0))), ⟨_, ⟨le_max_left _ _,
      max_le ht (min_le_left _ _)⟩, rfl⟩, ?_⟩)
    refine (dist_pi_lt_iff hδ).2 fun i => ?_
    fin_cases i
    · simp only [ι, Real.dist_eq]
      change |p 0 - max t₀ (min t₁ (p 0))| < δ
      rw [abs_sub_lt_iff]
      rcases le_total (p 0) t₁ with h | h
      · rw [min_eq_right h]
        rcases le_total t₀ (p 0) with h' | h'
        · rw [max_eq_right h']; constructor <;> linarith
        · rw [max_eq_left h']; constructor <;> linarith
      · rw [min_eq_left h, max_eq_right ht]; constructor <;> linarith
    · simp only [ι, Real.dist_eq]
      change |p 1 - 0| < δ
      rw [sub_zero, abs_lt]
      exact ⟨hp1, hp1'⟩
  exact ⟨δ, hδ, fun y hy => himmU y (hbox hy), hinjU.mono hbox⟩


theorem exists_flowStrip_zero_iff (X : LevelField I f) {γ : ℝ → M} (hγ : Continuous γ)
    {t₀ t₁ : ℝ} {s : ℕ} {G : M → EuclideanSpace ℝ (Fin s)} {O : Set M} (hO : IsOpen O)
    (hγO : ∀ t ∈ Icc t₀ t₁, γ t ∈ O)
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) ∞ G O)
    (hG0 : ∀ t ∈ Icc t₀ t₁, G (γ t) = 0)
    (htr : ∀ t ∈ Icc t₀ t₁,
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (X.Y (γ t)) ≠ 0) :
    ∃ η > 0, ∀ t ∈ Icc t₀ t₁, ∀ s' ∈ Ioo (-η) η,
      X.flow s' (γ t) ∈ O ∧ (G (X.flow s' (γ t)) = 0 ↔ s' = 0) := by
  classical
  have hΦc : Continuous (fun p : ℝ × M => X.flow p.1 p.2) :=
    DifferentialGeometry.Analysis.ODE.continuous_globalFlow_of_compactSupport X.Y X.smooth
      X.compact
  have hΦ0 : ∀ x, X.flow 0 x = x := fun x =>
    DifferentialGeometry.Analysis.ODE.curveAt_zero _ _ x
  have hcurve : ∀ x, IsMIntegralCurve (fun t => X.flow t x) X.Y := fun x =>
    DifferentialGeometry.Analysis.ODE.curveAt_integralCurve _ _ x
  let F : ℝ × ℝ → M := fun q => X.flow q.2 (γ q.1)
  have hFc : Continuous F :=
    hΦc.comp (continuous_snd.prodMk (hγ.comp continuous_fst))
  let dG : M → EuclideanSpace ℝ (Fin s) := fun x =>
    (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G x (X.Y x) : EuclideanSpace ℝ (Fin s))
  have hdG : ContinuousOn dG O :=
    continuousOn_mfderiv_apply hO (hG.of_le (by simp)) X.smooth.continuous.continuousOn
  let W : Set (ℝ × ℝ) := F ⁻¹' O ∩ (fun q : ℝ × ℝ => γ q.1) ⁻¹' O
  have hW : IsOpen W :=
    (hO.preimage hFc).inter (hO.preimage (hγ.comp continuous_fst))
  let Ψ : ℝ × ℝ → ℝ := fun q => inner ℝ (dG (γ q.1)) (dG (F q))
  have hΨ : ContinuousOn Ψ W := by
    refine ContinuousOn.inner ?_ ?_
    · exact hdG.comp (hγ.comp continuous_fst).continuousOn fun q hq => hq.2
    · exact hdG.comp hFc.continuousOn fun q hq => hq.1
  let P : Set (ℝ × ℝ) := W ∩ Ψ ⁻¹' Ioi 0
  have hP : IsOpen P := hΨ.isOpen_inter_preimage hW isOpen_Ioi
  have hsub : Icc t₀ t₁ ×ˢ ({0} : Set ℝ) ⊆ P := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    simp only [mem_singleton_iff] at hz
    subst hz
    have hF : F (t, 0) = γ t := hΦ0 (γ t)
    refine ⟨⟨?_, hγO t ht⟩, ?_⟩
    · change F (t, 0) ∈ O
      rw [hF]; exact hγO t ht
    · change 0 < inner ℝ (dG (γ t)) (dG (F (t, 0)))
      rw [hF, real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.2 (htr t ht)) 2
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hP hsub
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  have hgood : ∀ t ∈ Icc t₀ t₁, ∀ s' ∈ Ioo (-η) η, (t, s') ∈ P := by
    intro t ht s' hs'
    refine huv ⟨hu ht, hball ?_⟩
    rw [Real.ball_eq_Ioo]
    simpa using hs'
  refine ⟨η, hη, fun t ht s' hs' => ⟨(hgood t ht s' hs').1.1, ?_⟩⟩
  let h : ℝ → ℝ := fun σ => inner ℝ (dG (γ t)) (G (X.flow σ (γ t)))
  have hderiv : ∀ σ ∈ Ioo (-η) η, HasDerivAt h (Ψ (t, σ)) σ := by
    intro σ hσ
    have hmem : X.flow σ (γ t) ∈ O := (hgood t ht σ hσ).1.1
    have hGd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (X.flow σ (γ t)) :=
      ((hG.contMDiffAt (hO.mem_nhds hmem)).mdifferentiableAt (by simp))
    have hc := (hGd.hasMFDerivAt).comp σ (hcurve (γ t) σ)
    have hfd := hasMFDerivAt_iff_hasFDerivAt.1 hc
    have hf : HasDerivAt (G ∘ fun σ' => X.flow σ' (γ t)) (dG (X.flow σ (γ t))) σ := by
      refine hasDerivAt_iff_hasFDerivAt.2 (hfd.congr_fderiv ?_)
      refine ContinuousLinearMap.ext fun a => ?_
      change (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (X.flow σ (γ t)))
          ((show ℝ from a) • (X.Y (X.flow σ (γ t)) : Fin n → ℝ)) =
            (show ℝ from a) • dG (X.flow σ (γ t))
      rw [ContinuousLinearMap.map_smul]
      rfl
    have hi := (hasDerivAt_const σ (dG (γ t))).inner ℝ hf
    have hΨeq : Ψ (t, σ) = inner ℝ (dG (γ t)) (dG (X.flow σ (γ t))) +
        inner ℝ (0 : EuclideanSpace ℝ (Fin s)) ((G ∘ fun σ' => X.flow σ' (γ t)) σ) := by
      rw [inner_zero_left, add_zero]
    rw [hΨeq]
    exact hi
  have hmono : StrictMonoOn h (Ioo (-η) η) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
    · exact fun σ hσ => (hderiv σ hσ).continuousAt.continuousWithinAt
    · intro σ hσ
      rw [interior_Ioo] at hσ
      rw [(hderiv σ hσ).deriv]
      exact (hgood t ht σ hσ).2
  have h0 : h 0 = 0 := by
    simp only [h, hΦ0, hG0 t ht, inner_zero_right]
  have h0mem : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hη⟩
  constructor
  · intro hz
    have : h s' = h 0 := by
      rw [h0]; simp only [h, hz, inner_zero_right]
    exact hmono.injOn hs' h0mem this
  · rintro rfl
    rw [hΦ0]; exact hG0 t ht


theorem exists_reparamFlowStrip (X : LevelField I f) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hinj : InjOn γ (Icc t₀ t₁))
    (hind : ∀ t ∈ Icc t₀ t₁,
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I γ t 1 : TangentSpace I (γ t)), X.Y (γ t)])
    {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) {σ τ : (Fin 2 → ℝ) → ℝ}
    (hσ : ContDiffOn ℝ ∞ σ Ω) (hτ : ContDiffOn ℝ ∞ τ Ω)
    (hστ : InjOn (fun y => ![σ y, τ y]) Ω)
    (hστd : ∀ y ∈ Ω, Function.Injective (fderiv ℝ (fun y' : Fin 2 → ℝ => ![σ y', τ y']) y)) :
    ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ (fun y => X.flow (τ y) (γ (σ y))) Ω ∧
      (∀ y ∈ Ω, τ y = 0 → ∀ v : Fin 2 → ℝ,
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (fun y' => X.flow (τ y') (γ (σ y'))) y v =
          fderiv ℝ σ y v • (mfderiv 𝓘(ℝ, ℝ) I γ (σ y) 1 : TangentSpace I (γ (σ y))) +
            fderiv ℝ τ y v • X.Y (γ (σ y))) ∧
      ∃ η > 0, isInjImmersionOn I (fun y => X.flow (τ y) (γ (σ y)))
        (Ω ∩ {y | σ y ∈ Ioo (t₀ - η) (t₁ + η) ∧ τ y ∈ Ioo (-η) η}) := by
  obtain ⟨hFs, hdF, η, hη, hFimm, hFinj⟩ := exists_flowStrip X hγ ht hinj hind
  set F : (Fin 2 → ℝ) → M := fun p : Fin 2 → ℝ => X.flow (p 1) (γ (p 0)) with hFdef
  set g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => ![σ y, τ y] with hgdef
  have hfun : (fun y' => X.flow (τ y') (γ (σ y'))) = F ∘ g := by
    funext y'
    simp [hFdef, hgdef]
  have hg : ContDiffOn ℝ ∞ g Ω := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · simpa [hgdef] using hσ
    · simpa [hgdef] using hτ
  have hgd : ∀ y ∈ Ω, DifferentiableAt ℝ g y := fun y hy =>
    (hg.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hy)
  have hσd : ∀ y ∈ Ω, DifferentiableAt ℝ σ y := fun y hy =>
    (hσ.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hy)
  have hτd : ∀ y ∈ Ω, DifferentiableAt ℝ τ y := fun y hy =>
    (hτ.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hy)
  have hmg : ∀ y ∈ Ω, mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) g y = fderiv ℝ g y := fun y _ =>
    mfderiv_eq_fderiv
  have hcomp : ∀ y ∈ Ω, mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (F ∘ g) y =
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I F (g y)).comp (fderiv ℝ g y) := by
    intro y hy
    rw [mfderiv_comp y ((hFs (g y)).mdifferentiableAt (by simp))
      (hgd y hy).mdifferentiableAt, hmg y hy]
    rfl
  refine ⟨?_, ?_, η, hη, ?_, ?_⟩
  · rw [hfun]
    exact hFs.comp_contMDiffOn hg.contMDiffOn
  · intro y hy hτ0 v
    rw [hfun, hcomp y hy]
    have hgy : g y = ![σ y, 0] := by simp [hgdef, hτ0]
    have hgv0 : fderiv ℝ g y v 0 = fderiv ℝ σ y v := by
      have h := (hasFDerivAt_pi'.1 (hgd y hy).hasFDerivAt) 0
      have he : (fun x => g x 0) = σ := by
        funext x
        simp [hgdef]
      rw [he] at h
      rw [h.fderiv]
      rfl
    have hgv1 : fderiv ℝ g y v 1 = fderiv ℝ τ y v := by
      have h := (hasFDerivAt_pi'.1 (hgd y hy).hasFDerivAt) 1
      have he : (fun x => g x 1) = τ := by
        funext x
        simp [hgdef]
      rw [he] at h
      rw [h.fderiv]
      rfl
    change mfderiv 𝓘(ℝ, Fin 2 → ℝ) I F (g y) (fderiv ℝ g y v) = _
    rw [hgy, hdF, hgv0, hgv1]
  · intro y hy
    rw [hfun, hcomp y hy.1]
    have hmem : g y ∈ {p : Fin 2 → ℝ | p 0 ∈ Ioo (t₀ - η) (t₁ + η) ∧ p 1 ∈ Ioo (-η) η} := by
      refine ⟨?_, ?_⟩
      · simpa [hgdef] using hy.2.1
      · simpa [hgdef] using hy.2.2
    exact (hFimm (g y) hmem).comp (hστd y hy.1)
  · rw [hfun]
    refine hFinj.comp (hστ.mono inter_subset_left) ?_
    intro y hy
    refine ⟨?_, ?_⟩
    · simpa [hgdef] using hy.2.1
    · simpa [hgdef] using hy.2.2


end DifferentialGeometry.Topology
end
