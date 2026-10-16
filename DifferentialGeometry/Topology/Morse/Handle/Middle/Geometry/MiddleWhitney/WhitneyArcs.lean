import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleLevels
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.CoordSubmersion
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.Def
import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.SphereArcs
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

namespace GradientLikeStrip
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

theorem exists_whitney_arcs (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {w₁ w₂ : Fin (D.chart q hq).k → ℝ}
    (hw₁ : w₁ ∈ D.sardZeros p hq ε c hp) (hw₂ : w₂ ∈ D.sardZeros p hq ε c hp) (hne : w₁ ≠ w₂)
    (hfin : (D.sardZeros p hq ε c hp).Finite) {U₁ U₂ : Set (Fin (n - 1) → ℝ)}
    {φ₁ φ₂ : (Fin (n - 1) → ℝ) → M}
    (hφ₁ : D.IsCornerChart c hp hq ε ℓ
      (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w₁))) U₁ φ₁)
    (hφ₂ : D.IsCornerChart c hp hq ε ℓ
      (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w₂))) U₂ φ₂) :
    ∃ (γA γB : ℝ → M) (a₁ a₂ b₁ b₂ : Fin (n - 1) → ℝ) (δ : ℝ),
      D.IsWhitneyArcs c hp hq ε ℓ φ₁ φ₂ U₁ U₂ γA γB a₁ a₂ b₁ b₂ δ := by
  have arcGL : ∀ (N : ℕ), 3 ≤ N → ∀ (Φ : EuclideanSpace ℝ (Fin N) → M)
      (G : M → EuclideanSpace ℝ (Fin N)) (O S T F : Set M) (x₁ x₂ : M),
      (∀ v : EuclideanSpace ℝ (Fin N), v ≠ 0 → ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) I ∞ Φ v) →
      (∀ v : EuclideanSpace ℝ (Fin N), v ≠ 0 → Φ v ∈ S) →
      IsOpen O → S ⊆ O → ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ G O →
      (∀ v : EuclideanSpace ℝ (Fin N), ‖v‖ = 1 → G (Φ v) = v) →
      (∀ z ∈ S, ‖G z‖ = 1 ∧ Φ (G z) = z) →
      x₁ ∈ S → x₂ ∈ S → x₁ ≠ x₂ → x₁ ∈ T → x₂ ∈ T → F.Finite →
      (∀ z ∈ S, z ∈ T → z = x₁ ∨ z = x₂ ∨ z ∈ F) →
      ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ (∀ t ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I γ t 1 ≠ 0) ∧
        InjOn γ (Icc (-1) 1) ∧ (∀ t, γ t ∈ S) ∧ (∀ t ∈ Icc (-1 : ℝ) 1, γ t ∈ T ↔ t = -1 ∨ t = 1) ∧
        γ (-1) = x₁ ∧ γ 1 = x₂ := by
    clear hφ₁ hφ₂ hfin hne hw₁ hw₂ hc₁ hc₂ hv hkp hkq h6 hℓ hℓn hf
    intro N hN Φ G O S T F x₁ x₂ hΦ hΦS hO hSO hG hGΦ hΦG hx₁S hx₂S hx₁₂ hx₁T hx₂T hF hST
    classical
    have hFS : (F ∩ S ∩ {z | z ≠ x₁ ∧ z ≠ x₂}).Finite := hF.subset (fun z hz => hz.1.1)
    set S' : Finset (EuclideanSpace ℝ (Fin N)) := hFS.toFinset.image G with hS'
    have hG1 := hΦG x₁ hx₁S
    have hG2 := hΦG x₂ hx₂S
    have hz₁₂ : G x₁ ≠ G x₂ := fun h => hx₁₂ (by rw [← hG1.2, h, hG2.2])
    have hzS : ∀ x ∈ S, (x = x₁ ∨ x = x₂) → G x ∉ S' := by
      intro x hx hxx hmem
      rw [hS', Finset.mem_image] at hmem
      obtain ⟨z, hz, hzG⟩ := hmem
      rw [Set.Finite.mem_toFinset] at hz
      have : z = x := by rw [← (hΦG z hz.1.2).2, hzG, (hΦG x hx).2]
      subst this
      rcases hxx with h | h
      · exact hz.2.1 h
      · exact hz.2.2 h
    obtain ⟨g, hg, hg1, hgm1, hgp1, hginj, hgd, hgS⟩ := exists_sphere_arc hN S' hG1.1 hG2.1 hz₁₂
      (hzS x₁ hx₁S (Or.inl rfl)) (hzS x₂ hx₂S (Or.inr rfl))
    have hg0 : ∀ t, g t ≠ 0 := fun t h => by
      have := hg1 t
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have hγS : ∀ t, Φ (g t) ∈ S := fun t => hΦS _ (hg0 t)
    have hGγ : ∀ t, G (Φ (g t)) = g t := fun t => hGΦ _ (hg1 t)
    have hγsm : ∀ t, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (Φ ∘ g) t := fun t =>
      (hΦ _ (hg0 t)).comp t (contMDiff_iff_contDiff.2 hg).contMDiffAt
    have hIcc : Icc (-1 : ℝ) 1 ⊆ Icc (-2) 2 := Icc_subset_Icc (by norm_num) (by norm_num)
    refine ⟨Φ ∘ g, fun t => hγsm t, ?_, ?_, hγS, ?_, ?_, ?_⟩
    · intro t _ h0
      have hGd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) G (Φ (g t)) :=
        (hG.contMDiffAt (hO.mem_nhds (hSO (hγS t)))).mdifferentiableAt (by simp)
      have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I (Φ ∘ g) t := (hγsm t).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp t hGd hγd
      have heq : G ∘ (Φ ∘ g) = g := funext hGγ
      rw [heq, mfderiv_eq_fderiv] at hcomp
      have h1 : fderiv ℝ g t 1 = mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) G (Φ (g t))
          (mfderiv 𝓘(ℝ, ℝ) I (Φ ∘ g) t 1) := by
        exact DFunLike.congr_fun hcomp 1
      have h2 : mfderiv 𝓘(ℝ, ℝ) I (Φ ∘ g) t 1 = 0 := h0
      rw [h2, map_zero] at h1
      apply hgd t
      rw [← fderiv_apply_one_eq_deriv]
      exact h1
    · intro s hs t ht hst
      apply hginj (hIcc hs) (hIcc ht)
      have := congrArg G hst
      simpa only [Function.comp_apply, hGγ] using this
    · intro t ht
      constructor
      · intro hT
        by_cases h1 : (Φ ∘ g) t = x₁
        · left
          apply hginj (hIcc ht) (by norm_num)
          rw [hgm1, ← hGγ t]
          exact congrArg G h1
        by_cases h2 : (Φ ∘ g) t = x₂
        · right
          apply hginj (hIcc ht) (by norm_num)
          rw [hgp1, ← hGγ t]
          exact congrArg G h2
        exfalso
        rcases hST _ (hγS t) hT with h | h | h
        · exact h1 h
        · exact h2 h
        apply hgS t (hIcc ht)
        rw [← hGγ t, hS', Finset.mem_image]
        exact ⟨Φ (g t), (Set.Finite.mem_toFinset _).2 ⟨⟨h, hγS t⟩, h1, h2⟩, rfl⟩
      · rintro (h | h)
        · subst h; simp only [Function.comp_apply, hgm1, hG1.2]; exact hx₁T
        · subst h; simp only [Function.comp_apply, hgp1, hG2.2]; exact hx₂T
    · simp only [Function.comp_apply, hgm1, hG1.2]
    · simp only [Function.comp_apply, hgp1, hG2.2]
  have arcSL : ∀ (m : ℕ) (γ : ℝ → M) (t₀ : ℝ) (φ : (Fin m → ℝ) → M) (U : Set (Fin m → ℝ))
      (Ψ : M → (Fin m → ℝ)) (O W : Set M) (π : Fin m → Prop) (S T : Set M) (ρ₁ : ℝ),
      IsOpen U → (0 : Fin m → ℝ) ∈ U → ContMDiffOn 𝓘(ℝ, Fin m → ℝ) I ∞ φ U →
      (∀ y ∈ U, Function.Injective (mfderiv 𝓘(ℝ, Fin m → ℝ) I φ y)) → InjOn φ U →
      IsOpen O → φ 0 ∈ O → ContMDiffOn I 𝓘(ℝ, Fin m → ℝ) ∞ Ψ O → (∀ y ∈ U, Ψ (φ y) = y) →
      IsOpen W → φ 0 ∈ W → W ∩ S ⊆ φ '' U →
      (∀ y ∈ U, φ y ∈ S ↔ ∀ j, π j → y j = 0) → (∀ y ∈ U, φ y ∈ T ↔ ∀ j, ¬ π j → y j = 0) →
      ContMDiff 𝓘(ℝ, ℝ) I ∞ γ → (∀ t ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I γ t 1 ≠ 0) →
      InjOn γ (Icc (-1) 1) → (∀ t, γ t ∈ S) → (∀ t ∈ Icc (-1 : ℝ) 1, γ t ∈ T ↔ t = -1 ∨ t = 1) →
      (t₀ = -1 ∨ t₀ = 1) → γ t₀ = φ 0 → 0 < ρ₁ →
      ∃ (γ' : ℝ → M) (a : Fin m → ℝ) (δ : ℝ), ContMDiff 𝓘(ℝ, ℝ) I ∞ γ' ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I γ' t 1 ≠ 0) ∧
        InjOn γ' (Icc (-1) 1) ∧ (∀ t, γ' t ∈ S) ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, γ' t ∈ T ↔ t = -1 ∨ t = 1) ∧
        a ≠ 0 ∧ (∀ j, π j → a j = 0) ∧ 0 < δ ∧ 2 * δ ≤ ρ₁ ∧
        (∀ t, |t - t₀| < δ → (t - t₀) • a ∈ U ∧ γ' t = φ ((t - t₀) • a)) ∧
        (∀ t, ρ₁ ≤ |t - t₀| → γ' t = γ t) := by
    clear hφ₁ hφ₂ hfin hne hw₁ hw₂ hc₁ hc₂ hv hkp hkq h6 hℓ hℓn hf arcGL
    intro m γ t₀ φ U Ψ O W π S T ρ₁ hU h0U hφ himm hinj hO hφO hΨ hΨφ hW hφW hWS hPS hQT hγ hγimm
      hγinj hγS hγT ht₀ hγt₀ hρ₁
    classical
    have ht₀I : t₀ ∈ Icc (-1 : ℝ) 1 := by rcases ht₀ with h | h <;> subst h <;> norm_num
    have hOpen : ∀ r : ℝ, IsOpen {t : ℝ | |t - t₀| < r} := fun r =>
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    have hOpen' : ∀ r : ℝ, IsOpen {t : ℝ | r < |t - t₀|} := fun r =>
      isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    have hself : ∀ r : ℝ, 0 < r → |t₀ - t₀| < r := fun r hr => by simpa using hr
    obtain ⟨r₀, hr₀, hr₀sub⟩ : ∃ r₀ > 0, ∀ t, |t - t₀| < r₀ → γ t ∈ O ∩ W := by
      have hopen : IsOpen (γ ⁻¹' (O ∩ W)) := (hO.inter hW).preimage hγ.continuous
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen t₀
        (by rw [mem_preimage, hγt₀]; exact ⟨hφO, hφW⟩)
      exact ⟨r, hr, fun t ht => hball (by rw [Metric.mem_ball, Real.dist_eq]; exact ht)⟩
    set α : ℝ → (Fin m → ℝ) := fun t => Ψ (γ t) with hαdef
    have hα1 : ∀ t, |t - t₀| < r₀ → ContDiffAt ℝ ∞ α t := by
      intro t ht
      have h1 : ContMDiffAt I 𝓘(ℝ, Fin m → ℝ) ∞ Ψ (γ t) :=
        hΨ.contMDiffAt (hO.mem_nhds (hr₀sub t ht).1)
      exact contMDiffAt_iff_contDiffAt.1 (h1.comp t (hγ t))
    have hα2 : ∀ t, |t - t₀| < r₀ → α t ∈ U ∧ γ t = φ (α t) ∧ ∀ j, π j → α t j = 0 := by
      intro t ht
      obtain ⟨y, hyU, hy⟩ := hWS ⟨(hr₀sub t ht).2, hγS t⟩
      have hαy : α t = y := by simp only [hαdef, ← hy, hΨφ y hyU]
      rw [hαy]
      exact ⟨hyU, hy.symm, (hPS y hyU).1 (by rw [hy]; exact hγS t)⟩
    have hα0 : α t₀ = 0 := by simp only [hαdef, hγt₀, hΨφ 0 h0U]
    obtain ⟨a, ha_def⟩ : ∃ a, a = deriv α t₀ := ⟨_, rfl⟩
    have hαd : ∀ t, |t - t₀| < r₀ → HasDerivAt α (deriv α t) t := fun t ht =>
      ((hα1 t ht).differentiableAt (by simp)).hasDerivAt
    have haP : ∀ j, π j → a j = 0 := by
      intro j hj
      have h1 : HasDerivAt (fun t => α t j) (a j) t₀ := by
        rw [ha_def]; exact (hasDerivAt_pi.1 (hαd t₀ (hself r₀ hr₀))) j
      have hev : (fun t => α t j) =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := by
        filter_upwards [(hOpen r₀).mem_nhds (hself r₀ hr₀)] with t ht
        exact (hα2 t ht).2.2 j hj
      have h2 : HasDerivAt (fun t => α t j) 0 t₀ :=
        (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hev
      exact h1.unique h2
    have hmf : ∀ (β : ℝ → Fin m → ℝ) (g : ℝ → M) (t : ℝ) (v : Fin m → ℝ), β t ∈ U →
        g =ᶠ[𝓝 t] (fun s => φ (β s)) → HasDerivAt β v t →
        mfderiv 𝓘(ℝ, ℝ) I g t 1 = mfderiv 𝓘(ℝ, Fin m → ℝ) I φ (β t) v := by
      intro β g t v hβU hev hβd
      rw [hev.mfderiv_eq]
      have hφd : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) I φ (β t) :=
        (hφ.contMDiffAt (hU.mem_nhds hβU)).mdifferentiableAt (by simp)
      have hβd' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin m → ℝ) β t :=
        mdifferentiableAt_iff_differentiableAt.2 hβd.differentiableAt
      have hc := mfderiv_comp t hφd hβd'
      change mfderiv 𝓘(ℝ, ℝ) I (φ ∘ β) t 1 = _
      rw [hc, mfderiv_eq_fderiv, hβd.hasFDerivAt.fderiv]
      exact congrArg (mfderiv 𝓘(ℝ, Fin m → ℝ) I φ (β t)) (one_smul ℝ v)
    have ha0 : a ≠ 0 := by
      intro ha
      have hev : γ =ᶠ[𝓝 t₀] fun s => φ (α s) := by
        filter_upwards [(hOpen r₀).mem_nhds (hself r₀ hr₀)] with t ht
        exact (hα2 t ht).2.1
      have h := hmf α γ t₀ a (by rw [hα0]; exact h0U) hev (ha_def ▸ hαd t₀ (hself r₀ hr₀))
      subst ha
      exact hγimm t₀ ht₀I (h.trans (map_zero _))
    obtain ⟨bmp, hbmp⟩ : ∃ b : ContDiffBump (0 : ℝ), b.rIn = 1 ∧ b.rOut = 2 :=
      ⟨⟨1, 2, one_pos, one_lt_two⟩, rfl, rfl⟩
    have hbC : ContDiff ℝ ∞ (bmp : ℝ → ℝ) := bmp.contDiff
    have hbD : Differentiable ℝ (bmp : ℝ → ℝ) := hbC.differentiable (by simp)
    obtain ⟨L, hL⟩ : ∃ L, ∀ s, ‖deriv (bmp : ℝ → ℝ) s‖ ≤ L :=
      (hbC.continuous_deriv (by simp)).bounded_above_of_compact_support bmp.hasCompactSupport.deriv
    have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
    have hb1 : ∀ s : ℝ, |s| ≤ 1 → bmp s = 1 := fun s hs => bmp.one_of_mem_closedBall
      (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, hbmp.1]; exact hs)
    have hb0 : ∀ s : ℝ, 2 ≤ |s| → bmp s = 0 := fun s hs => bmp.zero_of_le_dist
      (by rw [dist_zero_right, Real.norm_eq_abs, hbmp.2]; exact hs)
    have hbLip : ∀ s s' : ℝ, |bmp s - bmp s'| ≤ L * |s - s'| := by
      intro s s'
      have := Convex.norm_image_sub_le_of_norm_deriv_le (f := (bmp : ℝ → ℝ)) (s := univ)
        (fun x _ => hbD x) (fun x _ => hL x) convex_univ (mem_univ s') (mem_univ s)
      simpa [Real.norm_eq_abs] using this
    have hbd0 : ∀ s : ℝ, 2 < |s| → deriv (bmp : ℝ → ℝ) s = 0 := by
      intro s hs
      have hev : (bmp : ℝ → ℝ) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        have : {u : ℝ | 2 < |u|} ∈ 𝓝 s := (isOpen_lt continuous_const continuous_abs).mem_nhds hs
        filter_upwards [this] with u hu
        exact hb0 u hu.le
      rw [hev.deriv_eq]
      exact deriv_const s 0
    set A := ‖a‖ with hA
    have hApos : 0 < A := norm_pos_iff.2 ha0
    set η := A / (4 * (1 + 2 * L)) with hη
    have h4L : (0 : ℝ) < 4 * (1 + 2 * L) := by linarith only [hL0]
    have hηpos : 0 < η := div_pos hApos h4L
    have hηL : η + 2 * L * η = A / 4 := by
      have h2 : η * (4 * (1 + 2 * L)) = A := div_mul_cancel₀ A h4L.ne'
      linarith only [h2]
    have hαcont : ContinuousAt (deriv α) t₀ := by
      have hon : ContDiffOn ℝ ∞ α {t | |t - t₀| < r₀} := fun t ht => (hα1 t ht).contDiffWithinAt
      exact (hon.continuousOn_deriv_of_isOpen (hOpen r₀) (by simp)).continuousAt
        ((hOpen r₀).mem_nhds (hself r₀ hr₀))
    obtain ⟨r', hr', hr'd⟩ := Metric.continuousAt_iff.1 hαcont η hηpos
    set r₁ := min r₀ r' with hr₁def
    have hr₁ : 0 < r₁ := lt_min hr₀ hr'
    have hr₁r₀ : ∀ t, |t - t₀| < r₁ → |t - t₀| < r₀ := fun t ht => lt_of_lt_of_le ht (min_le_left _ _)
    have hr₁d : ∀ t, |t - t₀| < r₁ → ‖deriv α t - a‖ ≤ η := by
      intro t ht
      have := hr'd (show dist t t₀ < r' by
        rw [Real.dist_eq]; exact lt_of_lt_of_le ht (min_le_right _ _))
      rw [dist_eq_norm, ← ha_def] at this
      exact this.le
    set rr : ℝ → (Fin m → ℝ) := fun t => α t - (t - t₀) • a with hrr
    have hrrd : ∀ t, |t - t₀| < r₀ → HasDerivAt rr (deriv α t - a) t := by
      intro t ht
      have h := (hαd t ht).sub (((hasDerivAt_id t).sub_const t₀).smul_const a)
      rw [one_smul] at h
      exact h
    have hrr0 : rr t₀ = 0 := by simp [hrr, hα0]
    have hball : {u : ℝ | |u - t₀| < r₁} = Metric.ball t₀ r₁ := by
      ext u; simp [Metric.mem_ball, Real.dist_eq]
    have hrrLip : ∀ s t, |s - t₀| < r₁ → |t - t₀| < r₁ → ‖rr t - rr s‖ ≤ η * |t - s| := by
      intro s t hs ht
      have := Convex.norm_image_sub_le_of_norm_deriv_le (f := rr) (s := {u : ℝ | |u - t₀| < r₁})
        (C := η) (fun x hx => (hrrd x (hr₁r₀ x hx)).differentiableAt)
        (fun x hx => by rw [(hrrd x (hr₁r₀ x hx)).deriv]; exact hr₁d x hx)
        (by rw [hball]; exact convex_ball t₀ r₁) hs ht
      simpa [Real.norm_eq_abs] using this
    have hrrb : ∀ t, |t - t₀| < r₁ → ‖rr t‖ ≤ η * |t - t₀| := fun t ht => by
      have := hrrLip t₀ t (hself r₁ hr₁) ht
      rwa [hrr0, sub_zero] at this
    set K := γ '' (Icc (-1 : ℝ) 1 ∩ {t | r₁ ≤ |t - t₀|}) with hK
    have hKc : IsCompact K :=
      (isCompact_Icc.inter_right (isClosed_le continuous_const
        (continuous_abs.comp (continuous_id.sub continuous_const)))).image hγ.continuous
    have h0K : φ 0 ∉ K := by
      rintro ⟨t, ⟨htI, htr⟩, hγt⟩
      have := hγinj htI ht₀I (hγt.trans hγt₀.symm)
      subst this
      simp only [sub_self, abs_zero, Set.mem_ofPred_eq] at htr
      linarith only [htr, hr₁]
    obtain ⟨rs, hrs, hrsU⟩ : ∃ rs > 0, Metric.ball (0 : Fin m → ℝ) rs ⊆ U ∩ φ ⁻¹' Kᶜ := by
      have h1 : U ∩ φ ⁻¹' Kᶜ ∈ 𝓝 (0 : Fin m → ℝ) := Filter.inter_mem (hU.mem_nhds h0U)
        ((hφ.continuousOn.continuousAt (hU.mem_nhds h0U)).preimage_mem_nhds
          (hKc.isClosed.isOpen_compl.mem_nhds h0K))
      exact Metric.mem_nhds_iff.1 h1
    set ρ := min (min (r₁ / 4) (ρ₁ / 2)) (min (rs / (4 * (A + η))) (1 / 2)) with hρ
    have hρpos : 0 < ρ := lt_min (lt_min (div_pos hr₁ four_pos) (div_pos hρ₁ two_pos))
      (lt_min (div_pos hrs (mul_pos four_pos (add_pos hApos hηpos))) (by norm_num))
    have hρr₁ : ρ ≤ r₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hρρ₁ : ρ ≤ ρ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hρrs : ρ ≤ rs / (4 * (A + η)) := (min_le_right _ _).trans (min_le_left _ _)
    have hρ1 : ρ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hρr₁' : 2 * ρ < r₁ := by linarith only [hρr₁, hr₁]
    have hρr₁'' : ρ < r₁ := by linarith only [hρr₁, hr₁]
    set lam : ℝ → ℝ := fun t => 1 - bmp ((t - t₀) / ρ) with hlam
    have hlam0 : ∀ t, |t - t₀| ≤ ρ → lam t = 0 := by
      intro t ht
      simp only [hlam]
      rw [hb1, sub_self]
      rw [abs_div, abs_of_pos hρpos, div_le_one hρpos]
      exact ht
    have hlam1 : ∀ t, 2 * ρ ≤ |t - t₀| → lam t = 1 := by
      intro t ht
      simp only [hlam]
      rw [hb0, sub_zero]
      rw [abs_div, abs_of_pos hρpos, le_div_iff₀ hρpos]
      exact ht
    have hlamb : ∀ t, 0 ≤ lam t ∧ lam t ≤ 1 := fun t =>
      ⟨by simp only [hlam]; linarith only [bmp.le_one (x := (t - t₀) / ρ)],
       by simp only [hlam]; linarith only [bmp.nonneg (x := (t - t₀) / ρ)]⟩
    have hlamLip : ∀ s t, |lam t - lam s| ≤ L / ρ * |t - s| := by
      intro s t
      simp only [hlam]
      have h := hbLip ((s - t₀) / ρ) ((t - t₀) / ρ)
      have e1 : 1 - bmp ((t - t₀) / ρ) - (1 - bmp ((s - t₀) / ρ)) =
          bmp ((s - t₀) / ρ) - bmp ((t - t₀) / ρ) := by ring
      have e2 : (s - t₀) / ρ - (t - t₀) / ρ = -(t - s) / ρ := by ring
      rw [e1]
      rw [e2, abs_div, abs_neg, abs_of_pos hρpos] at h
      calc _ ≤ L * (|t - s| / ρ) := h
        _ = L / ρ * |t - s| := by ring
    set lamd : ℝ → ℝ := fun t => -(deriv (bmp : ℝ → ℝ) ((t - t₀) / ρ) * (1 / ρ)) with hlamd_def
    have hlamd : ∀ t, HasDerivAt lam (lamd t) t := by
      intro t
      have hb : HasDerivAt (bmp : ℝ → ℝ) (deriv (bmp : ℝ → ℝ) ((t - t₀) / ρ)) ((t - t₀) / ρ) :=
        (hbD _).hasDerivAt
      have hin : HasDerivAt (fun t => (t - t₀) / ρ) (1 / ρ) t :=
        ((hasDerivAt_id t).sub_const t₀).div_const ρ
      exact (hb.comp t hin).const_sub 1
    have hlamdb : ∀ t, |lamd t| ≤ L / ρ := by
      intro t
      simp only [hlamd_def, abs_neg, abs_mul, one_div, abs_inv, abs_of_pos hρpos]
      have := hL ((t - t₀) / ρ)
      rw [Real.norm_eq_abs] at this
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right this (inv_nonneg.2 hρpos.le)
    have hlamd0 : ∀ t, 2 * ρ < |t - t₀| → lamd t = 0 := by
      intro t ht
      simp only [hlamd_def]
      rw [hbd0, zero_mul, neg_zero]
      rw [abs_div, abs_of_pos hρpos, lt_div_iff₀ hρpos]
      exact ht
    have hlamC : ContDiff ℝ ∞ lam :=
      contDiff_const.sub (hbC.comp ((contDiff_id.sub contDiff_const).div_const ρ))
    set β : ℝ → (Fin m → ℝ) := fun t => (t - t₀) • a + lam t • rr t with hβ
    have hβP : ∀ t, |t - t₀| < r₀ → ∀ j, π j → β t j = 0 := by
      intro t ht j hj
      simp only [hβ, hrr, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, haP j hj,
        (hα2 t ht).2.2 j hj]
      ring
    have hβρ : ∀ t, |t - t₀| ≤ ρ → β t = (t - t₀) • a := by
      intro t ht
      simp only [hβ, hlam0 t ht, zero_smul, add_zero]
    have hβα : ∀ t, 2 * ρ ≤ |t - t₀| → β t = α t := by
      intro t ht
      simp only [hβ, hlam1 t ht, one_smul, hrr]
      abel
    have hkey : ∀ s t, |s - t₀| < 2 * ρ → |t - t₀| < r₁ → 3 * A / 4 * |t - s| ≤ ‖β t - β s‖ := by
      intro s t hs ht
      have hs' : |s - t₀| < r₁ := lt_trans hs hρr₁'
      have e1 : β t - β s = (t - s) • a + (lam t • (rr t - rr s) + (lam t - lam s) • rr s) := by
        simp only [hβ, smul_sub, sub_smul]
        abel
      have b1 : ‖lam t • (rr t - rr s)‖ ≤ η * |t - s| := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hlamb t).1]
        calc lam t * ‖rr t - rr s‖ ≤ 1 * (η * |t - s|) :=
              mul_le_mul (hlamb t).2 (hrrLip s t hs' ht) (norm_nonneg _) zero_le_one
          _ = η * |t - s| := one_mul _
      have b2 : ‖(lam t - lam s) • rr s‖ ≤ 2 * L * η * |t - s| := by
        rw [norm_smul, Real.norm_eq_abs]
        have h1 : ‖rr s‖ ≤ η * (2 * ρ) :=
          (hrrb s hs').trans (mul_le_mul_of_nonneg_left hs.le hηpos.le)
        calc |lam t - lam s| * ‖rr s‖ ≤ (L / ρ * |t - s|) * (η * (2 * ρ)) :=
              mul_le_mul (hlamLip s t) h1 (norm_nonneg _)
                (mul_nonneg (div_nonneg hL0 hρpos.le) (abs_nonneg _))
          _ = 2 * L * η * |t - s| := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hρpos.ne']; ring
      have hna : ‖(t - s) • a‖ = |t - s| * A := by rw [norm_smul, Real.norm_eq_abs]
      have tri : ‖(t - s) • a‖ ≤ ‖β t - β s‖ +
          ‖lam t • (rr t - rr s) + (lam t - lam s) • rr s‖ := by
        rw [e1]
        calc ‖(t - s) • a‖ = ‖((t - s) • a + (lam t • (rr t - rr s) + (lam t - lam s) • rr s)) -
              (lam t • (rr t - rr s) + (lam t - lam s) • rr s)‖ := by rw [add_sub_cancel_right]
          _ ≤ _ := norm_sub_le _ _
      have tri2 := norm_add_le (lam t • (rr t - rr s)) ((lam t - lam s) • rr s)
      have hts : 0 ≤ |t - s| := abs_nonneg _
      have e3 : η * |t - s| + 2 * L * η * |t - s| = A / 4 * |t - s| := by
        rw [← hηL]; ring
      linarith only [hna, tri, tri2, b1, b2, e3]
    have hβsmall : ∀ s, |s - t₀| < 2 * ρ → ‖β s‖ < rs := by
      intro s hs
      have hs' : |s - t₀| < r₁ := lt_trans hs hρr₁'
      have h1 : ‖β s‖ ≤ |s - t₀| * A + 1 * (η * |s - t₀|) := by
        calc ‖β s‖ ≤ ‖(s - t₀) • a‖ + ‖lam s • rr s‖ := norm_add_le _ _
          _ ≤ |s - t₀| * A + 1 * (η * |s - t₀|) := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (hlamb s).1]
            exact add_le_add le_rfl (mul_le_mul (hlamb s).2 (hrrb s hs') (norm_nonneg _) zero_le_one)
      have hAη : 0 < A + η := add_pos hApos hηpos
      have h2 : (A + η) * (2 * ρ) ≤ rs / 2 := by
        have := (le_div_iff₀ (mul_pos four_pos hAη)).1 hρrs
        linarith only [this]
      have h3 : (A + η) * |s - t₀| < (A + η) * (2 * ρ) := mul_lt_mul_of_pos_left hs hAη
      linarith only [h1, h2, h3, hrs]
    have hβU : ∀ t, |t - t₀| < r₁ → β t ∈ U := by
      intro t ht
      by_cases hE : |t - t₀| < 2 * ρ
      · exact (hrsU (mem_ball_zero_iff.2 (hβsmall t hE))).1
      · rw [hβα t (not_lt.1 hE)]
        exact (hα2 t (hr₁r₀ t ht)).1
    have hβd : ∀ t, |t - t₀| < r₀ →
        HasDerivAt β (a + (lam t • (deriv α t - a) + lamd t • rr t)) t := by
      intro t ht
      have h1 := ((hasDerivAt_id t).sub_const t₀).smul_const a
      rw [one_smul] at h1
      exact h1.add ((hlamd t).smul (hrrd t ht))
    have hβne : ∀ t, |t - t₀| < r₁ → a + (lam t • (deriv α t - a) + lamd t • rr t) ≠ 0 := by
      intro t ht h0
      have hb : ‖lam t • (deriv α t - a) + lamd t • rr t‖ ≤ A / 4 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hlamb t).1]
        have h1 : lam t * ‖deriv α t - a‖ ≤ η :=
          (mul_le_mul (hlamb t).2 (hr₁d t ht) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
        have h2 : |lamd t| * ‖rr t‖ ≤ 2 * L * η := by
          by_cases hE : 2 * ρ < |t - t₀|
          · rw [hlamd0 t hE, abs_zero, zero_mul]
            exact mul_nonneg (mul_nonneg zero_le_two hL0) hηpos.le
          · have hr : ‖rr t‖ ≤ η * (2 * ρ) :=
              (hrrb t ht).trans (mul_le_mul_of_nonneg_left (not_lt.1 hE) hηpos.le)
            calc |lamd t| * ‖rr t‖ ≤ L / ρ * (η * (2 * ρ)) :=
                  mul_le_mul (hlamdb t) hr (norm_nonneg _) (div_nonneg hL0 hρpos.le)
              _ = 2 * L * η := by
                rw [div_mul_eq_mul_div, div_eq_iff hρpos.ne']; ring
        linarith only [h1, h2, hηL]
      have : a = -(lam t • (deriv α t - a) + lamd t • rr t) := eq_neg_of_add_eq_zero_left h0
      have hn : A ≤ A / 4 := by
        calc A = ‖a‖ := rfl
          _ = ‖-(lam t • (deriv α t - a) + lamd t • rr t)‖ := by rw [← this]
          _ ≤ A / 4 := by rw [norm_neg]; exact hb
      linarith only [hn, hApos]
    have hβsm : ∀ t, |t - t₀| < r₀ → ContDiffAt ℝ ∞ β t := by
      intro t ht
      have hlin : ContDiffAt ℝ ∞ (fun t : ℝ => (t - t₀) • a) t :=
        (contDiffAt_id.sub contDiffAt_const).smul contDiffAt_const
      exact hlin.add (hlamC.contDiffAt.smul ((hα1 t ht).sub hlin))
    set γ' : ℝ → M := fun t => if |t - t₀| < 2 * ρ then φ (β t) else γ t with hγ'
    have hγ'1 : ∀ t, |t - t₀| < r₁ → γ' t = φ (β t) := by
      intro t ht
      simp only [hγ']
      split_ifs with h
      · rfl
      · rw [(hα2 t (hr₁r₀ t ht)).2.1, hβα t (not_lt.1 h)]
    have hγ'2 : ∀ t, 2 * ρ ≤ |t - t₀| → γ' t = γ t := by
      intro t ht
      simp only [hγ', not_lt.2 ht, ↓reduceIte]
    have hev1 : ∀ t, |t - t₀| < r₁ → γ' =ᶠ[𝓝 t] fun s => φ (β s) := by
      intro t ht
      filter_upwards [(hOpen r₁).mem_nhds ht] with s hs
      exact hγ'1 s hs
    have hev2 : ∀ t, 2 * ρ < |t - t₀| → γ' =ᶠ[𝓝 t] γ := by
      intro t ht
      filter_upwards [(hOpen' (2 * ρ)).mem_nhds ht] with s hs
      exact hγ'2 s (le_of_lt hs)
    have hγ'sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ' := by
      intro t
      by_cases ht : |t - t₀| < r₁
      · refine ContMDiffAt.congr_of_eventuallyEq ?_ (hev1 t ht)
        exact (hφ.contMDiffAt (hU.mem_nhds (hβU t ht))).comp t
          (contMDiffAt_iff_contDiffAt.2 (hβsm t (hr₁r₀ t ht)))
      · exact (hγ t).congr_of_eventuallyEq (hev2 t (lt_of_lt_of_le hρr₁' (not_lt.1 ht)))
    have hγ'imm : ∀ t ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I γ' t 1 ≠ 0 := by
      intro t htI
      by_cases ht : |t - t₀| < r₁
      · rw [hmf β γ' t _ (hβU t ht) (hev1 t ht) (hβd t (hr₁r₀ t ht))]
        intro h0
        exact hβne t ht (himm (β t) (hβU t ht) (h0.trans (map_zero _).symm))
      · rw [(hev2 t (lt_of_lt_of_le hρr₁' (not_lt.1 ht))).mfderiv_eq]
        exact hγimm t htI
    have hβinj : ∀ s t, |s - t₀| < 2 * ρ → |t - t₀| < r₁ → β t = β s → t = s := by
      intro s t hs ht h
      have h1 := hkey s t hs ht
      rw [h, sub_self, norm_zero] at h1
      have h2 : |t - s| ≤ 0 := by
        by_contra h2
        have := mul_pos (by linarith only [hApos] : (0 : ℝ) < 3 * A / 4) (lt_of_not_ge h2)
        linarith only [this, h1]
      have h3 := abs_nonpos_iff.1 h2
      linarith only [h3]
    have hγ'inj : InjOn γ' (Icc (-1) 1) := by
      have main : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, |s - t₀| < 2 * ρ →
          γ' s = γ' t → s = t := by
        intro s hs t ht hsE hst
        have hsr₁ : |s - t₀| < r₁ := lt_trans hsE hρr₁'
        by_cases htr : |t - t₀| < r₁
        · rw [hγ'1 s hsr₁, hγ'1 t htr] at hst
          exact (hβinj s t hsE htr (hinj (hβU t htr) (hβU s hsr₁) hst.symm)).symm
        · exfalso
          have htK : γ t ∈ K := ⟨t, ⟨ht, not_lt.1 htr⟩, rfl⟩
          have hγ't : γ' t = γ t := hγ'2 t (lt_of_lt_of_le hρr₁' (not_lt.1 htr)).le
          have hsK := (hrsU (mem_ball_zero_iff.2 (hβsmall s hsE))).2
          rw [hγ'1 s hsr₁, hγ't] at hst
          exact hsK (hst ▸ htK)
      intro s hs t ht hst
      by_cases hsE : |s - t₀| < 2 * ρ
      · exact main s hs t ht hsE hst
      by_cases htE : |t - t₀| < 2 * ρ
      · exact (main t ht s hs htE hst.symm).symm
      · rw [hγ'2 s (not_lt.1 hsE), hγ'2 t (not_lt.1 htE)] at hst
        exact hγinj hs ht hst
    have hγ'S : ∀ t, γ' t ∈ S := by
      intro t
      by_cases ht : |t - t₀| < r₁
      · rw [hγ'1 t ht]
        exact (hPS _ (hβU t ht)).2 (hβP t (hr₁r₀ t ht))
      · rw [hγ'2 t (lt_of_lt_of_le hρr₁' (not_lt.1 ht)).le]
        exact hγS t
    have hβt₀ : β t₀ = 0 := by
      rw [hβρ t₀ (by rw [sub_self, abs_zero]; exact hρpos.le), sub_self, zero_smul]
    have hγ'T : ∀ t ∈ Icc (-1 : ℝ) 1, γ' t ∈ T ↔ t = -1 ∨ t = 1 := by
      intro t htI
      by_cases hE : |t - t₀| < 2 * ρ
      · have htr : |t - t₀| < r₁ := lt_trans hE hρr₁'
        rw [hγ'1 t htr, hQT _ (hβU t htr)]
        constructor
        · intro hQ
          have hβ0 : β t = 0 := by
            funext j
            by_cases hj : π j
            · exact hβP t (hr₁r₀ t htr) j hj
            · exact hQ j hj
          have := hβinj t₀ t (hself (2 * ρ) (by linarith only [hρpos])) htr (hβ0.trans hβt₀.symm)
          rw [this]
          exact ht₀
        · intro h
          have htt₀ : t = t₀ := by
            rcases h with h | h <;> rcases ht₀ with h' | h' <;> rw [h, h'] at hE ⊢ <;>
              norm_num at hE ⊢ <;> linarith only [hE, hρ1]
          rw [htt₀, hβt₀]
          intro j _
          rfl
      · rw [hγ'2 t (not_lt.1 hE)]
        exact hγT t htI
    refine ⟨γ', a, ρ, hγ'sm, hγ'imm, hγ'inj, hγ'S, hγ'T, ha0, haP, hρpos, by linarith only [hρρ₁], ?_, ?_⟩
    · intro t ht
      have h1 : |t - t₀| ≤ ρ := ht.le
      have htr : |t - t₀| < r₁ := lt_trans ht hρr₁''
      refine ⟨?_, ?_⟩
      · rw [← hβρ t h1]
        exact hβU t htr
      · rw [hγ'1 t htr, hβρ t h1]
    · intro t ht
      exact hγ'2 t (le_trans (by linarith only [hρρ₁]) ht)
  classical
  obtain ⟨hε, -, -, hrmp, hrmq, -, hfree⟩ := hv
  have hRp : 2 * ε < (D.chart p hp).R ^ 2 := by
    have h1 := pow_le_pow_left₀ (D.rm_pos p hp).le (D.hrm p hp).2 2
    linarith only [h1, hrmp, hε]
  have hRq : 2 * ε < (D.chart q hq).R ^ 2 := by
    have h1 := pow_le_pow_left₀ (D.rm_pos q hq).le (D.hrm q hq).2 2
    linarith only [h1, hrmq, hε]
  have hfp : f p ∈ Ioo a b := D.inStrip p hp (D.chart p hp).p_mem_image_ball
  have hfq : f q ∈ Ioo a b := D.inStrip q hq (D.chart q hq).p_mem_image_ball
  have hac : a ≤ c := by linarith only [hfp.1, hc₁, hε]
  have hcb : c ≤ b := by linarith only [hfq.2, hc₂, hε]
  have hSLlev : D.leftSphere q hq ε c ⊆ f ⁻¹' {c} :=
    D.leftSphere_subset_level hf q hq hRq.le ⟨hac, hcb⟩ (fun y hy x hx => hfree y
      (by rw [uIcc_of_ge hc₂.le] at hy; exact ⟨by linarith only [hy.1, hc₁], hy.2⟩) x hx)
  have hSRlev : D.rightSphere p hp ε c ⊆ f ⁻¹' {c} :=
    D.rightSphere_subset_level hf p hp hRp.le ⟨hac, hcb⟩ (fun y hy x hx => hfree y
      (by rw [uIcc_of_le hc₁.le] at hy; exact ⟨hy.1, by linarith only [hy.2, hc₂]⟩) x hx)
  obtain ⟨OL, hOL, hSLOL, hψL, -⟩ := leftCoord_submersion hf D hq hε
    (by linarith only [hrmq, hε]) hac hc₂.le
    (fun y hy x hx => hfree y ⟨by linarith only [hy.1, hc₁], hy.2⟩ x hx)
  obtain ⟨OR, hOR, hSROR, hψR, -⟩ := rightCoord_submersion hf D hp hε
    (by linarith only [hrmp, hε]) hc₁.le hcb
    (fun y hy x hx => hfree y ⟨hy.1, by linarith only [hy.2, hc₂]⟩ x hx)
  set Ψ : M → (Fin (n - 1) → ℝ) := fun z j =>
    if h : (j : ℕ) < ℓ then D.rightCoord p hp ε z ⟨j, by omega⟩
    else D.leftCoord q hq ε z ⟨(j : ℕ) - ℓ, by have := j.isLt; omega⟩ with hΨ
  have hΨsm : ContMDiffOn I 𝓘(ℝ, Fin (n - 1) → ℝ) ∞ Ψ (OL ∩ OR) := by
    refine contMDiffOn_pi_space.2 fun j => ?_
    by_cases h : (j : ℕ) < ℓ
    · have e : (fun z => Ψ z j) = fun z => D.rightCoord p hp ε z ⟨j, by omega⟩ := by
        funext z; simp only [hΨ, h, ↓reduceDIte]
      rw [e]
      exact (EuclideanSpace.proj (⟨j, by omega⟩ : Fin (D.chart p hp).k)).contMDiff.comp_contMDiffOn
        (hψR.mono inter_subset_right)
    · have e : (fun z => Ψ z j) = fun z => D.leftCoord q hq ε z
          ⟨(j : ℕ) - ℓ, by have := j.isLt; omega⟩ := by
        funext z; simp only [hΨ, h, ↓reduceDIte]
      rw [e]
      exact (EuclideanSpace.proj (⟨(j : ℕ) - ℓ, by have := j.isLt; omega⟩ :
        Fin (n - (D.chart q hq).k))).contMDiff.comp_contMDiffOn (hψL.mono inter_subset_left)
  have hcoord : ∀ (y : Fin (n - 1) → ℝ) (j : Fin (n - 1)), coordN y j = y j := by
    intro y j
    simp [coordN, j.isLt]
  have hconv : ∀ (y : Fin (n - 1) → ℝ) (P : ℕ → Prop),
      (∀ j : ℕ, P j → coordN y j = 0) ↔ (∀ j : Fin (n - 1), P j → y j = 0) := by
    intro y P
    constructor
    · intro h j hj
      rw [← hcoord y j]
      exact h j hj
    · intro h j hj
      by_cases hj' : j < n - 1
      · have := h ⟨j, hj'⟩ hj
        simpa [coordN, hj'] using this
      · simp [coordN, hj']
  have hΨφ : ∀ {x : M} {U : Set (Fin (n - 1) → ℝ)} {φ : (Fin (n - 1) → ℝ) → M},
      D.IsCornerChart c hp hq ε ℓ x U φ → ∀ y ∈ U, Ψ (φ y) = y := by
    intro x U φ hφ y hy
    funext j
    by_cases h : (j : ℕ) < ℓ
    · simp only [hΨ, h, ↓reduceDIte]
      rw [hφ.coordR y hy, hcoord]
    · simp only [hΨ, h, ↓reduceDIte]
      rw [hφ.coordL y hy]
      have e : ℓ + ((j : ℕ) - ℓ) = j := by omega
      rw [e, hcoord]
  have hs2 : 0 < Real.sqrt (2 * ε) := Real.sqrt_pos.2 (by linarith only [hε])
  have hφ0 : ∀ {x : M} {U : Set (Fin (n - 1) → ℝ)} {φ : (Fin (n - 1) → ℝ) → M},
      D.IsCornerChart c hp hq ε ℓ x U φ →
        φ 0 ∈ D.leftSphere q hq ε c ∧ φ 0 ∈ D.rightSphere p hp ε c := by
    intro x U φ hφ
    exact ⟨(hφ.memL 0 hφ.zero_mem).2 (fun j _ => by simp [coordN]),
      (hφ.memR 0 hφ.zero_mem).2 (fun j _ => by simp [coordN])⟩
  have hx₁ := hφ₁.center
  have hx₂ := hφ₂.center
  have hw₁' : w₁ ∈ D.sardDom p hq ε c ε hp ∧ ‖w₁‖ = 1 ∧ D.sardMap p hq ε c ε hp w₁ = 0 := hw₁
  have hw₂' : w₂ ∈ D.sardDom p hq ε c ε hp ∧ ‖w₂‖ = 1 ∧ D.sardMap p hq ε c ε hp w₂ = 0 := hw₂
  have hw₁0 : w₁ ≠ 0 := hw₁'.1.1
  have hw₂0 : w₂ ≠ 0 := hw₂'.1.1
  set ΦL : EuclideanSpace ℝ (Fin (D.chart q hq).k) → M := fun v =>
    D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε
      ((EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ) v))) with hΦL
  set GLf : M → EuclideanSpace ℝ (Fin (D.chart q hq).k) := fun z =>
    (Real.sqrt (2 * ε))⁻¹ • negPart (D.chart q hq).hk
      ((D.chart q hq).χ.symm (D.flow (c - (f q - ε)) z)) with hGLf
  have hflowL : ∀ z : M, D.flow (c - (f q - ε)) (D.flow (f q - ε - c) z) = z := by
    intro z
    rw [D.flow_flow, show f q - ε - c + (c - (f q - ε)) = 0 by ring, D.flow_zero]
  have hΦLsm : ∀ v : EuclideanSpace ℝ (Fin (D.chart q hq).k), v ≠ 0 →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart q hq).k)) I ∞ ΦL v := by
    intro v hv
    have hw : (EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ) v ≠ 0 := by
      intro h; exact hv ((EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ).map_eq_zero_iff.1 h)
    have h1 : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (D.chart q hq).k) =>
        (D.chart q hq).sphereParam ε ((EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ) v)) v :=
      ((D.chart q hq).contDiffAt_sphereParam ε hw).comp v
        (EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ).contDiff.contDiffAt
    have h2 := (D.chart q hq).contMDiffAt_chart ((D.chart q hq).mem_ball_of_le
      ((D.chart q hq).morseNorm_sphereParam_le hε.le hRq.le hw))
    exact ((D.contMDiff_flow _) _).comp v (h2.comp v (contMDiffAt_iff_contDiffAt.2 h1))
  have hΦLS : ∀ v : EuclideanSpace ℝ (Fin (D.chart q hq).k), v ≠ 0 →
      ΦL v ∈ D.leftSphere q hq ε c := by
    intro v hv
    have hw : (EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ) v ≠ 0 := by
      intro h; exact hv ((EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ).map_eq_zero_iff.1 h)
    exact ⟨_, ⟨_, (D.chart q hq).sphereParam_mem_leftModelSphere hε.le hw, rfl⟩, rfl⟩
  have hOLo : IsOpen (D.flow (c - (f q - ε)) ⁻¹'
      ((D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R')) :=
    (D.chart q hq).isOpen_image_ball.preimage (D.continuous_flow _)
  have hSLO : D.leftSphere q hq ε c ⊆ D.flow (c - (f q - ε)) ⁻¹'
      ((D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R') := by
    intro z hz
    rw [D.mem_leftSphere_iff] at hz
    obtain ⟨y, hy, hyz⟩ := hz
    exact ⟨y, (D.chart q hq).mem_ball_of_le
      ((D.chart q hq).morseNorm_le_R_of_mem_leftModelSphere hRq.le hy), hyz⟩
  have hGLsm : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart q hq).k)) ∞ GLf
      (D.flow (c - (f q - ε)) ⁻¹' ((D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R')) := by
    intro z hz
    have h := ((((Real.sqrt (2 * ε))⁻¹ • ModelField.negPartL (D.chart q hq).hk).contMDiff
      (n := ∞)) _).comp z
      (((D.chart q hq).contMDiffAt_symm hz).comp z ((D.contMDiff_flow _) z))
    exact h.contMDiffWithinAt
  have hGΦL : ∀ v : EuclideanSpace ℝ (Fin (D.chart q hq).k), ‖v‖ = 1 → GLf (ΦL v) = v := by
    intro v hv
    have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; exact zero_ne_one hv
    have hw : (EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ) v ≠ 0 := by
      intro h; exact hv0 ((EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ).map_eq_zero_iff.1 h)
    have htoE : (D.chart q hq).toE ((EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ) v) = v :=
      (EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ).symm_apply_apply v
    simp only [hGLf, hΦL]
    rw [hflowL, (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc _
      ((D.chart q hq).morseNorm_sphereParam_le hε.le hRq.le hw)),
      (D.chart q hq).negPart_sphereParam, htoE, hv, div_one, smul_smul,
      inv_mul_cancel₀ hs2.ne', one_smul]
  have hΦGL : ∀ z ∈ D.leftSphere q hq ε c, ‖GLf z‖ = 1 ∧ ΦL (GLf z) = z := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hyR := (D.chart q hq).morseNorm_le_R_of_mem_leftModelSphere hRq.le hy
    have hG : GLf (D.flow (f q - ε - c) ((D.chart q hq).χ y)) =
        (Real.sqrt (2 * ε))⁻¹ • negPart (D.chart q hq).hk y := by
      simp only [hGLf]
      rw [hflowL, (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y hyR)]
    have hny : ‖negPart (D.chart q hq).hk y‖ = Real.sqrt (2 * ε) := by
      rw [← hy.2, Real.sqrt_sq (norm_nonneg _)]
    refine ⟨?_, ?_⟩
    · rw [hG, norm_smul, hny, norm_inv, Real.norm_eq_abs, abs_of_pos hs2, inv_mul_cancel₀ hs2.ne']
    · rw [hG]
      simp only [hΦL]
      obtain ⟨hw0, hsp⟩ := (D.chart q hq).sphereParam_of_mem hε hy
      rw [map_smul, (D.chart q hq).sphereParam_smul ε (inv_pos.2 hs2) hw0, hsp]
  have hGx : ∀ w : Fin (D.chart q hq).k → ℝ, w ≠ 0 →
      GLf (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w))) =
        ‖(D.chart q hq).toE w‖⁻¹ • (D.chart q hq).toE w := by
    intro w hw
    have hn : 0 < ‖(D.chart q hq).toE w‖ := norm_pos_iff.2 ((D.chart q hq).toE_ne_zero hw)
    simp only [hGLf]
    rw [hflowL, (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc _
      ((D.chart q hq).morseNorm_sphereParam_le hε.le hRq.le hw)),
      (D.chart q hq).negPart_sphereParam, smul_smul]
    congr 1
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hs2.ne', one_mul]
  have hx₁₂ : D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w₁)) ≠
      D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w₂)) := by
    intro h
    have h' := congrArg GLf h
    rw [hGx w₁ hw₁0, hGx w₂ hw₂0] at h'
    apply hne
    have hc1 : 0 < ‖(D.chart q hq).toE w₁‖ := norm_pos_iff.2 ((D.chart q hq).toE_ne_zero hw₁0)
    have hc2 : 0 < ‖(D.chart q hq).toE w₂‖ := norm_pos_iff.2 ((D.chart q hq).toE_ne_zero hw₂0)
    have e1 : (D.chart q hq).toE w₁ = (‖(D.chart q hq).toE w₁‖ * ‖(D.chart q hq).toE w₂‖⁻¹) •
        (D.chart q hq).toE w₂ := by
      calc (D.chart q hq).toE w₁ = ‖(D.chart q hq).toE w₁‖ •
            (‖(D.chart q hq).toE w₁‖⁻¹ • (D.chart q hq).toE w₁) := by
            rw [smul_smul, mul_inv_cancel₀ hc1.ne', one_smul]
        _ = _ := by rw [h', smul_smul]
    have e2 : w₁ = (‖(D.chart q hq).toE w₁‖ * ‖(D.chart q hq).toE w₂‖⁻¹) • w₂ := by
      rw [← (D.chart q hq).toE_smul] at e1
      exact (EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ).symm.injective e1
    have hn := congrArg norm e2
    rw [norm_smul, hw₁'.2.1, hw₂'.2.1, mul_one, Real.norm_eq_abs, abs_of_pos (mul_pos hc1 (inv_pos.2 hc2))] at hn
    rw [e2, ← hn, one_smul]
  set F : Set M := (fun w => D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w)))
    '' D.sardZeros p hq ε c hp with hF
  have hFfin : F.Finite := hfin.image _
  have hLR : ∀ z ∈ D.leftSphere q hq ε c, z ∈ D.rightSphere p hp ε c → z ∈ F := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ hzR
    obtain ⟨hw0, hsp⟩ := (D.chart q hq).sphereParam_of_mem hε hy
    set w' := (EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ) (negPart (D.chart q hq).hk y) with hw'
    have hn : 0 < ‖w'‖ := norm_pos_iff.2 hw0
    have hsp' : (D.chart q hq).sphereParam ε (‖w'‖⁻¹ • w') = y := by
      rw [(D.chart q hq).sphereParam_smul ε (inv_pos.2 hn) hw0, hsp]
    refine ⟨‖w'‖⁻¹ • w', ?_, ?_⟩
    · have hland : D.landing p hq ε c ε (‖w'‖⁻¹ • w') =
          D.flow (c - (f p + ε)) (D.flow (f q - ε - c) ((D.chart q hq).χ y)) := by
        simp only [GradientLikeStrip.landing]
        rw [hsp']
      rw [D.mem_rightSphere_iff] at hzR
      obtain ⟨yp, hyp, hypz⟩ := hzR
      have hypR : morseNorm n yp < (D.chart p hp).R := by
        have h1 := (D.chart p hp).morseNorm_sq_of_mem_rightModelSphere hyp
        exact lt_of_pow_lt_pow_left₀ 2 (D.chart p hp).R_pos.le (by rw [h1]; exact hRp)
      have hmem : ‖w'‖⁻¹ • w' ∈ D.sardDom p hq ε c ε hp ∧ ‖‖w'‖⁻¹ • w'‖ = 1 ∧
          D.sardMap p hq ε c ε hp (‖w'‖⁻¹ • w') = 0 := by
        refine ⟨⟨smul_ne_zero (inv_ne_zero hn.ne') hw0, ?_⟩, norm_smul_inv_norm hw0, ?_⟩
        · change D.landing p hq ε c ε (‖w'‖⁻¹ • w') ∈
            (D.chart p hp).χ '' {y | morseNorm n y < (D.chart p hp).R}
          rw [hland, ← hypz]
          exact ⟨yp, hypR, rfl⟩
        · change ModelField.scaledNegativePart (D.chart p hp).hk
            ((D.chart p hp).χ.symm (D.landing p hq ε c ε (‖w'‖⁻¹ • w'))) = 0
          rw [hland, ← hypz, (D.chart p hp).χ.left_inv ((D.chart p hp).hsrc yp hypR.le)]
          simp [ModelField.scaledNegativePart, hyp.1]
      exact hmem
    · change D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε (‖w'‖⁻¹ • w'))) =
        D.flow (f q - ε - c) ((D.chart q hq).χ y)
      rw [hsp']
  set rP : EuclideanSpace ℝ (Fin (n - (D.chart p hp).k)) → (Fin n → ℝ) := fun v =>
    recombine (D.chart p hp).hk 0 ((Real.sqrt (2 * ε) / ‖v‖) • v) with hrP
  set ΦR : EuclideanSpace ℝ (Fin (n - (D.chart p hp).k)) → M := fun v =>
    D.flow (f p + ε - c) ((D.chart p hp).χ (rP v)) with hΦR
  set GRf : M → EuclideanSpace ℝ (Fin (n - (D.chart p hp).k)) := fun z =>
    (Real.sqrt (2 * ε))⁻¹ • posPart (D.chart p hp).hk
      ((D.chart p hp).χ.symm (D.flow (c - (f p + ε)) z)) with hGRf
  have hflowR : ∀ z : M, D.flow (c - (f p + ε)) (D.flow (f p + ε - c) z) = z := by
    intro z
    rw [D.flow_flow, show f p + ε - c + (c - (f p + ε)) = 0 by ring, D.flow_zero]
  have hrPmem : ∀ v : EuclideanSpace ℝ (Fin (n - (D.chart p hp).k)), v ≠ 0 →
      rP v ∈ (D.chart p hp).rightModelSphere ε := by
    intro v hv
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    refine ⟨ModelField.negPart_recombine (D.chart p hp).hk _ _, ?_⟩
    rw [ModelField.posPart_recombine, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hs2.le hn.le), div_mul_cancel₀ _ hn.ne', Real.sq_sqrt (by linarith only [hε])]
  have hrPR : ∀ v : EuclideanSpace ℝ (Fin (n - (D.chart p hp).k)), v ≠ 0 →
      morseNorm n (rP v) ≤ (D.chart p hp).R := fun v hv =>
    (D.chart p hp).morseNorm_le_R_of_mem_rightModelSphere hRp.le (hrPmem v hv)
  have hΦRsm : ∀ v : EuclideanSpace ℝ (Fin (n - (D.chart p hp).k)), v ≠ 0 →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart p hp).k))) I ∞ ΦR v := by
    intro v hv
    have heq : rP = fun v => ModelField.recombineL (D.chart p hp).hk
        (0, (Real.sqrt (2 * ε) / ‖v‖) • v) :=
      funext fun v => (ModelField.recombineL_apply _ _ _).symm
    have h0 : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin (n - (D.chart p hp).k)) =>
        (Real.sqrt (2 * ε) / ‖v‖) • v) v :=
      (contDiffAt_const.div (contDiffAt_id.norm ℝ hv) (norm_ne_zero_iff.2 hv)).smul contDiffAt_id
    have h1 : ContDiffAt ℝ ∞ rP v := by
      rw [heq]
      exact (ModelField.recombineL (D.chart p hp).hk).contDiff.contDiffAt.comp v
        (contDiffAt_const.prodMk h0)
    have h2 := (D.chart p hp).contMDiffAt_chart ((D.chart p hp).mem_ball_of_le (hrPR v hv))
    exact ((D.contMDiff_flow _) _).comp v (h2.comp v (contMDiffAt_iff_contDiffAt.2 h1))
  have hΦRS : ∀ v : EuclideanSpace ℝ (Fin (n - (D.chart p hp).k)), v ≠ 0 →
      ΦR v ∈ D.rightSphere p hp ε c := fun v hv => ⟨_, ⟨_, hrPmem v hv, rfl⟩, rfl⟩
  have hORo : IsOpen (D.flow (c - (f p + ε)) ⁻¹'
      ((D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R')) :=
    (D.chart p hp).isOpen_image_ball.preimage (D.continuous_flow _)
  have hSRO : D.rightSphere p hp ε c ⊆ D.flow (c - (f p + ε)) ⁻¹'
      ((D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R') := by
    intro z hz
    rw [D.mem_rightSphere_iff] at hz
    obtain ⟨y, hy, hyz⟩ := hz
    exact ⟨y, (D.chart p hp).mem_ball_of_le
      ((D.chart p hp).morseNorm_le_R_of_mem_rightModelSphere hRp.le hy), hyz⟩
  have hGRsm : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart p hp).k))) ∞ GRf
      (D.flow (c - (f p + ε)) ⁻¹' ((D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R')) := by
    intro z hz
    have h := ((((Real.sqrt (2 * ε))⁻¹ • ModelField.posPartL (D.chart p hp).hk).contMDiff
      (n := ∞)) _).comp z
      (((D.chart p hp).contMDiffAt_symm hz).comp z ((D.contMDiff_flow _) z))
    exact h.contMDiffWithinAt
  have hGΦR : ∀ v : EuclideanSpace ℝ (Fin (n - (D.chart p hp).k)), ‖v‖ = 1 → GRf (ΦR v) = v := by
    intro v hv
    have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; exact zero_ne_one hv
    simp only [hGRf, hΦR]
    rw [hflowR, (D.chart p hp).χ.left_inv ((D.chart p hp).hsrc _ (hrPR v hv0))]
    simp only [hrP]
    rw [ModelField.posPart_recombine, hv, div_one, smul_smul, inv_mul_cancel₀ hs2.ne', one_smul]
  have hΦGR : ∀ z ∈ D.rightSphere p hp ε c, ‖GRf z‖ = 1 ∧ ΦR (GRf z) = z := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hyR := (D.chart p hp).morseNorm_le_R_of_mem_rightModelSphere hRp.le hy
    have hG : GRf (D.flow (f p + ε - c) ((D.chart p hp).χ y)) =
        (Real.sqrt (2 * ε))⁻¹ • posPart (D.chart p hp).hk y := by
      simp only [hGRf]
      rw [hflowR, (D.chart p hp).χ.left_inv ((D.chart p hp).hsrc y hyR)]
    have hny : ‖posPart (D.chart p hp).hk y‖ = Real.sqrt (2 * ε) := by
      rw [← hy.2, Real.sqrt_sq (norm_nonneg _)]
    have hG1 : ‖(Real.sqrt (2 * ε))⁻¹ • posPart (D.chart p hp).hk y‖ = 1 := by
      rw [norm_smul, hny, norm_inv, Real.norm_eq_abs, abs_of_pos hs2, inv_mul_cancel₀ hs2.ne']
    refine ⟨by rw [hG]; exact hG1, ?_⟩
    rw [hG]
    simp only [hΦR, hrP]
    rw [hG1, div_one, smul_smul, mul_inv_cancel₀ hs2.ne', one_smul, ← hy.1,
      DifferentialGeometry.Topology.Morse.CellAttachment.recombine_decompose]
  have hchart : ∀ {x : M} {U : Set (Fin (n - 1) → ℝ)} {φ : (Fin (n - 1) → ℝ) → M},
      D.IsCornerChart c hp hq ε ℓ x U φ → ∃ W : Set M, IsOpen W ∧ φ 0 ∈ W ∧
        W ∩ D.leftSphere q hq ε c ⊆ φ '' U ∧ W ∩ D.rightSphere p hp ε c ⊆ φ '' U := by
    intro x U φ hφ
    obtain ⟨G, hGo, hG⟩ := hφ.open_image U subset_rfl hφ.isOpen_U
    refine ⟨G, hGo, ?_, ?_, ?_⟩
    · have h : φ 0 ∈ φ '' U := mem_image_of_mem φ hφ.zero_mem
      rw [hG] at h
      exact h.1
    · rintro z ⟨hzG, hzS⟩
      rw [hG]
      exact ⟨hzG, hSLlev hzS⟩
    · rintro z ⟨hzG, hzS⟩
      rw [hG]
      exact ⟨hzG, hSRlev hzS⟩
  have hPL : ∀ {x : M} {U : Set (Fin (n - 1) → ℝ)} {φ : (Fin (n - 1) → ℝ) → M},
      D.IsCornerChart c hp hq ε ℓ x U φ → ∀ y ∈ U,
        (φ y ∈ D.leftSphere q hq ε c ↔ ∀ j : Fin (n - 1), ℓ ≤ (j : ℕ) → y j = 0) ∧
        (φ y ∈ D.rightSphere p hp ε c ↔ ∀ j : Fin (n - 1), (j : ℕ) < ℓ → y j = 0) := by
    intro x U φ hφ y hy
    exact ⟨(hφ.memL y hy).trans (hconv y (fun j => ℓ ≤ j)),
      (hφ.memR y hy).trans (hconv y (fun j => j < ℓ))⟩
  obtain ⟨W₁, hW₁o, hW₁0, hW₁L, hW₁R⟩ := hchart hφ₁
  obtain ⟨W₂, hW₂o, hW₂0, hW₂L, hW₂R⟩ := hchart hφ₂
  have hS₁ := hφ0 hφ₁
  have hS₂ := hφ0 hφ₂
  have hne12 : φ₁ 0 ≠ φ₂ 0 := by rw [hx₁, hx₂]; exact hx₁₂
  have hO₁ : φ₁ 0 ∈ OL ∩ OR := ⟨hSLOL hS₁.1, hSROR hS₁.2⟩
  have hO₂ : φ₂ 0 ∈ OL ∩ OR := ⟨hSLOL hS₂.1, hSROR hS₂.2⟩
  obtain ⟨γ₀, hγ₀sm, hγ₀imm, hγ₀inj, hγ₀S, hγ₀T, hγ₀m, hγ₀p⟩ := arcGL (D.chart q hq).k (by omega)
    ΦL GLf _ _ _ F (φ₁ 0) (φ₂ 0) hΦLsm hΦLS hOLo hSLO hGLsm hGΦL hΦGL hS₁.1 hS₂.1 hne12
    hS₁.2 hS₂.2 hFfin (fun z hz hzT => Or.inr (Or.inr (hLR z hz hzT)))
  obtain ⟨γ₁, a₁, δ₁, hγ₁sm, hγ₁imm, hγ₁inj, hγ₁S, hγ₁T, ha₁0, ha₁P, hδ₁, hδ₁ρ, hγ₁end,
    hγ₁far⟩ := arcSL (n - 1) γ₀ (-1) φ₁ U₁ Ψ (OL ∩ OR) W₁ (fun j => ℓ ≤ (j : ℕ)) _ _ 1
    hφ₁.isOpen_U hφ₁.zero_mem hφ₁.smooth hφ₁.immersion hφ₁.inj (hOL.inter hOR) hO₁ hΨsm
    (hΨφ hφ₁) hW₁o hW₁0 hW₁L (fun y hy => (hPL hφ₁ y hy).1)
    (fun y hy => (hPL hφ₁ y hy).2.trans (by simp only [not_le])) hγ₀sm hγ₀imm hγ₀inj hγ₀S
    hγ₀T (Or.inl rfl) hγ₀m one_pos
  have hγ₁p : γ₁ 1 = φ₂ 0 := by rw [hγ₁far 1 (by norm_num), hγ₀p]
  obtain ⟨γ₂, a₂, δ₂, hγ₂sm, hγ₂imm, hγ₂inj, hγ₂S, hγ₂T, ha₂0, ha₂P, hδ₂, hδ₂ρ, hγ₂end,
    hγ₂far⟩ := arcSL (n - 1) γ₁ 1 φ₂ U₂ Ψ (OL ∩ OR) W₂ (fun j => ℓ ≤ (j : ℕ)) _ _ 1
    hφ₂.isOpen_U hφ₂.zero_mem hφ₂.smooth hφ₂.immersion hφ₂.inj (hOL.inter hOR) hO₂ hΨsm
    (hΨφ hφ₂) hW₂o hW₂0 hW₂L (fun y hy => (hPL hφ₂ y hy).1)
    (fun y hy => (hPL hφ₂ y hy).2.trans (by simp only [not_le])) hγ₁sm hγ₁imm hγ₁inj hγ₁S
    hγ₁T (Or.inr rfl) hγ₁p one_pos
  obtain ⟨η₀, hη₀sm, hη₀imm, hη₀inj, hη₀S, hη₀T, hη₀m, hη₀p⟩ := arcGL (n - (D.chart p hp).k)
    (by omega) ΦR GRf _ _ _ F (φ₂ 0) (φ₁ 0) hΦRsm hΦRS hORo hSRO hGRsm hGΦR hΦGR hS₂.2 hS₁.2
    hne12.symm hS₂.1 hS₁.1 hFfin (fun z hz hzT => Or.inr (Or.inr (hLR z hzT hz)))
  obtain ⟨η₁, c₂, ε₁, hη₁sm, hη₁imm, hη₁inj, hη₁S, hη₁T, hc₂0, hc₂P, hε₁, hε₁ρ, hη₁end,
    hη₁far⟩ := arcSL (n - 1) η₀ (-1) φ₂ U₂ Ψ (OL ∩ OR) W₂ (fun j => (j : ℕ) < ℓ) _ _ 1
    hφ₂.isOpen_U hφ₂.zero_mem hφ₂.smooth hφ₂.immersion hφ₂.inj (hOL.inter hOR) hO₂ hΨsm
    (hΨφ hφ₂) hW₂o hW₂0 hW₂R (fun y hy => (hPL hφ₂ y hy).2)
    (fun y hy => (hPL hφ₂ y hy).1.trans (by simp only [not_lt])) hη₀sm hη₀imm hη₀inj hη₀S
    hη₀T (Or.inl rfl) hη₀m one_pos
  have hη₁p : η₁ 1 = φ₁ 0 := by rw [hη₁far 1 (by norm_num), hη₀p]
  obtain ⟨η₂, c₁, ε₂, hη₂sm, hη₂imm, hη₂inj, hη₂S, hη₂T, hc₁0, hc₁P, hε₂, hε₂ρ, hη₂end,
    hη₂far⟩ := arcSL (n - 1) η₁ 1 φ₁ U₁ Ψ (OL ∩ OR) W₁ (fun j => (j : ℕ) < ℓ) _ _ 1
    hφ₁.isOpen_U hφ₁.zero_mem hφ₁.smooth hφ₁.immersion hφ₁.inj (hOL.inter hOR) hO₁ hΨsm
    (hΨφ hφ₁) hW₁o hW₁0 hW₁R (fun y hy => (hPL hφ₁ y hy).2)
    (fun y hy => (hPL hφ₁ y hy).1.trans (by simp only [not_lt])) hη₁sm hη₁imm hη₁inj hη₁S
    hη₁T (Or.inr rfl) hη₁p one_pos
  have hπ : 0 < Real.pi := Real.pi_pos
  have h2π : 0 < 2 / Real.pi := div_pos two_pos hπ
  have hπ2 : 2 / Real.pi * Real.pi = 2 := div_mul_cancel₀ 2 hπ.ne'
  have hc₀ : ∀ x : ℝ, 2 / Real.pi * (Real.pi / 2 * x) = x := by
    intro x
    rw [← mul_assoc, div_mul_div_comm, mul_comm 2 Real.pi,
      div_self (mul_ne_zero hπ.ne' two_ne_zero), one_mul]
  set hh : ℝ → ℝ := fun t => 2 / Real.pi * t - 1 with hhdef
  have hhI : ∀ t ∈ Icc (0 : ℝ) Real.pi, hh t ∈ Icc (-1 : ℝ) 1 := by
    intro t ht
    have h1 : 0 ≤ 2 / Real.pi * t := mul_nonneg h2π.le ht.1
    have h2 : 2 / Real.pi * t ≤ 2 := by
      calc 2 / Real.pi * t ≤ 2 / Real.pi * Real.pi := mul_le_mul_of_nonneg_left ht.2 h2π.le
        _ = 2 := hπ2
    exact ⟨by simp only [hhdef]; linarith only [h1], by simp only [hhdef]; linarith only [h2]⟩
  have hhm : ∀ t, hh t = -1 ↔ t = 0 := by
    intro t
    simp only [hhdef]
    constructor
    · intro h
      have : 2 / Real.pi * t = 0 := by linarith only [h]
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' h2π.ne'
      · exact h'
    · intro h; rw [h, mul_zero, zero_sub]
  have hhp : ∀ t, hh t = 1 ↔ t = Real.pi := by
    intro t
    simp only [hhdef]
    constructor
    · intro h
      have : 2 / Real.pi * t = 2 / Real.pi * Real.pi := by linarith only [h, hπ2]
      exact mul_left_cancel₀ h2π.ne' this
    · intro h; rw [h, hπ2]; norm_num
  have hhd : ∀ t, HasDerivAt hh (2 / Real.pi) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul (2 / Real.pi)).sub_const 1
    rw [mul_one] at this
    exact this
  have hhC : ContDiff ℝ ∞ hh := (contDiff_const.mul contDiff_id).sub contDiff_const
  set δ := min (min δ₁ δ₂) (min (Real.pi / 2 * ε₁) (Real.pi / 2 * ε₂)) with hδdef
  have hδpos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min (mul_pos (div_pos hπ two_pos) hε₁)
    (mul_pos (div_pos hπ two_pos) hε₂))
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ Real.pi / 2 * ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ Real.pi / 2 * ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨γ₂, η₂ ∘ hh, a₁, -a₂, -((2 / Real.pi) • c₁), (2 / Real.pi) • c₂, δ, ?_⟩
  exact
    { hδ := hδpos
      smoothA := hγ₂sm
      smoothB := hη₂sm.comp (contMDiff_iff_contDiff.2 hhC)
      immA := hγ₂imm
      immB := by
        intro t ht
        have hc := mfderiv_comp t ((hη₂sm (hh t)).mdifferentiableAt (by simp))
          (mdifferentiableAt_iff_differentiableAt.2 (hhd t).differentiableAt)
        rw [hc, mfderiv_eq_fderiv, (hhd t).hasFDerivAt.fderiv]
        have e : (ContinuousLinearMap.toSpanSingleton ℝ (2 / Real.pi)) (1 : ℝ) =
            (2 / Real.pi) • (1 : ℝ) := by simp
        change mfderiv 𝓘(ℝ, ℝ) I η₂ (hh t) (ContinuousLinearMap.toSpanSingleton ℝ (2 / Real.pi) 1) ≠ 0
        rw [e]
        intro h0
        have key := (mfderiv 𝓘(ℝ, ℝ) I η₂ (hh t)).map_smul (2 / Real.pi) 1
        have h1 := key.symm.trans h0
        rcases smul_eq_zero.1 h1 with h2 | h2
        · exact absurd h2 h2π.ne'
        · exact hη₂imm (hh t) (hhI t ht) h2
      injA := hγ₂inj
      injB := by
        intro s hs t ht hst
        have h := hη₂inj (hhI s hs) (hhI t ht) hst
        simp only [hhdef] at h
        have : 2 / Real.pi * s = 2 / Real.pi * t := by linarith only [h]
        exact mul_left_cancel₀ h2π.ne' this
      memA := fun t ht => ⟨hγ₂S t, hγ₂T t ht⟩
      memB := by
        intro t ht
        refine ⟨hη₂S (hh t), ?_⟩
        change η₂ (hh t) ∈ _ ↔ _
        rw [hη₂T (hh t) (hhI t ht), hhm, hhp]
      dirA := ⟨ha₁0, neg_ne_zero.2 ha₂0, (hconv a₁ (fun j => ℓ ≤ j)).2 ha₁P,
        (hconv (-a₂) (fun j => ℓ ≤ j)).2 (fun j hj => by simp [ha₂P j hj])⟩
      dirB := ⟨neg_ne_zero.2 (smul_ne_zero h2π.ne' hc₁0),
        smul_ne_zero h2π.ne' hc₂0,
        (hconv _ (fun j => j < ℓ)).2 (fun j hj => by simp [hc₁P j hj]),
        (hconv _ (fun j => j < ℓ)).2 (fun j hj => by simp [hc₂P j hj])⟩
      endA₁ := by
        intro t ht
        have ht1 : |t - -1| < δ₁ := by rw [sub_neg_eq_add]; exact lt_of_lt_of_le ht hδ1
        obtain ⟨hU, heq⟩ := hγ₁end t ht1
        rw [sub_neg_eq_add] at hU heq
        have hfar : 1 ≤ |t - 1| := by
          rw [abs_lt] at ht1
          rw [abs_sub_comm, le_abs]
          left
          linarith only [ht1.2, hδ₁ρ]
        exact ⟨hU, (hγ₂far t hfar).trans heq⟩
      endA₂ := by
        intro t ht
        obtain ⟨hU, heq⟩ := hγ₂end t (lt_of_lt_of_le ht hδ2)
        have e : (1 - t) • -a₂ = (t - 1) • a₂ := by rw [smul_neg, ← neg_smul, neg_sub]
        rw [e]
        exact ⟨hU, heq⟩
      endB₂ := by
        intro t ht
        have hs : |hh t - -1| < ε₁ := by
          simp only [hhdef]
          rw [show 2 / Real.pi * t - 1 - -1 = 2 / Real.pi * t by ring, abs_mul,
            abs_of_pos h2π]
          calc 2 / Real.pi * |t| < 2 / Real.pi * δ :=
                mul_lt_mul_of_pos_left ht h2π
            _ ≤ 2 / Real.pi * (Real.pi / 2 * ε₁) := mul_le_mul_of_nonneg_left hδ3 h2π.le
            _ = ε₁ := hc₀ ε₁
        obtain ⟨hU, heq⟩ := hη₁end (hh t) hs
        have e : (hh t - -1) • c₂ = t • ((2 / Real.pi) • c₂) := by
          rw [smul_smul]
          congr 1
          simp only [hhdef]
          ring
        rw [e] at hU heq
        have hfar : 1 ≤ |hh t - 1| := by
          rw [abs_lt] at hs
          rw [abs_sub_comm, le_abs]
          left
          linarith only [hs.2, hε₁ρ]
        exact ⟨hU, (hη₂far (hh t) hfar).trans heq⟩
      endB₁ := by
        intro t ht
        have hs : |hh t - 1| < ε₂ := by
          simp only [hhdef]
          rw [show 2 / Real.pi * t - 1 - 1 = 2 / Real.pi * (t - Real.pi) by
              rw [mul_sub, hπ2]; ring,
            abs_mul, abs_of_pos h2π]
          calc 2 / Real.pi * |t - Real.pi| < 2 / Real.pi * δ :=
                mul_lt_mul_of_pos_left ht h2π
            _ ≤ 2 / Real.pi * (Real.pi / 2 * ε₂) := mul_le_mul_of_nonneg_left hδ4 h2π.le
            _ = ε₂ := hc₀ ε₂
        obtain ⟨hU, heq⟩ := hη₂end (hh t) hs
        have e : (hh t - 1) • c₁ = (Real.pi - t) • -((2 / Real.pi) • c₁) := by
          rw [smul_neg, smul_smul, ← neg_smul]
          congr 1
          simp only [hhdef]
          rw [mul_comm (Real.pi - t), mul_sub, hπ2]
          ring
        rw [e] at hU heq
        exact ⟨hU, heq⟩ }


end GradientLikeStrip

end DifferentialGeometry.Topology
end
