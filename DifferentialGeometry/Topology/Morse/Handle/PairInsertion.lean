module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import DifferentialGeometry.Topology.Morse.Chart
public import DifferentialGeometry.Topology.Morse.FlowBox
public import DifferentialGeometry.Topology.Morse.TwoCriticalModel
public import DifferentialGeometry.Topology.Morse.Handle.Partners.PartnerPi1
public import DifferentialGeometry.Topology.Morse.IsotopyExtension
public import DifferentialGeometry.Topology.Morse.LevelAnnulus
public import DifferentialGeometry.Topology.Morse.Handle.AttachingCircle

@[expose] public section

set_option autoImplicit false

open Set Filter Function

open scoped _root_.Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.Topology.Morse

open DifferentialGeometry.Topology.IndexOnePartner
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart)

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
variable {f : M → ℝ} {a b : ℝ} {crit : Finset M}

theorem exists_critical_pair_in_flow_box (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) {x₀ : M} {c L ρ : ℝ}
    (B : FlowBox D x₀ c L ρ) (hL : 0 < L) (hρ : 0 < ρ) (hab : a < c - ρ ∧ c + L + ρ < b)
    {l : ℕ} (hl : l < n) :
    ∃ (f₁ : M → ℝ) (q r : M) (K : Set (Fin n → ℝ)), IsCompact K ∧ K ⊆ innerBox B.i₀ ρ L ∧
      (∀ x, x ∉ B.ψ '' K → f₁ x = f x) ∧
      (∀ y ∈ K, c + L / 4 < f₁ (B.ψ y) ∧ f₁ (B.ψ y) < c + 3 * L / 4) ∧
      ModifiedWithin f c (c + L) f₁ ∧ MorseStrip I f₁ a b ∧ q ∈ B.ψ '' K ∧ r ∈ B.ψ '' K ∧
      f₁ q < f₁ r ∧ (∀ x, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f₁ x ↔ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x ∨ x = q ∨ x = r) ∧
      morseIndex I f₁ q = l ∧ morseIndex I f₁ r = l + 1 ∧
      ∀ x, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x → morseIndex I f₁ x = morseIndex I f x := by
  classical
  have _ := hcrit
  obtain ⟨F, K, t₁, t₂, hFs, hK, hKsub, hFoff, hFK, ht12, ht₁K, ht₂K, hFlt, hcritF, hnd₁, hnd₂,
    hidx₁, hidx₂⟩ := exists_smooth_two_critical_model (α := L / 4) (β := 3 * L / 4) hl B.i₀ (half_pos hρ)
      (by linarith)
  have hinbox : innerBox B.i₀ ρ L ⊆ boxSet B.i₀ ρ L := by
    rintro y ⟨h1, h2, h3⟩
    exact ⟨fun j hj => (h1 j hj).trans (by linarith), by linarith, by linarith⟩
  have hKin : K ⊆ innerBox B.i₀ ρ L := fun y hy => hKsub hy
  have hKbox : K ⊆ boxSet B.i₀ ρ L := hKin.trans hinbox
  have hboxOpen : IsOpen (boxSet B.i₀ ρ L) := by
    have h1 : IsOpen {y : Fin n → ℝ | ∀ j, j ≠ B.i₀ → |y j| < ρ} := by
      rw [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun j => ?_
      by_cases hj : j = B.i₀
      · simp [hj]
      · simp only [hj, ne_eq, not_false_eq_true, forall_const]
        exact isOpen_lt (continuous_apply j).abs continuous_const
    exact h1.inter ((isOpen_lt continuous_const (continuous_apply _)).inter
      (isOpen_lt (continuous_apply _) continuous_const))
  let f₁ : M → ℝ := fun x => if x ∈ B.ψ '' K then c + F (B.ψ.symm x) else f x
  have hf₁off : ∀ x, x ∉ B.ψ '' K → f₁ x = f x := fun x hx => by simp only [f₁, hx, ↓reduceIte]
  have hbox_img : ∀ y ∈ boxSet B.i₀ ρ L, f₁ (B.ψ y) = c + F y := by
    intro y hy
    by_cases hyK : B.ψ y ∈ B.ψ '' K
    · rw [show f₁ (B.ψ y) = c + F (B.ψ.symm (B.ψ y)) by simp only [f₁, hyK, ↓reduceIte],
        B.ψ.left_inv (B.box_subset hy)]
    · rw [hf₁off _ hyK, B.level y hy, hFoff y (fun h => hyK (mem_image_of_mem _ h))]
  have hKclosed : IsClosed (B.ψ '' K) :=
    (hK.image_of_continuousOn (B.ψ.continuousOn.mono (hKbox.trans B.box_subset))).isClosed
  have hUopen : IsOpen (B.ψ '' boxSet B.i₀ ρ L) :=
    B.ψ.isOpen_image_of_subset_source hboxOpen B.box_subset
  have hKU : B.ψ '' K ⊆ B.ψ '' boxSet B.i₀ ρ L := image_mono hKbox
  have hev_off : ∀ x, x ∉ B.ψ '' K → f₁ =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [hKclosed.isOpen_compl.mem_nhds hx] with z hz using hf₁off z hz
  have hev_box : ∀ y ∈ boxSet B.i₀ ρ L, (f₁ ∘ B.ψ) =ᶠ[𝓝 y] fun z => F z + c := by
    intro y hy
    filter_upwards [hboxOpen.mem_nhds hy] with z hz
    rw [comp_apply, hbox_img z hz, add_comm]
  have hevf_box : ∀ y ∈ boxSet B.i₀ ρ L, (f ∘ B.ψ) =ᶠ[𝓝 y] fun z => z B.i₀ + c := by
    intro y hy
    filter_upwards [hboxOpen.mem_nhds hy] with z hz
    rw [comp_apply, B.level z hz, add_comm]
  have hf₁s : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₁ := by
    intro x
    by_cases hx : x ∈ B.ψ '' boxSet B.i₀ ρ L
    · obtain ⟨y, hy, rfl⟩ := hx
      have hxt : B.ψ y ∈ B.ψ.target := B.ψ.map_source (B.box_subset hy)
      have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => c + F (B.ψ.symm x)) (B.ψ y) :=
        contMDiffAt_const.add ((hFs.contMDiff.contMDiffAt).comp _
          ((B.smooth_symm _ hxt).contMDiffAt (B.ψ.open_target.mem_nhds hxt)))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hUopen.mem_nhds (mem_image_of_mem _ hy)] with z hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [hbox_img w hw, B.ψ.left_inv (B.box_subset hw)]
    · exact (hf.smooth x).congr_of_eventuallyEq (hev_off x (fun h => hx (hKU h)))
  have hMf₁ := fun y (hy : y ∈ boxSet B.i₀ ρ L) =>
    morseIndex_eq_sigNeg_chartHessian hf₁s B.ψ B.smooth B.smooth_symm (B.box_subset hy)
  have hMf := fun y (hy : y ∈ boxSet B.i₀ ρ L) =>
    morseIndex_eq_sigNeg_chartHessian hf.smooth B.ψ B.smooth B.smooth_symm (B.box_subset hy)
  have hfd₁ : ∀ y ∈ boxSet B.i₀ ρ L, fderiv ℝ (f₁ ∘ B.ψ) y = fderiv ℝ F y := by
    intro y hy
    rw [(hev_box y hy).fderiv_eq, fderiv_add_const]
  have hhess₁ : ∀ y ∈ boxSet B.i₀ ρ L, DifferentialGeometry.Topology.Morse.chartHessianAt (f₁ ∘ B.ψ) y = DifferentialGeometry.Topology.Morse.chartHessianAt F y := by
    intro y hy
    rw [MorseExistence.chartHessianAt_congr (hev_box y hy),
      MonotoneShift.chartHessianAt_add_const]
  have hnocrit : ∀ y ∈ boxSet B.i₀ ρ L, ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f (B.ψ y) := by
    intro y hy h
    have h0 := (hMf y hy).1.1 h
    rw [(hevf_box y hy).fderiv_eq, fderiv_add_const, (hasFDerivAt_apply B.i₀ y).fderiv] at h0
    have := congrArg (fun φ : (Fin n → ℝ) →L[ℝ] ℝ => φ (Pi.single B.i₀ (1 : ℝ))) h0
    simp at this
  have hvalK : ∀ x ∈ B.ψ '' K, f₁ x ∈ Ioo a b ∧ f x ∈ Ioo a b := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := hFK y hy
    obtain ⟨_, h3, h4⟩ := hKsub hy
    rw [hbox_img y (hKbox hy), B.level y (hKbox hy)]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hab.1, hab.2]
  have hMS : MorseStrip I f₁ a b := by
    refine ⟨hf₁s, hf.lt, ?_, ?_, ?_⟩
    · have : f₁ ⁻¹' Icc a b = f ⁻¹' Icc a b := by
        ext x
        by_cases hx : x ∈ B.ψ '' K
        · exact ⟨fun _ => Ioo_subset_Icc_self (hvalK x hx).2,
            fun _ => Ioo_subset_Icc_self (hvalK x hx).1⟩
        · simp only [mem_preimage, hf₁off x hx]
      rw [this]
      exact hf.compact
    · intro x hx
      by_cases hxK : x ∈ B.ψ '' K
      · exfalso
        obtain ⟨h1, h2⟩ := (hvalK x hxK).1
        rcases hx with h | h <;> rw [h] at h1 h2 <;> linarith
      · rw [MonotoneShift.isCriticalPointAt_congr_nhds (hev_off x hxK)]
        apply hf.regular
        rwa [← hf₁off x hxK]
    · intro x hx hcr
      by_cases hxU : x ∈ B.ψ '' boxSet B.i₀ ρ L
      · obtain ⟨y, hy, rfl⟩ := hxU
        have h0 := (hMf₁ y hy).1.1 hcr
        refine (((hMf₁ y hy).2 h0).1).2 ?_
        rw [hhess₁ y hy]
        rw [hfd₁ y hy, hcritF] at h0
        rcases h0 with rfl | rfl
        exacts [hnd₁, hnd₂]
      · have hxK : x ∉ B.ψ '' K := fun h => hxU (hKU h)
        rw [MonotoneShift.isNondegenerateCriticalPointAt_congr_nhds (hev_off x hxK)]
        rw [MonotoneShift.isCriticalPointAt_congr_nhds (hev_off x hxK)] at hcr
        exact hf.nondegenerate x (by rwa [← hf₁off x hxK]) hcr
  refine ⟨f₁, B.ψ (t₂ • Pi.single B.i₀ (1 : ℝ)), B.ψ (t₁ • Pi.single B.i₀ (1 : ℝ)), K, hK, hKin,
    hf₁off, ?_, ?_, hMS, mem_image_of_mem _ ht₂K, mem_image_of_mem _ ht₁K, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hbox_img y (hKbox hy)]
    obtain ⟨h1, h2⟩ := hFK y hy
    constructor <;> linarith
  · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · apply hf₁off
      rintro ⟨y, hy, rfl⟩
      apply hx
      obtain ⟨_, h2, h3⟩ := hKsub hy
      change f (B.ψ y) ∈ Ioo c (c + L)
      rw [B.level y (hKbox hy)]
      constructor <;> linarith
    · by_cases hxK : x ∈ B.ψ '' K
      · obtain ⟨y, hy, rfl⟩ := hxK
        rw [hbox_img y (hKbox hy)]
        obtain ⟨h1, h2⟩ := hFK y hy
        constructor <;> linarith
      · rw [hf₁off x hxK]
        exact hx
  · rw [hbox_img _ (hKbox ht₂K), hbox_img _ (hKbox ht₁K)]
    linarith
  · intro x
    by_cases hxU : x ∈ B.ψ '' boxSet B.i₀ ρ L
    · obtain ⟨y, hy, rfl⟩ := hxU
      rw [(hMf₁ y hy).1, hfd₁ y hy, hcritF]
      have hinj : ∀ t : ℝ, t • (Pi.single B.i₀ (1 : ℝ) : Fin n → ℝ) ∈ K →
          (B.ψ y = B.ψ (t • (Pi.single B.i₀ (1 : ℝ) : Fin n → ℝ)) ↔
            y = t • (Pi.single B.i₀ (1 : ℝ) : Fin n → ℝ)) :=
        fun t ht => ⟨fun h => B.ψ.injOn (B.box_subset hy) (B.box_subset (hKbox ht)) h,
          fun h => congrArg B.ψ h⟩
      rw [hinj _ ht₂K, hinj _ ht₁K]
      simp only [hnocrit y hy, false_or]
      exact or_comm
    · have hxK : x ∉ B.ψ '' K := fun h => hxU (hKU h)
      rw [MonotoneShift.isCriticalPointAt_congr_nhds (hev_off x hxK)]
      have h2 : x ≠ B.ψ (t₂ • Pi.single B.i₀ (1 : ℝ)) :=
        fun h => hxK (h ▸ mem_image_of_mem _ ht₂K)
      have h1 : x ≠ B.ψ (t₁ • Pi.single B.i₀ (1 : ℝ)) :=
        fun h => hxK (h ▸ mem_image_of_mem _ ht₁K)
      simp only [h1, h2, or_false]
  · have hy := hKbox ht₂K
    have h0 : fderiv ℝ (f₁ ∘ B.ψ) (t₂ • Pi.single B.i₀ (1 : ℝ)) = 0 := by
      rw [hfd₁ _ hy, hcritF]
      exact Or.inr rfl
    rw [((hMf₁ _ hy).2 h0).2, hhess₁ _ hy, hidx₂]
  · have hy := hKbox ht₁K
    have h0 : fderiv ℝ (f₁ ∘ B.ψ) (t₁ • Pi.single B.i₀ (1 : ℝ)) = 0 := by
      rw [hfd₁ _ hy, hcritF]
      exact Or.inl rfl
    rw [((hMf₁ _ hy).2 h0).2, hhess₁ _ hy, hidx₁]
  · intro x hx
    have hxK : x ∉ B.ψ '' K := by
      rintro ⟨y, hy, rfl⟩
      exact hnocrit y (hKbox hy) hx
    exact MonotoneShift.morseIndex_congr_nhds (hev_off x hxK)

private theorem exists_local_gradientLike [SigmaCompactSpace M] {f₁ : M → ℝ}
    (hf₁ : MorseStrip I f₁ a b) {Kc O : Set M} (hKc : IsCompact Kc) (hO : IsOpen O)
    (hKO : Kc ⊆ O) {q r : M} (hqr : q ≠ r) (hq : q ∈ interior Kc) (hr : r ∈ interior Kc)
    (hqab : f₁ q ∈ Ioo a b) (hrab : f₁ r ∈ Ioo a b)
    (hcritO : ∀ x ∈ O, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f₁ x ↔ x = q ∨ x = r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (dq : MorseNormalChart I f₁ q) (dr : MorseNormalChart I f₁ r)
      (V : (x : M) → TangentSpace I x) (ε' : ℝ),
      ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) ∧
      IsCompact (tsupport V) ∧ tsupport V ⊆ O ∧
      (∀ x, -1 ≤ dfV I f₁ V x ∧ dfV I f₁ V x ≤ 0) ∧
      dq.χ '' Metric.ball 0 dq.R' ⊆ interior Kc ∧ dr.χ '' Metric.ball 0 dr.R' ⊆ interior Kc ∧
      Disjoint (dq.χ '' Metric.ball 0 dq.R') (dr.χ '' Metric.ball 0 dr.R') ∧
      (∀ y ∈ dq.χ '' Metric.ball 0 dq.R', |f₁ y - f₁ q| < ε) ∧
      (∀ y ∈ dr.χ '' Metric.ball 0 dr.R', |f₁ y - f₁ r| < ε) ∧
      (∀ x ∈ Kc, x ∉ dq.χ '' {y | morseNorm n y < dq.r₀} →
        x ∉ dr.χ '' {y | morseNorm n y < dr.r₀} → dfV I f₁ V x = -1) ∧
      (∀ x ∈ Kc, x ≠ q → x ≠ r → dfV I f₁ V x < 0) ∧
      (∀ y, morseNorm n y < dq.R →
        mfderiv I 𝓘(ℝ, Fin n → ℝ) dq.χ.symm (dq.χ y) (V (dq.χ y)) =
          ModelField.modelField dq.k dq.r₀ y) ∧
      (∀ y, morseNorm n y < dr.R →
        mfderiv I 𝓘(ℝ, Fin n → ℝ) dr.χ.symm (dr.χ y) (V (dr.χ y)) =
          ModelField.modelField dr.k dr.r₀ y) ∧
      0 < ε' ∧ ε' ≤ ε ∧ dq.r₀ ^ 2 < 2 * ε' ∧ 8 * ε' < dq.R ^ 2 ∧ dr.r₀ ^ 2 < 2 * ε' ∧
      8 * ε' < dr.R ^ 2 := by
  classical
  have alg1 : ∀ s ρ ε : ℝ, 0 < s → 8 * s < ρ → ρ ≤ 1 → ρ ≤ ε → s ^ 2 / 2 < ε := by
    intro s ρ ε h1 h2 h3 h4
    nlinarith
  have alg2 : ∀ s m : ℝ, 0 < s → 8 * s < m → s ^ 2 / 2 < m ^ 2 / 40 := by
    intro s m h1 h2
    nlinarith
  have alg3 : ∀ e m R : ℝ, 0 < m → m ≤ R → e ≤ m ^ 2 / 40 → 8 * e < (R / 2) ^ 2 := by
    intro e m R h1 h2 h3
    nlinarith
  have hfc : Continuous f₁ := hf₁.smooth.continuous
  obtain ⟨Uq, Ur, hUq, hUr, hqU, hrU, hUdisj⟩ := t2_separation hqr
  have hqO : q ∈ O := hKO (interior_subset hq)
  have hrO : r ∈ O := hKO (interior_subset hr)
  have hqc : DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f₁ q := (hcritO q hqO).2 (Or.inl rfl)
  have hrc : DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f₁ r := (hcritO r hrO).2 (Or.inr rfl)
  set ρ : ℝ := min 1 ε with hρdef
  have hρ : 0 < ρ := lt_min one_pos hε
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρε : ρ ≤ ε := min_le_right _ _
  obtain ⟨cq0, hcq0R, hcq08, hcq0O⟩ := exists_morseNormalChart hf₁ hqab hqc
    ((isOpen_interior.inter hUq).inter
      (isOpen_Ioo.preimage hfc : IsOpen (f₁ ⁻¹' Ioo (f₁ q - ε) (f₁ q + ε))))
    ⟨⟨hq, hqU⟩, by constructor <;> linarith⟩ hρ
  obtain ⟨cr0, hcr0R, hcr08, hcr0O⟩ := exists_morseNormalChart hf₁ hrab hrc
    ((isOpen_interior.inter hUr).inter
      (isOpen_Ioo.preimage hfc : IsOpen (f₁ ⁻¹' Ioo (f₁ r - ε) (f₁ r + ε))))
    ⟨⟨hr, hrU⟩, by constructor <;> linarith⟩ hρ
  set s : ℝ := min cq0.r₀ cr0.r₀ with hsdef
  have hs : 0 < s := lt_min cq0.hr₀ cr0.hr₀
  have hsq : s ≤ cq0.r₀ := min_le_left _ _
  have hsr : s ≤ cr0.r₀ := min_le_right _ _
  let cq : MorseNormalChart I f₁ q :=
    { cq0 with r₀ := s, hr₀ := hs, hr₀R := by linarith [cq0.hr₀R] }
  let cr : MorseNormalChart I f₁ r :=
    { cr0 with r₀ := s, hr₀ := hs, hr₀R := by linarith [cr0.hr₀R] }
  have hcq8 : 8 * cq.r₀ < cq.R := by change 8 * s < cq0.R; linarith
  have hcr8 : 8 * cr.r₀ < cr.R := by change 8 * s < cr0.R; linarith
  have hcqimg : cq.χ '' Metric.ball 0 cq.R' ⊆ interior Kc ∩ Uq ∩
      f₁ ⁻¹' Ioo (f₁ q - ε) (f₁ q + ε) := hcq0O
  have hcrimg : cr.χ '' Metric.ball 0 cr.R' ⊆ interior Kc ∩ Ur ∩
      f₁ ⁻¹' Ioo (f₁ r - ε) (f₁ r + ε) := hcr0O
  have hdisjqr : Disjoint (cq.χ '' Metric.ball 0 cq.R') (cr.χ '' Metric.ball 0 cr.R') :=
    hUdisj.mono (fun x hx => (hcqimg hx).1.2) (fun x hx => (hcrimg hx).1.2)
  set Bq : Set M := cq.χ '' {y | morseNorm n y < cq.r₀} with hBqdef
  set Br : Set M := cr.χ '' {y | morseNorm n y < cr.r₀} with hBrdef
  have hBqo : IsOpen Bq := cq.isOpen_image_of_lt (by linarith [cq.hr₀R, cq.normalFormRadius_lt_chartBallRadius, cq.hr₀])
  have hBro : IsOpen Br := cr.isOpen_image_of_lt (by linarith [cr.hr₀R, cr.normalFormRadius_lt_chartBallRadius, cr.hr₀])
  set Kreg : Set M := Kc \ (Bq ∪ Br) with hKregdef
  have hKregc : IsCompact Kreg := hKc.diff (hBqo.union hBro)
  have hKreg : ∀ x ∈ Kreg, ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f₁ x := by
    rintro x ⟨hxK, hxB⟩ hxc
    rcases (hcritO x (hKO hxK)).1 hxc with rfl | rfl
    · exact hxB (Or.inl (cq.p_mem_image_lt cq.hr₀))
    · exact hxB (Or.inr (cr.p_mem_image_lt cr.hr₀))
  obtain ⟨Vr, hVr, hVrc, hVrK, hVrb⟩ :=
    DifferentialGeometry.Topology.Morse.exists_unitSpeedVectorField_on_compact I f₁ hf₁.smooth
      Kreg hKregc hKreg
  set bq : M → ℝ := cq.pushFun cq.bumpY with hbqdef
  set br : M → ℝ := cr.pushFun cr.bumpY with hbrdef
  set mq : (x : M) → TangentSpace I x := cq.push cq.modelY with hmqdef
  set mr : (x : M) → TangentSpace I x := cr.push cr.modelY with hmrdef
  set V0 : (x : M) → TangentSpace I x :=
    fun x => bq x • mq x + br x • mr x + (1 - bq x - br x) • Vr x with hV0def
  have hbqs : ContMDiff I 𝓘(ℝ, ℝ) ∞ bq := cq.contMDiff_pushFun_bumpY
  have hbrs : ContMDiff I 𝓘(ℝ, ℝ) ∞ br := cr.contMDiff_pushFun_bumpY
  have hV0s : ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
      (fun x => (⟨x, V0 x⟩ : TangentBundle I M)) :=
    ((hbqs.smul_section cq.contMDiff_push_modelY).add_section
      (hbrs.smul_section cr.contMDiff_push_modelY)).add_section
      (((contMDiff_const.sub hbqs).sub hbrs).smul_section hVr)
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K', hK'c, hKcK', hK'O⟩ := exists_compact_between hKc hO hKO
  obtain ⟨κ, hκ0, hκ1, hκ01⟩ := exists_contMDiffMap_zero_one_of_isClosed I (n := ⊤)
    isOpen_interior.isClosed_compl hKc.isClosed
    (disjoint_compl_left_iff_subset.2 hKcK')
  set V : (x : M) → TangentSpace I x := fun x => κ x • V0 x with hVdef
  have hVs : ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
      (fun x => (⟨x, V x⟩ : TangentBundle I M)) :=
    κ.contMDiff.smul_section hV0s
  have hκts : tsupport κ ⊆ K' := by
    refine closure_minimal (fun x hx => ?_) hK'c.isClosed
    by_contra h
    exact hx (hκ0 (fun h' => h (interior_subset h')))
  have hVts : tsupport V ⊆ K' :=
    (tsupport_smul_subset_left (fun x => κ x) (fun x => (V0 x : Fin n → ℝ))).trans hκts
  have hdfV0 : ∀ x, dfV I f₁ V0 x = bq x * dfV I f₁ mq x + br x * dfV I f₁ mr x +
      (1 - bq x - br x) * dfV I f₁ Vr x := by
    intro x
    rw [← dfL_apply]
    simp only [hV0def, map_add, map_smul, smul_eq_mul, dfL_apply]
  have hdfV : ∀ x, dfV I f₁ V x = κ x * dfV I f₁ V0 x := by
    intro x
    rw [← dfL_apply]
    simp only [hVdef, map_smul, smul_eq_mul, dfL_apply]
  have hbq01 : ∀ x, 0 ≤ bq x ∧ bq x ≤ 1 := fun x =>
    ⟨cq.pushFun_bumpY_nonneg x, cq.pushFun_bumpY_le_one x⟩
  have hbr01 : ∀ x, 0 ≤ br x ∧ br x ≤ 1 := fun x =>
    ⟨cr.pushFun_bumpY_nonneg x, cr.pushFun_bumpY_le_one x⟩
  have hbqr : ∀ x, bq x = 0 ∨ br x = 0 := by
    intro x
    by_cases h1 : bq x = 0
    · exact Or.inl h1
    · refine Or.inr (by_contra fun h2 => ?_)
      exact hdisjqr.notMem_of_mem_left (cq.mem_image_ball_of_pushFun_bumpY_ne_zero h1)
        (cr.mem_image_ball_of_pushFun_bumpY_ne_zero h2)
  have hmqb : ∀ x, -1 ≤ dfV I f₁ mq x ∧ dfV I f₁ mq x ≤ 0 :=
    fun x => cq.dfV_push_modelY_bounds hf₁.smooth x
  have hmrb : ∀ x, -1 ≤ dfV I f₁ mr x ∧ dfV I f₁ mr x ≤ 0 :=
    fun x => cr.dfV_push_modelY_bounds hf₁.smooth x
  have hVrb' : ∀ x, -1 ≤ dfV I f₁ Vr x ∧ dfV I f₁ Vr x ≤ 0 := fun x => hVrb x
  have hVrK' : ∀ x ∈ Kreg, dfV I f₁ Vr x = -1 := fun x hx => hVrK x hx
  have hsum1 : ∀ x, bq x + br x ≤ 1 := by
    intro x
    rcases hbqr x with h | h <;> rw [h] <;> linarith [hbq01 x, hbr01 x]
  have hV0rate : ∀ x, -1 ≤ dfV I f₁ V0 x ∧ dfV I f₁ V0 x ≤ 0 := by
    intro x
    rw [hdfV0]
    obtain ⟨h1, h2⟩ := hbq01 x
    obtain ⟨h3, h4⟩ := hbr01 x
    obtain ⟨h5, h6⟩ := hmqb x
    obtain ⟨h7, h8⟩ := hmrb x
    obtain ⟨h9, h10⟩ := hVrb' x
    have h11 := hsum1 x
    have e1 : 0 ≤ bq x * (dfV I f₁ mq x + 1) := mul_nonneg h1 (by linarith only [h5])
    have e2 : 0 ≤ br x * (dfV I f₁ mr x + 1) := mul_nonneg h3 (by linarith only [h7])
    have e3 : 0 ≤ (1 - bq x - br x) * (dfV I f₁ Vr x + 1) :=
      mul_nonneg (by linarith only [h11]) (by linarith only [h9])
    have e4 : bq x * dfV I f₁ mq x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 h6
    have e5 : br x * dfV I f₁ mr x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h3 h8
    have e6 : (1 - bq x - br x) * dfV I f₁ Vr x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [h11]) h10
    constructor
    · nlinarith only [e1, e2, e3, h11]
    · nlinarith only [e4, e5, e6]
  have hVrate : ∀ x, -1 ≤ dfV I f₁ V x ∧ dfV I f₁ V x ≤ 0 := by
    intro x
    rw [hdfV]
    obtain ⟨h1, h2⟩ := hκ01 x
    obtain ⟨h3, h4⟩ := hV0rate x
    constructor
    · nlinarith only [h1, h2, h3, h4]
    · nlinarith only [h1, h2, h3, h4]
  have hκKc : ∀ x ∈ Kc, κ x = 1 := fun x hx => hκ1 hx
  have hbq1 : ∀ x ∈ Bq, bq x = 1 := by
    rintro x ⟨y, hy, rfl⟩
    exact cq.pushFun_bumpY_chart_eq_one (by
      have : morseNorm n y < cq.r₀ := hy
      linarith [hcq8, cq.hr₀])
  have hbr1 : ∀ x ∈ Br, br x = 1 := by
    rintro x ⟨y, hy, rfl⟩
    exact cr.pushFun_bumpY_chart_eq_one (by
      have : morseNorm n y < cr.r₀ := hy
      linarith [hcr8, cr.hr₀])
  have hmq1 : ∀ x, x ∉ Bq → bq x * dfV I f₁ mq x = -bq x := by
    intro x hx
    by_cases h : bq x = 0
    · rw [h]; ring
    · obtain ⟨y, hy, rfl⟩ := cq.mem_of_pushFun_bumpY_ne_zero h
      rw [cq.dfV_push_modelY_eq_neg_one hf₁.smooth hy (not_lt.1 fun h' => hx ⟨y, h', rfl⟩)]
      ring
  have hmr1 : ∀ x, x ∉ Br → br x * dfV I f₁ mr x = -br x := by
    intro x hx
    by_cases h : br x = 0
    · rw [h]; ring
    · obtain ⟨y, hy, rfl⟩ := cr.mem_of_pushFun_bumpY_ne_zero h
      rw [cr.dfV_push_modelY_eq_neg_one hf₁.smooth hy (not_lt.1 fun h' => hx ⟨y, h', rfl⟩)]
      ring
  have hunit : ∀ x ∈ Kc, x ∉ Bq → x ∉ Br → dfV I f₁ V x = -1 := by
    intro x hxK hxq hxr
    have hxreg : x ∈ Kreg := ⟨hxK, fun h => h.elim hxq hxr⟩
    rw [hdfV, hκKc x hxK, one_mul, hdfV0, hmq1 x hxq, hmr1 x hxr, hVrK' x hxreg]
    ring
  have hneg : ∀ x ∈ Kc, x ≠ q → x ≠ r → dfV I f₁ V x < 0 := by
    intro x hxK hxq hxr
    rw [hdfV, hκKc x hxK, one_mul, hdfV0]
    obtain ⟨h1, h2⟩ := hbq01 x
    obtain ⟨h3, h4⟩ := hbr01 x
    obtain ⟨h5, h6⟩ := hmqb x
    obtain ⟨h7, h8⟩ := hmrb x
    have e4 : bq x * dfV I f₁ mq x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 h6
    have e5 : br x * dfV I f₁ mr x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h3 h8
    rcases (hsum1 x).lt_or_eq with hlt | heq
    · have hxq' : x ∉ Bq := fun h => by
        have := hbq1 x h
        linarith only [this, hlt, h3]
      have hxr' : x ∉ Br := fun h => by
        have := hbr1 x h
        linarith only [this, hlt, h1]
      rw [hVrK' x ⟨hxK, fun h => h.elim hxq' hxr'⟩]
      nlinarith only [e4, e5, hlt]
    · rcases hbqr x with h0 | h0
      · have hb1 : br x = 1 := by linarith only [h0, heq]
        obtain ⟨y, hy, rfl⟩ := cr.mem_of_pushFun_bumpY_ne_zero
          (show br x ≠ 0 by rw [hb1]; exact one_ne_zero)
        have hy0 : y ≠ 0 := fun h => hxr (by rw [h]; exact cr.hχ0)
        have := cr.dfV_push_modelY_neg hf₁.smooth hy hy0
        rw [h0, hb1]
        nlinarith only [this]
      · have hb1 : bq x = 1 := by linarith only [h0, heq]
        obtain ⟨y, hy, rfl⟩ := cq.mem_of_pushFun_bumpY_ne_zero
          (show bq x ≠ 0 by rw [hb1]; exact one_ne_zero)
        have hy0 : y ≠ 0 := fun h => hxq (by rw [h]; exact cq.hχ0)
        have := cq.dfV_push_modelY_neg hf₁.smooth hy hy0
        rw [h0, hb1]
        nlinarith only [this]
  have hmodq : ∀ y, morseNorm n y < cq.R / 2 →
      mfderiv I 𝓘(ℝ, Fin n → ℝ) cq.χ.symm (cq.χ y) (V (cq.χ y)) =
        ModelField.modelField cq.k cq.r₀ y := by
    intro y hy
    have hyb : y ∈ Metric.ball (0 : Fin n → ℝ) cq.R' := cq.mem_ball_of_le (by linarith [cq.R_pos])
    have hxK : cq.χ y ∈ Kc := interior_subset (hcqimg (mem_image_of_mem _ hyb)).1.1
    have hb1 : bq (cq.χ y) = 1 := cq.pushFun_bumpY_chart_eq_one hy.le
    have hb0 : br (cq.χ y) = 0 := (hbqr _).resolve_left (by rw [hb1]; exact one_ne_zero)
    have hVe : V (cq.χ y) = mq (cq.χ y) := by
      simp only [hVdef, hV0def, hκKc _ hxK, hb1, hb0, one_smul, zero_smul, add_zero, sub_self]
    rw [hVe]
    exact cq.pullback_push_modelY (by linarith [cq.R_pos])
  have hmodr : ∀ y, morseNorm n y < cr.R / 2 →
      mfderiv I 𝓘(ℝ, Fin n → ℝ) cr.χ.symm (cr.χ y) (V (cr.χ y)) =
        ModelField.modelField cr.k cr.r₀ y := by
    intro y hy
    have hyb : y ∈ Metric.ball (0 : Fin n → ℝ) cr.R' := cr.mem_ball_of_le (by linarith [cr.R_pos])
    have hxK : cr.χ y ∈ Kc := interior_subset (hcrimg (mem_image_of_mem _ hyb)).1.1
    have hb1 : br (cr.χ y) = 1 := cr.pushFun_bumpY_chart_eq_one hy.le
    have hb0 : bq (cr.χ y) = 0 := (hbqr _).resolve_right (by rw [hb1]; exact one_ne_zero)
    have hVe : V (cr.χ y) = mr (cr.χ y) := by
      simp only [hVdef, hV0def, hκKc _ hxK, hb1, hb0, one_smul, zero_smul, zero_add, sub_zero,
        sub_self, add_zero]
    rw [hVe]
    exact cr.pullback_push_modelY (by linarith [cr.R_pos])
  set m : ℝ := min cq0.R cr0.R with hmdef
  have hm : 0 < m := lt_min cq0.R_pos cr0.R_pos
  have hmq : m ≤ cq0.R := min_le_left _ _
  have hmr : m ≤ cr0.R := min_le_right _ _
  have hsm : 8 * s < m := lt_min (by linarith) (by linarith)
  have hsρ : 8 * s < ρ := by linarith
  set ε' : ℝ := min ε (m ^ 2 / 40) with hε'def
  have hε'pos : 0 < ε' := lt_min hε (by positivity)
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hε'm : ε' ≤ m ^ 2 / 40 := min_le_right _ _
  have hs2 : s ^ 2 / 2 < ε' := lt_min (alg1 s ρ ε hs hsρ hρ1 hρε) (alg2 s m hs hsm)
  refine ⟨cq.halve hcq8, cr.halve hcr8, V, ε', hVs,
    hK'c.of_isClosed_subset (isClosed_tsupport _) hVts, hVts.trans hK'O, hVrate,
    fun x hx => (hcqimg hx).1.1, fun x hx => (hcrimg hx).1.1, hdisjqr, ?_, ?_,
    fun x hx h1 h2 => hunit x hx h1 h2, hneg, fun y hy => hmodq y hy, fun y hy => hmodr y hy,
    hε'pos, hε'ε, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have := (hcqimg hy).2
    simp only [mem_preimage, mem_Ioo] at this
    rw [abs_sub_lt_iff]
    constructor <;> linarith [this.1, this.2]
  · intro y hy
    have := (hcrimg hy).2
    simp only [mem_preimage, mem_Ioo] at this
    rw [abs_sub_lt_iff]
    constructor <;> linarith [this.1, this.2]
  · change s ^ 2 < 2 * ε'
    linarith
  · change 8 * ε' < (cq0.R / 2) ^ 2
    exact alg3 ε' m cq0.R hm hmq hε'm
  · change s ^ 2 < 2 * ε'
    linarith
  · change 8 * ε' < (cr0.R / 2) ^ 2
    exact alg3 ε' m cr0.R hm hmr hε'm

private theorem gradientLikeInsert_box_bounds {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) :
    ρ / 2 < 5 * ρ / 8 ∧ 5 * ρ / 8 < 3 * ρ / 4 ∧ 3 * ρ / 4 < ρ ∧
      L / 8 < 3 * L / 16 ∧ 3 * L / 16 < L / 4 ∧
      3 * L / 4 < 13 * L / 16 ∧ 13 * L / 16 < 7 * L / 8 ∧
      -ρ < L / 8 ∧ 7 * L / 8 < L + ρ := by
  repeat' constructor
  all_goals linarith only [hL, hρ]

private theorem gradientLikeInsert_rate {k u v : ℝ} (hk : 0 ≤ k ∧ k ≤ 1)
    (hu : -1 ≤ u ∧ u ≤ 0) (hv : k ≠ 1 → -1 ≤ v ∧ v ≤ 0) :
    -1 ≤ k * u + (1 - k) * v ∧ k * u + (1 - k) * v ≤ 0 := by
  by_cases hk1 : k = 1
  · simpa only [hk1, one_mul, sub_self, zero_mul, add_zero] using hu
  have hv' := hv hk1
  have h1k : 0 ≤ 1 - k := sub_nonneg.mpr hk.2
  constructor
  · calc
      -1 = k * (-1) + (1 - k) * (-1) := by ring
      _ ≤ k * u + (1 - k) * v := add_le_add
        (mul_le_mul_of_nonneg_left hu.1 hk.1) (mul_le_mul_of_nonneg_left hv'.1 h1k)
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hk.1 hu.2)
      (mul_nonpos_of_nonneg_of_nonpos h1k hv'.2)

private theorem gradientLikeInsert_unit {k u v : ℝ}
    (hu : k ≠ 0 → u = -1) (hv : k ≠ 1 → v = -1) :
    k * u + (1 - k) * v = -1 := by
  by_cases hk0 : k = 0
  · rw [hk0, hv (by rw [hk0]; norm_num)]
    ring
  by_cases hk1 : k = 1
  · rw [hk1, hu (by rw [hk1]; norm_num)]
    ring
  rw [hu hk0, hv hk1]
  ring

private theorem gradientLikeInsert_neg {k u v : ℝ} (hk : 0 ≤ k ∧ k ≤ 1)
    (hu : k ≠ 0 → u < 0) (hv : k ≠ 1 → v < 0) :
    k * u + (1 - k) * v < 0 := by
  by_cases hk0 : k = 0
  · simpa only [hk0, zero_mul, sub_zero, one_mul, zero_add] using
      hv (by rw [hk0]; norm_num)
  by_cases hk1 : k = 1
  · simpa only [hk1, one_mul, sub_self, zero_mul, add_zero] using
      hu (by rw [hk1]; norm_num)
  have hu' : k * u < 0 := mul_neg_of_pos_of_neg (lt_of_le_of_ne hk.1 (Ne.symm hk0)) (hu hk0)
  have hv' : (1 - k) * v < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne hk.2 hk1)) (hv hk1)
  exact add_neg hu' hv'

private theorem gradientLikeInsert_disjoint {α β : Type*} [DecidableEq α]
    {q r : α} {crit : Finset α}
    (A : ∀ p, p ∈ insert q (insert r crit) → Set β) (Aq Ar : Set β)
    (Ao : ∀ p, p ∈ crit → Set β)
    (hq : ∀ hp, A q hp = Aq) (hr : ∀ hp, A r hp = Ar)
    (ho : ∀ p hp hp', A p hp' = Ao p hp)
    (hqr : Disjoint Aq Ar) (hqo : ∀ p hp, Disjoint Aq (Ao p hp))
    (hro : ∀ p hp, Disjoint Ar (Ao p hp))
    (hoo : ∀ p hp p' hp', p ≠ p' → Disjoint (Ao p hp) (Ao p' hp')) :
    ∀ p hp p' hp', p ≠ p' → Disjoint (A p hp) (A p' hp') := by
  have hsplit : ∀ p ∈ insert q (insert r crit), p = q ∨ p = r ∨ p ∈ crit := by
    intro p hp
    rcases Finset.mem_insert.1 hp with hp | hp
    · exact Or.inl hp
    exact Or.inr (Finset.mem_insert.1 hp)
  intro p hp p' hp' hpp
  rcases hsplit p hp with rfl | rfl | hpc <;>
    rcases hsplit p' hp' with rfl | rfl | hpc'
  · exact absurd rfl hpp
  · rw [hq, hr]; exact hqr
  · rw [hq, ho p' hpc']; exact hqo p' hpc'
  · rw [hr, hq]; exact hqr.symm
  · exact absurd rfl hpp
  · rw [hr, ho p' hpc']; exact hro p' hpc'
  · rw [ho p hpc, hq]; exact (hqo p hpc).symm
  · rw [ho p hpc, hr]; exact (hro p hpc).symm
  · rw [ho p hpc, ho p' hpc']; exact hoo p hpc p' hpc' hpp

theorem exists_gradientLike_add_two_critical_points [SigmaCompactSpace M] [DecidableEq M]
    (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) {x₀ : M} {c L ρ : ℝ}
    (B : FlowBox D x₀ c L ρ) (hL : 0 < L) (hρ : 0 < ρ) (hab : a < c - ρ ∧ c + L + ρ < b)
    {f₁ : M → ℝ} (hf₁ : MorseStrip I f₁ a b) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hKin : K ⊆ innerBox B.i₀ ρ L) (hf₁K : ∀ x, x ∉ B.ψ '' K → f₁ x = f x)
    {q r : M} (hqK : q ∈ B.ψ '' K) (hrK : r ∈ B.ψ '' K) (hqr : q ≠ r)
    (hf₁Kv : ∀ y ∈ K, c + L / 4 < f₁ (B.ψ y) ∧ f₁ (B.ψ y) < c + 3 * L / 4)
    (hcrit₁ : ∀ x, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f₁ x ↔ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x ∨ x = q ∨ x = r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : GradientLikeStrip I f₁ a b (insert q (insert r crit)),
      (∀ x (hx : x ∈ crit),
        (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).χ =
            (D.chart x hx).χ ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).k =
            (D.chart x hx).k ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).R =
            (D.chart x hx).R ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).R' =
            (D.chart x hx).R' ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).r₀ =
            (D.chart x hx).r₀ ∧
          D₁.rm x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) = D.rm x hx) ∧
      (∀ x, x ∉ B.ψ '' midBox B.i₀ ρ L → D₁.V x = D.V x) ∧
      (∀ x (hx : x ∈ insert q (insert r crit)), x = q ∨ x = r →
        (D₁.chart x hx).χ '' Metric.ball 0 (D₁.chart x hx).R' ⊆ B.ψ '' midBox B.i₀ ρ L ∧
        ∀ y ∈ (D₁.chart x hx).χ '' Metric.ball 0 (D₁.chart x hx).R', |f₁ y - f₁ x| < ε) ∧
      ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ ∀ x (hx : x ∈ insert q (insert r crit)), x = q ∨ x = r →
        (D₁.chart x hx).r₀ ^ 2 < 2 * ε' ∧ 8 * ε' < D₁.rm x hx ^ 2 := by
  classical
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := hf.smooth
  have hf₁s : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₁ := hf₁.smooth
  set Q : Set (Fin n → ℝ) := {y | (∀ j, j ≠ B.i₀ → |y j| ≤ 5 * ρ / 8) ∧
    3 * L / 16 ≤ y B.i₀ ∧ y B.i₀ ≤ 13 * L / 16} with hQdef
  set Qo : Set (Fin n → ℝ) := {y | (∀ j, j ≠ B.i₀ → |y j| < 5 * ρ / 8) ∧
    3 * L / 16 < y B.i₀ ∧ y B.i₀ < 13 * L / 16} with hQodef
  have hQoQ : Qo ⊆ Q := fun y hy => ⟨fun j hj => (hy.1 j hj).le, hy.2.1.le, hy.2.2.le⟩
  obtain ⟨hρ25, hρ53, hρ31, hL23, hL34, hL1316, hL137, hρL, hLρ⟩ :=
    gradientLikeInsert_box_bounds hL hρ
  have hQmid : Q ⊆ midBox B.i₀ ρ L := fun y hy =>
    ⟨fun j hj => (hy.1 j hj).trans_lt hρ53, hL23.trans_le hy.2.1, hy.2.2.trans_lt hL137⟩
  have hmidbox : midBox B.i₀ ρ L ⊆ boxSet B.i₀ ρ L := fun y hy =>
    ⟨fun j hj => (hy.1 j hj).trans hρ31, hρL.trans hy.2.1, hy.2.2.trans hLρ⟩
  have hinQo : innerBox B.i₀ ρ L ⊆ Qo := fun y hy =>
    ⟨fun j hj => (hy.1 j hj).trans hρ25, hL34.trans hy.2.1, hy.2.2.trans hL1316⟩
  have hKbox : K ⊆ boxSet B.i₀ ρ L :=
    hKin.trans (hinQo.trans (hQoQ.trans (hQmid.trans hmidbox)))
  have hQbox : Q ⊆ boxSet B.i₀ ρ L := hQmid.trans hmidbox
  have hQc : IsCompact Q := by
    have hEq : Q = (⋂ j, {y : Fin n → ℝ | j ≠ B.i₀ → |y j| ≤ 5 * ρ / 8}) ∩
        ({y | 3 * L / 16 ≤ y B.i₀} ∩ {y | y B.i₀ ≤ 13 * L / 16}) := by
      ext y
      simp only [hQdef, mem_iInter, mem_inter_iff, Set.mem_ofPred_eq]
    have hcl : IsClosed Q := by
      rw [hEq]
      refine (isClosed_iInter fun j => ?_).inter
        ((isClosed_le continuous_const (continuous_apply B.i₀)).inter
          (isClosed_le (continuous_apply B.i₀) continuous_const))
      by_cases hj : j = B.i₀
      · simp [hj]
      · simpa [hj] using isClosed_le ((continuous_apply j).abs) continuous_const
    set C : ℝ := 5 * ρ / 8 + 13 * L / 16 with hCdef
    refine (isCompact_Icc (a := fun _ : Fin n => -C) (b := fun _ => C)).of_isClosed_subset hcl ?_
    intro y hy
    refine ⟨fun j => ?_, fun j => ?_⟩
    · by_cases hj : j = B.i₀
      · subst hj
        change -C ≤ y B.i₀
        linarith only [hL, hρ, hCdef, hy.2.1]
      · have := abs_le.1 (hy.1 j hj)
        change -C ≤ y j
        linarith only [hL, hCdef, this.1]
    · by_cases hj : j = B.i₀
      · subst hj
        change y B.i₀ ≤ C
        linarith only [hL, hρ, hCdef, hy.2.2]
      · have := abs_le.1 (hy.1 j hj)
        change y j ≤ C
        linarith only [hL, hCdef, this.2]
  have hQoo : IsOpen Qo := by
    have hEq : Qo = (⋂ j, {y : Fin n → ℝ | j ≠ B.i₀ → |y j| < 5 * ρ / 8}) ∩
        ({y | 3 * L / 16 < y B.i₀} ∩ {y | y B.i₀ < 13 * L / 16}) := by
      ext y
      simp only [hQodef, mem_iInter, mem_inter_iff, Set.mem_ofPred_eq]
    rw [hEq]
    refine (isOpen_iInter_of_finite fun j => ?_).inter
      ((isOpen_lt continuous_const (continuous_apply B.i₀)).inter
        (isOpen_lt (continuous_apply B.i₀) continuous_const))
    by_cases hj : j = B.i₀
    · simp [hj]
    · simpa [hj] using isOpen_lt ((continuous_apply j).abs) continuous_const
  have hmido : IsOpen (midBox B.i₀ ρ L) := by
    have hEq : midBox B.i₀ ρ L = (⋂ j, {y : Fin n → ℝ | j ≠ B.i₀ → |y j| < 3 * ρ / 4}) ∩
        ({y | L / 8 < y B.i₀} ∩ {y | y B.i₀ < 7 * L / 8}) := by
      ext y
      simp only [midBox, mem_iInter, mem_inter_iff, Set.mem_ofPred_eq]
    rw [hEq]
    refine (isOpen_iInter_of_finite fun j => ?_).inter
      ((isOpen_lt continuous_const (continuous_apply B.i₀)).inter
        (isOpen_lt (continuous_apply B.i₀) continuous_const))
    by_cases hj : j = B.i₀
    · simp [hj]
    · simpa [hj] using isOpen_lt ((continuous_apply j).abs) continuous_const
  set Kc : Set M := B.ψ '' Q with hKcdef
  set O : Set M := B.ψ '' midBox B.i₀ ρ L with hOdef
  have hKcc : IsCompact Kc :=
    hQc.image_of_continuousOn (B.ψ.continuousOn.mono (hQbox.trans B.box_subset))
  have hOo : IsOpen O :=
    (B.ψ.isOpen_image_iff_of_subset_source (hmidbox.trans B.box_subset)).2 hmido
  have hKcO : Kc ⊆ O := image_mono hQmid
  have hQoint : B.ψ '' Qo ⊆ interior Kc :=
    interior_maximal (image_mono hQoQ)
      ((B.ψ.isOpen_image_iff_of_subset_source
        (hQoQ.trans (hQbox.trans B.box_subset))).2 hQoo)
  have hψKint : B.ψ '' K ⊆ interior Kc := (image_mono (hKin.trans hinQo)).trans hQoint
  have hintbox : interior Kc ⊆ B.ψ '' boxSet B.i₀ ρ L :=
    interior_subset.trans (image_mono hQbox)
  have hintmid : interior Kc ⊆ O := interior_subset.trans hKcO
  have hψKc : IsCompact (B.ψ '' K) :=
    hK.image_of_continuousOn (B.ψ.continuousOn.mono (hKbox.trans B.box_subset))
  have hf₁box : ∀ y ∈ boxSet B.i₀ ρ L, f₁ (B.ψ y) ∈ Ioo a b := by
    intro y hy
    by_cases hyK : B.ψ y ∈ B.ψ '' K
    · obtain ⟨y', hy', hyy⟩ := hyK
      rw [← hyy]
      obtain ⟨h1, h2⟩ := hf₁Kv y' hy'
      constructor <;> linarith only [hL, hρ, h1, h2, hab.1, hab.2]
    · rw [hf₁K _ hyK, B.level y hy]
      constructor <;> linarith only [hy.2.1, hy.2.2, hab.1, hab.2]
  have hqab : f₁ q ∈ Ioo a b := by
    obtain ⟨y, hy, rfl⟩ := hqK
    exact hf₁box y (hKbox hy)
  have hrab : f₁ r ∈ Ioo a b := by
    obtain ⟨y, hy, rfl⟩ := hrK
    exact hf₁box y (hKbox hy)
  have hold_out : ∀ p (hp : p ∈ crit), ∀ x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R',
      x ∉ B.ψ '' boxSet B.i₀ ρ L := by
    rintro p hp x hx ⟨y, hy, rfl⟩
    exact B.avoid y hy p hp hx
  have hcrit_out : ∀ p ∈ crit, p ∉ B.ψ '' boxSet B.i₀ ρ L := fun p hp =>
    hold_out p hp p (D.chart p hp).p_mem_image_ball
  have hnocrit : ∀ x ∈ B.ψ '' boxSet B.i₀ ρ L, ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x := by
    rintro x ⟨y, hy, rfl⟩ hc
    have hmem : B.ψ y ∈ crit := (hcrit _).2 ⟨by
      rw [B.level y hy]
      constructor <;> linarith only [hy.2.1, hy.2.2, hab.1, hab.2], hc⟩
    exact hcrit_out _ hmem ⟨y, hy, rfl⟩
  have hcritO : ∀ x ∈ O, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f₁ x ↔ x = q ∨ x = r := by
    intro x hx
    rw [hcrit₁ x]
    have hn := hnocrit x (image_mono hmidbox hx)
    exact ⟨fun h => h.elim (fun hc => (hn hc).elim) id, Or.inr⟩
  have hqc : q ∉ crit := fun h => hcrit_out q h (image_mono hKbox hqK)
  have hrc : r ∉ crit := fun h => hcrit_out r h (image_mono hKbox hrK)
  obtain ⟨dq, dr, V, ε', hVs, hVc, hVO, hVrate, hdqK, hdrK, hdqr, hdqε, hdrε, hVunit, hVneg,
      hdqmod, hdrmod, hε'0, hε'ε, hdq1, hdq2, hdr1, hdr2⟩ :=
    exists_local_gradientLike hf₁ hKcc hOo hKcO hqr (hψKint hqK) (hψKint hrK) hqab hrab hcritO hε
  set Sq : Set M := dq.χ '' {y | morseNorm n y ≤ dq.R} with hSqdef
  set Sr : Set M := dr.χ '' {y | morseNorm n y ≤ dr.R} with hSrdef
  have hSqc : IsCompact Sq := dq.isCompact_image_le dq.normalFormRadius_lt_chartBallRadius
  have hSrc : IsCompact Sr := dr.isCompact_image_le dr.normalFormRadius_lt_chartBallRadius
  have hSqb : Sq ⊆ dq.χ '' Metric.ball 0 dq.R' := image_mono fun y hy => dq.mem_ball_of_le hy
  have hSrb : Sr ⊆ dr.χ '' Metric.ball 0 dr.R' := image_mono fun y hy => dr.mem_ball_of_le hy
  have hSint : B.ψ '' K ∪ Sq ∪ Sr ⊆ interior Kc :=
    union_subset (union_subset hψKint (hSqb.trans hdqK)) (hSrb.trans hdrK)
  obtain ⟨κ, hκ0, hκ1, hκ01⟩ := exists_contMDiffMap_zero_one_of_isClosed I (n := ⊤)
    isOpen_interior.isClosed_compl ((hψKc.union hSqc).union hSrc).isClosed
    (disjoint_compl_left_iff_subset.2 hSint)
  have hκK : ∀ x ∈ B.ψ '' K, κ x = 1 := fun x hx => hκ1 (Or.inl (Or.inl hx))
  have hκSq : ∀ x ∈ Sq, κ x = 1 := fun x hx => hκ1 (Or.inl (Or.inr hx))
  have hκSr : ∀ x ∈ Sr, κ x = 1 := fun x hx => hκ1 (Or.inr hx)
  have hκint : ∀ x, κ x ≠ 0 → x ∈ interior Kc := by
    intro x hx
    by_contra h
    exact hx (hκ0 h)
  have hκnK : ∀ x, κ x ≠ 1 → x ∉ B.ψ '' K := fun x hx hK => hx (hκK x hK)
  have hκ01' : ∀ x, 0 ≤ κ x ∧ κ x ≤ 1 := fun x => hκ01 x
  set V₁ : (x : M) → TangentSpace I x := fun x => κ x • V x + (1 - κ x) • D.V x with hV₁def
  have hV₁s : ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
      (fun x => (⟨x, V₁ x⟩ : TangentBundle I M)) :=
    (κ.contMDiff.smul_section hVs).add_section
      ((contMDiff_const.sub κ.contMDiff).smul_section D.smooth)
  have hV₁c : IsCompact (tsupport V₁) := by
    refine (hVc.union D.compact).of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
    by_contra h
    simp only [mem_union, not_or] at h
    apply hx
    have h1 : V x = 0 := image_eq_zero_of_notMem_tsupport h.1
    have h2 : D.V x = 0 := image_eq_zero_of_notMem_tsupport h.2
    simp [hV₁def, h1, h2]
    rfl
  have hdfV₁ : ∀ x, dfV I f₁ V₁ x = κ x * dfV I f₁ V x + (1 - κ x) * dfV I f₁ D.V x := by
    intro x
    rw [← dfL_apply]
    simp only [hV₁def, map_add, map_smul, smul_eq_mul, dfL_apply]
  have hev : ∀ x, x ∉ B.ψ '' K → f₁ =ᶠ[𝓝 x] f := fun x hx =>
    eventually_of_mem (hψKc.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hf₁K y hy
  have hdfeq : ∀ x, x ∉ B.ψ '' K → dfV I f₁ D.V x = dfV I f D.V x := by
    intro x hx
    unfold dfV
    rw [(hev x hx).mfderiv_eq]
    rfl
  have hV₁out : ∀ x, κ x = 0 → V₁ x = D.V x := by
    intro x hx
    simp only [hV₁def, hx, zero_smul, sub_zero, one_smul, zero_add]
  have hV₁in : ∀ x, κ x = 1 → V₁ x = V x := by
    intro x hx
    simp only [hV₁def, hx, one_smul, sub_self, zero_smul, add_zero]
  have hold_nK : ∀ p (hp : p ∈ crit), ∀ x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R',
      x ∉ B.ψ '' K := fun p hp x hx hxK => hold_out p hp x hx (image_mono hKbox hxK)
  have hold_nint : ∀ p (hp : p ∈ crit), ∀ x ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R',
      x ∉ interior Kc := fun p hp x hx hxK => hold_out p hp x hx (hintbox hxK)
  obtain ⟨old, hold⟩ : ∃ old : ∀ p (hp : p ∈ crit), MorseNormalChart I f₁ p,
      ∀ p hp, (old p hp).χ = (D.chart p hp).χ ∧ (old p hp).k = (D.chart p hp).k ∧
        (old p hp).R = (D.chart p hp).R ∧ (old p hp).R' = (D.chart p hp).R' ∧
        (old p hp).r₀ = (D.chart p hp).r₀ := by
    refine ⟨fun p hp =>
      { k := (D.chart p hp).k
        hk := (D.chart p hp).hk
        hkidx := by
          rw [MonotoneShift.morseIndex_congr_nhds
            (hev p (hold_nK p hp p (D.chart p hp).p_mem_image_ball))]
          exact (D.chart p hp).hkidx
        χ := (D.chart p hp).χ
        R := (D.chart p hp).R
        R' := (D.chart p hp).R'
        r₀ := (D.chart p hp).r₀
        hr₀ := (D.chart p hp).hr₀
        hr₀R := (D.chart p hp).hr₀R
        normalFormRadius_lt_chartBallRadius := (D.chart p hp).normalFormRadius_lt_chartBallRadius
        hχ0 := (D.chart p hp).hχ0
        hball := (D.chart p hp).hball
        hsrc := (D.chart p hp).hsrc
        hnorm := fun y hy => by
          rw [hf₁K _ (hold_nK p hp _ (mem_image_of_mem _ ((D.chart p hp).mem_ball_of_le hy))),
            hf₁K _ (hold_nK p hp p (D.chart p hp).p_mem_image_ball)]
          exact (D.chart p hp).hnorm y hy
        hχ := (D.chart p hp).hχ
        hχsymm := (D.chart p hp).hχsymm }, fun p hp => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  have hmemc : ∀ p (hp : p ∈ insert q (insert r crit)), p ≠ q → p ≠ r → p ∈ crit :=
    fun p hp hpq hpr => Finset.mem_of_mem_insert_of_ne (Finset.mem_of_mem_insert_of_ne hp hpq) hpr
  obtain ⟨ch, hchq, hchr, hcho⟩ : ∃ ch : ∀ p (hp : p ∈ insert q (insert r crit)),
      MorseNormalChart I f₁ p,
      (∀ hp, ch q hp = dq) ∧ (∀ hp, ch r hp = dr) ∧
        ∀ p (hp : p ∈ crit) hp', ch p hp' = old p hp := by
    refine ⟨fun p hp => if hpq : p = q then hpq ▸ dq else if hpr : p = r then hpr ▸ dr else
      old p (hmemc p hp hpq hpr), fun hp => by simp, fun hp => by simp [hqr.symm], ?_⟩
    intro p hp hp'
    have hpq : p ≠ q := fun h => hqc (h ▸ hp)
    have hpr : p ≠ r := fun h => hrc (h ▸ hp)
    simp [hpq, hpr]
  obtain ⟨rmf, hrmq, hrmr, hrmo⟩ : ∃ rmf : ∀ p (hp : p ∈ insert q (insert r crit)), ℝ,
      (∀ hp, rmf q hp = dq.R) ∧ (∀ hp, rmf r hp = dr.R) ∧
        ∀ p (hp : p ∈ crit) hp', rmf p hp' = D.rm p hp := by
    refine ⟨fun p hp => if hpq : p = q then dq.R else if hpr : p = r then dr.R else
      D.rm p (hmemc p hp hpq hpr), fun hp => by simp, fun hp => by simp [hqr.symm], ?_⟩
    intro p hp hp'
    have hpq : p ≠ q := fun h => hqc (h ▸ hp)
    have hpr : p ≠ r := fun h => hrc (h ▸ hp)
    simp [hpq, hpr]
  have hsplit : ∀ p (hp : p ∈ insert q (insert r crit)),
      p = q ∨ p = r ∨ (p ≠ q ∧ p ≠ r ∧ p ∈ crit) := by
    intro p hp
    by_cases hpq : p = q
    · exact Or.inl hpq
    by_cases hpr : p = r
    · exact Or.inr (Or.inl hpr)
    exact Or.inr (Or.inr ⟨hpq, hpr, hmemc p hp hpq hpr⟩)
  have hqmem : q ∈ insert q (insert r crit) := Finset.mem_insert_self q _
  have hrmem : r ∈ insert q (insert r crit) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self r _)
  have hcmem : ∀ p ∈ crit, p ∈ insert q (insert r crit) := fun p hp =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
  have hrate₁ : ∀ x, -1 ≤ dfV I f₁ V₁ x ∧ dfV I f₁ V₁ x ≤ 0 := by
    intro x
    rw [hdfV₁]
    refine gradientLikeInsert_rate (hκ01' x) (hVrate x) ?_
    intro hk1
    rw [hdfeq x (hκnK x hk1)]
    exact D.dfV_rate x
  have hunit₁ : ∀ x ∈ f₁ ⁻¹' Icc a b,
      (∀ p hp, x ∉ (ch p hp).χ '' {y | morseNorm n y < (ch p hp).r₀}) → dfV I f₁ V₁ x = -1 := by
    intro x hx hxB
    have hA : κ x ≠ 0 → dfV I f₁ V x = -1 := by
      intro hk0
      have hq' := hxB q hqmem
      have hr' := hxB r hrmem
      rw [hchq] at hq'
      rw [hchr] at hr'
      exact hVunit x (interior_subset (hκint x hk0)) hq' hr'
    have hB : κ x ≠ 1 → dfV I f₁ D.V x = -1 := by
      intro hk1
      have hxK := hκnK x hk1
      rw [hdfeq x hxK]
      refine D.unit x ?_ fun p hp hmem => ?_
      · change f x ∈ Icc a b
        rw [← hf₁K x hxK]
        exact hx
      · have := hxB p (hcmem p hp)
        rw [hcho p hp, (hold p hp).1, (hold p hp).2.2.2.2] at this
        exact this hmem
    rw [hdfV₁]
    exact gradientLikeInsert_unit hA hB
  have hneg₁ : ∀ x ∈ f₁ ⁻¹' Icc a b, x ∉ insert q (insert r crit) → dfV I f₁ V₁ x < 0 := by
    intro x hx hxc
    have hxq : x ≠ q := fun h => hxc (h ▸ hqmem)
    have hxr : x ≠ r := fun h => hxc (h ▸ hrmem)
    have hxc' : x ∉ crit := fun h => hxc (hcmem x h)
    have hA : κ x ≠ 0 → dfV I f₁ V x < 0 := fun hk0 =>
      hVneg x (interior_subset (hκint x hk0)) hxq hxr
    have hB : κ x ≠ 1 → dfV I f₁ D.V x < 0 := by
      intro hk1
      have hxK := hκnK x hk1
      rw [hdfeq x hxK]
      refine D.neg x ?_ hxc'
      change f x ∈ Icc a b
      rw [← hf₁K x hxK]
      exact hx
    rw [hdfV₁]
    exact gradientLikeInsert_neg (hκ01' x) hA hB
  have hqbox : dq.χ '' Metric.ball 0 dq.R' ⊆ B.ψ '' boxSet B.i₀ ρ L := hdqK.trans hintbox
  have hrbox : dr.χ '' Metric.ball 0 dr.R' ⊆ B.ψ '' boxSet B.i₀ ρ L := hdrK.trans hintbox
  have hdisj_old : ∀ p (hp : p ∈ crit) (S : Set M), S ⊆ B.ψ '' boxSet B.i₀ ρ L →
      Disjoint S ((D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R') := fun p hp S hS =>
    Set.disjoint_left.2 fun x hx1 hx2 => hold_out p hp x hx2 (hS hx1)
  have hdisj₁ : ∀ p hp p' hp', p ≠ p' →
      Disjoint ((ch p hp).χ '' Metric.ball 0 (ch p hp).R')
        ((ch p' hp').χ '' Metric.ball 0 (ch p' hp').R') := by
    refine gradientLikeInsert_disjoint
      (fun p hp => (ch p hp).χ '' Metric.ball 0 (ch p hp).R')
      (dq.χ '' Metric.ball 0 dq.R') (dr.χ '' Metric.ball 0 dr.R')
      (fun p hp => (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R')
      ?_ ?_ ?_ hdqr ?_ ?_ D.disjoint
    · intro hp
      rw [hchq]
    · intro hp
      rw [hchr]
    · intro p hp hp'
      rw [hcho p hp, (hold p hp).1, (hold p hp).2.2.2.1]
    · intro p hp
      exact hdisj_old p hp _ hqbox
    · intro p hp
      exact hdisj_old p hp _ hrbox
  have hinStrip₁ : ∀ p hp, (ch p hp).χ '' Metric.ball 0 (ch p hp).R' ⊆ f₁ ⁻¹' Ioo a b := by
    have hbox' : B.ψ '' boxSet B.i₀ ρ L ⊆ f₁ ⁻¹' Ioo a b := by
      rintro x ⟨y, hy, rfl⟩
      exact hf₁box y hy
    intro p hp
    rcases hsplit p hp with rfl | rfl | ⟨hpq, hpr, hpc⟩
    · rw [hchq]; exact hqbox.trans hbox'
    · rw [hchr]; exact hrbox.trans hbox'
    · rw [hcho p hpc, (hold p hpc).1, (hold p hpc).2.2.2.1]
      intro x hx
      change f₁ x ∈ Ioo a b
      rw [hf₁K x (hold_nK p hpc x hx)]
      exact D.inStrip p hpc hx
  have hrm₁ : ∀ p hp, 2 * (ch p hp).r₀ < rmf p hp ∧ rmf p hp ≤ (ch p hp).R := by
    intro p hp
    rcases hsplit p hp with rfl | rfl | ⟨hpq, hpr, hpc⟩
    · rw [hchq, hrmq]
      exact ⟨by linarith only [dq.hr₀R, dq.hr₀], le_rfl⟩
    · rw [hchr, hrmr]
      exact ⟨by linarith only [dr.hr₀R, dr.hr₀], le_rfl⟩
    · rw [hcho p hpc, (hold p hpc).2.2.2.2, (hold p hpc).2.2.1, hrmo p hpc]
      exact D.hrm p hpc
  have hmodel₁ : ∀ p hp, ∀ y, morseNorm n y < rmf p hp →
      mfderiv I 𝓘(ℝ, Fin n → ℝ) (ch p hp).χ.symm ((ch p hp).χ y) (V₁ ((ch p hp).χ y)) =
        ModelField.modelField (ch p hp).k (ch p hp).r₀ y := by
    intro p hp y hy
    rcases hsplit p hp with rfl | rfl | ⟨hpq, hpr, hpc⟩
    · rw [hrmq] at hy
      rw [hchq, hV₁in _ (hκSq _ (mem_image_of_mem _ hy.le))]
      exact hdqmod y hy
    · rw [hrmr] at hy
      rw [hchr, hV₁in _ (hκSr _ (mem_image_of_mem _ hy.le))]
      exact hdrmod y hy
    · rw [hrmo p hpc] at hy
      rw [hcho p hpc, (hold p hpc).1, (hold p hpc).2.1, (hold p hpc).2.2.2.2]
      have hyb : y ∈ Metric.ball (0 : Fin n → ℝ) (D.chart p hpc).R' :=
        (D.chart p hpc).mem_ball_of_le (hy.le.trans (D.hrm p hpc).2)
      have hk0 : κ ((D.chart p hpc).χ y) = 0 := by
        by_contra h
        exact hold_nint p hpc _ (mem_image_of_mem _ hyb) (hκint _ h)
      rw [hV₁out _ hk0]
      exact D.model p hpc y hy
  let D₁ : GradientLikeStrip I f₁ a b (insert q (insert r crit)) :=
    { V := V₁
      smooth := hV₁s
      compact := hV₁c
      rate := hrate₁
      chart := ch
      disjoint := hdisj₁
      inStrip := hinStrip₁
      unit := hunit₁
      neg := hneg₁
      rm := rmf
      hrm := hrm₁
      model := hmodel₁ }
  refine ⟨D₁, ?_, ?_, ?_, ε', hε'0, hε'ε, ?_⟩
  · intro x hx
    change (ch x _).χ = _ ∧ (ch x _).k = _ ∧ (ch x _).R = _ ∧ (ch x _).R' = _ ∧
      (ch x _).r₀ = _ ∧ rmf x _ = _
    rw [hcho x hx, hrmo x hx]
    exact ⟨(hold x hx).1, (hold x hx).2.1, (hold x hx).2.2.1, (hold x hx).2.2.2.1,
      (hold x hx).2.2.2.2, rfl⟩
  · intro x hx
    change V₁ x = D.V x
    refine hV₁out x (by_contra fun h => hx (hintmid (hκint x h)))
  · intro x hx hxqr
    change (ch x hx).χ '' Metric.ball 0 (ch x hx).R' ⊆ O ∧
      ∀ y ∈ (ch x hx).χ '' Metric.ball 0 (ch x hx).R', |f₁ y - f₁ x| < ε
    rcases hxqr with rfl | rfl
    · rw [hchq]
      exact ⟨hdqK.trans hintmid, hdqε⟩
    · rw [hchr]
      exact ⟨hdrK.trans hintmid, hdrε⟩
  · intro x hx hxqr
    change (ch x hx).r₀ ^ 2 < 2 * ε' ∧ 8 * ε' < rmf x hx ^ 2
    rcases hxqr with rfl | rfl
    · rw [hchq, hrmq]
      exact ⟨hdq1, hdq2⟩
    · rw [hchr, hrmr]
      exact ⟨hdr1, hdr2⟩


theorem exists_birth_pair_in_flow_box [SigmaCompactSpace M] [DecidableEq M] (h5 : 5 ≤ n)
    (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) {x₀ : M} {c L ρ : ℝ}
    (B : FlowBox D x₀ c L ρ) (hL : 0 < L) (hρ : 0 < ρ) (hab : a < c - ρ ∧ c + L + ρ < b)
    {ε : ℝ} (hε : 0 < ε) (hεL : 16 * ε < L) :
    ∃ (f₁ : M → ℝ) (q r : M) (D₁ : GradientLikeStrip I f₁ a b (insert q (insert r crit))),
      ModifiedWithin f c (c + L) f₁ ∧ MorseStrip I f₁ a b ∧
      (∀ x, x ∉ B.ψ '' midBox B.i₀ ρ L → f₁ x = f x ∧ D₁.V x = D.V x) ∧
      (∀ x, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f₁ x ↔ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x ∨ x = q ∨ x = r) ∧
      q ∈ B.ψ '' midBox B.i₀ ρ L ∧ r ∈ B.ψ '' midBox B.i₀ ρ L ∧
      c + L / 4 < f₁ q ∧ f₁ q < f₁ r ∧ f₁ r < c + 3 * L / 4 ∧
      morseIndex I f₁ q = 2 ∧ morseIndex I f₁ r = 3 ∧
      (∀ x, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x → morseIndex I f₁ x = morseIndex I f x) ∧
      (∀ x (hx : x ∈ crit),
        (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).χ =
            (D.chart x hx).χ ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).k =
            (D.chart x hx).k ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).R =
            (D.chart x hx).R ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).R' =
            (D.chart x hx).R' ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).r₀ =
            (D.chart x hx).r₀ ∧
          D₁.rm x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) = D.rm x hx) ∧
      (∀ x (hx : x ∈ insert q (insert r crit)), x = q ∨ x = r →
        (D₁.chart x hx).χ '' Metric.ball 0 (D₁.chart x hx).R' ⊆ B.ψ '' midBox B.i₀ ρ L ∧
        ∀ y ∈ (D₁.chart x hx).χ '' Metric.ball 0 (D₁.chart x hx).R', |f₁ y - f₁ x| < ε) ∧
      ∃ (hkq : (D₁.chart q (Finset.mem_insert_self q _)).k = 2) (ε' : ℝ), 0 < ε' ∧ ε' ≤ ε ∧
        2 * ε' < f₁ r - f₁ q ∧
        (D₁.chart q (Finset.mem_insert_self q _)).r₀ ^ 2 < 2 * ε' ∧
        8 * ε' < D₁.rm q (Finset.mem_insert_self q _) ^ 2 ∧
        (∀ y ∈ (D₁.chart q (Finset.mem_insert_self q _)).leftModelSphere ε',
          ∀ s ∈ Icc 0 (f₁ q - ε' - c), ∀ x (hx : x ∈ insert q (insert r crit)),
            D₁.flow s ((D₁.chart q (Finset.mem_insert_self q _)).χ y) ∉
              D₁.closedSmallBall x hx) ∧
        (∀ t, leftLoop D₁ q (Finset.mem_insert_self q _) hkq ε' c t ∈
          B.ψ '' bottomFace B.i₀ ρ) ∧
        isLevelLoop I f₁ c (leftLoop D₁ q (Finset.mem_insert_self q _) hkq ε' c) := by
  have hl : 2 < n := by omega
  obtain ⟨f₁, q, r, K, hK, hKin, hf₁K, hlevK, hmod, hf₁, hqK, hrK, hqr, hcrit₁, hidxq, hidxr,
    hidxold⟩ := exists_critical_pair_in_flow_box (l := 2) hf D hcrit B hL hρ hab hl
  have hinmid : innerBox B.i₀ ρ L ⊆ midBox B.i₀ ρ L := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := hy
    refine ⟨fun j hj => ?_, by linarith, by linarith⟩
    have := h1 j hj
    linarith
  have hKmid : B.ψ '' K ⊆ B.ψ '' midBox B.i₀ ρ L := image_mono (hKin.trans hinmid)
  have hf₁eq : ∀ x, x ∉ B.ψ '' midBox B.i₀ ρ L → f₁ x = f x :=
    fun x hx => hf₁K x (fun h => hx (hKmid h))
  have hqlev : c + L / 4 < f₁ q ∧ f₁ q < c + 3 * L / 4 := by
    obtain ⟨y, hy, rfl⟩ := hqK
    exact hlevK y hy
  have hrlev : c + L / 4 < f₁ r ∧ f₁ r < c + 3 * L / 4 := by
    obtain ⟨y, hy, rfl⟩ := hrK
    exact hlevK y hy
  set ε₅ : ℝ := min ε ((f₁ r - f₁ q) / 4) with hε₅def
  have hε₅pos : 0 < ε₅ := lt_min hε (by linarith)
  have hε₅le : ε₅ ≤ ε := min_le_left _ _
  have hε₅gap : ε₅ ≤ (f₁ r - f₁ q) / 4 := min_le_right _ _
  obtain ⟨D₁, hold, hVeq, hnew, ε', hε'pos, hε'le, hε'⟩ :=
    exists_gradientLike_add_two_critical_points hf D hcrit B hL hρ hab hf₁ hK hKin hf₁K hqK hrK
      (fun h => by subst h; exact lt_irrefl _ hqr) hlevK hcrit₁ hε₅pos
  have hqmem : q ∈ insert q (insert r crit) := Finset.mem_insert_self q _
  have hkq : (D₁.chart q hqmem).k = 2 := by
    rw [← (D₁.chart q hqmem).hkidx, hidxq]
  have hεq := hε' q hqmem (Or.inl rfl)
  have hchartq := (hnew q hqmem (Or.inl rfl)).1
  have hothers : ∀ x (hx : x ∈ insert q (insert r crit)), x ≠ q →
      ∀ y ∈ D₁.closedSmallBall x hx, y ∈ B.ψ '' boxSet B.i₀ ρ L → f₁ q - ε' < f₁ y := by
    intro x hx hxq y hy hyB
    rcases Finset.mem_insert.1 hx with h | hx1
    · exact absurd h hxq
    rcases Finset.mem_insert.1 hx1 with hxr | hx'
    · subst hxr
      have hy' := D₁.closedSmallBall_subset_image_ball x hx hy
      have habs := (hnew x hx (Or.inr rfl)).2 y hy'
      have := (abs_lt.1 habs).1
      linarith
    · exfalso
      obtain ⟨hχ, -, -, -, hr0, -⟩ := hold x hx'
      have hy2 : y ∈ D.closedSmallBall x hx' := by
        simp only [GradientLikeStrip.closedSmallBall] at hy ⊢
        rw [hχ, hr0] at hy
        exact hy
      obtain ⟨z, hz, rfl⟩ := hyB
      exact B.avoid z hz x hx' (D.closedSmallBall_subset_image_ball x hx' hy2)
  have hf₁mid : ∀ y ∈ midBox B.i₀ ρ L, c < f₁ (B.ψ y) := by
    intro y hy
    by_cases hyK : B.ψ y ∈ B.ψ '' K
    · obtain ⟨y', hy', hyy⟩ := hyK
      have := (hlevK y' hy').1
      rw [hyy] at this
      linarith
    · have hyB : y ∈ boxSet B.i₀ ρ L := by
        obtain ⟨h1, h2, h3⟩ := hy
        exact ⟨fun j hj => (h1 j hj).trans (by linarith), by linarith, by linarith⟩
      rw [hf₁K _ hyK, B.level y hyB]
      linarith [hy.2.1]
  have hD6 := leftLoop_mem_bottomFace hf₁ D D₁ B hL hρ hab hf₁eq hf₁mid
    (fun x hx => hVeq x hx) hqmem hε'pos hεq hchartq hothers
  have hfree : ∀ y ∈ (D₁.chart q hqmem).leftModelSphere ε',
      ∀ s ∈ Icc 0 (f₁ q - ε' - c), ∀ x (hx : x ∈ insert q (insert r crit)),
        D₁.flow s ((D₁.chart q hqmem).χ y) ∉ D₁.closedSmallBall x hx :=
    fun y hy => (hD6 y hy).1
  have hcirc : ∀ t : ℝ, (fun i => circ2 t (Fin.cast hkq i)) ≠ 0 := by
    intro t h
    have h0 := congrFun h (Fin.cast hkq.symm 0)
    have h1 := congrFun h (Fin.cast hkq.symm 1)
    simp only [Fin.cast_cast, Fin.cast_eq_self, Pi.zero_apply, circ2] at h0 h1
    change Real.cos (2 * Real.pi * t) = 0 at h0
    change Real.sin (2 * Real.pi * t) = 0 at h1
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    rw [h0, h1] at this
    norm_num at this
  have hRq : 2 * ε' ≤ (D₁.chart q hqmem).R ^ 2 := by
    have h1 := (D₁.hrm q hqmem).2
    have h2 := D₁.rm_pos q hqmem
    have h3 : D₁.rm q hqmem ^ 2 ≤ (D₁.chart q hqmem).R ^ 2 := pow_le_pow_left₀ h2.le h1 2
    nlinarith only [h2, h3, hεq.2, hε'pos]
  have hc : a ≤ c := by linarith [hab.1]
  have hcq : c ≤ f₁ q - ε' := by linarith [hqlev.1]
  refine ⟨f₁, q, r, D₁, hmod, hf₁, fun x hx => ⟨hf₁eq x hx, hVeq x hx⟩, hcrit₁, hKmid hqK,
    hKmid hrK, hqlev.1, hqr, hrlev.2, hidxq, hidxr, hidxold, hold, ?_, hkq, ε', hε'pos,
    hε'le.trans hε₅le, by linarith, hεq.1, hεq.2, hfree, ?_, ?_⟩
  · intro x hx hxqr
    obtain ⟨h1, h2⟩ := hnew x hx hxqr
    exact ⟨h1, fun y hy => (h2 y hy).trans_le hε₅le⟩
  · intro t
    exact (hD6 _ ((D₁.chart q hqmem).sphereParam_mem_leftModelSphere hε'pos.le (hcirc t))).2
  · exact isLevelLoop_leftLoop hf₁.smooth D₁ hqmem hkq hε'pos hRq hc hcq hfree

theorem exists_birth_pair_above_loop [SigmaCompactSpace M] [DecidableEq M] (h5 : 5 ≤ n)
    (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) {c₂ c₃ : ℝ}
    (hc : a < c₂ ∧ c₂ < c₃ ∧ c₃ < b)
    (hband : ∀ y, f y ∈ Icc c₂ c₃ → ∀ p (hp : p ∈ crit),
      y ∉ closure ((D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'))
    {γ : ℝ → M} (hγ : isLevelLoop I f c₂ γ) {Hm : ℝ → ℝ → M}
    (hH : isLevelHomotopy f c₂ Hm γ (fun _ => γ 0)) {ε : ℝ} (hε : 0 < ε)
    (hεc : 64 * ε < c₃ - c₂) :
    ∃ (f₁ : M → ℝ) (q r : M) (D₁ : GradientLikeStrip I f₁ a b (insert q (insert r crit)))
      (K : Set M), IsCompact K ∧ K ⊆ f ⁻¹' Ioo (c₂ + (c₃ - c₂) / 4) c₃ ∧
      K ⊆ f₁ ⁻¹' Ioo (c₂ + (c₃ - c₂) / 4) c₃ ∧
      (∀ x, x ∉ K → f₁ x = f x ∧ D₁.V x = D.V x) ∧
      ModifiedWithin f c₂ c₃ f₁ ∧ MorseStrip I f₁ a b ∧
      (∀ x, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f₁ x ↔ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x ∨ x = q ∨ x = r) ∧
      q ∈ K ∧ r ∈ K ∧ c₂ + (c₃ - c₂) / 8 < f₁ q ∧ f₁ q < f₁ r ∧
      f₁ r < c₃ - (c₃ - c₂) / 8 ∧
      morseIndex I f₁ q = 2 ∧ morseIndex I f₁ r = 3 ∧
      (∀ x, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x → morseIndex I f₁ x = morseIndex I f x) ∧
      (∀ x (hx : x ∈ crit),
        (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).χ =
            (D.chart x hx).χ ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).k =
            (D.chart x hx).k ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).R =
            (D.chart x hx).R ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).R' =
            (D.chart x hx).R' ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).r₀ =
            (D.chart x hx).r₀ ∧
          D₁.rm x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) = D.rm x hx) ∧
      (∀ x (hx : x ∈ insert q (insert r crit)), x = q ∨ x = r →
        (D₁.chart x hx).χ '' Metric.ball 0 (D₁.chart x hx).R' ⊆ K ∧
        ∀ y ∈ (D₁.chart x hx).χ '' Metric.ball 0 (D₁.chart x hx).R', |f₁ y - f₁ x| < ε) ∧
      ∃ (hkq : (D₁.chart q (Finset.mem_insert_self q _)).k = 2) (ε' : ℝ), 0 < ε' ∧ ε' ≤ ε ∧
        2 * ε' < f₁ r - f₁ q ∧
        (D₁.chart q (Finset.mem_insert_self q _)).r₀ ^ 2 < 2 * ε' ∧
        8 * ε' < D₁.rm q (Finset.mem_insert_self q _) ^ 2 ∧
        (∀ y ∈ (D₁.chart q (Finset.mem_insert_self q _)).leftModelSphere ε',
          ∀ s ∈ Icc 0 (f₁ q - ε' - (c₂ + (c₃ - c₂) / 4)),
            ∀ x (hx : x ∈ insert q (insert r crit)),
              D₁.flow s ((D₁.chart q (Finset.mem_insert_self q _)).χ y) ∉
                D₁.closedSmallBall x hx) ∧
        isLevelLoop I f (c₂ + (c₃ - c₂) / 4)
          (leftLoop D₁ q (Finset.mem_insert_self q _) hkq ε' (c₂ + (c₃ - c₂) / 4)) ∧
        ∃ H : ℝ → ℝ → M, isLevelHomotopy f c₂ H γ (fun θ => D.flow ((c₃ - c₂) / 4)
          (leftLoop D₁ q (Finset.mem_insert_self q _) hkq ε' (c₂ + (c₃ - c₂) / 4) θ)) := by
  obtain ⟨ha2, h23, h3b⟩ := hc
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := hf.smooth
  have hL₀ : 0 < (c₃ - c₂) / 4 := by linarith
  have hnoSmall : ∀ y, f y ∈ Icc c₂ c₃ → ∀ p (hp : p ∈ crit), y ∉ D.smallBall p hp :=
    fun y hy p hp hmem => hband y hy p hp (subset_closure (D.smallBall_subset_image_ball p hp hmem))
  have hnoClosed : ∀ y, f y ∈ Icc c₂ c₃ → ∀ p (hp : p ∈ crit), y ∉ D.closedSmallBall p hp :=
    fun y hy p hp hmem =>
      hband y hy p hp (subset_closure (D.closedSmallBall_subset_image_ball p hp hmem))
  have hγ0 : f (γ 0) = c₂ := hγ.2.2.2.2 0
  set x₀ : M := D.flow (-((c₃ - c₂) / 4)) (γ 0) with hx₀def
  have hx₀ : f x₀ = c₂ + (c₃ - c₂) / 4 := by
    have h := GradientLikeStrip.f_flow_eq_sub_of_levels hfs (D := D) (x := γ 0)
      (T := -((c₃ - c₂) / 4)) (by rw [hγ0]; exact ⟨ha2.le, (h23.trans h3b).le⟩)
      (by rw [hγ0]; constructor <;> linarith) (by
        intro y hy p hp
        refine hnoSmall y ?_ p hp
        rw [hγ0, uIcc_of_le (by linarith)] at hy
        exact ⟨hy.1, by linarith [hy.2]⟩)
      (-((c₃ - c₂) / 4)) right_mem_uIcc
    rw [h, hγ0]; ring
  have hflowx₀ : D.flow ((c₃ - c₂) / 4) x₀ = γ 0 := D.flow_flow_neg (γ 0) _
  have hfree : ∀ s ∈ Icc (-((c₃ - c₂) / 2)) 0, ∀ p (hp : p ∈ crit),
      D.flow s x₀ ∉ closure ((D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R') := by
    have h := GradientLikeStrip.f_flow_eq_sub_of_levels hfs (D := D) (x := x₀)
      (T := -((c₃ - c₂) / 2)) (by rw [hx₀]; constructor <;> linarith)
      (by rw [hx₀]; constructor <;> linarith) (by
        intro y hy p hp
        refine hnoSmall y ?_ p hp
        rw [hx₀, uIcc_of_le (by linarith)] at hy
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    intro s hs p hp
    have hs' : s ∈ uIcc 0 (-((c₃ - c₂) / 2)) := by
      rw [uIcc_of_ge (by linarith)]; exact hs
    refine hband _ ?_ p hp
    rw [h s hs', hx₀]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨ρ, hρ, -, hρa, hρb, ⟨B⟩⟩ := exists_level_flow_box hf D hx₀ (L := (c₃ - c₂) / 2)
    (by linarith) ⟨by linarith, by linarith⟩ hfree one_pos
  obtain ⟨f₁, q, r, D₁, hmod, hMS, hoff, hcrit₁, hqB, hrB, hq1, hqr, hr1, hiq, hir, hind,
      hcharts, hnew, hkq, ε', hε'0, hε'ε, hε'gap, hr₀q, hrmq, hfreeq, hface, hloop₁⟩ :=
    exists_birth_pair_in_flow_box h5 hf D hcrit B (by linarith) hρ ⟨hρa, hρb⟩ hε (by linarith)
  set lo : Fin n → ℝ := fun j => if j = B.i₀ then (c₃ - c₂) / 2 / 8 else -(3 * ρ / 4) with hlo
  set hi : Fin n → ℝ := fun j => if j = B.i₀ then 7 * ((c₃ - c₂) / 2) / 8 else 3 * ρ / 4
    with hhi
  have hCbox : Icc lo hi ⊆ boxSet B.i₀ ρ ((c₃ - c₂) / 2) := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨fun j hj => ?_, ?_, ?_⟩
    · have h1 := hy1 j
      have h2 := hy2 j
      simp only [hlo, hhi, hj, ↓reduceIte] at h1 h2
      rw [abs_lt]; constructor <;> linarith
    · have h1 := hy1 B.i₀
      simp only [hlo, ↓reduceIte] at h1
      linarith
    · have h2 := hy2 B.i₀
      simp only [hhi, ↓reduceIte] at h2
      linarith
  have hmidC : midBox B.i₀ ρ ((c₃ - c₂) / 2) ⊆ Icc lo hi := by
    intro y hy
    obtain ⟨hy1, hy2, hy3⟩ := hy
    refine ⟨fun j => ?_, fun j => ?_⟩
    · by_cases hj : j = B.i₀
      · subst hj; simp only [hlo, ↓reduceIte]; exact hy2.le
      · simp only [hlo, hj, ↓reduceIte]; exact (neg_le_of_abs_le (hy1 j hj).le)
    · by_cases hj : j = B.i₀
      · subst hj; simp only [hhi, ↓reduceIte]; exact hy3.le
      · simp only [hhi, hj, ↓reduceIte]; exact (le_of_abs_le (hy1 j hj).le)
  have hmidK : B.ψ '' midBox B.i₀ ρ ((c₃ - c₂) / 2) ⊆ B.ψ '' Icc lo hi := image_mono hmidC
  have hKf : B.ψ '' Icc lo hi ⊆ f ⁻¹' Ioo (c₂ + (c₃ - c₂) / 4) (c₂ + (c₃ - c₂) / 4 + (c₃ - c₂) / 2) := by
    rintro x ⟨y, hy, rfl⟩
    have hlev := B.level y (hCbox hy)
    have h1 := hy.1 B.i₀
    have h2 := hy.2 B.i₀
    simp only [hlo, hhi, ↓reduceIte] at h1 h2
    simp only [mem_preimage, mem_Ioo, hlev]
    constructor <;> linarith
  refine ⟨f₁, q, r, D₁, B.ψ '' Icc lo hi, ?_, ?_, ?_, ?_, ?_, hMS, hcrit₁, hmidK hqB, hmidK hrB,
    by linarith, hqr, by linarith, hiq, hir, hind, hcharts, ?_, hkq, ε', hε'0, hε'ε, hε'gap,
    hr₀q, hrmq, hfreeq, ?_, ?_⟩
  · exact isCompact_Icc.image_of_continuousOn
      (B.smooth.continuousOn.mono (hCbox.trans B.box_subset))
  · intro x hx
    have h := hKf hx
    simp only [mem_preimage, mem_Ioo] at h ⊢
    constructor <;> linarith [h.1, h.2]
  · intro x hx
    have h := hmod.mapsTo (hKf hx)
    simp only [mem_preimage, mem_Ioo] at h ⊢
    constructor <;> linarith [h.1, h.2]
  · intro x hx
    exact hoff x fun hmem => hx (hmidK hmem)
  · refine ⟨fun x hx => hmod.eqOn fun hmem => hx ?_, fun x hx => ?_⟩
    · simp only [mem_preimage, mem_Ioo] at hmem ⊢
      constructor <;> linarith [hmem.1, hmem.2]
    · by_cases hmem : x ∈ f ⁻¹' Ioo (c₂ + (c₃ - c₂) / 4) (c₂ + (c₃ - c₂) / 4 + (c₃ - c₂) / 2)
      · have h := hmod.mapsTo hmem
        simp only [mem_Ioo] at h ⊢
        constructor <;> linarith [h.1, h.2]
      · rw [hmod.eqOn hmem]; exact hx
  · intro x hx hxqr
    obtain ⟨h1, h2⟩ := hnew x hx hxqr
    exact ⟨h1.trans hmidK, h2⟩
  · have hβlev : ∀ θ, f (leftLoop D₁ q (Finset.mem_insert_self q _) hkq ε'
        (c₂ + (c₃ - c₂) / 4) θ) = c₂ + (c₃ - c₂) / 4 := by
      intro θ
      obtain ⟨y, hy, hyeq⟩ := hface θ
      have hyb : y ∈ boxSet B.i₀ ρ ((c₃ - c₂) / 2) :=
        ⟨hy.1, by rw [hy.2]; linarith, by rw [hy.2]; linarith⟩
      rw [← hyeq, B.level y hyb, hy.2, add_zero]
    exact ⟨hloop₁.1, hloop₁.2.1, hloop₁.2.2.1, hloop₁.2.2.2.1, hβlev⟩
  · have hβc : Continuous (leftLoop D₁ q (Finset.mem_insert_self q _) hkq ε'
        (c₂ + (c₃ - c₂) / 4)) := hloop₁.2.1.continuous
    have h9 := isLevelHomotopy_face hfs D B (by linarith) hρ (c₀ := c₂) ha2.le (by linarith)
      (by linarith) (fun y hy x hx => hnoClosed y ⟨hy.1, by linarith [hy.2]⟩ x hx) hβc
      hloop₁.1 hface
    have e : c₂ + (c₃ - c₂) / 4 - c₂ = (c₃ - c₂) / 4 := by ring
    rw [e, hflowx₀] at h9
    exact hH.trans h9

theorem exists_two_critical_points_along_loop [SigmaCompactSpace M] [DecidableEq M] (h5 : 5 ≤ n)
    (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) {c₂ c₃ : ℝ}
    (hc : a < c₂ ∧ c₂ < c₃ ∧ c₃ < b)
    (hband : ∀ y, f y ∈ Icc c₂ c₃ → ∀ p (hp : p ∈ crit),
      y ∉ closure ((D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'))
    {γ : ℝ → M} (hγ : isLevelLoop I f c₂ γ) {Hm : ℝ → ℝ → M}
    (hH : isLevelHomotopy f c₂ Hm γ (fun _ => γ 0)) {ε : ℝ} (hε : 0 < ε)
    (hεc : 64 * ε < c₃ - c₂) :
    ∃ (f₁ : M → ℝ) (q r : M) (D₁ : GradientLikeStrip I f₁ a b (insert q (insert r crit)))
      (K : Set M), IsCompact K ∧ K ⊆ f ⁻¹' Ioo c₂ c₃ ∧
      (∀ x, x ∉ K → f₁ x = f x ∧ D₁.V x = D.V x) ∧
      ModifiedWithin f c₂ c₃ f₁ ∧ MorseStrip I f₁ a b ∧
      (∀ x, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f₁ x ↔ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x ∨ x = q ∨ x = r) ∧
      q ∈ K ∧ r ∈ K ∧ c₂ + (c₃ - c₂) / 8 < f₁ q ∧ f₁ q < f₁ r ∧
      f₁ r < c₃ - (c₃ - c₂) / 8 ∧
      morseIndex I f₁ q = 2 ∧ morseIndex I f₁ r = 3 ∧
      (∀ x, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x → morseIndex I f₁ x = morseIndex I f x) ∧
      (∀ x (hx : x ∈ crit),
        (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).χ =
            (D.chart x hx).χ ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).k =
            (D.chart x hx).k ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).R =
            (D.chart x hx).R ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).R' =
            (D.chart x hx).R' ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).r₀ =
            (D.chart x hx).r₀ ∧
          D₁.rm x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) = D.rm x hx) ∧
      (∀ x (hx : x ∈ insert q (insert r crit)), x = q ∨ x = r →
        (D₁.chart x hx).χ '' Metric.ball 0 (D₁.chart x hx).R' ⊆ K ∧
        ∀ y ∈ (D₁.chart x hx).χ '' Metric.ball 0 (D₁.chart x hx).R', |f₁ y - f₁ x| < ε) ∧
      ∃ (hkq : (D₁.chart q (Finset.mem_insert_self q _)).k = 2) (ε' : ℝ), 0 < ε' ∧ ε' ≤ ε ∧
        2 * ε' < f₁ r - f₁ q ∧
        (D₁.chart q (Finset.mem_insert_self q _)).r₀ ^ 2 < 2 * ε' ∧
        8 * ε' < D₁.rm q (Finset.mem_insert_self q _) ^ 2 ∧
        leftLoop D₁ q (Finset.mem_insert_self q _) hkq ε' c₂ = γ ∧
        ∀ y ∈ (D₁.chart q (Finset.mem_insert_self q _)).leftModelSphere ε',
          ∀ s ∈ Icc 0 (f₁ q - ε' - c₂), ∀ x (hx : x ∈ insert q (insert r crit)),
            D₁.flow s ((D₁.chart q (Finset.mem_insert_self q _)).χ y) ∉
              D₁.closedSmallBall x hx := by
  obtain ⟨f₁, q, r, D₁, K, hKc, hKf, hKf₁, hoff, hmod, hms, hcritiff, hqK, hrK, hfq, hqr, hfr,
    hiq, hir, hidx, hch, hnew, hkq, ε', hε', hε'ε, hgap, hr₀q, hrmq, hfree, hβ, Hβ, hHβ⟩ :=
    exists_birth_pair_above_loop h5 hf D hcrit hc hband hγ hH hε hεc
  set c' := c₂ + (c₃ - c₂) / 4 with hc'def
  set β := leftLoop D₁ q (Finset.mem_insert_self q _) hkq ε' c' with hβdef
  have hq₁ : q ∈ insert q (insert r crit) := Finset.mem_insert_self q _
  have hc₂c' : c₂ < c' := by rw [hc'def]; linarith [hc.2.1]
  have hc'c₃ : c' < c₃ := by rw [hc'def]; linarith [hc.2.1]
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := hf.smooth
  have hf₁s : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₁ := hms.smooth
  have hnotK : ∀ w, f w ≤ c' → w ∉ K := fun w hw hwK => by
    have := (hKf hwK).1
    linarith
  have hnotK₁ : ∀ w, f₁ w ≤ c' → w ∉ K := fun w hw hwK => by
    have := (hKf₁ hwK).1
    linarith
  have hnoball : ∀ w, f₁ w ∈ Icc c₂ c' → ∀ x (hx : x ∈ insert q (insert r crit)),
      w ∉ (D₁.chart x hx).χ '' Metric.ball 0 (D₁.chart x hx).R' := by
    intro w hw x hx hwx
    have hwK : w ∉ K := hnotK₁ w hw.2
    have hfw : f w = f₁ w := ((hoff w hwK).1).symm
    rcases Finset.mem_insert.1 hx with hxq | hx'
    · exact hwK ((hnew x hx (Or.inl hxq)).1 hwx)
    rcases Finset.mem_insert.1 hx' with hxr | hxc
    · exact hwK ((hnew x hx (Or.inr hxr)).1 hwx)
    · obtain ⟨h1, -, -, h4, -, -⟩ := hch x hxc
      rw [h1, h4] at hwx
      exact hband w ⟨by rw [hfw]; exact hw.1, by rw [hfw]; linarith [hw.2]⟩ x hxc
        (subset_closure hwx)
  have hband10 : ∀ y, f y ∈ Icc c₂ c' → ∀ p (hp : p ∈ crit), y ∉ D.closedSmallBall p hp := by
    intro y hy p hp hyp
    exact hband y ⟨hy.1, hy.2.trans hc'c₃.le⟩ p hp
      (subset_closure (D.closedSmallBall_subset_image_ball p hp hyp))
  have hc'sub : c' - c₂ = (c₃ - c₂) / 4 := by rw [hc'def]; ring
  have hH' : isLevelHomotopy f c₂ Hβ γ (fun θ => D.flow (c' - c₂) (β θ)) := by
    rw [hc'sub]; exact hHβ
  obtain ⟨A, hA⟩ := exists_level_annulus h5 hf D hc₂c' ⟨hc.1, by linarith [hc.2.2]⟩ hband10 hγ
    hβ hH'
  have hlow : ∀ (x : M) (T : ℝ), f x ≤ c' → f (D.flow T x) ≤ c' →
      ∀ u ∈ uIcc 0 T, D₁.V (D.flow u x) = D.V (D.flow u x) := by
    intro x T hx hT u hu
    have hmem := GradientLikeStrip.f_flow_mem_uIcc_of_mem_uIcc (D := D) hfs x hu
    have hle : f (D.flow u x) ≤ c' := by
      rw [mem_uIcc] at hmem
      rcases hmem with h | h
      · linarith [h.2]
      · linarith [h.2]
    exact (hoff _ (hnotK _ hle)).2
  obtain ⟨hAsm, hAper, hAlev, hAinj, hAimm, η, hη, hA0, hA1⟩ := hA
  have hAlev' : ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1, f (A θ s) ≤ c' := by
    intro θ s hs
    rw [hAlev θ s hs]
    nlinarith [hs.2, hc₂c']
  have hA₁ : isLevelAnnulus D₁ c₂ c' A γ β := by
    refine ⟨hAsm, hAper, ?_, hAinj, hAimm, min η 1, lt_min hη one_pos, ?_, ?_⟩
    · intro θ s hs
      rw [(hoff _ (hnotK _ (hAlev' θ s hs))).1]
      exact hAlev θ s hs
    · intro θ s hs
      have hs' : s ∈ Icc 0 η := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
      have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
      rw [hA0 θ s hs']
      symm
      refine flow_eq_of_agree_along D D₁ ?_
      refine hlow (γ θ) _ (by rw [hγ.2.2.2.2 θ]; exact hc₂c'.le) ?_
      rw [← hA0 θ s hs']
      exact hAlev' θ s hs1
    · intro θ s hs
      have hmin : 1 - η ≤ 1 - min η 1 := by linarith [min_le_left η 1]
      have hs' : s ∈ Icc (1 - η) 1 := ⟨hmin.trans hs.1, hs.2⟩
      have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1, min_le_right η 1], hs.2⟩
      rw [hA1 θ s hs']
      symm
      refine flow_eq_of_agree_along D D₁ ?_
      refine hlow (β θ) _ (by rw [hβ.2.2.2.2 θ]) ?_
      rw [← hA1 θ s hs']
      exact hAlev' θ s hs1
  obtain ⟨D₂, hD₂ch, hD₂rm, ⟨K₂, hK₂c, hK₂f₁, hK₂off⟩, hD₂flow⟩ :=
    exists_gradientLike_flow_eq_of_level_annulus hms D₁ hc₂c' ⟨hc.1, by linarith [hc.2.2]⟩ hnoball hA₁
  have hfβ : ∀ t, f₁ (β t) = c' := by
    intro t
    have h := hβ.2.2.2.2 t
    rw [(hoff _ (hnotK _ h.le)).1]
    exact h
  have hfγ : ∀ t, f₁ (γ t) = c₂ := by
    intro t
    have h := hγ.2.2.2.2 t
    rw [(hoff _ (hnotK _ (by rw [h]; exact hc₂c'.le))).1]
    exact h
  have hRq : 2 * ε' ≤ (D₁.chart q hq₁).R ^ 2 := by
    have h1 := D₁.rm_pos q hq₁
    have h2 := (D₁.hrm q hq₁).2
    nlinarith
  have hw : ∀ t, (fun i => circ2 t (Fin.cast hkq i)) ≠ 0 := by
    intro t h
    have h0 := congrFun h (Fin.cast hkq.symm 0)
    have h1 := congrFun h (Fin.cast hkq.symm 1)
    simp only [Fin.cast_cast, Fin.cast_eq_self, Pi.zero_apply, circ2] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    rw [h0, h1] at this
    norm_num at this
  have hmemS : ∀ t, (D₁.chart q hq₁).sphereParam ε' (fun i => circ2 t (Fin.cast hkq i)) ∈
      (D₁.chart q hq₁).leftModelSphere ε' := fun t =>
    (D₁.chart q hq₁).sphereParam_mem_leftModelSphere hε'.le (hw t)
  have hptK : ∀ t, leftPt D₁ q hq₁ hkq ε' t ∈ K := by
    intro t
    exact (hnew q hq₁ (Or.inl rfl)).1 ⟨_, (D₁.chart q hq₁).mem_ball_of_le
      ((D₁.chart q hq₁).morseNorm_le_R_of_mem_leftModelSphere hRq (hmemS t)), rfl⟩
  have hT : 0 ≤ f₁ q - ε' - c' := by
    by_contra hneg'
    have hneg := not_le.1 hneg'
    have h1 := (hKf₁ (hptK 0)).1
    have h2 := GradientLikeStrip.f_flow_antitone (D := D₁) hf₁s (leftPt D₁ q hq₁ hkq ε' 0)
      hneg.le
    simp only [GradientLikeStrip.flow_zero] at h2
    have h3 : f₁ (D₁.flow (f₁ q - ε' - c') (leftPt D₁ q hq₁ hkq ε' 0)) = c' := hfβ 0
    linarith
  have hup : ∀ t, ∀ u ∈ uIcc 0 (f₁ q - ε' - c'),
      D₂.V (D₁.flow u (leftPt D₁ q hq₁ hkq ε' t)) = D₁.V (D₁.flow u (leftPt D₁ q hq₁ hkq ε' t)) := by
    intro t u hu
    rw [uIcc_of_le hT] at hu
    apply hK₂off
    intro hmem
    have h1 := (hK₂f₁ hmem).2
    have h2 := GradientLikeStrip.f_flow_antitone (D := D₁) hf₁s (leftPt D₁ q hq₁ hkq ε' t) hu.2
    have h3 : f₁ (D₁.flow (f₁ q - ε' - c') (leftPt D₁ q hq₁ hkq ε' t)) = c' := hfβ t
    simp only at h2
    linarith
  have hflowT : ∀ t, D₂.flow (f₁ q - ε' - c') (leftPt D₁ q hq₁ hkq ε' t) =
      D₁.flow (f₁ q - ε' - c') (leftPt D₁ q hq₁ hkq ε' t) := fun t =>
    flow_eq_of_agree_along D₁ D₂ (hup t)
  have hkq₂ : (D₂.chart q hq₁).k = 2 := (hD₂ch q hq₁).2.1.trans hkq
  have hS5 := leftLoop_congr D₁ D₂ hq₁ hq₁ hkq hkq₂ (hD₂ch q hq₁).1 rfl (ε := ε') (c := c')
    hflowT
  have hcsb : ∀ x (hx : x ∈ insert q (insert r crit)),
      D₂.closedSmallBall x hx = D₁.closedSmallBall x hx := by
    intro x hx
    simp only [GradientLikeStrip.closedSmallBall]
    rw [(hD₂ch x hx).1, (hD₂ch x hx).2.2.2.2]
  refine ⟨f₁, q, r, D₂, K ∪ K₂, hKc.union hK₂c, ?_, ?_, hmod, hms, hcritiff,
    Or.inl hqK, Or.inl hrK, hfq, hqr, hfr, hiq, hir, hidx, ?_, ?_, hkq₂, ε', hε', hε'ε, hgap,
    ?_, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact ⟨(hKf hx).1.trans' (by linarith [hc.2.1]), (hKf hx).2⟩
    · have h := hK₂f₁ hx
      have hxK : x ∉ K := hnotK₁ x h.2.le
      rw [mem_preimage, ← (hoff x hxK).1]
      exact ⟨h.1, h.2.trans hc'c₃⟩
  · intro x hx
    have hxK : x ∉ K := fun h => hx (Or.inl h)
    have hxK₂ : x ∉ K₂ := fun h => hx (Or.inr h)
    exact ⟨(hoff x hxK).1, (hK₂off x hxK₂).trans (hoff x hxK).2⟩
  · intro x hx
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hch x hx
    obtain ⟨g1, g2, g3, g4, g5⟩ := hD₂ch x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
    exact ⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5,
      (hD₂rm x _).trans h6⟩
  · intro x hx hxqr
    rw [(hD₂ch x hx).1, (hD₂ch x hx).2.2.2.1]
    exact ⟨(hnew x hx hxqr).1.trans subset_union_left, (hnew x hx hxqr).2⟩
  · rw [(hD₂ch q hq₁).2.2.2.2]; exact hr₀q
  · rw [hD₂rm q hq₁]; exact hrmq
  · funext t
    change D₂.flow (f₁ q - ε' - c₂) (leftPt D₂ q hq₁ hkq₂ ε' t) = γ t
    rw [hS5.1, show f₁ q - ε' - c₂ = (f₁ q - ε' - c') + (c' - c₂) by ring,
      GradientLikeStrip.flow_add, hflowT t]
    exact hD₂flow t
  · intro y hy s hs x hx
    obtain ⟨t, rfl⟩ := exists_angle_of_mem_leftModelSphere D₂ hq₁ hkq₂ hε' hy
    have hpt : (D₂.chart q hq₁).χ ((D₂.chart q hq₁).sphereParam ε'
        (fun i => circ2 t (Fin.cast hkq₂ i))) = leftPt D₁ q hq₁ hkq ε' t :=
      congrFun hS5.1 t
    rw [hpt, hcsb x hx]
    rcases le_or_gt s (f₁ q - ε' - c') with hsT | hsT
    · rw [flow_eq_of_agree_along D₁ D₂ (T := s) (fun u hu => hup t u (by
        rw [uIcc_of_le hs.1] at hu
        rw [uIcc_of_le hT]
        exact ⟨hu.1, hu.2.trans hsT⟩))]
      exact hfree _ (hmemS t) s ⟨hs.1, hsT⟩ x hx
    · rw [show s = (f₁ q - ε' - c') + (s - (f₁ q - ε' - c')) by ring,
        GradientLikeStrip.flow_add, hflowT t]
      intro hmem
      have hu : s - (f₁ q - ε' - c') ∈ uIcc 0 (c' - c₂) := by
        rw [uIcc_of_le (by linarith)]
        constructor
        · linarith
        · linarith [hs.2]
      have hl := GradientLikeStrip.f_flow_mem_uIcc_of_mem_uIcc (D := D₂) hf₁s (β t) hu
      rw [hD₂flow t, hfγ t, hfβ t, uIcc_of_ge hc₂c'.le] at hl
      exact hnoball _ hl x hx (D₁.closedSmallBall_subset_image_ball x hx hmem)
end

end DifferentialGeometry.Topology.Morse
