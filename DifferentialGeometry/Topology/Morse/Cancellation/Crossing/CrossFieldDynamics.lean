import DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldDefs
import DifferentialGeometry.Topology.Morse.Cancellation.Setup.CancelTransverse
import DifferentialGeometry.Topology.Compactness.ExtremumNeighborhood
import DifferentialGeometry.Topology.Compactness.Separation
import DifferentialGeometry.Analysis.ODE.Flow.Lyapunov
import DifferentialGeometry.Analysis.ODE.Flow.NoReturn
import DifferentialGeometry.Analysis.ODE.Flow.HittingTime
import DifferentialGeometry.Analysis.ODE.Uniqueness
import DifferentialGeometry.Analysis.InnerProductSpace.QuadraticForm
import DifferentialGeometry.Geometry.VectorField.Bump
import DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelFlow

set_option autoImplicit false

open Set Filter

namespace DifferentialGeometry.Topology

open scoped _root_.Manifold ContDiff _root_.Topology RealInnerProductSpace
open DifferentialGeometry
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart
  recombine)

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

namespace CrossField

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  {f : M → ℝ} {a' b' : ℝ} {p q : M}

section Generic

variable {a b : ℝ} {crit : Finset M}

omit [I.Boundaryless] [T2Space M] in
theorem continuousOn_dfV {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)))
    {L : M → ℝ} {W : Set M} (hW : IsOpen W) (hL : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ L W) :
    ContinuousOn (dfV I L V) W := by
  have hcont : ContinuousOn (tangentMapWithin I 𝓘(ℝ, ℝ) L W)
      (Bundle.TotalSpace.proj ⁻¹' W) :=
    hL.continuousOn_tangentMapWithin (by simp) hW.uniqueMDiffOn
  have hσ : ContinuousOn (fun x => (⟨x, V x⟩ : TangentBundle I M)) W :=
    hV.continuous.continuousOn
  have h1 : ContinuousOn (fun x => ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ))
      (tangentMapWithin I 𝓘(ℝ, ℝ) L W (⟨x, V x⟩ : TangentBundle I M))).2) W :=
    continuous_snd.comp_continuousOn
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp_continuousOn
        (hcont.comp hσ (fun x hx => hx)))
  refine h1.congr fun x hx => ?_
  change dfV I L V x = mfderivWithin I 𝓘(ℝ, ℝ) L W x (V x)
  rw [mfderivWithin_of_isOpen hW hx]
  rfl

theorem isOpen_mfderiv_ne_zero {L : M → ℝ} {W : Set M} (hW : IsOpen W)
    (hL : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ L W) :
    IsOpen {x | x ∈ W ∧ mfderiv I 𝓘(ℝ, ℝ) L x ≠ 0} := by
  have _hB : I.Boundaryless := inferInstance
  have _hT : T2Space M := inferInstance
  rw [isOpen_iff_forall_mem_open]
  rintro x₀ ⟨hx₀W, hx₀⟩
  obtain ⟨v', hv'⟩ : ∃ v' : TangentSpace I x₀, mfderiv I 𝓘(ℝ, ℝ) L x₀ v' ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx₀ (ContinuousLinearMap.ext fun v => by simpa using hcon v)
  set e := trivializationAt (Fin n → ℝ) (TangentSpace I : M → Type _) x₀ with he
  have hx₀e : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x₀
  set w : Fin n → ℝ := (e (⟨x₀, v'⟩ : TangentBundle I M)).2 with hw
  have hσ : ContinuousOn (fun x : M => (⟨x, e.symm x w⟩ : TangentBundle I M)) e.baseSet :=
    e.continuousOn_symm.comp
      ((continuous_id.prodMk (continuous_const (y := w))).continuousOn)
      (fun x hx => ⟨hx, mem_univ _⟩)
  have hcont : ContinuousOn (tangentMapWithin I 𝓘(ℝ, ℝ) L W)
      (Bundle.TotalSpace.proj ⁻¹' W) :=
    hL.continuousOn_tangentMapWithin (by simp) hW.uniqueMDiffOn
  set g : M → ℝ := fun x => ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ))
      (tangentMapWithin I 𝓘(ℝ, ℝ) L W (⟨x, e.symm x w⟩ : TangentBundle I M))).2 with hg
  have hgc : ContinuousOn g (W ∩ e.baseSet) :=
    continuous_snd.comp_continuousOn
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp_continuousOn
        (hcont.comp (hσ.mono inter_subset_right) (fun x hx => hx.1)))
  have hgx : ∀ x ∈ W, g x = mfderiv I 𝓘(ℝ, ℝ) L x (e.symm x w) := by
    intro x hx
    change mfderivWithin I 𝓘(ℝ, ℝ) L W x (e.symm x w) = _
    rw [mfderivWithin_of_isOpen hW hx]
  refine ⟨(W ∩ e.baseSet) ∩ g ⁻¹' {0}ᶜ, ?_, ?_, ?_⟩
  · rintro x ⟨⟨hxW, _⟩, hgx0⟩
    refine ⟨hxW, fun h0 => hgx0 ?_⟩
    rw [mem_singleton_iff, hgx x hxW, h0]
    rfl
  · exact hgc.isOpen_inter_preimage (hW.inter e.open_baseSet) isOpen_compl_singleton
  · refine ⟨⟨hx₀W, hx₀e⟩, ?_⟩
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
    rw [hgx x₀ hx₀W, hw, e.symm_apply_apply_mk hx₀e]
    exact hv'

theorem eq_flow_of_avoid (D : GradientLikeStrip I f a b crit) {V' : (x : M) → TangentSpace I x}
    {K : Set M} (hK : IsClosed K) (hagree : ∀ x ∉ K, V' x = D.V x) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ V') {s T : ℝ} (hsT : s ≤ T) (havoid : ∀ t ∈ Ico s T, γ t ∉ K) :
    ∀ t ∈ Icc s T, γ t = D.flow (t - s) (γ s) := by
  have hsT' : s ≤ T := hsT
  have hU : IsOpen Kᶜ := hK.isOpen_compl
  have hV : ∀ x ∈ Kᶜ, V' x = D.V x := fun x hx => hagree x hx
  have hγ₁ : IsMIntegralCurve (fun u => γ (u + s)) V' := hγ.comp_add s
  have hγ₂ : IsMIntegralCurve (fun u => D.flow u (γ s)) D.V := D.isMIntegralCurve_flow (γ s)
  have h0 : γ (0 + s) = D.flow 0 (γ s) := by simp
  have hmem : ∀ u ∈ Ico 0 (T - s), γ (u + s) ∈ Kᶜ := by
    intro u hu
    exact havoid (u + s) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h := DifferentialGeometry.Analysis.ODE.integralCurve_eq_on_Icc_of_agree_on_open_of_contMDiff_right
    (I := I) D.smooth_one hU hV hγ₁ hγ₂ h0 hmem
  intro t ht
  have hts := h (t - s) ⟨sub_nonneg.2 ht.1, sub_le_sub_right ht.2 s⟩
  rw [sub_add_cancel] at hts
  exact hts.symm

omit [I.Boundaryless] [T2Space M] in
theorem exists_exit_of_lyapunov {V' : (x : M) → TangentSpace I x}
    (hV' : ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => (⟨x, V' x⟩ : TangentBundle I M)))
    {U : Set M} (hU : IsCompact U) {L : M → ℝ} (hL : ContMDiff I 𝓘(ℝ, ℝ) ∞ L)
    (hLpos : ∀ x ∈ U, 0 < dfV I L V' x) {γ : ℝ → M} (hγ : IsMIntegralCurve γ V') (t₀ : ℝ) :
    ∃ t, t₀ < t ∧ γ t ∉ U := by
  rcases U.eq_empty_or_nonempty with hUe | hUne
  · exact ⟨t₀ + 1, by linarith, by rw [hUe]; exact notMem_empty _⟩
  · have hcont : ContinuousOn (dfV I L V') U :=
      (continuousOn_dfV hV' isOpen_univ hL.contMDiffOn).mono (subset_univ U)
    obtain ⟨xm, hxm, hmin⟩ := hU.exists_isMinOn hUne hcont
    set m : ℝ := dfV I L V' xm with hm
    have hm0 : 0 < m := hLpos xm hxm
    refine DifferentialGeometry.Analysis.ODE.exists_exit_of_deriv_ge_on_compact hU
      hL.continuous.continuousOn (d := fun t => dfV I L V' (γ t)) (t₀ := t₀) (m := m)
      hm0 ?_ ?_
    · intro t ht hmem
      exact hasDerivAt_comp_integralCurve hγ (hL.mdifferentiableAt (by simp))
    · intro t ht hmem
      exact hmin hmem

omit [I.Boundaryless] [T2Space M] in
theorem exists_unit_collar (D : GradientLikeStrip I f a b crit) (hf : MorseStrip I f a b)
    {U : Set M} (hU : IsCompact U) (hUs : U ⊆ f ⁻¹' Ioo a b) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ 2 * η₀ < b - a ∧
      ∀ x, f x ∈ Icc a (a + η₀) ∪ Icc (b - η₀) b → dfV I f D.V x = -1 ∧ x ∉ U := by
  have hab : a < b := hf.lt
  set C : Set M := U ∪ D.closedSmallBalls with hC
  have hCc : IsCompact C :=
    hU.union (isCompact_iUnion fun q => D.isCompact_closedSmallBall q.1 q.2)
  have hCs : C ⊆ f ⁻¹' Ioo a b := by
    refine union_subset hUs (iUnion_subset fun q => ?_)
    exact (D.closedSmallBall_subset_image_ball q.1 q.2).trans (D.inStrip q.1 q.2)
  obtain ⟨η₀, hη₀, hη₀ab, hcoll⟩ :=
    DifferentialGeometry.Topology.exists_collar_of_isCompact_subset_Ioo hCc hf.smooth.continuous
      hab hCs
  refine ⟨η₀, hη₀, hη₀ab, fun x hx => ?_⟩
  have hxC : x ∉ C := by
    intro hxC
    have h1 := hcoll hxC
    rcases hx with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> linarith [h1.1, h1.2]
  have hxab : f x ∈ Icc a b := by
    rcases hx with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> constructor <;> linarith
  refine ⟨?_, fun hxU => hxC (Or.inl hxU)⟩
  have hxB : x ∉ D.closedSmallBalls := fun h => hxC (Or.inr h)
  exact D.unit x hxab fun p hp hmem =>
    (D.notMem_closedSmallBalls_iff.1 hxB) p hp (D.smallBall_subset_closedSmallBall p hp hmem)

def noReturn (D : GradientLikeStrip I f a b crit) (U U' : Set M) : Prop :=
  ∀ x ∈ U', ∀ s t : ℝ, 0 ≤ s → s ≤ t → D.flow s x ∉ U → D.flow t x ∉ U'

theorem exists_noReturn (D : GradientLikeStrip I f a b crit) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hcomp : IsCompact (f ⁻¹' Icc a b)) {Γ : Set M} (hΓ : IsCompact Γ)
    (hinv : ∀ t : ℝ, ∀ x ∈ Γ, D.flow t x ∈ Γ)
    (hdich : ∀ x, f x ∈ Icc a b → x ∉ Γ → x ∈ D.bottom ∨ ∃ t ≤ 0, b < f (D.flow t x))
    {U : Set M} (hU : IsOpen U) (hΓU : Γ ⊆ U) (hUs : U ⊆ f ⁻¹' Icc a b) :
    ∃ U' : Set M, IsOpen U' ∧ Γ ⊆ U' ∧ U' ⊆ U ∧ noReturn D U U' := by
  let φ : Flow ℝ M :=
    { toFun := D.flow
      cont' := D.continuous_flow_joint
      map_add' := fun t₁ t₂ x => by rw [add_comm, D.flow_add]
      map_zero' := D.flow_zero }
  have hmono : ∀ t, 0 ≤ t → ∀ x, f (D.flow t x) ≤ f x := fun t ht x =>
    GradientLikeStrip.f_flow_le hf x ht
  have hbottom : ∀ x ∈ D.bottom, ∃ T : ℝ, 0 ≤ T ∧ f (D.flow T x) < a := fun x hx => hx
  have hdich' : ∀ x, f x ∈ Icc a b → x ∉ U → x ∈ D.bottom ∨ ∃ t ≤ 0, b < f (D.flow t x) := by
    intro x hxab hxU
    exact hdich x hxab fun hxΓ => hxU (hΓU hxΓ)
  obtain ⟨U', hU'o, hΓU', hU'U, hnr⟩ :=
    DifferentialGeometry.Analysis.ODE.exists_no_return_neighborhood φ hf.continuous hbottom hmono hΓ hinv
      hcomp hU hΓU hUs hdich'
  exact ⟨U', hU'o, hΓU', hU'U, by simpa [noReturn] using hnr⟩

theorem reaches_bottom_of_lyapunov (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    {ε : ℝ} (hε : 0 < ε)
    (hεr : ∀ r hr, (D.chart r hr).r₀ ^ 2 < 2 * ε ∧ 8 * ε < D.rm r hr ^ 2)
    {U U' K : Set M} (hU : IsCompact U) (hU'o : IsOpen U') (hU'U : U' ⊆ U)
    (hnr : noReturn D U U') (hK : IsCompact K) (hKU' : K ⊆ U') (hKs : K ⊆ f ⁻¹' Ioo a b)
    (hcritK : ∀ r ∈ crit, r ∈ interior K) {V' : (x : M) → TangentSpace I x}
    (hV' : ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => (⟨x, V' x⟩ : TangentBundle I M)))
    (hV'K : ∀ x ∉ K, V' x = D.V x) {L : M → ℝ} (hL : ContMDiff I 𝓘(ℝ, ℝ) ∞ L)
    (hLpos : ∀ x ∈ U, 0 < dfV I L V' x) :
    ∀ x, f x ∈ Icc a b → ∀ γ : ℝ → M, γ 0 = x → IsMIntegralCurve γ V' →
      ∃ t, 0 ≤ t ∧ f (γ t) ≤ a := by
  intro x hx γ hγ0 hγ
  have hKc : IsClosed K := hK.isClosed
  have hγc : Continuous γ := hγ.continuous
  obtain ⟨s', hs'0, hs'ab, hav⟩ : ∃ s', 0 ≤ s' ∧ f (γ s') ∈ Icc a b ∧ ∀ t, s' ≤ t → γ t ∉ K := by
    by_cases hmeet : ∃ t₀, 0 ≤ t₀ ∧ γ t₀ ∈ K
    · obtain ⟨t₀, ht₀0, ht₀K⟩ := hmeet
      obtain ⟨t₁, ht₀₁, ht₁U⟩ := exists_exit_of_lyapunov hV' hU hL hLpos hγ t₀
      have ht₁K : γ t₁ ∉ K := fun h => ht₁U (hU'U (hKU' h))
      set S : Set ℝ := Icc t₀ t₁ ∩ γ ⁻¹' K with hS
      have hSc : IsClosed S := isClosed_Icc.inter (hKc.preimage hγc)
      have hSne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht₀₁.le⟩, ht₀K⟩
      have hSbdd : BddAbove S := ⟨t₁, fun t ht => ht.1.2⟩
      set s₀ : ℝ := sSup S with hs₀
      have hs₀S : s₀ ∈ S := hSc.csSup_mem hSne hSbdd
      have hs₀t₁ : s₀ < t₁ := by
        rcases lt_or_eq_of_le hs₀S.1.2 with h | h
        · exact h
        · exact absurd (h ▸ hs₀S.2) ht₁K
      have hav1 : ∀ t, s₀ < t → t ≤ t₁ → γ t ∉ K := by
        intro t ht1 ht2 htK
        have : t ≤ s₀ := le_csSup hSbdd ⟨⟨by linarith [hs₀S.1.1], ht2⟩, htK⟩
        linarith
      set W : Set ℝ := γ ⁻¹' (U' ∩ f ⁻¹' Ioo a b) with hW
      have hWo : IsOpen W := (hU'o.inter (isOpen_Ioo.preimage hf.smooth.continuous)).preimage hγc
      have hs₀W : s₀ ∈ W := ⟨hKU' hs₀S.2, hKs hs₀S.2⟩
      have h1 : W ∈ 𝓝[>] s₀ := nhdsWithin_le_nhds (hWo.mem_nhds hs₀W)
      have h2 : Ioo s₀ t₁ ∈ 𝓝[>] s₀ := Ioo_mem_nhdsGT hs₀t₁
      obtain ⟨s', hs'W, hs'I⟩ := Filter.nonempty_of_mem (inter_mem h1 h2)
      refine ⟨s', by linarith [hs₀S.1.1, hs'I.1], ⟨hs'W.2.1.le, hs'W.2.2.le⟩, ?_⟩
      intro t₂ hs't₂ ht₂K
      have ht₁t₂ : t₁ < t₂ := by
        by_contra hle
        push Not at hle
        exact hav1 t₂ (by linarith [hs'I.1]) hle ht₂K
      set S2 : Set ℝ := Icc t₁ t₂ ∩ γ ⁻¹' K with hS2
      have hS2c : IsClosed S2 := isClosed_Icc.inter (hKc.preimage hγc)
      have hS2ne : S2.Nonempty := ⟨t₂, ⟨ht₁t₂.le, le_rfl⟩, ht₂K⟩
      have hS2bdd : BddBelow S2 := ⟨t₁, fun t ht => ht.1.1⟩
      set t₃ : ℝ := sInf S2 with ht₃
      have ht₃S : t₃ ∈ S2 := hS2c.csInf_mem hS2ne hS2bdd
      have hs't₃ : s' ≤ t₃ := by linarith [hs'I.2, ht₃S.1.1]
      have havoid : ∀ t ∈ Ico s' t₃, γ t ∉ K := by
        intro t ht htK
        rcases le_or_gt t t₁ with h | h
        · exact hav1 t (by linarith [hs'I.1, ht.1]) h htK
        · have : t₃ ≤ t := csInf_le hS2bdd ⟨⟨h.le, by linarith [ht.2, ht₃S.1.2]⟩, htK⟩
          linarith [ht.2]
      have heq := eq_flow_of_avoid D hKc hV'K hγ hs't₃ havoid
      have heq₁ := heq t₁ ⟨hs'I.2.le, ht₃S.1.1⟩
      have heq₃ := heq t₃ ⟨hs't₃, le_rfl⟩
      have := hnr (γ s') hs'W.1 (t₁ - s') (t₃ - s') (by linarith [hs'I.2])
        (by linarith [ht₃S.1.1]) (by rw [← heq₁]; exact ht₁U)
      rw [← heq₃] at this
      exact this (hKU' ht₃S.2)
    · push Not at hmeet
      exact ⟨0, le_rfl, by rw [hγ0]; exact hx, fun t ht => hmeet t ht⟩
  have hflow : ∀ τ, 0 ≤ τ → γ (s' + τ) = D.flow τ (γ s') := by
    intro τ hτ
    have := eq_flow_of_avoid D hKc hV'K hγ (s := s') (T := s' + τ) (by linarith)
      (fun t ht => hav t ht.1) (s' + τ) ⟨by linarith, le_rfl⟩
    rwa [add_sub_cancel_left] at this
  rcases D.trichotomy hf.smooth hε hεr hs'ab with hb | ⟨r, hr, hcap⟩
  · obtain ⟨τ, hτ, hτa⟩ := hb
    refine ⟨s' + τ, by linarith, ?_⟩
    rw [hflow τ hτ]
    exact hτa.le
  · exfalso
    set d := D.chart r hr with hd
    have h0src : (0 : Fin n → ℝ) ∈ d.χ.source := d.hball d.zero_mem_ball
    have hnhds : d.χ ⁻¹' interior K ∈ 𝓝 (0 : Fin n → ℝ) := by
      refine (d.χ.continuousAt h0src).preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
      rw [d.hχ0]
      exact hcritK r hr
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 hnhds
    obtain ⟨T, hT⟩ := GradientLikeStrip.captured_eventually_small hcap hρ
    obtain ⟨z, ⟨hz1, _⟩, hzT⟩ := hT (max T 0) (le_max_left _ _)
    have hzK : D.flow (max T 0) (γ s') ∈ K := by
      rw [← hzT]
      exact interior_subset (hρsub (mem_ball_of_morseNorm_lt hz1))
    rw [← hflow (max T 0) (le_max_right _ _)] at hzK
    exact hav _ (by linarith [le_max_right T 0]) hzK

theorem exists_crossingField_of_lyapunov [SigmaCompactSpace M] (hf : MorseStrip I f a b)
    (D : GradientLikeStrip I f a b crit) {ε : ℝ} (hε : 0 < ε)
    (hεr : ∀ r hr, (D.chart r hr).r₀ ^ 2 < 2 * ε ∧ 8 * ε < D.rm r hr ^ 2)
    {U U' : Set M} (hU : IsCompact U) (hUs : U ⊆ f ⁻¹' Ioo a b) (hU'o : IsOpen U')
    (hU'U : U' ⊆ U) (hcritU : ∀ r ∈ crit, r ∈ U) (hnr : noReturn D U U') {L : M → ℝ}
    (hL : ContMDiff I 𝓘(ℝ, ℝ) ∞ L)
    (hE : ∀ x ∈ U, dfV I L D.V x ≤ 0 → x ∈ U' ∧ mfderiv I 𝓘(ℝ, ℝ) L x ≠ 0) :
    ∃ V' : (x : M) → TangentSpace I x, isCrossingField I f a b V' := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : NormalSpace M := inferInstance
  have hgc : Continuous (dfV I L D.V) :=
    continuousOn_univ.1 (continuousOn_dfV D.smooth isOpen_univ hL.contMDiffOn)
  set E : Set M := U ∩ {x | dfV I L D.V x ≤ 0} with hEdef
  have hEc : IsCompact E := hU.inter_right (isClosed_le hgc continuous_const)
  set O : Set M := U' ∩ {x | x ∈ (univ : Set M) ∧ mfderiv I 𝓘(ℝ, ℝ) L x ≠ 0} with hOdef
  have hOo : IsOpen O := hU'o.inter (isOpen_mfderiv_ne_zero isOpen_univ hL.contMDiffOn)
  have hEO : E ⊆ O := by
    rintro x ⟨hxU, hxE⟩
    obtain ⟨h1, h2⟩ := hE x hxU hxE
    exact ⟨h1, mem_univ x, h2⟩
  obtain ⟨Ep, hEpc, hEEp, hEpO⟩ := exists_compact_between hEc hOo hEO
  have hEpU' : Ep ⊆ U' := fun x hx => (hEpO hx).1
  have hEps : Ep ⊆ f ⁻¹' Ioo a b := fun x hx => hUs (hU'U (hEpU' hx))
  have hEpU : Ep ⊆ U := fun x hx => hU'U (hEpU' hx)
  obtain ⟨W, hWs, hWc, hWK, hWb⟩ :=
    DifferentialGeometry.Topology.Morse.exists_unitSpeedVectorField_on_compact I L hL Ep hEpc
      (fun x hx => (hEpO hx).2.2)
  obtain ⟨V', hV's, hV'c, hV'K, hLpos⟩ :=
    DifferentialGeometry.Geometry.exists_vector_field_dfV_pos_of_compact (I := I)
      hL D.smooth D.compact hEc hEpc hEEp
      (fun x hxU hxle => ⟨hxU, hxle⟩) hWs (fun x => (hWb x).2)
      (fun x hxE => hWK x (interior_subset (hEEp hxE)))
  have hcritK : ∀ r ∈ crit, r ∈ interior Ep := by
    intro r hr
    refine hEEp ⟨hcritU r hr, ?_⟩
    change dfV I L D.V r ≤ 0
    simp [dfV, D.V_crit r hr]
  obtain ⟨η₀, hη₀, hη₀ab, hcoll⟩ := exists_unit_collar D hf hU hUs
  refine ⟨V', hV's, hV'c, η₀, hη₀, hη₀ab, ?_, ?_⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := hcoll x hx
    have hxK : x ∉ Ep := fun h => h2 (hEpU h)
    have : dfV I f V' x = dfV I f D.V x := by
      simp only [dfV, hV'K x hxK]
    rw [this, h1]
  · exact reaches_bottom_of_lyapunov hf D hε hεr hU hU'o hU'U hnr hEpc hEpU' hEps hcritK hV's
      hV'K hL hLpos

def isLyapunovOn (D : GradientLikeStrip I f a b crit) (Γ K : Set M) (L₀ A : M → ℝ) : Prop :=
  IsCompact K ∧ K ⊆ f ⁻¹' Ioo a b ∧
    (∃ W : Set M, IsOpen W ∧ K ⊆ W ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ L₀ W ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ A W) ∧
    (∀ x ∈ K, 0 ≤ dfV I L₀ D.V x) ∧
    (∀ x ∈ K, x ∉ Γ → 0 < dfV I L₀ D.V x ∨ (dfV I L₀ D.V x = 0 ∧ 0 < dfV I A D.V x)) ∧
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∀ x ∈ K,
      dfV I (fun y => L₀ y + μ * A y) D.V x ≤ 0 →
        mfderiv I 𝓘(ℝ, ℝ) (fun y => L₀ y + μ * A y) x ≠ 0

def isLyapunovNbhd (D : GradientLikeStrip I f a b crit) (Γ U : Set M) : Prop :=
  IsCompact U ∧ Γ ⊆ interior U ∧ U ⊆ f ⁻¹' Ioo a b ∧
    ∀ O : Set M, IsOpen O → Γ ⊆ O → ∃ L : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ L ∧
      ∀ x ∈ U, dfV I L D.V x ≤ 0 → x ∈ O ∧ mfderiv I 𝓘(ℝ, ℝ) L x ≠ 0

omit [I.Boundaryless] [T2Space M] in
theorem isLyapunovOn.union {D : GradientLikeStrip I f a b crit} {Γ K₁ K₂ : Set M}
    {L₀ A : M → ℝ} (h₁ : isLyapunovOn D Γ K₁ L₀ A) (h₂ : isLyapunovOn D Γ K₂ L₀ A) :
    isLyapunovOn D Γ (K₁ ∪ K₂) L₀ A := by
  obtain ⟨hc₁, hs₁, ⟨W₁, hW₁, hKW₁, hL₁, hA₁⟩, hpos₁, hoff₁, μ₁, hμ₁, hnc₁⟩ := h₁
  obtain ⟨hc₂, hs₂, ⟨W₂, hW₂, hKW₂, hL₂, hA₂⟩, hpos₂, hoff₂, μ₂, hμ₂, hnc₂⟩ := h₂
  have hsm : ∀ {g : M → ℝ}, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g W₁ → ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g W₂ →
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g (W₁ ∪ W₂) := fun {g} h₁ h₂ => by
    intro x hx
    rcases hx with hx | hx
    · exact (h₁.contMDiffAt (hW₁.mem_nhds hx)).contMDiffWithinAt
    · exact (h₂.contMDiffAt (hW₂.mem_nhds hx)).contMDiffWithinAt
  refine ⟨hc₁.union hc₂, union_subset hs₁ hs₂, ⟨W₁ ∪ W₂, hW₁.union hW₂,
    union_subset_union hKW₁ hKW₂, hsm hL₁ hL₂, hsm hA₁ hA₂⟩, ?_, ?_, min μ₁ μ₂,
    lt_min hμ₁ hμ₂, ?_⟩
  · rintro x (hx | hx)
    exacts [hpos₁ x hx, hpos₂ x hx]
  · rintro x (hx | hx)
    exacts [hoff₁ x hx, hoff₂ x hx]
  · rintro μ hμ hμle x (hx | hx)
    exacts [hnc₁ μ hμ (hμle.trans (min_le_left _ _)) x hx,
      hnc₂ μ hμ (hμle.trans (min_le_right _ _)) x hx]

theorem isLyapunovNbhd_of_isLyapunovOn [SigmaCompactSpace M] {D : GradientLikeStrip I f a b crit}
    {Γ K : Set M} {L₀ A : M → ℝ} (h : isLyapunovOn D Γ K L₀ A) (hΓ : Γ ⊆ interior K) :
    isLyapunovNbhd D Γ K := by
  obtain ⟨hKc, hKs, ⟨W, hWo, hKW, hL₀W, hAW⟩, hpos, hoff, μ₀, hμ₀, hnc⟩ := h
  refine ⟨hKc, hΓ, hKs, ?_⟩
  intro O hO hΓO
  exact DifferentialGeometry.Analysis.ODE.exists_lyapunov_separation (I := I) (D := D.V)
    D.smooth hKc hWo hKW hL₀W hAW hpos hoff ⟨μ₀, hμ₀, hnc⟩ hO hΓO

end Generic

section Backward

variable {a b : ℝ} {crit : Finset M}

theorem exists_backward_clusterPt (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    {x : M} (hx : f x ∈ Icc a b) (hxc : x ∉ crit) (hnt : ∀ t ≤ 0, f (D.flow t x) ≤ b) :
    ∃ r ∈ crit, f x < f r ∧ MapClusterPt r atTop (fun t => D.flow (-t) x) ∧
      ∀ t, 0 ≤ t → f (D.flow (-t) x) < f r := by
  let φ : Flow ℝ M :=
    { toFun := D.flow
      cont' := D.continuous_flow_joint
      map_add' := fun t₁ t₂ x => by rw [add_comm, D.flow_add]
      map_zero' := D.flow_zero }
  have hmono : ∀ t, 0 ≤ t → ∀ x, f (D.flow t x) ≤ f x := fun t ht x =>
    GradientLikeStrip.f_flow_le hf.smooth x ht
  have hneg : ∀ x ∈ f ⁻¹' Icc a b, x ∉ crit →
      ∃ r : ℝ, r < 0 ∧ HasDerivAt (fun s => f (D.flow s x)) r 0 := by
    intro x hxS hxc
    refine ⟨dfV I f D.V x, D.neg x hxS hxc, ?_⟩
    have hd := GradientLikeStrip.hasDerivAt_f_flow (D := D) hf.smooth x 0
    rwa [D.flow_zero] at hd
  have hCinv : ∀ t, MapsTo (D.flow t) crit crit := fun t x hx => by
    rw [D.flow_crit hx t]
    exact hx
  exact DifferentialGeometry.Analysis.ODE.exists_backward_clusterPt_of_lyapunov φ
    hf.smooth.continuous hmono hneg hCinv hf.compact hx hxc hnt

private theorem backward_model_scaling {k : ℕ} (hk : k ≤ n) {r₀ R t : ℝ}
    (hr₀ : 0 < r₀) (ht0 : t ≤ 0) {γ : ℝ → Fin n → ℝ}
    (hγ : ∀ s ∈ Icc t 0, HasDerivAt γ (ModelField.modelField k r₀ (γ s)) s)
    (hnorm : ∀ s ∈ Icc t 0, morseNorm n (γ s) ≤ R) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ l ≤ Real.exp ((R ^ 2 + r₀ ^ 2)⁻¹ * t) ∧
      γ t = recombine hk (l • negPart hk (γ 0)) (l⁻¹ • posPart hk (γ 0)) := by
  have hγ' : ∀ s ∈ uIcc 0 t, HasDerivAt γ (ModelField.modelField k r₀ (γ s)) s := by
    intro s hs
    rw [uIcc_of_ge ht0] at hs
    exact hγ s hs
  have hnorm' : ∀ s ∈ uIcc 0 t, morseNorm n (γ s) ≤ R := by
    intro s hs
    rw [uIcc_of_ge ht0] at hs
    exact hnorm s hs
  obtain ⟨l, hl0, -, hl1, hlexp, heq⟩ :=
    ModelField.model_flow_scaling hk hr₀ hγ' hnorm'
  exact ⟨l, hl0, hl1 ht0, hlexp ht0, heq⟩

theorem posPart_eq_zero_of_backward (D : GradientLikeStrip I f a b crit)
    (hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {r : M} (hr : r ∈ crit) {y : Fin n → ℝ}
    (hy : 2 * morseNorm n y ^ 2 < D.rm r hr ^ 2)
    (hlev : ∀ t, 0 ≤ t → f (D.flow (-t) ((D.chart r hr).χ y)) < f r) :
    posPart (D.chart r hr).hk y = 0 := by
  have _hf : Continuous f := hfs.continuous
  set d := D.chart r hr with hd
  set x := d.χ y with hx
  set R := D.rm r hr with hR
  set u₀ := negPart d.hk y with hu₀
  set v₀ := posPart d.hk y with hv₀
  set O : Set M := d.χ '' {z | morseNorm n z < R} with hO
  have hRpos : 0 < R := D.rm_pos r hr
  have hRle : R ≤ d.R := (D.hrm r hr).2
  have hmn : 0 ≤ morseNorm n y := ModelField.morseNorm_nonneg y
  have hyR : morseNorm n y < R := by
    by_contra hcon
    push Not at hcon
    nlinarith only [hy, hcon, hRpos, hmn]
  have hsplit : morseNorm n y ^ 2 = ‖u₀‖ ^ 2 + ‖v₀‖ ^ 2 :=
    DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm_sq_eq_negPart_add_posPart d.hk y
  set ρ := Real.sqrt (2 * morseNorm n y ^ 2) with hρ
  have hρR : ρ < R := (Real.sqrt_lt' hRpos).2 hy
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  set K : Set M := d.χ '' {z | morseNorm n z ≤ ρ} with hK
  have hKc : IsClosed K := (d.isCompact_image_le (hρR.trans (D.rm_lt_R' r hr))).isClosed
  have hKO : K ⊆ O := image_mono fun z hz => lt_of_le_of_lt hz hρR
  have hOo : IsOpen O := D.isOpen_modelBall r hr
  have hsymm : ∀ z, morseNorm n z < R → d.χ.symm (d.χ z) = z := fun z hz =>
    d.χ.left_inv (d.hsrc z (hz.le.trans hRle))
  have hlevel : ∀ s ≤ 0, f (D.flow s x) < f r := by
    intro s hs
    have := hlev (-s) (neg_nonneg.2 hs)
    rwa [neg_neg] at this
  set θ₀ : ℝ := (R ^ 2 + d.r₀ ^ 2)⁻¹ with hθ₀
  have hθ₀pos : 0 < θ₀ := by positivity
  have hsc : ∀ s ≤ 0, (∀ s' ∈ Icc s 0, D.flow s' x ∈ O) → ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧
      l ≤ Real.exp (θ₀ * s) ∧
      d.χ.symm (D.flow s x) = recombine d.hk (l • u₀) (l⁻¹ • v₀) := by
    intro t ht0 hball
    set γ' : ℝ → Fin n → ℝ := fun s => d.χ.symm (D.flow s x) with hγ'def
    have hγ : ∀ s ∈ Icc t 0, HasDerivAt γ' (ModelField.modelField d.k d.r₀ (γ' s)) s :=
      GradientLikeStrip.hasDerivAt_symm_flow_Icc hr (fun s hs => hball s hs)
    have hγ0 : γ' 0 = y := by
      simp only [hγ'def, GradientLikeStrip.flow_zero]
      exact hsymm y hyR
    have hnorm : ∀ s ∈ Icc t 0, morseNorm n (γ' s) ≤ R := by
      intro s hs
      obtain ⟨z, hz, hzx⟩ := hball s hs
      have hzs : γ' s = z := by
        change d.χ.symm (D.flow s x) = z
        rw [← hzx]
        exact hsymm z hz
      rw [hzs]
      exact hz.le
    obtain ⟨l, hl0, hl1, hlrate, heq⟩ := backward_model_scaling d.hk d.hr₀ ht0 hγ hnorm
    refine ⟨l, hl0, hl1, hlrate, ?_⟩
    simpa only [hγ0] using heq
  have hlevl : ∀ s ≤ 0, ∀ l : ℝ, 0 < l → D.flow s x ∈ O →
      d.χ.symm (D.flow s x) = recombine d.hk (l • u₀) (l⁻¹ • v₀) →
      ‖l⁻¹ • v₀‖ ^ 2 < ‖l • u₀‖ ^ 2 ∧ morseNorm n (d.χ.symm (D.flow s x)) < R := by
    intro s hs l hl hmem heq
    obtain ⟨z, hz, hzx⟩ := hmem
    have hzs : d.χ.symm (D.flow s x) = z := by rw [← hzx]; exact hsymm z hz
    have hf := hlevel s hs
    rw [← hzx, d.hnorm z (le_of_lt (lt_of_lt_of_le hz hRle)),
      DifferentialGeometry.Topology.Morse.CellAttachment.morseNormalForm_split] at hf
    rw [hzs] at heq
    rw [heq, DifferentialGeometry.Topology.Morse.CellAttachment.negPart_recombine,
      DifferentialGeometry.Topology.Morse.CellAttachment.posPart_recombine] at hf
    refine ⟨by linarith only [hf], ?_⟩
    rw [hzs]
    exact hz
  have hmemK : ∀ s ≤ 0, (∀ s' ∈ Icc s 0, D.flow s' x ∈ O) → D.flow s x ∈ K := by
    intro s hs hball
    obtain ⟨l, hl0, hl1, -, heq⟩ := hsc s hs hball
    have hmem := hball s ⟨le_rfl, hs⟩
    obtain ⟨hlt, -⟩ := hlevl s hs l hl0 hmem heq
    obtain ⟨z, hz, hzx⟩ := hmem
    have hzs : d.χ.symm (D.flow s x) = z := by rw [← hzx]; exact hsymm z hz
    rw [hzs] at heq
    refine ⟨z, ?_, hzx⟩
    change morseNorm n z ≤ ρ
    have hz2 := DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm_sq_eq_negPart_add_posPart
      d.hk z
    rw [heq, DifferentialGeometry.Topology.Morse.CellAttachment.negPart_recombine,
      DifferentialGeometry.Topology.Morse.CellAttachment.posPart_recombine] at hz2
    rw [← heq] at hz2
    have hnu : ‖l • u₀‖ ^ 2 = l ^ 2 * ‖u₀‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hl2 : l ^ 2 ≤ 1 := by nlinarith only [hl0, hl1]
    have hu2 : l ^ 2 * ‖u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by
      exact mul_le_of_le_one_left (sq_nonneg ‖u₀‖) hl2
    rw [Real.le_sqrt (ModelField.morseNorm_nonneg z) (by positivity)]
    have h1 : morseNorm n z ^ 2 < 2 * (l ^ 2 * ‖u₀‖ ^ 2) := by
      have hlt' : ‖l⁻¹ • v₀‖ ^ 2 < l ^ 2 * ‖u₀‖ ^ 2 := by rw [← hnu]; exact hlt
      rw [hz2, hnu]
      linarith only [hlt']
    have h2 : 2 * (l ^ 2 * ‖u₀‖ ^ 2) ≤ 2 * morseNorm n y ^ 2 := by
      rw [hsplit]
      linarith only [hu2, sq_nonneg ‖v₀‖]
    linarith only [h1, h2]
  have hconf : ∀ s ≤ 0, D.flow s x ∈ K := by
    intro s hs
    set Q : Set ℝ := {s | D.flow s x ∈ K} with hQ
    have hQc : IsClosed Q := hKc.preimage (D.continuous_flow_curve x)
    have hQ0 : (0 : ℝ) ∈ Q := by
      change D.flow 0 x ∈ K
      rw [GradientLikeStrip.flow_zero]
      refine ⟨y, ?_, rfl⟩
      change morseNorm n y ≤ ρ
      rw [Real.le_sqrt hmn (by positivity)]
      nlinarith only [sq_nonneg (morseNorm n y)]
    have hsub := Icc_neg_subset_of_isClosed_of_step hQc hQ0 (T := -s) (fun t ht hIcc => by
      have htO : D.flow t x ∈ O := hKO (hIcc ⟨le_rfl, ht.2⟩)
      have hW : {s' | D.flow s' x ∈ O} ∈ 𝓝 t :=
        (hOo.preimage (D.continuous_flow_curve x)).mem_nhds htO
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hW
      rw [Real.ball_eq_Ioo] at hball
      refine mem_of_superset (Ioo_mem_nhdsLT (sub_lt_self t hδ)) fun s' hs' => ?_
      refine hmemK s' (hs'.2.le.trans ht.2) fun s'' hs'' => ?_
      rcases le_or_gt t s'' with h | h
      · exact hKO (hIcc ⟨h, hs''.2⟩)
      · exact hball ⟨hs'.1.trans_le hs''.1, h.trans (lt_add_of_pos_right t hδ)⟩)
    exact hsub ⟨by simp, hs⟩
  have hinO : ∀ s ≤ 0, D.flow s x ∈ O := fun s hs => hKO (hconf s hs)
  set γ : ℝ → Fin n → ℝ := fun s => d.χ.symm (D.flow s x) with hγdef
  have hγ0 : γ 0 = y := by
    simp only [hγdef, GradientLikeStrip.flow_zero]
    exact hsymm y hyR
  have hγ : ∀ t, t ≤ 0 → HasDerivAt γ (ModelField.modelField d.k d.r₀ (γ t)) t := by
    intro t ht
    exact GradientLikeStrip.hasDerivAt_symm_flow_Icc hr (fun s hs => hinO s hs.2) t ⟨le_rfl, ht⟩
  have hnorm : ∀ t, t ≤ 0 → morseNorm n (γ t) ≤ R := by
    intro t ht
    obtain ⟨z, hz, hzx⟩ := hinO t ht
    have hzs : γ t = z := by
      change d.χ.symm (D.flow t x) = z
      rw [← hzx]
      exact hsymm z hz
    rw [hzs]
    exact hz.le
  have hlevel : ∀ t, 0 ≤ t → morseNormalForm d.hk (f r) (γ (-t)) < f r := by
    intro t ht
    obtain ⟨z, hz, hzx⟩ := hinO (-t) (by linarith)
    have hzs : γ (-t) = z := by
      change d.χ.symm (D.flow (-t) x) = z
      rw [← hzx]
      exact hsymm z hz
    rw [hzs, ← d.hnorm z (le_of_lt (lt_of_lt_of_le hz hRle)), hzx]
    exact hlev t ht
  have hpos := ModelField.posPart_eq_zero_of_backward_bounded d.hk d.hr₀ hγ hnorm hlevel
  rwa [hγ0] at hpos

theorem model_flow_scaling (D : GradientLikeStrip I f a b crit) {r : M} (hr : r ∈ crit)
    {y : Fin n → ℝ} (hy : morseNorm n y < D.rm r hr) {t : ℝ}
    (hball : ∀ s ∈ uIcc 0 t, D.flow s ((D.chart r hr).χ y) ∈
      (D.chart r hr).χ '' {z | morseNorm n z < D.rm r hr}) :
    ∃ l : ℝ, 0 < l ∧ (0 ≤ t → 1 ≤ l) ∧ (t ≤ 0 → l ≤ 1) ∧
      (D.chart r hr).χ.symm (D.flow t ((D.chart r hr).χ y)) =
        recombine (D.chart r hr).hk (l • negPart (D.chart r hr).hk y)
          (l⁻¹ • posPart (D.chart r hr).hk y) := by
  set d := D.chart r hr with hd
  set γ : ℝ → Fin n → ℝ := fun s => d.χ.symm (D.flow s (d.χ y)) with hγdef
  have hγ0 : γ 0 = y := by
    simp only [hγdef, GradientLikeStrip.flow_zero]
    exact d.χ.left_inv (d.hsrc y (hy.le.trans (D.hrm r hr).2))
  have hγ : ∀ s ∈ uIcc 0 t, HasDerivAt γ (ModelField.modelField d.k d.r₀ (γ s)) s :=
    GradientLikeStrip.hasDerivAt_symm_flow_Icc hr (fun s hs => hball s hs)
  have hnorm : ∀ s ∈ uIcc 0 t, morseNorm n (γ s) ≤ D.rm r hr := by
    intro s hs
    obtain ⟨z, hz, hzx⟩ := hball s hs
    have hzs : γ s = z := by
      change d.χ.symm (D.flow s (d.χ y)) = z
      rw [← hzx]
      exact d.χ.left_inv (d.hsrc z (le_of_lt (lt_of_lt_of_le hz (D.hrm r hr).2)))
    rw [hzs]
    exact hz.le
  obtain ⟨l, hl0, hl1, hl2, -, heq⟩ :=
    ModelField.model_flow_scaling d.hk d.hr₀ hγ hnorm
  refine ⟨l, hl0, hl1, hl2, ?_⟩
  have h1 : d.χ.symm (D.flow t (d.χ y)) = γ t := rfl
  rw [h1, heq, hγ0]

theorem flow_ray_stable (D : GradientLikeStrip I f a b crit) (hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {r : M} (hr : r ∈ crit) {e : EuclideanSpace ℝ (Fin (n - (D.chart r hr).k))} (he : ‖e‖ = 1)
    {t : ℝ} (ht : 0 < t) (htr : t < D.rm r hr) :
    (∀ s, 0 ≤ s → ∃ t' ∈ Ioc 0 t, D.flow s ((D.chart r hr).χ (recombine (D.chart r hr).hk 0 (t • e)))
        = (D.chart r hr).χ (recombine (D.chart r hr).hk 0 (t' • e))) ∧
      ∀ t' ∈ Ioc 0 t, ∃ s, 0 ≤ s ∧
        D.flow s ((D.chart r hr).χ (recombine (D.chart r hr).hk 0 (t • e))) =
          (D.chart r hr).χ (recombine (D.chart r hr).hk 0 (t' • e)) := by
  have _ := hfs
  set y : Fin n → ℝ := recombine (D.chart r hr).hk 0 (t • e) with hydef
  set x := (D.chart r hr).χ y with hxdef
  have hnorm_ray : ∀ c : ℝ, 0 ≤ c → morseNorm n (recombine (D.chart r hr).hk 0 (c • e)) = c := by
    intro c hc
    have h1 := DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm_sq_recombine (D.chart r hr).hk
      (0 : EuclideanSpace ℝ (Fin (D.chart r hr).k)) (c • e)
    rw [norm_zero, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg hc] at h1
    have h2 : morseNorm n (recombine (D.chart r hr).hk 0 (c • e)) ^ 2 = c ^ 2 := by rw [h1]; ring
    exact (sq_eq_sq₀ (ModelField.morseNorm_nonneg _) hc).1 h2
  have hyn : morseNorm n y = t := hnorm_ray t ht.le
  have hyrm : morseNorm n y < D.rm r hr := hyn ▸ htr
  have hyu : negPart (D.chart r hr).hk y = 0 :=
    DifferentialGeometry.Topology.Morse.CellAttachment.negPart_recombine (D.chart r hr).hk _ _
  have hyv : posPart (D.chart r hr).hk y = t • e :=
    DifferentialGeometry.Topology.Morse.CellAttachment.posPart_recombine (D.chart r hr).hk _ _
  have hstay : ∀ s, 0 ≤ s → D.flow s x ∈ (D.chart r hr).χ ''
      {z | morseNorm n z ≤ morseNorm n y ∧ negPart (D.chart r hr).hk z = 0} := fun s hs =>
    GradientLikeStrip.flow_mem_of_negPart_eq_zero hr hyrm hyu hs
  have hball : ∀ s, 0 ≤ s → D.flow s x ∈ (D.chart r hr).χ '' {z | morseNorm n z < D.rm r hr} :=
    fun s hs => image_mono (fun z hz => lt_of_le_of_lt hz.1 hyrm) (hstay s hs)
  have key : ∀ s, 0 ≤ s → ∃ l : ℝ, 1 ≤ l ∧
      (D.chart r hr).χ.symm (D.flow s x) = recombine (D.chart r hr).hk 0 ((l⁻¹ * t) • e) ∧
      D.flow s x = (D.chart r hr).χ (recombine (D.chart r hr).hk 0 ((l⁻¹ * t) • e)) := by
    intro s hs
    have hb : ∀ s' ∈ uIcc 0 s, D.flow s' x ∈ (D.chart r hr).χ '' {z | morseNorm n z < D.rm r hr} := by
      intro s' hs'
      rw [uIcc_of_le hs] at hs'
      exact hball s' hs'.1
    obtain ⟨l, -, hl1, -, hleq⟩ := model_flow_scaling D hr hyrm hb
    have hl : 1 ≤ l := hl1 hs
    rw [hyu, hyv, smul_zero, smul_smul] at hleq
    refine ⟨l, hl, hleq, ?_⟩
    obtain ⟨z, hz, hzx⟩ := hstay s hs
    have hzs : (D.chart r hr).χ.symm (D.flow s x) = z := by
      rw [← hzx, (D.chart r hr).χ.left_inv ((D.chart r hr).hsrc z (hz.1.trans (hyrm.le.trans (D.hrm r hr).2)))]
    rw [← hleq, hzs, hzx]
  refine ⟨fun s hs => ?_, fun t' ht' => ?_⟩
  · obtain ⟨l, hl, -, hfl⟩ := key s hs
    have hl0 : 0 < l := lt_of_lt_of_le one_pos hl
    refine ⟨l⁻¹ * t, ⟨by positivity, ?_⟩, hfl⟩
    have : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
    exact mul_le_of_le_one_left ht.le this
  · set g : ℝ → ℝ := fun s => morseNorm n ((D.chart r hr).χ.symm (D.flow s x)) with hgdef
    have hg : ∀ s, 0 ≤ s → ∃ l : ℝ, 1 ≤ l ∧ g s = l⁻¹ * t ∧
        D.flow s x = (D.chart r hr).χ (recombine (D.chart r hr).hk 0 ((l⁻¹ * t) • e)) := by
      intro s hs
      obtain ⟨l, hl, h1, h2⟩ := key s hs
      have hl0 : 0 < l := lt_of_lt_of_le one_pos hl
      refine ⟨l, hl, ?_, h2⟩
      simp only [hgdef, h1]
      exact hnorm_ray _ (by positivity)
    have hcapt : x ∈ D.captured r hr := ⟨0, by
      rw [GradientLikeStrip.flow_zero]; exact ⟨y, ⟨hyrm, hyu⟩, rfl⟩⟩
    obtain ⟨T, hT⟩ := GradientLikeStrip.captured_eventually_small hcapt ht'.1
    set T' := max T 0 with hT'
    have hT'0 : 0 ≤ T' := le_max_right _ _
    have hgT : g T' < t' := by
      obtain ⟨z, hz, hzx⟩ := hT T' (le_max_left _ _)
      have hzs : (D.chart r hr).χ.symm (D.flow T' x) = z := by
        rw [← hzx, (D.chart r hr).χ.left_inv ((D.chart r hr).hsrc z (hz.1.le.trans (ht'.2.trans htr.le |>.trans
          (D.hrm r hr).2)))]
      simp only [hgdef, hzs]
      exact hz.1
    have hg0 : g 0 = t := by
      simp only [hgdef, GradientLikeStrip.flow_zero, hxdef]
      rw [(D.chart r hr).χ.left_inv ((D.chart r hr).hsrc y (hyrm.le.trans (D.hrm r hr).2))]
      exact hyn
    have hgc : ContinuousOn g (Icc 0 T') := by
      have hder := GradientLikeStrip.hasDerivAt_symm_flow_Icc hr
        (fun s (hs : s ∈ Icc 0 T') => hball s hs.1)
      intro s hs
      exact (continuous_morseNorm.continuousAt.comp
        (hder s hs).continuousAt).continuousWithinAt
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' hT'0 hgc ⟨hgT.le, hg0 ▸ ht'.2⟩
    obtain ⟨l, -, hgl, hfl⟩ := hg s hs.1
    refine ⟨s, hs.1, ?_⟩
    rw [hfl, ← hgl, hgs]

theorem flow_ray_unstable (D : GradientLikeStrip I f a b crit) (hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {r : M} (hr : r ∈ crit) {e : EuclideanSpace ℝ (Fin (D.chart r hr).k)} (he : ‖e‖ = 1)
    {t : ℝ} (ht : 0 < t) (htr : t < D.rm r hr) :
    (∀ s, 0 ≤ s → ∃ t' ∈ Ioc 0 t,
        D.flow (-s) ((D.chart r hr).χ (recombine (D.chart r hr).hk (t • e) 0)) =
          (D.chart r hr).χ (recombine (D.chart r hr).hk (t' • e) 0)) ∧
      ∀ t' ∈ Ioc 0 t, ∃ s, 0 ≤ s ∧
        D.flow (-s) ((D.chart r hr).χ (recombine (D.chart r hr).hk (t • e) 0)) =
          (D.chart r hr).χ (recombine (D.chart r hr).hk (t' • e) 0) := by
  have _ := hfs
  set y : Fin n → ℝ := recombine (D.chart r hr).hk (t • e) 0 with hydef
  set x := (D.chart r hr).χ y with hx
  have hr₀ := (D.chart r hr).hr₀
  have hneg_y : negPart (D.chart r hr).hk y = t • e :=
    Morse.CellAttachment.negPart_recombine (D.chart r hr).hk _ _
  have hpos_y : posPart (D.chart r hr).hk y = 0 :=
    Morse.CellAttachment.posPart_recombine (D.chart r hr).hk _ _
  have hnorm_te : ‖t • e‖ = t := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  have hny : morseNorm n y = t := by
    have h1 := DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm_sq_eq_negPart_add_posPart
      (D.chart r hr).hk y
    rw [hneg_y, hpos_y, hnorm_te, norm_zero] at h1
    exact (sq_eq_sq₀ (ModelField.morseNorm_nonneg y) ht.le).1 (by simpa using h1)
  have hy : morseNorm n y < D.rm r hr := by rw [hny]; exact htr
  have hstay : ∀ τ, τ ≤ 0 → D.flow τ x ∈ (D.chart r hr).χ ''
      {z | morseNorm n z ≤ morseNorm n y ∧ posPart (D.chart r hr).hk z = 0} :=
    fun τ hτ => D.flow_mem_of_posPart_eq_zero hr hy hpos_y hτ
  have hmodel : ∀ τ, τ ≤ 0 → D.flow τ x ∈ (D.chart r hr).χ '' {z | morseNorm n z < D.rm r hr} :=
    fun τ hτ => image_mono
      (fun z (hz : morseNorm n z ≤ morseNorm n y ∧ posPart (D.chart r hr).hk z = 0) =>
        hz.1.trans_lt hy) (hstay τ hτ)
  have part1 : ∀ s, 0 ≤ s → ∃ t' ∈ Ioc 0 t,
      D.flow (-s) x = (D.chart r hr).χ (recombine (D.chart r hr).hk (t' • e) 0) := by
    intro s hs
    have hball : ∀ τ ∈ uIcc 0 (-s),
        D.flow τ x ∈ (D.chart r hr).χ '' {z | morseNorm n z < D.rm r hr} := by
      intro τ hτ
      rw [uIcc_of_ge (by linarith)] at hτ
      exact hmodel τ hτ.2
    obtain ⟨l, hl0, -, hl1, heq⟩ := model_flow_scaling D hr hy hball
    have hl1 := hl1 (by linarith)
    refine ⟨l * t, ⟨mul_pos hl0 ht, ?_⟩, ?_⟩
    · exact mul_le_of_le_one_left ht.le hl1
    · have h1 : (D.chart r hr).χ ((D.chart r hr).χ.symm (D.flow (-s) x)) = D.flow (-s) x :=
        (D.chart r hr).symm_image_eq
          (D.modelBall_subset_image_ball r hr (hmodel (-s) (by linarith)))
      rw [← h1, heq, hneg_y, hpos_y, smul_zero, smul_smul]
  refine ⟨part1, ?_⟩
  intro t' ht'
  set θ₀ : ℝ := (t ^ 2 + (D.chart r hr).r₀ ^ 2)⁻¹ with hθ₀
  have hθ₀pos : 0 < θ₀ := by positivity
  set S : ℝ := t ^ 2 / (2 * θ₀ * t' ^ 2) with hS
  have hS0 : 0 ≤ S := by
    have := ht'.1
    positivity
  have hball : ∀ τ ∈ Icc (-S) 0,
      D.flow τ x ∈ (D.chart r hr).χ '' {z | morseNorm n z < D.rm r hr} :=
    fun τ hτ => hmodel τ hτ.2
  set γ : ℝ → Fin n → ℝ := fun τ => (D.chart r hr).χ.symm (D.flow τ x) with hγdef
  have hγ : ∀ τ ∈ Icc (-S) 0,
      HasDerivAt γ (ModelField.modelField (D.chart r hr).k (D.chart r hr).r₀ (γ τ)) τ :=
    GradientLikeStrip.hasDerivAt_symm_flow_Icc hr hball
  have hγ0 : γ 0 = y := by
    simp only [hγdef, GradientLikeStrip.flow_zero]
    exact (D.chart r hr).χ.left_inv ((D.chart r hr).hsrc y (hy.le.trans (D.hrm r hr).2))
  have hγle : ∀ τ ∈ Icc (-S) 0, morseNorm n (γ τ) ≤ t := by
    intro τ hτ
    obtain ⟨z, hz, hzs⟩ := hstay τ hτ.2
    change morseNorm n ((D.chart r hr).χ.symm (D.flow τ x)) ≤ t
    rw [← hzs, (D.chart r hr).χ.left_inv
      ((D.chart r hr).hsrc z (hz.1.trans (hy.le.trans (D.hrm r hr).2))), ← hny]
    exact hz.1
  have hθ : ∀ τ ∈ Icc (-S) 0, θ₀ ≤ ModelField.theta (D.chart r hr).r₀ (γ τ) :=
    fun τ hτ => ModelField.theta_ge_of_le hr₀ (hγle τ hτ)
  have hlin := ModelField.normSq_negPart_ge_linear (D.chart r hr).hk hr₀ hγ hθ 0
    (right_mem_Icc.2 (by linarith))
  rw [hγ0, hneg_y, hnorm_te] at hlin
  have hend : ‖negPart (D.chart r hr).hk (γ (-S))‖ ≤ t' := by
    have h1 : ‖negPart (D.chart r hr).hk (γ (-S))‖ ^ 2 * (1 + 2 * θ₀ * S) ≤ t ^ 2 := by
      have hA : ‖negPart (D.chart r hr).hk (γ (-S))‖ ^ 2 +
          2 * θ₀ * ‖negPart (D.chart r hr).hk (γ (-S))‖ ^ 2 * (0 - -S) =
          ‖negPart (D.chart r hr).hk (γ (-S))‖ ^ 2 * (1 + 2 * θ₀ * S) := by ring
      rwa [hA] at hlin
    have h2 : 2 * θ₀ * S * t' ^ 2 = t ^ 2 := by
      rw [hS]
      have := ht'.1
      field_simp
    have h3 := sq_nonneg ‖negPart (D.chart r hr).hk (γ (-S))‖
    have h4 : ‖negPart (D.chart r hr).hk (γ (-S))‖ ^ 2 ≤ t' ^ 2 := by
      by_contra hcon
      push Not at hcon
      have h5 : t' ^ 2 * (2 * θ₀ * S) <
          ‖negPart (D.chart r hr).hk (γ (-S))‖ ^ 2 * (2 * θ₀ * S) := by
        have : 0 < 2 * θ₀ * S := by
          have hSpos : 0 < S := by
            rw [hS]
            exact div_pos (sq_pos_of_ne_zero (ne_of_gt ht))
              (mul_pos (mul_pos two_pos hθ₀pos) (sq_pos_of_ne_zero (ne_of_gt ht'.1)))
          exact mul_pos (mul_pos two_pos hθ₀pos) hSpos
        exact mul_lt_mul_of_pos_right hcon this
      nlinarith only [h1, h2, h3, h5]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht'.1.le two_ne_zero).1 h4
  have hcont : ContinuousOn (fun τ => ‖negPart (D.chart r hr).hk (γ τ)‖) (Icc (-S) 0) :=
    (continuous_norm.comp (ModelField.negPartL (D.chart r hr).hk).continuous).comp_continuousOn
      (ModelField.continuousOn_curve hγ)
  have hstart : ‖negPart (D.chart r hr).hk (γ 0)‖ = t := by rw [hγ0, hneg_y, hnorm_te]
  obtain ⟨σ, hσ, hσeq⟩ := intermediate_value_Icc (by linarith : -S ≤ 0) hcont
    ⟨hend, by rw [hstart]; exact ht'.2⟩
  refine ⟨-σ, by linarith [hσ.2], ?_⟩
  obtain ⟨τ, hτ, hτeq⟩ := part1 (-σ) (by linarith [hσ.2])
  rw [neg_neg] at hτeq
  have hγσ : γ σ = recombine (D.chart r hr).hk (τ • e) 0 := by
    change (D.chart r hr).χ.symm (D.flow σ x) = _
    rw [hτeq]
    refine (D.chart r hr).χ.left_inv ((D.chart r hr).hsrc _ ?_)
    have h1 := DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm_sq_eq_negPart_add_posPart
      (D.chart r hr).hk (recombine (D.chart r hr).hk (τ • e) 0)
    rw [Morse.CellAttachment.negPart_recombine, Morse.CellAttachment.posPart_recombine, norm_zero, norm_smul, he,
      mul_one, Real.norm_eq_abs, abs_of_pos hτ.1] at h1
    have h2 : morseNorm n (recombine (D.chart r hr).hk (τ • e) 0) ≤ t :=
      MorseNormalChart.morseNorm_le_of_sq_le ht.le (by nlinarith only [h1, hτ.1, hτ.2])
    exact (h2.trans htr.le).trans (D.hrm r hr).2
  have hττ : τ = t' := by
    simp only at hσeq
    rw [hγσ, Morse.CellAttachment.negPart_recombine, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_pos hτ.1] at hσeq
    exact hσeq
  rw [neg_neg, hτeq, hττ]

end Backward

end CrossField

end

end DifferentialGeometry.Topology
