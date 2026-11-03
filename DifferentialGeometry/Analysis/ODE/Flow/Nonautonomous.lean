module

public import DifferentialGeometry.Analysis.ODE.Flow.GlobalSliceSmoothness
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.DiffeomorphismFamily.ManifoldIntegralFlow

@[expose] public section

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace DifferentialGeometry
namespace Analysis
namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_timeDependentFlow_on
    {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω) {v : ℝ → E → E}
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) Ω)
    {K : Set E} (hK : IsCompact K) {t₀ : ℝ}
    (hKΩ : ∀ z ∈ K, (t₀, z) ∈ Ω) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K,
      ∃ U : Set E, IsOpen U ∧ z ∈ U ∧
        ∃ Φ : E × ℝ → E,
          (∀ w ∈ U, Φ (w, t₀) = w) ∧
          ContDiffOn ℝ ∞ Φ (U ×ˢ Set.Ioo (t₀ - ε) (t₀ + ε)) ∧
          (∀ w ∈ U, ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
            HasDerivAt (fun s => Φ (w, s)) (v t (Φ (w, t))) t) ∧
          (∀ w ∈ U, ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
            (t, Φ (w, t)) ∈ Ω) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let vf : ℝ × E → ℝ × E := fun p => ((1 : ℝ), v p.1 p.2)
  have hvf : ContDiffOn ℝ ∞ vf Ω := by
    change ContDiffOn ℝ ∞
      (fun p : ℝ × E => ((1 : ℝ), Function.uncurry v p)) Ω
    exact contDiffOn_const.prodMk hv
  have hK' : IsCompact ({t₀} ×ˢ K) := isCompact_singleton.prod hK
  have hK'Ω : ({t₀} ×ˢ K) ⊆ Ω := by
    rintro ⟨t, z⟩ ⟨rfl, hz⟩
    exact hKΩ z hz
  obtain ⟨ε, hε, hlocal⟩ :=
    DifferentialGeometry.Analysis.ODE.Flow.exists_flow_on hΩ hvf hK' hK'Ω
  refine ⟨ε, hε, ?_⟩
  intro z hz
  obtain ⟨W, hWopen, hpW, Ψ, hΨ0, hΨsm, hΨd, hΨΩ⟩ :=
    hlocal (t₀, z) ⟨rfl, hz⟩
  let U : Set E := (fun z => (t₀, z)) ⁻¹' W
  let lift : E × ℝ → (ℝ × E) × ℝ := fun q => ((t₀, q.1), q.2 - t₀)
  let Φ : E × ℝ → E := fun q => (Ψ (lift q)).2
  have hUopen : IsOpen U :=
    hWopen.preimage (continuous_const.prodMk continuous_id)
  have hzU : z ∈ U := hpW
  refine ⟨U, hUopen, hzU, Φ, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hstart := hΨ0 (t₀, w) hw
    simpa only [Φ, lift, sub_self] using congrArg Prod.snd hstart
  · have hlift : ContDiff ℝ ∞ lift :=
      (contDiff_const.prodMk contDiff_fst).prodMk
        (contDiff_snd.sub contDiff_const)
    have hliftMap : Set.MapsTo lift
        (U ×ˢ Set.Ioo (t₀ - ε) (t₀ + ε))
        (W ×ˢ Set.Ioo (-ε) ε) := by
      rintro ⟨w, s⟩ ⟨hw, hs⟩
      refine ⟨hw, ?_⟩
      change s - t₀ ∈ Set.Ioo (-ε) ε
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcomp := hΨsm.comp hlift.contDiffOn hliftMap
    simpa only [Φ, lift, Function.comp_apply] using hcomp.snd
  · intro w hw s hs
    have hzero : (0 : ℝ) ∈ Set.Ioo (-ε) ε := by
      constructor <;> linarith
    have htime : ∀ r ∈ Set.Ioo (-ε) ε,
        (Ψ ((t₀, w), r)).1 = t₀ + r := by
      let phi : ℝ → ℝ := fun r => (Ψ ((t₀, w), r)).1 - t₀
      have hphi : ∀ r ∈ Set.Ioo (-ε) ε, HasDerivAt phi 1 r := by
        intro r hr
        have hderiv := hΨd (t₀, w) hw r hr
        have hfst := hasFDerivAt_fst.comp_hasDerivAt r hderiv
        simpa [phi, vf, Function.comp_def] using hfst.sub_const t₀
      have hphi0 : phi 0 = 0 := by
        have hstart := hΨ0 (t₀, w) hw
        simp only [phi]
        rw [congrArg Prod.fst hstart]
        ring
      intro r hr
      have h := DifferentialGeometry.Analysis.ODE.hasDerivAt_one_eq_self_on_Ioo
        phi hzero hphi hphi0 r hr
      change (Ψ ((t₀, w), r)).1 - t₀ = r at h
      linarith
    have hsrel : s - t₀ ∈ Set.Ioo (-ε) ε := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hderiv := hΨd (t₀, w) hw (s - t₀) hsrel
    have hsnd0 : HasDerivAt (fun r => (Ψ ((t₀, w), r)).2)
        (v (Ψ ((t₀, w), s - t₀)).1 (Ψ ((t₀, w), s - t₀)).2) (s - t₀) := by
      simpa [vf, Function.comp_def] using
        hasFDerivAt_snd.comp_hasDerivAt (s - t₀) hderiv
    have hsnd := hsnd0.comp_sub_const s t₀
    have htime_s : (Ψ ((t₀, w), s - t₀)).1 = s := by
      rw [htime (s - t₀) hsrel]
      ring
    simpa [Φ, lift, htime_s, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply] using hsnd
  · intro w hw s hs
    have hsrel : s - t₀ ∈ Set.Ioo (-ε) ε := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hzero : (0 : ℝ) ∈ Set.Ioo (-ε) ε := by
      constructor <;> linarith
    have htime : ∀ r ∈ Set.Ioo (-ε) ε,
        (Ψ ((t₀, w), r)).1 = t₀ + r := by
      let phi : ℝ → ℝ := fun r => (Ψ ((t₀, w), r)).1 - t₀
      have hphi : ∀ r ∈ Set.Ioo (-ε) ε, HasDerivAt phi 1 r := by
        intro r hr
        have hderiv := hΨd (t₀, w) hw r hr
        have hfst := hasFDerivAt_fst.comp_hasDerivAt r hderiv
        simpa [phi, vf, Function.comp_def] using hfst.sub_const t₀
      have hphi0 : phi 0 = 0 := by
        have hstart := hΨ0 (t₀, w) hw
        simp only [phi]
        rw [congrArg Prod.fst hstart]
        ring
      intro r hr
      have h := DifferentialGeometry.Analysis.ODE.hasDerivAt_one_eq_self_on_Ioo
        phi hzero hphi hphi0 r hr
      change (Ψ ((t₀, w), r)).1 - t₀ = r at h
      linarith
    have hmem := hΨΩ (x := ((t₀, w), s - t₀)) ⟨hw, hsrel⟩
    have htime_s : (Ψ ((t₀, w), s - t₀)).1 = s := by
      rw [htime (s - t₀) hsrel]
      ring
    simp only [Φ, lift]
    nth_rewrite 1 [← htime_s]
    exact hmem

theorem exists_timeDependentFlow_on_compact
    {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω) {v : ℝ → E → E}
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) Ω)
    {C : Set (ℝ × E)} (hC : IsCompact C) (hCΩ : C ⊆ Ω) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p0 ∈ C,
      ∃ U : Set E, IsOpen U ∧ p0.2 ∈ U ∧
        ∃ Φ : E × ℝ → E,
          (∀ z ∈ U, Φ (z, p0.1) = z) ∧
          ContDiffOn ℝ ∞ Φ (U ×ˢ Set.Ioo (p0.1 - ε) (p0.1 + ε)) ∧
          (∀ z ∈ U, ∀ t ∈ Set.Ioo (p0.1 - ε) (p0.1 + ε),
            HasDerivAt (fun s => Φ (z, s)) (v t (Φ (z, t))) t) ∧
          (∀ z ∈ U, ∀ t ∈ Set.Ioo (p0.1 - ε) (p0.1 + ε),
            (t, Φ (z, t)) ∈ Ω) := by
  let Ωa : Set (ℝ × (ℝ × E)) := {q | (q.2.1, q.2.2) ∈ Ω}
  let va : ℝ → (ℝ × E) → (ℝ × E) := fun r q => ((1 : ℝ), v q.1 q.2)
  have hΩa : IsOpen Ωa :=
    hΩ.preimage (continuous_snd.fst.prodMk continuous_snd.snd)
  have hva : ContDiffOn ℝ ∞ (Function.uncurry va) Ωa := by
    change ContDiffOn ℝ ∞
      (fun q : ℝ × (ℝ × E) => ((1 : ℝ), v q.2.1 q.2.2)) Ωa
    exact contDiffOn_const.prodMk
      (hv.comp contDiff_snd.contDiffOn fun q hq => hq)
  have hKΩ : ∀ q ∈ C, ((0 : ℝ), q) ∈ Ωa := fun q hq => hCΩ hq
  obtain ⟨ε, hε, hlocal⟩ :=
    exists_timeDependentFlow_on hΩa hva hC hKΩ
  refine ⟨ε, hε, ?_⟩
  intro p0 hp0
  obtain ⟨W, hW, hp0W, Ψ, hΨ0, hΨsm, hΨd, hΨΩ⟩ := hlocal p0 hp0
  let U : Set E := (fun z => (p0.1, z)) ⁻¹' W
  let lift : E × ℝ → (ℝ × E) × ℝ := fun q => ((p0.1, q.1), q.2 - p0.1)
  let Φ : E × ℝ → E := fun q => (Ψ (lift q)).2
  have hU : IsOpen U := hW.preimage (continuous_const.prodMk continuous_id)
  have hzU : p0.2 ∈ U := hp0W
  have htime : ∀ q ∈ W, ∀ r ∈ Set.Ioo (-ε) ε, (Ψ (q, r)).1 = q.1 + r := by
    intro q hq
    have hzero : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
    let phi : ℝ → ℝ := fun r => (Ψ (q, r)).1 - q.1
    have hphi : ∀ r ∈ Set.Ioo (-ε) ε, HasDerivAt phi 1 r := by
      intro r hr
      have hr' : r ∈ Set.Ioo (0 - ε) (0 + ε) := by
        simpa only [zero_sub, zero_add] using hr
      have hfst := hasFDerivAt_fst.comp_hasDerivAt r (hΨd q hq r hr')
      simpa [phi, va, Function.comp_def] using hfst.sub_const q.1
    have hphi0 : phi 0 = 0 := by
      simp only [phi, hΨ0 q hq, sub_self]
    intro r hr
    have h := DifferentialGeometry.Analysis.ODE.hasDerivAt_one_eq_self_on_Ioo
      phi hzero hphi hphi0 r hr
    simp only [phi] at h
    linarith
  refine ⟨U, hU, hzU, Φ, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Φ, lift, sub_self]
    rw [hΨ0 _ hz]
  · have hlift : ContDiff ℝ ∞ lift :=
      (contDiff_const.prodMk contDiff_fst).prodMk
        (contDiff_snd.sub contDiff_const)
    have hmaps : Set.MapsTo lift
        (U ×ˢ Set.Ioo (p0.1 - ε) (p0.1 + ε))
        (W ×ˢ Set.Ioo (0 - ε) (0 + ε)) := by
      rintro ⟨z, s⟩ ⟨hz, hs⟩
      refine ⟨hz, ?_⟩
      change s - p0.1 ∈ Set.Ioo (0 - ε) (0 + ε)
      refine ⟨?_, ?_⟩ <;> simp only [zero_sub, zero_add] <;> linarith [hs.1, hs.2]
    have hcomp := hΨsm.comp hlift.contDiffOn hmaps
    simpa only [Φ, lift, Function.comp_apply] using hcomp.snd
  · intro z hz s hs
    have hsrel : s - p0.1 ∈ Set.Ioo (-ε) ε :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsrel' : s - p0.1 ∈ Set.Ioo (0 - ε) (0 + ε) := by
      simpa only [zero_sub, zero_add] using hsrel
    have hderiv := hΨd (p0.1, z) hz (s - p0.1) hsrel'
    have hsnd0 : HasDerivAt (fun r => (Ψ ((p0.1, z), r)).2)
        (v (Ψ ((p0.1, z), s - p0.1)).1 (Ψ ((p0.1, z), s - p0.1)).2)
        (s - p0.1) := by
      simpa [va, Function.comp_def] using
        hasFDerivAt_snd.comp_hasDerivAt (s - p0.1) hderiv
    have hsnd := hsnd0.comp_sub_const s p0.1
    have htime_s : (Ψ ((p0.1, z), s - p0.1)).1 = s := by
      rw [htime (p0.1, z) hz (s - p0.1) hsrel]
      ring
    simpa [Φ, lift, htime_s, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply] using hsnd
  · intro z hz s hs
    have hsrel : s - p0.1 ∈ Set.Ioo (-ε) ε :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsrel' : s - p0.1 ∈ Set.Ioo (0 - ε) (0 + ε) := by
      simpa only [zero_sub, zero_add] using hsrel
    have hmem := hΨΩ (p0.1, z) hz (s - p0.1) hsrel'
    have htime_s : (Ψ ((p0.1, z), s - p0.1)).1 = s := by
      rw [htime (p0.1, z) hz (s - p0.1) hsrel]
      ring
    change ((Ψ ((p0.1, z), s - p0.1)).1, (Ψ ((p0.1, z), s - p0.1)).2) ∈ Ω at hmem
    rw [htime_s] at hmem
    simpa only [Φ, lift] using hmem

end ODE
end Analysis
end DifferentialGeometry
