import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
import DifferentialGeometry.Topology.Morse.RegularLevel.Sublevel

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis

open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Topology.Morse

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
variable [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}

theorem flow_value_of_timeProfile [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) f)
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    {c ε r η : ℝ}
    (hdfOn : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - η) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    {y : M} (hy : f y ∈ Set.Icc (c - ε - η) (c + r ^ 2 / 2))
    {t : ℝ} (ht : f y - (c + r ^ 2 / 2) ≤ t) (ht' : t ≤ f y - (c - ε - η)) :
    f (curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y t) = f y - t := by
  let hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
    exists_globalIntegralCurve_of_compactSupport v hv hsupp
  by_cases ht0 : 0 ≤ t
  · have hstay : ∀ s ∈ Set.Icc (0 : ℝ) t,
        curveAt v hcomplete y s ∈ f ⁻¹' Set.Icc (c - ε - η) (c + r ^ 2 / 2) := by
      intro s hs
      have hrb := f_rate_bounds_of_integralCurve f hf v hrate
        (hγ := curveAt_integralCurve v hcomplete y) (t := s) hs.1
      have hlo : c - ε - η ≤ f (curveAt v hcomplete y s) := by
        have hle : c - ε - η ≤ f y - s := by
          have hsle : s ≤ t := hs.2
          have htge : f y - t ≤ f y - s := by linarith
          linarith [hy.1, ht, htge]
        exact le_trans hle (by simpa [curveAt_zero v hcomplete y] using hrb.1)
      have hhi : f (curveAt v hcomplete y s) ≤ c + r ^ 2 / 2 := by
        exact le_trans (by simpa [curveAt_zero v hcomplete y] using hrb.2) hy.2
      change c - ε - η ≤ f (curveAt v hcomplete y s) ∧
        f (curveAt v hcomplete y s) ≤ c + r ^ 2 / 2
      exact ⟨hlo, hhi⟩
    have heq := f_eq_sub_of_integralCurve_on_strip (I := I) f hf v hdfOn
      (hγ := curveAt_integralCurve v hcomplete y) (t := t) ht0 hstay
    simpa [curveAt_zero v hcomplete y] using heq
  · let s : ℝ := -t
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hstay : ∀ u ∈ Set.Icc (0 : ℝ) s,
        curveAt v hcomplete y (-u) ∈ f ⁻¹' Set.Icc (c - ε - η) (c + r ^ 2 / 2) := by
      intro u hu
      have hrb := f_rate_bounds_of_integralCurve_back f hf v hrate
        (hγ := curveAt_integralCurve v hcomplete y) (t := u) hu.1
      have hlo : c - ε - η ≤ f (curveAt v hcomplete y (-u)) := by
        exact le_trans hy.1 (by simpa [curveAt_zero v hcomplete y] using hrb.1)
      have hhi : f (curveAt v hcomplete y (-u)) ≤ c + r ^ 2 / 2 := by
        have hule : u ≤ -t := by simpa [s] using hu.2
        have htle : f y + u ≤ f y - t := by linarith
        have hmain : f (curveAt v hcomplete y (-u)) ≤ f y + u := by
          simpa [curveAt_zero v hcomplete y] using hrb.2
        have hb : f y - t ≤ c + r ^ 2 / 2 := by linarith [ht']
        linarith
      change c - ε - η ≤ f (curveAt v hcomplete y (-u)) ∧
        f (curveAt v hcomplete y (-u)) ≤ c + r ^ 2 / 2
      exact ⟨hlo, hhi⟩
    have heq := f_add_of_integralCurve_back (I := I) f hf v hdfOn
      (hγ := curveAt_integralCurve v hcomplete y) (t := s) hs0 hstay
    have hmain : f (curveAt v hcomplete y (-s)) = f y + s := by
      simpa [curveAt_zero v hcomplete y] using heq
    have hneg : -s = t := by dsimp [s]; ring
    have hmain' : f (curveAt v hcomplete y t) = f y - t := by
      calc
        f (curveAt v hcomplete y t) = f y + s := by simpa only [hneg] using hmain
        _ = f y - t := by rw [show s = -t by linarith [hneg]]; ring
    exact hmain'

variable [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]

noncomputable def sublevelFlowMap
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v)) (τ : ℝ → ℝ) (f : M → ℝ) (x : M) : M :=
  curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) x (τ (f x))

noncomputable def sublevelFlowMapInverse
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v)) (f : M → ℝ) (s : ℝ → ℝ) (y : M) : M :=
  curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) y (f y - s (f y))


variable {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) f)
variable {v : (x : M) → TangentSpace I x}
variable (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
  (fun x : M => (⟨x, v x⟩ : TangentBundle I M))) (hsupp : IsCompact (tsupport v))
variable {c ε r δ ρ' : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hρ' : 0 < ρ') (hr2 : r ^ 2 = 2 * ε)
variable (hdf : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
  (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
variable (hrate : ∀ x,
  -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
  (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)

include hf hdf hrate hρ' hr2

omit hε hδ in
theorem sublevelFlowMap_value {τ : ℝ → ℝ}
    (hτdeep : ∀ t ≤ c - ε - δ + ρ', τ t = 0)
    (hLle : ∀ t ≤ c - ε, t - τ t ≤ c + r ^ 2 / 2)
    (hLdeep : ∀ t ≤ c - ε - δ, t - τ t = t)
    (hLstrict : StrictMono (fun t => t - τ t))
    {x : M} (hx : f x ≤ c - ε) :
    f (sublevelFlowMap v hv hsupp τ f x) = f x - τ (f x) := by
  by_cases hdeep : f x ≤ c - ε - δ + ρ'
  · dsimp [sublevelFlowMap]
    rw [hτdeep (f x) hdeep, curveAt_zero]
    ring
  · have hlt : c - ε - δ < f x := by linarith
    have hxstrip : f x ∈ Set.Icc (c - ε - δ) (c + r ^ 2 / 2) := by
      constructor
      · exact le_of_lt hlt
      · nlinarith only [hx, hr2]
    have ht : f x - (c + r ^ 2 / 2) ≤ τ (f x) := by
      have := hLle (f x) hx
      linarith
    have ht' : τ (f x) ≤ f x - (c - ε - δ) := by
      have hmono := hLstrict hlt
      change (c - ε - δ) - τ (c - ε - δ) < f x - τ (f x) at hmono
      rw [hLdeep (c - ε - δ) le_rfl] at hmono
      linarith
    have hmain := flow_value_of_timeProfile (m := m) (H := H) (M := M) (I := I)
      (η := δ) hf hv hsupp hdf hrate hxstrip ht ht'
    simpa [sublevelFlowMap] using hmain


theorem sublevelFlowMap_mem_upper {τ : ℝ → ℝ}
    (hτdeep : ∀ t ≤ c - ε - δ + ρ', τ t = 0)
    (hLle : ∀ t ≤ c - ε, t - τ t ≤ c + r ^ 2 / 2)
    (hLdeep : ∀ t ≤ c - ε - δ, t - τ t = t)
    (hLstrict : StrictMono (fun t => t - τ t))
    {x : M} (hx : f x ≤ c - ε) :
    f (sublevelFlowMap v hv hsupp τ f x) ≤ c + r ^ 2 / 2 := by
  rw [sublevelFlowMap_value (hf := hf) (hv := hv) (hsupp := hsupp) (hρ' := hρ')
    (hr2 := hr2) (hdf := hdf) (hrate := hrate) (hτdeep := hτdeep) (hLle := hLle)
    (hLdeep := hLdeep) (hLstrict := hLstrict) hx]
  exact hLle (f x) hx

theorem sublevelFlowMap_boundary {τ : ℝ → ℝ}
    (hτdeep : ∀ t ≤ c - ε - δ + ρ', τ t = 0)
    (hLle : ∀ t ≤ c - ε, t - τ t ≤ c + r ^ 2 / 2)
    (hLdeep : ∀ t ≤ c - ε - δ, t - τ t = t)
    (hLstrict : StrictMono (fun t => t - τ t))
    (hLtop : (c - ε) - τ (c - ε) = c + r ^ 2 / 2)
    {x : M} (hx : f x = c - ε) :
    f (sublevelFlowMap v hv hsupp τ f x) = c + r ^ 2 / 2 := by
  rw [sublevelFlowMap_value (hf := hf) (hv := hv) (hsupp := hsupp) (hρ' := hρ')
    (hr2 := hr2) (hdf := hdf) (hrate := hrate) (hτdeep := hτdeep) (hLle := hLle)
    (hLdeep := hLdeep) (hLstrict := hLstrict) (le_of_eq hx)]
  rw [hx, hLtop]

theorem sublevelFlowMap_strict {τ : ℝ → ℝ}
    (hτdeep : ∀ t ≤ c - ε - δ + ρ', τ t = 0)
    (hLle : ∀ t ≤ c - ε, t - τ t ≤ c + r ^ 2 / 2)
    (hLdeep : ∀ t ≤ c - ε - δ, t - τ t = t)
    (hLstrict : StrictMono (fun t => t - τ t))
    (hLtop : (c - ε) - τ (c - ε) = c + r ^ 2 / 2)
    {x : M} (hx : f x < c - ε) :
    f (sublevelFlowMap v hv hsupp τ f x) < c + r ^ 2 / 2 := by
  rw [sublevelFlowMap_value (hf := hf) (hv := hv) (hsupp := hsupp) (hρ' := hρ')
    (hr2 := hr2) (hdf := hdf) (hrate := hrate) (hτdeep := hτdeep) (hLle := hLle)
    (hLdeep := hLdeep) (hLstrict := hLstrict) (le_of_lt hx)]
  exact (hLstrict hx).trans_eq hLtop

omit hr2 in
theorem sublevelFlowMapInverse_value {τ s : ℝ → ℝ}
    (hτdeep : ∀ t ≤ c - ε - δ + ρ', τ t = 0)
    (hLdeep : ∀ t ≤ c - ε - δ, t - τ t = t)
    (hLstrict : StrictMono (fun t => t - τ t))
    (hs_left : ∀ t, s (t - τ t) = t)
    (hs_right : ∀ u, s u - τ (s u) = u)
    (hLge : ∀ t, t ≤ t - τ t)
    {y : M} (hy : f y ≤ c + r ^ 2 / 2) :
    f (sublevelFlowMapInverse v hv hsupp f s y) = s (f y) := by
  by_cases hdeep : f y ≤ c - ε - δ + ρ'
  · have hτ0 : τ (f y) = 0 := hτdeep (f y) hdeep
    have hs : s (f y) = f y := by
      have := hs_left (f y)
      simpa [hτ0] using this
    dsimp [sublevelFlowMapInverse]
    rw [hs, sub_self, curveAt_zero]
  · have hlt : c - ε - δ < f y := by linarith
    have hy_strip : f y ∈ Set.Icc (c - ε - δ) (c + r ^ 2 / 2) := by
      constructor
      · exact le_of_lt hlt
      · exact hy
    have hslow : c - ε - δ ≤ s (f y) := by
      rw [← hLstrict.le_iff_le]
      rw [hLdeep (c - ε - δ) le_rfl, hs_right]
      exact le_of_lt hlt
    have hsle : s (f y) ≤ f y := by
      have h := hs_right (f y)
      have hge := hLge (s (f y))
      linarith
    have ht : f y - (c + r ^ 2 / 2) ≤ f y - s (f y) := by linarith
    have ht' : f y - s (f y) ≤ f y - (c - ε - δ) := by linarith
    have hmain := flow_value_of_timeProfile (m := m) (H := H) (M := M) (I := I)
      (η := δ) hf hv hsupp hdf hrate hy_strip ht ht'
    dsimp [sublevelFlowMapInverse]
    rw [hmain]
    ring

omit hr2 in
theorem sublevelFlowMapInverse_mem_lower {τ s : ℝ → ℝ}
    (hτdeep : ∀ t ≤ c - ε - δ + ρ', τ t = 0)
    (hLdeep : ∀ t ≤ c - ε - δ, t - τ t = t)
    (hLstrict : StrictMono (fun t => t - τ t))
    (hLge : ∀ t, t ≤ t - τ t)
    (hs_left : ∀ t, s (t - τ t) = t)
    (hs_right : ∀ u, s u - τ (s u) = u)
    (hs_le : ∀ u ≤ c + r ^ 2 / 2, s u ≤ c - ε)
    {y : M} (hy : f y ≤ c + r ^ 2 / 2) :
    f (sublevelFlowMapInverse v hv hsupp f s y) ≤ c - ε := by
  rw [sublevelFlowMapInverse_value (hf := hf) (hv := hv) (hsupp := hsupp)
    (hρ' := hρ') (hdf := hdf) (hrate := hrate)
    (hτdeep := hτdeep) (hLdeep := hLdeep) (hLstrict := hLstrict)
    (hs_left := hs_left) (hs_right := hs_right) (hLge := hLge) hy]
  exact hs_le (f y) hy

omit hr2 in
theorem sublevelFlowMapInverse_boundary {τ s : ℝ → ℝ}
    (hτdeep : ∀ t ≤ c - ε - δ + ρ', τ t = 0)
    (hLdeep : ∀ t ≤ c - ε - δ, t - τ t = t)
    (hLstrict : StrictMono (fun t => t - τ t))
    (hLge : ∀ t, t ≤ t - τ t)
    (hLtop : (c - ε) - τ (c - ε) = c + r ^ 2 / 2)
    (hs_left : ∀ t, s (t - τ t) = t)
    (hs_right : ∀ u, s u - τ (s u) = u)
    {y : M} (hy : f y = c + r ^ 2 / 2) :
    f (sublevelFlowMapInverse v hv hsupp f s y) = c - ε := by
  rw [sublevelFlowMapInverse_value (hf := hf) (hv := hv) (hsupp := hsupp)
    (hρ' := hρ') (hdf := hdf) (hrate := hrate)
    (hτdeep := hτdeep) (hLdeep := hLdeep) (hLstrict := hLstrict)
    (hs_left := hs_left) (hs_right := hs_right) (hLge := hLge) (le_of_eq hy)]
  apply hLstrict.injective
  change s (f y) - τ (s (f y)) = (c - ε) - τ (c - ε)
  rw [hs_right, hLtop]
  exact hy

omit hr2 in
theorem sublevelFlowMapInverse_strict {τ s : ℝ → ℝ}
    (hτdeep : ∀ t ≤ c - ε - δ + ρ', τ t = 0)
    (hLdeep : ∀ t ≤ c - ε - δ, t - τ t = t)
    (hLstrict : StrictMono (fun t => t - τ t))
    (hLge : ∀ t, t ≤ t - τ t)
    (hLtop : (c - ε) - τ (c - ε) = c + r ^ 2 / 2)
    (hs_left : ∀ t, s (t - τ t) = t)
    (hs_right : ∀ u, s u - τ (s u) = u)
    {y : M} (hy : f y < c + r ^ 2 / 2) :
    f (sublevelFlowMapInverse v hv hsupp f s y) < c - ε := by
  rw [sublevelFlowMapInverse_value (hf := hf) (hv := hv) (hsupp := hsupp)
    (hρ' := hρ') (hdf := hdf) (hrate := hrate)
    (hτdeep := hτdeep) (hLdeep := hLdeep) (hLstrict := hLstrict)
    (hs_left := hs_left) (hs_right := hs_right) (hLge := hLge) (le_of_lt hy)]
  exact (hLstrict.lt_iff_lt).mp (by
    change s (f y) - τ (s (f y)) < (c - ε) - τ (c - ε)
    rw [hs_right, hLtop]
    exact hy)


theorem sublevelFlowMapInverse_left_inv {τ s : ℝ → ℝ}
    (hτdeep : ∀ t ≤ c - ε - δ + ρ', τ t = 0)
    (hLle : ∀ t ≤ c - ε, t - τ t ≤ c + r ^ 2 / 2)
    (hLdeep : ∀ t ≤ c - ε - δ, t - τ t = t)
    (hLstrict : StrictMono (fun t => t - τ t))
    (hs_left : ∀ t, s (t - τ t) = t)
    {x : M} (hx : f x ≤ c - ε) :
    sublevelFlowMapInverse v hv hsupp f s (sublevelFlowMap v hv hsupp τ f x) = x := by
  let hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
    exists_globalIntegralCurve_of_compactSupport v hv hsupp
  have hval := sublevelFlowMap_value (hf := hf) (hv := hv) (hsupp := hsupp)
    (hρ' := hρ') (hr2 := hr2) (hdf := hdf) (hrate := hrate)
    (hτdeep := hτdeep) (hLle := hLle) (hLdeep := hLdeep) (hLstrict := hLstrict) hx
  have hsval : s (f (sublevelFlowMap v hv hsupp τ f x)) = f x := by
    rw [hval]
    exact hs_left (f x)
  have htime : f (sublevelFlowMap v hv hsupp τ f x) - f x = -τ (f x) := by
    rw [hval]
    ring
  dsimp [sublevelFlowMapInverse]
  rw [hsval, htime]
  dsimp [sublevelFlowMap]
  have hv1 : CMDiff 1 (fun x : M => (⟨x, v x⟩ : TangentBundle I M)) :=
    hv.of_le (by norm_num)
  calc
    curveAt v hcomplete (curveAt v hcomplete x (τ (f x))) (-τ (f x)) =
        curveAt v hcomplete x (τ (f x) + -τ (f x)) :=
      (curveAt_add v hv1 hcomplete x (τ (f x)) (-τ (f x))).symm
    _ = curveAt v hcomplete x 0 := by ring_nf
    _ = x := curveAt_zero v hcomplete x

omit hr2 in
theorem sublevelFlowMap_left_inv {τ s : ℝ → ℝ}
    (hτdeep : ∀ t ≤ c - ε - δ + ρ', τ t = 0)
    (hLdeep : ∀ t ≤ c - ε - δ, t - τ t = t)
    (hLstrict : StrictMono (fun t => t - τ t))
    (hs_left : ∀ t, s (t - τ t) = t)
    (hs_right : ∀ u, s u - τ (s u) = u)
    (hLge : ∀ t, t ≤ t - τ t)
    {y : M} (hy : f y ≤ c + r ^ 2 / 2) :
    sublevelFlowMap v hv hsupp τ f (sublevelFlowMapInverse v hv hsupp f s y) = y := by
  let hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
    exists_globalIntegralCurve_of_compactSupport v hv hsupp
  have hval := sublevelFlowMapInverse_value (hf := hf) (hv := hv) (hsupp := hsupp)
    (hρ' := hρ') (hdf := hdf) (hrate := hrate)
    (hτdeep := hτdeep) (hLdeep := hLdeep) (hLstrict := hLstrict)
    (hs_left := hs_left) (hs_right := hs_right) (hLge := hLge) hy
  let t : ℝ := f y - s (f y)
  have hG : sublevelFlowMapInverse v hv hsupp f s y = curveAt v hcomplete y t := rfl
  have hval' : f (curveAt v hcomplete y t) = s (f y) := by
    simpa [hG] using hval
  have htime : τ (s (f y)) = -t := by
    have h := hs_right (f y)
    dsimp [t]
    linarith
  dsimp [sublevelFlowMap]
  rw [hG, hval', htime]
  have hv1 : CMDiff 1 (fun x : M => (⟨x, v x⟩ : TangentBundle I M)) :=
    hv.of_le (by norm_num)
  calc
    curveAt v hcomplete (curveAt v hcomplete y t) (-t) =
        curveAt v hcomplete y (t + -t) :=
      (curveAt_add v hv1 hcomplete y t (-t)).symm
    _ = curveAt v hcomplete y 0 := by ring_nf
    _ = y := curveAt_zero v hcomplete y


omit hf hdf hrate in
noncomputable def exists_diffeomorph_sublevel_of_flow {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) f)
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) (⊤ : ℕ∞)
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    {c ε r δ ρ' : ℝ} (hρ' : 0 < ρ') (hr2 : r ^ 2 = 2 * ε)
    (hdf : ∀ x ∈ f ⁻¹' Set.Icc (c - ε - δ) (c + r ^ 2 / 2),
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) = -1)
    (hrate : ∀ x,
      -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ∧
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (v x)) ≤ 0)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ (⊤ : ℕ∞) τ)
    (hτdeep : ∀ t ≤ c - ε - δ + ρ', τ t = 0)
    (hLstrict : StrictMono (fun t => t - τ t))
    (hLtop : (c - ε) - τ (c - ε) = c + r ^ 2 / 2)
    (hLle : ∀ t ≤ c - ε, t - τ t ≤ c + r ^ 2 / 2)
    (hLdeep : ∀ t ≤ c - ε - δ, t - τ t = t)
    (hLge : ∀ t, t ≤ t - τ t)
    {s : ℝ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) s)
    (hs_left : ∀ t, s (t - τ t) = t)
    (hs_right : ∀ u, s u - τ (s u) = u)
    (hs_le : ∀ u ≤ c + r ^ 2 / 2, s u ≤ c - ε)
    (hreg₁ : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    (hreg₂ : ∀ x : M, f x = c + r ^ 2 / 2 → ¬ IsCriticalPointAt I f x) :
    @Diffeomorph ℝ _ (MorseModel (m + 1)) _ _ (MorseModel (m + 1)) _ _
      (MorseHalfSpace m) _ (MorseHalfSpace m) _ (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m)
      (SublevelSpace f (c - ε)) _ (manifoldSublevelChartedSpace I f (c - ε) hf hreg₁)
      (SublevelSpace f (c + r ^ 2 / 2)) _
      (manifoldSublevelChartedSpace I f (c + r ^ 2 / 2) hf hreg₂)
      (⊤ : ℕ∞) := by
  letI : ChartedSpace (MorseHalfSpace m) (SublevelSpace f (c - ε)) :=
    manifoldSublevelChartedSpace I f (c - ε) hf hreg₁
  letI : ChartedSpace (MorseHalfSpace m) (SublevelSpace f (c + r ^ 2 / 2)) :=
    manifoldSublevelChartedSpace I f (c + r ^ 2 / 2) hf hreg₂
  let hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
    exists_globalIntegralCurve_of_compactSupport v hv hsupp
  let F : M → M := sublevelFlowMap v hv hsupp τ f
  let G : M → M := sublevelFlowMapInverse v hv hsupp f s
  have hFsm : ContMDiff I I (⊤ : ℕ∞) F := by
    have hτsm : ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (fun x : M => τ (f x)) := by
      simpa [Function.comp_def] using hτ.contMDiff.comp hf
    have hjoint := contMDiff_globalFlow_joint_of_compactSupport v hv hsupp
    have hpair : ContMDiff I (𝓘(ℝ, ℝ).prod I) (⊤ : ℕ∞)
        (fun x : M => (τ (f x), x)) :=
      hτsm.prodMk (contMDiff_id : ContMDiff I I (⊤ : ℕ∞) (fun x : M => x))
    have hcomp := hjoint.comp hpair
    change ContMDiff I I (⊤ : ℕ∞) (fun x : M => curveAt v hcomplete x (τ (f x)))
    simpa [hcomplete, Function.comp_def] using hcomp
  have hGsm : ContMDiff I I (⊤ : ℕ∞) G := by
    have hssm : ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (fun y : M => s (f y)) := by
      simpa [Function.comp_def] using hs.contMDiff.comp hf
    have hjoint := contMDiff_globalFlow_joint_of_compactSupport v hv hsupp
    have hpair : ContMDiff I (𝓘(ℝ, ℝ).prod I) (⊤ : ℕ∞)
        (fun y : M => (f y - s (f y), y)) := by
      exact (hf.sub hssm).prodMk (contMDiff_id : ContMDiff I I (⊤ : ℕ∞) (fun y : M => y))
    have hcomp := hjoint.comp hpair
    change ContMDiff I I (⊤ : ℕ∞) (fun y : M => curveAt v hcomplete y (f y - s (f y)))
    simpa [hcomplete, Function.comp_def] using hcomp
  have hFmap : ∀ x : M, f x ≤ c - ε → f (F x) ≤ c + r ^ 2 / 2 := by
    intro x hx
    exact sublevelFlowMap_mem_upper (hf := hf) (hv := hv) (hsupp := hsupp)
      (hρ' := hρ') (hr2 := hr2) (hdf := hdf) (hrate := hrate)
      (hτdeep := hτdeep) (hLle := hLle) (hLdeep := hLdeep) (hLstrict := hLstrict) hx
  have hFbnd : ∀ x : M, f x = c - ε → f (F x) = c + r ^ 2 / 2 := by
    intro x hx
    exact sublevelFlowMap_boundary (hf := hf) (hv := hv) (hsupp := hsupp)
      (hρ' := hρ') (hr2 := hr2) (hdf := hdf) (hrate := hrate)
      (hτdeep := hτdeep) (hLle := hLle) (hLdeep := hLdeep) (hLstrict := hLstrict)
      (hLtop := hLtop) hx
  have hFstrict : ∀ x : M, f x < c - ε → f (F x) < c + r ^ 2 / 2 := by
    intro x hx
    exact sublevelFlowMap_strict (hf := hf) (hv := hv) (hsupp := hsupp)
      (hρ' := hρ') (hr2 := hr2) (hdf := hdf) (hrate := hrate)
      (hτdeep := hτdeep) (hLle := hLle) (hLdeep := hLdeep) (hLstrict := hLstrict)
      (hLtop := hLtop) hx
  have hGmap : ∀ y : M, f y ≤ c + r ^ 2 / 2 → f (G y) ≤ c - ε := by
    intro y hy
    exact sublevelFlowMapInverse_mem_lower (hf := hf) (hv := hv) (hsupp := hsupp)
      (hρ' := hρ') (hdf := hdf) (hrate := hrate)
      (hτdeep := hτdeep) (hLdeep := hLdeep) (hLstrict := hLstrict) (hLge := hLge)
      (hs_left := hs_left) (hs_right := hs_right) (hs_le := hs_le) hy
  have hGbnd : ∀ y : M, f y = c + r ^ 2 / 2 → f (G y) = c - ε := by
    intro y hy
    exact sublevelFlowMapInverse_boundary (hf := hf) (hv := hv) (hsupp := hsupp)
      (hρ' := hρ') (hdf := hdf) (hrate := hrate)
      (hτdeep := hτdeep) (hLdeep := hLdeep) (hLstrict := hLstrict) (hLge := hLge)
      (hLtop := hLtop) (hs_left := hs_left) (hs_right := hs_right) hy
  have hGstrict : ∀ y : M, f y < c + r ^ 2 / 2 → f (G y) < c - ε := by
    intro y hy
    exact sublevelFlowMapInverse_strict (hf := hf) (hv := hv) (hsupp := hsupp)
      (hρ' := hρ') (hdf := hdf) (hrate := hrate)
      (hτdeep := hτdeep) (hLdeep := hLdeep) (hLstrict := hLstrict) (hLge := hLge)
      (hLtop := hLtop) (hs_left := hs_left) (hs_right := hs_right) hy
  let toFun : SublevelSpace f (c - ε) → SublevelSpace f (c + r ^ 2 / 2) :=
    fun x => ⟨F x, hFmap x.1 x.2⟩
  let invFun : SublevelSpace f (c + r ^ 2 / 2) → SublevelSpace f (c - ε) :=
    fun y => ⟨G y, hGmap y.1 y.2⟩
  let e : SublevelSpace f (c - ε) ≃ SublevelSpace f (c + r ^ 2 / 2) := by
    refine { toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }
    · intro x
      apply Subtype.ext
      exact sublevelFlowMapInverse_left_inv (hf := hf) (hv := hv) (hsupp := hsupp)
        (hρ' := hρ') (hr2 := hr2) (hdf := hdf) (hrate := hrate)
        (hτdeep := hτdeep) (hLle := hLle) (hLdeep := hLdeep) (hLstrict := hLstrict)
        (hs_left := hs_left) x.2
    · intro y
      apply Subtype.ext
      exact sublevelFlowMap_left_inv (hf := hf) (hv := hv) (hsupp := hsupp)
        (hρ' := hρ') (hdf := hdf) (hrate := hrate)
        (hτdeep := hτdeep) (hLdeep := hLdeep) (hLstrict := hLstrict)
        (hs_left := hs_left) (hs_right := hs_right) (hLge := hLge) y.2
  refine { toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · change ContMDiff (morseModelWithCornersHalfSpace m) (morseModelWithCornersHalfSpace m)
      (⊤ : ℕ∞) (fun x : SublevelSpace f (c - ε) => (⟨F x.1, hFmap x.1 x.2⟩ :
        SublevelSpace f (c + r ^ 2 / 2)))
    exact contMDiff_manifoldSublevelMap (I := I) f f (c - ε) (c + r ^ 2 / 2) hf hf
      hreg₁ hreg₂ F hFsm hFmap hFbnd hFstrict
  · change ContMDiff (morseModelWithCornersHalfSpace m) (morseModelWithCornersHalfSpace m)
      (⊤ : ℕ∞) (fun y : SublevelSpace f (c + r ^ 2 / 2) => (⟨G y.1, hGmap y.1 y.2⟩ :
        SublevelSpace f (c - ε)))
    exact contMDiff_manifoldSublevelMap (I := I) f f (c + r ^ 2 / 2) (c - ε) hf hf
      hreg₂ hreg₁ G hGsm hGmap hGbnd hGstrict

end DifferentialGeometry.Analysis
