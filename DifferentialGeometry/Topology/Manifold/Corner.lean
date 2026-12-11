module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Topology.Manifold

section TraceSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def chartLine (I : ModelWithCorners ℝ E H) (x : M) (v : E) (t : ℝ) : M :=
  (extChartAt I x).symm (extChartAt I x x + t • v)

def mderivR (I : ModelWithCorners ℝ E H) (f : M → ℝ) (x : M) : E →L[ℝ] ℝ :=
  mfderiv I 𝓘(ℝ, ℝ) f x

def dirDeriv (I : ModelWithCorners ℝ E H) (f : M → ℝ) (x : M) (v : E) : ℝ :=
  mderivR I f x v

theorem tendsto_chartLine (x : M) (v : E) :
    Tendsto (chartLine I x v) (𝓝 0) (𝓝 x) := by
  have h2 : Tendsto (fun t : ℝ => extChartAt I x x + t • v) (𝓝 0) (𝓝 (extChartAt I x x)) := by
    have hc : Continuous (fun t : ℝ => extChartAt I x x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using hc.tendsto 0
  have h := (continuousAt_extChartAt_symm (I := I) x).tendsto.comp h2
  rwa [extChartAt_to_inv] at h

theorem eventually_lt_chartLine {x : M} (hx : I.IsInteriorPoint x) (v : E) {f : M → ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hv : dirDeriv I f x v < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f (chartLine I x v t) < f x := by
  have hfd : HasFDerivWithinAt (writtenInExtChartAt I 𝓘(ℝ, ℝ) x f) (mfderiv I 𝓘(ℝ, ℝ) f x)
      (range I) (extChartAt I x x) := hf.hasMFDerivAt.2
  have hfd' := hfd.hasFDerivAt (mem_interior_iff_mem_nhds.1 hx)
  have hline : HasDerivAt (fun t : ℝ => extChartAt I x x + t • v) v 0 := by
    have h1 := HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) v
    have h2 := HasDerivAt.const_add (extChartAt I x x) h1
    simpa using h2
  have hcomp : HasDerivAt
      (fun t : ℝ => writtenInExtChartAt I 𝓘(ℝ, ℝ) x f (extChartAt I x x + t • v))
      (dirDeriv I f x v) 0 := by
    have hfd'' : HasFDerivAt (writtenInExtChartAt I 𝓘(ℝ, ℝ) x f) (mfderiv I 𝓘(ℝ, ℝ) f x)
        (extChartAt I x x + (0 : ℝ) • v) := by simpa using hfd'
    exact hfd''.comp_hasDerivAt (0 : ℝ) hline
  have hslope := hcomp.tendsto_slope_zero_right
  have hev := hslope (Iio_mem_nhds hv)
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
  simp only [mem_preimage, mem_Iio, zero_add, zero_smul, add_zero, smul_eq_mul] at ht
  have hw : ∀ y, writtenInExtChartAt I 𝓘(ℝ, ℝ) x f y = f ((extChartAt I x).symm y) := by
    intro y
    simp [writtenInExtChartAt]
  rw [hw, hw, extChartAt_to_inv] at ht
  have htpos' : (0 : ℝ) < t := htpos
  unfold chartLine
  have : f ((extChartAt I x).symm (extChartAt I x x + t • v)) - f x < 0 := by
    by_contra hcon
    push Not at hcon
    have := mul_nonneg (inv_nonneg.2 htpos'.le) hcon
    linarith
  linarith

theorem dirDeriv_add_smul (f : M → ℝ) (x : M) (v w : E) (s : ℝ) :
    dirDeriv I f x (v + s • w) = dirDeriv I f x v + s * dirDeriv I f x w := by
  unfold dirDeriv
  rw [map_add, map_smul, smul_eq_mul]

theorem dirDeriv_neg (f : M → ℝ) (x : M) (v : E) :
    dirDeriv I f x (-v) = -dirDeriv I f x v := by
  unfold dirDeriv
  rw [map_neg]

theorem exists_dirDeriv_neg {f : M → ℝ} {x : M} (hf : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ w : E, dirDeriv I f x w < 0 := by
  by_contra hcon
  push Not at hcon
  have hz : ∀ u : E, dirDeriv I f x u = 0 := by
    intro u
    have h1 := hcon u
    have h2 := hcon (-u)
    rw [dirDeriv_neg] at h2
    linarith
  apply hf
  ext u
  exact hz u

theorem eventually_chartLine_mem {x : M} (hx : I.IsInteriorPoint x) {ι : Type*}
    (L : Finset ι) (f : ι → M → ℝ) (hfd : ∀ g ∈ L, MDifferentiableAt I 𝓘(ℝ, ℝ) (f g) x)
    (hf0 : ∀ g ∈ L, f g x = 0) {v : E} (hv : ∀ g ∈ L, dirDeriv I (f g) x v < 0)
    {S : Set M} (hS : ∀ᶠ y in 𝓝 x, (∀ g ∈ L, f g y < 0) → y ∈ S) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), chartLine I x v t ∈ S := by
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ g ∈ L, f g (chartLine I x v t) < 0 := by
    rw [Filter.eventually_all_finset]
    intro g hg
    have h := eventually_lt_chartLine hx v (hfd g hg) (hv g hg)
    rw [hf0 g hg] at h
    exact h
  have h2 := ((tendsto_chartLine (I := I) x v).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).eventually hS
  filter_upwards [h1, h2] with t ht1 ht2 using ht2 ht1

theorem eventually_chartLine_mem_one {x : M} (hx : I.IsInteriorPoint x) {b : M → ℝ}
    (hb : MDifferentiableAt I 𝓘(ℝ, ℝ) b x) (hb0 : b x = 0) {v : E}
    (hv : dirDeriv I b x v < 0) {S : Set M} (hS : ∀ᶠ y in 𝓝 x, b y < 0 → y ∈ S) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), chartLine I x v t ∈ S := by
  have h1 := eventually_lt_chartLine hx v hb hv
  rw [hb0] at h1
  have h2 := ((tendsto_chartLine (I := I) x v).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).eventually hS
  filter_upwards [h1, h2] with t ht1 ht2 using ht2 ht1

theorem false_of_three_sides {x : M} (hx : I.IsInteriorPoint x) {ι : Type*} (L : Finset ι)
    (ψ : ι → M → ℝ) (hψd : ∀ g ∈ L, MDifferentiableAt I 𝓘(ℝ, ℝ) (ψ g) x)
    (hψ0 : ∀ g ∈ L, ψ g x = 0) {v₀ : E} (hv₀ : ∀ g ∈ L, dirDeriv I (ψ g) x v₀ < 0)
    {a a' : M → ℝ} (had : MDifferentiableAt I 𝓘(ℝ, ℝ) a x) (ha0 : a x = 0)
    (hda : mfderiv I 𝓘(ℝ, ℝ) a x ≠ 0) (had' : MDifferentiableAt I 𝓘(ℝ, ℝ) a' x)
    (ha0' : a' x = 0) (hda' : mfderiv I 𝓘(ℝ, ℝ) a' x ≠ 0) {R A A' : Set M}
    (hR : ∀ᶠ y in 𝓝 x, (∀ g ∈ L, ψ g y < 0) → y ∈ R)
    (hA : ∀ᶠ y in 𝓝 x, a y < 0 → y ∈ A) (hA' : ∀ᶠ y in 𝓝 x, a' y < 0 → y ∈ A')
    (hRA : Disjoint R A) (hRA' : Disjoint R A') (hAA' : Disjoint A A') : False := by
  have hcone : ∀ {b : M → ℝ} {B : Set M}, MDifferentiableAt I 𝓘(ℝ, ℝ) b x → b x = 0 →
      (∀ᶠ y in 𝓝 x, b y < 0 → y ∈ B) → Disjoint R B → ∀ v : E,
      (∀ g ∈ L, dirDeriv I (ψ g) x v < 0) → 0 ≤ dirDeriv I b x v := by
    intro b B hb hb0 hB hRB v hv
    by_contra hneg
    push Not at hneg
    obtain ⟨t, ht1, ht2⟩ := ((eventually_chartLine_mem hx L ψ hψd hψ0 hv hR).and
      (eventually_chartLine_mem_one hx hb hb0 hneg hB)).exists
    exact Set.disjoint_left.1 hRB ht1 ht2
  have hpos : ∀ {b : M → ℝ} {B : Set M}, MDifferentiableAt I 𝓘(ℝ, ℝ) b x → b x = 0 →
      mfderiv I 𝓘(ℝ, ℝ) b x ≠ 0 → (∀ᶠ y in 𝓝 x, b y < 0 → y ∈ B) → Disjoint R B →
      0 < dirDeriv I b x v₀ := by
    intro b B hb hb0 hbd hB hRB
    obtain ⟨w, hw⟩ := exists_dirDeriv_neg hbd
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ g ∈ L, dirDeriv I (ψ g) x (v₀ + s • w) < 0 := by
      rw [Filter.eventually_all_finset]
      intro g hg
      have hc : Continuous fun s : ℝ => dirDeriv I (ψ g) x (v₀ + s • w) := by
        simp only [dirDeriv_add_smul]
        exact continuous_const.add (continuous_id.mul continuous_const)
      refine hc.continuousAt.eventually_lt continuousAt_const ?_
      simpa using hv₀ g hg
    have hev' : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ g ∈ L, dirDeriv I (ψ g) x (v₀ + s • w) < 0 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hev
    obtain ⟨s, hs, hspos⟩ := (hev'.and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
    have h := hcone hb hb0 hB hRB _ hs
    rw [dirDeriv_add_smul] at h
    have hspos' : (0 : ℝ) < s := hspos
    nlinarith
  have hp := hpos had ha0 hda hA hRA
  have hp' := hpos had' ha0' hda' hA' hRA'
  have hn : dirDeriv I a x (-v₀) < 0 := by rw [dirDeriv_neg]; linarith
  have hn' : dirDeriv I a' x (-v₀) < 0 := by rw [dirDeriv_neg]; linarith
  obtain ⟨t, ht1, ht2⟩ := ((eventually_chartLine_mem_one hx had ha0 hn hA).and
    (eventually_chartLine_mem_one hx had' ha0' hn' hA')).exists
  exact Set.disjoint_left.1 hAA' ht1 ht2

theorem eventually_neg_of_hasFDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} {ℓ : F →L[ℝ] ℝ} {p : F} (hg : HasFDerivAt g ℓ p) (hg0 : g p = 0) {v : F}
    (hv : ℓ v < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (p + t • v) < 0 := by
  have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    have h1 := HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) v
    have h2 := HasDerivAt.const_add p h1
    simpa using h2
  have hcomp : HasDerivAt (fun t : ℝ => g (p + t • v)) (ℓ v) 0 := by
    have hg' : HasFDerivAt g ℓ (p + (0 : ℝ) • v) := by simpa using hg
    exact hg'.comp_hasDerivAt (0 : ℝ) hline
  have hslope := hcomp.tendsto_slope_zero_right
  filter_upwards [hslope (Iio_mem_nhds hv), self_mem_nhdsWithin] with t ht htpos
  simp only [mem_preimage, mem_Iio, zero_add, zero_smul, add_zero, smul_eq_mul, hg0,
    sub_zero] at ht
  have htpos' : (0 : ℝ) < t := htpos
  by_contra hcon
  push Not at hcon
  have := mul_nonneg (inv_nonneg.2 htpos'.le) hcon
  linarith

theorem apply_eq_basis (ℓ : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) :
    ℓ v = v.1 * ℓ (1, 0) + v.2 * ℓ (0, 1) := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem not_eventually_iff_quadrant_of_hasFDerivAt {g : ℝ × ℝ → ℝ} {ℓ : ℝ × ℝ →L[ℝ] ℝ}
    (hg : HasFDerivAt g ℓ 0) (hg0 : g 0 = 0) (hℓ : ℓ ≠ 0) :
    ¬ ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), (g q ≤ 0 ↔ 0 ≤ q.1 ∧ 0 ≤ q.2) := by
  intro hQ
  have hray : ∀ v : ℝ × ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (g (t • v) ≤ 0 ↔ 0 ≤ (t • v).1 ∧ 0 ≤ (t • v).2) := by
    intro v
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact ht.eventually hQ
  have hneg : ∀ v : ℝ × ℝ, ℓ v < 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), g (t • v) < 0 := by
    intro v hv
    simpa using eventually_neg_of_hasFDerivAt hg hg0 hv
  have hpos : ∀ v : ℝ × ℝ, 0 < ℓ v → ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g (t • v) := by
    intro v hv
    have h := eventually_neg_of_hasFDerivAt hg.neg (by simp [hg0]) (v := v)
      (by simpa using hv)
    filter_upwards [h] with t ht
    simp only [zero_add, Pi.neg_apply] at ht
    linarith
  have hin : ∀ v : ℝ × ℝ, ℓ v < 0 → 0 ≤ v.1 ∧ 0 ≤ v.2 := by
    intro v hv
    obtain ⟨t, h1, h2, ht⟩ := ((hneg v hv).and ((hray v).and self_mem_nhdsWithin)).exists
    have htpos : (0 : ℝ) < t := ht
    have h3 := h2.1 h1.le
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h3
    exact ⟨nonneg_of_mul_nonneg_right h3.1 htpos, nonneg_of_mul_nonneg_right h3.2 htpos⟩
  have hout : ∀ v : ℝ × ℝ, 0 < ℓ v → ¬ (0 ≤ v.1 ∧ 0 ≤ v.2) := by
    intro v hv hvq
    obtain ⟨t, h1, h2, ht⟩ := ((hpos v hv).and ((hray v).and self_mem_nhdsWithin)).exists
    have htpos : (0 : ℝ) < t := ht
    have h3 : 0 ≤ (t • v).1 ∧ 0 ≤ (t • v).2 := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact ⟨mul_nonneg htpos.le hvq.1, mul_nonneg htpos.le hvq.2⟩
    have := h2.2 h3
    linarith
  set α := ℓ (1, 0)
  set β := ℓ (0, 1)
  have hab : β ≤ α := by
    by_contra hcon
    push Not at hcon
    have h := hin (1, -1) (by rw [apply_eq_basis]; simp; linarith)
    norm_num at h
  have hba : α ≤ β := by
    by_contra hcon
    push Not at hcon
    have h := hin (-1, 1) (by rw [apply_eq_basis]; simp; linarith)
    norm_num at h
  have hα : α ≤ 0 := by
    by_contra hcon
    push Not at hcon
    exact hout (1, 1) (by rw [apply_eq_basis]; simp; linarith) (by norm_num)
  have hα' : α ≠ 0 := by
    intro h0
    apply hℓ
    refine ContinuousLinearMap.ext fun v => ?_
    rw [apply_eq_basis]
    simp only [zero_apply]
    have hβ0 : β = 0 := by linarith
    change v.1 * α + v.2 * β = 0
    rw [h0, hβ0]
    ring
  have h := hin (2, -1) (by
    rw [apply_eq_basis]
    have : α < 0 := lt_of_le_of_ne hα hα'
    simp only
    linarith)
  norm_num at h

end TraceSign

theorem false_of_single_label_at_corner
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    {C : Set M} {x : M} {U : TopologicalSpace.Opens M} {φ : M → ℝ}
    (hxU : x ∈ U) (hφ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ U)
    (hφ0 : φ x = 0) (hdφ : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φ x ≠ 0)
    (hC : ∀ y ∈ U, y ∈ C ↔ φ y ≤ 0)
    {κ : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℝ × ℝ) M (ℝ × ℝ) ∞}
    (hxκ : x ∈ κ.source) (hκ0 : κ x = 0)
    (hquad : ∀ y ∈ κ.source, y ∈ C ↔ 0 ≤ (κ y).1 ∧ 0 ≤ (κ y).2) :
    False := by
  have htgt : (0 : ℝ × ℝ) ∈ κ.target := hκ0 ▸ κ.map_source hxκ
  have hsymm0 : κ.invFun 0 = x := by rw [← hκ0]; exact κ.left_inv hxκ
  let g : ℝ × ℝ → ℝ := fun q => φ (κ.invFun q)
  have hφat : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ x :=
    hφ.contMDiffAt (U.isOpen.mem_nhds hxU)
  have hsymmat : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ κ.invFun 0 :=
    (κ.contMDiffOn_invFun 0 htgt).contMDiffAt (κ.open_target.mem_nhds htgt)
  have hgat : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ g 0 := by
    have hφat' : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ (κ.invFun 0) := by
      rw [hsymm0]
      exact hφat
    exact hφat'.comp 0 hsymmat
  have hgd : DifferentiableAt ℝ g 0 :=
    mdifferentiableAt_iff_differentiableAt.1 (hgat.mdifferentiableAt (by decide))
  have hg0 : g 0 = 0 := by
    simp only [g, hsymm0, hφ0]
  have hgne : fderiv ℝ g 0 ≠ 0 := by
    intro h0
    apply hdφ
    have heq : φ =ᶠ[𝓝 x] g ∘ κ := by
      filter_upwards [κ.open_source.mem_nhds hxκ] with y hy
      simp only [g, Function.comp_apply]
      change φ y = φ (κ.toPartialEquiv.symm (κ.toPartialEquiv y))
      rw [κ.left_inv hy]
    have hκat : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) κ x :=
      κ.mdifferentiableAt (by decide) hxκ
    have hgat' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) g (κ x) := by
      rw [hκ0]
      exact hgat.mdifferentiableAt (by decide)
    rw [heq.mfderiv_eq, mfderiv_comp x hgat' hκat, hκ0, mfderiv_eq_fderiv, h0]
    rfl
  have hquad_ev : ∀ᶠ y in 𝓝 x, y ∈ C ↔ 0 ≤ (κ y).1 ∧ 0 ≤ (κ y).2 := by
    filter_upwards [κ.open_source.mem_nhds hxκ] with y hy
    exact hquad y hy
  have hsymm_cont : ContinuousAt κ.invFun 0 :=
    (κ.contMDiffOn_invFun.continuousOn).continuousAt (κ.open_target.mem_nhds htgt)
  have hsymm_tendsto : Tendsto κ.invFun (𝓝 0) (𝓝 x) := by
    rwa [ContinuousAt, hsymm0] at hsymm_cont
  have hquad' : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
      κ.invFun q ∈ C ↔ 0 ≤ q.1 ∧ 0 ≤ q.2 := by
    filter_upwards [hsymm_tendsto.eventually hquad_ev, κ.open_target.mem_nhds htgt]
      with q hq hqt
    rw [hq]
    change (0 ≤ (κ.toPartialEquiv (κ.toPartialEquiv.symm q)).1 ∧
      0 ≤ (κ.toPartialEquiv (κ.toPartialEquiv.symm q)).2) ↔ 0 ≤ q.1 ∧ 0 ≤ q.2
    rw [κ.right_inv hqt]
  have hQ : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
      g q ≤ 0 ↔ 0 ≤ q.1 ∧ 0 ≤ q.2 := by
    filter_upwards [hquad', hsymm_tendsto.eventually (U.isOpen.mem_nhds hxU)]
      with q hq hqU
    simpa only [g] using (hC (κ.invFun q) hqU).symm.trans hq
  exact not_eventually_iff_quadrant_of_hasFDerivAt hgd.hasFDerivAt hg0 hgne hQ

end DifferentialGeometry.Topology.Manifold
