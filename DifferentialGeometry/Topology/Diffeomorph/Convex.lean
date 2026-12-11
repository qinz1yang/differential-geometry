module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import DifferentialGeometry.Topology.Diffeomorph.Radial
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import DifferentialGeometry.Analysis.Convex.SmoothMaxAffine
public import DifferentialGeometry.Topology.Compactness.Nonvanishing

@[expose] public section

open Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Analysis.Convex

namespace Real

private theorem convex_neg_at_zero_neg_between {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hzero : f 0 < 0)
    {r s : ℝ} (hr : 0 < r) (hrs : r < s) (hfs : f s ≤ 0) : f r < 0 := by
  have hs : 0 < s := hr.trans hrs
  have htpos : 0 < r / s := div_pos hr hs
  have htlt : r / s < 1 := (div_lt_one hs).mpr hrs
  have h := hf.2 (Set.mem_univ 0) (Set.mem_univ s)
    (sub_pos.mpr htlt).le htpos.le (by ring : 1 - r / s + r / s = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ r hs.ne'] at h
  have hn := mul_neg_of_pos_of_neg (sub_pos.mpr htlt) hzero
  have hn' := mul_nonpos_of_nonneg_of_nonpos htpos.le hfs
  linarith

private theorem convex_neg_at_zero_unique_positive_root {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hzero : f 0 < 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hfa : f a = 0) (hfb : f b = 0) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hba
  · exact False.elim ((convex_neg_at_zero_neg_between hf hzero ha hab hfb.le).ne hfa)
  · exact hab
  · exact False.elim ((convex_neg_at_zero_neg_between hf hzero hb hba hfa.le).ne hfb)

private theorem convex_value_sub_le_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {c p : E} (hp : DifferentiableAt ℝ f p) :
    f p - f c ≤ fderiv ℝ f p (p - c) := by
  have hconv : ConvexOn ℝ Set.univ (f ∘ AffineMap.lineMap (k := ℝ) c p) := by
    simpa only [Set.preimage_univ] using hf.comp_affineMap (AffineMap.lineMap (k := ℝ) c p)
  have hd : HasFDerivAt f (fderiv ℝ f p) (AffineMap.lineMap (k := ℝ) c p (1 : ℝ)) := by
    simpa only [AffineMap.lineMap_apply_one] using hp.hasFDerivAt
  have hline := hd.comp_hasDerivAt 1 (AffineMap.hasDerivAt_lineMap (a := c) (b := p))
  have h := hconv.slope_le_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) hline
  simpa only [slope_def_field, Function.comp_apply, AffineMap.lineMap_apply_one,
    AffineMap.lineMap_apply_zero, sub_zero, div_one] using h

private theorem convex_sublevel_exists_unique_ray_root
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) (hc : Continuous f)
    (hb : Bornology.IsBounded {x : E | f x ≤ 0})
    {c v : E} (hneg : f c < 0) (hv : v ≠ 0) :
    ∃! r : ℝ, 0 < r ∧ f (r • v + c) = 0 := by
  obtain ⟨M, hM, hbound⟩ := hb.exists_pos_norm_lt
  let b : ℝ := (M + ‖c‖ + 1) / ‖v‖
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hbpos : 0 < b := div_pos (by positivity) hn
  have hfar : 0 < f (b • v + c) := by
    by_contra h
    have hp := hbound (b • v + c) (le_of_not_gt h)
    have hnorm : ‖b • v‖ ≤ ‖b • v + c‖ + ‖c‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (b • v + c) c
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hbpos] at hnorm
    have heq : b * ‖v‖ = M + ‖c‖ + 1 := div_mul_cancel₀ _ hn.ne'
    rw [heq] at hnorm
    linarith
  have hconv : ConvexOn ℝ univ (fun r : ℝ => f (r • v + c)) := by
    have h := hf.comp_affineMap (AffineMap.lineMap (k := ℝ) c (v + c))
    rw [preimage_univ] at h
    convert! h using 1
    funext r
    simp [AffineMap.lineMap_apply_module']
  have hzero : f ((0 : ℝ) • v + c) < 0 := by simpa only [zero_smul, zero_add] using hneg
  have hcont : Continuous (fun r : ℝ => f (r • v + c)) :=
    hc.comp ((continuous_id.smul continuous_const).add continuous_const)
  obtain ⟨r, hr, hroot⟩ := intermediate_value_Icc hbpos.le hcont.continuousOn
    ⟨hzero.le, hfar.le⟩
  have hrpos : 0 < r := by
    by_contra h
    have hrzero : r = 0 := le_antisymm (le_of_not_gt h) hr.1
    rw [hrzero] at hroot
    exact hzero.ne hroot
  refine ⟨r, ⟨hrpos, hroot⟩, ?_⟩
  intro s hs
  exact convex_neg_at_zero_unique_positive_root hconv hzero hs.1 hrpos hs.2 hroot

private theorem convex_ray_root_derivative_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) {c v : E} {r : ℝ} (hr : 0 < r)
    (hneg : f c < 0) (hroot : f (r • v + c) = 0)
    (hd : DifferentiableAt ℝ f (r • v + c)) :
    0 < fderiv ℝ f (r • v + c) v := by
  have h := convex_value_sub_le_fderiv hf hd (c := c)
  rw [hroot, add_sub_cancel_right, map_smul, smul_eq_mul] at h
  nlinarith

end Real

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def convexSublevelRadius (f : E → ℝ) (c v : E) : ℝ := by
  classical
  exact if h : ∃ r : ℝ, 0 < r ∧ f (r • v + c) = 0 then Classical.choose h else 0

private theorem convexSublevelRadius_spec {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) (hc : Continuous f)
    (hb : Bornology.IsBounded {x : E | f x ≤ 0})
    {c v : E} (hneg : f c < 0) (hv : v ≠ 0) :
    0 < convexSublevelRadius f c v ∧ f (convexSublevelRadius f c v • v + c) = 0 := by
  have hex := (convex_sublevel_exists_unique_ray_root hf hc hb hneg hv).exists
  rw [convexSublevelRadius, dite_eq_left hex]
  exact Classical.choose_spec hex

private theorem convexSublevelRadius_ray_convex {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) (c v : E) :
    ConvexOn ℝ univ (fun r : ℝ => f (r • v + c)) := by
  have h := hf.comp_affineMap (AffineMap.lineMap (k := ℝ) c (v + c))
  rw [preimage_univ] at h
  convert! h using 1
  funext r
  simp [AffineMap.lineMap_apply_module']

private theorem convexSublevelRadius_sublevel_iff {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) (hc : Continuous f)
    (hb : Bornology.IsBounded {x : E | f x ≤ 0})
    {c v : E} (hneg : f c < 0) (hv : v ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    f (r • v + c) ≤ 0 ↔ r ≤ convexSublevelRadius f c v := by
  obtain ⟨hRpos, hRroot⟩ := convexSublevelRadius_spec hf hc hb hneg hv
  have hzero : f ((0 : ℝ) • v + c) < 0 := by
    simpa only [zero_smul, zero_add] using hneg
  have hconv := convexSublevelRadius_ray_convex hf c v
  constructor
  · intro h
    by_contra hn
    exact (convex_neg_at_zero_neg_between hconv hzero hRpos (lt_of_not_ge hn) h).ne hRroot
  · intro h
    have hs : Convex ℝ {s : ℝ | f (s • v + c) ≤ 0} := by
      simpa only [mem_univ, true_and] using hconv.convex_le 0
    exact hs.ordConnected.out hzero.le hRroot.le ⟨hr, h⟩

private theorem convexSublevelRadius_contDiffAt [CompleteSpace E] {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) (hc : ContDiff ℝ ∞ f)
    (hb : Bornology.IsBounded {x : E | f x ≤ 0})
    {c v : E} (hneg : f c < 0) (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (convexSublevelRadius f c) v := by
  let x : ℝ := convexSublevelRadius f c v
  let p : E := x • v + c
  let F : E × ℝ → ℝ := fun z => f (z.2 • z.1 + c)
  have hF : ContDiff ℝ ∞ F := hc.comp
    ((contDiff_snd.smul contDiff_fst).add contDiff_const)
  obtain ⟨hxpos, hxroot⟩ := convexSublevelRadius_spec hf hc.continuous hb hneg hv
  have hFx : F (v, x) = 0 := hxroot
  let d : ℝ := fderiv ℝ f p v
  have hd : 0 < d := convex_ray_root_derivative_pos hf hxpos hneg hxroot
    (hc.differentiable (by simp) p)
  have hscalar : HasDerivAt (fun r : ℝ => f (r • v + c)) d x := by
    have hpath := ((hasDerivAt_id x).smul_const v).add_const c
    have hchain := (hc.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt x hpath
    convert! hchain using 1
    simp only [one_smul, d]
  have hpartial : fderiv ℝ F (v, x) ∘L ContinuousLinearMap.inr ℝ E ℝ =
      ContinuousLinearMap.toSpanSingleton ℝ d := by
    have hrestrict := (hF.differentiable (by simp) (v, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) v x)
    exact hrestrict.unique hscalar.hasFDerivAt
  have hi : (fderiv ℝ F (v, x) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    rw [hpartial]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd.ne'), ?_⟩
    ext
    simp
  let ψ : E → ℝ := hF.contDiffAt.implicitFunction (by simp) hi
  have hψ : ContDiffAt ℝ ∞ ψ v := hF.contDiffAt.contDiffAt_implicitFunction (by simp) hi
  have hψself : ψ v = x := hF.contDiffAt.implicitFunction_apply_self (by simp) hi
  have hψbase : 0 < ψ v := by rw [hψself]; exact hxpos
  have hψpos : ∀ᶠ w in nhds v, 0 < ψ w :=
    hψ.continuousAt.eventually (eventually_gt_nhds hψbase)
  apply hψ.congr_of_eventuallyEq
  filter_upwards [hF.contDiffAt.eventually_apply_implicitFunction (by simp) hi,
    hψpos, eventually_ne_nhds hv] with w hw hwpos hwne
  exact (convex_sublevel_exists_unique_ray_root hf hc.continuous hb hneg hwne).unique
    (convexSublevelRadius_spec hf hc.continuous hb hneg hwne) ⟨hwpos, hw.trans hFx⟩

end Real

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem convexSublevelRadius_zero_iff {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) (hc : Continuous f)
    (hb : Bornology.IsBounded {x : E | f x ≤ 0})
    {c v : E} (hneg : f c < 0) (hv : v ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    f (r • v + c) = 0 ↔ r = convexSublevelRadius f c v := by
  obtain ⟨hRpos, hRroot⟩ := convexSublevelRadius_spec hf hc hb hneg hv
  have hzero : f ((0 : ℝ) • v + c) < 0 := by
    simpa only [zero_smul, zero_add] using hneg
  constructor
  · intro h
    have hrpos : 0 < r := by
      by_contra hn
      have hrzero : r = 0 := le_antisymm (le_of_not_gt hn) hr
      rw [hrzero] at h
      exact hzero.ne h
    exact convex_neg_at_zero_unique_positive_root (convexSublevelRadius_ray_convex hf c v)
      hzero hrpos hRpos h hRroot
  · rintro rfl
    exact hRroot

private theorem convexSublevelRadius_neg_iff {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) (hc : Continuous f)
    (hb : Bornology.IsBounded {x : E | f x ≤ 0})
    {c v : E} (hneg : f c < 0) (hv : v ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    f (r • v + c) < 0 ↔ r < convexSublevelRadius f c v := by
  obtain ⟨hRpos, hRroot⟩ := convexSublevelRadius_spec hf hc hb hneg hv
  have hzero : f ((0 : ℝ) • v + c) < 0 := by
    simpa only [zero_smul, zero_add] using hneg
  have hconv := convexSublevelRadius_ray_convex hf c v
  constructor
  · intro h
    by_contra hn
    rcases (le_of_not_gt hn).eq_or_lt with heq | hlt
    · exact h.ne (heq ▸ hRroot)
    · exact (convex_neg_at_zero_neg_between hconv hzero hRpos hlt h.le).ne hRroot
  · intro h
    rcases hr.eq_or_lt with heq | hpos
    · simpa only [← heq] using hzero
    · exact convex_neg_at_zero_neg_between hconv hzero hpos h hRroot.le

end Real

namespace Real

private theorem exists_smooth_convex_sublevel_radius
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} [Fact (Module.finrank ℝ E = d + 1)]
    {f : E → ℝ} (hf : ConvexOn ℝ univ f) (hc : ContDiff ℝ ∞ f)
    (hb : Bornology.IsBounded {x : E | f x ≤ 0}) {c : E} (hneg : f c < 0) :
    ∃ R : Metric.sphere (0 : E) 1 → ℝ,
      ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ R ∧
      (∀ θ : Metric.sphere (0 : E) 1, 0 < R θ) ∧
      ∀ (θ : Metric.sphere (0 : E) 1) (r : ℝ), 0 ≤ r →
        (f (r • θ.val + c) < 0 ↔ r < R θ) ∧
        (f (r • θ.val + c) = 0 ↔ r = R θ) ∧
        (f (r • θ.val + c) ≤ 0 ↔ r ≤ R θ) := by
  let : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ
    (Fact.out : Module.finrank ℝ E = d + 1)
  let R : Metric.sphere (0 : E) 1 → ℝ := fun θ => convexSublevelRadius f c θ.val
  refine ⟨R, ?_, ?_, ?_⟩
  · intro θ
    exact (convexSublevelRadius_contDiffAt hf hc hb hneg (ne_zero_of_mem_unit_sphere θ)).comp_contMDiffAt
      (f := fun η : Metric.sphere (0 : E) 1 => η.val) (x := θ) (contMDiff_coe_sphere θ)
  · exact fun θ => (convexSublevelRadius_spec hf hc.continuous hb hneg
      (ne_zero_of_mem_unit_sphere θ)).1
  · intro θ r hr
    exact ⟨convexSublevelRadius_neg_iff hf hc.continuous hb hneg
        (ne_zero_of_mem_unit_sphere θ) hr,
      convexSublevelRadius_zero_iff hf hc.continuous hb hneg
        (ne_zero_of_mem_unit_sphere θ) hr,
      convexSublevelRadius_sublevel_iff hf hc.continuous hb hneg
        (ne_zero_of_mem_unit_sphere θ) hr⟩

end Real

namespace Diffeomorph

private theorem exists_diffeomorph_convex_sublevel_of_rank_succ
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} [Fact (Module.finrank ℝ E = d + 1)]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hc : ContDiff ℝ ∞ f)
    (hb : Bornology.IsBounded {x : E | f x ≤ 0}) {c : E} (hneg : f c < 0) :
    ∃ F : E ≃ₘ[ℝ] E,
      F 0 = c ∧ F.symm c = 0 ∧
      F '' Metric.closedBall (0 : E) 1 = {x : E | f x ≤ 0} ∧
      F '' Metric.ball (0 : E) 1 = {x : E | f x < 0} ∧
      F '' Metric.sphere (0 : E) 1 = {x : E | f x = 0} := by
  let D : E ≃ₘ[ℝ] E :=
    { toEquiv := Equiv.addRight c
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  have hD (x : E) : D x = x + c := rfl
  obtain ⟨R, hR, hRpos, hregions⟩ :=
    Real.exists_smooth_convex_sublevel_radius (d := d) hf hc hb hneg
  have hdecomp (z : E) (hz : z ≠ c) :
      ∃ θ : Metric.sphere (0 : E) 1, ∃ s : ℝ, 0 < s ∧ z = s • θ.val + c := by
    let p := homeomorphUnitSphereProd E (⟨z - c, sub_ne_zero.mpr hz⟩ : ({0}ᶜ : Set E))
    have hp : p.2.val • p.1.val = z - c :=
      congrArg Subtype.val ((homeomorphUnitSphereProd E).symm_apply_apply
        ⟨z - c, sub_ne_zero.mpr hz⟩)
    exact ⟨p.1, p.2.val, p.2.property, by rw [hp, sub_add_cancel]⟩
  have hclosed : D ''
      {z | z = 0 ∨ ∃ θ : Metric.sphere (0 : E) 1,
        ∃ s : ℝ, 0 < s ∧ s ≤ R θ ∧ z = s • θ.val} = {z : E | f z ≤ 0} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with rfl | ⟨θ, s, hs, hsr, rfl⟩
      · change f (D 0) ≤ 0
        rw [hD, zero_add]
        exact hneg.le
      · exact (hregions θ s hs.le).2.2.mpr hsr
    · intro hz
      by_cases hzc : z = c
      · refine ⟨0, Or.inl rfl, ?_⟩
        simpa only [hD, zero_add] using hzc.symm
      · obtain ⟨θ, s, hs, rfl⟩ := hdecomp z hzc
        exact ⟨s • θ.val, Or.inr ⟨θ, s, hs, (hregions θ s hs.le).2.2.mp hz, rfl⟩, hD _⟩
  have hopen : D ''
      {z | z = 0 ∨ ∃ θ : Metric.sphere (0 : E) 1,
        ∃ s : ℝ, 0 < s ∧ s < R θ ∧ z = s • θ.val} = {z : E | f z < 0} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with rfl | ⟨θ, s, hs, hsr, rfl⟩
      · change f (D 0) < 0
        rw [hD, zero_add]
        exact hneg
      · exact (hregions θ s hs.le).1.mpr hsr
    · intro hz
      by_cases hzc : z = c
      · refine ⟨0, Or.inl rfl, ?_⟩
        simpa only [hD, zero_add] using hzc.symm
      · obtain ⟨θ, s, hs, rfl⟩ := hdecomp z hzc
        exact ⟨s • θ.val, Or.inr ⟨θ, s, hs, (hregions θ s hs.le).1.mp hz, rfl⟩, hD _⟩
  have hboundary : D '' Set.range
      (fun θ : Metric.sphere (0 : E) 1 => R θ • θ.val) = {z : E | f z = 0} := by
    ext z
    constructor
    · rintro ⟨x, ⟨θ, rfl⟩, rfl⟩
      exact (hregions θ (R θ) (hRpos θ).le).2.1.mpr rfl
    · intro hz
      have hzc : z ≠ c := by
        rintro rfl
        exact hneg.ne hz
      obtain ⟨θ, s, hs, rfl⟩ := hdecomp z hzc
      have hsR : s = R θ := (hregions θ s hs.le).2.1.mp hz
      exact ⟨R θ • θ.val, ⟨θ, rfl⟩, by rw [← hsR, hD]⟩
  obtain ⟨G, hzero, _, _, hball, hopenball, hsphere⟩ :=
    exists_diffeomorph_eq_smul_on_sphere (d := d) R hR hRpos
  let F := G.trans D
  have hFzero : F 0 = c := by change D (G 0) = c; rw [hzero, hD, zero_add]
  refine ⟨F, hFzero, ?_, ?_, ?_, ?_⟩
  · rw [← hFzero, Diffeomorph.symm_apply_apply]
  · change (D ∘ G) '' Metric.closedBall (0 : E) 1 = _
    rw [Set.image_comp, hball]
    exact hclosed
  · change (D ∘ G) '' Metric.ball (0 : E) 1 = _
    rw [Set.image_comp, hopenball]
    exact hopen
  · change (D ∘ G) '' Metric.sphere (0 : E) 1 = _
    rw [Set.image_comp, hsphere]
    exact hboundary

end Diffeomorph

namespace Diffeomorph

theorem exists_diffeomorph_convex_sublevel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hc : ContDiff ℝ ∞ f)
    (hb : Bornology.IsBounded {x : E | f x ≤ 0}) {c : E} (hneg : f c < 0) :
    ∃ F : E ≃ₘ[ℝ] E,
      F 0 = c ∧ F.symm c = 0 ∧
      F '' Metric.closedBall (0 : E) 1 = {x : E | f x ≤ 0} ∧
      F '' Metric.ball (0 : E) 1 = {x : E | f x < 0} ∧
      F '' Metric.sphere (0 : E) 1 = {x : E | f x = 0} := by
  rcases subsingleton_or_nontrivial E with h | h
  · let : Subsingleton E := h
    have hfzero : f (0 : E) < 0 := by simpa only [Subsingleton.elim c 0] using hneg
    refine ⟨Diffeomorph.refl 𝓘(ℝ, E) E ∞, Subsingleton.elim _ _,
      Subsingleton.elim _ _, ?_, ?_, ?_⟩
    · change (id : E → E) '' Metric.closedBall 0 1 = _
      rw [Set.image_id]
      ext x
      simp [Metric.mem_closedBall, Subsingleton.elim x 0, hfzero.le]
    · change (id : E → E) '' Metric.ball 0 1 = _
      rw [Set.image_id]
      ext x
      simp [Metric.mem_ball, Subsingleton.elim x 0, hfzero]
    · change (id : E → E) '' Metric.sphere 0 1 = _
      rw [Set.image_id]
      ext x
      simp [Subsingleton.elim x 0, hfzero.ne]
  · let : Nontrivial E := h
    have hpos : 0 < Module.finrank ℝ E :=
      (Module.finrank_pos_iff_of_free ℝ E).mpr inferInstance
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    let : Fact (Module.finrank ℝ E = d + 1) := ⟨hd⟩
    exact exists_diffeomorph_convex_sublevel_of_rank_succ (d := d) hf hc hb hneg

end Diffeomorph


theorem exists_diffeomorph_closedBall_subset_simplex_interior
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (b : AffineBasis (Fin (n + 1)) ℝ E) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ interior (convexHull ℝ (range b))) :
    ∃ D : E ≃ₘ[ℝ] E, K ⊆ D '' Metric.ball (0 : E) 1 ∧
      D '' Metric.closedBall (0 : E) 1 ⊆ interior (convexHull ℝ (range b)) := by
  classical
  have hcoord (x : E) (hx : x ∈ K) (i : Fin (n + 1)) : 0 < b.coord i x := by
    have h := hKt hx
    rw [b.interior_convexHull] at h
    exact h i
  have hmin_i (i : Fin (n + 1)) :
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, r ≤ b.coord i x := by
    obtain ⟨r, hr, hb⟩ := DifferentialGeometry.Topology.exists_pos_lt_norm_of_isCompact hK
      (b.coord i).continuous_of_finiteDimensional.continuousOn
      (fun x hx => (hcoord x hx i).ne')
    refine ⟨r, hr, fun x hx => ?_⟩
    have h := hb x hx
    rw [Real.norm_eq_abs, abs_of_pos (hcoord x hx i)] at h
    exact le_of_lt h
  choose mI hmIpos hmIle using hmin_i
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty mI
  have hmpos : 0 < m := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hmIpos i
  have hmle (i : Fin (n + 1)) : m ≤ mI i :=
    Finset.inf'_le _ (Finset.mem_univ i)
  let a : ℝ := ((n + 1 : ℕ) : ℝ)
  have hapos : 0 < a := by positivity
  let ε : ℝ := min (m / (8 * a)) (1 / (16 * a ^ 2))
  let δ : ℝ := min (m / 4) (1 / (8 * a))
  have hεpos : 0 < ε := by
    apply lt_min
    · exact div_pos hmpos (by positivity)
    · exact div_pos one_pos (by positivity)
  have hδpos : 0 < δ := by
    apply lt_min
    · exact div_pos hmpos (by norm_num)
    · exact div_pos one_pos (by positivity)
  let g : E → ℝ := iteratedSmoothMax ε (fun i : Fin (n + 1) => -b.coord i)
  let f : E → ℝ := g + fun _ => δ
  have hgconv : ConvexOn ℝ univ g :=
    (convexOn_iteratedSmoothMax_affine (f := fun i : Fin (n + 1) => -b.coord i) hεpos).1
  have hfconv : ConvexOn ℝ univ f :=
    hgconv.add (convexOn_const δ convex_univ)
  have hcoordcont (i : Fin (n + 1)) : ContDiff ℝ ∞ (fun x : E => (-b.coord i) x) :=
    (⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩ :
      E →ᴬ[ℝ] ℝ).contDiff.neg
  have hgcont : ContDiff ℝ ∞ g :=
    contDiff_iteratedSmoothMax_affine (ε := ε)
      (f := fun i : Fin (n + 1) => -b.coord i) hcoordcont
  have hfcont : ContDiff ℝ ∞ f := hgcont.add contDiff_const
  have hfsub : {x : E | f x ≤ 0} ⊆ interior (convexHull ℝ (range b)) := by
    intro x hx
    rw [b.interior_convexHull]
    intro i
    have hle : (-b.coord i) x ≤ g x :=
      le_iteratedSmoothMax hεpos (f := fun i : Fin (n + 1) => -b.coord i) x i
    have hle' : -(b.coord i x) ≤ g x := by simpa using hle
    change g x + δ ≤ 0 at hx
    change 0 < b.coord i x
    linarith
  have hfbounded : Bornology.IsBounded {x : E | f x ≤ 0} :=
    ((finite_range b).isCompact_convexHull ℝ).isBounded.subset
      (hfsub.trans interior_subset)
  let c : E := Finset.univ.centroid ℝ b
  have hc (i : Fin (n + 1)) : b.coord i c = a⁻¹ := by
    change b.coord i (Finset.univ.centroid ℝ b) = _
    rw [b.coord_apply_centroid (Finset.mem_univ i)]
    simp [a]
  have hsupc : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (n + 1) => (-b.coord i) c) = -a⁻¹ := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      change -(b.coord i c) ≤ -a⁻¹
      rw [hc i]
    · have h := Finset.le_sup' (s := Finset.univ)
        (f := fun i : Fin (n + 1) => (-b.coord i) c) (Finset.mem_univ 0)
      have h0 : (-b.coord 0) c = -a⁻¹ := by simp [hc 0]
      exact h0 ▸ h
  have hgc : g c ≤ -a⁻¹ + (n : ℝ) * ε := by
    have h := iteratedSmoothMax_le_sup'_add (ε := ε) hεpos n
      (fun i : Fin (n + 1) => -b.coord i) c
    change iteratedSmoothMax ε (fun i : Fin (n + 1) => -b.coord i) c ≤ _ at h
    rwa [hsupc] at h
  have hn_le_a : (n : ℝ) ≤ a := by
    dsimp [a]
    exact_mod_cast Nat.le_succ n
  have hnεc : (n : ℝ) * ε ≤ 1 / (16 * a) := by
    have hεc : ε ≤ 1 / (16 * a ^ 2) := min_le_right _ _
    calc
      (n : ℝ) * ε ≤ (n : ℝ) * (1 / (16 * a ^ 2)) :=
        mul_le_mul_of_nonneg_left hεc (Nat.cast_nonneg n)
      _ ≤ a * (1 / (16 * a ^ 2)) :=
        mul_le_mul_of_nonneg_right hn_le_a (by positivity)
      _ = 1 / (16 * a) := by field_simp [hapos.ne']
  have hδc : δ ≤ 1 / (8 * a) := min_le_right _ _
  have hfneg : f c < 0 := by
    have hsum : -a⁻¹ + 1 / (16 * a) + 1 / (8 * a) < 0 := by
      field_simp [hapos.ne']
      norm_num
    change g c + δ < 0
    linarith
  have hnεK : (n : ℝ) * ε ≤ m / 8 := by
    have hεm : ε ≤ m / (8 * a) := min_le_left _ _
    calc
      (n : ℝ) * ε ≤ (n : ℝ) * (m / (8 * a)) :=
        mul_le_mul_of_nonneg_left hεm (Nat.cast_nonneg n)
      _ ≤ a * (m / (8 * a)) :=
        mul_le_mul_of_nonneg_right hn_le_a (div_nonneg hmpos.le (by positivity))
      _ = m / 8 := by field_simp [hapos.ne']
  have hsupK (x : E) (hx : x ∈ K) : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (n + 1) => (-b.coord i) x) ≤ -m := by
    apply Finset.sup'_le
    intro i _
    exact neg_le_neg ((hmle i).trans (hmIle i x hx))
  have hKneg (x : E) (hx : x ∈ K) : f x < 0 := by
    have hgx := iteratedSmoothMax_le_sup'_add (ε := ε) hεpos n
      (fun i : Fin (n + 1) => -b.coord i) x
    have hsup := hsupK x hx
    have hδK : δ ≤ m / 4 := min_le_left _ _
    change g x + δ < 0
    linarith
  obtain ⟨D, -, -, hclosed, hopen, -⟩ :=
    Diffeomorph.exists_diffeomorph_convex_sublevel hfconv hfcont hfbounded hfneg
  refine ⟨D, ?_, ?_⟩
  · rw [hopen]
    intro x hx
    exact hKneg x hx
  · rw [hclosed]
    exact hfsub
