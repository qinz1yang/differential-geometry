module

public import DifferentialGeometry.Analysis.Calculus.Inverse.LocalInverse
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import DifferentialGeometry.Topology.Manifold.CompactModel
public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.HalfSpaceExtension

@[expose] public section

noncomputable section
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem exists_localInverse_preserving_parameter
    {h : E × ℝ → ℝ} {U : Set (E × ℝ)} {p₀ : E × ℝ}
    (hh : ContDiffOn ℝ ∞ h U) (hU : IsOpen U) (hp₀ : p₀ ∈ U)
    (hvertical : fderiv ℝ h p₀ (0, 1) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (E × ℝ) (E × ℝ),
      p₀ ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p, e p = (p.1, h p)) ∧
      ∀ q ∈ e.target, (e.symm q).1 = q.1 ∧ h (e.symm q) = q.2 := by
  let L := fderiv ℝ h p₀
  let c := L (0, 1)
  let S : ℝ ≃L[ℝ] ℝ := Units.mk0 c hvertical • ContinuousLinearEquiv.refl ℝ ℝ
  let T : (E × ℝ) ≃L[ℝ] (E × ℝ) := (ContinuousLinearEquiv.refl ℝ E).skewProd S
    (L.comp (ContinuousLinearMap.inl ℝ E ℝ))
  have hT : (T : (E × ℝ) →L[ℝ] (E × ℝ)) =
      (ContinuousLinearMap.fst ℝ E ℝ).prod L := by
    apply ContinuousLinearMap.ext
    intro p
    change (p.1, c * p.2 + L (p.1, 0)) = (p.1, L p)
    refine Prod.ext (by rfl) ?_
    have hp : p = (p.1, (0 : ℝ)) + p.2 • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    have hLp : L p = L (p.1, 0) + p.2 * c := by
      conv_lhs => rw [hp]
      rw [map_add, map_smul]
      rfl
    rw [hLp]
    ring
  have hderiv := (hh.contDiffAt (hU.mem_nhds hp₀)).differentiableAt (by simp) |>.hasFDerivAt
  have hd : HasFDerivAt (fun p : E × ℝ ↦ (p.1, h p))
      (T : (E × ℝ) →L[ℝ] (E × ℝ)) p₀ := by
    rw [hT]
    exact hasFDerivAt_fst.prodMk hderiv
  obtain ⟨e, hp, heU, he, heinv, heq⟩ := exists_localInverse_of_hasFDerivAt_equiv
    (contDiffOn_fst.prodMk hh) hU hp₀ hd
  refine ⟨e, hp, heU, he, heinv, heq, ?_⟩
  intro q hq
  have hboth : ((e.symm q).1, h (e.symm q)) = q := (heq _).symm.trans (e.right_inv hq)
  exact Prod.mk.inj hboth

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis

open Set

variable {H X : Type*} [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

theorem contMDiffOn_right_inverse_of_injective_slice {W : Set X} (hW : IsOpen W)
    {G R : X × ℝ → ℝ}
    (hG : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G (W ×ˢ univ))
    (hinj : ∀ b ∈ W, Function.Injective (fun t => G (b, t)))
    (hderiv : ∀ b ∈ W, ∀ t, deriv (fun t => G (b, t)) t ≠ 0)
    (hR : ∀ b ∈ W, ∀ s, G (b, R (b, s)) = s)
    (hext : ∀ (g : E × ℝ → ℝ) (S : Set (E × ℝ)) (q : E × ℝ), IsOpen S → q ∈ S →
      q ∈ range I ×ˢ univ → ContDiffOn ℝ ∞ g (S ∩ (range I ×ˢ univ)) →
      ∃ (U : Set (E × ℝ)) (g' : E × ℝ → ℝ), IsOpen U ∧ q ∈ U ∧
        ContDiffOn ℝ ∞ g' U ∧ EqOn g' g (U ∩ (range I ×ˢ univ))) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ R (W ×ˢ univ) := by
  rintro ⟨b₀, s₀⟩ ⟨hb₀, -⟩
  set φ := extChartAt I b₀
  set t₀ := R (b₀, s₀)
  let f : E × ℝ → ℝ := fun q => G (φ.symm q.1, q.2)
  have hfsm : ContDiffOn ℝ ∞ f ((φ.target ∩ φ.symm ⁻¹' W) ×ˢ (univ : Set ℝ)) := by
    have h1 : ContMDiffOn 𝓘(ℝ, E × ℝ) I ∞ (fun q : E × ℝ => φ.symm q.1)
        ((φ.target ∩ φ.symm ⁻¹' W) ×ˢ univ) :=
      (contMDiffOn_extChartAt_symm b₀).comp contDiff_fst.contMDiff.contMDiffOn
        (fun q hq => hq.1.1)
    have hψ : ContMDiffOn 𝓘(ℝ, E × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : E × ℝ => (φ.symm q.1, q.2)) ((φ.target ∩ φ.symm ⁻¹' W) ×ˢ univ) :=
      h1.prodMk contDiff_snd.contMDiff.contMDiffOn
    have hcomp : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) ∞ f
        ((φ.target ∩ φ.symm ⁻¹' W) ×ˢ univ) :=
      hG.comp hψ (fun q hq => ⟨hq.1.2, mem_univ _⟩)
    exact contMDiffOn_iff_contDiffOn.mp hcomp
  have hmem : φ.target ∩ φ.symm ⁻¹' W ∈ 𝓝[range I] (φ b₀) := by
    rw [← nhdsWithin_extChartAt_target_eq]
    refine Filter.inter_mem self_mem_nhdsWithin ?_
    exact (continuousOn_extChartAt_symm b₀ _ (mem_extChartAt_target b₀)).preimage_mem_nhdsWithin
      (hW.mem_nhds (by rw [extChartAt_to_inv]; exact hb₀))
  obtain ⟨S, hSopen, hx₀S, hSsub⟩ := mem_nhdsWithin.mp hmem
  have hS : ContDiffOn ℝ ∞ f ((S ×ˢ (univ : Set ℝ)) ∩ (range I ×ˢ (univ : Set ℝ))) := by
    refine hfsm.mono ?_
    rintro ⟨x, t⟩ ⟨⟨hxS, -⟩, hxr, -⟩
    exact ⟨hSsub ⟨hxS, hxr⟩, mem_univ _⟩
  obtain ⟨V, g, hV, hpV, hg, hgeq⟩ := hext f (S ×ˢ (univ : Set ℝ)) (φ b₀, t₀)
    (hSopen.prod isOpen_univ) ⟨hx₀S, mem_univ _⟩ ⟨mem_range_self _, mem_univ _⟩ hS
  have hdiff : DifferentiableAt ℝ g (φ b₀, t₀) :=
    (hg.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)
  have hvert : fderiv ℝ g (φ b₀, t₀) (0, 1) ≠ 0 := by
    have hd : HasDerivAt (fun t => g (φ b₀, t)) (fderiv ℝ g (φ b₀, t₀) (0, 1)) t₀ :=
      hdiff.hasFDerivAt.comp_hasDerivAt t₀
        ((hasDerivAt_const t₀ (φ b₀)).prodMk (hasDerivAt_id t₀))
    rw [← hd.deriv]
    have hcont : ContinuousAt (fun t : ℝ => (φ b₀, t)) t₀ :=
      continuousAt_const.prodMk continuousAt_id
    have hVt : ∀ᶠ t in 𝓝 t₀, (φ b₀, t) ∈ V :=
      hcont.preimage_mem_nhds (hV.mem_nhds hpV)
    have hslice : (fun t => g (φ b₀, t)) =ᶠ[𝓝 t₀] fun t => G (b₀, t) := by
      filter_upwards [hVt] with t ht
      have hmem : (φ b₀, t) ∈ V ∩ (range I ×ˢ univ) :=
        ⟨ht, mem_range_self _, mem_univ _⟩
      rw [hgeq hmem]
      change G (φ.symm (φ b₀), t) = G (b₀, t)
      rw [φ.left_inv (mem_extChartAt_source b₀)]
    rw [hslice.deriv_eq]
    exact hderiv b₀ hb₀ t₀
  obtain ⟨e, hpe, hesub, -, heinv, he, hparam⟩ :=
    exists_localInverse_preserving_parameter hg hV hpV hvert
  have hs₀ : g (φ b₀, t₀) = s₀ := by
    have hmem : (φ b₀, t₀) ∈ V ∩ (range I ×ˢ univ) :=
      ⟨hpV, mem_range_self _, mem_univ _⟩
    rw [hgeq hmem]
    change G (φ.symm (φ b₀), t₀) = s₀
    rw [φ.left_inv (mem_extChartAt_source b₀)]
    exact hR b₀ hb₀ s₀
  have htarget : (φ b₀, s₀) ∈ e.target := by
    have h1 := e.map_source hpe
    rw [he] at h1
    simp only at h1
    rwa [hs₀] at h1
  have hev : R =ᶠ[𝓝 (b₀, s₀)] fun p : X × ℝ => (e.symm (φ p.1, p.2)).2 := by
    have hc : ContinuousAt (fun p : X × ℝ => (φ p.1, p.2)) (b₀, s₀) :=
      (ContinuousAt.comp (x := (b₀, s₀)) (continuousAt_extChartAt (I := I) b₀)
        continuousAt_fst).prodMk continuousAt_snd
    have h2 : ∀ᶠ p in 𝓝 (b₀, s₀), p.1 ∈ φ.source :=
      continuousAt_fst.preimage_mem_nhds ((isOpen_extChartAt_source b₀).mem_nhds
        (mem_extChartAt_source b₀))
    filter_upwards [hc.preimage_mem_nhds (e.open_target.mem_nhds htarget), h2,
      continuousAt_fst.preimage_mem_nhds (hW.mem_nhds hb₀)] with p hp1 hp2 hp3
    obtain ⟨hq1, hq2⟩ := hparam _ hp1
    have huV : e.symm (φ p.1, p.2) ∈ V := hesub (e.map_target hp1)
    have hu1 : (e.symm (φ p.1, p.2)).1 ∈ range I := by
      rw [hq1]
      exact extChartAt_target_subset_range b₀ (φ.map_source hp2)
    have hgu : g (e.symm (φ p.1, p.2)) = f (e.symm (φ p.1, p.2)) :=
      hgeq ⟨huV, hu1, mem_univ _⟩
    have hfG : f (e.symm (φ p.1, p.2)) = G (p.1, (e.symm (φ p.1, p.2)).2) := by
      change G (φ.symm (e.symm (φ p.1, p.2)).1, (e.symm (φ p.1, p.2)).2) = _
      rw [hq1, φ.left_inv hp2]
    have hG1 : G (p.1, (e.symm (φ p.1, p.2)).2) = p.2 := by
      rw [← hfG, ← hgu]
      exact hq2
    exact (hinj p.1 hp3 (hG1.trans (hR p.1 hp3 p.2).symm)).symm
  have hinner : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × ℝ) ∞
      (fun p : X × ℝ => (φ p.1, p.2)) (b₀, s₀) :=
    ((contMDiffAt_extChartAt (I := I) (x := b₀)).comp (b₀, s₀) contMDiffAt_fst).prodMk_space
      contMDiffAt_snd
  have houter : ContDiffAt ℝ ∞ (fun q : E × ℝ => (e.symm q).2) (φ b₀, s₀) :=
    (heinv.contDiffAt (e.open_target.mem_nhds htarget)).snd
  exact ((ContDiffAt.comp_contMDiffAt (f := fun p : X × ℝ => (φ p.1, p.2)) (x := (b₀, s₀))
    houter hinner).congr_of_eventuallyEq hev).contMDiffWithinAt

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem exists_contDiff_inverse_of_bijective_deriv_ne_zero
    {h : E × ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hbij : ∀ p, Function.Bijective (fun x => h (p, x)))
    (hvert : ∀ p x, fderiv ℝ h (p, x) (0, 1) ≠ 0) :
    ∃ R : E × ℝ → ℝ, ContDiff ℝ ∞ R ∧ (∀ p x, R (p, h (p, x)) = x) ∧
      ∀ p y, h (p, R (p, y)) = y := by
  let R : E × ℝ → ℝ := fun q => Function.invFun (fun x => h (q.1, x)) q.2
  have hleft (p : E) (x : ℝ) : R (p, h (p, x)) = x :=
    Function.leftInverse_invFun (hbij p).1 x
  have hright (p : E) (y : ℝ) : h (p, R (p, y)) = y :=
    Function.rightInverse_invFun (hbij p).2 y
  refine ⟨R, ?_, hleft, hright⟩
  rw [contDiff_iff_contDiffAt]
  intro q
  obtain ⟨e, hp, -, -, heinv, he, hparam⟩ := exists_localInverse_preserving_parameter
    hh.contDiffOn isOpen_univ (mem_univ (q.1, R q)) (hvert q.1 (R q))
  have heq : e (q.1, R q) = q := by rw [he, hright q.1 q.2]
  have ht : q ∈ e.target := heq ▸ e.map_source hp
  have hagree : R =ᶠ[𝓝 q] fun z => (e.symm z).2 := by
    filter_upwards [e.open_target.mem_nhds ht] with z hz
    apply (hbij z.1).1
    change h (z.1, R (z.1, z.2)) = h (z.1, (e.symm z).2)
    rw [hright z.1 z.2]
    have hpz := hparam z hz
    have hz' : (z.1, (e.symm z).2) = e.symm z := Prod.ext hpz.1.symm rfl
    exact (congrArg h hz').trans hpz.2 |>.symm
  exact (heinv.contDiffAt (e.open_target.mem_nhds ht)).snd.congr_of_eventuallyEq hagree

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
theorem bijective_of_deriv_pos_of_add_int {f : ℝ → ℝ} (hpos : ∀ x, 0 < deriv f x)
    (hper : ∀ x (n : ℤ), f (x + n) = f x + n) : Function.Bijective f := by
  have hmono : StrictMono f := strictMono_of_deriv_pos hpos
  have hcont : Continuous f :=
    continuous_iff_continuousAt.mpr fun x =>
      (differentiableAt_of_deriv_ne_zero (hpos x).ne').continuousAt
  refine ⟨hmono.injective, fun y => ?_⟩
  obtain ⟨n, hn⟩ := exists_int_gt (|y - f 0|)
  have ha : f (0 + (-n : ℤ)) ≤ y := by
    rw [hper]
    push_cast
    have := neg_abs_le (y - f 0)
    linarith
  have hb : y ≤ f (0 + (n : ℤ)) := by
    rw [hper]
    have := le_abs_self (y - f 0)
    linarith
  have hle : (0 : ℝ) + (-n : ℤ) ≤ 0 + (n : ℤ) := by
    push_cast
    have : (0 : ℝ) ≤ n := le_trans (abs_nonneg _) hn.le
    linarith
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨ha, hb⟩
  exact ⟨c, hc⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
private theorem bijective_slice_of_sign {h h' : E × ℝ → ℝ} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1)
    (hd : ∀ p x, HasDerivAt (fun y => h (p, y)) (h' (p, x)) x)
    (hpos : ∀ p x, 0 < (ε : ℝ) * h' (p, x))
    (hper : ∀ p x (n : ℤ), h (p, x + n) = h (p, x) + ε * n) :
    ∀ p, Function.Bijective (fun x => h (p, x)) := by
  have hε2 : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  intro p
  have hg : Function.Bijective (fun x => (ε : ℝ) * h (p, x)) := by
    have hpos' : ∀ x, 0 < deriv (fun y => (ε : ℝ) * h (p, y)) x := by
      intro x
      rw [((hd p x).const_mul (ε : ℝ)).deriv]
      exact hpos p x
    have hper' : ∀ x (n : ℤ), (ε : ℝ) * h (p, x + n) =
        (ε : ℝ) * h (p, x) + n := by
      intro x n
      rw [hper, mul_add, ← mul_assoc, hε2, one_mul]
    exact bijective_of_deriv_pos_of_add_int hpos' hper'
  have hmul : Function.Bijective (fun y : ℝ => (ε : ℝ) * y) := by
    refine ⟨fun y y' h => ?_, fun y => ⟨ε * y, by simp only [← mul_assoc, hε2, one_mul]⟩⟩
    have := congrArg (fun z => (ε : ℝ) * z) h
    simpa only [← mul_assoc, hε2, one_mul] using this
  have hcomp : (fun x => h (p, x)) = (fun y : ℝ => (ε : ℝ) * y) ∘
      (fun x => (ε : ℝ) * h (p, x)) := by
    funext x
    simp only [Function.comp, ← mul_assoc, hε2, one_mul]
  rw [hcomp]
  exact hmul.comp hg

theorem exists_contDiff_equiv_prodMk_of_fiber_sign {h h' : E × ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hd : ∀ p x, HasDerivAt (fun y => h (p, y)) (h' (p, x)) x)
    (hpos : ∀ p x, 0 < (ε : ℝ) * h' (p, x))
    (hper : ∀ p x (n : ℤ), h (p, x + n) = h (p, x) + ε * n) :
    ∃ e : (E × ℝ) ≃ (E × ℝ), ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ∀ p x, e (p, x) = (p, h (p, x)) := by
  have hderiv : ∀ p x, h' (p, x) = fderiv ℝ h (p, x) (0, 1) := by
    intro p x
    have hd' : HasDerivAt (fun y => h (p, y)) (fderiv ℝ h (p, x) (0, 1)) x :=
      (hh.differentiable (by simp) (p, x)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x p).prodMk (hasDerivAt_id x))
    exact (hd p x).unique hd'
  have hvert : ∀ p x, fderiv ℝ h (p, x) (0, 1) ≠ 0 := by
    intro p x h0
    have hp := hpos p x
    rw [hderiv p x, h0, mul_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨R, hR, hleft, hright⟩ := exists_contDiff_inverse_of_bijective_deriv_ne_zero hh
    (bijective_slice_of_sign hε hd hpos hper) hvert
  let e : (E × ℝ) ≃ (E × ℝ) :=
    { toFun := fun p => (p.1, h p)
      invFun := fun q => (q.1, R q)
      left_inv := fun p => by
        refine Prod.ext rfl ?_
        exact hleft p.1 p.2
      right_inv := fun q => by
        refine Prod.ext rfl ?_
        exact hright q.1 q.2 }
  refine ⟨e, ?_, ?_, fun p x => rfl⟩
  · exact contDiff_fst.prodMk hh
  · exact contDiff_fst.prodMk hR

theorem contMDiffOn_right_inverse_of_injective_slice_of_modelBoundary {k : ModelBoundaryKind} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (ModelBoundaryKind.Space k 2) X] [IsManifold (ModelBoundaryKind.model k 2) ∞ X]
    {W : Set X} (hW : IsOpen W) {G R : X × ℝ → ℝ}
    (hG : ContMDiffOn ((ModelBoundaryKind.model k 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G (W ×ˢ univ))
    (hinj : ∀ b ∈ W, Function.Injective fun t => G (b, t))
    (hderiv : ∀ b ∈ W, ∀ t, deriv (fun t => G (b, t)) t ≠ 0)
    (hR : ∀ b ∈ W, ∀ s, G (b, R (b, s)) = s) :
    ContMDiffOn ((ModelBoundaryKind.model k 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ R (W ×ˢ univ) := by
  cases k with
  | closed =>
    have hrange : range (𝓡 2) ×ˢ (univ : Set ℝ) = (univ : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) := by
      rw [ModelWithCorners.Boundaryless.range_eq_univ]
      simp
    refine DifferentialGeometry.Analysis.contMDiffOn_right_inverse_of_injective_slice
      hW hG hinj hderiv hR ?_
    intro g S q hS hq _ hg
    exact ⟨S, g, hS, hq, by simpa only [hrange, inter_univ] using hg, fun x _ => rfl⟩
  | withBoundary =>
    have hrange : range (𝓡∂ 2) ×ˢ (univ : Set ℝ) =
        {p : EuclideanSpace ℝ (Fin 2) × ℝ | 0 ≤ p.1 0} := by
      ext q
      change q.1 ∈ range (𝓡∂ 2) ∧ q.2 ∈ univ ↔ _
      rw [range_modelWithCornersEuclideanHalfSpace]
      simp
    refine DifferentialGeometry.Analysis.contMDiffOn_right_inverse_of_injective_slice
      hW hG hinj hderiv hR ?_
    intro g S q hS hq hqr hg
    have hq0 : 0 ≤ q.1 0 := by
      have h := hqr.1
      rwa [range_modelWithCornersEuclideanHalfSpace] at h
    rw [hrange] at hg
    obtain ⟨U, hU, hqU, -, g', hg', hgeq⟩ := exists_extension_halfPlane hS hq hq0 hg
    refine ⟨U, g', hU, hqU, hg', ?_⟩
    intro x hx
    exact hgeq (by rwa [hrange] at hx)

end DifferentialGeometry.Analysis
