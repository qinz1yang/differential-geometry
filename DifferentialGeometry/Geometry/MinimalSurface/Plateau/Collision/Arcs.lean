module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import DifferentialGeometry.Analysis.Calculus.Inverse.LocalSubmersion
public import DifferentialGeometry.Analysis.Calculus.Inverse.LocalBiLipschitz
public import DifferentialGeometry.Analysis.Elliptic.Planar.AnalyticNodalSmooth
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CollisionNodalLocalArcs
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CollisionNodalHeight
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CollisionNodalTransversality
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexCurve
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def collisionArcsAt (X : ℂ → E) (s : Set ℂ) (a b : ℂ) (r₁ : ℝ) (k : ℕ) : Prop :=
  ∃ (r₂ S : ℝ) (c d : Fin (2 * k) → ℝ → ℂ) (v v' : Fin (2 * k) → ℂ),
    0 < r₂ ∧ r₂ ≤ r₁ ∧ 0 < S ∧ (∀ m, c m 0 = a) ∧ (∀ m, d m 0 = b) ∧
    (∀ m, ContDiffOn ℝ 1 (c m) (Icc 0 S)) ∧ (∀ m, InjOn (c m) (Icc 0 S)) ∧
    (∀ m, v m ≠ 0 ∧ HasDerivWithinAt (c m) (v m) (Icc 0 S) 0) ∧
    (∀ m, ContDiffOn ℝ 1 (d m) (Icc 0 S)) ∧
    (∀ m, v' m ≠ 0 ∧ HasDerivWithinAt (d m) (v' m) (Icc 0 S) 0) ∧
    (∀ m m', m ≠ m' → ¬ SameRay ℝ (v m) (v m') ∧
      ∀ r ∈ Icc 0 S, ∀ r' ∈ Icc 0 S, c m r = c m' r' → r = 0 ∧ r' = 0) ∧
    (∀ m, ∀ r ∈ Ico 0 S, X (c m r) = X (d m r)) ∧
    (∀ z' ∈ ball a r₂, ∀ w' ∈ ball b r₂, X z' = X w' →
      ∃ m, ∃ r ∈ Ico 0 S, z' = c m r ∧ w' = d m r) ∧
    (∀ z' ∈ ball a r₂, ∀ w' ∈ ball b r₂, X z' = X w' → z' ≠ a →
      Function.Surjective ((fderiv ℝ X z').coprod (-(fderiv ℝ X w')))) ∧
    (∀ m, ∀ t ∈ Icc 0 S, c m t ∈ s ∧ d m t ∈ s) ∧
    (∀ m, ContDiffOn ℝ ∞ (c m) (Icc 0 S))

private theorem eventually_surjective [FiniteDimensional ℝ E] {α V : Type*} [TopologicalSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {x : α}
    {Pf : α → (V →L[ℝ] E)} (hc : ContinuousAt Pf x) (hs : Function.Surjective (Pf x)) :
    ∀ᶠ y in 𝓝 x, Function.Surjective (Pf y) := by
  obtain ⟨Rℓ, hR⟩ := (Pf x).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  let R₀ : E →L[ℝ] V := LinearMap.toContinuousLinearMap Rℓ
  have hid : (Pf x).comp R₀ = ContinuousLinearMap.id ℝ E := by
    ext v
    exact congrArg (fun f => f v) hR
  have hg : ContinuousAt (fun y => (Pf y).comp R₀) x :=
    (ContinuousLinearMap.compL ℝ E V E).flip R₀ |>.continuous.continuousAt.comp hc
  have hset : {L : E →L[ℝ] E | ∃ D : E ≃L[ℝ] E, (D : E →L[ℝ] E) = L} ∈
      𝓝 ((Pf x).comp R₀) := by
    rw [hid]
    exact (ContinuousLinearEquiv.refl ℝ E).nhds
  filter_upwards [hg hset] with y ⟨D, hD⟩
  intro e
  refine ⟨R₀ (D.symm e), ?_⟩
  have := congrArg (fun L : E →L[ℝ] E => L (D.symm e)) hD
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at this
  exact this.symm

open DifferentialGeometry.Analysis in
theorem exists_collision_arcs_of_surjective [FiniteDimensional ℝ E]
    (hd3 : Module.finrank ℝ E = 3)
    {X : ℂ → E} {s : Set ℂ} (hs : IsOpen s) (hX : ContDiffOn ℝ ∞ X s)
    {a b : ℂ} (ha : a ∈ s) (hb : b ∈ s) (hv : X a = X b)
    (hDa : Function.Injective (fderiv ℝ X a)) (hDb : Function.Injective (fderiv ℝ X b))
    (htr : Function.Surjective ((fderiv ℝ X a).coprod (-(fderiv ℝ X b))))
    {r₁ : ℝ} (hr₁ : 0 < r₁) :
    collisionArcsAt X s a b r₁ 1 := by
  classical
  let P : ℂ × ℂ →L[ℝ] E := (fderiv ℝ X a).coprod (-(fderiv ℝ X b))
  let f : ℂ × ℂ → E := fun p => X p.1 - X p.2
  have hf : ContDiffOn ℝ ∞ f (s ×ˢ s) :=
    (hX.comp contDiff_fst.contDiffOn Set.mapsTo_fst_prod).sub
      (hX.comp contDiff_snd.contDiffOn (fun p hp => hp.2))
  have hXa : HasFDerivAt X (fderiv ℝ X a) a :=
    ((hX.contDiffAt (hs.mem_nhds ha)).differentiableAt (by norm_num)).hasFDerivAt
  have hXb : HasFDerivAt X (fderiv ℝ X b) b :=
    ((hX.contDiffAt (hs.mem_nhds hb)).differentiableAt (by norm_num)).hasFDerivAt
  have hdf : HasFDerivAt f P (a, b) := by
    have h1 : HasFDerivAt (fun p : ℂ × ℂ => X p.1)
        ((fderiv ℝ X a).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (a, b) :=
      hXa.comp (a, b) (hasFDerivAt_fst)
    have h2 : HasFDerivAt (fun p : ℂ × ℂ => X p.2)
        ((fderiv ℝ X b).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (a, b) :=
      hXb.comp (a, b) (hasFDerivAt_snd)
    convert h1.sub h2 using 1
    ext p <;> simp [P]
  obtain ⟨ε, hxε, hεU, hεC, hεinv, hε1, hε2⟩ := exists_localProjection_of_hasRightInverse hf
    (hs.prod hs) ⟨ha, hb⟩ hdf
    (ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional htr)
  have hker : Module.finrank ℝ P.ker = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker P.toLinearMap
    have hr : LinearMap.range P.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr htr
    rw [hr, finrank_top, hd3, Module.finrank_prod, Complex.finrank_real_complex] at h
    omega
  obtain ⟨κ, hκ0, hκspan⟩ := finrank_eq_one_iff'.mp hker
  have hεab1 : (ε (a, b)).1 = 0 := by rw [hε1]; simp [f, hv]
  obtain ⟨t₀, ht₀⟩ := hκspan (ε (a, b)).2
  have hεab : ε (a, b) = (0, t₀ • κ) := Prod.ext hεab1 ht₀.symm
  have hεabT : (0, t₀ • κ) ∈ ε.target := hεab ▸ ε.map_source hxε
  let γ : ℝ → ℂ × ℂ := fun t => ε.symm (0, (t₀ + t) • κ)
  have hcurve : Continuous fun t : ℝ => ((0 : E), (t₀ + t) • κ) :=
    continuous_const.prodMk ((continuous_const.add continuous_id).smul continuous_const)
  have hT0open : IsOpen {t : ℝ | ((0 : E), (t₀ + t) • κ) ∈ ε.target} :=
    ε.open_target.preimage hcurve
  have h0T0 : (0 : ℝ) ∈ {t : ℝ | ((0 : E), (t₀ + t) • κ) ∈ ε.target} := by
    simpa using hεabT
  have hγ0 : γ 0 = (a, b) := by
    change ε.symm (0, (t₀ + 0) • κ) = (a, b)
    rw [add_zero, ← hεab]
    exact ε.left_inv hxε
  have hγsmooth : ∀ t ∈ {t : ℝ | ((0 : E), (t₀ + t) • κ) ∈ ε.target}, ContDiffAt ℝ ∞ γ t := by
    intro t ht
    have h1 : ContDiffAt ℝ ∞ ε.symm ((0 : E), (t₀ + t) • κ) :=
      hεinv.contDiffAt (ε.open_target.mem_nhds ht)
    exact h1.comp t (contDiffAt_const.prodMk
      ((contDiffAt_const.add contDiffAt_id).smul contDiffAt_const))
  have hfγ : ∀ t ∈ {t : ℝ | ((0 : E), (t₀ + t) • κ) ∈ ε.target},
      X (γ t).1 = X (γ t).2 := by
    intro t ht
    have := hε2 _ ht
    exact sub_eq_zero.mp this
  have hεγ : ∀ t ∈ {t : ℝ | ((0 : E), (t₀ + t) • κ) ∈ ε.target},
      ε (γ t) = (0, (t₀ + t) • κ) := fun t ht => ε.right_inv ht
  have hγd : HasDerivAt γ (deriv γ 0) 0 :=
    ((hγsmooth 0 h0T0).differentiableAt (by simp)).hasDerivAt
  set u : ℂ × ℂ := deriv γ 0 with hu
  have hεd : HasFDerivAt ε (fderiv ℝ ε (a, b)) (a, b) :=
    ((hεC.contDiffAt (ε.open_source.mem_nhds hxε)).differentiableAt (by simp)).hasFDerivAt
  have hεd' : HasFDerivAt ε (fderiv ℝ ε (a, b)) (γ 0) := by rw [hγ0]; exact hεd
  have hcomp : HasDerivAt (fun t => ε (γ t)) (fderiv ℝ ε (a, b) u) 0 :=
    hεd'.comp_hasDerivAt 0 hγd
  have hcomp2 : HasDerivAt (fun t : ℝ => ε (γ t)) ((0 : E), (1 : ℝ) • κ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ((0 : E), (t₀ + t) • κ)) ((0 : E), (1 : ℝ) • κ) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : E)).prodMk
        (((hasDerivAt_id (0 : ℝ)).const_add t₀).smul_const κ)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hT0open.mem_nhds h0T0] with t ht using hεγ t ht
  have huε : fderiv ℝ ε (a, b) u = ((0 : E), (1 : ℝ) • κ) := hcomp.unique hcomp2
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at huε
    have := congrArg Prod.snd huε
    simp only [Prod.snd_zero, one_smul] at this
    exact hκ0 (by simpa using this.symm)
  have hdf' : HasFDerivAt f P (γ 0) := by rw [hγ0]; exact hdf
  have hfcomp : HasDerivAt (fun t => f (γ t)) (P u) 0 := hdf'.comp_hasDerivAt 0 hγd
  have hPu : P u = 0 := by
    have h0 : HasDerivAt (fun t => f (γ t)) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq ?_
      filter_upwards [hT0open.mem_nhds h0T0] with t ht
      exact sub_eq_zero.mpr (hfγ t ht)
    exact hfcomp.unique h0
  have hPu' : fderiv ℝ X a u.1 = fderiv ℝ X b u.2 := by
    have : P u = fderiv ℝ X a u.1 + (-(fderiv ℝ X b)) u.2 := by
      simp only [P, ContinuousLinearMap.coprod_apply]
    rw [this, neg_apply, ← sub_eq_add_neg, sub_eq_zero] at hPu
    exact hPu
  have hu1 : u.1 ≠ 0 := by
    intro h1
    rw [h1, map_zero] at hPu'
    have : u.2 = 0 := hDb (by rw [map_zero]; exact hPu'.symm)
    exact hu0 (Prod.ext h1 this)
  have hu2 : u.2 ≠ 0 := by
    intro h2
    rw [h2, map_zero] at hPu'
    have : u.1 = 0 := hDa (by rw [map_zero]; exact hPu')
    exact hu0 (Prod.ext this h2)
  have hstrictb : HasStrictFDerivAt X (fderiv ℝ X b) b :=
    (hX.contDiffAt (hs.mem_nhds hb)).hasStrictFDerivAt_fderiv (by simp)
  obtain ⟨Uinj, hUinj, hinjU⟩ :=
    DifferentialGeometry.Analysis.HasStrictFDerivAt.locallyInjOn hstrictb hDb
  obtain ⟨rb, hrb, hballb⟩ := Metric.mem_nhds_iff.mp hUinj
  have hinjb : InjOn X (ball b rb) := hinjU.mono hballb
  have hγcont : ContinuousAt γ 0 := (hγsmooth 0 h0T0).continuousAt
  have hnbhd : {t : ℝ | ((0 : E), (t₀ + t) • κ) ∈ ε.target ∧ (γ t).2 ∈ ball b rb} ∈ 𝓝 (0 : ℝ) := by
    rw [Set.ofPred_and]
    refine Filter.inter_mem (hT0open.mem_nhds h0T0) ?_
    have hc2 : ContinuousAt (fun t => (γ t).2) 0 := continuous_snd.continuousAt.comp hγcont
    have hball : ball b rb ∈ 𝓝 ((γ 0).2) := by
      rw [hγ0]
      exact ball_mem_nhds b hrb
    exact hc2.preimage_mem_nhds hball
  obtain ⟨S₀, hS₀, hS₀sub⟩ := Metric.mem_nhds_iff.mp hnbhd
  set S : ℝ := S₀ / 2 with hSdef
  have hSpos : 0 < S := half_pos hS₀
  have hIS : ∀ t ∈ Icc (-S) S, ((0 : E), (t₀ + t) • κ) ∈ ε.target ∧ (γ t).2 ∈ ball b rb := by
    intro t ht
    apply hS₀sub
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (abs_le.mpr ht) (by linarith)
  have hγinj : ∀ t ∈ Icc (-S) S, ∀ t' ∈ Icc (-S) S, (γ t).1 = (γ t').1 → t = t' := by
    intro t ht t' ht' h
    have e1 := hfγ t (hIS t ht).1
    have e2 := hfγ t' (hIS t' ht').1
    have h2 : (γ t).2 = (γ t').2 := by
      apply hinjb (hIS t ht).2 (hIS t' ht').2
      rw [← e1, ← e2, h]
    have hγeq : γ t = γ t' := Prod.ext h h2
    have := congrArg ε hγeq
    rw [hεγ t (hIS t ht).1, hεγ t' (hIS t' ht').1] at this
    have h3 := congrArg Prod.snd this
    simp only at h3
    have h4 : (t - t') • κ = 0 := by
      rw [sub_smul]
      have : (t₀ + t) • κ = (t₀ + t') • κ := h3
      rw [add_smul, add_smul] at this
      exact sub_eq_zero.mpr (add_left_cancel this)
    rcases smul_eq_zero.mp h4 with h5 | h5
    · linarith
    · exact absurd h5 hκ0
  let sg : Fin (2 * 1) → ℝ := fun m => if (m : ℕ) = 0 then 1 else -1
  have hsgne : ∀ m, sg m ≠ 0 := fun m => by simp only [sg]; split_ifs <;> norm_num
  have hsgIcc : ∀ m, ∀ s ∈ Icc 0 S, sg m * s ∈ Icc (-S) S := by
    intro m s hs
    simp only [sg]
    split_ifs
    · rw [one_mul]; exact ⟨by linarith [hs.1], hs.2⟩
    · rw [neg_one_mul]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hgamC : ∀ m, ∀ s ∈ Icc 0 S, ContDiffAt ℝ ∞ (fun s => γ (sg m * s)) s := fun m s hs =>
    (hγsmooth _ (hIS _ (hsgIcc m s hs)).1).comp s (contDiffAt_const.mul contDiffAt_id)
  have hderiv : ∀ m, HasDerivAt (fun s : ℝ => γ (sg m * s)) (sg m • u) 0 := by
    intro m
    have hh : HasDerivAt (fun s : ℝ => sg m * s) (sg m) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (sg m)
    have hg : HasDerivAt γ u (sg m * 0) := by rw [mul_zero]; exact hγd
    exact hg.scomp (0 : ℝ) hh
  have hderiv1 : ∀ m, HasDerivAt (fun s : ℝ => (γ (sg m * s)).1) (sg m • u.1) 0 := by
    intro m
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := (γ (sg m * 0)))).comp_hasDerivAt (0 : ℝ) (hderiv m)
    exact this
  have hderiv2 : ∀ m, HasDerivAt (fun s : ℝ => (γ (sg m * s)).2) (sg m • u.2) 0 := by
    intro m
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := (γ (sg m * 0)))).comp_hasDerivAt (0 : ℝ) (hderiv m)
    exact this
  have hκn : 0 < ‖κ‖ := norm_pos_iff.mpr hκ0
  obtain ⟨δ₁, hδ₁, hδ₁sub⟩ := Metric.isOpen_iff.mp ε.open_source (a, b) hxε
  obtain ⟨δ₂, hδ₂, hδ₂h⟩ := Metric.continuousAt_iff.mp (ε.continuousAt hxε) (S * ‖κ‖)
    (mul_pos hSpos hκn)
  have hfdX : ContinuousOn (fderiv ℝ X) s := hX.continuousOn_fderiv_of_isOpen hs (by norm_num)
  have hPf : ContinuousAt (fun p : ℂ × ℂ => (fderiv ℝ X p.1).coprod (-(fderiv ℝ X p.2)))
      (a, b) := by
    have h1 : ContinuousAt (fun p : ℂ × ℂ => fderiv ℝ X p.1) (a, b) :=
      (hfdX.continuousAt (hs.mem_nhds ha)).comp (f := fun p : ℂ × ℂ => p.1)
        continuous_fst.continuousAt
    have h2 : ContinuousAt (fun p : ℂ × ℂ => fderiv ℝ X p.2) (a, b) :=
      (hfdX.continuousAt (hs.mem_nhds hb)).comp (f := fun p : ℂ × ℂ => p.2)
        continuous_snd.continuousAt
    have hcp : ∀ p : ℂ × ℂ, (fderiv ℝ X p.1).coprod (-(fderiv ℝ X p.2)) =
        (fderiv ℝ X p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
          (-(fderiv ℝ X p.2)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) := fun p =>
      ContinuousLinearMap.ext fun q => by simp
    simp_rw [hcp]
    have hA : Continuous fun L : ℂ →L[ℝ] E => L.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) :=
      ((ContinuousLinearMap.compL ℝ (ℂ × ℂ) ℂ E).flip
        (ContinuousLinearMap.fst ℝ ℂ ℂ)).continuous
    have hB : Continuous fun L : ℂ →L[ℝ] E => L.comp (ContinuousLinearMap.snd ℝ ℂ ℂ) :=
      ((ContinuousLinearMap.compL ℝ (ℂ × ℂ) ℂ E).flip
        (ContinuousLinearMap.snd ℝ ℂ ℂ)).continuous
    exact (hA.continuousAt.comp h1).add ((hB.continuousAt.comp (h2.neg)))
  have hsurj := eventually_surjective hPf htr
  obtain ⟨δ₃, hδ₃, hδ₃h⟩ := Metric.eventually_nhds_iff.mp hsurj
  set r₂ : ℝ := min r₁ (min δ₁ (min δ₂ δ₃)) with hr₂def
  have hr₂pos : 0 < r₂ := lt_min hr₁ (lt_min hδ₁ (lt_min hδ₂ hδ₃))
  have hr₂₁ : r₂ ≤ r₁ := min_le_left _ _
  have hr₂δ₁ : r₂ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₂δ₂ : r₂ ≤ δ₂ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr₂δ₃ : r₂ ≤ δ₃ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hdist : ∀ z' ∈ ball a r₂, ∀ w' ∈ ball b r₂, dist (z', w') (a, b) < r₂ := by
    intro z' hz' w' hw'
    rw [Prod.dist_eq]
    exact max_lt hz' hw'
  have hsg0 : sg 0 = 1 := by simp [sg]
  have hsg1 : sg 1 = -1 := by simp [sg]
  have hsgneg : ∀ m m' : Fin (2 * 1), m ≠ m' → sg m = - sg m' := by
    intro m m' hmm'
    have hm : ∀ m : Fin (2 * 1), m = 0 ∨ m = 1 := by
      intro m
      fin_cases m <;> simp
    rcases hm m with rfl | rfl <;> rcases hm m' with rfl | rfl
    · exact absurd rfl hmm'
    · simp [hsg0, hsg1]
    · simp [hsg0, hsg1]
    · exact absurd rfl hmm'
  refine ⟨r₂, S, fun m s => (γ (sg m * s)).1, fun m s => (γ (sg m * s)).2,
    fun m => sg m • u.1, fun m => sg m • u.2, hr₂pos, hr₂₁, hSpos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    simp [hγ0]
  · intro m
    simp [hγ0]
  · intro m s hs
    exact ((contDiffAt_fst (𝕜 := ℝ)).comp s (hgamC m s hs)).of_le (by norm_num)
      |>.contDiffWithinAt
  · intro m s hs s' hs' h
    have := hγinj _ (hsgIcc m s hs) _ (hsgIcc m s' hs') h
    exact mul_left_cancel₀ (hsgne m) this
  · intro m
    exact ⟨smul_ne_zero (hsgne m) hu1, (hderiv1 m).hasDerivWithinAt⟩
  · intro m s hs
    exact ((contDiffAt_snd (𝕜 := ℝ)).comp s (hgamC m s hs)).of_le (by norm_num)
      |>.contDiffWithinAt
  · intro m
    exact ⟨smul_ne_zero (hsgne m) hu2, (hderiv2 m).hasDerivWithinAt⟩
  · intro m m' hmm'
    have hneg := hsgneg m m' hmm'
    refine ⟨?_, ?_⟩
    · intro hsr
      have hw : sg m • u.1 ≠ 0 := smul_ne_zero (hsgne m) hu1
      have hw' : sg m' • u.1 ≠ 0 := smul_ne_zero (hsgne m') hu1
      obtain ⟨r₁', r₂', hr₁', hr₂', hr⟩ := hsr.exists_pos hw hw'
      have hsm : sg m • u.1 = -(sg m' • u.1) := by rw [hneg, neg_smul]
      have hr' : (r₁' + r₂') • (sg m' • u.1) = 0 := by
        have hr2 : r₁' • (sg m • u.1) = r₂' • (sg m' • u.1) := hr
        rw [hsm, smul_neg] at hr2
        rw [add_smul, ← hr2]
        exact add_neg_cancel _
      rcases smul_eq_zero.mp hr' with h | h
      · linarith
      · exact hw' h
    · intro s hs s' hs' h
      have := hγinj _ (hsgIcc m s hs) _ (hsgIcc m' s' hs') h
      rw [hneg] at this
      have h1 : sg m' * (s + s') = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 (hsgne m')
      · constructor <;> linarith [hs.1, hs'.1]
  · intro m s hs
    exact hfγ _ (hIS _ (hsgIcc m s ⟨hs.1, hs.2.le⟩)).1
  · intro z' hz' w' hw' hXzw
    have hp : (z', w') ∈ ε.source := hδ₁sub (by
      rw [Metric.mem_ball]; exact (hdist z' hz' w' hw').trans_le hr₂δ₁)
    have hf0 : (ε (z', w')).1 = 0 := by rw [hε1]; simp [f, hXzw]
    obtain ⟨τ, hτ⟩ := hκspan (ε (z', w')).2
    have hεp : ε (z', w') = (0, τ • κ) := Prod.ext hf0 hτ.symm
    have hdy : dist (ε (z', w')) (ε (a, b)) < S * ‖κ‖ :=
      hδ₂h ((hdist z' hz' w' hw').trans_le hr₂δ₂)
    have hd2 : |τ - t₀| * ‖κ‖ < S * ‖κ‖ := by
      have h1 : dist (ε (z', w')).2 (ε (a, b)).2 ≤ dist (ε (z', w')) (ε (a, b)) := by
        rw [Prod.dist_eq]; exact le_max_right _ _
      have h2 : dist (ε (z', w')).2 (ε (a, b)).2 = |τ - t₀| * ‖κ‖ := by
        rw [← hτ, ← ht₀, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      linarith
    have hτS : |τ - t₀| < S := lt_of_mul_lt_mul_right hd2 hκn.le
    have hmemT : ((0 : E), (t₀ + (τ - t₀)) • κ) ∈ ε.target := by
      rw [show t₀ + (τ - t₀) = τ by ring, ← hεp]
      exact ε.map_source hp
    have hγt : γ (τ - t₀) = (z', w') := by
      change ε.symm ((0 : E), (t₀ + (τ - t₀)) • κ) = (z', w')
      rw [show t₀ + (τ - t₀) = τ by ring, ← hεp]
      exact ε.left_inv hp
    by_cases ht : 0 ≤ τ - t₀
    · refine ⟨0, τ - t₀, ⟨ht, ?_⟩, ?_, ?_⟩
      · have := (abs_lt.mp hτS).2; linarith
      · simp only [hsg0, one_mul, hγt]
      · simp only [hsg0, one_mul, hγt]
    · push Not at ht
      refine ⟨1, -(τ - t₀), ⟨by linarith, ?_⟩, ?_, ?_⟩
      · have := (abs_lt.mp hτS).1; linarith
      · simp only [hsg1, neg_mul, one_mul, neg_neg, hγt]
      · simp only [hsg1, neg_mul, one_mul, neg_neg, hγt]
  · intro z' hz' w' hw' hXzw hz'a
    exact hδ₃h ((hdist z' hz' w' hw').trans_le hr₂δ₃)
  · intro m t ht
    have hmem : γ (sg m * t) ∈ ε.source := ε.map_target (hIS _ (hsgIcc m t ht)).1
    exact ⟨(hεU hmem).1, (hεU hmem).2⟩
  · intro m s hs
    exact ((contDiffAt_fst (𝕜 := ℝ)).comp s (hgamC m s hs)).contDiffWithinAt


private theorem posDef_quad {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) (ξ : Fin 2 → ℝ)
    (hξ : ξ ≠ 0) : 0 < ∑ i, ∑ j, A i j * ξ i * ξ j := by
  have h := hA.dotProduct_mulVec_pos hξ
  simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two] at h ⊢
  linarith

private theorem posDef_symm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) (i j : Fin 2) :
    A i j = A j i := by
  have := hA.isHermitian
  have h2 := congrFun (congrFun this j) i
  simpa [Matrix.conjTranspose_apply] using h2

open DifferentialGeometry.Analysis in
private theorem nodal_shape_align_reg {O : Set ℂ} {a : Fin 2 → Fin 2 → ℂ → ℝ} {w : ℂ → ℝ} {p : ℂ}
    (h : DifferentialGeometry.Analysis.IsNodalHalfArcsAt O a w p) :
    ∃ (V : Set ℂ) (ρ : ℝ) (k : ℕ) (Γ : Fin (2 * k) → ℝ → ℂ) (v : Fin (2 * k) → ℂ),
      IsOpen V ∧ p ∈ V ∧ V ⊆ O ∧ 0 < ρ ∧ 1 ≤ k ∧
      (∀ m, Γ m 0 = p ∧ ContDiffOn ℝ 1 (Γ m) (Icc 0 ρ) ∧ InjOn (Γ m) (Icc 0 ρ) ∧ v m ≠ 0 ∧
        HasDerivWithinAt (Γ m) (v m) (Icc 0 ρ) 0 ∧ MapsTo (Γ m) (Ico 0 ρ) V) ∧
      (∀ m m', m ≠ m' → ¬ SameRay ℝ (v m) (v m') ∧
        ∀ r ∈ Icc 0 ρ, ∀ r' ∈ Icc 0 ρ, Γ m r = Γ m' r' → r = 0 ∧ r' = 0) ∧
      (∀ z ∈ V, w z = 0 ↔ ∃ m, ∃ r ∈ Ico 0 ρ, z = Γ m r) ∧
      (∀ z ∈ V, w z = 0 → z ≠ p → fderiv ℝ w z ≠ 0) ∧
      (∀ m, ContDiffOn ℝ ∞ (Γ m) (Icc 0 ρ)) := by
  obtain ⟨k, hk, -, -, V, T, lam, θ₀, ρ, Γ, hVo, hpV, hVO, -, hρ, -, harc, hpair, hcover, hreg,
    hsm⟩ := h
  refine ⟨V, ρ, k, Γ, fun m => T (Complex.exp (((θ₀ + ((m : ℕ) : ℝ) * Real.pi / k : ℝ) : ℂ) *
    Complex.I)), hVo, hpV, hVO, hρ, hk, ?_, ?_, hcover, hreg, hsm⟩
  · intro m
    obtain ⟨h0, hc, hi, -, hd, hm⟩ := harc m
    refine ⟨h0, hc, hi, ?_, hd, hm⟩
    intro h0'
    have h0'' : T (Complex.exp (((θ₀ + ((m : ℕ) : ℝ) * Real.pi / k : ℝ) : ℂ) * Complex.I)) =
        0 := h0'
    exact Complex.exp_ne_zero _ (T.injective (h0''.trans (map_zero T).symm))
  · intro m m' hmm'
    refine ⟨?_, hpair m m' hmm'⟩
    intro hsr
    have hne : ∀ x : ℝ, T (Complex.exp ((x : ℂ) * Complex.I)) ≠ 0 := fun x h0 =>
      Complex.exp_ne_zero _ (T.injective (by rw [h0, map_zero]))
    obtain ⟨r₁, r₂, hr₁, hr₂, he⟩ := hsr.exists_pos (hne _) (hne _)
    rw [← map_smul, ← map_smul] at he
    have he' := T.injective he
    have hn := congrArg norm he'
    rw [norm_smul, norm_smul, _root_.Complex.norm_exp_ofReal_mul_I, _root_.Complex.norm_exp_ofReal_mul_I,
      mul_one, mul_one, Real.norm_of_nonneg hr₁.le, Real.norm_of_nonneg hr₂.le] at hn
    subst hn
    have he'' : Complex.exp (((θ₀ + ((m : ℕ) : ℝ) * Real.pi / k : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((θ₀ + ((m' : ℕ) : ℝ) * Real.pi / k : ℝ) : ℂ) * Complex.I) :=
      smul_right_injective ℂ hr₁.ne' he'
    rw [mul_comm _ Complex.I, mul_comm _ Complex.I] at he''
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hmlt : ((m : ℕ) : ℝ) < 2 * k := by exact_mod_cast m.isLt
    have hm'lt : ((m' : ℕ) : ℝ) < 2 * k := by exact_mod_cast m'.isLt
    have hm0 : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg _
    have hm'0 : (0 : ℝ) ≤ ((m' : ℕ) : ℝ) := Nat.cast_nonneg _
    have hd : |((m : ℕ) : ℝ) - ((m' : ℕ) : ℝ)| < 2 * k := by
      rw [abs_lt]
      constructor <;> linarith
    have h1 : (θ₀ + ((m : ℕ) : ℝ) * Real.pi / k) - (θ₀ + ((m' : ℕ) : ℝ) * Real.pi / k) =
        (((m : ℕ) : ℝ) - ((m' : ℕ) : ℝ)) * (Real.pi / k) := by ring
    have hxy : |(θ₀ + ((m : ℕ) : ℝ) * Real.pi / k) - (θ₀ + ((m' : ℕ) : ℝ) * Real.pi / k)| <
        2 * Real.pi := by
      rw [h1, abs_mul, abs_of_pos (div_pos Real.pi_pos hkpos)]
      calc |((m : ℕ) : ℝ) - ((m' : ℕ) : ℝ)| * (Real.pi / k) < 2 * k * (Real.pi / k) :=
            mul_lt_mul_of_pos_right hd (div_pos Real.pi_pos hkpos)
        _ = 2 * Real.pi := by field_simp
    have hx := exp_I_inj he'' hxy
    have hx2 : ((m : ℕ) : ℝ) * (Real.pi / k) = ((m' : ℕ) : ℝ) * (Real.pi / k) := by
      have : θ₀ + ((m : ℕ) : ℝ) * (Real.pi / k) = θ₀ + ((m' : ℕ) : ℝ) * (Real.pi / k) := by
        rw [← mul_div_assoc, ← mul_div_assoc]
        exact hx
      linarith
    have hx3 := mul_right_cancel₀ (div_pos Real.pi_pos hkpos).ne' hx2
    exact hmm' (Fin.ext (by exact_mod_cast hx3))

private theorem fderiv_fderiv_symm {e : OpenPartialHomeomorph ℂ ℂ}
    (hei : ContDiffOn ℝ ∞ e.symm e.target) {y : ℂ} (hy : y ∈ e.target)
    (hdiff : DifferentiableAt ℝ e (e.symm y)) (v : ℂ) :
    fderiv ℝ e (e.symm y) (fderiv ℝ e.symm y v) = v := by
  have hdiff' : DifferentiableAt ℝ e.symm y :=
    (hei.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have h2 : ∀ᶠ x in 𝓝 y, e (e.symm x) = x := by
    filter_upwards [e.open_target.mem_nhds hy] with x hx using e.right_inv hx
  have hc : HasFDerivAt (e ∘ e.symm)
      ((fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y)) y :=
    HasFDerivAt.comp y hdiff.hasFDerivAt hdiff'.hasFDerivAt
  have hid : HasFDerivAt (e ∘ e.symm) (ContinuousLinearMap.id ℝ ℂ) y :=
    (hasFDerivAt_id y).congr_of_eventuallyEq (by filter_upwards [h2] with x hx using hx)
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (hc.unique hid)

private theorem injective_fderiv_symm {e : OpenPartialHomeomorph ℂ ℂ}
    (hei : ContDiffOn ℝ ∞ e.symm e.target) {y : ℂ} (hy : y ∈ e.target)
    (hdiff : DifferentiableAt ℝ e (e.symm y)) : Function.Injective (fderiv ℝ e.symm y) := by
  intro v v' h
  have h1 := fderiv_fderiv_symm hei hy hdiff v
  have h2 := fderiv_fderiv_symm hei hy hdiff v'
  rw [← h1, ← h2, h]

open DifferentialGeometry.Analysis in
theorem exists_collision_arcs [FiniteDimensional ℝ E] (hd3 : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) {X : ℂ → E} {s : Set ℂ} (hs : IsOpen s)
    (hXs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ X s) (hXa : AnalyticOnNhd ℝ X s)
    (hconf : ∀ z ∈ s, DiskMapConformalAt g X z) (hharm : ∀ z ∈ s, diskMapTension g X z = 0)
    (hrank : ∀ z ∈ s, Function.Injective (fderiv ℝ X z))
    (hncX : ∀ V₁ V₂ : Set ℂ, IsOpen V₁ → IsOpen V₂ → V₁.Nonempty → Disjoint V₁ V₂ → V₁ ⊆ s →
      V₂ ⊆ s → InjOn X V₁ → InjOn X V₂ → ¬ X '' V₁ ⊆ X '' V₂)
    {a b : ℂ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hv : X a = X b)
    {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ∃ k : ℕ, 1 ≤ k ∧ collisionArcsAt X s a b r₁ k := by
  by_cases hnot : Function.Surjective ((fderiv ℝ X a).coprod (-(fderiv ℝ X b)))
  · have hX : ContDiffOn ℝ ∞ X s := contMDiffOn_iff_contDiffOn.mp hXs
    obtain ⟨r₂, S, c, d, v, v', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      h15, h16⟩ :=
      exists_collision_arcs_of_surjective hd3 hs hX ha hb hv (hrank a ha) (hrank b hb) hnot hr₁
    exact ⟨1, le_rfl, r₂, S, c, d, v, v', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16⟩
  · classical
    have hmf : ∀ z, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) X z : ℂ →L[ℝ] E) = fderiv ℝ X z := fun z => by
      rw [mfderiv_eq_fderiv]; rfl
    have hXd : ∀ z ∈ s, DifferentiableAt ℝ X z := fun z hz =>
      ((hXs.contMDiffAt (hs.mem_nhds hz)).contDiffAt).differentiableAt (by simp)
    obtain ⟨proj, N, lift, Q, e₁, e₂, O, hNN, hPN, he₁, he₂, hae₁, hbe₂, he₁s, he₂s, hdisj, hei₁,
      hei₂, hOo, haO, hOsub, hrecon, hw, hwan, A, beta, c, hA, hbeta, hc, hpde⟩ :=
      height_difference_model hd3 g hs hXs hXa hconf hharm ha hb hab hv
        (by rw [hmf]; exact hrank a ha) (by rw [hmf]; exact hrank b hb)
        (by rw [hmf, hmf]; exact hnot)
    set y₀ : ℂ := proj (X a) with hy₀
    let w : ℂ → ℝ := fun y => Q N (X (e₁.symm y) - X a) - Q N (X (e₂.symm y) - X a)
    have hN0 : N ≠ 0 := by
      rintro rfl
      simp at hNN
    have he₁a : e₁ a = y₀ := congrFun he₁ a
    have he₂b : e₂ b = y₀ := by
      have := congrFun he₂ b
      rw [this]
      simp only [Function.comp_apply, ← hv]
      rfl
    have hsa : e₁.symm y₀ = a := by rw [← he₁a]; exact e₁.left_inv hae₁
    have hsb : e₂.symm y₀ = b := by rw [← he₂b]; exact e₂.left_inv hbe₂
    have hwiff : ∀ y ∈ O, X (e₁.symm y) = X (e₂.symm y) ↔ w y = 0 := by
      intro y hy
      obtain ⟨h1, h2⟩ := hrecon y hy
      have e1 : X (e₁.symm y) - X (e₂.symm y) = (w y) • N := by
        calc X (e₁.symm y) - X (e₂.symm y)
            = (X a + lift (y - y₀) + (Q N (X (e₁.symm y) - X a)) • N) -
              (X a + lift (y - y₀) + (Q N (X (e₂.symm y) - X a)) • N) := by rw [← h1, ← h2]
          _ = (w y) • N := by simp only [w]; rw [sub_smul]; abel
      constructor
      · intro h
        rw [h, sub_self] at e1
        exact (smul_eq_zero.mp e1.symm).resolve_right hN0
      · intro h
        rw [h, zero_smul] at e1
        exact sub_eq_zero.mp e1
    have hwz : w y₀ = 0 := by
      simp only [w, hsa, hsb, ← hv, sub_self, map_zero]
    have hnz : ¬ (w =ᶠ[𝓝 y₀] 0) := by
      intro hw0
      obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (hw0.and (hOo.mem_nhds haO))
      have hw0' : ∀ y ∈ ball y₀ δ, w y = 0 ∧ y ∈ O := fun y hy => hδsub hy
      have hsub₁ : ∀ y ∈ ball y₀ δ, e₁.symm y ∈ e₁.source := fun y hy =>
        e₁.map_target (hOsub (hw0' y hy).2).1
      have hsub₂ : ∀ y ∈ ball y₀ δ, e₂.symm y ∈ e₂.source := fun y hy =>
        e₂.map_target (hOsub (hw0' y hy).2).2
      have hopen₁ : IsOpen (e₁.symm '' ball y₀ δ) :=
        e₁.symm.isOpen_image_of_subset_source isOpen_ball (fun y hy => (hOsub (hw0' y hy).2).1)
      have hopen₂ : IsOpen (e₂.symm '' ball y₀ δ) :=
        e₂.symm.isOpen_image_of_subset_source isOpen_ball (fun y hy => (hOsub (hw0' y hy).2).2)
      have hinj : ∀ (e' : OpenPartialHomeomorph ℂ ℂ), (e' : ℂ → ℂ) = proj ∘ X →
          InjOn X e'.source := by
        intro e' he' z₁ hz₁ z₂ hz₂ h
        apply e'.injOn hz₁ hz₂
        rw [he']
        simp only [Function.comp_apply, h]
      refine hncX (e₁.symm '' ball y₀ δ) (e₂.symm '' ball y₀ δ) hopen₁ hopen₂
        ⟨e₁.symm y₀, y₀, mem_ball_self hδ, rfl⟩ ?_ ?_ ?_ ?_ ?_ ?_
      · refine Set.disjoint_left.mpr ?_
        rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', h⟩
        exact Set.disjoint_left.mp hdisj (hsub₁ y hy) (h ▸ hsub₂ y' hy')
      · rintro _ ⟨y, hy, rfl⟩
        exact he₁s (hsub₁ y hy)
      · rintro _ ⟨y, hy, rfl⟩
        exact he₂s (hsub₂ y hy)
      · exact (hinj e₁ he₁).mono (by rintro _ ⟨y, hy, rfl⟩; exact hsub₁ y hy)
      · exact (hinj e₂ he₂).mono (by rintro _ ⟨y, hy, rfl⟩; exact hsub₂ y hy)
      · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨e₂.symm y, ⟨y, hy, rfl⟩, ((hwiff y (hw0' y hy).2).mpr (hw0' y hy).1).symm⟩
    let a' : Fin 2 → Fin 2 → ℂ → ℝ := fun i j y => (A y i j + A y j i) / 2
    have ha'eq : ∀ y ∈ O, ∀ i j, a' i j y = A y i j := by
      intro y hy i j
      simp only [a']
      rw [← posDef_symm (hpde y hy).1 i j]
      ring
    have ha' : ∀ i j, ContDiffOn ℝ ∞ (a' i j) O := fun i j =>
      ((hA i j).add (hA j i)).div_const 2
    have hβ' : ∀ i, ContDiffOn ℝ ∞ (fun y => beta y i) O := hbeta
    have hsymm' : ∀ i j y, a' i j y = a' j i y := fun i j y => by simp only [a']; ring
    have hell : ∀ y ∈ O, ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, a' i j y * ξ i * ξ j := by
      intro y hy ξ hξ
      simp only [ha'eq y hy]
      exact posDef_quad (hpde y hy).1 ξ hξ
    have heq : ∀ y ∈ O, ∑ i, ∑ j, a' i j y *
          iteratedFDeriv ℝ 2 w y ![complexPlaneBasis i, complexPlaneBasis j] +
        ∑ i, (fun y => beta y i) y * fderiv ℝ w y (complexPlaneBasis i) + c y * w y = 0 := by
      intro y hy
      simp only [ha'eq y hy, iteratedFDeriv_two_apply]
      exact (hpde y hy).2
    have hR3 := two_sheet_nodal_structure_smooth hOo ha' hβ' hc hsymm' hell hwan heq haO hwz
      hnz
    obtain ⟨V, ρ, k, Γ', v₀, hVo, hy₀V, hVO, hρ, hk, harc, hpair, hcov, hreg, hsm⟩ :=
      nodal_shape_align_reg hR3
    set S : ℝ := ρ / 2 with hSdef
    have hSpos : 0 < S := half_pos hρ
    have hSρ : S < ρ := half_lt_self hρ
    have hΓV : ∀ m, ∀ r ∈ Icc 0 S, Γ' m r ∈ V := fun m r hr =>
      (harc m).2.2.2.2.2 ⟨hr.1, hr.2.trans_lt hSρ⟩
    have hdiff₁ : DifferentiableAt ℝ e₁ (e₁.symm y₀) := by
      rw [hsa, he₁]
      exact proj.differentiableAt.comp _ (hXd a ha)
    have hdiff₂ : DifferentiableAt ℝ e₂ (e₂.symm y₀) := by
      rw [hsb, he₂]
      exact proj.differentiableAt.comp _ (hXd b hb)
    have hy₀T₁ : y₀ ∈ e₁.target := hOsub haO |>.1
    have hy₀T₂ : y₀ ∈ e₂.target := hOsub haO |>.2
    have hL₁ := injective_fderiv_symm hei₁ hy₀T₁ hdiff₁
    have hL₂ := injective_fderiv_symm hei₂ hy₀T₂ hdiff₂
    have hsd₁ : DifferentiableAt ℝ e₁.symm y₀ :=
      (hei₁.contDiffAt (e₁.open_target.mem_nhds hy₀T₁)).differentiableAt (by simp)
    have hsd₂ : DifferentiableAt ℝ e₂.symm y₀ :=
      (hei₂.contDiffAt (e₂.open_target.mem_nhds hy₀T₂)).differentiableAt (by simp)
    have hmaps₁ : ∀ m, MapsTo (Γ' m) (Icc 0 S) e₁.target := fun m r hr => (hOsub (hVO (hΓV m r hr))).1
    have hmaps₂ : ∀ m, MapsTo (Γ' m) (Icc 0 S) e₂.target := fun m r hr => (hOsub (hVO (hΓV m r hr))).2
    have hΓ0 : ∀ m, Γ' m 0 = y₀ := fun m => (harc m).1
    have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
    have hK : ∀ m, ∃ δ > 0, ∀ r ∈ Icc S ρ, Γ' m r ∉ ball y₀ δ := by
      intro m
      have hcompact : IsCompact (Γ' m '' Icc S ρ) := isCompact_Icc.image_of_continuousOn
        ((harc m).2.1.continuousOn.mono (Icc_subset_Icc hSpos.le le_rfl))
      have hy₀notin : y₀ ∉ Γ' m '' Icc S ρ := by
        rintro ⟨r, hr, h⟩
        have := (harc m).2.2.1 ⟨hSpos.le.trans hr.1, hr.2⟩ ⟨le_rfl, hρ.le⟩ (h.trans (hΓ0 m).symm)
        linarith [hr.1]
      obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hcompact.isClosed.isOpen_compl y₀ hy₀notin
      exact ⟨δ, hδ, fun r hr h => hδsub h ⟨r, hr, rfl⟩⟩
    choose δm hδm hδmsub using hK
    obtain ⟨δ, hδ0, hδle⟩ := exists_pos_le_finite δm hδm
    have hnhd₁ : {z' | z' ∈ e₁.source ∧ e₁ z' ∈ V ∩ ball y₀ δ} ∈ 𝓝 a := by
      rw [Set.ofPred_and, Set.ofPred_mem_eq]
      refine Filter.inter_mem (e₁.open_source.mem_nhds hae₁) ?_
      have hcont : ContinuousAt e₁ a := e₁.continuousAt hae₁
      refine hcont.preimage_mem_nhds ?_
      rw [he₁a]
      exact (hVo.inter isOpen_ball).mem_nhds ⟨hy₀V, mem_ball_self hδ0⟩
    obtain ⟨ε₁, hε₁, hε₁sub⟩ := Metric.mem_nhds_iff.mp hnhd₁
    obtain ⟨ε₂, hε₂, hε₂sub⟩ := Metric.mem_nhds_iff.mp (e₂.open_source.mem_nhds hbe₂)
    set r₂ : ℝ := min r₁ (min ε₁ ε₂) with hr₂def
    have hr₂pos : 0 < r₂ := lt_min hr₁ (lt_min hε₁ hε₂)
    have hr₂₁ : r₂ ≤ r₁ := min_le_left _ _
    have hr₂ε₁ : r₂ ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hr₂ε₂ : r₂ ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨k, hk, r₂, S, fun m s => e₁.symm (Γ' m s), fun m s => e₂.symm (Γ' m s),
      fun m => fderiv ℝ e₁.symm y₀ (v₀ m), fun m => fderiv ℝ e₂.symm y₀ (v₀ m), hr₂pos, hr₂₁,
      hSpos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m; simp only [hΓ0, hsa]
    · intro m; simp only [hΓ0, hsb]
    · intro m
      exact (hei₁.of_le (by norm_num)).comp
        ((harc m).2.1.mono (Icc_subset_Icc le_rfl hSρ.le)) (hmaps₁ m)
    · intro m s hs s' hs' h
      have := e₁.symm.injOn (hmaps₁ m hs) (hmaps₁ m hs') h
      exact (harc m).2.2.1 ⟨hs.1, hs.2.trans hSρ.le⟩ ⟨hs'.1, hs'.2.trans hSρ.le⟩ this
    · intro m
      refine ⟨fun h => (harc m).2.2.2.1 (hL₁ (h.trans (map_zero _).symm)), ?_⟩
      have hd : HasDerivWithinAt (Γ' m) (v₀ m) (Icc 0 S) 0 :=
        (harc m).2.2.2.2.1.mono (Icc_subset_Icc le_rfl hSρ.le)
      have hfd : HasFDerivAt e₁.symm (fderiv ℝ e₁.symm y₀) (Γ' m 0) := by
        rw [hΓ0 m]; exact hsd₁.hasFDerivAt
      exact hfd.comp_hasDerivWithinAt 0 hd
    · intro m
      exact (hei₂.of_le (by norm_num)).comp
        ((harc m).2.1.mono (Icc_subset_Icc le_rfl hSρ.le)) (hmaps₂ m)
    · intro m
      refine ⟨fun h => (harc m).2.2.2.1 (hL₂ (h.trans (map_zero _).symm)), ?_⟩
      have hd : HasDerivWithinAt (Γ' m) (v₀ m) (Icc 0 S) 0 :=
        (harc m).2.2.2.2.1.mono (Icc_subset_Icc le_rfl hSρ.le)
      have hfd : HasFDerivAt e₂.symm (fderiv ℝ e₂.symm y₀) (Γ' m 0) := by
        rw [hΓ0 m]; exact hsd₂.hasFDerivAt
      exact hfd.comp_hasDerivWithinAt 0 hd
    · intro m m' hmm'
      obtain ⟨hray, hmeet⟩ := hpair m m' hmm'
      refine ⟨fun h => hray ?_, ?_⟩
      · exact (hL₁.sameRay_map_iff (f := fderiv ℝ e₁.symm y₀)).mp h
      · intro s hs s' hs' h
        have := e₁.symm.injOn (hmaps₁ m hs) (hmaps₁ m' hs') h
        exact hmeet s ⟨hs.1, hs.2.trans hSρ.le⟩ s' ⟨hs'.1, hs'.2.trans hSρ.le⟩ this
    · intro m s hs
      have hsI : s ∈ Icc 0 S := ⟨hs.1, hs.2.le⟩
      have hyV := hΓV m s hsI
      have hw0 : w (Γ' m s) = 0 := (hcov _ hyV).mpr ⟨m, s, ⟨hs.1, hs.2.trans hSρ⟩, rfl⟩
      exact (hwiff _ (hVO hyV)).mpr hw0
    · intro z' hz' w' hw' hXzw
      have hz'1 : z' ∈ {z' | z' ∈ e₁.source ∧ e₁ z' ∈ V ∩ ball y₀ δ} :=
        hε₁sub (_root_.Metric.ball_subset_ball hr₂ε₁ hz')
      have hw'1 : w' ∈ e₂.source := hε₂sub (_root_.Metric.ball_subset_ball hr₂ε₂ hw')
      obtain ⟨hz'src, hyV, hyδ⟩ := hz'1
      set y : ℂ := e₁ z' with hy
      have hye₂ : e₂ w' = y := by
        rw [he₂, hy, he₁]
        simp only [Function.comp_apply, hXzw]
      have hz'eq : e₁.symm y = z' := e₁.left_inv hz'src
      have hw'eq : e₂.symm y = w' := by rw [← hye₂]; exact e₂.left_inv hw'1
      have hyO : y ∈ O := hVO hyV
      have hwy : w y = 0 := (hwiff y hyO).mp (by rw [hz'eq, hw'eq]; exact hXzw)
      obtain ⟨m, r, hr, hyr⟩ := (hcov y hyV).mp hwy
      have hrS : r < S := by
        by_contra hge
        push Not at hge
        exact hδmsub m r ⟨hge, hr.2.le⟩ (by
          rw [← hyr]
          exact _root_.Metric.ball_subset_ball (hδle m) hyδ)
      refine ⟨m, r, ⟨hr.1, hrS⟩, ?_, ?_⟩
      · rw [← hz'eq, hyr]
      · rw [← hw'eq, hyr]
    · intro z' hz' w' hw' hXzw hz'a
      have hz'1 : z' ∈ {z' | z' ∈ e₁.source ∧ e₁ z' ∈ V ∩ ball y₀ δ} :=
        hε₁sub (_root_.Metric.ball_subset_ball hr₂ε₁ hz')
      have hw'1 : w' ∈ e₂.source := hε₂sub (_root_.Metric.ball_subset_ball hr₂ε₂ hw')
      obtain ⟨hz'src, hyV, hyδ⟩ := hz'1
      set y : ℂ := e₁ z' with hy
      have hye₂ : e₂ w' = y := by
        rw [he₂, hy, he₁]
        simp only [Function.comp_apply, hXzw]
      have hz'eq : e₁.symm y = z' := e₁.left_inv hz'src
      have hw'eq : e₂.symm y = w' := by rw [← hye₂]; exact e₂.left_inv hw'1
      have hyO : y ∈ O := hVO hyV
      have hwy : w y = 0 := (hwiff y hyO).mp (by rw [hz'eq, hw'eq]; exact hXzw)
      have hyne : y ≠ y₀ := by
        intro h
        apply hz'a
        have : e₁ z' = e₁ a := by rw [← hy, h, he₁a]
        exact e₁.injOn hz'src hae₁ this
      have hdw := hreg y hyV hwy hyne
      by_contra hns
      apply hdw
      rw [← hz'eq, ← hw'eq] at hns
      exact fderiv_height_diff_eq_zero hd3 hXd hrank hNN hPN he₁ he₁s he₂s hei₁ hei₂ hOo
        (fun y hy => (hOsub hy).1) (fun y hy => (hOsub hy).2) hrecon hyO hns
    · intro m t ht
      exact ⟨he₁s (e₁.map_target (hmaps₁ m ht)), he₂s (e₂.map_target (hmaps₂ m ht))⟩
    · intro m
      exact hei₁.comp ((hsm m).mono (Icc_subset_Icc le_rfl hSρ.le)) (hmaps₁ m)


end DifferentialGeometry.Geometry
