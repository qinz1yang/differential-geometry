module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Analysis.Calculus.Inverse.LocalInverse

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem exists_localInverse_preserving_vector_parameter
    {h : P × E → E} {U : Set (P × E)} {q : P × E}
    (hh : ContDiffOn ℝ ∞ h U) (hU : IsOpen U) (hq : q ∈ U)
    (A : E ≃L[ℝ] E)
    (hvertical : ∀ w, fderiv ℝ h q (0, w) = A w) :
    ∃ e : OpenPartialHomeomorph (P × E) (P × E),
      q ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ r, e r = (r.1, h r)) ∧
      ∀ r ∈ e.target, (e.symm r).1 = r.1 ∧ h (e.symm r) = r.2 := by
  let L := fderiv ℝ h q
  let T : (P × E) ≃L[ℝ] (P × E) := (ContinuousLinearEquiv.refl ℝ P).skewProd A
    (L.comp (ContinuousLinearMap.inl ℝ P E))
  have hT : (T : (P × E) →L[ℝ] (P × E)) = (ContinuousLinearMap.fst ℝ P E).prod L := by
    apply ContinuousLinearMap.ext
    intro r
    change (r.1, A r.2 + L (r.1, 0)) = (r.1, L r)
    refine Prod.ext rfl ?_
    have hr : r = (r.1, (0 : E)) + ((0 : P), r.2) := by simp
    have hLr : L r = L (r.1, 0) + A r.2 := by
      conv_lhs => rw [hr]
      rw [map_add, hvertical]
    rw [hLr, add_comm]
  have hd : HasFDerivAt (fun r : P × E ↦ (r.1, h r))
      (T : (P × E) →L[ℝ] (P × E)) q := by
    rw [hT]
    exact hasFDerivAt_fst.prodMk
      ((hh.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨e, heq, heU, he, hei, hemap⟩ :=
    exists_localInverse_of_hasFDerivAt_equiv (contDiffOn_fst.prodMk hh) hU hq hd
  refine ⟨e, heq, heU, he, hei, hemap, ?_⟩
  intro r hr
  exact Prod.mk.inj ((hemap _).symm.trans (e.right_inv hr))

theorem exists_contDiffOn_vector_inverse_of_bijective
    {h : P × E → E} {V : Set P} (hV : IsOpen V)
    (hh : ContDiffOn ℝ ∞ h (V ×ˢ univ))
    (hbij : ∀ p ∈ V, Function.Bijective (fun x ↦ h (p, x)))
    (hvertical : ∀ p ∈ V, ∀ x, ∃ A : E ≃L[ℝ] E,
      ∀ w, fderiv ℝ h (p, x) (0, w) = A w) :
    ∃ R : P × E → E, ContDiffOn ℝ ∞ R (V ×ˢ univ) ∧
      (∀ p ∈ V, ∀ x, R (p, h (p, x)) = x) ∧
      ∀ p ∈ V, ∀ y, h (p, R (p, y)) = y := by
  let R : P × E → E := fun q ↦ Function.invFun (fun x ↦ h (q.1, x)) q.2
  have hleft (p : P) (hp : p ∈ V) (x : E) : R (p, h (p, x)) = x :=
    Function.leftInverse_invFun (hbij p hp).1 x
  have hright (p : P) (hp : p ∈ V) (y : E) : h (p, R (p, y)) = y :=
    Function.rightInverse_invFun (hbij p hp).2 y
  refine ⟨R, ?_, hleft, hright⟩
  intro q hq
  obtain ⟨A, hA⟩ := hvertical q.1 hq.1 (R q)
  obtain ⟨e, hp, _, _, hei, he, hparam⟩ :=
    exists_localInverse_preserving_vector_parameter hh (hV.prod isOpen_univ)
      (show (q.1, R q) ∈ V ×ˢ univ from ⟨hq.1, mem_univ _⟩) A hA
  have heq : e (q.1, R q) = q := by rw [he, hright q.1 hq.1]
  have ht : q ∈ e.target := heq ▸ e.map_source hp
  have hagree : R =ᶠ[𝓝[V ×ˢ univ] q] fun r ↦ (e.symm r).2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds ht), self_mem_nhdsWithin]
      with r hr hrV
    apply (hbij r.1 hrV.1).1
    change h (r.1, R (r.1, r.2)) = h (r.1, (e.symm r).2)
    rw [hright r.1 hrV.1]
    have hp := hparam r hr
    have hr' : (r.1, (e.symm r).2) = e.symm r := Prod.ext hp.1.symm rfl
    exact ((congrArg h hr').trans hp.2).symm
  exact ((hei.contDiffAt (e.open_target.mem_nhds ht)).snd).contDiffWithinAt.congr_of_eventuallyEq
    hagree (hagree.eq_of_nhdsWithin hq)

end DifferentialGeometry.Analysis
end

section SmallPerturbation

noncomputable section
open Set
open scoped ContDiff Manifold NNReal

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

theorem bijective_id_add_of_lipschitz {u : E → E} {c : ℝ≥0}
    (hu : LipschitzWith c u) (hc : c < 1) : Function.Bijective (fun x ↦ x + u x) := by
  have hT (y : E) : ContractingWith c (fun x ↦ y - u x) := by
    refine ⟨hc, LipschitzWith.of_dist_le_mul fun x z ↦ ?_⟩
    simpa only [dist_sub_left] using hu.dist_le_mul x z
  constructor
  · intro x z hxz
    apply (hT (x + u x)).fixedPoint_unique'
    · exact sub_eq_iff_eq_add.mpr rfl
    · exact sub_eq_iff_eq_add.mpr hxz
  · intro y
    refine ⟨(hT y).fixedPoint (fun x ↦ y - u x), ?_⟩
    exact (sub_eq_iff_eq_add.mp (hT y).fixedPoint_isFixedPt).symm

variable [NormedSpace ℝ E]

theorem exists_diffeomorphs_of_small_lipschitz_displacement
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {u : P × E → E} (hu : ContDiff ℝ ∞ u)
    (hsmall : ∀ p, ∃ c : ℝ≥0, c < 1 ∧ LipschitzWith c (fun x ↦ u (p, x))) :
    ∃ D : P → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      ContDiff ℝ ∞ (fun q : P × E ↦ D q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : P × E ↦ (D q.1).symm q.2) ∧
      ∀ p x, D p x = x + u (p, x) := by
  let h : P × E → E := fun q ↦ q.2 + u q
  have hh : ContDiff ℝ ∞ h := contDiff_snd.add hu
  have hbij (p : P) : Function.Bijective (fun x ↦ h (p, x)) := by
    obtain ⟨c, hc, hlip⟩ := hsmall p
    exact bijective_id_add_of_lipschitz hlip hc
  have hvertical (p : P) (x : E) : ∃ A : E ≃L[ℝ] E,
      ∀ w, fderiv ℝ h (p, x) (0, w) = A w := by
    obtain ⟨c, hc, hlip⟩ := hsmall p
    let B := fderiv ℝ (fun z ↦ u (p, z)) x
    have hBnorm : ‖B‖₊ ≤ c := norm_fderiv_le_of_lipschitz ℝ hlip
    have hBbij : Function.Bijective (fun z ↦ z + B z) :=
      bijective_id_add_of_lipschitz (B.lipschitzWith.weaken hBnorm) hc
    let L := ContinuousLinearMap.id ℝ E + B
    let A : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective L
      (LinearMap.ker_eq_bot.mpr hBbij.1) (LinearMap.range_eq_top.mpr hBbij.2)
    refine ⟨A, ?_⟩
    intro w
    have hdu := (hu.differentiable (by simp) (p, x)).hasFDerivAt
    have hd := hasFDerivAt_snd.add hdu
    have hcderiv := (hdu.comp x ((hasFDerivAt_const p x).prodMk (hasFDerivAt_id x))).fderiv
    have hBw : B w = fderiv ℝ u (p, x) (0, w) :=
      congrArg (fun T : E →L[ℝ] E ↦ T w) hcderiv
    change fderiv ℝ (Prod.snd + u) (p, x) (0, w) = A w
    rw [hd.fderiv]
    change w + fderiv ℝ u (p, x) (0, w) = w + B w
    rw [hBw]
  obtain ⟨R, hR, hleft, hright⟩ := exists_contDiffOn_vector_inverse_of_bijective
    isOpen_univ (show ContDiffOn ℝ ∞ h (univ ×ˢ univ) from hh.contDiffOn)
    (fun p _ ↦ hbij p) (fun p _ x ↦ hvertical p x)
  have hR' : ContDiff ℝ ∞ R := contDiffOn_univ.mp (by simpa only [univ_prod_univ] using hR)
  let D (p : P) : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    { toEquiv :=
        { toFun := fun x ↦ h (p, x)
          invFun := fun y ↦ R (p, y)
          left_inv := hleft p (mem_univ p)
          right_inv := hright p (mem_univ p) }
      contMDiff_toFun := (hh.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hR'.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  exact ⟨D, hh, hR', fun _ _ ↦ rfl⟩

end DifferentialGeometry.Analysis
end
end SmallPerturbation
