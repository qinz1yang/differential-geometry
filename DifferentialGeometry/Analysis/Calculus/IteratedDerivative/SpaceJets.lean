module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import DifferentialGeometry.Analysis.Calculus.TimeJet.Evolution
public import DifferentialGeometry.Analysis.Calculus.TimeJet.SliceSwap
public import DifferentialGeometry.Analysis.Integration.Lp.ContinuousOn

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry
namespace Analysis

variable {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def SpaceJetDiff (q : ℕ) (G : ℝ → E → F) (J : Set ℝ) (V : Set E) : Prop :=
  ∀ r : ℕ,
    ContDiffOn ℝ q
      (fun p : ℝ × E => iteratedFDeriv ℝ r (G p.1) p.2)
      (J ×ˢ V)

theorem spaceJet_contOn
    {f : ℝ × E → F} {U : Set (ℝ × E)} {n : WithTop ℕ∞} (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) (k : ℕ) (hk : (k : WithTop ℕ∞) ≤ n) :
    ContinuousOn
      (fun q : ℝ × E => iteratedFDeriv ℝ k (fun z : E => f (q.1, z)) q.2) U := by
  classical
  have hUniq : UniqueDiffOn ℝ U := hU.uniqueDiffOn
  have hfull : ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ k f q) U := by
    refine (hf.continuousOn_iteratedFDerivWithin (m := k) hk hUniq).congr ?_
    intro q hq
    exact (iteratedFDerivWithin_of_isOpen k hU hq).symm
  have hslice : ∀ q ∈ U,
      iteratedFDeriv ℝ k (fun z : E => f (q.1, z)) q.2 =
        (iteratedFDeriv ℝ k f q).compContinuousLinearMap
          (fun _ : Fin k => ContinuousLinearMap.inr ℝ ℝ E) := by
    intro q hq
    obtain ⟨t, y⟩ := q
    set inrE : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E with hinrE
    set s' : Set (ℝ × E) := (fun p : ℝ × E => p + ((t, 0) : ℝ × E)) ⁻¹' U with hs'def
    have hs'_open : IsOpen s' := hU.preimage (by fun_prop)
    have hsl_open : IsOpen ((fun z : E => ((t, z) : ℝ × E)) ⁻¹' U) :=
      hU.preimage (by fun_prop)
    have hy_sl : y ∈ (fun z : E => ((t, z) : ℝ × E)) ⁻¹' U := hq
    have hpre : inrE ⁻¹' s' = (fun z : E => ((t, z) : ℝ × E)) ⁻¹' U := by
      ext z
      simp only [hs'def, hinrE, Set.mem_preimage, ContinuousLinearMap.inr_apply,
        Prod.mk_add_mk, add_zero, zero_add]
    have hfun : (fun z : E => f (t, z)) =
        (fun p : ℝ × E => f (p + (t, 0))) ∘ inrE := by
      ext z
      simp only [hinrE, Function.comp_apply, ContinuousLinearMap.inr_apply,
        Prod.mk_add_mk, add_zero, zero_add]
    have hfshift : ContDiffOn ℝ n (fun p : ℝ × E => f (p + (t, 0))) s' :=
      hf.comp (by fun_prop) (fun p hp => hp)
    have hinr_y : inrE y ∈ s' := by
      simp only [hs'def, hinrE, Set.mem_preimage, ContinuousLinearMap.inr_apply,
        Prod.mk_add_mk, add_zero, zero_add]
      exact hq
    have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right inrE hfshift
      hs'_open.uniqueDiffOn (by rw [hpre]; exact hsl_open.uniqueDiffOn) hinr_y
      (i := k) hk
    rw [hpre] at hcomp
    have htrans :
        iteratedFDerivWithin ℝ k (fun p : ℝ × E => f (p + (t, 0))) s' (inrE y) =
          iteratedFDerivWithin ℝ k f U (t, y) := by
      have hpoint : inrE y = ((0, y) : ℝ × E) := by
        simp only [hinrE, ContinuousLinearMap.inr_apply]
      rw [hpoint,
        iteratedFDerivWithin_comp_add_right k ((t, 0) : ℝ × E) ((0, y) : ℝ × E)]
      congr 1
      · ext p
        simp only [hs'def, Set.mem_vadd_set, Set.mem_preimage]
        constructor
        · rintro ⟨r, hr, rfl⟩
          rw [vadd_eq_add, add_comm (t, 0) r]
          exact hr
        · intro hp
          refine ⟨p - (t, 0), ?_, ?_⟩
          · simpa using hp
          · rw [vadd_eq_add]
            abel
      · simp
    rw [hfun, ← iteratedFDerivWithin_of_isOpen k hsl_open hy_sl, hcomp, htrans,
      iteratedFDerivWithin_of_isOpen k hU hq]
  have hrestricted : ContinuousOn
      (fun q : ℝ × E => (iteratedFDeriv ℝ k f q).compContinuousLinearMap
        (fun _ : Fin k => ContinuousLinearMap.inr ℝ ℝ E)) U := by
    refine ((ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin k => ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp_continuousOn
      hfull).congr ?_
    intro q _
    simp only [Function.comp_apply,
      ContinuousMultilinearMap.compContinuousLinearMapL_apply]
  exact hrestricted.congr (fun q hq => hslice q hq)

theorem spaceJet_contAt
    {f : ℝ × E → F} {q : ℝ × E} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f q) (k : ℕ) (hk : (k : WithTop ℕ∞) ≤ n) :
    ContinuousAt
      (fun p : ℝ × E => iteratedFDeriv ℝ k (fun z : E => f (p.1, z)) p.2) q := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn hk (by simp)
  obtain ⟨v, hvu, hv, hqv⟩ := mem_nhds_iff.mp hu
  have hlocal := spaceJet_contOn hv (hfu.mono hvu) k le_rfl
  exact hlocal.continuousAt (hv.mem_nhds hqv)

theorem spaceJet_comp
    {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {Φ : A → B} {u : ℝ → E → A}
    {J : Set ℝ} {V : Set E} {Ω : Set A} {q : ℕ}
    (hJ : IsOpen J) (hV : IsOpen V) (hΩ : IsOpen Ω)
    (huΩ : Set.MapsTo (Function.uncurry u) (J ×ˢ V) Ω)
    (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (hus : ∀ t ∈ J, ContDiffOn ℝ ∞ (u t) V)
    (hu : SpaceJetDiff q u J V) :
    SpaceJetDiff q (fun t x => Φ (u t x)) J V := by
  classical
  let S : Set (ℝ × E) := J ×ˢ V
  have hS : IsOpen S := hJ.prod hV
  have huJointRaw :=
    (continuousMultilinearCurryFin0 ℝ E A).contDiff.comp_contDiffOn (hu 0)
  have huJoint : ContDiffOn ℝ q (Function.uncurry u) S :=
    huJointRaw.congr fun p _ => by
      rcases p with ⟨t, y⟩
      rfl
  have hΦjet : ∀ m : ℕ,
      ContDiffOn ℝ q (fun a => iteratedFDeriv ℝ m Φ a) Ω := by
    intro m a ha
    have hΦa : ContDiffAt ℝ ∞ Φ a :=
      (hΦ a ha).contDiffAt (hΩ.mem_nhds ha)
    exact (hΦa.iteratedFDeriv_right (m := q) (i := m)
      (by exact_mod_cast le_top)).contDiffWithinAt
  intro r
  have hterm : ∀ c : OrderedFinpartition r,
      ContDiffOn ℝ q
        (fun p : ℝ × E =>
          c.compAlongOrderedFinpartition
            (iteratedFDeriv ℝ c.length Φ (u p.1 p.2))
            (fun i => iteratedFDeriv ℝ (c.partSize i) (u p.1) p.2)) S := by
    intro c
    have houter : ContDiffOn ℝ q
        (fun p : ℝ × E => iteratedFDeriv ℝ c.length Φ (u p.1 p.2)) S :=
      (hΦjet c.length).comp huJoint huΩ
    have hinner : ContDiffOn ℝ q
        (fun p : ℝ × E =>
          fun i : Fin c.length => iteratedFDeriv ℝ (c.partSize i) (u p.1) p.2) S :=
      contDiffOn_pi' fun i => hu (c.partSize i)
    let Lflip : ContinuousMultilinearMap ℝ
        (fun i : Fin c.length => E [×c.partSize i]→L[ℝ] A)
        ((A [×c.length]→L[ℝ] B) →L[ℝ] E [×r]→L[ℝ] B) :=
      (c.compAlongOrderedFinpartitionL ℝ E A B).flipMultilinear
    have hflip : ContDiffOn ℝ q
        (fun p : ℝ × E =>
          Lflip
            (fun i : Fin c.length =>
              iteratedFDeriv ℝ (c.partSize i) (u p.1) p.2)) S :=
      have hL : ContDiff ℝ q Lflip :=
        ContinuousMultilinearMap.contDiff
          (𝕜 := ℝ)
          (F := (A [×c.length]→L[ℝ] B) →L[ℝ] E [×r]→L[ℝ] B)
          (E := fun i : Fin c.length => E [×c.partSize i]→L[ℝ] A)
          (n := q) Lflip
      hL.comp_contDiffOn hinner
    simpa only [Lflip, ContinuousLinearMap.flipMultilinear_apply_apply,
      OrderedFinpartition.compAlongOrderedFinpartitionL_apply] using
      hflip.clm_apply houter
  have hsum : ContDiffOn ℝ q
      (fun p : ℝ × E =>
        ∑ c : OrderedFinpartition r,
          c.compAlongOrderedFinpartition
            (iteratedFDeriv ℝ c.length Φ (u p.1 p.2))
            (fun i => iteratedFDeriv ℝ (c.partSize i) (u p.1) p.2)) S := by
    simpa using
      (ContDiffOn.sum (s := Finset.univ) fun c _ => hterm c)
  refine hsum.congr fun p hp => ?_
  have hΦp : ContDiffAt ℝ r Φ (u p.1 p.2) :=
    ((hΦ _ (huΩ hp)).contDiffAt (hΩ.mem_nhds (huΩ hp))).of_le
      (by exact_mod_cast le_top)
  have hup : ContDiffAt ℝ r (u p.1) p.2 :=
    ((hus p.1 hp.1 p.2 hp.2).contDiffAt (hV.mem_nhds hp.2)).of_le
      (by exact_mod_cast le_top)
  simpa only [FormalMultilinearSeries.taylorComp,
    FormalMultilinearSeries.compAlongOrderedFinpartition, ftaylorSeries, Function.comp_def] using
    iteratedFDeriv_comp hΦp hup le_rfl

theorem spaceJet_comp_Icc
    {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {Φ : A → B} {u : ℝ → E → A}
    {J : Set ℝ} {V : Set E} {Ω : Set A} {q : ℕ}
    (hV : IsOpen V) (hΩ : IsOpen Ω)
    (huΩ : Set.MapsTo (Function.uncurry u) (J ×ˢ V) Ω)
    (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (hus : ∀ t ∈ J, ContDiffOn ℝ ∞ (u t) V)
    (hu : SpaceJetDiff q u J V) :
    SpaceJetDiff q (fun t x => Φ (u t x)) J V := by
  classical
  let S : Set (ℝ × E) := J ×ˢ V
  have huJointRaw :=
    (continuousMultilinearCurryFin0 ℝ E A).contDiff.comp_contDiffOn (hu 0)
  have huJoint : ContDiffOn ℝ q (Function.uncurry u) S :=
    huJointRaw.congr fun p _ => by
      rcases p with ⟨t, y⟩
      rfl
  have hΦjet : ∀ m : ℕ,
      ContDiffOn ℝ q (fun a => iteratedFDeriv ℝ m Φ a) Ω := by
    intro m a ha
    have hΦa : ContDiffAt ℝ ∞ Φ a :=
      (hΦ a ha).contDiffAt (hΩ.mem_nhds ha)
    exact (hΦa.iteratedFDeriv_right (m := q) (i := m)
      (by exact_mod_cast le_top)).contDiffWithinAt
  intro r
  have hterm : ∀ c : OrderedFinpartition r,
      ContDiffOn ℝ q
        (fun p : ℝ × E =>
          c.compAlongOrderedFinpartition
            (iteratedFDeriv ℝ c.length Φ (u p.1 p.2))
            (fun i => iteratedFDeriv ℝ (c.partSize i) (u p.1) p.2)) S := by
    intro c
    have houter : ContDiffOn ℝ q
        (fun p : ℝ × E => iteratedFDeriv ℝ c.length Φ (u p.1 p.2)) S :=
      (hΦjet c.length).comp huJoint huΩ
    have hinner : ContDiffOn ℝ q
        (fun p : ℝ × E =>
          fun i : Fin c.length => iteratedFDeriv ℝ (c.partSize i) (u p.1) p.2) S :=
      contDiffOn_pi' fun i => hu (c.partSize i)
    let Lflip : ContinuousMultilinearMap ℝ
        (fun i : Fin c.length => E [×c.partSize i]→L[ℝ] A)
        ((A [×c.length]→L[ℝ] B) →L[ℝ] E [×r]→L[ℝ] B) :=
      (c.compAlongOrderedFinpartitionL ℝ E A B).flipMultilinear
    have hflip : ContDiffOn ℝ q
        (fun p : ℝ × E =>
          Lflip
            (fun i : Fin c.length =>
              iteratedFDeriv ℝ (c.partSize i) (u p.1) p.2)) S :=
      have hL : ContDiff ℝ q Lflip :=
        ContinuousMultilinearMap.contDiff
          (𝕜 := ℝ)
          (F := (A [×c.length]→L[ℝ] B) →L[ℝ] E [×r]→L[ℝ] B)
          (E := fun i : Fin c.length => E [×c.partSize i]→L[ℝ] A)
          (n := q) Lflip
      hL.comp_contDiffOn hinner
    simpa only [Lflip, ContinuousLinearMap.flipMultilinear_apply_apply,
      OrderedFinpartition.compAlongOrderedFinpartitionL_apply] using
      hflip.clm_apply houter
  have hsum : ContDiffOn ℝ q
      (fun p : ℝ × E =>
        ∑ c : OrderedFinpartition r,
          c.compAlongOrderedFinpartition
            (iteratedFDeriv ℝ c.length Φ (u p.1 p.2))
            (fun i => iteratedFDeriv ℝ (c.partSize i) (u p.1) p.2)) S := by
    simpa using
      (ContDiffOn.sum (s := Finset.univ) fun c _ => hterm c)
  refine hsum.congr fun p hp => ?_
  have hΦp : ContDiffAt ℝ r Φ (u p.1 p.2) :=
    ((hΦ _ (huΩ hp)).contDiffAt (hΩ.mem_nhds (huΩ hp))).of_le
      (by exact_mod_cast le_top)
  have hup : ContDiffAt ℝ r (u p.1) p.2 :=
    ((hus p.1 hp.1 p.2 hp.2).contDiffAt (hV.mem_nhds hp.2)).of_le
      (by exact_mod_cast le_top)
  simpa only [FormalMultilinearSeries.taylorComp,
    FormalMultilinearSeries.compAlongOrderedFinpartition, ftaylorSeries, Function.comp_def] using
    iteratedFDeriv_comp hΦp hup le_rfl

protected theorem SpaceJetDiff.fderiv
    {G : ℝ → E → F} {J : Set ℝ} {V : Set E} {q : ℕ}
    (hG : SpaceJetDiff q G J V) :
    SpaceJetDiff q (fun t x => _root_.fderiv ℝ (G t) x) J V := by
  intro r
  let curryFun : (E [×(r + 1)]→L[ℝ] F) → E [×r]→L[ℝ] (E →L[ℝ] F) :=
    fun A => (continuousMultilinearCurryRightEquiv' ℝ r E F) A
  have hcurry : @IsBoundedLinearMap ℝ
      (E [×(r + 1)]→L[ℝ] F) (E [×r]→L[ℝ] (E →L[ℝ] F)) _
      (inferInstance : NormedAddCommGroup (E [×(r + 1)]→L[ℝ] F)).toSeminormedAddCommGroup
      (inferInstance : NormedSpace ℝ (E [×(r + 1)]→L[ℝ] F)).toModule
      (inferInstance : NormedAddCommGroup (E [×r]→L[ℝ] (E →L[ℝ] F))).toSeminormedAddCommGroup
      (inferInstance : NormedSpace ℝ (E [×r]→L[ℝ] (E →L[ℝ] F))).toModule
      curryFun :=
    IsLinearMap.with_bound
      { map_add := fun A B => by simp only [curryFun, map_add]
        map_smul := fun c A => by simp only [curryFun, map_smul] }
      1 fun A => by
        rw [one_mul]
        exact (continuousMultilinearCurryRightEquiv' ℝ r E F).norm_map A |>.le
  have hraw := hcurry.contDiff.comp_contDiffOn (hG (r + 1))
  refine hraw.congr fun p _ => ?_
  rcases p with ⟨t, x⟩
  simp only [curryFun, Function.comp_apply, iteratedFDeriv_succ_eq_comp_right,
    LinearIsometryEquiv.apply_symm_apply]

theorem SpaceJetDiff.jet_fderiv
    {G : ℝ → E → F} {J : Set ℝ} {V : Set E} {q : ℕ}
    (hG : SpaceJetDiff q G J V) (r : ℕ) :
    ContDiffOn ℝ q
      (fun p : ℝ × E => _root_.fderiv ℝ (iteratedFDeriv ℝ r (G p.1)) p.2)
      (J ×ˢ V) := by
  let curryFun : (E [×(r + 1)]→L[ℝ] F) → E →L[ℝ] (E [×r]→L[ℝ] F) :=
    fun A =>
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => E) F A
  have hcurry : @IsBoundedLinearMap ℝ
      (E [×(r + 1)]→L[ℝ] F) (E →L[ℝ] (E [×r]→L[ℝ] F)) _
      (inferInstance : NormedAddCommGroup (E [×(r + 1)]→L[ℝ] F)).toSeminormedAddCommGroup
      (inferInstance : NormedSpace ℝ (E [×(r + 1)]→L[ℝ] F)).toModule
      (inferInstance : NormedAddCommGroup (E →L[ℝ] (E [×r]→L[ℝ] F))).toSeminormedAddCommGroup
      (inferInstance : NormedSpace ℝ (E →L[ℝ] (E [×r]→L[ℝ] F))).toModule
      curryFun :=
    IsLinearMap.with_bound
      { map_add := fun A B => by simp only [curryFun, map_add]
        map_smul := fun c A => by simp only [curryFun, map_smul] }
      1 fun A => by
        rw [one_mul]
        exact (continuousMultilinearCurryLeftEquiv
          ℝ (fun _ : Fin (r + 1) => E) F).norm_map A |>.le
  have hraw := hcurry.contDiff.comp_contDiffOn (hG (r + 1))
  refine hraw.congr fun p _ => ?_
  rcases p with ⟨t, x⟩
  rfl

theorem SpaceJetDiff.prodMk
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → E → F} {g : ℝ → E → G}
    {J : Set ℝ} {V : Set E} {q : ℕ}
    (hV : IsOpen V)
    (hfs : ∀ t ∈ J, ContDiffOn ℝ ∞ (f t) V)
    (hgs : ∀ t ∈ J, ContDiffOn ℝ ∞ (g t) V)
    (hf : SpaceJetDiff q f J V) (hg : SpaceJetDiff q g J V) :
    SpaceJetDiff q (fun t x => (f t x, g t x)) J V := by
  intro r
  have hpair := (hf r).prodMk (hg r)
  have hraw :=
    (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin r => E) F G).contDiff.comp_contDiffOn
      hpair
  refine hraw.congr fun p hp => ?_
  have hfp : ContDiffAt ℝ r (f p.1) p.2 :=
    ((hfs p.1 hp.1 p.2 hp.2).contDiffAt (hV.mem_nhds hp.2)).of_le
      (by exact_mod_cast le_top)
  have hgp : ContDiffAt ℝ r (g p.1) p.2 :=
    ((hgs p.1 hp.1 p.2 hp.2).contDiffAt (hV.mem_nhds hp.2)).of_le
      (by exact_mod_cast le_top)
  exact iteratedFDeriv_prodMk hfp hgp le_rfl

theorem SpaceJetDiff.jet2
    {G : ℝ → E → F} {J : Set ℝ} {V : Set E} {q : ℕ}
    (hV : IsOpen V) (hGs : ∀ t ∈ J, ContDiffOn ℝ ∞ (G t) V)
    (hG : SpaceJetDiff q G J V) :
    SpaceJetDiff q (fun t x => Analysis.jet2 (G t) x) J V := by
  have hG₁s : ∀ t ∈ J,
      ContDiffOn ℝ ∞ (fun x => _root_.fderiv ℝ (G t) x) V := by
    intro t ht x hx
    have hAt : ContDiffAt ℝ ∞ (G t) x :=
      (hGs t ht x hx).contDiffAt (hV.mem_nhds hx)
    exact (hAt.fderiv_right (m := ∞) (by rw [ENat.coe_top_add_one])).contDiffWithinAt
  have hG₂s : ∀ t ∈ J,
      ContDiffOn ℝ ∞
        (fun x => _root_.fderiv ℝ (fun y => _root_.fderiv ℝ (G t) y) x) V := by
    intro t ht x hx
    have hAt : ContDiffAt ℝ ∞ (fun y => _root_.fderiv ℝ (G t) y) x :=
      (hG₁s t ht x hx).contDiffAt (hV.mem_nhds hx)
    exact (hAt.fderiv_right (m := ∞) (by rw [ENat.coe_top_add_one])).contDiffWithinAt
  have hG₁ := hG.fderiv
  have hG₂ := hG₁.fderiv
  have hderiv := hG₁.prodMk hV hG₁s hG₂s hG₂
  have hderivS : ∀ t ∈ J, ContDiffOn ℝ ∞
      (fun x =>
        (_root_.fderiv ℝ (G t) x,
          _root_.fderiv ℝ (fun y => _root_.fderiv ℝ (G t) y) x)) V := by
    intro t ht
    exact (hG₁s t ht).prodMk (hG₂s t ht)
  simpa only [DifferentialGeometry.Analysis.jet2] using hG.prodMk hV hGs hderivS hderiv

theorem jet2_sub_le
    {f g : E → F} {x : E} {B : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (h₀ : ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x‖ ≤ B)
    (h₁ : ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x‖ ≤ B)
    (h₂ : ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g x‖ ≤ B) :
    ‖jet2 f x - jet2 g x‖ ≤ B := by
  have h₂ne : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have h₁ne : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have h₂top : (2 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by decide
  have hf₀ := hf.of_le (by norm_num : (0 : WithTop ℕ∞) ≤ 2)
  have hg₀ := hg.of_le (by norm_num : (0 : WithTop ℕ∞) ≤ 2)
  have hf₁ := hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hg₁ := hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hfd := hf.differentiableAt h₂ne
  have hgd := hg.differentiableAt h₂ne
  have hffdC : ContDiffAt ℝ 1 (fderiv ℝ f) x := by
    simpa using hf.fderiv_right (m := 1) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hgfdC : ContDiffAt ℝ 1 (fderiv ℝ g) x := by
    simpa using hg.fderiv_right (m := 1) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hffd := hffdC.differentiableAt h₁ne
  have hgfd := hgfdC.differentiableAt h₁ne
  have hfEv : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y := by
    filter_upwards [hf.eventually h₂top] with y hy
    exact hy.differentiableAt h₂ne
  have hgEv : ∀ᶠ y in nhds x, DifferentiableAt ℝ g y := by
    filter_upwards [hg.eventually h₂top] with y hy
    exact hy.differentiableAt h₂ne
  have hsubEv : (fun y => fderiv ℝ (f - g) y) =ᶠ[nhds x]
      (fun y => fderiv ℝ f y - fderiv ℝ g y) := by
    filter_upwards [hfEv, hgEv] with y hyf hyg
    exact fderiv_sub hyf hyg
  have hv : ‖f x - g x‖ ≤ B := by
    calc
      _ = ‖iteratedFDeriv ℝ 0 (f - g) x‖ :=
        (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := f - g)).symm
      _ = ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x‖ :=
        congrArg norm (iteratedFDeriv_sub_apply hf₀ hg₀)
      _ ≤ B := h₀
  have hd₁ : ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ B := by
    calc
      _ = ‖fderiv ℝ (f - g) x‖ := congrArg norm (fderiv_sub hfd hgd).symm
      _ = ‖iteratedFDeriv ℝ 1 (f - g) x‖ :=
        (norm_iteratedFDeriv_one (𝕜 := ℝ) (f := f - g)).symm
      _ = ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x‖ :=
        congrArg norm (iteratedFDeriv_sub_apply hf₁ hg₁)
      _ ≤ B := h₁
  have hd₂eq : fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x =
      fderiv ℝ (fderiv ℝ (f - g)) x :=
    (fderiv_sub hffd hgfd).symm.trans hsubEv.fderiv_eq.symm
  have hd₂ : ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x‖ ≤ B := by
    calc
      _ = ‖fderiv ℝ (fderiv ℝ (f - g)) x‖ := congrArg norm hd₂eq
      _ = ‖iteratedFDeriv ℝ 1 (fderiv ℝ (f - g)) x‖ :=
        (norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ (f - g))).symm
      _ = ‖iteratedFDeriv ℝ 2 (f - g) x‖ := by
        simpa only [one_add_one_eq_two] using
          (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f - g) (x := x) (n := 1))
      _ = ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g x‖ :=
        congrArg norm (iteratedFDeriv_sub_apply hf hg)
      _ ≤ B := h₂
  simp only [jet2, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_le_iff]
  exact ⟨hv, hd₁, hd₂⟩

theorem jet2_contOn
    {g : ℝ → E → F} {s : Set ℝ} {x : E}
    (h₀ : ContinuousOn (fun t => iteratedFDeriv ℝ 0 (g t) x) s)
    (h₁ : ContinuousOn (fun t => iteratedFDeriv ℝ 1 (g t) x) s)
    (h₂ : ContinuousOn (fun t => iteratedFDeriv ℝ 2 (g t) x) s) :
    ContinuousOn (fun t => jet2 (g t) x) s := by
  have hvRaw := (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn h₀
  have hv : ContinuousOn (fun t => g t x) s := hvRaw.congr fun t _ => by
    simp only [Function.comp_apply, continuousMultilinearCurryFin0_apply,
      iteratedFDeriv_zero_apply]
  have hd₁Raw := (continuousMultilinearCurryFin1 ℝ E F).continuous.comp_continuousOn h₁
  have hd₁ : ContinuousOn (fun t => fderiv ℝ (g t) x) s := hd₁Raw.congr fun t _ => by
    ext v
    simp only [Function.comp_apply, continuousMultilinearCurryFin1_apply,
      iteratedFDeriv_one_apply]
    rfl
  have hd₂Raw := (continuousMultilinearCurryRightEquiv' ℝ 1 E F).continuous.comp_continuousOn h₂
  have hd₂Raw' :=
    (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] F)).continuous.comp_continuousOn hd₂Raw
  have hd₂ : ContinuousOn (fun t => fderiv ℝ (fun y => fderiv ℝ (g t) y) x) s :=
    hd₂Raw'.congr fun t _ => by
      ext v w
      simp only [Function.comp_apply, continuousMultilinearCurryFin1_apply,
        continuousMultilinearCurryRightEquiv_apply', iteratedFDeriv_two_apply]
      rfl
  simpa only [jet2] using hv.prodMk (hd₁.prodMk hd₂)

theorem iterated_spatial_fderiv_eq_sub_smul
    {S J : Set ℝ} {W : Set E} (hW : IsOpen W) (hJS : J ⊆ S)
    {b L P : ℝ × E → F} {a : ℝ → ℝ} {r : WithTop ℕ∞}
    (hL : ContDiffOn ℝ r L (S ×ˢ W)) (hP : ContDiffOn ℝ r P (S ×ˢ W))
    (heq : ∀ t ∈ J, ∀ x ∈ W, b (t, x) = L (t, x) - a t • P (t, x))
    (N : ℕ) (hN : (N : WithTop ℕ∞) ≤ r) {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ W) :
    iteratedFDeriv ℝ N (fun y => b (t, y)) x =
      iteratedFDeriv ℝ N (fun y => L (t, y)) x -
        a t • iteratedFDeriv ℝ N (fun y => P (t, y)) x := by
  have hLs : ContDiffAt ℝ N (fun y => L (t, y)) x :=
    ((hL.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hy => ⟨hJS ht, hy⟩)).contDiffAt (hW.mem_nhds hx)).of_le hN
  have hPs : ContDiffAt ℝ N (fun y => P (t, y)) x :=
    ((hP.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hy => ⟨hJS ht, hy⟩)).contDiffAt (hW.mem_nhds hx)).of_le hN
  have hg : (fun y => b (t, y)) =ᶠ[nhds x] (fun y => L (t, y) - a t • P (t, y)) :=
    Filter.eventuallyEq_of_mem (hW.mem_nhds hx) (fun y hy => heq t ht y hy)
  rw [(hg.iteratedFDeriv ℝ N).eq_of_nhds]
  exact (iteratedFDeriv_sub_apply hLs (hPs.const_smul (a t))).trans
    (congrArg (fun Q => iteratedFDeriv ℝ N (fun y => L (t, y)) x - Q)
      (iteratedFDeriv_const_smul_apply hPs))

theorem contDiffOn_iterated_spatial_fderiv_of_eq_sub_smul
    {S J : Set ℝ} {W : Set E} (hW : IsOpen W) (hJS : J ⊆ S)
    {b L P : ℝ × E → F} {a : ℝ → ℝ} {r m : WithTop ℕ∞}
    (hL : ContDiffOn ℝ r L (S ×ˢ W)) (hP : ContDiffOn ℝ r P (S ×ˢ W))
    (heq : ∀ t ∈ J, ∀ x ∈ W, b (t, x) = L (t, x) - a t • P (t, x))
    (N : ℕ) (hN : m + N ≤ r) {t : ℝ} (ht : t ∈ J) :
    ContDiffOn ℝ m (fun x => iteratedFDeriv ℝ N (fun y => b (t, y)) x) W := by
  have hb : ContDiffOn ℝ r (fun x => b (t, x)) W :=
    ((hL.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨hJS ht, hx⟩)).sub
      ((hP.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun _ hx => ⟨hJS ht, hx⟩)).const_smul (a t))).congr
          (fun x hx => heq t ht x hx)
  intro x hx
  exact ((hb.contDiffAt (hW.mem_nhds hx)).iteratedFDeriv_right hN).contDiffWithinAt

theorem contDiffOn_iterated_spatial_fderiv_apply_of_eq_sub_smul
    {S J : Set ℝ} {W : Set E} (hW : IsOpen W) (hJS : J ⊆ S)
    {b L P : ℝ × E → F} {a : ℝ → ℝ} {r m : WithTop ℕ∞}
    (hL : ContDiffOn ℝ r L (S ×ˢ W)) (hP : ContDiffOn ℝ r P (S ×ˢ W))
    (heq : ∀ t ∈ J, ∀ x ∈ W, b (t, x) = L (t, x) - a t • P (t, x))
    (N : ℕ) (hN : m + N ≤ r) (v : Fin N → E) {t : ℝ} (ht : t ∈ J) :
    ContDiffOn ℝ m (fun x => iteratedFDeriv ℝ N (fun y => b (t, y)) x v) W := by
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin N => E) F v).contDiff.comp_contDiffOn
    (contDiffOn_iterated_spatial_fderiv_of_eq_sub_smul hW hJS hL hP heq N hN ht)

theorem continuousOn_iterated_spatial_fderiv_of_eq_sub_smul
    {S J : Set ℝ} {W : Set E} (hS : IsOpen S) (hW : IsOpen W) (hJS : J ⊆ S)
    {b L P : ℝ × E → F} {a : ℝ → ℝ} {r : WithTop ℕ∞}
    (hL : ContDiffOn ℝ r L (S ×ˢ W)) (hP : ContDiffOn ℝ r P (S ×ˢ W))
    (ha : ContinuousOn a J)
    (heq : ∀ t ∈ J, ∀ x ∈ W, b (t, x) = L (t, x) - a t • P (t, x))
    (N : ℕ) (hN : (N : WithTop ℕ∞) ≤ r) :
    ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ N (fun y => b (p.1, y)) p.2)
      (J ×ˢ W) := by
  have hLj := (spaceJet_contOn (hS.prod hW) hL N hN).mono (Set.prod_mono hJS Subset.rfl)
  have hPj := (spaceJet_contOn (hS.prod hW) hP N hN).mono (Set.prod_mono hJS Subset.rfl)
  exact (hLj.sub ((ha.comp continuousOn_fst (fun _ hp => hp.1)).smul hPj)).congr
    (fun p hp => iterated_spatial_fderiv_eq_sub_smul hW hJS hL hP heq N hN hp.1 hp.2)

section MemLpIteratedSpatialFDeriv

variable [MeasurableSpace E] [OpensMeasurableSpace E]

theorem memLp_iterated_spatial_fderiv_of_contDiffOn
    {G : ℝ → E → F} {S : Set (ℝ × E)} {r : WithTop ℕ∞} (hS : IsOpen S)
    (hG : ContDiffOn ℝ r (fun p : ℝ × E => G p.1 p.2) S)
    {K : Set (ℝ × E)} (hK : IsCompact K) (hKS : K ⊆ S)
    (N : ℕ) (hN : (N : WithTop ℕ∞) ≤ r) (μ : Measure (ℝ × E)) :
    MemLp (fun p : ℝ × E => iteratedFDeriv ℝ N (fun y : E => G p.1 y) p.2)
      ∞ (μ.restrict K) := by
  have hcont := spaceJet_contOn hS hG N hN
  exact (hcont.mono hKS).memLp_top_of_isCompact hK hK.measurableSet

theorem memLp_iterated_spatial_fderiv_apply_of_contDiffOn
    {G : ℝ → E → F} {S : Set (ℝ × E)} {r : WithTop ℕ∞} (hS : IsOpen S)
    (hG : ContDiffOn ℝ r (fun p : ℝ × E => G p.1 p.2) S)
    {K : Set (ℝ × E)} (hK : IsCompact K) (hKS : K ⊆ S)
    (N : ℕ) (hN : (N : WithTop ℕ∞) ≤ r) (v : Fin N → E) (μ : Measure (ℝ × E)) :
    MemLp (fun p : ℝ × E =>
      iteratedFDeriv ℝ N (fun y : E => G p.1 y) p.2 v)
      ∞ (μ.restrict K) := by
  have hcont := spaceJet_contOn hS hG N hN
  have happly : ContinuousOn (fun p : ℝ × E =>
      iteratedFDeriv ℝ N (fun y : E => G p.1 y) p.2 v) S := by
    have happly' :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin N => E) F v).continuous.comp_continuousOn hcont
    exact happly'.congr fun p _ => rfl
  exact (happly.mono hKS).memLp_top_of_isCompact hK hK.measurableSet

theorem memLp_iterated_spatial_fderiv_of_eq_sub_smul
    {S J : Set ℝ} {W : Set E} (hS : IsOpen S) (hW : IsOpen W) (hJS : J ⊆ S)
    {b L P : ℝ × E → F} {a : ℝ → ℝ} {r : WithTop ℕ∞}
    (hL : ContDiffOn ℝ r L (S ×ˢ W)) (hP : ContDiffOn ℝ r P (S ×ˢ W))
    (ha : ContinuousOn a J)
    (heq : ∀ t ∈ J, ∀ x ∈ W, b (t, x) = L (t, x) - a t • P (t, x))
    {K : Set (ℝ × E)} (hK : IsCompact K) (hKJW : K ⊆ J ×ˢ W)
    (N : ℕ) (hN : (N : WithTop ℕ∞) ≤ r) (μ : Measure (ℝ × E)) :
    MemLp (fun p : ℝ × E => iteratedFDeriv ℝ N (fun y => b (p.1, y)) p.2)
      ∞ (μ.restrict K) := by
  have hcont := continuousOn_iterated_spatial_fderiv_of_eq_sub_smul hS hW hJS hL hP ha heq N hN
  exact (hcont.mono hKJW).memLp_top_of_isCompact hK hK.measurableSet

theorem memLp_iterated_spatial_fderiv_apply_of_eq_sub_smul
    {S J : Set ℝ} {W : Set E} (hS : IsOpen S) (hW : IsOpen W) (hJS : J ⊆ S)
    {b L P : ℝ × E → F} {a : ℝ → ℝ} {r : WithTop ℕ∞}
    (hL : ContDiffOn ℝ r L (S ×ˢ W)) (hP : ContDiffOn ℝ r P (S ×ˢ W))
    (ha : ContinuousOn a J)
    (heq : ∀ t ∈ J, ∀ x ∈ W, b (t, x) = L (t, x) - a t • P (t, x))
    {K : Set (ℝ × E)} (hK : IsCompact K) (hKJW : K ⊆ J ×ˢ W)
    (N : ℕ) (hN : (N : WithTop ℕ∞) ≤ r) (v : Fin N → E) (μ : Measure (ℝ × E)) :
    MemLp (fun p : ℝ × E => iteratedFDeriv ℝ N (fun y => b (p.1, y)) p.2 v)
      ∞ (μ.restrict K) := by
  have hcont := continuousOn_iterated_spatial_fderiv_of_eq_sub_smul hS hW hJS hL hP ha heq N hN
  have happly := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin N => E) F v).continuous.comp_continuousOn
    hcont
  exact (happly.mono hKJW).memLp_top_of_isCompact hK hK.measurableSet

end MemLpIteratedSpatialFDeriv

end Analysis
end DifferentialGeometry

noncomputable section
open Set
open scoped ContDiff
namespace DifferentialGeometry.Analysis

variable {E A B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem contDiffOn_and_continuousOn_spatial_iteratedFDeriv_comp
    {G : ℝ → E → A} {R : A → B} {J : Set ℝ} {V : Set E} {Ω : Set A}
    (hV : IsOpen V) (hΩ : IsOpen Ω)
    (hmap : Set.MapsTo (Function.uncurry G) (J ×ˢ V) Ω)
    (hR : ContDiffOn ℝ ∞ R Ω)
    (hGs : ∀ t ∈ J, ContDiffOn ℝ ∞ (G t) V)
    (hjets : ∀ r : ℕ, ContinuousOn
      (fun p : ℝ × E => iteratedFDeriv ℝ r (G p.1) p.2) (J ×ˢ V)) :
    (∀ t ∈ J, ContDiffOn ℝ ∞ (fun x => R (G t x)) V) ∧
      ∀ r : ℕ, ContinuousOn
        (fun p : ℝ × E => iteratedFDeriv ℝ r (fun x => R (G p.1 x)) p.2) (J ×ˢ V) := by
  have hbase : SpaceJetDiff 0 G J V := fun r => contDiffOn_zero.mpr (hjets r)
  have hcomp : SpaceJetDiff 0 (fun t x => R (G t x)) J V :=
    spaceJet_comp_Icc hV hΩ hmap hR hGs hbase
  refine ⟨?_, fun r => (hcomp r).continuousOn⟩
  intro t ht
  exact hR.comp (hGs t ht) (fun x hx => hmap (x := (t, x)) ⟨ht, hx⟩)

end DifferentialGeometry.Analysis

end

noncomputable section

open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def spatialJetPrefix (n : ℕ) (f : E → F) (x : E) :
    (i : Fin (n + 1)) → E [×i.val]→L[ℝ] F :=
  fun i => iteratedFDeriv ℝ i.val f x

def spatialJetProjection {m n : ℕ} (h : m ≤ n) :
    ((i : Fin (n + 1)) → E [×i.val]→L[ℝ] F) →L[ℝ]
      ((i : Fin (m + 1)) → E [×i.val]→L[ℝ] F) :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (Fin.castLE (Nat.add_le_add_right h 1) i)

@[simp]
theorem spatialJetProjection_apply {m n : ℕ} (h : m ≤ n)
    (v : (i : Fin (n + 1)) → E [×i.val]→L[ℝ] F) (i : Fin (m + 1)) :
    spatialJetProjection h v i = v (Fin.castLE (Nat.add_le_add_right h 1) i) := rfl

@[simp]
theorem spatialJetProjection_spatialJetPrefix {m n : ℕ} (h : m ≤ n)
    (f : E → F) (x : E) :
    spatialJetProjection h (spatialJetPrefix n f x) = spatialJetPrefix m f x := rfl

@[simp]
theorem spatialJetProjection_refl (n : ℕ) :
    spatialJetProjection (E := E) (F := F) (Nat.le_refl n) = ContinuousLinearMap.id ℝ _ := by
  ext v i
  rfl

theorem spatialJetProjection_comp {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    (spatialJetProjection (E := E) (F := F) hlm).comp (spatialJetProjection hmn) =
      spatialJetProjection (hlm.trans hmn) := by
  ext v i
  rfl

theorem continuousOn_spatialJetPrefix {P : Type*} [TopologicalSpace P]
    {S : Set P} {G : P → E → F} {x : P → E} (n : ℕ)
    (h : ∀ r ≤ n, ContinuousOn (fun p => iteratedFDeriv ℝ r (G p) (x p)) S) :
    ContinuousOn (fun p => spatialJetPrefix n (G p) (x p)) S := by
  exact continuousOn_pi.mpr fun i => h i.val (Nat.le_of_lt_succ i.isLt)

theorem hasDerivWithinAt_spatialJetPrefix [CompleteSpace F]
    {G R : ℝ → E → F} {a b : ℝ} {V : Set E} (hV : IsOpen V) (n : ℕ)
    (hGs : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (G t) V)
    (hRs : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (R t) V)
    (hpde : ∀ t ∈ Icc a b, ∀ x ∈ V,
      HasDerivWithinAt (fun s => G s x) (R t x) (Icc a b) t)
    (hRjet : ∀ r ≤ n, ContinuousOn
      (fun p : ℝ × E => iteratedFDeriv ℝ r (R p.1) p.2) (Icc a b ×ˢ V))
    {t : ℝ} (ht : t ∈ Icc a b) {x : E} (hx : x ∈ V) :
    HasDerivWithinAt (fun s => spatialJetPrefix n (G s) x)
      (spatialJetPrefix n (R t) x) (Icc a b) t := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  exact hasDerivWithin_iterF hV i.val hGs hRs hpde
    (fun r hr => hRjet r (hr.trans (Nat.le_of_lt_succ i.isLt))) ht hx

end DifferentialGeometry.Analysis
