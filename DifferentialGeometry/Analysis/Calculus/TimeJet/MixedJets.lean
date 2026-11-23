module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter
public import DifferentialGeometry.Analysis.Calculus.TimeJet.Commutation
public import DifferentialGeometry.Analysis.Calculus.TimeJet.Matching

@[expose] public section
section

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace DifferentialGeometry.Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem time_derivWithin_contDiffOn {G : ℝ → E → F} {J : Set ℝ} {V : Set E}
    (hJ : UniqueDiffOn ℝ J) (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (J ×ˢ V)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => derivWithin (fun t => G t p.2) J p.1) (J ×ˢ V) := by
  have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ (Function.uncurry G) (J ×ˢ V)) (J ×ˢ V) :=
    hG.fderivWithin (hJ.prod hV.uniqueDiffOn) (by simp)
  have hd := hfd.clm_apply (contDiffOn_const (c := ((1, 0) : ℝ × E)))
  apply hd.congr
  intro p hp
  have hh : HasDerivWithinAt (fun t : ℝ => (t, p.2)) ((1, 0) : ℝ × E) J p.1 :=
    (hasDerivWithinAt_id p.1 J).prodMk (hasDerivWithinAt_const p.1 J p.2)
  have hm : MapsTo (fun t : ℝ => (t, p.2)) J (J ×ˢ V) := fun t ht => ⟨ht, hp.2⟩
  exact ((hG.differentiableOn (by simp) p hp).hasFDerivWithinAt.comp_hasDerivWithinAt
    p.1 hh hm).derivWithin (hJ p.1 hp.1)

theorem time_iteratedDerivWithin_contDiffOn {G : ℝ → E → F} {J : Set ℝ} {V : Set E}
    (hJ : UniqueDiffOn ℝ J) (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (J ×ˢ V)) (b : ℕ) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => iteratedDerivWithin b (fun t => G t p.2) J p.1) (J ×ˢ V) := by
  induction b generalizing G with
  | zero => exact hG
  | succ b ih =>
    have hh := ih (G := fun t x => derivWithin (fun s => G s x) J t)
      (time_derivWithin_contDiffOn hJ hV hG)
    simpa only [iteratedDerivWithin_succ'] using hh

theorem mixed_endpoint_jets_contDiffOn {G : ℝ → E → F} {J : Set ℝ} {V : Set E}
    (hJ : UniqueDiffOn ℝ J) (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (J ×ˢ V)) (a b : ℕ) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => iteratedDerivWithin b
        (fun t => iteratedFDeriv ℝ a (G t) p.2) J p.1) (J ×ˢ V) :=
  time_iteratedDerivWithin_contDiffOn (G := fun t x => iteratedFDeriv ℝ a (G t) x) hJ hV
    (spatial_iteratedFDeriv_contDiffOn hV hG a) b

end DifferentialGeometry.Analysis
end
end

noncomputable section
open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem scalar_spatial_jets_contDiffOn
    {G : ℝ → ℝ → F} {J V : Set ℝ}
    (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (J ×ˢ V)) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => iteratedDeriv j (G q.1) q.2) (J ×ˢ V) := by
  simpa only [iteratedDeriv_eq_equiv_comp, Function.comp_def] using
    (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin j) F).symm.contDiff.comp_contDiffOn
      (spatial_iteratedFDeriv_contDiffOn hV hG j)

theorem contDiffOn_iteratedDerivWithin_iteratedDeriv
    {G : ℝ → ℝ → F} {J V : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (J ×ˢ V)) (k j : ℕ) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ => iteratedDerivWithin k
        (fun t => iteratedDeriv j (G t) q.2) J q.1) (J ×ˢ V) :=
  time_iteratedDerivWithin_contDiffOn (G := fun t x => iteratedDeriv j (G t) x) hJ hV
    (scalar_spatial_jets_contDiffOn hV hG j) k

theorem fderivWithin_prod_eq_partials
    {H : ℝ × ℝ → F} {J V : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (hV : IsOpen V)
    (hH : DifferentiableOn ℝ H (J ×ˢ V)) {q : ℝ × ℝ} (hq : q ∈ J ×ˢ V) :
    fderivWithin ℝ H (J ×ˢ V) q =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (derivWithin (fun t => H (t, q.2)) J q.1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (deriv (fun x => H (q.1, x)) q.2) := by
  have ht : derivWithin (fun t => H (t, q.2)) J q.1 =
      fderivWithin ℝ H (J ×ˢ V) q (1, 0) := by
    have hh : HasDerivWithinAt (fun t : ℝ => (t, q.2)) ((1, 0) : ℝ × ℝ) J q.1 :=
      (hasDerivWithinAt_id q.1 J).prodMk (hasDerivWithinAt_const q.1 J q.2)
    have hm : MapsTo (fun t : ℝ => (t, q.2)) J (J ×ˢ V) := fun t ht => ⟨ht, hq.2⟩
    exact ((hH q hq).hasFDerivWithinAt.comp_hasDerivWithinAt q.1 hh hm).derivWithin
      (hJ q.1 hq.1)
  have hx : deriv (fun x => H (q.1, x)) q.2 =
      fderivWithin ℝ H (J ×ˢ V) q (0, 1) := by
    have hh : HasDerivWithinAt (fun x : ℝ => (q.1, x)) ((0, 1) : ℝ × ℝ) V q.2 :=
      (hasDerivWithinAt_const q.2 V q.1).prodMk (hasDerivWithinAt_id q.2 V)
    have hm : MapsTo (fun x : ℝ => (q.1, x)) V (J ×ˢ V) := fun x hx => ⟨hq.1, hx⟩
    exact (((hH q hq).hasFDerivWithinAt.comp_hasDerivWithinAt q.2 hh hm).hasDerivAt
      (hV.mem_nhds hq.2)).deriv
  apply ContinuousLinearMap.ext
  intro z
  have hz : z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  calc
    fderivWithin ℝ H (J ×ˢ V) q z =
        z.1 • fderivWithin ℝ H (J ×ˢ V) q (1, 0) +
          z.2 • fderivWithin ℝ H (J ×ˢ V) q (0, 1) := by
      conv_lhs => rw [hz]
      simp only [map_add, map_smul]
    _ = _ := by rw [← ht, ← hx]; rfl

private theorem deriv_scalar_mixed_jets
    {G : ℝ → ℝ → F} {J V : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (hacc : J ⊆ closure (interior J)) (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (J ×ˢ V))
    (k j : ℕ) {t x : ℝ} (ht : t ∈ J) (hx : x ∈ V) :
    deriv (fun y => iteratedDerivWithin k
      (fun s => iteratedDeriv j (G s) y) J t) x =
      iteratedDerivWithin k (fun s => iteratedDeriv (j + 1) (G s) x) J t := by
  have hs := scalar_spatial_jets_contDiffOn hV hG j
  have hcomm := fderiv_iteratedDerivWithin_time_comm
    (G := fun s y => iteratedDeriv j (G s) y) hJ hacc hV k ht hx hs
  have hc : ContDiffOn ℝ ∞
      (fun s => fderiv ℝ (fun y => iteratedDeriv j (G s) y) x) J :=
    (spatialFDeriv_contDiffOn (G := fun s y => iteratedDeriv j (G s) y) hJ hV hs).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun s hs => ⟨hs, hx⟩)
  have hev := iteratedDerivWithin_clm_comp (n := k) (ContinuousLinearMap.apply ℝ F (1 : ℝ))
    ((hc t ht).of_le (WithTop.coe_le_coe.mpr le_top : (k : ℕ∞ω) ≤ ∞)) hJ ht
  calc
    deriv (fun y => iteratedDerivWithin k
        (fun s => iteratedDeriv j (G s) y) J t) x =
        (iteratedDerivWithin k
          (fun s => fderiv ℝ (fun y => iteratedDeriv j (G s) y) x) J t) 1 :=
      congrArg (fun L : ℝ →L[ℝ] F => L 1) hcomm
    _ = iteratedDerivWithin k
        (fun s => deriv (fun y => iteratedDeriv j (G s) y) x) J t := hev.symm
    _ = _ := by simp only [iteratedDeriv_succ]

theorem fderivWithin_iteratedDerivWithin_iteratedDeriv
    {G : ℝ → ℝ → F} {J V : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (hacc : J ⊆ closure (interior J)) (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (J ×ˢ V))
    (k j : ℕ) {q : ℝ × ℝ} (hq : q ∈ J ×ˢ V) :
    fderivWithin ℝ
        (fun q : ℝ × ℝ => iteratedDerivWithin k
          (fun t => iteratedDeriv j (G t) q.2) J q.1) (J ×ˢ V) q =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (iteratedDerivWithin (k + 1) (fun t => iteratedDeriv j (G t) q.2) J q.1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (iteratedDerivWithin k (fun t => iteratedDeriv (j + 1) (G t) q.2) J q.1) := by
  rw [fderivWithin_prod_eq_partials hJ hV
    ((contDiffOn_iteratedDerivWithin_iteratedDeriv hJ hV hG k j).differentiableOn (by simp)) hq]
  rw [deriv_scalar_mixed_jets hJ hacc hV hG k j hq.1 hq.2]
  simp only [iteratedDerivWithin_succ]

theorem continuousOn_iteratedFDerivWithin_of_mixed_derivatives
    {P : Type*} [TopologicalSpace P] {S : Set P} {J V : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (hacc : J ⊆ closure (interior J)) (hV : IsOpen V)
    {G : P → ℝ → ℝ → F}
    (hG : ∀ p ∈ S, ContDiffOn ℝ ∞ (Function.uncurry (G p)) (J ×ˢ V))
    (hmixed : ∀ k j : ℕ, ContinuousOn
      (fun q : P × ℝ × ℝ => iteratedDerivWithin k
        (fun t => iteratedDeriv j (G q.1 t) q.2.2) J q.2.1) (S ×ˢ J ×ˢ V))
    (n : ℕ) :
    ContinuousOn
      (fun q : P × ℝ × ℝ => iteratedFDerivWithin ℝ n
        (Function.uncurry (G q.1)) (J ×ˢ V) q.2) (S ×ˢ J ×ˢ V) := by
  let H : ℕ → ℕ → P → ℝ × ℝ → F := fun k j p q =>
    iteratedDerivWithin k (fun t => iteratedDeriv j (G p t) q.2) J q.1
  let T : F →L[ℝ] (ℝ × ℝ →L[ℝ] F) :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) F (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let X : F →L[ℝ] (ℝ × ℝ →L[ℝ] F) :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) F (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hu : UniqueDiffOn ℝ (J ×ˢ V) := hJ.prod hV.uniqueDiffOn
  have hs (k j : ℕ) (p : P) (hp : p ∈ S) : ContDiffOn ℝ ∞ (H k j p) (J ×ˢ V) :=
    contDiffOn_iteratedDerivWithin_iteratedDeriv hJ hV (hG p hp) k j
  have hd (k j : ℕ) (p : P) (hp : p ∈ S) :
      EqOn (fderivWithin ℝ (H k j p) (J ×ˢ V))
        (fun q => T (H (k + 1) j p q) + X (H k (j + 1) p q)) (J ×ˢ V) := by
    intro q hq
    exact fderivWithin_iteratedDerivWithin_iteratedDeriv hJ hacc hV (hG p hp) k j hq
  have hall (m : ℕ) : ∀ k j : ℕ, ContinuousOn
      (fun q : P × ℝ × ℝ => iteratedFDerivWithin ℝ m (H k j q.1) (J ×ˢ V) q.2)
      (S ×ˢ J ×ˢ V) := by
    induction m with
    | zero =>
      intro k j
      exact (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) F).symm.continuous.comp_continuousOn
        (hmixed k j)
    | succ m ih =>
      intro k j
      let : ContinuousAdd
          (ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] F)) :=
        ContinuousMultilinearMap.instIsTopologicalAddGroup.toContinuousAdd
      have htcont := (T.continuous_postcomp_continuousMultilinearMap
        (E := fun _ : Fin m => ℝ × ℝ)).comp_continuousOn (ih (k + 1) j)
      have hxcont := (X.continuous_postcomp_continuousMultilinearMap
        (E := fun _ : Fin m => ℝ × ℝ)).comp_continuousOn (ih k (j + 1))
      have hc := htcont.add hxcont
      have hc' :=
        (continuousMultilinearCurryRightEquiv' ℝ m (ℝ × ℝ) F).symm.continuous.comp_continuousOn hc
      apply hc'.congr
      intro q hq
      dsimp only [Function.comp_apply, Pi.add_apply]
      rw [iteratedFDerivWithin_succ_eq_comp_right hu hq.2]
      change (continuousMultilinearCurryRightEquiv' ℝ m (ℝ × ℝ) F).symm
          (iteratedFDerivWithin ℝ m (fderivWithin ℝ (H k j q.1) (J ×ˢ V))
            (J ×ˢ V) q.2) =
        (continuousMultilinearCurryRightEquiv' ℝ m (ℝ × ℝ) F).symm
          (T.compContinuousMultilinearMap
              (iteratedFDerivWithin ℝ m (H (k + 1) j q.1) (J ×ˢ V) q.2) +
            X.compContinuousMultilinearMap
              (iteratedFDerivWithin ℝ m (H k (j + 1) q.1) (J ×ˢ V) q.2))
      apply congrArg (continuousMultilinearCurryRightEquiv' ℝ m (ℝ × ℝ) F).symm
      rw [iteratedFDerivWithin_congr (hd k j q.1 hq.1) hq.2 m]
      have ht : ContDiffWithinAt ℝ m (H (k + 1) j q.1) (J ×ˢ V) q.2 :=
        (hs (k + 1) j q.1 hq.1 q.2 hq.2).of_le (WithTop.coe_le_coe.mpr le_top)
      have hx : ContDiffWithinAt ℝ m (H k (j + 1) q.1) (J ×ˢ V) q.2 :=
        (hs k (j + 1) q.1 hq.1 q.2 hq.2).of_le (WithTop.coe_le_coe.mpr le_top)
      calc
        iteratedFDerivWithin ℝ m
            (fun z => T (H (k + 1) j q.1 z) + X (H k (j + 1) q.1 z)) (J ×ˢ V) q.2 =
            iteratedFDerivWithin ℝ m (T ∘ H (k + 1) j q.1) (J ×ˢ V) q.2 +
              iteratedFDerivWithin ℝ m (X ∘ H k (j + 1) q.1) (J ×ˢ V) q.2 := by
          simpa only [Function.comp_def] using fun_iteratedFDerivWithin_add_apply
            (ht.continuousLinearMap_comp T) (hx.continuousLinearMap_comp X) hu hq.2
        _ = _ := by
          rw [T.iteratedFDerivWithin_comp_left ht hu hq.2 le_rfl,
            X.iteratedFDerivWithin_comp_left hx hu hq.2 le_rfl]
  simpa only [H, iteratedDerivWithin_zero, iteratedDeriv_zero, Function.uncurry_def]
    using hall n 0 0

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis

private theorem continuousOn_iteratedFDerivWithin_directional_family
    {P E F : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set P} {A : Set E} (hA : UniqueDiffOn ℝ A)
    (H : P → E → F)
    (hH : ∀ p ∈ S, ContDiffOn ℝ ∞ (H p) A)
    (hjet : ∀ n : ℕ, ContinuousOn
      (fun q : P × E => iteratedFDerivWithin ℝ n (H q.1) A q.2) (S ×ˢ A))
    (v : E) (n : ℕ) :
    ContinuousOn
      (fun q : P × E => iteratedFDerivWithin ℝ n
        (fun x => fderivWithin ℝ (H q.1) A x v) A q.2) (S ×ˢ A) := by
  let L : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
  have hc := (L.continuous_postcomp_continuousMultilinearMap
    (E := fun _ : Fin n => E)).comp_continuousOn
      ((continuousMultilinearCurryRightEquiv' ℝ n E F).continuous.comp_continuousOn
        (hjet (n + 1)))
  apply hc.congr
  intro q hq
  have hd : ContDiffWithinAt ℝ n (fderivWithin ℝ (H q.1) A) A q.2 :=
    ((hH q.1 hq.1).fderivWithin hA (m := ∞) (by simp) q.2 hq.2).of_le
      (WithTop.coe_le_coe.mpr le_top)
  change iteratedFDerivWithin ℝ n (L ∘ fderivWithin ℝ (H q.1) A) A q.2 =
    L.compContinuousMultilinearMap
      ((continuousMultilinearCurryRightEquiv' ℝ n E F)
        (iteratedFDerivWithin ℝ (n + 1) (H q.1) A q.2))
  rw [L.iteratedFDerivWithin_comp_left hd hA hq.2 le_rfl,
    iteratedFDerivWithin_succ_eq_comp_right hA hq.2]
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem continuousOn_mixed_derivatives_of_iteratedFDerivWithin
    {P : Type*} [TopologicalSpace P] {S : Set P} {J V : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (hV : IsOpen V)
    {G : P → ℝ → ℝ → F}
    (hG : ∀ p ∈ S, ContDiffOn ℝ ∞ (Function.uncurry (G p)) (J ×ˢ V))
    (hfull : ∀ n : ℕ, ContinuousOn
      (fun q : P × ℝ × ℝ => iteratedFDerivWithin ℝ n
        (Function.uncurry (G q.1)) (J ×ˢ V) q.2) (S ×ˢ J ×ˢ V))
    (k j : ℕ) :
    ContinuousOn
      (fun q : P × ℝ × ℝ => iteratedDerivWithin k
        (fun t => iteratedDeriv j (G q.1 t) q.2.2) J q.2.1) (S ×ˢ J ×ˢ V) := by
  let H : ℕ → ℕ → P → ℝ × ℝ → F := fun a b p q =>
    iteratedDerivWithin a (fun t => iteratedDeriv b (G p t) q.2) J q.1
  have hu : UniqueDiffOn ℝ (J ×ˢ V) := hJ.prod hV.uniqueDiffOn
  have hs (a b : ℕ) (p : P) (hp : p ∈ S) :
      ContDiffOn ℝ ∞ (H a b p) (J ×ˢ V) :=
    contDiffOn_iteratedDerivWithin_iteratedDeriv hJ hV (hG p hp) a b
  have hspace (b : ℕ) : ∀ n : ℕ, ContinuousOn
      (fun q : P × ℝ × ℝ => iteratedFDerivWithin ℝ n
        (H 0 b q.1) (J ×ˢ V) q.2) (S ×ˢ J ×ˢ V) := by
    induction b with
    | zero =>
      simpa only [H, iteratedDerivWithin_zero, iteratedDeriv_zero,
        Function.uncurry_def] using hfull
    | succ b ih =>
      intro n
      have hc := continuousOn_iteratedFDerivWithin_directional_family
        (H := H 0 b) hu (hs 0 b) ih ((0, 1) : ℝ × ℝ) n
      apply hc.congr
      intro q hq
      apply iteratedFDerivWithin_congr (s := J ×ˢ V) ?_ hq.2 n
      intro z hz
      have hd := congrArg (fun L : (ℝ × ℝ) →L[ℝ] F => L (0, 1))
        (fderivWithin_prod_eq_partials hJ hV
          ((hs 0 b q.1 hq.1).differentiableOn (by simp)) hz)
      simpa only [H, iteratedDerivWithin_zero, iteratedDeriv_succ,
        add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        zero_smul, one_smul, zero_add, add_zero] using hd.symm
  have hall (a : ℕ) : ∀ b n : ℕ, ContinuousOn
      (fun q : P × ℝ × ℝ => iteratedFDerivWithin ℝ n
        (H a b q.1) (J ×ˢ V) q.2) (S ×ˢ J ×ˢ V) := by
    induction a with
    | zero => exact hspace
    | succ a ih =>
      intro b n
      have hc := continuousOn_iteratedFDerivWithin_directional_family
        (H := H a b) hu (hs a b) (ih b) ((1, 0) : ℝ × ℝ) n
      apply hc.congr
      intro q hq
      apply iteratedFDerivWithin_congr (s := J ×ˢ V) ?_ hq.2 n
      intro z hz
      have hd := congrArg (fun L : (ℝ × ℝ) →L[ℝ] F => L (1, 0))
        (fderivWithin_prod_eq_partials hJ hV
          ((hs a b q.1 hq.1).differentiableOn (by simp)) hz)
      simpa only [H, iteratedDerivWithin_succ, add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', zero_smul, one_smul, zero_add, add_zero] using hd.symm
  have hc := (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) F).continuous.comp_continuousOn
    (hall k j 0)
  simpa only [iteratedFDerivWithin_zero_eq_comp, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply, H] using hc

end DifferentialGeometry.Analysis
