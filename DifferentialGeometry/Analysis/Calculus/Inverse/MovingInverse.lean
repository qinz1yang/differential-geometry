module

public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import DifferentialGeometry.Analysis.Calculus.Inverse.MovingImplicit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace DifferentialGeometry
namespace Analysis

open CheegerGromovCompactness

private theorem fderiv_inv_of_local
    {X : Type*}
    [NormedAddCommGroup X] [NormedSpace Real X]
    {f g : X → X} {x y : X}
    (hf : DifferentiableAt Real f x)
    (hg : DifferentiableAt Real g y)
    (hxy : f x = y) (hyx : g y = x)
    (hleft : Filter.EventuallyEq (nhds x) (fun z ↦ g (f z)) id)
    (hright : Filter.EventuallyEq (nhds y) (fun z ↦ f (g z)) id) :
    (fderiv Real f x).IsInvertible := by
  let A : X →L[Real] X := fderiv Real f x
  let B : X →L[Real] X := fderiv Real g y
  have hgfx : HasFDerivAt g B (f x) := by
    simpa only [B, hxy] using hg.hasFDerivAt
  have hfgy : HasFDerivAt f A (g y) := by
    simpa only [A, hyx] using hf.hasFDerivAt
  have hBA' : HasFDerivAt (fun z ↦ g (f z)) (B.comp A) x := by
    exact hgfx.comp x hf.hasFDerivAt
  have hAB' : HasFDerivAt (fun z ↦ f (g z)) (A.comp B) y := by
    exact hfgy.comp y hg.hasFDerivAt
  have hBA : B.comp A = ContinuousLinearMap.id Real X :=
    (hBA'.congr_of_eventuallyEq hleft.symm).unique
      (hasFDerivAt_id (𝕜 := Real) x)
  have hAB : A.comp B = ContinuousLinearMap.id Real X :=
    (hAB'.congr_of_eventuallyEq hright.symm).unique
      (hasFDerivAt_id (𝕜 := Real) y)
  exact ContinuousLinearMap.IsInvertible.of_inverse hAB hBA

private theorem partial_sub_snd
    {X : Type*}
    [NormedAddCommGroup X] [NormedSpace Real X]
    {f : X → X} {p x : X}
    (hf : DifferentiableAt Real f x) :
    partialFDeriv₂ (fun z : X × X ↦ f z.2 - z.1) p x =
      fderiv Real f x := by
  have hcomp : HasFDerivAt (fun z : X × X ↦ f z.2)
      ((fderiv Real f x).comp (ContinuousLinearMap.snd Real X X)) (p, x) := by
    change HasFDerivAt (f ∘ Prod.snd)
      ((fderiv Real f x).comp (ContinuousLinearMap.snd Real X X)) (p, x)
    exact hf.hasFDerivAt.comp (p, x) hasFDerivAt_snd
  have hderiv : fderiv Real (fun z : X × X ↦ f z.2 - z.1) (p, x) =
      (fderiv Real f x).comp (ContinuousLinearMap.snd Real X X) -
        ContinuousLinearMap.fst Real X X :=
    (hcomp.sub hasFDerivAt_fst).fderiv
  rw [partialFDeriv₂, hderiv]
  ext v
  simp

namespace OpenPartialHomeomorph

private theorem exists_symm_cInf_of_contDiffOn
    {X : Type*}
    [NormedAddCommGroup X] [NormedSpace Real X]
    [FiniteDimensional Real X]
    {e : Nat → OpenPartialHomeomorph X X}
    {eInf : OpenPartialHomeomorph X X}
    {Q K U : Set X}
    (hQ : IsOpen Q) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hforward : MapCInfConvergenceOnCompacts Q
      (fun n ↦ (e n : X → X)) eInf)
    (hsource : Filter.Eventually
      (fun n : Nat ↦ closure Q ⊆ (e n).source) Filter.atTop)
    (hstage_cd : ∀ n, ContDiffOn Real ∞ (e n : X → X) Q)
    (hInf_cd : ContDiffOn Real ∞ (eInf : X → X) Q)
    (hInf_symm_cd : ContDiffOn Real ∞
      (eInf.symm : X → X) U)
    (hKt : K ⊆ eInf.target)
    (hKQ : eInf.symm '' K ⊆ Q) :
    ∃ V : Set X,
      IsOpen V ∧ IsCompact (closure V) ∧ K ⊆ V ∧
      closure V ⊆ eInf.target ∧
      eInf.symm '' closure V ⊆ Q ∧
      Filter.Eventually
        (fun n : Nat ↦ closure V ⊆ (e n).target ∧
          Set.MapsTo (e n).symm (closure V) Q) Filter.atTop ∧
      MapCInfConvergenceOnCompacts V
        (fun n ↦ ((e n).symm : X → X)) eInf.symm := by
  let G : Set X := (U ∩ eInf.symm ⁻¹' Q) ∩ eInf.target
  have hGopen : IsOpen G := by
    exact (hInf_symm_cd.continuousOn.isOpen_inter_preimage hU hQ).inter
      eInf.open_target
  have hKG : K ⊆ G := by
    intro w hw
    exact ⟨⟨hKU hw, hKQ ⟨w, hw, rfl⟩⟩, hKt hw⟩
  obtain ⟨W₀, hW₀open, hKW₀, hW₀G, hW₀compact⟩ :=
    exists_open_between_and_isCompact_closure hK hGopen hKG
  let D : Set (X × X) := W₀ ×ˢ Q
  let F : Nat → X × X → X := fun n z ↦ e n z.2 - z.1
  let FInf : X × X → X := fun z ↦ eInf z.2 - z.1
  let PhiInf : X → X := eInf.symm
  have hW₀target : W₀ ⊆ eInf.target := by
    intro w hw
    exact (hW₀G (subset_closure hw)).2
  have hW₀map : Set.MapsTo PhiInf W₀ Q := by
    intro w hw
    exact (hW₀G (subset_closure hw)).1.2
  have hDopen : IsOpen D := hW₀open.prod hQ
  have hF_cd : ∀ n, ContDiffOn Real ∞ (F n) D := by
    intro n
    exact ((hstage_cd n).comp contDiff_snd.contDiffOn
      (fun z hz ↦ hz.2)).sub contDiff_fst.contDiffOn
  have hFInf_cd : ContDiffOn Real ∞ FInf D :=
    (hInf_cd.comp contDiff_snd.contDiffOn
      (fun z hz ↦ hz.2)).sub contDiff_fst.contDiffOn
  have hPhiInf_cd : ContDiffOn Real ∞ PhiInf W₀ :=
    hInf_symm_cd.mono (fun w hw => (hW₀G (subset_closure hw)).1.1)
  have hgraph : Set.MapsTo (fun w ↦ (w, PhiInf w)) W₀ D := by
    intro w hw
    exact ⟨hw, hW₀map hw⟩
  have hroot : ∀ w ∈ W₀, FInf (w, PhiInf w) = 0 := by
    intro w hw
    dsimp only [FInf, PhiInf]
    rw [eInf.right_inv (hW₀target hw), sub_self]
  have hinv : ∀ w ∈ K,
      (partialFDeriv₂ FInf w (PhiInf w)).IsInvertible := by
    intro w hw
    have hwTarget : w ∈ eInf.target := hKt hw
    have hpreQ : eInf.symm w ∈ Q := hKQ ⟨w, hw, rfl⟩
    have hpreSource : eInf.symm w ∈ eInf.source :=
      eInf.map_target hwTarget
    have hfAt : DifferentiableAt Real (eInf : X → X) (eInf.symm w) :=
      (hInf_cd.contDiffAt (hQ.mem_nhds hpreQ)).differentiableAt (by simp)
    have hgAt : DifferentiableAt Real (eInf.symm : X → X) w :=
      (hInf_symm_cd.contDiffAt (hU.mem_nhds (hKU hw))).differentiableAt (by simp)
    have hderiv_inv :
        (fderiv Real (eInf : X → X) (eInf.symm w)).IsInvertible :=
      fderiv_inv_of_local hfAt hgAt (eInf.right_inv hwTarget) rfl
        (eInf.eventually_left_inverse hpreSource)
        (eInf.eventually_right_inverse hwTarget)
    change (partialFDeriv₂ (fun z : X × X ↦ eInf z.2 - z.1)
      w (eInf.symm w)).IsInvertible
    rw [partial_sub_snd hfAt]
    exact hderiv_inv
  obtain ⟨T⟩ := exists_compactRootTube hDopen hW₀open hK hKW₀
    hFInf_cd hPhiInf_cd hgraph hroot hinv
  have hsnd_convergence : MapCInfConvergenceOnCompacts D
      (fun _ : Nat ↦ (fun z : X × X ↦ z.2))
      (fun z : X × X ↦ z.2) :=
    mapCInfConvergence_const (U := D) (fun z : X × X ↦ z.2)
  have he_snd_convergence : MapCInfConvergenceOnCompacts D
      (fun n z ↦ e n z.2) (fun z ↦ eInf z.2) :=
    MapCInfConvergenceOnCompacts.comp hDopen hQ hsnd_convergence hforward
      (fun _ ↦ contDiff_snd.contDiffOn) contDiff_snd.contDiffOn
      hstage_cd hInf_cd
      (fun z hz ↦ hz.2) (fun _ z hz ↦ hz.2)
  have hfst_convergence : MapCInfConvergenceOnCompacts D
      (fun _ : Nat ↦ (fun z : X × X ↦ z.1))
      (fun z : X × X ↦ z.1) :=
    mapCInfConvergence_const (U := D) (fun z : X × X ↦ z.1)
  have hpair_convergence : MapCInfConvergenceOnCompacts D
      (fun n z ↦ (e n z.2, z.1)) (fun z ↦ (eInf z.2, z.1)) :=
    mapCInfConvergence_prodMk hDopen he_snd_convergence hfst_convergence
      (fun n ↦ (hstage_cd n).comp contDiff_snd.contDiffOn
        (fun z hz ↦ hz.2))
      (hInf_cd.comp contDiff_snd.contDiffOn (fun z hz ↦ hz.2))
      (fun _ ↦ contDiff_fst.contDiffOn) contDiff_fst.contDiffOn
  let subMap : X × X → X := fun z ↦ z.1 - z.2
  have hsub_cd : ContDiffOn Real ∞ subMap Set.univ :=
    contDiff_fst.contDiffOn.sub contDiff_snd.contDiffOn
  have hF_convergence : MapCInfConvergenceOnCompacts D F FInf := by
    have hcomp := MapCInfConvergenceOnCompacts.comp hDopen isOpen_univ hpair_convergence
      (mapCInfConvergence_const (U := Set.univ) subMap)
      (fun n ↦ (hstage_cd n).comp contDiff_snd.contDiffOn
          (fun z hz ↦ hz.2) |>.prodMk contDiff_fst.contDiffOn)
      ((hInf_cd.comp contDiff_snd.contDiffOn
          (fun z hz ↦ hz.2)).prodMk contDiff_fst.contDiffOn)
      (fun _ ↦ hsub_cd) hsub_cd
      (fun _ _ ↦ Set.mem_univ _) (fun _ _ _ ↦ Set.mem_univ _)
    simpa only [F, FInf, subMap] using hcomp
  obtain ⟨Nroot, Phi, hPhi_convergence, _hPhi_cd, hspec, _huniq⟩ :=
    T.exists_root_cInf hF_cd hF_convergence
  obtain ⟨V, hVopen, hKV, hVT, hVcompact⟩ :=
    exists_open_between_and_isCompact_closure hK T.isOpen_parameterDomain T.K_subset_parameterDomain
  have hVtarget : closure V ⊆ eInf.target := by
    intro w hw
    have hwW₀ : w ∈ W₀ :=
      T.closure_parameterDomain_subset (subset_closure (hVT hw))
    exact hW₀target hwW₀
  have hVmap : eInf.symm '' closure V ⊆ Q := by
    rintro _ ⟨w, hw, rfl⟩
    have hwW₀ : w ∈ W₀ :=
      T.closure_parameterDomain_subset (subset_closure (hVT hw))
    exact hW₀map hwW₀
  obtain ⟨Nsource, hNsource⟩ := eventually_atTop.mp hsource
  let N : Nat := max Nroot Nsource
  have hselected_Q : ∀ n ≥ N, Set.MapsTo (Phi n) (closure V) Q := by
    intro n hn w hw
    have hnroot : Nroot ≤ n := (Nat.le_max_left _ _).trans hn
    have hwTW : w ∈ T.parameterDomain := hVT hw
    have hsp := hspec n hnroot w (subset_closure hwTW)
    have hpairD : (w, Phi n w) ∈ D := by
      apply T.tube_subset w (subset_closure hwTW)
      rw [Metric.mem_closedBall]
      exact hsp.1.le.trans (by linarith [T.rho_pos])
    exact hpairD.2
  have hstage_target : ∀ n ≥ N, closure V ⊆ (e n).target := by
    intro n hn w hw
    have hnroot : Nroot ≤ n := (Nat.le_max_left _ _).trans hn
    have hnsource : Nsource ≤ n := (Nat.le_max_right _ _).trans hn
    have hPhiQ : Phi n w ∈ Q := hselected_Q n hn hw
    have hPhiSource : Phi n w ∈ (e n).source :=
      hNsource n hnsource (subset_closure hPhiQ)
    have hroot_n := (hspec n hnroot w (subset_closure (hVT hw))).2.1
    have hew : e n (Phi n w) = w := sub_eq_zero.mp hroot_n
    rw [← hew]
    exact (e n).map_source hPhiSource
  have heq_closed : ∀ n ≥ N,
      Set.EqOn (Phi n) (e n).symm (closure V) := by
    intro n hn w hw
    have hnroot : Nroot ≤ n := (Nat.le_max_left _ _).trans hn
    have hnsource : Nsource ≤ n := (Nat.le_max_right _ _).trans hn
    have hPhiQ : Phi n w ∈ Q := hselected_Q n hn hw
    have hPhiSource : Phi n w ∈ (e n).source :=
      hNsource n hnsource (subset_closure hPhiQ)
    have hroot_n := (hspec n hnroot w (subset_closure (hVT hw))).2.1
    have hew : e n (Phi n w) = w := sub_eq_zero.mp hroot_n
    exact ((e n).eq_symm_apply hPhiSource (hstage_target n hn hw)).mpr hew
  have hstage : Filter.Eventually
      (fun n : Nat ↦ closure V ⊆ (e n).target ∧
        Set.MapsTo (e n).symm (closure V) Q) Filter.atTop := by
    apply eventually_atTop.mpr
    refine ⟨N, fun n hn ↦ ⟨hstage_target n hn, ?_⟩⟩
    intro w hw
    rw [← heq_closed n hn hw]
    exact hselected_Q n hn hw
  have hPhi_V : MapCInfConvergenceOnCompacts V Phi PhiInf := by
    intro K' hK' hK'V p
    exact hPhi_convergence K' hK'
      (hK'V.trans (subset_closure.trans hVT)) p
  have heq_eventually : Filter.Eventually
      (fun n : Nat ↦ Set.EqOn ((e n).symm : X → X) (Phi n) V)
      Filter.atTop := by
    apply eventually_atTop.mpr
    refine ⟨N, fun n hn w hw ↦ ?_⟩
    exact (heq_closed n hn (subset_closure hw)).symm
  have hinv_convergence : MapCInfConvergenceOnCompacts V
      (fun n ↦ ((e n).symm : X → X)) eInf.symm := by
    simpa only [PhiInf] using hPhi_V.congr_eventually hVopen
      heq_eventually (fun _ _ ↦ rfl)
  exact ⟨V, hVopen, hVcompact, hKV, hVtarget, hVmap, hstage, hinv_convergence⟩


theorem exists_symm_cInf
    {X : Type*}
    [NormedAddCommGroup X] [NormedSpace Real X]
    [FiniteDimensional Real X]
    {e : Nat → OpenPartialHomeomorph X X}
    {eInf : OpenPartialHomeomorph X X}
    {Q K : Set X}
    (hQ : IsOpen Q) (hK : IsCompact K)
    (hforward : MapCInfConvergenceOnCompacts Q
      (fun n ↦ (e n : X → X)) eInf)
    (hsource : Filter.Eventually
      (fun n : Nat ↦ closure Q ⊆ (e n).source) Filter.atTop)
    (hstage_cd : ∀ n, ContDiffOn Real ∞ (e n : X → X) Q)
    (hInf_cd : ContDiffOn Real ∞ (eInf : X → X) Q)
    (hInf_symm_cd : ContDiffOn Real ∞
      (eInf.symm : X → X) eInf.target)
    (hKt : K ⊆ eInf.target)
    (hKQ : eInf.symm '' K ⊆ Q) :
    ∃ V : Set X,
      IsOpen V ∧ IsCompact (closure V) ∧ K ⊆ V ∧
      closure V ⊆ eInf.target ∧
      eInf.symm '' closure V ⊆ Q ∧
      Filter.Eventually
        (fun n : Nat ↦ closure V ⊆ (e n).target ∧
          Set.MapsTo (e n).symm (closure V) Q) Filter.atTop ∧
      MapCInfConvergenceOnCompacts V
        (fun n ↦ ((e n).symm : X → X)) eInf.symm := by
  exact exists_symm_cInf_of_contDiffOn (U := eInf.target)
    hQ hK eInf.open_target hKt hforward hsource hstage_cd hInf_cd
    hInf_symm_cd hKt hKQ


theorem exists_symm_convergenceOn_ball
    {X : Type*}
    [NormedAddCommGroup X] [NormedSpace Real X]
    [FiniteDimensional Real X]
    {e : Nat → OpenPartialHomeomorph X X}
    {eInf : OpenPartialHomeomorph X X}
    {Q : Set X} {delta : Real}
    (hQ : IsOpen Q)
    (hforward : MapCInfConvergenceOnCompacts Q
      (fun n ↦ (e n : X → X)) eInf)
    (hsource : Filter.Eventually
      (fun n : Nat ↦ closure Q ⊆ (e n).source) Filter.atTop)
    (hstage_cd : ∀ n, ContDiffOn Real ∞ (e n : X → X) Q)
    (hdelta : 0 < delta)
    (htarget : ∀ n, Metric.closedBall 0 delta ⊆ (e n).target)
    (htargetInf : Metric.closedBall 0 delta ⊆ eInf.target)
    (hInf_cd : ContDiffOn Real ∞ eInf (interior eInf.source))
    (hInf_symm_cd : ContDiffOn Real ∞ eInf.symm (Metric.ball 0 delta))
    (hbase : eInf.symm 0 ∈ Q) :
    ∃ delta₀ : Real,
      0 < delta₀ ∧ delta₀ < delta ∧
      eInf.symm '' Metric.closedBall 0 delta₀ ⊆ Q ∧
      Filter.Eventually
        (fun n : Nat ↦ Set.MapsTo (e n).symm
          (Metric.closedBall 0 delta₀) Q) Filter.atTop ∧
      MapCInfConvergenceOnCompacts (Metric.ball 0 delta₀)
        (fun n ↦ ((e n).symm : X → X)) eInf.symm := by
  let Q' : Set X := Q ∩ interior eInf.source
  have _htarget := htarget
  have hQ' : IsOpen Q' := hQ.inter isOpen_interior
  have hzeroClosed : (0 : X) ∈ Metric.closedBall (0 : X) delta := by
    simp only [Metric.mem_closedBall, dist_self, hdelta.le]
  have hzeroTarget : (0 : X) ∈ eInf.target := htargetInf hzeroClosed
  have hzeroSource : eInf.symm 0 ∈ eInf.source := eInf.map_target hzeroTarget
  have hzeroInterior : eInf.symm 0 ∈ interior eInf.source :=
    mem_interior_iff_mem_nhds.mpr (eInf.open_source.mem_nhds hzeroSource)
  have hzeroQ' : eInf.symm 0 ∈ Q' := ⟨hbase, hzeroInterior⟩
  have hzeroBall : (0 : X) ∈ Metric.ball (0 : X) delta := by
    simpa only [Metric.mem_ball, dist_self] using hdelta
  have hforward' : MapCInfConvergenceOnCompacts Q'
      (fun n => (e n : X → X)) eInf := by
    intro K hK hKQ' p
    exact hforward K hK (hKQ'.trans inter_subset_left) p
  have hsource' : Filter.Eventually
      (fun n : Nat => closure Q' ⊆ (e n).source) Filter.atTop := by
    filter_upwards [hsource] with n hn
    exact (closure_mono inter_subset_left).trans hn
  have hstage_cd' : ∀ n, ContDiffOn Real ∞ (e n : X → X) Q' :=
    fun n => (hstage_cd n).mono inter_subset_left
  have hInf_cd' : ContDiffOn Real ∞ (eInf : X → X) Q' :=
    hInf_cd.mono inter_subset_right
  have hKt : ({0} : Set X) ⊆ eInf.target := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact hzeroTarget
  have hKQ : eInf.symm '' ({0} : Set X) ⊆ Q' := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact hzeroQ'
  obtain ⟨V, hVopen, _hVcompact, hzeroV, _hVtarget, hVpre, hVstage, hVconv⟩ :=
    exists_symm_cInf_of_contDiffOn (Q := Q') (K := ({0} : Set X))
      (U := Metric.ball (0 : X) delta) hQ' isCompact_singleton
      Metric.isOpen_ball (by simpa only [Set.singleton_subset_iff] using hzeroBall)
      hforward' hsource' hstage_cd' hInf_cd' hInf_symm_cd hKt hKQ
  obtain ⟨r, hr, hrsub⟩ :=
    Metric.mem_nhds_iff.mp
      (hVopen.mem_nhds (hzeroV (show (0 : X) ∈ ({0} : Set X) by simp)))
  let delta0 : Real := min (r / 2) (delta / 2)
  have hdelta0 : 0 < delta0 := lt_min (half_pos hr) (half_pos hdelta)
  have hdelta0r : delta0 < r :=
    (min_le_left _ _).trans_lt (half_lt_self hr)
  have hdelta0delta : delta0 < delta :=
    (min_le_right _ _).trans_lt (half_lt_self hdelta)
  have hballV : Metric.closedBall (0 : X) delta0 ⊆ V := by
    intro z hz
    apply hrsub
    rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp hz).trans_lt hdelta0r
  have himage : eInf.symm '' Metric.closedBall (0 : X) delta0 ⊆ Q := by
    intro w hw
    exact (hVpre (Set.image_mono
      (fun z hz => subset_closure (hballV hz)) hw)).1
  have hstageMap : Filter.Eventually
      (fun n : Nat => Set.MapsTo (e n).symm
        (Metric.closedBall (0 : X) delta0) Q) Filter.atTop := by
    filter_upwards [hVstage] with n hn w hw
    exact (hn.2 (subset_closure (hballV hw))).1
  have hconv : MapCInfConvergenceOnCompacts
      (Metric.ball (0 : X) delta0)
      (fun n => ((e n).symm : X → X)) eInf.symm := by
    intro K hK hKU p
    exact hVconv K hK
      (hKU.trans (Metric.ball_subset_closedBall.trans hballV)) p
  exact ⟨delta0, hdelta0, hdelta0delta, himage, hstageMap, hconv⟩


end OpenPartialHomeomorph
end Analysis
end DifferentialGeometry
