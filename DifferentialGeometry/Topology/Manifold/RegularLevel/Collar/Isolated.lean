import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.SmoothEmbedding
import DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype
import DifferentialGeometry.Topology.Manifold.MFDeriv.Interior
import DifferentialGeometry.Topology.Manifold.MFDeriv.ModelTransport
import DifferentialGeometry.Topology.Manifold.OpenSubtype
import DifferentialGeometry.Topology.Manifold.ModelChangeRoundtrip
import DifferentialGeometry.Topology.Manifold.RegularLevel.Collar.ManifoldFlow
import DifferentialGeometry.Topology.SigmaCompactOpen

set_option autoImplicit false

noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Manifold.RegularLevel

variable {m : ℕ} {E ES H HS M S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S]
  [CompactSpace S] [Nonempty S]

theorem exists_signed_collar_of_isolated_level
    (eE : E ≃L[ℝ] MorseModel (m + 1))
    (O : TopologicalSpace.Opens M) [BoundarylessManifold I O]
    (f : M → ℝ) (c : ℝ) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f O)
    (param : S → M) (hparam : IsSmoothEmbedding IS I ∞ param)
    (hSO : range param ⊆ O) (hlev : ∀ x ∈ O, f x = c ↔ x ∈ range param)
    (hreg : ∀ z, mfderiv I 𝓘(ℝ, ℝ) f (param z) ≠ 0) :
    ∃ (δ : ℝ) (_ : 0 < δ)
      (Φ : PartialDiffeomorph (IS.prod 𝓘(ℝ, ℝ)) I (S × ℝ) M ∞),
      Φ.source = univ ×ˢ Ioo (-1) 1 ∧ Φ.target ⊆ O ∧
      (∀ z, Φ (z, 0) = param z) ∧ ∀ p ∈ Φ.source, f (Φ p) = c + δ * p.2 := by
  classical
  let IE : ModelWithCorners ℝ E E := 𝓘(ℝ, E)
  let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := O)
  have hMInt : IsManifold IE ∞ O := DifferentialGeometry.Manifold.interiorIsManifold I ∞
  let J : ModelWithCorners ℝ (MorseModel (m + 1)) E := IE.transContinuousLinearEquiv eE
  let _ : IsManifold J ∞ O :=
    (ContinuousLinearEquiv.isManifold_transContinuousLinearEquiv_iff (I := IE) eE).mpr hMInt
  let _ : J.Boundaryless := ModelWithCorners.boundaryless_transContinuousLinearEquiv IE eE
  let _ : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I O.isOpen)
  let f' : O → ℝ := fun x => f x
  have hfat : ∀ x : O, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x :=
    fun x => hf.contMDiffAt (O.isOpen.mem_nhds x.2)
  have hvalIE : ContMDiff IE I ∞ (Subtype.val : O → M) :=
    (contMDiff_subtype_val (I := I) (n := ∞) (U := O)).comp
      (DifferentialGeometry.Manifold.contMDiff_interiorAtlas_id I ∞)
  have hfO_I : ContMDiff I 𝓘(ℝ, ℝ) ∞ f' :=
    fun x => (hfat x).comp x (contMDiff_subtype_val (I := I) (n := ∞) (U := O) x)
  have hfInt : ContMDiff IE 𝓘(ℝ, ℝ) ∞ f' :=
    fun x => (hfat x).comp x (hvalIE x)
  have hfJ : ContMDiff J 𝓘(ℝ, ℝ) ∞ f' :=
    (eE.contMDiff_transContinuousLinearEquiv_left).mpr hfInt
  let pO : S → O := fun z => ⟨param z, hSO (mem_range_self z)⟩
  have hpO_I : ContMDiff IS I ∞ pO := by
    apply (ContMDiff.subtypeVal_comp_iff O pO).mp
    change ContMDiff IS I ∞ param
    exact hparam.contMDiff
  have hpO_IE : ContMDiff IS IE ∞ pO :=
    (DifferentialGeometry.Manifold.contMDiff_id_interiorAtlas I ∞).comp hpO_I
  have hpO : ContMDiff IS J ∞ pO :=
    (eE.contMDiff_transContinuousLinearEquiv_right).mpr hpO_IE
  have hlevO : ∀ x : O, f' x = c → ∃ z, pO z = x := by
    intro x hx
    obtain ⟨z, hz⟩ := (hlev x x.2).mp hx
    exact ⟨z, Subtype.ext hz⟩
  have hK : IsCompact {x : O | f' x = c} := by
    have hset : {x : O | f' x = c} = range pO := by
      ext x
      constructor
      · exact hlevO x
      · rintro ⟨z, rfl⟩
        exact (hlev (pO z) (pO z).2).mpr (mem_range_self z)
    rw [hset]
    exact isCompact_range hpO.continuous
  have hsubDeriv : ∀ x : O,
      mfderiv I 𝓘(ℝ, ℝ) f' x = mfderiv I 𝓘(ℝ, ℝ) f (x : M) := by
    intro x
    dsimp only [f']
    change mfderiv I 𝓘(ℝ, ℝ) (f ∘ Subtype.val) x =
      mfderiv I 𝓘(ℝ, ℝ) f (x : M)
    have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (x : M) :=
      (hfat x).mdifferentiableAt (by simp)
    have hc := mfderiv_comp (I' := I) x hfd
      ((contMDiff_subtype_val (I := I) (n := ∞) (U := O) x).mdifferentiableAt (by simp))
    have hc' : mfderiv I 𝓘(ℝ, ℝ) (f ∘ Subtype.val) x =
        (mfderiv I 𝓘(ℝ, ℝ) f (x : M)).comp
          (mfderiv I I (Subtype.val : O → M) x) := hc
    rw [hc']
    ext v
    rw [ContinuousLinearMap.comp_apply, DifferentialGeometry.mfderiv_subtype_val_apply]
    rfl
  have hrIE : ∀ x : O, f' x = c →
      mfderiv IE 𝓘(ℝ, ℝ) f' x ≠ 0 := by
    intro x hx hzero
    obtain ⟨z, hz⟩ := hlevO x hx
    apply hreg z
    have hIEeq : mfderiv IE 𝓘(ℝ, ℝ) f' x = mfderiv I 𝓘(ℝ, ℝ) f' x :=
      DifferentialGeometry.Manifold.mfderiv_interiorAtlas I hfO_I x
    have hxzero : mfderiv I 𝓘(ℝ, ℝ) f (x : M) = 0 :=
      hsubDeriv x ▸ (hIEeq ▸ hzero)
    have hxz : (x : M) = param z := (congrArg Subtype.val hz).symm
    rw [hxz] at hxzero
    exact hxzero
  have hJeq : ∀ x : O,
      mfderiv J 𝓘(ℝ, ℝ) f' x =
        (mfderiv IE 𝓘(ℝ, ℝ) f' x).comp eE.symm.toContinuousLinearMap :=
    fun x => DifferentialGeometry.Manifold.mfderiv_transContinuousLinearEquiv IE eE
      ((hfInt x).mdifferentiableAt (by simp))
  have hr : ∀ x : O, f' x = c → mfderiv J 𝓘(ℝ, ℝ) f' x ≠ 0 := by
    intro x hx hzero
    apply hrIE x hx
    have hzcomp : (mfderiv IE 𝓘(ℝ, ℝ) f' x).comp eE.symm.toContinuousLinearMap = 0 := by
      rw [← hJeq x]
      exact hzero
    ext v
    let v' : E := v
    have hv := congrArg (fun L => L (eE v')) hzcomp
    change (mfderiv IE 𝓘(ℝ, ℝ) f' x) (eE.symm (eE v')) = 0 at hv
    rw [ContinuousLinearEquiv.symm_apply_apply] at hv
    change (mfderiv IE 𝓘(ℝ, ℝ) f' x) v' = 0
    exact hv
  obtain ⟨r, hr0, U', F, hF, e, hfwd, hback, htime, hval, hzero⟩ :=
    exists_flowCollar_of_compact_regularLevel_manifold J hfJ c hK hr
  have hτ : ∀ s ∈ Ioo (-1 : ℝ) 1, -(r * s) ∈ Ioo (-r) r := by
    intro s hs
    constructor <;> nlinarith [hs.1, hs.2]
  let lvl : S → {x : O // f' x = c} := fun z => ⟨pO z, (hlev (pO z) (pO z).2).mpr (mem_range_self z)⟩
  let toFun : S × ℝ → M := fun p => (F (pO p.1, -(r * p.2)) : O).val
  have hFe : ∀ (z : S) (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1),
      F (pO z, -(r * s)) = (e (lvl z, ⟨-(r * s), hτ s hs⟩) : O) := by
    intro z s hs
    rw [hfwd]
  let x₀ : O := pO (Classical.arbitrary S)
  let toO : M → O := fun y => if h : y ∈ O then ⟨y, h⟩ else x₀
  have htoO : ∀ x : O, toO x.val = x := fun x => by
    simp [toO, x.2]
  let back : O → O := fun x => F (x, f' x - c)
  let backM : O → M := fun x => (back x : M)
  have hbackU : ∀ w : U', back (w : O) = (e.symm w).1 := by
    intro w
    simp only [back]
    rw [hback w]
  have hbackR : ∀ w : U', backM (w : O) ∈ range param := by
    intro w
    obtain ⟨z, hz⟩ := hlevO _ (e.symm w).1.2
    refine ⟨z, ?_⟩
    have hb : backM (w : O) = ((e.symm w).1 : M) := congrArg Subtype.val (hbackU w)
    rw [hb]
    exact congrArg Subtype.val hz
  let invFun : M → S × ℝ := fun y => (Function.invFun param (backM (toO y)), (f y - c) / r)
  have hinj : Injective pO := fun a b h => hparam.isEmbedding.injective (congrArg Subtype.val h)
  have hmapS : ∀ p ∈ (univ ×ˢ Ioo (-1 : ℝ) 1 : Set (S × ℝ)),
      toFun p ∈ Subtype.val '' (U' : Set O) := by
    rintro ⟨z, s⟩ ⟨-, hs⟩
    refine ⟨(e (lvl z, ⟨-(r * s), hτ s hs⟩) : O), (e _).2, ?_⟩
    simp only [toFun]
    rw [hFe z s hs]
  have hmapT : ∀ y ∈ Subtype.val '' (U' : Set O),
      invFun y ∈ (univ ×ˢ Ioo (-1 : ℝ) 1 : Set (S × ℝ)) := by
    rintro y ⟨x, hxU, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    have ht := htime ⟨x, hxU⟩
    have hb := (e.symm ⟨x, hxU⟩).2.2
    rw [ht] at hb
    change -r < c - f x ∧ c - f x < r at hb
    change -1 < (f x - c) / r ∧ (f x - c) / r < 1
    constructor
    · rw [lt_div_iff₀ hr0]
      linarith [hb.2]
    · rw [div_lt_iff₀ hr0]
      linarith [hb.1]
  have hleft : ∀ p ∈ (univ ×ˢ Ioo (-1 : ℝ) 1 : Set (S × ℝ)), invFun (toFun p) = p := by
    rintro ⟨z, s⟩ ⟨-, hs⟩
    let q : {x : O // f' x = c} × Ioo (-r) r := (lvl z, ⟨-(r * s), hτ s hs⟩)
    have hy : toFun (z, s) = ((e q : O) : M) := by
      simp only [toFun]
      rw [hFe z s hs]
    have hb : backM (toO (toFun (z, s))) = param z := by
      rw [hy, htoO]
      change ((back (e q) : O) : M) = param z
      rw [hbackU (e q), e.symm_apply_apply]
    have hv : f (toFun (z, s)) = c + r * s := by
      rw [hy]
      have := hval q
      change f ((e q : O) : M) = c - -(r * s) at this
      rw [this]
      ring
    simp only [invFun]
    rw [hb, hv, Function.leftInverse_invFun (fun a b h => hparam.isEmbedding.injective h) z]
    congr 1
    field_simp
    ring
  have hright : ∀ y ∈ Subtype.val '' (U' : Set O), toFun (invFun y) = y := by
    rintro y ⟨x, hxU, rfl⟩
    let w : U' := ⟨x, hxU⟩
    let q := e.symm w
    have hz₀ : param (Function.invFun param (backM (toO x.val))) = backM (toO x.val) := by
      rw [htoO]
      exact Function.invFun_eq (hbackR w)
    have hpq : pO (Function.invFun param (backM (toO x.val))) = (q.1 : O) := by
      apply Subtype.ext
      change param _ = _
      rw [hz₀, htoO]
      exact congrArg Subtype.val (hbackU w)
    have hsq : -(r * ((f x - c) / r)) = (q.2 : ℝ) := by
      rw [htime w]
      field_simp
      ring
    simp only [toFun, invFun]
    rw [hpq, hsq, ← hfwd q]
    change ((e (e.symm w) : O) : M) = x
    rw [e.apply_symm_apply]
  have hvalJ : ContMDiff J I ∞ (Subtype.val : O → M) :=
    (eE.contMDiff_transContinuousLinearEquiv_left).mpr hvalIE
  have hbackSJ : ContMDiff J J ∞ back :=
    hF.comp (contMDiff_id.prodMk (hfJ.sub contMDiff_const))
  have hbackIEJ : ContMDiff IE J ∞ back :=
    (eE.contMDiff_transContinuousLinearEquiv_left).mp hbackSJ
  have hbackMIE : ContMDiff IE I ∞ backM :=
    hvalIE.comp ((eE.contMDiff_transContinuousLinearEquiv_right).mp hbackIEJ)
  have htoFun : ContMDiff (IS.prod 𝓘(ℝ, ℝ)) I ∞ toFun := by
    have hs : ContMDiff (IS.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : S × ℝ => -(r * p.2)) :=
      ((contDiff_const.mul contDiff_id).neg : ContDiff ℝ ∞ (fun s : ℝ => -(r * s))).contMDiff.comp
        contMDiff_snd
    exact hvalJ.comp (hF.comp ((hpO.comp contMDiff_fst).prodMk hs))
  have hinvOn : ContMDiffOn I (IS.prod 𝓘(ℝ, ℝ)) ∞ invFun (Subtype.val '' (U' : Set O)) := by
    rintro y ⟨x, hxU, rfl⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_subtype_iff.mp
    have hIE : ContMDiffAt IE (IS.prod 𝓘(ℝ, ℝ)) ∞ (fun x' : O => invFun x') x := by
      simp only [invFun, htoO]
      have heq : (param ∘ fun x' : O => Function.invFun param (backM x')) =ᶠ[𝓝 x] backM := by
        filter_upwards [U'.isOpen.mem_nhds hxU] with x' hx'
        exact Function.invFun_eq (hbackR ⟨x', hx'⟩)
      have hG : ContMDiffAt IE IS ∞ (fun x' : O => Function.invFun param (backM x')) x := by
        refine (ContMDiffAt.iff_comp_isImmersionAt
          (f := fun x' : O => Function.invFun param (backM x')) (φ := param) (x := x)
          (hparam.isImmersion.isImmersionAt (Function.invFun param (backM x)))).mpr ⟨?_, ?_⟩
        · apply hparam.isEmbedding.isInducing.continuousAt_iff.mpr
          exact hbackMIE.continuous.continuousAt.congr heq.symm
        · exact (hbackMIE x).congr_of_eventuallyEq heq
      have hD : ContMDiffAt IE 𝓘(ℝ, ℝ) ∞ (fun x' : O => (f' x' - c) / r) x :=
        (((contDiff_id.sub contDiff_const).div_const r :
          ContDiff ℝ ∞ (fun t : ℝ => (t - c) / r)).contMDiff.comp
          hfInt) x
      exact hG.prodMk hD
    exact hIE.comp x ((DifferentialGeometry.Manifold.contMDiff_id_interiorAtlas I ∞) x)
  let Φ0 : PartialEquiv (S × ℝ) M :=
    { toFun := toFun
      invFun := invFun
      source := univ ×ˢ Ioo (-1) 1
      target := Subtype.val '' (U' : Set O)
      map_source' := hmapS
      map_target' := hmapT
      left_inv' := hleft
      right_inv' := hright }
  let Φ : PartialDiffeomorph (IS.prod 𝓘(ℝ, ℝ)) I (S × ℝ) M ∞ :=
    { toPartialEquiv := Φ0
      open_source := isOpen_univ.prod isOpen_Ioo
      open_target := O.isOpen.isOpenMap_subtype_val _ U'.isOpen
      contMDiffOn_toFun := htoFun.contMDiffOn
      contMDiffOn_invFun := hinvOn }
  refine ⟨r, hr0, Φ, rfl, ?_, ?_, ?_⟩
  · rintro y ⟨x, -, rfl⟩
    exact x.2
  · intro z
    change toFun (z, 0) = param z
    have h0 := hzero (lvl z)
    rw [hfwd] at h0
    have h0' : F (pO z, 0) = pO z := h0
    simp only [toFun, mul_zero, neg_zero]
    rw [h0']
  · rintro ⟨z, s⟩ ⟨-, hs⟩
    change f (toFun (z, s)) = c + r * s
    simp only [toFun]
    rw [hFe z s hs]
    have := hval (lvl z, ⟨-(r * s), hτ s hs⟩)
    change f ((e (lvl z, ⟨-(r * s), hτ s hs⟩) : O) : M) = c - -(r * s) at this
    rw [this]
    ring

end DifferentialGeometry.Manifold.RegularLevel
