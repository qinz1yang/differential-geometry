module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype
public import DifferentialGeometry.Topology.Manifold.MFDeriv.Interior
public import DifferentialGeometry.Topology.Manifold.MFDeriv.ModelTransport
public import DifferentialGeometry.Topology.Manifold.ModelChangeRoundtrip
public import DifferentialGeometry.Topology.Manifold.RegularLevel.Collar.LevelAtlas
public import DifferentialGeometry.Topology.Manifold.RegularLevel.Collar.ManifoldField
public import DifferentialGeometry.Topology.Manifold.OpenEmbedding
public import DifferentialGeometry.Topology.Manifold.SubmersionFiber
public import DifferentialGeometry.Topology.RelativeInterior
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen

public section

set_option autoImplicit false

noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology



namespace DifferentialGeometry.Topology.Manifold

section RelativeInterior

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem relInterior_preimage_inter_of_local_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {Xs A : Set X} (hXs : IsOpen Xs) {Bs K D : Set Y}
    (hmap : ∀ y ∈ Xs, f y ∈ Bs) (hD : Xs ∩ f ⁻¹' D = A ∩ Xs) {x : X} (hx : x ∈ Xs)
    (hxA : x ∈ A)
    (hfx : f x ∈ Subtype.val '' interior (Subtype.val ⁻¹' K : Set Bs)) :
    x ∈ DifferentialGeometry.Topology.relInterior A (Xs ∩ f ⁻¹' (K ∩ D)) := by
  obtain ⟨q, hq, hqx⟩ := hfx
  obtain ⟨t, hts, hto, hqt⟩ := mem_interior.1 hq
  obtain ⟨U, hU, hUt⟩ := isOpen_induced_iff.1 hto
  have hqU : q.val ∈ U := (congrArg (fun s : Set Bs => q ∈ s) hUt).mpr hqt
  refine DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.2
    ⟨hxA, Xs ∩ f ⁻¹' U, hXs.inter (hU.preimage hf),
      ⟨hx, (congrArg (fun z : Y => z ∈ U) hqx).mp hqU⟩, ?_⟩
  intro y hy
  have hyT : (⟨f y, hmap y hy.1.1⟩ : Bs) ∈ t := hUt ▸ hy.1.2
  have hyD : y ∈ Xs ∩ f ⁻¹' D := hD.symm ▸ (show y ∈ A ∩ Xs from ⟨hy.2, hy.1.1⟩)
  exact ⟨hy.1.1, hts hyT, hyD.2⟩

end RelativeInterior

end DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Manifold.RegularLevel

variable {m : ℕ} {E ES H HS M S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [IS.Boundaryless] [TopologicalSpace S] [ChartedSpace HS S]
  [IsManifold IS ∞ S] [CompactSpace S]

theorem exists_isOpen_superset_of_isCompact_embedded_level
    (eE : E ≃L[ℝ] MorseModel (m + 1))
    (O : TopologicalSpace.Opens M) [BoundarylessManifold I O]
    (f : M → ℝ) (c : ℝ) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f O)
    (param : S → M) (hparam : IsSmoothEmbedding IS I ∞ param)
    (hSO : range param ⊆ O) (hlevel : ∀ z, f (param z) = c)
    (hreg : ∀ z, mfderiv I 𝓘(ℝ, ℝ) f (param z) ≠ 0)
    (hdim : Module.finrank ℝ ES + 1 = Module.finrank ℝ E) :
    ∃ V : Set M, IsOpen V ∧ range param ⊆ V ∧
      ∀ x ∈ V ∩ O, f x = c → x ∈ range param := by
  classical
  let IE : ModelWithCorners ℝ E E := 𝓘(ℝ, E)
  let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := O)
  have hMInt : IsManifold IE ∞ O := DifferentialGeometry.Manifold.interiorIsManifold I ∞
  let J : ModelWithCorners ℝ (MorseModel (m + 1)) E := IE.transContinuousLinearEquiv eE
  let _ : IsManifold J ∞ O :=
    (ContinuousLinearEquiv.isManifold_transContinuousLinearEquiv_iff (I := IE) eE).mpr hMInt
  let _ : J.Boundaryless := ModelWithCorners.boundaryless_transContinuousLinearEquiv IE eE
  let _ : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I O.isOpen)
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
  have hJeq : ∀ x : O,
      mfderiv J 𝓘(ℝ, ℝ) f' x =
        (mfderiv IE 𝓘(ℝ, ℝ) f' x).comp eE.symm.toContinuousLinearMap :=
    fun x => DifferentialGeometry.Manifold.mfderiv_transContinuousLinearEquiv IE eE
      ((hfInt x).mdifferentiableAt (by simp))
  have hrRange : ∀ z : S,
      mfderiv J 𝓘(ℝ, ℝ) f' (pO z) ≠ 0 := by
    intro z hzero
    have hcomp : (mfderiv IE 𝓘(ℝ, ℝ) f' (pO z)).comp
        eE.symm.toContinuousLinearMap = 0 := by
      rw [← hJeq (pO z)]
      exact hzero
    have hIE : (show E →L[ℝ] ℝ from mfderiv IE 𝓘(ℝ, ℝ) f' (pO z)) = 0 := by
      ext v
      have hv := congrArg (fun L => L (eE v)) hcomp
      change (show E →L[ℝ] ℝ from mfderiv IE 𝓘(ℝ, ℝ) f' (pO z))
        (eE.symm (eE v)) = 0 at hv
      rw [ContinuousLinearEquiv.symm_apply_apply] at hv
      exact hv
    apply hreg z
    have hIEeq : mfderiv IE 𝓘(ℝ, ℝ) f' (pO z) =
        mfderiv I 𝓘(ℝ, ℝ) f' (pO z) :=
      DifferentialGeometry.Manifold.mfderiv_interiorAtlas I hfO_I (pO z)
    have hIz : mfderiv I 𝓘(ℝ, ℝ) f' (pO z) = 0 := hIEeq ▸ hIE
    exact hsubDeriv (pO z) ▸ hIz
  obtain ⟨Rset, hRopen, hKR, Vf, -, -, hdf⟩ :=
    exists_unitSpeed_near_compact_regularSet_manifold J hfJ
      (isCompact_range hpO.continuous) (by
        rintro x ⟨z, rfl⟩
        exact hrRange z)
  let R : TopologicalSpace.Opens O := ⟨Rset, hRopen⟩
  let f'' : R → ℝ := fun y => f' y
  have hf'' : ContMDiff J 𝓘(ℝ, ℝ) ∞ f'' := hfJ.comp contMDiff_subtype_val
  have hderiv : ∀ y : R,
      mfderiv J 𝓘(ℝ, ℝ) f'' y = mfderiv J 𝓘(ℝ, ℝ) f' y := by
    intro y
    have hc := mfderiv_comp (I' := J) y ((hfJ (y : O)).mdifferentiableAt (by simp))
      (((contMDiff_subtype_val (I := J) (n := ∞)) y).mdifferentiableAt (by simp))
    change mfderiv J 𝓘(ℝ, ℝ) (f' ∘ Subtype.val) y = _
    rw [hc]
    ext v
    change (mfderiv J 𝓘(ℝ, ℝ) f' (y : O))
      ((mfderiv J J (Subtype.val : R → O) y) v) =
        (mfderiv J 𝓘(ℝ, ℝ) f' (y : O)) v
    rw [DifferentialGeometry.mfderiv_subtype_val_apply]
  have hr'' : ∀ y : R, f'' y = c → mfderiv J 𝓘(ℝ, ℝ) f'' y ≠ 0 := by
    intro y _ hz
    have h1 := hdf (y : O) y.2
    rw [← hderiv y, hz] at h1
    change (0 : ℝ) = -1 at h1
    norm_num at h1
  let _ := DifferentialGeometry.Manifold.RegularLevel.levelChartedSpace J hf'' hr''
  let _ : IsManifold 𝓘(ℝ, MorseModel m) ∞ {y : R // f'' y = c} :=
    DifferentialGeometry.Manifold.RegularLevel.levelIsManifold J hf'' hr''
  let pR : S → R := fun z => ⟨pO z, hKR (mem_range_self z)⟩
  have hpR : ContMDiff IS J ∞ pR :=
    (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff R pR).mp hpO
  let pL : S → {y : R // f'' y = c} := fun z => ⟨pR z, hlevel z⟩
  have hpL : ContMDiff IS 𝓘(ℝ, MorseModel m) ∞ pL :=
    DifferentialGeometry.Manifold.RegularLevel.contMDiff_level_factor J hf'' hr'' hpR
      (fun z => hlevel z)
  have hincl := DifferentialGeometry.Manifold.RegularLevel.contMDiff_level_inclusion J hf'' hr''
  have hvalJ : ContMDiff J I ∞ (Subtype.val : O → M) :=
    (eE.contMDiff_transContinuousLinearEquiv_left).mpr hvalIE
  have hvalR : ContMDiff J I ∞ (fun y : R => ((y : O) : M)) :=
    hvalJ.comp contMDiff_subtype_val
  have himm : ∀ z, Injective (mfderiv IS 𝓘(ℝ, MorseModel m) pL z) := by
    intro z
    have hP : Injective (mfderiv IS I param z) :=
      (hparam.isImmersion.isImmersionAt z).mfderiv_injective (by simp)
    have hfac : param = (fun y : R => ((y : O) : M)) ∘ Subtype.val ∘ pL := rfl
    have hc1 := mfderiv_comp z (((hvalR.comp hincl) (pL z)).mdifferentiableAt (by simp))
      ((hpL z).mdifferentiableAt (by simp))
    rw [hfac] at hP
    change Injective (mfderiv IS I
      (((fun y : R => ((y : O) : M)) ∘ Subtype.val) ∘ pL) z) at hP
    rw [hc1] at hP
    exact Injective.of_comp hP
  have hdimE : Module.finrank ℝ E = m + 1 := by
    rw [eE.toLinearEquiv.finrank_eq]
    simp [MorseModel]
  have hdimNat : Module.finrank ℝ ES = m := by omega
  have hdim' : Module.finrank ℝ ES = Module.finrank ℝ (MorseModel m) := by
    rw [hdimNat]
    simp [MorseModel]
  have hopen := DifferentialGeometry.Topology.Manifold.isOpenEmbedding_of_injective_immersion
    pL hpL (fun z₁ z₂ h => hparam.isEmbedding.injective
      (congrArg (fun y : {y : R // f'' y = c} => ((y.1 : O) : M)) h)) himm hdim'
  obtain ⟨G, hG, hGeq⟩ := isOpen_induced_iff.mp hopen.isOpen_range
  refine ⟨Subtype.val '' (Subtype.val '' G : Set O),
    O.isOpen.isOpenMap_subtype_val _ (R.isOpen.isOpenMap_subtype_val _ hG), ?_, ?_⟩
  · rintro x ⟨z, rfl⟩
    have hz : pL z ∈ Subtype.val ⁻¹' G := by
      rw [hGeq]
      exact mem_range_self z
    exact ⟨(pR z : O), ⟨pR z, hz, rfl⟩, rfl⟩
  · rintro x ⟨⟨_, ⟨g, hgG, rfl⟩, rfl⟩, -⟩ hx
    have hgL : (⟨g, hx⟩ : {y : R // f'' y = c}) ∈ Subtype.val ⁻¹' G := hgG
    rw [hGeq] at hgL
    obtain ⟨z, hz⟩ := hgL
    exact ⟨z, congrArg (fun y : {y : R // f'' y = c} => ((y.1 : O) : M)) hz⟩


section RegularFiberIff

variable {E₁ H₁ F₁ G₁ G₂ Y₁ N₁ N₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace G₁] [TopologicalSpace G₂] {J₁ : ModelWithCorners ℝ F₁ G₁}
  {J₂ : ModelWithCorners ℝ F₁ G₂} [J₁.Boundaryless] [J₂.Boundaryless]
  [TopologicalSpace Y₁] [ChartedSpace H₁ Y₁] [IsManifold I₁ ∞ Y₁]
  [TopologicalSpace N₁] [ChartedSpace G₁ N₁] [IsManifold J₁ ∞ N₁]
  [TopologicalSpace N₂] [ChartedSpace G₂ N₂] [IsManifold J₂ ∞ N₂]

theorem nonempty_diffeomorph_regularFiber_of_iff (f₁ : Y₁ → N₁) (b₁ : N₁)
    (hf₁ : ContMDiff I₁ J₁ ∞ f₁) (hr₁ : ∀ y, f₁ y = b₁ → Surjective (mfderiv I₁ J₁ f₁ y))
    (f₂ : Y₁ → N₂) (b₂ : N₂) (hf₂ : ContMDiff I₁ J₂ ∞ f₂)
    (hr₂ : ∀ y, f₂ y = b₂ → Surjective (mfderiv I₁ J₂ f₂ y))
    (hiff : ∀ y, f₁ y = b₁ ↔ f₂ y = b₂) :
    letI := regularFiberChartedSpace f₁ b₁ hf₁ hr₁
    letI := regularFiberChartedSpace f₂ b₂ hf₂ hr₂
    Nonempty ({y // f₁ y = b₁} ≃ₘ⟮𝓘(ℝ, Fin (Module.finrank ℝ E₁ - Module.finrank ℝ F₁) → ℝ),
      𝓘(ℝ, Fin (Module.finrank ℝ E₁ - Module.finrank ℝ F₁) → ℝ)⟯ {y // f₂ y = b₂}) := by
  let _ := regularFiberChartedSpace f₁ b₁ hf₁ hr₁
  let _ := regularFiberChartedSpace f₂ b₂ hf₂ hr₂
  let φ : {y // f₁ y = b₁} → {y // f₂ y = b₂} := fun y => ⟨y.1, (hiff y.1).mp y.2⟩
  let ψ : {y // f₂ y = b₂} → {y // f₁ y = b₁} := fun y => ⟨y.1, (hiff y.1).mpr y.2⟩
  exact ⟨{ toFun := φ
           invFun := ψ
           left_inv := fun y => rfl
           right_inv := fun y => rfl
           contMDiff_toFun := (contMDiff_regularFiber_iff f₂ b₂ hf₂ hr₂ φ).mpr
             (contMDiff_regularFiberInclusion f₁ b₁ hf₁ hr₁)
           contMDiff_invFun := (contMDiff_regularFiber_iff f₁ b₁ hf₁ hr₁ ψ).mpr
             (contMDiff_regularFiberInclusion f₂ b₂ hf₂ hr₂) }⟩

end RegularFiberIff

end DifferentialGeometry.Manifold.RegularLevel
