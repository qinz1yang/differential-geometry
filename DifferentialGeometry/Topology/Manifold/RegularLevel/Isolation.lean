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
public import DifferentialGeometry.Topology.SigmaCompactOpen

@[expose] public section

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

end DifferentialGeometry.Manifold.RegularLevel
