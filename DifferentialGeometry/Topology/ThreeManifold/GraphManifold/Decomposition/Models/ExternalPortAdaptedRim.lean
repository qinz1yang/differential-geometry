module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimBundleRestrict
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.AdaptedEdgeRim
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortIncidence
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainWitness
public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleSlimRatioSets

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

local notation "E2" => EuclideanSpace ℝ (Fin 2)

def roundBase (c : circleBaseOpens) : ℝ :=
  ExternalPortIncidence.baseRadialFn (-(9 / 4)) 1 c * ExternalPortIncidence.baseRadialFn (-4) 1 c

theorem contMDiff_roundBase : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ roundBase :=
  (ExternalPortIncidence.contMDiff_baseRadialFn _ _).mul (ExternalPortIncidence.contMDiff_baseRadialFn _ _)

theorem roundBase_eq (c : circleBaseOpens) :
    roundBase c = (‖c.val‖ ^ 2 - 9 / 4) * (‖c.val‖ ^ 2 - 4) := by
  change (-(9 / 4) + 1 * ‖c.val‖ ^ 2) * (-4 + 1 * ‖c.val‖ ^ 2) = _
  ring

private theorem roundBase_eq_radialAnnulusProfile (c : circleBaseOpens) :
    roundBase c = radialAnnulusProfile (3 / 2) 2 c.val := by
  rw [roundBase_eq, radialAnnulusProfile]
  norm_num

theorem roundBase_nonpos_iff_mem_cbase {c : circleBaseOpens} :
    roundBase c ≤ 0 ↔ c ∈ circleCbase := by
  rw [roundBase_eq_radialAnnulusProfile]
  exact radialAnnulus_profile_nonpos_iff_bounds (by norm_num) (by norm_num)
theorem mfderiv_roundBase_self (c : circleBaseOpens) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) roundBase c c.val =
      (2 * ‖c.val‖ ^ 2 - 25 / 4) * (2 * ‖c.val‖ ^ 2) := by
  have hp := ExternalPortIncidence.hasMFDerivAt_baseRadialFn (-(9 / 4)) 1 c
  have hq := ExternalPortIncidence.hasMFDerivAt_baseRadialFn (-4) 1 c
  have h := (hp.mul hq).mfderiv
  change mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
    (ExternalPortIncidence.baseRadialFn (-(9 / 4)) 1 * ExternalPortIncidence.baseRadialFn (-4) 1) c c.val = _
  rw [h]
  change ExternalPortIncidence.baseRadialFn (-(9 / 4)) 1 c * (1 * ((2 : ℕ) • inner ℝ c.val c.val)) +
    ExternalPortIncidence.baseRadialFn (-4) 1 c * (1 * ((2 : ℕ) • inner ℝ c.val c.val)) = _
  rw [real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat]
  change ((-(9 / 4) + 1 * ‖c.val‖ ^ 2) * (1 * (2 * ‖c.val‖ ^ 2)) +
    (-4 + 1 * ‖c.val‖ ^ 2) * (1 * (2 * ‖c.val‖ ^ 2)) : ℝ) =
      ((2 * ‖c.val‖ ^ 2 - 25 / 4) * (2 * ‖c.val‖ ^ 2) : ℝ)
  ring

theorem roundBase_regular (c : circleBaseOpens) (h : roundBase c = 0) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) roundBase c ≠ 0 := by
  have hx : ‖c.val‖ = 3 / 2 ∨ ‖c.val‖ = 2 := by
    have h' : radialAnnulusProfile (3 / 2) 2 c.val = 0 := by
      rwa [← roundBase_eq_radialAnnulusProfile]
    exact (radialAnnulus_profile_eq_zero_iff (by norm_num) (by norm_num)).mp h'
  have hder := radialAnnulus_mfderiv_ne_zero (E := E2) (a := 3 / 2) (b := 2)
    (by norm_num) (by norm_num) hx
  rw [show roundBase = fun y : circleBaseOpens => radialAnnulusProfile (3 / 2) 2 y.val
    from funext roundBase_eq_radialAnnulusProfile]
  rw [DifferentialGeometry.mfderiv_restrict_open]
  exact hder
variable (GF : GlobalFaceFunctionsWithLocalCorners ExternalPortIncidence.extportRowsW)

abbrev preparedOf : PreparedGraphManifoldRows ExternalPortCusps.carrierW ExternalPortCusps.portsE :=
  ⟨ExternalPortIncidence.extportRowsW, GF⟩

def faceIdx : Fin 2 ≃ GF.Face :=
  ExternalPortIncidence.circleFaceEquiv.trans GF.actualFace.symm

theorem forall_fn_nonpos_iff_mem_cbase {c : ExternalPortIncidence.extportRowsW.circle.Base} (hc : c ∈ GF.base) :
    (∀ l, GF.fn (faceIdx GF l) c ≤ 0) ↔ c ∈ ExternalPortIncidence.extportRowsW.circle.cbase := by
  rw [GF.base_eq]
  constructor
  · intro h
    refine ⟨hc, fun f => ?_⟩
    rw [← (faceIdx GF).apply_symm_apply f]
    exact h _
  · exact fun h l => h.2 _

def cornerSet : Set GF.base :=
  {b | ∀ l, GF.fn (faceIdx GF l) b.val ≤ 0}

theorem cornerSet_eq :
    cornerSet GF = (Subtype.val ⁻¹' ExternalPortIncidence.extportRowsW.circle.cbase : Set GF.base) := by
  ext b
  exact forall_fn_nonpos_iff_mem_cbase GF b.2

theorem roundingSet_eq :
    {b : GF.base | roundBase b.val ≤ 0} = cornerSet GF := by
  rw [cornerSet_eq]
  ext b
  exact roundBase_nonpos_iff_mem_cbase (c := b.val)

theorem isCompact_cornerSet : IsCompact (cornerSet GF) := by
  rw [cornerSet_eq, Subtype.isCompact_iff]
  have himg : Subtype.val '' (Subtype.val ⁻¹' ExternalPortIncidence.extportRowsW.circle.cbase : Set GF.base) =
      ExternalPortIncidence.extportRowsW.circle.cbase := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, GF.cbase_subset hx⟩, hx, rfl⟩
  rw [himg]
  exact ExternalPortIncidence.extportRowsW.circle.cbase_compact

def extportCirc : CircleRegion ExternalPortCusps.carrierW where
  Base := GF.base
  domain := ExternalPortIncidence.extportRowsW.circle.restrictDomain GF.base
  domain_interior _ hx := ExternalPortIncidence.extportRowsW.circle.domain_interior
    (ExternalPortIncidence.extportRowsW.circle.restrictDomain_le GF.base hx)
  proj := ExternalPortIncidence.extportRowsW.circle.restrictProj GF.base
  proj_smooth := ExternalPortIncidence.extportRowsW.circle.contMDiff_restrictProj GF.base
  proj_submersion := ExternalPortIncidence.extportRowsW.circle.restrictProj_submersion GF.base
  neighborhood := ExternalPortIncidence.extportRowsW.circle.restrictNeighborhood GF.base
  mem_neighborhood := ExternalPortIncidence.extportRowsW.circle.mem_restrictNeighborhood GF.base
  trivialization := ExternalPortIncidence.extportRowsW.circle.restrictTrivialization GF.base
  projection_trivialization := ExternalPortIncidence.extportRowsW.circle.restrictProjection_trivialization GF.base
  definingCount := 2
  defining l c := GF.fn (faceIdx GF l) c.val
  defining_smooth l := (GF.smooth _).comp_contMDiff contMDiff_subtype_val fun c => c.2
  defining_regular l c h := by
    rw [DifferentialGeometry.mfderiv_restrict_open]
    exact GF.zero_regular _ c.val c.2 h
  depth_le_two _ := (Finset.card_filter_le _ _).trans (by simp)
  defining_independent b _ _ hne h h' :=
    (ExternalPortIncidence.globalFaces_no_double_zero GF b.2 ((faceIdx GF).injective.ne hne) h h').elim
  cornerBase := cornerSet GF
  cornerBase_eq := rfl
  cornerBase_compact := isCompact_cornerSet GF
  cornerCount := 0
  cornerChart k := k.elim0
  cornerChart_source k := k.elim0
  cornerChart_disjoint k := k.elim0
  cornerFirst k := k.elim0
  cornerSecond k := k.elim0
  corner_ne k := k.elim0
  cornerScale k := k.elim0
  cornerScale_pos k := k.elim0
  chart_first k := k.elim0
  chart_second k := k.elim0
  chart_other k := k.elim0
  corner_center b _ _ hne h h' :=
    (ExternalPortIncidence.globalFaces_no_double_zero GF b.2 ((faceIdx GF).injective.ne hne) h h').elim
  rounding c := roundBase c.val
  rounding_smooth := contMDiff_roundBase.comp contMDiff_subtype_val
  rounding_regular c h := by
    have he := DifferentialGeometry.mfderiv_restrict_open (I := 𝓡 2) (J := 𝓘(ℝ, ℝ))
      (M := ExternalPortIncidence.extportRowsW.circle.Base) (N := ℝ) roundBase GF.base c
    intro h0
    exact roundBase_regular c.val h (he.symm.trans h0)
  rounding_chart k := k.elim0
  rounding_agree := by
    rw [roundingSet_eq]
  rounded_compact := by
    rw [roundingSet_eq]
    exact isCompact_cornerSet GF

theorem extportCirc_cornerBase :
    (extportCirc GF).cornerBase =
      (Subtype.val ⁻¹' ExternalPortIncidence.extportRowsW.circle.cbase : Set GF.base) :=
  cornerSet_eq GF

theorem extportCirc_rounding :
    {b | (extportCirc GF).rounding b ≤ 0} = (extportCirc GF).cornerBase := by
  have : IsEmpty (Fin (extportCirc GF).cornerCount) := ⟨fun k => k.elim0⟩
  simpa only [Set.iUnion_of_empty, Set.sdiff_empty] using (extportCirc GF).rounding_agree

def extportCircLink : CircleRestrictionLink ExternalPortIncidence.extportRowsW.circle (extportCirc GF) where
  region_eq := by
    change Subtype.val '' ((ExternalPortIncidence.extportRowsW.circle.restrictProj GF.base) ⁻¹'
      (extportCirc GF).cornerBase) = _
    rw [extportCirc_cornerBase]
    exact ExternalPortIncidence.extportRowsW.circle.region_restrict GF.base GF.cbase_subset
  ι := Subtype.val
  ι_isOpenEmbedding := TopologicalSpace.Opens.isOpenEmbedding' GF.base
  ι_smooth := contMDiff_subtype_val
  ι_mfderiv := ExternalPortIncidence.extportRowsW.circle.mfderiv_val_bijective GF.base
  domain_eq := ExternalPortIncidence.extportRowsW.circle.restrictDomain_eq GF.base
  proj_eq := ExternalPortIncidence.extportRowsW.circle.restrictProj_eq GF.base

def extportFaceLink :
    GlobalFaceLinkWithCorners GF (extportCirc GF) (extportCircLink GF) where
  range_subset := by
    rintro _ ⟨c, rfl⟩
    exact c.2
  faceIndex := faceIdx GF
  defining_eq _ _ := rfl

def emptyEdges : EdgeLayer ExternalPortCusps.carrierW where
  handleCount := 0
  handle h := h.elim0
  edgeCircleCount := 0
  edgeCircle j := j.elim0

def emptyEdgeLink :
    EdgeComponentsLink ExternalPortIncidence.extportRowsW.edge ExternalPortIncidence.extportRowsW.edgeModels emptyEdges where
  handleEquiv := Equiv.refl _
  circleEquiv := Equiv.refl _
  handle_whole h := h.elim0
  circle_whole j := j.elim0
  handle_proj h := h.elim0
  handle_disk h := h.elim0
  handle_rim h := h.elim0
  circle_proj j := j.elim0
  circle_disk j := j.elim0
  circle_rim j := j.elim0

def emptyRims : RimChartLayer ExternalPortCusps.carrierW emptyEdges (extportCirc GF) where
  handleCorner h := h.elim0
  handleCorner_bijective := ⟨fun a => a.1.elim0, fun k => k.elim0⟩
  rimChart h := h.elim0
  rim_source h := h.elim0
  rim_proj h := h.elim0
  rim_label h := h.elim0
  rim_disjoint h := h.elim0

def endOfCorner : Fin (extportCirc GF).cornerCount ≃ ExternalPortIncidence.extportRowsW.edge.EdgeEnd where
  toFun k := k.elim0
  invFun e := isEmptyElim e
  left_inv k := k.elim0
  right_inv e := isEmptyElim e

def extportLabelled :
    CornerCompatibility (preparedOf GF) emptyEdges (extportCirc GF)
      (emptyRims GF) where
  edgeLink := emptyEdgeLink
  circleLink := extportCircLink GF
  globalFaces := extportFaceLink GF
  endOfCorner := endOfCorner GF
  corner_center k := k.elim0
  handleEnd_eq_endOfCorner h := h.elim0
  first_label h := h.elim0
  second_label h := h.elim0
  height_eq h := h.elim0
  horizontal_eq h := h.elim0
  target_full h := h.elim0
  target_in_raw_tube h := h.elim0

def extportAdapted (safe : SafeNeighbourhoods ExternalPortIncidence.extportRowsW) :
    AdaptedEdgeRimWithLocalCorners (preparedOf GF) safe where
  edges := emptyEdges
  circ := extportCirc GF
  components := emptyEdgeLink
  circle := extportCircLink GF
  rims := emptyRims GF
  labelled := extportLabelled GF
  components_eq := rfl
  circle_eq := rfl
  product h := h.elim0
  rim_closure_in_safe h := h.elim0
  rounding_in_safe := by
    have h : symmDiff {c | (extportCirc GF).rounding c ≤ 0} (extportCirc GF).cornerBase =
        ∅ := by
      rw [extportCirc_rounding, symmDiff_self]
      rfl
    rw [h, preimage_empty, image_empty]
    exact empty_subset _

theorem nonempty_adapted (safe : SafeNeighbourhoods ExternalPortIncidence.extportRowsW) :
    Nonempty (AdaptedEdgeRimWithLocalCorners (preparedOf GF) safe) :=
  ⟨extportAdapted GF safe⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
