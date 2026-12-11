module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersJunction
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainWitness

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local notation "E2" => EuclideanSpace ℝ (Fin 2)

section Regression

variable {W : CompactCarrier.{u}}

private theorem LabelledCornerCompatibility.dryCircleLink {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
    {Pr : Prepared W E} {H : EdgeLayer W} {circ : CircleRegion W} {K : RimChartLayer W H circ}
    (L : LabelledCornerCompatibility Pr H circ K) :
    DryCircleLink Pr.rows.edge Pr.rows.circle circ := by
  refine ⟨L.circleLink.region_eq, L.circleLink.ι, L.circleLink.ι_isOpenEmbedding,
    L.circleLink.proj_eq, fun k => ?_, fun c hc => ?_⟩
  · refine ⟨(L.endOfCorner k).1, (L.endOfCorner k).2, ?_⟩
    rw [L.corner_center k]
    exact Pr.rows.junctions.rim_fibre _ (Pr.rows.edge.frontier_cbase_subset (L.endOfCorner k).2)
  · let e : Pr.rows.edge.EdgeEnd := ⟨c, hc⟩
    refine ⟨L.endOfCorner.symm e, ?_⟩
    have he : (L.endOfCorner (L.endOfCorner.symm e)).1 = c := by
      rw [Equiv.apply_symm_apply]
    rw [L.corner_center, he]
    exact Pr.rows.junctions.rim_fibre c (Pr.rows.edge.frontier_cbase_subset hc)

theorem regressionC_projected {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} {Pr : Prepared W E}
    {H : EdgeLayer W} {circ : CircleRegion W} (K : RimChartLayer W H circ)
    (L : LabelledCornerCompatibility Pr H circ K) (h : Fin H.handleCount) (b : Bool)
    (V₀ : Set W.Carrier) (θ : Circle)
    (hv : ∀ {p}, p ∈ (K.rimChart h b).source → (K.rimChart h b p ∈ V₀ ↔ p.2.2 ≤ 0)) :
    DryCircleLink Pr.rows.edge Pr.rows.circle circ ∧
      DryCircleLink Pr.rows.edge Pr.rows.circle (swapAxesRegion circ) ∧
      Nonempty (RimChartLayer W H (swapAxesRegion circ)) ∧
      (¬ ∀ {p}, p ∈ (K.swap.rimChart h b).source → (K.swap.rimChart h b p ∈ V₀ ↔ p.2.2 ≤ 0)) ∧
      IsEmpty (LabelledCornerCompatibility Pr H (swapAxesRegion circ) K.swap) := by
  obtain ⟨h1, h2, h3, h4⟩ := regressionC K L h b V₀ θ hv
  exact ⟨L.dryCircleLink, h1 L.dryCircleLink, h2, h3, h4⟩

end Regression

theorem circEndSide_apply (i : Fin 2) (e : Bool) :
    circEndSide (sphereEdgeEndEquiv (i, e)) = finTwoEquiv i := by
  rw [circEndSide, Equiv.symm_apply_apply]

theorem circEndEnd_apply (i : Fin 2) (e : Bool) : circEndEnd (sphereEdgeEndEquiv (i, e)) = e := by
  rw [circEndEnd, Equiv.symm_apply_apply]

private theorem circEndLabel_apply (i : Fin 2) (e : Bool) :
    circEndLabel (sphereEdgeEndEquiv (i, e)) = (finTwoEquiv i ^^ e) := by
  rw [circEndLabel, circEndSide_apply, circEndEnd_apply]

def circVerticalComponent (b : Bool) : sphereEdgeBundle.EdgeBaseComponent :=
  ⟨range (edgeInterval b), edgeInterval b (iccEnd false), range_edgeInterval_subset b ⟨_, rfl⟩,
    (connectedComponentIn_edgeCbase ⟨_, rfl⟩).symm⟩

private theorem component_eq_circVerticalComponent (e : sphereEdgeBundle.EdgeEnd) :
    e.component = circVerticalComponent (circEndSide e) :=
  Subtype.ext (connectedComponentIn_edgeCbase ⟨iccEnd (circEndEnd e), (circEnd_val e).symm⟩)

private theorem circVerticalComponent_injective : Injective circVerticalComponent := by
  intro b b' h
  have hm : edgeInterval b (iccEnd false) ∈ (circVerticalComponent b').1 := by
    rw [← h]
    exact ⟨_, rfl⟩
  change edgeInterval b (iccEnd false) ∈ range (edgeInterval b') at hm
  rw [range_edgeInterval, mem_preimage, edgeBaseCoord_interval,
    edgeShift_mem_Icc_iff (mem_Ioo_of_Icc _)] at hm
  exact hm.1

private theorem circVerticalComponent_surjective (C : sphereEdgeBundle.EdgeBaseComponent) :
    ∃ b, circVerticalComponent b = C := by
  obtain ⟨_, x, hx, rfl⟩ := C
  change x ∈ edgeCbase at hx
  rw [edgeCbase_eq] at hx
  rcases hx with hx | hx
  · exact ⟨false, Subtype.ext (connectedComponentIn_edgeCbase hx).symm⟩
  · exact ⟨true, Subtype.ext (connectedComponentIn_edgeCbase hx).symm⟩

def circFaceFun :
    Bool × Bool → CircleFaceLabel sphereSlimPieces.ResidualFace sphereEdgeBundle.EdgeBaseComponent
  | (false, b) => .vertical (circVerticalComponent b)
  | (true, σ) => .horizontal (sphereResidual σ)

theorem circFaceFun_bijective : Bijective circFaceFun := by
  constructor
  · rintro ⟨_ | _, b⟩ ⟨_ | _, b'⟩ h
    · injection h with h'
      rw [circVerticalComponent_injective h']
    · cases h
    · cases h
    · injection h with h'
      rw [sphereResidual_injective h']
  · rintro (F | C)
    · obtain ⟨σ, rfl⟩ := sphereResidual_surjective F
      exact ⟨(true, σ), rfl⟩
    · obtain ⟨b, rfl⟩ := circVerticalComponent_surjective C
      exact ⟨(false, b), rfl⟩

def circFace :
    Fin 4 ≃ CircleFaceLabel sphereSlimPieces.ResidualFace sphereEdgeBundle.EdgeBaseComponent :=
  circFaceEquiv.symm.trans (Equiv.ofBijective _ circFaceFun_bijective)

private theorem circFace_apply (p : Bool × Bool) :
    circFace (circFaceEquiv p) = circFaceFun p := by
  simp [circFace]

private theorem circFace_symm (p : Bool × Bool) :
    circFace.symm (circFaceFun p) = circFaceEquiv p := by
  rw [Equiv.symm_apply_eq, circFace_apply]

private theorem sphereCircleChart_source_mem (c : sphereCircleBaseOpens) (s : Circle) :
    (c.val, s) ∈ sphereCircleChart.source := by
  rw [sphereCircleChart_source]
  exact ⟨c.2, mem_univ _⟩

theorem sphereHeight_chart_base (c : sphereCircleBaseOpens) (s : Circle) :
    sphereHeight (sphereCircleChart (c.val, s)) = circHeight (circCoordL true c.val) := by
  have hp := sphereCircleChart_source_mem c s
  have h := sphereHeight_circDomain ⟨_, sphereCircleChart_mem_domain hp⟩
  have hc : sphereCircleProj ⟨_, sphereCircleChart_mem_domain hp⟩ = c :=
    Subtype.ext (sphereCircleProj_chart hp)
  rw [hc] at h
  exact h

private theorem fibre_subset_residualSet_iff {σ : Bool} {c : sphereCircleBaseOpens} :
    sphereCircleBundle.fibre c ⊆ sphereSlimPieces.residualSet (sphereResidual σ) ↔
      circFaceFn true σ c = 0 := by
  rw [residualSet_sphereResidual, sphereCircleBundle_fibre, range_subset_iff]
  have key : (∀ s : Circle, sphereCircleChart (c.val, s) ∈
      {x | sphereHeight x = sphereResidualHeight σ}) ↔
        circHeight (circCoordL true c.val) = sphereResidualHeight σ := by
    constructor
    · intro h
      have h1 := h 1
      rwa [mem_ofPred_eq, sphereHeight_chart_base] at h1
    · intro h s
      rw [mem_ofPred_eq, sphereHeight_chart_base]
      exact h
  rw [key, circFaceFn, neg_eq_zero]
  cases σ
  · change _ = -3 / 5 ↔ circHeight _ + 3 / 5 = 0
    constructor <;> intro h <;> linarith
  · change _ = 3 / 5 ↔ 3 / 5 - circHeight _ = 0
    constructor <;> intro h <;> linarith

private def circRimDir (b : Bool) (w : E2) : Circle :=
  bif b then circleAntipode (unitOf (Complex.orthonormalBasisOneI.repr.symm w))
  else unitOf (Complex.orthonormalBasisOneI.repr.symm w)

private theorem handle_eq_circle (b : Bool) (w : ClosedCell 2) (hw : ‖w.val‖ = 1)
    (t : Icc (0 : ℝ) 1) :
    (cycleS3Handle b).map (w, t) = sphereCircleChart
      (sphereCircleEquiv.symm (circEndVal b, cycleHandleRadius (handleRadiusParam b t)),
        circRimDir b w.val) := by
  rw [cycleS3Handle_map]
  cases b
  · rw [cycleHandleChart_false_eq_circle, hw]
    rfl
  · have hw0 : w.val ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hw
      exact zero_ne_one hw
    rw [cycleHandleChart_true_eq_circle hw0, hw, div_one]
    rfl

private theorem handle_mem_wholeVertical (b : Bool) (w : ClosedCell 2) (hw : ‖w.val‖ = 1)
    (t : Icc (0 : ℝ) 1) :
    (cycleS3Handle b).map (w, t) ∈ sphereEdgeBundle.wholeVertical (circVerticalComponent b) := by
  obtain ⟨hx, hproj⟩ := cycleS3Handle_proj b w t
  refine ⟨⟨_, hx⟩, ⟨?_, ?_⟩, rfl⟩
  · change edgeProj ⟨_, hx⟩ ∈ range (edgeInterval b)
    rw [hproj]
    exact ⟨t, rfl⟩
  · change edgeHeightR ((cycleS3Handle b).map (w, t)) = 1
    rw [cycleS3Handle_map, edgeHeightR_chart (handle_box w t), hw, one_pow]

private theorem wholeVertical_subset_handle (b : Bool) :
    sphereEdgeBundle.wholeVertical (circVerticalComponent b) ⊆ range (cycleS3Handle b).map := by
  rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
  rw [range_cycleS3Handle_eq]
  exact ⟨y, ⟨hy1, le_of_eq hy2⟩, rfl⟩

private theorem fibre_subset_wholeVertical_iff {b : Bool} {c : sphereCircleBaseOpens}
    (hc : c ∈ sphereCircleCbase) :
    sphereCircleBundle.fibre c ⊆ sphereEdgeBundle.wholeVertical (circVerticalComponent b) ↔
      circFaceFn false b c = 0 := by
  rw [circFaceFn_eq_zero_iff, sphereCircleBundle_fibre, range_subset_iff]
  constructor
  · intro h
    obtain ⟨⟨w, t⟩, hwt⟩ := wholeVertical_subset_handle b (h 1)
    obtain ⟨y, ⟨-, hy2⟩, hyx⟩ := h 1
    have h2 : edgeHeightR ((cycleS3Handle b).map (w, t)) = 1 := by
      rw [hwt, ← hyx]
      exact hy2
    rw [cycleS3Handle_map, edgeHeightR_chart (handle_box w t)] at h2
    have hn : ‖w.val‖ = 1 := by
      have := norm_nonneg w.val
      nlinarith
    rw [handle_eq_circle b w hn t] at hwt
    have hR := cycleHandleRadius_mem_Icc (handleRadiusParam_mem_Icc b t.2)
    have hsrc : (sphereCircleEquiv.symm (circEndVal b, cycleHandleRadius (handleRadiusParam b t)),
        circRimDir b w.val) ∈ sphereCircleChart.source := by
      rw [sphereCircleChart_source]
      refine ⟨sphereCircleEquiv_symm_mem ?_ ⟨by linarith [hR.1], by linarith [hR.2]⟩, mem_univ _⟩
      cases b <;> constructor <;> norm_num [circEndVal]
    have heq := (sphereCircleChart.left_inv hsrc).symm.trans
      ((congrArg sphereCircleChart.symm hwt).trans
        (sphereCircleChart.left_inv (sphereCircleChart_source_mem c 1)))
    have h1 : sphereCircleEquiv.symm (circEndVal b, cycleHandleRadius (handleRadiusParam b t)) =
        c.val := congrArg Prod.fst heq
    rw [← h1, circCoordL_symm]
    rfl
  · intro hψ s
    obtain ⟨⟨t₀, ht₀⟩, htr, -⟩ := cycleHandleRadius_inverse hc.2
    have htr' : cycleHandleRadius t₀ = (sphereCircleEquiv c.val).2 := htr
    let θ₀ : Circle := bif b then circleAntipode s else s
    have hθ : circRimDir b (planeOfCircle θ₀) = s := by
      cases b
      · exact unitOf_planeOfCircle s
      · change circleAntipode (unitOf (Complex.orthonormalBasisOneI.repr.symm
          (planeOfCircle (circleAntipode s)))) = s
        rw [unitOf_planeOfCircle, circleAntipode_antipode]
    let w : ClosedCell 2 := ⟨planeOfCircle θ₀, (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.norm_planeOfCircle_eq_one θ₀).le⟩
    let t : Icc (0 : ℝ) 1 := ⟨handleRadiusParam b t₀, handleRadiusParam_mem_Icc b ht₀⟩
    have hc' : c.val = sphereCircleEquiv.symm
        (circEndVal b, cycleHandleRadius (handleRadiusParam b (handleRadiusParam b t₀))) := by
      rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.handleRadiusParam_involutive, htr', ← hψ]
      exact (sphereCircleEquiv.symm_apply_apply c.val).symm
    have hx : sphereCircleChart (c.val, s) = (cycleS3Handle b).map (w, t) := by
      rw [handle_eq_circle b w (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.norm_planeOfCircle_eq_one θ₀) t]
      congr 1
      exact Prod.ext hc' hθ.symm
    rw [hx]
    exact handle_mem_wholeVertical b w (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.norm_planeOfCircle_eq_one θ₀) t

theorem circDefining_face_eq (f : Fin 4) :
    {c | c ∈ sphereCircleCbase ∧ circDefining f c = 0} =
      {c | c ∈ sphereCircleCbase ∧ sphereCircleBundle.fibre c ⊆
        circleFaceSet sphereSlimPieces sphereEdgeBundle (circFace f)} := by
  obtain ⟨⟨a, σ⟩, rfl⟩ := circFaceEquiv.surjective f
  rw [circDefining_face, circFace_apply]
  ext c
  refine and_congr_right fun hc => ?_
  cases a
  · exact (fibre_subset_wholeVertical_iff (b := σ) hc).symm
  · exact (fibre_subset_residualSet_iff (σ := σ) (c := c)).symm

theorem circDefining_ncard_le (c : sphereCircleBaseOpens) :
    Set.ncard {l : Fin 4 | circDefining l c = 0} ≤ 2 := by
  have h : {l : Fin 4 | circDefining l c = 0} =
      ↑(Finset.univ.filter fun l => circDefining l c = 0) := by
    ext l
    simp
  rw [h, Set.ncard_coe_finset]
  exact circDefining_depth c

variable (J : Junctions sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) sphereZeroDomains sphereCuspCores
  sphereSlimPieces sphereEdgeBundle sphereCircleBundle)

def sphereRowsOf : Rows sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) where
  zero := sphereZeroDomains
  cusp := sphereCuspCores
  slim := sphereSlimPieces
  edge := sphereEdgeBundle
  edgeModels := sphereEdgeModels
  circle := sphereCircleBundle
  junctions := J
  labelledTubes := sphereLabelledTubes J

theorem circDefining_double_registered (c : sphereCircleBaseOpens) (f f' : Fin 4) (hne : f ≠ f')
    (h : circDefining f c = 0) (h' : circDefining f' c = 0) :
    ∃ e : sphereEdgeBundle.EdgeEnd, c = J.rimBase e.1 ∧
      ((circFace f = .vertical e.component ∧
          circFace f' = .horizontal (J.horizontal e)) ∨
        (circFace f = .horizontal (J.horizontal e) ∧
          circFace f' = .vertical e.component)) ∧
      ∀ f'', f'' ≠ f → f'' ≠ f' → circDefining f'' c < 0 := by
  obtain ⟨k, rfl⟩ := circCorner_center c f f' hne h h'
  let e := sphereEdgeEndEquiv (finTwoEquiv.symm (circCornerEquiv.symm k).1,
    (circCornerEquiv.symm k).2)
  have hside : circEndSide e = (circCornerEquiv.symm k).1 := by
    rw [circEndSide_apply, Equiv.apply_symm_apply]
  have hend : circEndEnd e = (circCornerEquiv.symm k).2 := circEndEnd_apply _ _
  have hcenter : circCorner k (0, 0) = J.rimBase e.1 := by
    rw [rimBase_eq_circCorner J e, hside, hend]
    rfl
  have h0 := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.rimBox_two_zero
  have hother : ∀ l, l ≠ circCornerFirst k → l ≠ circCornerSecond k →
      circDefining l (circCorner k (0, 0)) < 0 := fun l h1 h2 => circCorner_other k l _ h1 h2 h0
  have hmem : ∀ l, circDefining l (circCorner k (0, 0)) = 0 →
      l = circCornerFirst k ∨ l = circCornerSecond k := by
    intro l hl
    by_contra hcon
    exact (hother l (fun h1 => hcon (Or.inl h1)) (fun h2 => hcon (Or.inr h2))).ne hl
  have hlab1 : circFace (circCornerFirst k) = .vertical e.component := by
    rw [circCornerFirst, circFace_apply, component_eq_circVerticalComponent, hside]
    rfl
  have hlab2 : circFace (circCornerSecond k) = .horizontal (J.horizontal e) := by
    rw [circCornerSecond, circFace_apply, horizontal_eq_circEndLabel J e, circEndLabel,
      hside, hend]
    rfl
  rcases hmem f h with rfl | rfl <;> rcases hmem f' h' with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨e, hcenter, Or.inl ⟨hlab1, hlab2⟩, fun f'' h1 h2 => hother f'' h1 h2⟩
  · exact ⟨e, hcenter, Or.inr ⟨hlab2, hlab1⟩, fun f'' h1 h2 => hother f'' h2 h1⟩
  · exact absurd rfl hne

theorem circDefining_canonical (e : sphereEdgeBundle.EdgeEnd) (c : sphereCircleBaseOpens) :
    circDefining (circFace.symm (.vertical e.component)) c = -(circTubeChart e c).1 ∧
      circDefining (circFace.symm (.horizontal (J.horizontal e))) c =
        -(circTubeChart e c).2 := by
  have h1 : (CircleFaceLabel.vertical e.component : CircleFaceLabel sphereSlimPieces.ResidualFace
      sphereEdgeBundle.EdgeBaseComponent) = circFaceFun (false, circEndSide e) := by
    rw [component_eq_circVerticalComponent]
    rfl
  have h2 : (CircleFaceLabel.horizontal (J.horizontal e) : CircleFaceLabel
      sphereSlimPieces.ResidualFace sphereEdgeBundle.EdgeBaseComponent) =
        circFaceFun (true, circEndLabel e) := by
    rw [horizontal_eq_circEndLabel J e]
    rfl
  rw [h1, h2, circFace_symm, circFace_symm, circDefining_face, circDefining_face,
    circTubeChart_apply]
  exact ⟨rfl, rfl⟩

def sphereGlobalFaces : GlobalFaceFunctions (sphereRowsOf J) where
  base := ⊤
  cbase_subset _ _ := trivial
  Face := Fin 4
  finite := inferInstance
  actualFace := circFace
  fn := circDefining
  smooth f := (circDefining_smooth f).contMDiffOn
  zero_regular f c _ _ := circDefining_regular f c
  base_eq := by
    change sphereCircleCbase =
      {c | c ∈ (⊤ : TopologicalSpace.Opens sphereCircleBaseOpens) ∧ ∀ l, circDefining l c ≤ 0}
    rw [sphereCircleCbase_eq]
    ext c
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  face_eq := circDefining_face_eq
  depth_le_two c _ := circDefining_ncard_le c
  double_independent c _ f f' hne h h' := circDefining_independent c f f' hne h h'
  double_registered c _ f f' hne h h' := circDefining_double_registered J c f f' hne h h'
  canonical_near_corner e c _ := circDefining_canonical J e c

def spherePrepared : Prepared sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) where
  rows := sphereRowsOf J
  globalFaces := sphereGlobalFaces J

def sphereGlobalFaceLink :
    GlobalFaceLink (sphereGlobalFaces J) sphereCircleRegion sphereCircleRestriction where
  range_subset _ _ := trivial
  faceIndex := Equiv.refl (Fin 4)
  defining_eq _ _ := rfl

def circEndOfCorner : Fin 4 ≃ sphereEdgeBundle.EdgeEnd :=
  circCornerEquiv.symm.trans
    ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl Bool)).trans sphereEdgeEndEquiv)

theorem circEndOfCorner_apply (k : Fin 4) :
    circEndOfCorner k = sphereEdgeEndEquiv (finTwoEquiv.symm (circCornerEquiv.symm k).1,
      (circCornerEquiv.symm k).2) :=
  rfl

theorem circEndOfCorner_handle (h : Fin 2) (b : Bool) :
    circEndOfCorner (sphereHandleCorner h b) = sphereEdgeEndEquiv (h, b) := by
  rw [circEndOfCorner_apply, sphereHandleCorner, Equiv.symm_apply_apply]
  dsimp only
  rw [Equiv.symm_apply_apply]

theorem sphere_corner_center (k : Fin 4) : circCorner k (0, 0) = J.rimBase (circEndOfCorner k).1 := by
  rw [rimBase_eq_circCorner J, circEndOfCorner_apply, circEndSide_apply, circEndEnd_apply,
    Equiv.apply_symm_apply]
  rfl

theorem circFace_first (h : Fin 2) (b : Bool) :
    circFace (circCornerFirst (sphereHandleCorner h b)) =
      .vertical (circVerticalComponent (finTwoEquiv h)) := by
  rw [circCornerFirst, sphereHandleCorner, Equiv.symm_apply_apply, circFace_apply]
  rfl

theorem circFace_second (h : Fin 2) (b : Bool) :
    circFace (circCornerSecond (sphereHandleCorner h b)) =
      .horizontal (J.horizontal (sphereEdgeEndEquiv (h, b))) := by
  rw [horizontal_eq_circEndLabel J, circEndLabel_apply, circCornerSecond, sphereHandleCorner,
    Equiv.symm_apply_apply, circFace_apply]
  rfl

theorem circRim_tube_point (b e : Bool) {p : Circle × (ℝ × ℝ)} (hp : p.2 ∈ rimBox 2) :
    ∃ hx : circRim b e p ∈ sphereCircleDomain,
      sphereCircleProj ⟨circRim b e p, hx⟩ ∈ circTubeBase (sphereEdgeEndEquiv (finTwoEquiv.symm b, e)) ∧
      circTubeChart (sphereEdgeEndEquiv (finTwoEquiv.symm b, e))
        (sphereCircleProj ⟨circRim b e p, hx⟩) = (1 / 16 * p.2.1, 1 / 16 * p.2.2) := by
  obtain ⟨hx, hproj⟩ := circRim_proj b e hp
  refine ⟨hx, ?_, ?_⟩
  · rw [hproj]
    change circCornerChart b e p.2 ∈ (circCornerChart (circEndSide _) (circEndEnd _)).target
    rw [circEndSide_apply, circEndEnd_apply, Equiv.apply_symm_apply]
    exact (circCornerChart b e).map_source (by rw [circCornerChart_source]; exact hp)
  · rw [hproj, circTubeChart_apply, circEndLabel_apply, circEndSide_apply, Equiv.apply_symm_apply]
    obtain ⟨h1, h2⟩ := circCoordL_circCornerChart b e hp
    rw [h1, h2, circSlack_circCornerInv _ _ hp.1, circSlack_circCornerInv _ _ hp.2]

private theorem circTube_height_chart {e : sphereEdgeBundle.EdgeEnd} {x : sphereCircleDomain}
    (hx : sphereCircleProj x ∈ circTubeBase e) :
    edgeHeightR x.val - 1 = (circTubeChart e (sphereCircleProj x)).1 := by
  rw [circTubeChart_apply, circTube_height (circTube_target hx)]
  ring

theorem circRim_height (b e : Bool) {p : Circle × (ℝ × ℝ)} (hp : p.2 ∈ rimBox 2) :
    ∃ _ : circRim b e p ∈ edgeSource, edgeHeightR (circRim b e p) - 1 = 1 / 16 * p.2.1 := by
  obtain ⟨_, hbase, hchart⟩ := circRim_tube_point b e hp
  refine ⟨circTube_mem_edgeSource (circTube_target hbase), ?_⟩
  have h1 := circTube_height_chart hbase
  rw [hchart] at h1
  exact h1

theorem circRim_horizontal (h : Fin 2) (b : Bool) {p : Circle × (ℝ × ℝ)} (hp : p.2 ∈ rimBox 2) :
    sphereSlimPieces.residualFn (J.horizontal (sphereEdgeEndEquiv (h, b)))
      (circRim (finTwoEquiv h) b p) = 1 / 16 * p.2.2 := by
  obtain ⟨hx, -, hchart⟩ := circRim_tube_point (finTwoEquiv h) b hp
  have h2 := circTube_face J (e := sphereEdgeEndEquiv (finTwoEquiv.symm (finTwoEquiv h), b))
    ⟨circRim (finTwoEquiv h) b p, hx⟩
  rw [hchart, Equiv.symm_apply_apply] at h2
  exact h2.symm

theorem circRim_target_eq (b e : Bool) :
    (circRim b e).target = Subtype.val '' (sphereCircleProj ⁻¹' (circCornerChart b e).target) := by
  ext x
  rw [mem_circRim_target]
  constructor
  · rintro ⟨hx, hc⟩
    exact ⟨⟨x, mem_sphereCircleDomain_iff.2 hx⟩, mem_circCornerChart_target.2 hc, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨mem_sphereCircleDomain_iff.1 y.2, mem_circCornerChart_target.1 hy⟩

theorem sphereRim_target_full (h : Fin 2) (b : Bool) :
    (circRim (finTwoEquiv h) b).target =
      Subtype.val '' (sphereCircleProj ⁻¹' (circCorner (sphereHandleCorner h b)).target) := by
  rw [circCorner_sphereHandleCorner]
  exact circRim_target_eq _ _

theorem sphereRim_target_in_tube (h : Fin 2) (b : Bool) :
    (circRim (finTwoEquiv h) b).target ⊆
      Subtype.val '' (sphereCircleProj ⁻¹' circTubeBase (sphereEdgeEndEquiv (h, b))) := by
  rw [circRim_target_eq]
  refine image_mono (preimage_mono fun c hc => ?_)
  change c ∈ (circCornerChart (circEndSide _) (circEndEnd _)).target
  rw [circEndSide_apply, circEndEnd_apply]
  exact hc

def sphereLabelledCompatibility :
    LabelledCornerCompatibility (spherePrepared J) sphereEdgeLayer sphereCircleRegion
      sphereRimLayer where
  edgeLink := sphereEdgeLink
  circleLink := sphereCircleRestriction
  globalFaces := sphereGlobalFaceLink J
  endOfCorner := circEndOfCorner
  corner_center k := sphere_corner_center J k
  endpoint_label h b := (circEndOfCorner_handle h b).symm
  first_label h b := circFace_first h b
  second_label h b := circFace_second J h b
  height_eq h b _ hp := circRim_height (finTwoEquiv h) b ((mem_circRim_source _ _).1 hp)
  horizontal_eq h b _ hp := circRim_horizontal J h b ((mem_circRim_source _ _).1 hp)
  target_full h b := sphereRim_target_full h b
  target_in_raw_tube h b := sphereRim_target_in_tube h b

theorem circRim_vertex_side (h : Fin 2) (b : Bool) {p : Circle × (ℝ × ℝ)}
    (hp : p ∈ (sphereRimLayer.rimChart h b).source) :
    sphereRimLayer.rimChart h b p ∈
        sphereSlimPieces.rowSet ((sphereLabelledCompatibility J).handleEndOwner h b) ↔
      p.2.2 ≤ 0 := by
  have hp' := (mem_circRim_source _ _).1 hp
  obtain ⟨hx, -, hchart⟩ := circRim_tube_point (finTwoEquiv h) b hp'
  have hv := circTube_vertex_side J (e := sphereEdgeEndEquiv (finTwoEquiv.symm (finTwoEquiv h), b))
    (x := ⟨circRim (finTwoEquiv h) b p, hx⟩)
  rw [hchart, Equiv.symm_apply_apply] at hv
  refine hv.trans ?_
  change 1 / 16 * p.2.2 ≤ 0 ↔ _
  constructor <;> intro h <;> linarith

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

section SphereCornersWide

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private theorem one_add_pos_of_absW {s : ℝ} (hs : |s| < 5 / 2) : 0 < 1 + 1 / 16 * s := by
  have := (abs_lt.1 hs).1
  linarith

theorem circCornerInv_posW (a σ : Bool) {s : ℝ} (hs : |s| < 5 / 2) : 0 < circCornerInv a σ s := by
  have hu := one_add_pos_of_absW hs
  have hl := (abs_lt.1 hs).1
  have hh := (abs_lt.1 hs).2
  have hsq := Real.sqrt_pos.2 hu
  cases a <;> cases σ <;> simp only [circCornerInv]
  · exact hsq
  · positivity
  · exact circQ_pos ⟨by linarith, by linarith⟩
  · exact circQ_pos ⟨by linarith, by linarith⟩

theorem circSlack_circCornerInvW (a σ : Bool) {s : ℝ} (hs : |s| < 5 / 2) :
    circSlack a σ (circCornerInv a σ s) = 1 / 16 * s := by
  have hu := one_add_pos_of_absW hs
  have hl := (abs_lt.1 hs).1
  have hh := (abs_lt.1 hs).2
  cases a <;> cases σ <;> simp only [circSlack, circCornerInv]
  · rw [Real.sq_sqrt hu.le]
    ring
  · have hsq := Real.sqrt_pos.2 hu
    rw [div_pow, Real.sq_sqrt hu.le]
    field_simp
    ring
  · rw [circHeight_circQ ⟨by linarith, by linarith⟩]
    ring
  · rw [circHeight_circQ ⟨by linarith, by linarith⟩]
    ring

private theorem circCornerInv_mem_wideW (a σ : Bool) {s : ℝ} (hs : |s| < 5 / 2) :
    circCornerInv a σ s ∈ Ioo (1 / 2 : ℝ) 8 := by
  have hu := one_add_pos_of_absW hs
  have hl := (abs_lt.1 hs).1
  have hh := (abs_lt.1 hs).2
  have hs1 : 1 / 2 < √(1 + 1 / 16 * s) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hs2 : √(1 + 1 / 16 * s) < 8 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hsq := Real.sqrt_pos.2 hu
  cases a <;> cases σ <;> simp only [circCornerInv]
  · exact ⟨hs1, hs2⟩
  · constructor
    · rw [lt_div_iff₀ hsq]
      linarith
    · rw [div_lt_iff₀ hsq]
      linarith
  · exact circQ_mem_wide (by linarith) (by linarith)
  · exact circQ_mem_wide (by linarith) (by linarith)

private theorem contDiffAt_circCornerInvW (a σ : Bool) {s : ℝ} (hs : |s| < 5 / 2) :
    ContDiffAt ℝ ∞ (circCornerInv a σ) s := by
  have hu := one_add_pos_of_absW hs
  have hl := (abs_lt.1 hs).1
  have hh := (abs_lt.1 hs).2
  have hlin : ContDiffAt ℝ ∞ (fun s : ℝ => 1 + 1 / 16 * s) s :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hsq : ContDiffAt ℝ ∞ (fun s : ℝ => √(1 + 1 / 16 * s)) s := hlin.sqrt hu.ne'
  cases a <;> cases σ
  · exact hsq
  · exact contDiffAt_const.div hsq (Real.sqrt_pos.2 hu).ne'
  · exact (contDiffAt_circQ ⟨by linarith, by linarith⟩).comp s
      ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)
  · exact (contDiffAt_circQ ⟨by linarith, by linarith⟩).comp s
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))

theorem circSlack_other_gtW (a σ : Bool) {t : ℝ} (ht : 0 < t) (h : |circSlack a σ t| < 5 / 32) :
    1 < circSlack a (!σ) t := by
  have hl := (abs_lt.1 h).1
  have hu := (abs_lt.1 h).2
  have ht2 : 0 < t ^ 2 := by positivity
  cases a <;> cases σ <;> simp only [circSlack, Bool.not_false, Bool.not_true] at hl hu ⊢
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ ht2]
    nlinarith
  · have h16 : 16 / t ^ 2 < 37 / 32 := by linarith
    rw [div_lt_iff₀ ht2] at h16
    nlinarith
  · linarith
  · linarith

private theorem abs_sixteen_mul_ltW {s : ℝ} (h : |16 * s| < 5 / 2) :
    -(5 / 32) < s ∧ s < 5 / 32 := by
  rw [abs_lt] at h
  constructor <;> linarith [h.1, h.2]

def circPlaneTargetW (σ σ' : Bool) : Set (ℝ × ℝ) :=
  {u | 0 < u.1 ∧ 0 < u.2 ∧ |16 * circSlack false σ u.1| < 5 / 2 ∧
    |16 * circSlack true σ' u.2| < 5 / 2}

theorem isOpen_circPlaneTargetW (σ σ' : Bool) : IsOpen (circPlaneTargetW σ σ') := by
  have hQ : IsOpen {u : ℝ × ℝ | 0 < u.1 ∧ 0 < u.2} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  have h := (contDiffOn_circPlaneInv σ σ').continuousOn.isOpen_inter_preimage hQ
    ((isOpen_Ioo (a := (-5 / 2 : ℝ)) (b := 5 / 2)).prod
      (isOpen_Ioo (a := (-5 / 2 : ℝ)) (b := 5 / 2)))
  convert h using 1
  ext u
  simp only [circPlaneTargetW, circPlaneInv, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_prod,
    mem_Ioo, abs_lt]
  constructor
  · rintro ⟨h1, h2, ⟨h3, h4⟩, h5, h6⟩
    exact ⟨⟨h1, h2⟩, ⟨by linarith, h4⟩, ⟨by linarith, h6⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩
    exact ⟨h1, h2, ⟨by linarith, h4⟩, ⟨by linarith, h6⟩⟩

theorem contDiffOn_circPlaneMapW (σ σ' : Bool) :
    ContDiffOn ℝ ∞ (circPlaneMap σ σ') (rimBox (5 / 2)) := by
  change ContDiffOn ℝ ∞
    (fun v : ℝ × ℝ => (circCornerInv false σ v.1, circCornerInv true σ' v.2))
    (rimBox (5 / 2))
  apply ContDiffOn.prodMk
  · intro v hv
    exact ((contDiffAt_circCornerInvW false σ hv.1).comp v contDiffAt_fst).contDiffWithinAt
  · intro v hv
    exact ((contDiffAt_circCornerInvW true σ' hv.2).comp v contDiffAt_snd).contDiffWithinAt

def circPlaneChartW (σ σ' : Bool) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞ where
  toFun := circPlaneMap σ σ'
  invFun := circPlaneInv σ σ'
  source := rimBox (5 / 2)
  target := circPlaneTargetW σ σ'
  map_source' v hv := by
    refine ⟨circCornerInv_posW false σ hv.1, circCornerInv_posW true σ' hv.2, ?_, ?_⟩
    · change |16 * circSlack false σ (circCornerInv false σ v.1)| < 5 / 2
      rw [circSlack_circCornerInvW false σ hv.1, sixteen_mul_one_div]
      exact hv.1
    · change |16 * circSlack true σ' (circCornerInv true σ' v.2)| < 5 / 2
      rw [circSlack_circCornerInvW true σ' hv.2, sixteen_mul_one_div]
      exact hv.2
  map_target' u hu := ⟨hu.2.2.1, hu.2.2.2⟩
  left_inv' v hv := by
    change (16 * circSlack false σ (circCornerInv false σ v.1),
      16 * circSlack true σ' (circCornerInv true σ' v.2)) = v
    rw [circSlack_circCornerInvW false σ hv.1, circSlack_circCornerInvW true σ' hv.2,
      sixteen_mul_one_div, sixteen_mul_one_div]
  right_inv' u hu := by
    change (circCornerInv false σ (16 * circSlack false σ u.1),
      circCornerInv true σ' (16 * circSlack true σ' u.2)) = u
    rw [circCornerInv_circSlack false σ hu.1, circCornerInv_circSlack true σ' hu.2.1]
  open_source := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.isOpen_rimBox (5 / 2)
  open_target := isOpen_circPlaneTargetW σ σ'
  contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.2 (contDiffOn_circPlaneMapW σ σ')
  contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.2
    ((contDiffOn_circPlaneInv σ σ').mono fun _ hu => ⟨hu.1, hu.2.1⟩)

def circCornerChartW (b e : Bool) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ℝ × ℝ) sphereCircleBaseOpens ∞ :=
  (circPlaneChartW b (b ^^ e)).trans circToBase

theorem circPlaneMap_mem_baseW {σ σ' : Bool} {v : ℝ × ℝ} (hv : v ∈ rimBox (5 / 2)) :
    sphereCircleEquiv.symm (circPlaneMap σ σ' v) ∈ sphereCircleBaseSet :=
  sphereCircleEquiv_symm_mem (circCornerInv_mem_wideW false σ hv.1)
    (circCornerInv_mem_wideW true σ' hv.2)

theorem circCornerChartW_source (b e : Bool) : (circCornerChartW b e).source = rimBox (5 / 2) := by
  ext v
  change v ∈ rimBox (5 / 2) ∩ circPlaneMap b (b ^^ e) ⁻¹' circToBase.source ↔ _
  rw [circToBase_source]
  exact ⟨fun h => h.1, fun h => ⟨h, circPlaneMap_mem_baseW h⟩⟩

theorem circCornerChartW_val (b e : Bool) {v : ℝ × ℝ} (hv : v ∈ rimBox (5 / 2)) :
    (circCornerChartW b e v).val = sphereCircleEquiv.symm (circPlaneMap b (b ^^ e) v) :=
  circToBase_val (circPlaneMap_mem_baseW hv)

private theorem mem_circCornerChartW_target {b e : Bool} {c : sphereCircleBaseOpens} :
    c ∈ (circCornerChartW b e).target ↔ sphereCircleEquiv c.val ∈ circPlaneTargetW b (b ^^ e) := by
  change c ∈ circToBase.target ∩ circToBase.symm ⁻¹' circPlaneTargetW b (b ^^ e) ↔ _
  rw [mem_inter_iff, mem_preimage, circToBase_symm]
  exact ⟨fun h => h.2, fun h => ⟨mem_circToBase_target c, h⟩⟩

private theorem circPlaneTarget_subset_W (σ σ' : Bool) :
    circPlaneTarget σ σ' ⊆ circPlaneTargetW σ σ' :=
  fun _ hu => ⟨hu.1, hu.2.1, by linarith [hu.2.2.1], by linarith [hu.2.2.2]⟩

private theorem circHandleS_memW (σ' : Bool) {r : ℝ} (hr : 0 < r)
    (h : |16 * circSlack true σ' r| < 5 / 2) :
    circHandleS σ' r ∈ Ioo (-1 / 2 : ℝ) (3 / 2) ∧ cycleHandleRadius (circHandleS σ' r) = r ∧
      (σ' = false → circHandleS σ' r ≤ 1 / 4) ∧ (σ' = true → 3 / 4 ≤ circHandleS σ' r) := by
  have hb := abs_sixteen_mul_ltW h
  have hD : 0 < 5 * (r ^ 2 + 4) := by positivity
  cases σ'
  · simp only [circSlack] at hb
    rw [circHeight_add] at hb
    have h1 := hb.1
    have h2 := hb.2
    rw [lt_div_iff₀ hD] at h1
    rw [div_lt_iff₀ hD] at h2
    have hr1 : r < 5 / 4 := by nlinarith
    have hr2 : 1 / 2 < r := by nlinarith
    simp only [circHandleS]
    refine ⟨⟨by linarith, by linarith⟩, ?_, fun _ => by linarith, fun h => absurd h (by decide)⟩
    rw [cycleHandleRadius_inner (by linarith)]
    ring
  · simp only [circSlack] at hb
    rw [circHeight_sub] at hb
    have h1 := hb.1
    have h2 := hb.2
    rw [lt_div_iff₀ hD] at h1
    rw [div_lt_iff₀ hD] at h2
    have hr1 : 16 / 5 < r := by nlinarith
    have hr2 : r < 6 := by nlinarith
    have hq1 : 4 / r < 5 / 4 := by rw [div_lt_iff₀ hr]; linarith
    have hq2 : 2 / 3 < 4 / r := by rw [lt_div_iff₀ hr]; linarith
    simp only [circHandleS]
    refine ⟨⟨by linarith, by linarith⟩, ?_, fun h => absurd h (by decide), fun _ => by linarith⟩
    rw [cycleHandleRadius_outer (by linarith)]
    field_simp
    ring

private theorem circHandleW_mem_ballW (b : Bool) {ψ : ℝ} (hψ : 0 < ψ) (θ : Circle)
    (h : |16 * circSlack false b ψ| < 5 / 2) : circHandleW b ψ θ ∈ Metric.ball (0 : E2) 2 := by
  have hb := abs_sixteen_mul_ltW h
  rw [Metric.mem_ball, dist_zero_right]
  have hsq := circHandleW_norm_sq b hψ θ
  have hn := norm_nonneg (circHandleW b ψ θ)
  nlinarith

private theorem circTube_mem_edgeBoxW {b σ' : Bool} {u : ℝ × ℝ} (hu : u ∈ circPlaneTargetW b σ')
    (θ : Circle) :
    (circHandleW b u.1 θ, handleRadiusParam b (circHandleS σ' u.2)) ∈ edgeBox :=
  ⟨circHandleW_mem_ballW b hu.1 θ hu.2.2.1,
    handleRadiusParam_mem_Ioo b (circHandleS_memW σ' hu.2.1 hu.2.2.2).1⟩

private theorem sphereCircleChart_eq_handleW {b σ' : Bool} {u : ℝ × ℝ}
    (hu : u ∈ circPlaneTargetW b σ') (θ : Circle) :
    sphereCircleChart (sphereCircleEquiv.symm u, θ) =
      cycleHandleChart b (circHandleW b u.1 θ, handleRadiusParam b (circHandleS σ' u.2)) := by
  have hr := (circHandleS_memW σ' hu.2.1 hu.2.2.2).2.1
  have hψ : 0 < u.1 := hu.1
  rw [show u = (u.1, u.2) from rfl, sphereCircleChart_equiv_symm, cycleHandleChart_eq]
  dsimp only
  cases b
  · simp only [handleRadiusParam, Bool.cond_false, Bool.false_eq_true, ↓reduceIte, hr]
    rfl
  · simp only [handleRadiusParam, Bool.cond_true, ↓reduceIte, sub_sub_cancel, hr]
    have hs := sphereCircleChart_neg (div_pos (by norm_num : (0 : ℝ) < 4) hψ) u.2
      (circleAntipode θ)
    rw [circleAntipode_antipode] at hs
    rw [show 4 / (4 / u.1) = u.1 by field_simp] at hs
    rw [show circHandleW true u.1 θ = (4 / u.1) • planeOfCircle (circleAntipode θ) from rfl,
      hs, sphereCircleChart_equiv_symm]

section TubeW

variable {b σ' : Bool} {x : sphereCircleDomain}

private theorem circTube_eq_handleW
    (hx : sphereCircleEquiv (sphereCircleProj x).val ∈ circPlaneTargetW b σ') :
    x.val = cycleHandleChart b
      (circHandleW b (circCoordL false (sphereCircleProj x).val) (sphereCircleChart.symm x.val).2,
        handleRadiusParam b (circHandleS σ' (circCoordL true (sphereCircleProj x).val))) :=
  (circDomain_eq_chart x).trans (sphereCircleChart_eq_handleW hx _)

private theorem circTube_mem_boxW
    (hx : sphereCircleEquiv (sphereCircleProj x).val ∈ circPlaneTargetW b σ') :
    (circHandleW b (circCoordL false (sphereCircleProj x).val) (sphereCircleChart.symm x.val).2,
        handleRadiusParam b (circHandleS σ' (circCoordL true (sphereCircleProj x).val))) ∈
      edgeBox :=
  circTube_mem_edgeBoxW hx _

theorem circTube_mem_edgeSourceW
    (hx : sphereCircleEquiv (sphereCircleProj x).val ∈ circPlaneTargetW b σ') :
    x.val ∈ edgeSource := by
  rw [circTube_eq_handleW hx]
  exact chart_mem_edgeSource (circTube_mem_boxW hx)

theorem circTube_heightW
    (hx : sphereCircleEquiv (sphereCircleProj x).val ∈ circPlaneTargetW b σ') :
    edgeHeightR x.val = circSlack false b (circCoordL false (sphereCircleProj x).val) + 1 := by
  rw [circTube_eq_handleW hx, edgeHeightR_chart (circTube_mem_boxW hx)]
  exact circHandleW_norm_sq b (circCoordL_pos false _) _

private theorem circTube_edgeProjE_of_mem_circPlaneTargetW
    (hx : sphereCircleEquiv (sphereCircleProj x).val ∈ circPlaneTargetW b σ') :
    edgeProjE x.val = edgeLineEquiv
      (handleRadiusParam b (circHandleS σ' (circCoordL true (sphereCircleProj x).val)) +
        edgeShift b) := by
  rw [circTube_eq_handleW hx, edgeProjE_chart (circTube_mem_boxW hx)]

end TubeW

def circTubeBaseW (e : sphereEdgeBundle.EdgeEnd) : TopologicalSpace.Opens sphereCircleBaseOpens :=
  ⟨(circCornerChartW (circEndSide e) (circEndEnd e)).target,
    (circCornerChartW (circEndSide e) (circEndEnd e)).open_target⟩

theorem mem_circTubeBaseW {e : sphereEdgeBundle.EdgeEnd} {c : sphereCircleBaseOpens} :
    c ∈ circTubeBaseW e ↔
      sphereCircleEquiv c.val ∈ circPlaneTargetW (circEndSide e) (circEndLabel e) :=
  mem_circCornerChartW_target

theorem circTubeBase_subset_W (e : sphereEdgeBundle.EdgeEnd) :
    (circTubeBase e : Set sphereCircleBaseOpens) ⊆ circTubeBaseW e := fun _ hc =>
  mem_circTubeBaseW.2 (circPlaneTarget_subset_W _ _ (mem_circTubeBase.1 hc))

def circTubeChartW (e : sphereEdgeBundle.EdgeEnd) :
    PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℝ × ℝ) sphereCircleBaseOpens (ℝ × ℝ) ∞ :=
  (circCornerChartW (circEndSide e) (circEndEnd e)).symm.trans circTubeScale

theorem circTubeChartW_eq (e : sphereEdgeBundle.EdgeEnd) (c : sphereCircleBaseOpens) :
    circTubeChartW e c = circTubeChart e c :=
  rfl

theorem circTubeChartW_center (e : sphereEdgeBundle.EdgeEnd) :
    circTubeChartW e (circCornerChart (circEndSide e) (circEndEnd e) (0, 0)) = (0, 0) := by
  rw [circTubeChartW_eq]
  exact circTubeChart_center e

theorem circTubeChartW_source (e : sphereEdgeBundle.EdgeEnd) :
    (circTubeChartW e).source = (circCornerChartW (circEndSide e) (circEndEnd e)).target := by
  change (circCornerChartW (circEndSide e) (circEndEnd e)).target ∩
    (circCornerChartW (circEndSide e) (circEndEnd e)).symm ⁻¹' univ = _
  rw [preimage_univ, inter_univ]

section TubePointW

variable {e : sphereEdgeBundle.EdgeEnd} {x : sphereCircleDomain}

theorem circTube_targetW (hx : sphereCircleProj x ∈ circTubeBaseW e) :
    sphereCircleEquiv (sphereCircleProj x).val ∈
      circPlaneTargetW (circEndSide e) (circEndLabel e) :=
  mem_circTubeBaseW.1 hx

private theorem circHandleS_mem_Icc_iffW {σ' : Bool} {r : ℝ} (hr : 0 < r)
    (h : |16 * circSlack true σ' r| < 5 / 2) :
    circHandleS σ' r ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ circSlack true σ' r := by
  obtain ⟨-, -, h1, h2⟩ := circHandleS_memW σ' hr h
  cases σ'
  · rw [circSlack_false_nonneg_iff true hr]
    have h1' := h1 rfl
    simp only [circHandleS, mem_Icc] at h1' ⊢
    constructor
    · intro h
      linarith [h.1]
    · intro h
      exact ⟨by linarith, by linarith⟩
  · rw [circSlack_true_nonneg_iff true hr]
    have h2' := h2 rfl
    simp only [circHandleS, mem_Icc] at h2' ⊢
    have key : 1 ≤ 4 / r ↔ r ≤ 4 := by
      rw [le_div_iff₀ hr, one_mul]
    constructor
    · intro h
      exact key.1 (by linarith [h.2])
    · intro h
      exact ⟨by linarith, by linarith [key.2 h]⟩

private theorem circSlack_mem_Icc_iffW (a σ : Bool) {t : ℝ} (ht : 0 < t)
    (h : |16 * circSlack a σ t| < 5 / 2) :
    t ∈ Icc (1 : ℝ) 4 ↔ 0 ≤ circSlack a σ t := by
  have h' : |circSlack a σ t| < 5 / 32 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at h
    linarith
  have hother := circSlack_other_gtW a σ ht h'
  rw [mem_Icc]
  cases σ
  · rw [circSlack_false_nonneg_iff a ht]
    have h4 := (circSlack_true_nonneg_iff a ht).1
      (by simp only [Bool.not_false] at hother; linarith)
    exact ⟨fun h => h.1, fun h => ⟨h, h4⟩⟩
  · rw [circSlack_true_nonneg_iff a ht]
    have h1 := (circSlack_false_nonneg_iff a ht).1
      (by simp only [Bool.not_true] at hother; linarith)
    exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩

private theorem circTube_descendedW (hx : sphereCircleProj x ∈ circTubeBaseW e) :
    circSlack true (circEndLabel e) (circCoordL true (sphereCircleProj x).val) =
      circDescended e (edgeProj ⟨x.val, circTube_mem_edgeSourceW (circTube_targetW hx)⟩) := by
  have hx' := circTube_targetW hx
  have hr := (circHandleS_memW (r := circCoordL true (sphereCircleProj x).val) (circEndLabel e)
    (circCoordL_pos true _) hx'.2.2.2).2.1
  change _ = circDescendedReal e (edgeLineEquiv.symm (edgeProjE x.val))
  rw [circTube_edgeProjE_of_mem_circPlaneTargetW hx', ContinuousLinearEquiv.symm_apply_apply, circDescendedReal,
    add_sub_cancel_right, handleRadiusParam_involutive, hr]

theorem circTube_edge_sideW (hx : sphereCircleProj x ∈ circTubeBaseW e) :
    x.val ∈ sphereEdgeBundle.wholeComponent e.component ↔
      0 ≤ (circTubeChartW e (sphereCircleProj x)).2 ∧
        (circTubeChartW e (sphereCircleProj x)).1 ≤ 0 := by
  have hx' := circTube_targetW hx
  have hcomp : e.component.1 = range (edgeInterval (circEndSide e)) :=
    connectedComponentIn_edgeCbase ⟨iccEnd (circEndEnd e), (circEnd_val e).symm⟩
  rw [EdgeBundle.mem_wholeComponent_iff (circTube_mem_edgeSourceW hx'), hcomp,
    circTubeChartW_eq, circTubeChart_apply]
  apply and_congr
  · change edgeProj ⟨x.val, circTube_mem_edgeSourceW hx'⟩ ∈ range (edgeInterval (circEndSide e)) ↔ _
    rw [range_edgeInterval, mem_preimage]
    change edgeLineEquiv.symm (edgeProjE x.val) ∈ _ ↔ _
    rw [circTube_edgeProjE_of_mem_circPlaneTargetW hx', ContinuousLinearEquiv.symm_apply_apply,
      ← circHandleS_mem_Icc_iffW (r := circCoordL true (sphereCircleProj x).val)
        (circCoordL_pos true _) hx'.2.2.2,
      ← handleRadiusParam_mem_Icc_iff (circEndSide e)]
    simp only [mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · change edgeHeightR x.val ≤ 1 ↔ _
    rw [circTube_heightW hx']
    constructor <;> intro h <;> linarith

theorem circTube_region_sideW (hx : sphereCircleProj x ∈ circTubeBaseW e) :
    x.val ∈ sphereCircleBundle.region ↔
      0 ≤ (circTubeChartW e (sphereCircleProj x)).1 ∧
        0 ≤ (circTubeChartW e (sphereCircleProj x)).2 := by
  have hx' := circTube_targetW hx
  have hmem : x.val ∈ sphereCircleBundle.region ↔ sphereCircleProj x ∈ sphereCircleCbase :=
    Subtype.val_injective.mem_set_image
  rw [hmem, circTubeChartW_eq, circTubeChart_apply]
  change (sphereCircleEquiv (sphereCircleProj x).val).1 ∈ Icc (1 : ℝ) 4 ∧
    (sphereCircleEquiv (sphereCircleProj x).val).2 ∈ Icc (1 : ℝ) 4 ↔ _
  exact and_congr
    (circSlack_mem_Icc_iffW false _ (circCoordL_pos false (sphereCircleProj x)) hx'.2.2.1)
    (circSlack_mem_Icc_iffW true _ (circCoordL_pos true (sphereCircleProj x)) hx'.2.2.2)

end TubePointW

variable (J : Junctions sphereW (Geometrization.GraphPresentation.BoundaryTori.empty sphereW) sphereZeroDomains sphereCuspCores
  sphereSlimPieces sphereEdgeBundle sphereCircleBundle)

theorem circTube_residual_descendedW {e : sphereEdgeBundle.EdgeEnd} {x : sphereCircleDomain}
    (hx : sphereCircleProj x ∈ circTubeBaseW e) :
    sphereSlimPieces.residualFn (J.horizontal e) x.val =
      circDescended e (edgeProj ⟨x.val, circTube_mem_edgeSourceW (circTube_targetW hx)⟩) := by
  rw [horizontal_eq_circEndLabel J e, residualFn_circDomain]
  exact circTube_descendedW hx

def sphereLabelledTubesW : LabelledCornerTubes J where
  base := circTubeBaseW
  rimBase_mem e := circTubeBase_subset_W e ((sphereLabelledTubes J).rimBase_mem e)
  chart := circTubeChartW
  chart_source := circTubeChartW_source
  chart_center e := by
    rw [rimBase_eq_circCorner J e]
    exact circTubeChartW_center e
  tube_source e := by
    rintro _ ⟨x, hx, rfl⟩
    exact circTube_mem_edgeSourceW (circTube_targetW (x := x) hx)
  tube_near e := by
    rintro _ ⟨x, -, rfl⟩
    rw [horizontal_eq_circEndLabel J e]
    exact circDomain_mem_residualNear _ x
  height_eq e x hx := by
    refine ⟨circTube_mem_edgeSourceW (circTube_targetW (x := x) hx), ?_⟩
    change (circTubeChartW e (sphereCircleProj x)).1 = edgeHeightR x.val - 1
    rw [circTubeChartW_eq, circTubeChart_apply, circTube_heightW (circTube_targetW (x := x) hx)]
    ring
  face_eq e x _ := by
    change (circTubeChartW e (sphereCircleProj x)).2 = _
    rw [circTubeChartW_eq]
    exact circTube_face J x
  descended := circDescended
  descended_smooth e := ⟨circDescendedBase e, mem_circDescendedBase e, circDescended_smooth e⟩
  descended_regular := circDescended_regular
  descended_eq e x hx := ⟨_, circTube_residual_descendedW J (x := x) hx⟩
  vertex_side {e} {x} _ := by
    change _ ↔ (circTubeChartW e (sphereCircleProj x)).2 ≤ 0
    rw [circTubeChartW_eq]
    exact circTube_vertex_side J (x := x)
  edge_side {_} {_} hx := circTube_edge_sideW hx
  region_side {_} {_} hx := circTube_region_sideW hx

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

end

end SphereCornersWide
