module

public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepCarrier
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarLevelTorus
public import DifferentialGeometry.Topology.Manifold.CollarStretch

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Topology.Manifold in
def reflect (b : ℝ) (q : Torus × EuclideanHalfSpace 1) : CuspHalfSpace :=
  (q.1, halfSpaceOneLift (max (b - q.2.val 0) (b - 1)))

open DifferentialGeometry.Topology.Manifold in
theorem reflect_height (b : ℝ) (hb : 2 ≤ b) (q : Torus × EuclideanHalfSpace 1) :
    (reflect b q).2.val 0 = max (b - q.2.val 0) (b - 1) := by
  change max (max (b - q.2.val 0) (b - 1)) 0 = _
  exact max_eq_left (le_max_of_le_right (by linarith))

variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)

theorem mem_deepSet_cuspMap {b : ℝ} (hb : 1 ≤ b) (i : Fin T.count) {q : CuspHalfSpace}
    (h0 : 0 < q.2.val 0) (h1 : q.2.val 0 ≤ b) : T.cuspMap i q ∈ deepSet T b := by
  change deepHeight T b _ ≤ 0
  rw [deepHeight_le_zero_iff T hb]
  intro j q' hq' hqq
  by_cases hij : j = i
  · subst hij
    have := (T.cuspEmbedding j).isEmbedding.injective hqq
    subst this
    exact h1
  · exfalso
    exact Set.disjoint_left.mp (T.cusp_disjoint hij) ⟨q', hqq⟩ ⟨q, rfl⟩

theorem cuspHeight_le_of_mem_deepSet {b : ℝ} (hb : 1 ≤ b) (i : Fin T.count)
    {p : H.Carrier} (hp : p ∈ deepSet T b) (hW : p ∈ cuspW T i) :
    cuspHeight T i p ≤ b := by
  obtain ⟨q, hq, rfl⟩ := hW
  rw [cuspHeight_apply T i hq]
  exact (deepHeight_le_zero_iff T hb _).mp hp i q hq rfl

open DifferentialGeometry.Topology.Manifold in
theorem contMDiffOn_reflect {b : ℝ} (hb : 2 ≤ b) :
    ContMDiffOn halfCollarModel halfCollarModel ∞ (reflect b)
      {q : Torus × EuclideanHalfSpace 1 | q.2.val 0 < 1} := by
  have hF : ContMDiff halfCollarModel 𝓘(ℝ, ℝ) ∞
      (fun q : Torus × EuclideanHalfSpace 1 => b - q.2.val 0) :=
    contMDiff_const.sub (contMDiff_halfSpaceOneCoordinate.comp contMDiff_snd)
  have hg : ContMDiffOn halfCollarModel halfCollarModel ∞
      (fun q : Torus × EuclideanHalfSpace 1 => (q.1, halfSpaceOneLift (b - q.2.val 0)))
      {q : Torus × EuclideanHalfSpace 1 | q.2.val 0 < 1} := by
    refine contMDiff_fst.contMDiffOn.prodMk (contMDiffOn_halfSpaceOneLift.comp hF.contMDiffOn ?_)
    intro q hq
    have h0 : (0 : ℝ) ≤ q.2.val 0 := q.2.2
    have hq' : q.2.val 0 < 1 := hq
    change (0 : ℝ) ≤ b - q.2.val 0
    linarith
  refine hg.congr ?_
  intro q hq
  have hq' : q.2.val 0 < 1 := hq
  change (q.1, halfSpaceOneLift (max (b - q.2.val 0) (b - 1))) = _
  rw [max_eq_left (by linarith)]

section Collar

variable (hclosed : ∀ i, IsClosed (range (T.cuspMap i))) {b : ℝ} (hb : 2 ≤ b)

def collarPoint (i : Fin T.count) (q : Torus × EuclideanHalfSpace 1) : deepSet T b :=
  ⟨T.cuspMap i (reflect b q), by
    apply mem_deepSet_cuspMap T (by linarith) i
    · rw [reflect_height b hb]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · rw [reflect_height b hb]
      refine max_le ?_ (by linarith)
      have : (0 : ℝ) ≤ q.2.val 0 := q.2.2
      linarith⟩

def collarInv (i : Fin T.count) (p : deepSet T b) : Torus × EuclideanHalfSpace 1 :=
  (((cuspChartOfTruncation T i).symm p.val).1,
    DifferentialGeometry.Topology.Manifold.halfSpaceOneLift (b - cuspHeight T i p.val))

def collarTarget (i : Fin T.count) : Set (deepSet T b) :=
  {p | p.val ∈ cuspW T i ∧ b - 1 < cuspHeight T i p.val}

include hb in
theorem collarPoint_mem_target (i : Fin T.count) {q : Torus × EuclideanHalfSpace 1}
    (hq : q.2.val 0 < 1) : collarPoint T hb i q ∈ collarTarget T i := by
  have h0 : (0 : ℝ) ≤ q.2.val 0 := q.2.2
  have hh : 0 < (reflect b q).2.val 0 := by
    rw [reflect_height b hb]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨mem_cuspW_cuspMap T i hh, ?_⟩
  change b - 1 < cuspHeight T i (T.cuspMap i (reflect b q))
  rw [cuspHeight_apply T i hh, reflect_height b hb, max_eq_left (by linarith)]
  linarith

include hb in
theorem collarInv_apply (i : Fin T.count) {p : deepSet T b}
    (hp : p ∈ collarTarget T i) :
    (collarInv T i p).2.val 0 = b - cuspHeight T i p.val := by
  have hle := cuspHeight_le_of_mem_deepSet T (by linarith) i p.2 hp.1
  exact DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg (by linarith)

include hb in
theorem collarInv_mem_source (i : Fin T.count) {p : deepSet T b}
    (hp : p ∈ collarTarget T i) : (collarInv T i p).2.val 0 < 1 := by
  rw [collarInv_apply T hb i hp]
  linarith [hp.2]

include hb in
theorem collarInv_collarPoint (i : Fin T.count) {q : Torus × EuclideanHalfSpace 1}
    (hq : q.2.val 0 < 1) : collarInv T i (collarPoint T hb i q) = q := by
  have h0 : (0 : ℝ) ≤ q.2.val 0 := q.2.2
  have hh : 0 < (reflect b q).2.val 0 := by
    rw [reflect_height b hb]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hs : reflect b q ∈ (cuspChartOfTruncation T i).source := by
    rw [cuspChart_source]; exact hh
  have hinv : (cuspChartOfTruncation T i).symm (T.cuspMap i (reflect b q)) = reflect b q := by
    have := (cuspChartOfTruncation T i).left_inv hs
    rwa [cuspChart_apply] at this
  have hheight : cuspHeight T i (T.cuspMap i (reflect b q)) = b - q.2.val 0 := by
    rw [cuspHeight_apply T i hh, reflect_height b hb, max_eq_left (by linarith)]
  apply Prod.ext
  · change ((cuspChartOfTruncation T i).symm (T.cuspMap i (reflect b q))).1 = q.1
    rw [hinv]; rfl
  · change DifferentialGeometry.Topology.Manifold.halfSpaceOneLift
      (b - cuspHeight T i (T.cuspMap i (reflect b q))) = q.2
    rw [hheight, sub_sub_cancel]
    exact DifferentialGeometry.Topology.Manifold.halfSpaceOneLift_val_zero_self q.2

include hb in
theorem collarPoint_collarInv (i : Fin T.count) {p : deepSet T b}
    (hp : p ∈ collarTarget T i) : collarPoint T hb i (collarInv T i p) = p := by
  have hpt : p.val ∈ (cuspChartOfTruncation T i).target := by
    rw [cuspChart_target]; exact hp.1
  have hle := cuspHeight_le_of_mem_deepSet T (by linarith) i p.2 hp.1
  apply Subtype.ext
  change T.cuspMap i (reflect b (collarInv T i p)) = p.val
  have hdr := (cuspChartOfTruncation T i).right_inv hpt
  rw [← cuspChart_apply] at *
  conv_rhs => rw [← hdr]
  congr 1
  apply Prod.ext
  · rfl
  · change DifferentialGeometry.Topology.Manifold.halfSpaceOneLift
        (max (b - (collarInv T i p).2.val 0) (b - 1)) = ((cuspChartOfTruncation T i).symm p.val).2
    rw [collarInv_apply T hb i hp, sub_sub_cancel, max_eq_left (le_of_lt hp.2)]
    exact DifferentialGeometry.Topology.Manifold.halfSpaceOneLift_val_zero_self _

include hclosed hb in
theorem contMDiffOn_collarPoint (i : Fin T.count) :
    let _ := (deepAtlas T hclosed hb).toChartedSpace
    ContMDiffOn halfCollarModel (𝓡∂ 3) ∞ (collarPoint T hb i)
      {q : Torus × EuclideanHalfSpace 1 | q.2.val 0 < 1} := by
  let C := deepAtlas T hclosed hb
  intro _
  refine (C.contMDiffOn_iff_subtype_val _ _).mpr ?_
  exact (T.cuspEmbedding i).contMDiff.comp_contMDiffOn (contMDiffOn_reflect hb)

include hclosed hb in
theorem contMDiffOn_collarInv (i : Fin T.count) :
    let _ := (deepAtlas T hclosed hb).toChartedSpace
    ContMDiffOn (𝓡∂ 3) halfCollarModel ∞ (collarInv (b := b) T i)
      (collarTarget (b := b) T i) := by
  let C := deepAtlas T hclosed hb
  intro _
  have hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : deepSet T b → H.Carrier) :=
    C.contMDiff_subtype_val
  have hmaps : MapsTo (Subtype.val : deepSet T b → H.Carrier) (collarTarget T i)
      (cuspChartOfTruncation T i).target := by
    intro p hp
    rw [cuspChart_target]; exact hp.1
  have h1 : ContMDiffOn (𝓡∂ 3) torusModel ∞
      (fun p : deepSet T b => ((cuspChartOfTruncation T i).symm p.val).1) (collarTarget T i) := by
    have hs : ContMDiffOn (𝓡 3) halfCollarModel ∞ (cuspChartOfTruncation T i).symm
        (cuspChartOfTruncation T i).target := (cuspChartOfTruncation T i).symm.contMDiffOn
    exact contMDiff_fst.comp_contMDiffOn (hs.comp hval.contMDiffOn hmaps)
  have h2 : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun p : deepSet T b => b - cuspHeight T i p.val) (collarTarget T i) := by
    have hh : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (cuspHeight T i) (cuspW T i) :=
      contMDiffOn_cuspHeight T i
    have := hh.comp hval.contMDiffOn (fun (p : deepSet T b)
      (hp : p ∈ collarTarget (b := b) T i) => (hp.1 : p.val ∈ cuspW T i))
    exact contMDiffOn_const.sub this
  refine h1.prodMk ?_
  refine DifferentialGeometry.Topology.Manifold.contMDiffOn_halfSpaceOneLift.comp h2 ?_
  intro p hp
  have hle := cuspHeight_le_of_mem_deepSet T (by linarith) i p.2 hp.1
  change (0 : ℝ) ≤ b - cuspHeight T i p.val
  linarith

omit hclosed hb in
theorem isOpen_collarTarget (i : Fin T.count) : IsOpen (collarTarget (b := b) T i) := by
  have h1 : IsOpen (cuspW T i ∩ cuspHeight T i ⁻¹' Ioi (b - 1)) :=
    (contMDiffOn_cuspHeight T i).continuousOn.isOpen_inter_preimage
      (isOpen_cuspW T i) isOpen_Ioi
  exact h1.preimage continuous_subtype_val

def deepCollar (i : Fin T.count) :
    PartialDiffeomorph halfCollarModel (deepCarrier T hclosed hb).model
      (Torus × EuclideanHalfSpace 1) (deepCarrier T hclosed hb).Carrier ∞ where
  toFun := collarPoint T hb i
  invFun := collarInv T i
  source := halfCollarSource
  target := collarTarget T i
  map_source' := fun q hq => collarPoint_mem_target T hb i (hq : q.2.val 0 < 1)
  map_target' := fun _ hp => collarInv_mem_source T hb i hp
  left_inv' := fun _ hq => collarInv_collarPoint T hb i hq
  right_inv' := fun _ hp => collarPoint_collarInv T hb i hp
  open_source := isOpen_lt
    ((EuclideanSpace.proj 0).continuous.comp (continuous_subtype_val.comp continuous_snd))
    continuous_const
  open_target := isOpen_collarTarget T i
  contMDiffOn_toFun := contMDiffOn_collarPoint T hclosed hb i
  contMDiffOn_invFun := contMDiffOn_collarInv T hclosed hb i

include hclosed hb in
theorem collar_zero_isBoundaryPoint (i : Fin T.count) (t : Torus) :
    (deepCarrier T hclosed hb).model.IsBoundaryPoint
      (deepCollar T hclosed hb i (t, halfZero)) := by
  have hb1 : (1 : ℝ) ≤ b := by linarith
  refine (SmoothBoundaryAtlas.regularSublevel_isBoundaryPoint_iff (𝓡 3) (n := 2)
    finrank_euclideanSpace_fin (contMDiff_deepHeight T hclosed b) 0
    (deepHeight_regular T hclosed hb) (collarPoint T hb i (t, halfZero))).mpr ?_
  have hq : 0 < (reflect b (t, halfZero)).2.val 0 := by
    rw [reflect_height b hb]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  change deepHeight T b (T.cuspMap i (reflect b (t, halfZero))) = 0
  rw [deepHeight_cuspMap T b i hq, reflect_height b hb]
  have : max (b - (halfZero.val 0)) (b - 1) = b := by
    have h0 : halfZero.val 0 = 0 := rfl
    rw [h0, sub_zero]
    exact max_eq_left (by linarith)
  rw [this, lam_eq hb1]
  ring

def deepBoundary : Geometrization.GraphPresentation.BoundaryTori (deepCarrier T hclosed hb) T.count where
  collar := deepCollar T hclosed hb
  source_eq := fun _ => rfl
  boundary_zero := collar_zero_isBoundaryPoint T hclosed hb
  disjoint := by
    intro i j hij
    refine Set.disjoint_left.mpr fun p hpi hpj => ?_
    obtain ⟨q, -, hq⟩ := hpi.1
    obtain ⟨q', -, hq'⟩ := hpj.1
    exact Set.disjoint_left.mp (T.cusp_disjoint hij) ⟨q, hq⟩ ⟨q', hq'⟩

end Collar

end DifferentialGeometry.Geometry.Hyperbolic
