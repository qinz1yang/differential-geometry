module

public import DifferentialGeometry.Geometry.Boundary.Distance
public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovBoundaryBuffer
public import DifferentialGeometry.Geometry.Metric.CurveVariation.Distance
public import DifferentialGeometry.Geometry.Metric.Comparison.IsometricBalls
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Metric.ForwardTransfer
public import DifferentialGeometry.Topology.Manifold.ConnectedInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold Bundle
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Comparison.Distance

namespace DifferentialGeometry.Geometry.Boundary

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Interior

variable (W : CompactCarrier.{u})

@[reducible] def interiorCharted : ChartedSpace E3 (W.pieceInterior ⊤) :=
  Manifold.interiorChartedSpace W.model ∞

attribute [local instance] interiorCharted

theorem interiorManifold : IsManifold (𝓡 3) ∞ (W.pieceInterior ⊤) :=
  Manifold.interiorIsManifold W.model ∞

attribute [local instance] interiorManifold

theorem connectedSpace_pieceInterior_top [ConnectedSpace W.Carrier] :
    ConnectedSpace (W.pieceInterior ⊤) := by
  have : IsManifold W.model 1 W.Carrier := IsManifold.of_le (n := ∞) (by decide)
  have hpre := DifferentialGeometry.Topology.Manifold.isPreconnected_manifold_interior
    (I := W.model) (M := W.Carrier)
  have hne : (W.model.interior W.Carrier).Nonempty :=
    (DifferentialGeometry.Topology.Manifold.dense_manifold_interior (I := W.model)
      (M := W.Carrier)).nonempty
  have hconn : IsConnected ((W.pieceInterior ⊤ : TopologicalSpace.Opens W.Carrier) :
      Set W.Carrier) := by
    rw [DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top W]
    exact ⟨hne, hpre⟩
  exact isConnected_iff_connectedSpace.mp hconn

variable (g : SmoothRiemannianMetric W.model W.Carrier)

private theorem distanceToBoundary_pos_of_mem_interior_aux (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) {p : W.Carrier}
    (hp : p ∈ W.model.interior W.Carrier) : 0 < Collapse.distanceToBoundary W g p := by
  have : TopologicalSpace.MetrizableSpace W.Carrier := Manifold.metrizableSpace W.model W.Carrier
  have hzero : riemannianClosedBallOf g p 0 ⊆ W.model.interior W.Carrier := by
    intro x hx
    change riemannianEDistOf g p x ≤ ENNReal.ofReal 0 at hx
    rw [ENNReal.ofReal_zero] at hx
    let em : EMetricSpace W.Carrier := inducedEMetricSpace g
    have hd : edist p x = 0 := le_zero_iff.mp hx
    rwa [← eq_of_edist_eq_zero hd]
  simpa only [ENNReal.ofReal_zero] using
    (Comparison.Volume.BishopGromovBoundaryBuffer.ofReal_lt_distanceToBoundary_iff (W := W) (g := g) (r := 0)).mpr hzero

theorem exists_pos_ofReal_le_distanceToBoundary (x : W.pieceInterior ⊤) :
    ∃ s : ℝ, 0 < s ∧ ENNReal.ofReal s ≤ Collapse.distanceToBoundary W g x := by
  have hx : x.val ∈ W.model.interior W.Carrier := by
    rw [← DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top W]
    exact x.property
  obtain ⟨s, -, hs0, hs⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp (distanceToBoundary_pos_of_mem_interior_aux W g hx)
  exact ⟨s, ENNReal.ofReal_pos.mp hs0, hs.le⟩

section Inclusion

variable [Nonempty (W.pieceInterior ⊤)]

def interiorInclusion :
    PartialDiffeomorph (𝓡 3) W.model (W.pieceInterior ⊤) W.Carrier ∞ :=
  Collapse.partialDiffeomorphOfInjOn Subtype.val ⊤
    (Comparison.Volume.BishopGromovBoundaryBuffer.isLocalDiffeomorph_pieceInterior_val W ⊤).contMDiff.contMDiffOn
    (isLocalDiffeomorph_comp (Comparison.Volume.BishopGromovBoundaryBuffer.isLocalDiffeomorph_pieceInterior_val W ⊤)
      (isLocalDiffeomorph_subtype_val (I := 𝓡 3) ⊤))
    Subtype.val_injective.injOn

theorem interiorInclusion_apply (x : W.pieceInterior ⊤) :
    interiorInclusion W x = x.val := rfl

theorem interiorInclusion_source : (interiorInclusion W).source = univ := rfl

theorem mem_interiorInclusion_target {y : W.Carrier}
    (hy : y ∈ W.model.interior W.Carrier) : y ∈ (interiorInclusion W).target := by
  rw [← DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top W] at hy
  exact ⟨⟨y, hy⟩, trivial, rfl⟩

theorem interiorInclusion_symm_val (x : W.pieceInterior ⊤) :
    (interiorInclusion W).symm x.val = x :=
  (interiorInclusion W).left_inv' trivial

theorem val_interiorInclusion_symm {y : W.Carrier}
    (hy : y ∈ W.model.interior W.Carrier) :
    ((interiorInclusion W).symm y).val = y :=
  (interiorInclusion W).right_inv' (mem_interiorInclusion_target W hy)

theorem interiorInclusion_symm_isometric :
    ∀ x ∈ (interiorInclusion W).symm.source, ∀ v w : TangentSpace W.model x,
      g.inner x v w = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner ((interiorInclusion W).symm x)
        (mfderiv W.model (𝓡 3) (interiorInclusion W).symm x v)
        (mfderiv W.model (𝓡 3) (interiorInclusion W).symm x w) :=
  Comparison.Volume.BishopGromovBoundaryBuffer.isometricOn_symm g (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤) (interiorInclusion W)
    (fun z _ a b => Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric_inner W g ⊤ z a b)

theorem interiorInclusion_symm_isometric_of_eq
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 5 ≤ Collapse.distanceToBoundary W g x →
      ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    {x : W.Carrier} (hx : ENNReal.ofReal 5 < Collapse.distanceToBoundary W g x) (v w : TangentSpace W.model x) :
    ĝ.inner ((interiorInclusion W).symm x)
        (mfderiv W.model (𝓡 3) (interiorInclusion W).symm x v)
        (mfderiv W.model (𝓡 3) (interiorInclusion W).symm x w) = g.inner x v w := by
  have hint := DifferentialGeometry.Geometry.Boundary.mem_interior_of_distanceToBoundary_pos W g
    (lt_of_le_of_lt zero_le hx)
  have hsrc : x ∈ (interiorInclusion W).symm.source :=
    mem_interiorInclusion_target W hint
  have hd : ENNReal.ofReal 5 ≤ Collapse.distanceToBoundary W g ((interiorInclusion W).symm x) := by
    rw [val_interiorInclusion_symm W hint]
    exact hx.le
  rw [heq _ hd]
  exact (interiorInclusion_symm_isometric W g x hsrc v w).symm

theorem image_val_riemannianBallOf_completion
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 5 ≤ Collapse.distanceToBoundary W g x →
      ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (q : W.pieceInterior ⊤) {r : ℝ} (hr : 0 ≤ r)
    (hq : ENNReal.ofReal (r + 5) ≤ Collapse.distanceToBoundary W g q) :
    Subtype.val '' riemannianBallOf ĝ q r = riemannianBallOf g q.val r := by
  set Φ := (interiorInclusion W).symm with hΦ
  have h5 : ∀ x ∈ riemannianBallOf g q.val r, ENNReal.ofReal 5 < Collapse.distanceToBoundary W g x :=
    fun x hx => DifferentialGeometry.Geometry.Boundary.ofReal_add_lt_distanceToBoundary W g hr (by norm_num : (0 : ℝ) ≤ 5) hq hx
  have hint : ∀ x ∈ riemannianBallOf g q.val r, x ∈ W.model.interior W.Carrier :=
    fun x hx => DifferentialGeometry.Geometry.Boundary.mem_interior_of_distanceToBoundary_pos W g
      (lt_of_le_of_lt zero_le (h5 x hx))
  have hsource : riemannianBallOf g q.val r ⊆ Φ.source :=
    fun x hx => mem_interiorInclusion_target W (hint x hx)
  have himage := DifferentialGeometry.Geometry.image_riemannianBallOf_eq_of_isometricOn g ĝ Φ hsource
    (fun x hx v => interiorInclusion_symm_isometric_of_eq W g ĝ heq (h5 x hx) v v)
  rw [hΦ, interiorInclusion_symm_val W q] at himage
  rw [← himage, Set.image_image]
  refine (Set.image_congr fun y hy => ?_).trans (Set.image_id _)
  exact val_interiorInclusion_symm W (hint y hy)

theorem riemannianEDistOf_completion_eq
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 5 ≤ Collapse.distanceToBoundary W g x →
      ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (q : W.pieceInterior ⊤) {r : ℝ} (hr : 0 ≤ r)
    (hq : ENNReal.ofReal (r + 5) ≤ Collapse.distanceToBoundary W g q) {x y : W.pieceInterior ⊤}
    (hx : x ∈ riemannianBallOf ĝ q (r / 4)) (hy : y ∈ riemannianBallOf ĝ q (r / 4)) :
    riemannianEDistOf ĝ x y = riemannianEDistOf g x.val y.val := by
  set Φ := (interiorInclusion W).symm with hΦ
  have h5 : ∀ z ∈ riemannianBallOf g q.val r, ENNReal.ofReal 5 < Collapse.distanceToBoundary W g z :=
    fun z hz => DifferentialGeometry.Geometry.Boundary.ofReal_add_lt_distanceToBoundary W g hr (by norm_num : (0 : ℝ) ≤ 5) hq hz
  have hsource : riemannianBallOf g q.val r ⊆ Φ.source := fun z hz =>
    mem_interiorInclusion_target W (DifferentialGeometry.Geometry.Boundary.mem_interior_of_distanceToBoundary_pos W g
      (lt_of_le_of_lt zero_le (h5 z hz)))
  have hq4 : ENNReal.ofReal (r / 4 + 5) ≤ Collapse.distanceToBoundary W g q :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hq
  have hball := image_val_riemannianBallOf_completion W g ĝ heq q (by linarith) hq4
  have hx' : x.val ∈ riemannianBallOf g q.val (r / 4) := hball ▸ ⟨x, hx, rfl⟩
  have hy' : y.val ∈ riemannianBallOf g q.val (r / 4) := hball ▸ ⟨y, hy, rfl⟩
  have h := DifferentialGeometry.Geometry.riemannianEDistOf_map_eq_of_isometricOn g ĝ Φ hsource
    (fun z hz v => interiorInclusion_symm_isometric_of_eq W g ĝ heq (h5 z hz) v v) hx' hy'
  rwa [hΦ, interiorInclusion_symm_val W x, interiorInclusion_symm_val W y] at h

private theorem riemannianEDistOf_val_eq_of_mem_quarterBall
    (x : W.pieceInterior ⊤) {s : ℝ}
    (hsd : ENNReal.ofReal s ≤ Collapse.distanceToBoundary W g x) {y z : W.pieceInterior ⊤}
    (hy : y.val ∈ riemannianBallOf g x.val (s / 4))
    (hz : z.val ∈ riemannianBallOf g x.val (s / 4)) :
    riemannianEDistOf g y.val z.val = riemannianEDistOf (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤) y z := by
  set Φ := (interiorInclusion W).symm with hΦ
  have hsource : riemannianBallOf g x.val s ⊆ Φ.source := fun w hw =>
    mem_interiorInclusion_target W (Collapse.riemannianBallOf_subset_interior W g hsd hw)
  have h := DifferentialGeometry.Geometry.riemannianEDistOf_map_eq_of_isometricOn g (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤) Φ hsource
    (fun w hw v => (interiorInclusion_symm_isometric W g w (hsource hw) v v).symm)
    hy hz
  rw [hΦ, interiorInclusion_symm_val W y, interiorInclusion_symm_val W z] at h
  exact h.symm

omit [Nonempty (W.pieceInterior ⊤)] in
private theorem riemannianEDistOf_val_le_of_local
    [ConnectedSpace (W.pieceInterior ⊤)]
    (gI : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (hlocal : ∀ x : W.pieceInterior ⊤, ∃ U ∈ 𝓝 x, ∀ y z : W.pieceInterior ⊤,
      y ∈ U → z ∈ U → riemannianEDistOf g y.val z.val ≤ riemannianEDistOf gI y z)
    (a b : W.pieceInterior ⊤) :
    riemannianEDistOf g a.val b.val ≤ riemannianEDistOf gI a b := by
  have hloc : ∀ x : W.pieceInterior ⊤, ∃ U ∈ 𝓝 x, ∀ (a b : ℝ) (γ : ℝ → W.pieceInterior ⊤),
      a ≤ b → ContinuousOn γ (Icc a b) → MapsTo γ (Icc a b) U →
      riemannianCurveVariation gI γ a b ≠ ⊤ →
      riemannianCurveVariation g (Subtype.val ∘ γ) a b ≤
        (1 : ℝ≥0) * riemannianCurveVariation gI γ a b := by
    intro x
    obtain ⟨U, hU, hdist⟩ := hlocal x
    refine ⟨U, hU, fun a b γ _ _ hγ _ => ?_⟩
    rw [ENNReal.coe_one, one_mul]
    unfold riemannianCurveVariation
    refine iSup_mono fun p => Finset.sum_le_sum fun i _ => ?_
    exact hdist _ _ (hγ (p.2.2.2 (i + 1))) (hγ (p.2.2.2 i))
  have h := riemannianEDistOf_comp_le_of_local_riemannianCurveVariation
    gI g Subtype.val 1 hloc a b
  simpa only [ENNReal.coe_one, one_mul] using h

theorem riemannianEDistOf_val_le_pieceInterior [ConnectedSpace W.Carrier]
    (a b : W.pieceInterior ⊤) :
    riemannianEDistOf g a.val b.val ≤ riemannianEDistOf (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤) a b := by
  have := connectedSpace_pieceInterior_top W
  refine riemannianEDistOf_val_le_of_local W g (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤) ?_ a b
  intro x
  obtain ⟨s, hs, hsd⟩ := exists_pos_ofReal_le_distanceToBoundary W g x
  let U : Set (W.pieceInterior ⊤) := Subtype.val ⁻¹' riemannianBallOf g x.val (s / 4)
  have hU : IsOpen U :=
    (isOpen_lt (continuous_riemannianEDist g x.val) continuous_const).preimage
      continuous_subtype_val
  have hxU : x ∈ U := by
    change riemannianEDistOf g x.val x.val < ENNReal.ofReal (s / 4)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (div_pos hs (by norm_num))
  refine ⟨U, hU.mem_nhds hxU, fun y z hy hz => ?_⟩
  exact (riemannianEDistOf_val_eq_of_mem_quarterBall W g x hsd hy hz).le

theorem riemannianEDistOf_val_le_completion [ConnectedSpace W.Carrier]
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (hle : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
      (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v)
    (a b : W.pieceInterior ⊤) :
    riemannianEDistOf g a.val b.val ≤ riemannianEDistOf ĝ a b := by
  refine (riemannianEDistOf_val_le_pieceInterior W g a b).trans ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  set r : ℝ := (riemannianEDistOf ĝ a b).toReal + ε with hr
  have hb : b ∈ riemannianBallOf ĝ a r := by
    change riemannianEDistOf ĝ a b < ENNReal.ofReal r
    rw [hr, ← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by
        rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        exact lt_add_of_pos_right _ hε)
  have hsub := Metric.riemannianBallOf_subset_of_inner_le_mul ĝ (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤) a
    (r := r) (Q := 1) one_pos (fun q _ v => by rw [one_mul]; exact hle q v)
  have hlt : riemannianEDistOf (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤) a b < ENNReal.ofReal r := by
    have := hsub hb
    rwa [Real.sqrt_one, one_mul] at this
  refine hlt.le.trans (le_of_eq ?_)
  rw [hr, ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hfin.ne,
    ENNReal.ofReal_coe_nnreal]

end Inclusion

end Interior

end DifferentialGeometry.Geometry.Boundary

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted
  DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Boundary.connectedSpace_pieceInterior_top

theorem exists_complete_metric_eqOn_ge_of_isCompact
    (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier) {a : ℝ} (ha : 0 < a) :
    ∃ ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤), ∃ O : Set (W.pieceInterior ⊤),
      DifferentialGeometry.RiemannianMetricComplete ĝ ∧ IsOpen O ∧
      {x : W.pieceInterior ⊤ | ENNReal.ofReal a ≤ distanceToBoundary W g x} ⊆ O ∧
      (∀ x ∈ O, ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x) ∧
      ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
        (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v := by
  obtain ⟨ĝ, O, hcomplete, hO, hKO, heq, hle⟩ :=
    exists_riemannianMetricComplete_eqOn_of_isCompact (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤)
      (isCompact_le_distanceToBoundary W g ha)
  exact ⟨ĝ, O, hcomplete, hO, hKO, heq, hle⟩

private theorem completion_distance_clauses
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (hcomplete : DifferentialGeometry.RiemannianMetricComplete ĝ)
    (hle : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
      (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v) :
    have := connectedSpace_pieceInterior_top W
    letI := inducedMetricSpace ĝ
    CompleteSpace (W.pieceInterior ⊤) ∧
      (∀ a b : W.pieceInterior ⊤, riemannianEDistOf ĝ a b = ENNReal.ofReal (dist a b)) ∧
      ∀ a b : W.pieceInterior ⊤, riemannianEDistOf g a.val b.val ≤ ENNReal.ofReal (dist a b) := by
  have := connectedSpace_pieceInterior_top W
  let := inducedMetricSpace ĝ
  have hm := inducedMetricSpace_hmetric ĝ
  refine ⟨?_, hm, fun a b => ?_⟩
  · let : RiemannianBundle (fun x : W.pieceInterior ⊤ => TangentSpace (𝓡 3) x) :=
      ⟨ĝ.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E3 (fun x : W.pieceInterior ⊤ => TangentSpace (𝓡 3) x) :=
      ⟨ĝ.inner, ĝ.contMDiff.continuous, fun _ _ _ => rfl⟩
    exact hcomplete.complete
  · exact (riemannianEDistOf_val_le_completion W g ĝ hle a b).trans
      (le_of_eq (hm a b))

theorem exists_complete_metric_eqOn_ge_distanceToBoundary
    (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
    {a : ℝ} (ha : 0 < a) :
    ∃ ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤),
      DifferentialGeometry.RiemannianMetricComplete ĝ ∧
      (∀ x : W.pieceInterior ⊤, ENNReal.ofReal a ≤ distanceToBoundary W g x →
        ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x) ∧
      (∃ O : Set (W.pieceInterior ⊤), IsOpen O ∧
        {x : W.pieceInterior ⊤ | ENNReal.ofReal a ≤ distanceToBoundary W g x} ⊆ O ∧
        ∀ x ∈ O, ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x) ∧
      (∀ (x : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) x),
        (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ ĝ.inner x v v) ∧
      (∀ [ConnectedSpace W.Carrier],
        have := connectedSpace_pieceInterior_top W
        letI := inducedMetricSpace ĝ
        CompleteSpace (W.pieceInterior ⊤) ∧
          (∀ a b : W.pieceInterior ⊤, riemannianEDistOf ĝ a b = ENNReal.ofReal (dist a b)) ∧
          ∀ a b : W.pieceInterior ⊤, riemannianEDistOf g a.val b.val ≤ ENNReal.ofReal (dist a b)) := by
  obtain ⟨ĝ, O, hcomplete, hO, hKO, heq, hle⟩ :=
    exists_complete_metric_eqOn_ge_of_isCompact W g ha
  refine ⟨ĝ, hcomplete, fun x hx => heq x (hKO hx), ⟨O, hO, hKO, heq⟩, hle, ?_⟩
  intro hconn
  exact @completion_distance_clauses W hconn g ĝ hcomplete hle

theorem nonempty_interiorOrientation (W : CompactCarrier.{u}) :
    letI := interiorCharted W
    haveI := interiorManifold W
    Nonempty (ManifoldOrientation (𝓡 3) (W.pieceInterior ⊤) 3) := by
  let _ := interiorCharted W
  have _ := interiorManifold W
  let o₀ : ManifoldOrientation W.model (W.pieceInterior ⊤) 3 :=
    W.orientation.restrictOpen (W.pieceInterior ⊤)
  have hdim : Module.finrank ℝ E3 = 3 := by simp
  let o₁ : ManifoldOrientation W.model (W.pieceInterior ⊤) (Module.finrank ℝ E3) :=
    DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.reindexManifoldOrientation W.model (finCongr hdim.symm) o₀
  let so := DifferentialGeometry.Topology.Manifold.smoothOrientationOfManifoldOrientation
    W.model o₁
  let F := (DifferentialGeometry.Manifold.interiorAtlasDiffeomorph W.model ∞
    (M := W.pieceInterior ⊤)).symm
  let so' := DifferentialGeometry.Topology.Manifold.pullbackSmoothOrientation (𝓡 3) W.model F
    F.contMDiff (fun x => by
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe F (by simp)]
      exact (F.mfderivToContinuousLinearEquiv (by simp) x).bijective) so
  obtain ⟨O, -⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation
      (𝓡 3) so'
  exact ⟨DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.reindexManifoldOrientation (𝓡 3) (finCongr hdim) O⟩

end DifferentialGeometry.Geometry.Boundary
