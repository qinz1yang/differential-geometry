module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BufferedRestart
public import DifferentialGeometry.Analysis.Calculus.ExponentialSmallness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutPresentationMain
public import DifferentialGeometry.Geometry.Metric.Pullback.CutPiece
public import DifferentialGeometry.Geometry.Collapse.ThinBoundary
public import DifferentialGeometry.Topology.Manifold.EmbeddingLift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThinBoundaryMetricTransfer
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Decomposition
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarLevelTorus
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.DecompositionFacts
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThinBoundaryRightLift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThinBoundaryErrDiam
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThinBoundaryOut
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutReal

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem mem_boundary_piece {C : CompactCarrier.{u}} {D : C.Components} {j : Fin D.count}
    {x : (componentCarrier C D j).Carrier} :
    x ∈ (componentCarrier C D j).model.boundary (componentCarrier C D j).Carrier ↔
      x.val ∈ C.model.boundary C.Carrier := by
  have h := C.model.boundary_open (u := D.piece j)
  exact (Set.ext_iff.mp h x)

section Cut

variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)

theorem mem_cutBlock_boundary_iff {F : CollaredTorusFamily M.Carrier}
    {j : Fin (cutPresentation M F).toTorusDecomposition.components.count}
    (hnoleft : ∀ x : ((cutPresentation M F).toTorusDecomposition.component j).Carrier,
      ∀ (i : Fin F.count) (t : Torus), x.val.1 ≠ F.collar i (t, -1 / 2))
    {x : ((cutPresentation M F).toTorusDecomposition.component j).Carrier} :
    x ∈ ((cutPresentation M F).toTorusDecomposition.component j).model.boundary
        ((cutPresentation M F).toTorusDecomposition.component j).Carrier ↔
      ∃ (i : Fin F.count) (t : Torus), x.val.1 = F.collar i (t, 1 / 2) := by
  refine mem_boundary_piece.trans ((cutIncl_boundary_iff_exists_collar_eq F x.val).trans ?_)
  constructor
  · rintro ⟨i, ⟨t, ht⟩ | ⟨t, ht⟩⟩
    · exact ⟨i, t, ht⟩
    · exact absurd ht (hnoleft x i t)
  · rintro ⟨i, t, ht⟩
    exact ⟨i, Or.inl ⟨t, ht⟩⟩

theorem right_torus_injective {i k : Fin F.count} {t t' : Torus}
    (h : F.collar i (t, 1 / 2) = F.collar k (t', 1 / 2)) : i = k := by
  by_contra hik
  have hs : ((t, (1 / 2 : ℝ)) : Torus × ℝ) ∈ (F.collar i).source := by
    rw [F.source_eq]; simp [signedCollarSource]; norm_num
  have hs' : ((t', (1 / 2 : ℝ)) : Torus × ℝ) ∈ (F.collar k).source := by
    rw [F.source_eq]; simp [signedCollarSource]; norm_num
  exact Set.disjoint_left.mp (F.disjoint hik) ((F.collar i).map_source hs)
    (h ▸ (F.collar k).map_source hs')

end Cut

end DifferentialGeometry.RicciFlow.LongTime

end
end

section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Lift

variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)
  (j : Fin (cutPresentation M F).toTorusDecomposition.components.count)

theorem exists_blockLift (i : Fin F.count) (φ : CuspHalfSpace → M.Carrier)
    (hcol : ∀ p : CuspHalfSpace, p.2.val 0 < 1 → φ p = F.collar i (p.1, p.2.val 0))
    (hout : ∀ p ∈ cuspDomain, 1 ≤ p.2.val 0 →
      ∀ k, φ p ∉ F.collar k '' (univ ×ˢ Icc (-7 / 8 : ℝ) (7 / 8)))
    (hsm : ContMDiffOn halfCollarModel (𝓡 3) ∞ φ cuspDomain)
    (hφe : _root_.Topology.IsEmbedding (fun p : cuspDomain => φ p))
    (hφi : ∀ p ∈ cuspDomain, Function.Injective (mfderiv halfCollarModel (𝓡 3) φ p))
    (hown : ∃ t, (sideTorus F i one_eq_one_or_eq_neg_one t :
        (cutPresentation M F).toTorusDecomposition.carrier.Carrier) ∈
      ((cutPresentation M F).toTorusDecomposition.components.piece j :
        Set (cutPresentation M F).toTorusDecomposition.carrier.Carrier)) :
    ∃ L' : CuspHalfSpace → ((cutPresentation M F).toTorusDecomposition.component j).Carrier,
      ContMDiffOn halfCollarModel
        ((cutPresentation M F).toTorusDecomposition.component j).model ∞ L' cuspDomain ∧
      (∀ p ∈ cuspDomain, cutPieceMap (cutPresentation M F).toTorusDecomposition j (L' p) = φ p) ∧
      (∀ t, (L' (t, halfZero)).val = sideTorus F i one_eq_one_or_eq_neg_one t) ∧
      _root_.Topology.IsEmbedding (fun p : cuspDomain => L' p) ∧
      (∀ p ∈ cuspDomain, Function.Injective (mfderiv halfCollarModel
        ((cutPresentation M F).toTorusDecomposition.component j).model L' p)) := by
  obtain ⟨L, hL, hb, hside, -⟩ := exists_rightLift F i φ hcol hout hsm
  obtain ⟨t₀, ht₀⟩ := hown
  have hzd (t : Torus) : ((t, halfZero) : CuspHalfSpace) ∈ cuspDomain := by
    change (0 : ℝ) < 100; norm_num
  have hq₀ := hzd t₀
  obtain ⟨L', hL'v, hL'⟩ := exists_pieceLift
    (cutPresentation M F).toTorusDecomposition.components j L hL _ hq₀
    (by rw [hside]; exact ht₀)
  have hb' : ∀ p ∈ cuspDomain,
      cutPieceMap (cutPresentation M F).toTorusDecomposition j (L' p) = φ p := fun p hp => by
    rw [← hb p hp, ← hL'v p hp]; rfl
  refine ⟨L', hL', hb', fun t => ?_, ?_, ?_⟩
  · exact (hL'v _ (hzd t)).trans (hside t)
  · exact Manifold.isEmbedding_lift (W₀ := NoCuts.carrier M)
      (cutPieceMap (cutPresentation M F).toTorusDecomposition j) L' φ
      (contMDiff_cutPieceMap _ j) hL' hb' hφe
  · exact Manifold.immersion_lift (W₀ := NoCuts.carrier M)
      (cutPieceMap (cutPresentation M F).toTorusDecomposition j) L' φ
      (contMDiff_cutPieceMap _ j) hL' hb' hφi

end Lift

section Generic

theorem ncb_of_lifts {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
    {K : ℕ} {δ : ℝ} (D₀ : ℝ) (hD₀ : 0 ≤ D₀) {ι : Type} [Finite ι] [Nonempty ι]
    (H : ι → HyperbolicCusp) (L' : ι → CuspHalfSpace → W.Carrier)
    (hsm : ∀ i, ContMDiffOn halfCollarModel W.model ∞ (L' i) cuspDomain)
    (hemb : ∀ i, _root_.Topology.IsEmbedding (fun p : cuspDomain => L' i p))
    (himm : ∀ i, ∀ p ∈ cuspDomain, Function.Injective (mfderiv halfCollarModel W.model (L' i) p))
    (herr : ∀ i, cuspMetricErrorBound g K δ (H i) (L' i))
    (hdiam : ∀ i (x y : Torus), riemannianEDistOf (H i).torusMetric x y ≤ ENNReal.ofReal D₀)
    (hbd : ∀ i t, L' i (t, halfZero) ∈ W.model.boundary W.Carrier)
    (hdisj : ∀ i k, i ≠ k → ∀ t t', L' i (t, halfZero) ≠ L' k (t', halfZero))
    (hcover : ∀ x ∈ W.model.boundary W.Carrier, ∃ i t, x = L' i (t, halfZero)) :
    Nonempty (NearlyCuspidalBoundary W g K (max δ (Real.sqrt (1 + δ) * D₀))) := by
  classical
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine ⟨DifferentialGeometry.Geometry.Collapse.NearlyCuspidalBoundary.ofCollars (Fintype.card ι) Fintype.card_pos
    (fun k => range (fun t : Torus => L' (e.symm k) (t, halfZero)))
    (fun k => DifferentialGeometry.Geometry.Collapse.CuspEmbedding.ofSlice (H (e.symm k)) (L' (e.symm k))
      ((hsm _).of_le (by exact_mod_cast le_top)) (hemb _) (himm _) rfl
      (by rintro _ ⟨t, rfl⟩; exact hbd _ t) (herr _))
    (fun a b hab => Set.disjoint_left.mpr (by
      rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
      exact hdisj _ _ (fun h => hab (e.symm.injective h)) t t' ht'.symm))
    ?_ D₀ hD₀ (fun k x y => hdiam _ x y)⟩
  refine Set.Subset.antisymm (Set.iUnion_subset fun k => ?_) fun x hx => ?_
  · rintro _ ⟨t, rfl⟩; exact hbd _ t
  · obtain ⟨i, t, rfl⟩ := hcover x hx
    exact mem_iUnion.mpr ⟨e i, t, by simp⟩

end Generic

section Main

variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)
  (j : Fin (cutPresentation M F).toTorusDecomposition.components.count)

abbrev ownedIdx : Type :=
  {i : Fin F.count // ∃ t, (sideTorus F i one_eq_one_or_eq_neg_one t :
        (cutPresentation M F).toTorusDecomposition.carrier.Carrier) ∈
      ((cutPresentation M F).toTorusDecomposition.components.piece j :
        Set (cutPresentation M F).toTorusDecomposition.carrier.Carrier)}

theorem nearlyCuspidal_of_collars
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) (K : ℕ) (δ D₀ : ℝ) (hD₀ : 0 ≤ D₀)
    (hnoleft : ∀ x : ((cutPresentation M F).toTorusDecomposition.component j).Carrier,
      ∀ (i : Fin F.count) (t : Torus), x.val.1 ≠ F.collar i (t, -1 / 2))
    (hne : ((cutPresentation M F).toTorusDecomposition.component j).model.boundary
        ((cutPresentation M F).toTorusDecomposition.component j).Carrier ≠ ∅)
    (H : Fin F.count → HyperbolicCusp) (φ : Fin F.count → CuspHalfSpace → M.Carrier)
    (hcol : ∀ i (p : CuspHalfSpace), p.2.val 0 < 1 → φ i p = F.collar i (p.1, p.2.val 0))
    (hout : ∀ i, ∀ p ∈ cuspDomain, 1 ≤ p.2.val 0 →
      ∀ k, φ i p ∉ F.collar k '' (univ ×ˢ Icc (-7 / 8 : ℝ) (7 / 8)))
    (hsm : ∀ i, ContMDiffOn halfCollarModel (𝓡 3) ∞ (φ i) cuspDomain)
    (hemb : ∀ i, _root_.Topology.IsEmbedding (fun p : cuspDomain => φ i p))
    (himm : ∀ i, ∀ p ∈ cuspDomain, Function.Injective (mfderiv halfCollarModel (𝓡 3) (φ i) p))
    (herr : ∀ i, cuspMetricErrorBound (W := NoCuts.carrier M) g K δ (H i) (φ i))
    (hdiam : ∀ i (x y : Torus), riemannianEDistOf (H i).torusMetric x y ≤ ENNReal.ofReal D₀) :
    Nonempty (NearlyCuspidalBoundary ((cutPresentation M F).toTorusDecomposition.component j)
      (Geometry.Metric.Pullback.cutMetric g (cutPresentation M F).toTorusDecomposition j) K
      (max δ (Real.sqrt (1 + δ) * D₀))) := by
  classical
  have hlift : ∀ i : ownedIdx F j, ∃ L' : CuspHalfSpace →
      ((cutPresentation M F).toTorusDecomposition.component j).Carrier,
      ContMDiffOn halfCollarModel
        ((cutPresentation M F).toTorusDecomposition.component j).model ∞ L' cuspDomain ∧
      (∀ p ∈ cuspDomain, cutPieceMap (cutPresentation M F).toTorusDecomposition j (L' p) =
        φ i.1 p) ∧
      (∀ t, (L' (t, halfZero)).val = sideTorus F i.1 one_eq_one_or_eq_neg_one t) ∧
      _root_.Topology.IsEmbedding (fun p : cuspDomain => L' p) ∧
      (∀ p ∈ cuspDomain, Function.Injective (mfderiv halfCollarModel
        ((cutPresentation M F).toTorusDecomposition.component j).model L' p)) :=
    fun i => exists_blockLift F j i.1 (φ i.1) (hcol i.1) (hout i.1) (hsm i.1) (hemb i.1)
      (himm i.1) i.2
  choose L' hsm' hb' hside hemb' himm' using hlift
  have hbdy := fun x => mem_cutBlock_boundary_iff (F := F) (j := j) (x := x) hnoleft
  have hbd : ∀ (i : ownedIdx F j) (t : Torus), L' i (t, halfZero) ∈
      ((cutPresentation M F).toTorusDecomposition.component j).model.boundary
        ((cutPresentation M F).toTorusDecomposition.component j).Carrier := fun i t =>
    (hbdy _).mpr ⟨i.1, t, by rw [hside i t]; exact DifferentialGeometry.RicciFlow.LongTime.sideTorus_val_right F i.1 t⟩
  have hcover : ∀ x ∈ ((cutPresentation M F).toTorusDecomposition.component j).model.boundary
      ((cutPresentation M F).toTorusDecomposition.component j).Carrier,
      ∃ (i : ownedIdx F j) (t : Torus), x = L' i (t, halfZero) := by
    intro x hx
    obtain ⟨i, t, hxt⟩ := (hbdy x).mp hx
    have hxv : x.val = sideTorus F i one_eq_one_or_eq_neg_one t :=
      Subtype.ext (hxt.trans (DifferentialGeometry.RicciFlow.LongTime.sideTorus_val_right F i t).symm)
    have hmem : ∃ t', (sideTorus F i one_eq_one_or_eq_neg_one t' :
        (cutPresentation M F).toTorusDecomposition.carrier.Carrier) ∈
      ((cutPresentation M F).toTorusDecomposition.components.piece j :
        Set (cutPresentation M F).toTorusDecomposition.carrier.Carrier) :=
      ⟨t, hxv ▸ x.2⟩
    exact ⟨⟨i, hmem⟩, t, Subtype.ext ((hxv.trans (hside ⟨i, hmem⟩ t).symm))⟩
  have hI : Nonempty (ownedIdx F j) := by
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨i, -⟩ := hcover x hx
    exact ⟨i⟩
  exact ncb_of_lifts D₀ hD₀ (fun i : ownedIdx F j => H i.1) L' hsm' hemb' himm'
    (fun i => cuspMetricErrorBound_transfer (W₀ := NoCuts.carrier M) g
      (cutPieceMap (cutPresentation M F).toTorusDecomposition j) (contMDiff_cutPieceMap _ j)
      (Geometry.Metric.Pullback.cutMetric g (cutPresentation M F).toTorusDecomposition j)
      (Geometry.Metric.Pullback.isInducedCutMetric_cutMetric g _ j) K δ (H i.1) (L' i) (φ i.1) (hsm' i) (hb' i)
      (herr i.1))
    (fun i => hdiam i.1) hbd
    (fun a b hab t t' h => by
      have h1 := congrArg Subtype.val h
      rw [hside a t, hside b t'] at h1
      have h2 := congrArg Subtype.val h1
      rw [DifferentialGeometry.RicciFlow.LongTime.sideTorus_val_right, DifferentialGeometry.RicciFlow.LongTime.sideTorus_val_right] at h2
      exact hab (Subtype.ext (right_torus_injective F h2)))
    hcover

end Main

end DifferentialGeometry.RicciFlow.LongTime

end
end

section

set_option autoImplicit false

noncomputable section

open Set Function Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
  DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff ENNReal

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem ncb_stage {K : ℕ} (B : BufferedPersistentCores F K) {t : ℝ} (ht : B.start ≤ t)
    (D : TruncatedCutData B.toCores t)
    (hball : ∀ i (q : Fin (D.base i).count) (p : CuspHalfSpace), p.2.val 0 ≤ D.level + 200 →
      (D.base i).cuspMap q p ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
        (2 * (B.accuracy t)⁻¹))
    (hdom : ∀ i, range (D.truncation i).inclusion ⊆
      (B.toCores.domain i t : Set (B.toCores.model i).Carrier))
    {Dm : ℝ} (hDm : 0 ≤ Dm)
    (hdiam : ∀ (c : Fin B.toCores.count) (q : Fin (D.base c).count) (x y : Torus),
      riemannianEDistOf ((D.truncation c).cusp q).torusMetric x y ≤
        ENNReal.ofReal (Real.exp (-D.level / 2) * Dm))
    (C : ConnectedComponents (postStage F.observation t).toClosedOrientedManifold.Carrier)
    (j : Fin (sliceDec D ht C).components.count)
    (hj : ∀ c : Fin B.toCores.count, coreComp D ht c = C →
      blockImage D ht C j ≠ corePhi D ht c '' ((D.truncation c).core.interior : Set _))
    (hne : ((sliceDec D ht C).component j).model.boundary
      ((sliceDec D ht C).component j).Carrier ≠ ∅) :
    Nonempty (NearlyCuspidalBoundary ((sliceDec D ht C).component j)
      (Geometry.Metric.Pullback.cutMetric
        ((scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) (postMetric F.observation t)).restrictOpen
          ((postStage F.observation t).toClosedOrientedManifold.componentOpen C))
        (sliceDec D ht C) j)
      K (max (B.accuracy t) (Real.sqrt (1 + B.accuracy t) * (Real.exp (-D.level / 2) * Dm)))) := by
  classical
  choose φ hφ hsm using fun x : CIdx D ht C => exists_phi D ht C x
  exact nearlyCuspidal_of_collars (componentFamily D ht C) j
    ((scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) (postMetric F.observation t)).restrictOpen
      ((postStage F.observation t).toClosedOrientedManifold.componentOpen C))
    K (B.accuracy t) (Real.exp (-D.level / 2) * Dm) (by positivity)
    (noleft_of_noncore D ht hdom C j hj) hne
    (fun i => (D.truncation ((cidxEquiv D ht C).symm i).1.1).cusp ((cidxEquiv D ht C).symm i).1.2)
    (fun i => φ ((cidxEquiv D ht C).symm i))
    (fun i => phi_col D ht C i _ (hφ _))
    (fun i => phi_out D ht C _ _ (hφ _))
    (fun i => hsm _)
    (fun i => phi_emb D ht C _ _ (hφ _) (hsm _))
    (fun i => phi_imm D ht C _ _ (hφ _) (hsm _))
    (fun i => phi_err B ht D hball C _ _ (hφ _) (hsm _))
    (fun i x y => hdiam _ _ x y)

end DifferentialGeometry.RicciFlow.LongTime

end
end

section

set_option autoImplicit false

noncomputable section

open Set Function Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
  DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff ENNReal

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem ncb_slice {K : ℕ} (B : BufferedPersistentCores F K) {t : ℝ} (ht : B.start ≤ t)
    (D : TruncatedCutData B.toCores t)
    (hball : ∀ i (q : Fin (D.base i).count) (p : CuspHalfSpace), p.2.val 0 ≤ D.level + 200 →
      (D.base i).cuspMap q p ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
        (2 * (B.accuracy t)⁻¹))
    (hdom : ∀ i, range (D.truncation i).inclusion ⊆
      (B.toCores.domain i t : Set (B.toCores.model i).Carrier))
    {Dm : ℝ} (hDm : 0 ≤ Dm)
    (hdiam : ∀ (c : Fin B.toCores.count) (q : Fin (D.base c).count) (x y : Torus),
      riemannianEDistOf ((D.truncation c).cusp q).torusMetric x y ≤
        ENNReal.ofReal (Real.exp (-D.level / 2) * Dm))
    {Q : OrientedThreeStage.{u}} (h : postStage F.observation t = Q) (m : Q.Metric)
    (hm : HEq (postMetric F.observation t) m)
    (C : ConnectedComponents Q.Carrier)
    (dec : TorusDecomposition (Q.toClosedOrientedManifold.component C))
    (hdec : dec = transportDec h (sliceDec D ht) C) (i : Fin dec.components.count)
    (hdisj : ∀ c : Fin B.toCores.count,
      Disjoint
        ((fun x => ((dec.reconstruction.val (dec.boundary.quotientMap x)).val : Q.Carrier)) ''
          (dec.carrier.pieceInterior (dec.components.piece i) : Set _))
        ((fun x => cast (congrArg (fun Q : OrientedThreeStage.{u} => Q.Carrier) h)
            (B.toCores.map c t ht ((D.truncation c).inclusion x))) ''
          ((D.truncation c).core.interior : Set _)))
    (hne : (dec.component i).model.boundary (dec.component i).Carrier ≠ ∅) :
    Nonempty (NearlyCuspidalBoundary (dec.component i)
      (Geometry.Metric.Pullback.cutMetric
        ((scaleMetric t⁻¹ (inv_pos.mpr (B.start_pos.trans_le ht)) m).restrictOpen
          (Q.toClosedOrientedManifold.componentOpen C)) dec i)
      K (max (B.accuracy t) (Real.sqrt (1 + B.accuracy t) * (Real.exp (-D.level / 2) * Dm)))) := by
  subst hdec
  subst h
  obtain rfl := eq_of_heq hm
  refine ncb_stage B ht D hball hdom hDm hdiam C i ?_ hne
  intro c _ heq
  have hd : Disjoint (blockImage D ht C i)
      (corePhi D ht c '' ((D.truncation c).core.interior : Set _)) := hdisj c
  rw [heq] at hd
  obtain ⟨y, hy⟩ := core_interior_nonempty D c
  exact Set.disjoint_left.mp hd ⟨y, hy, rfl⟩ ⟨y, hy, rfl⟩

end DifferentialGeometry.RicciFlow.LongTime

end
end

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry.Hyperbolic Set
open DifferentialGeometry.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

theorem eventually_nearlyCuspidalBoundary_of_bufferedPersistentCores {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {K : ℕ} (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) :
    ∀ (T : ℝ) (hT : B.start ≤ T) (level : ℕ → ℝ) (two_le : ∀ j, 2 ≤ level j)
      (hball : ∀ j, ⌈(B.restart T hT).start⌉₊ ≤ j → ∀ i (q : Fin (base i).count) (p : CuspHalfSpace),
        p.2.val 0 ≤ level j + 200 →
          (base i).cuspMap q p ∈ riemannianBallOf ((B.restart T hT).model i).metric ((B.restart T hT).model i).basepoint
            (2 * ((B.restart T hT).accuracy (slices j).time)⁻¹))
      (_hcore : ∀ j, ⌈(B.restart T hT).start⌉₊ ≤ j → ∀ i : Fin (B.restart T hT).count,
        Set.range (trunc (B.restart T hT) base level two_le j i).inclusion ⊆
          riemannianBallOf ((B.restart T hT).model i).metric ((B.restart T hT).model i).basepoint
            ((B.restart T hT).accuracy (slices j).time)⁻¹)
      ,
      (∀ j, (B.accuracy (slices j).time)⁻¹ / 2 ≤ level j) →
      (∀ j, ⌈(B.restart T hT).start⌉₊ ≤ j → ∀ i : Fin (B.restart T hT).count,
        riemannianClosedBallOf ((B.restart T hT).model i).metric
            ((B.restart T hT).model i).basepoint
            (((B.restart T hT).accuracy (slices j).time)⁻¹ / 2) ⊆
          interior (Set.range (trunc (B.restart T hT) base level two_le j i).inclusion)) →
      ∀ w : ℝ, 0 < w → ∃ N : ℕ, ∀ j (hj : ⌈(B.restart T hT).start⌉₊ ≤ j), N ≤ j →
      ∀ C (i : Fin (realDec (B.restart T hT) base level two_le slices htimes hball j C).components.count),
        (∀ c : Fin (B.restart T hT).count,
          Disjoint
            ((fun x => (((realDec (B.restart T hT) base level two_le slices htimes hball j C).reconstruction.val
                ((realDec (B.restart T hT) base level two_le slices htimes hball j C).boundary.quotientMap x)).val :
                  (slices j).stage.Carrier)) ''
              ((realDec (B.restart T hT) base level two_le slices htimes hball j C).carrier.pieceInterior
                ((realDec (B.restart T hT) base level two_le slices htimes hball j C).components.piece i) :
                  Set _))
            ((fun x => sliceCast (slices j)
                ((B.restart T hT).toCores.map c (slices j).time (ceil_le_time (B.restart T hT) slices htimes j hj)
                  ((trunc (B.restart T hT) base level two_le j c).inclusion x))) ''
              ((trunc (B.restart T hT) base level two_le j c).core.interior : Set _))) →
        ((realDec (B.restart T hT) base level two_le slices htimes hball j C).component i).model.boundary
            ((realDec (B.restart T hT) base level two_le slices htimes hball j C).component i).Carrier ≠ ∅ →
        Nonempty (NearlyCuspidalBoundary
          ((realDec (B.restart T hT) base level two_le slices htimes hball j C).component i)
          (Metric.Pullback.cutMetric ((slices j).componentMetric C)
            (realDec (B.restart T hT) base level two_le slices htimes hball j C) i) (K + 4) w) := by
  intro T hT level two_le hball hcore hlev _hint w hw
  obtain ⟨Dm, hDm, hdiamDm⟩ := truncCusp_diam (B.restart T hT).toCores base
  obtain ⟨ε, hε, hsmall⟩ := small_size hDm hw
  obtain ⟨T₀, hT₀⟩ := B.accuracy_decay ε hε
  refine ⟨⌈T₀⌉₊, fun j hj hN C i hdisj hne => ?_⟩
  have ht := ceil_le_time (B.restart T hT) slices htimes j hj
  have hdecEq := congrFun
    (realDec_eq (B.restart T hT) base level two_le slices htimes hball j hj) C
  have hacc : B.accuracy (slices j).time < ε :=
    hT₀ _ ((Nat.le_ceil T₀).trans (by exact_mod_cast hN) |>.trans (htimes j).le)
  have hpos : 0 < B.accuracy (slices j).time := B.accuracy_pos _ (hT.trans ht)
  have hsm := hsmall _ (level j) hpos hacc (hlev j)
  obtain ⟨N⟩ := ncb_slice (B.restart T hT) ht
    (TruncatedCutData.ofBuffered (B.restart T hT) ht base (level j) (two_le j) (hball j hj))
    (hball j hj)
    (hdom_ofBuffered (B.restart T hT) base level two_le slices htimes hball hcore j hj)
    hDm (hdiamDm _ _ rfl)
    (postStage_eq_sliceStage (slices j)) (slices j).metric
    (postMetric_regularSlice F.observation (slices j)) C _ hdecEq i hdisj hne
  exact ⟨N.weaken hsm⟩

end DifferentialGeometry.RicciFlow.LongTime
