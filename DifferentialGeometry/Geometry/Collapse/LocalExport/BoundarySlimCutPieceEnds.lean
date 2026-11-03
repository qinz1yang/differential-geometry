module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimExitOfArcs
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimExitEnds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem slimEnds_of_exit (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) (P : BoundaryStageGeometryOfBufferedDecomposition zc) {N : ℕ}
    (γ' : Fin N → SmoothEmbeddedBaseArc (dec.bases.base 2))
    (Xe : SlimExit P.stageGeometry P.cut)
    (harc : ∀ i : Fin N, ∃ jx : Fin Xe.count,
      (P.comp (Xe.componentEquiv jx)).1 = (γ' i).toFun '' Icc 0 1 ∧
      ((∃ a : SphereArcExit P.stageGeometry.zero P.stageGeometry.cusp,
            Xe.exit jx = .sphereArc a ∧
          (∀ z, C.toChain.stageMap 2 (a.F z) = (γ' i).toFun z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) = dec.bases.source 2 ∩
            C.toChain.stageMap 2 ⁻¹' {(γ' i).toFun (iccEnd b)}) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
              (e : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
              IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier), C.toChain.stageMap 2 y ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier), a.ends.fn b y = e (C.toChain.stageMap 2 y)) ∧
          ∀ b : Bool, a.ends.kind b = none ↔
            (γ' i).toFun (iccEnd b) ∉ C.toChain.stageMap 2 ''
              (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2)) ∨
        (∃ a : TorusArcExit P.stageGeometry.zero P.stageGeometry.cusp, Xe.exit jx = .torusArc a ∧
          (∀ z, C.toChain.stageMap 2 (a.F z) = (γ' i).toFun z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) = dec.bases.source 2 ∩
            C.toChain.stageMap 2 ⁻¹' {(γ' i).toFun (iccEnd b)}) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
              (e : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
              IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier), C.toChain.stageMap 2 y ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier), a.ends.fn b y = e (C.toChain.stageMap 2 y)) ∧
          ∀ b : Bool, a.ends.kind b = none ↔
            (γ' i).toFun (iccEnd b) ∉ C.toChain.stageMap 2 ''
              (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2))))
    (hcov : ∀ jx : Fin Xe.count, ∃ i : Fin N,
      (P.comp (Xe.componentEquiv jx)).1 = (γ' i).toFun '' Icc 0 1) :
    (∀ e : (slimCutPiecesOfExit Xe).pieces.End, ∃ i : Fin N,
      (P.comp ((slimCutPiecesOfExit Xe).componentEquiv e.1.1)).1 = (γ' i).toFun '' Icc 0 1 ∧
      (slimCutPiecesOfExit Xe).pieces.endSet e =
        dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {(γ' i).toFun (iccEnd e.1.2)} ∧
      ((slimCutPiecesOfExit Xe).pieces.endKind e = none ↔
        (γ' i).toFun (iccEnd e.1.2) ∉ C.toChain.stageMap 2 ''
            (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2))) ∧
    (∀ en : (slimCutPiecesOfExit Xe).pieces.NewEnd,
      ∃ (Ne : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
        (e : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
        IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
        (∀ y ∈ ((slimCutPiecesOfExit Xe).pieces.endNear en : Set W.Carrier),
          C.toChain.stageMap 2 y ∈ Ne) ∧
        ∀ y ∈ ((slimCutPiecesOfExit Xe).pieces.endNear en : Set W.Carrier),
          (slimCutPiecesOfExit Xe).pieces.endFn en y = e (C.toChain.stageMap 2 y)) ∧
    (∀ (i : Fin N) (b : Bool), ∃ e : (slimCutPiecesOfExit Xe).pieces.End, e.1.2 = b ∧
      (P.comp ((slimCutPiecesOfExit Xe).componentEquiv e.1.1)).1 = (γ' i).toFun '' Icc 0 1 ∧
      (slimCutPiecesOfExit Xe).pieces.endSet e =
        dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {(γ' i).toFun (iccEnd b)} ∧
      ((slimCutPiecesOfExit Xe).pieces.endKind e = none ↔
        (γ' i).toFun (iccEnd b) ∉ C.toChain.stageMap 2 ''
            (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2))) := by
  have hex := exit_of_component P.comp Xe (fun i => (γ' i).toFun '' Icc 0 1)
    (fun i x => ((∃ a : SphereArcExit P.stageGeometry.zero P.stageGeometry.cusp,
            x = .sphereArc a ∧
          (∀ z, C.toChain.stageMap 2 (a.F z) = (γ' i).toFun z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) = dec.bases.source 2 ∩
            C.toChain.stageMap 2 ⁻¹' {(γ' i).toFun (iccEnd b)}) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
              (e : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
              IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier), C.toChain.stageMap 2 y ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier), a.ends.fn b y = e (C.toChain.stageMap 2 y)) ∧
          ∀ b : Bool, a.ends.kind b = none ↔
            (γ' i).toFun (iccEnd b) ∉ C.toChain.stageMap 2 ''
              (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2)) ∨
        (∃ a : TorusArcExit P.stageGeometry.zero P.stageGeometry.cusp, x = .torusArc a ∧
          (∀ z, C.toChain.stageMap 2 (a.F z) = (γ' i).toFun z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) = dec.bases.source 2 ∩
            C.toChain.stageMap 2 ⁻¹' {(γ' i).toFun (iccEnd b)}) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
              (e : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
              IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier), C.toChain.stageMap 2 y ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier), a.ends.fn b y = e (C.toChain.stageMap 2 y)) ∧
          ∀ b : Bool, a.ends.kind b = none ↔
            (γ' i).toFun (iccEnd b) ∉ C.toChain.stageMap 2 ''
              (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2)))) harc hcov
  refine ⟨fun e => ?_, fun en => ?_, fun i b => ?_⟩
  · obtain ⟨i, hi, hQ⟩ := hex e.1.1
    have hd := slimPieceExit_endData (C.toChain.stageMap 2) (dec.bases.source 2)
      (γ' i).toFun (C.toChain.stageMap 2 '' (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2))
      (Xe.exit e.1.1) hQ e.1.2 e.2
    exact ⟨i, hi, ((Xe.exit e.1.1).image_end_eq e.1.2 e.2).trans hd.1, hd.2.1⟩
  · obtain ⟨i, hi, hQ⟩ := hex en.1.1.1
    exact (slimPieceExit_endData (C.toChain.stageMap 2) (dec.bases.source 2)
      (γ' i).toFun (C.toChain.stageMap 2 '' (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2))
      (Xe.exit en.1.1.1) hQ en.1.1.2 en.1.2).2.2 en.2
  · obtain ⟨jx, hjx, hQ⟩ := harc i
    have hI : slimModelIsInterval (Xe.exit jx).model := by
      rcases hQ with ⟨a, ha, -⟩ | ⟨a, ha, -⟩
      · exact slimPieceExit_isInterval _ (Or.inl ⟨a, ha⟩)
      · exact slimPieceExit_isInterval _ (Or.inr ⟨a, ha⟩)
    have hd := slimPieceExit_endData (C.toChain.stageMap 2) (dec.bases.source 2)
      (γ' i).toFun (C.toChain.stageMap 2 '' (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2))
      (Xe.exit jx) hQ b hI
    exact ⟨⟨(jx, b), hI⟩, rfl, hjx, ((Xe.exit jx).image_end_eq b hI).trans hd.1, hd.2.1⟩

include C in
theorem exists_slimCutPieces_rel3 (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) (P : BoundaryStageGeometryOfBufferedDecomposition zc)
    (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ (N : ℕ) (γ' : Fin N → SmoothEmbeddedBaseArc (dec.bases.base 2))
      (Xe : SlimExit P.stageGeometry P.cut),
      (Pairwise fun i j => Disjoint ((γ' i).toFun '' Icc 0 1) ((γ' j).toFun '' Icc 0 1)) ∧
      (⋃ i, (γ' i).toFun '' Icc 0 1 = dec.slim.K₃ ∩ dec.bases.slimBaseDomain) ∧
      (∀ (i : Fin N) (b : Bool),
        (γ' i).toFun (iccEnd b) ∈ C.toChain.stageMap 2 ''
            (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2) ∨
          ∃ (k : Fin dec.slim.arcCount) (b' : Bool),
            (γ' i).toFun (iccEnd b) = dec.slim.arc k (iccEnd b')) ∧
      (∀ (k : Fin dec.slim.arcCount) (b : Bool),
        dec.slim.arc k (iccEnd b) ∉ C.toChain.stageMap 2 ''
            (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2)) ∧
    (∀ e : (slimCutPiecesOfExit Xe).pieces.End, ∃ i : Fin N,
      (P.comp ((slimCutPiecesOfExit Xe).componentEquiv e.1.1)).1 = (γ' i).toFun '' Icc 0 1 ∧
      (slimCutPiecesOfExit Xe).pieces.endSet e =
        dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {(γ' i).toFun (iccEnd e.1.2)} ∧
      ((slimCutPiecesOfExit Xe).pieces.endKind e = none ↔
        (γ' i).toFun (iccEnd e.1.2) ∉ C.toChain.stageMap 2 ''
            (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2))) ∧
    (∀ en : (slimCutPiecesOfExit Xe).pieces.NewEnd,
      ∃ (Ne : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
        (e : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
        IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
        (∀ y ∈ ((slimCutPiecesOfExit Xe).pieces.endNear en : Set W.Carrier),
          C.toChain.stageMap 2 y ∈ Ne) ∧
        ∀ y ∈ ((slimCutPiecesOfExit Xe).pieces.endNear en : Set W.Carrier),
          (slimCutPiecesOfExit Xe).pieces.endFn en y = e (C.toChain.stageMap 2 y)) ∧
    (∀ (i : Fin N) (b : Bool), ∃ e : (slimCutPiecesOfExit Xe).pieces.End, e.1.2 = b ∧
      (P.comp ((slimCutPiecesOfExit Xe).componentEquiv e.1.1)).1 = (γ' i).toFun '' Icc 0 1 ∧
      (slimCutPiecesOfExit Xe).pieces.endSet e =
        dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {(γ' i).toFun (iccEnd b)} ∧
      ((slimCutPiecesOfExit Xe).pieces.endKind e = none ↔
        (γ' i).toFun (iccEnd b) ∉ C.toChain.stageMap 2 ''
            (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2))) ∧
    (∀ (i : Fin N) (b : Bool),
      (γ' i).toFun (iccEnd b) ∉ C.toChain.stageMap 2 ''
          (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2) →
      ∃ en : (slimCutPiecesOfExit Xe).pieces.NewEnd, en.1.1.2 = b ∧
        (P.comp ((slimCutPiecesOfExit Xe).componentEquiv en.1.1.1)).1 =
          (γ' i).toFun '' Icc 0 1 ∧
        (slimCutPiecesOfExit Xe).pieces.endSet en.1 =
          dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {(γ' i).toFun (iccEnd b)}) := by
  refine (C.exists_slimExit_rel3 dec zc P hεr hrd hrd4 hrdc hprem hθ).imp
    fun N hN => hN.imp fun γ' hγ => hγ.imp fun Xe hX => ?_
  have h5 := C.slimEnds_of_exit dec zc P γ' Xe hX.2.2.2.2.1 hX.2.2.2.2.2
  refine ⟨hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, h5.1, h5.2.1, h5.2.2, fun i b hf => ?_⟩
  obtain ⟨e, hb, hc, hs, hk⟩ := h5.2.2 i b
  exact ⟨⟨e, hk.mpr hf⟩, hb, hc, hs⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
