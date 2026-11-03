module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimArcExit
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimArcCover
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimNeighbourFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimExitOfArcPieces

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
theorem slimExit_of_arcs (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) (P : BoundaryStageGeometryOfBufferedDecomposition zc)
    {N : ℕ} (γ' : Fin N → SmoothEmbeddedBaseArc (dec.bases.base 2))
    (hdisj : Pairwise fun i j => Disjoint ((γ' i).toFun '' Icc 0 1) ((γ' j).toFun '' Icc 0 1))
    (hU : ⋃ i, (γ' i).toFun '' Icc 0 1 = dec.slim.K₃ ∩ dec.bases.slimBaseDomain)
    (Psub : ProperSmoothSurfaceSubmersion (𝓡 3) (W.pieceInterior ⊤)
      (dec.bases.base 2) (dec.bases.base 2))
    (hP : ∀ x, Psub.toFun x = C.slimF x)
    (hface : ∀ y ∈ C.toChain.stageMap 2 '' (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2),
      IsPreconnected (dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {y}) →
      ∃ F : NeighbourFace P.stageGeometry.zero P.stageGeometry.cusp,
        dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {y} = neighbourSet F) :
    ∃ Xe : SlimExit P.stageGeometry P.cut,
      (∀ i : Fin N, ∃ jx : Fin Xe.count,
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
              (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2)))) ∧
      ∀ jx : Fin Xe.count, ∃ i : Fin N,
        (P.comp (Xe.componentEquiv jx)).1 = (γ' i).toFun '' Icc 0 1 := by
  have harc := fun i => C.exists_slimArcExit dec Psub hP hface (γ' i)
  have hcpt : ∀ i, IsCompact ((γ' i).toFun '' Icc 0 1) := fun i =>
    isCompact_Icc.image_of_continuousOn (γ' i).smooth.continuousOn
  have hpre : ∀ i, IsPreconnected ((γ' i).toFun '' Icc 0 1) := fun i =>
    isPreconnected_Icc.image _ (γ' i).smooth.continuousOn
  have hne : ∀ i, ((γ' i).toFun '' Icc 0 1).Nonempty := fun i =>
    ⟨(γ' i).toFun 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  exact exists_slimExit_of_arcPieces
    (A := P.stageGeometry) (D := P.cut) (pc := fun i => (γ' i).toFun '' Icc 0 1)
    P.slim_ident hcpt hpre hne hdisj hU P.comp P.comp_eq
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
              (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2)))) harc

include C in
theorem slimExit_rel3_of_arcs (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) (P : BoundaryStageGeometryOfBufferedDecomposition zc)
    (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) {N : ℕ} (γ' : Fin N → SmoothEmbeddedBaseArc (dec.bases.base 2))
    (hdisj : Pairwise fun i j => Disjoint ((γ' i).toFun '' Icc 0 1) ((γ' j).toFun '' Icc 0 1))
    (hU : ⋃ i, (γ' i).toFun '' Icc 0 1 = dec.slim.K₃ ∩ dec.bases.slimBaseDomain) :
    ∃ Xe : SlimExit P.stageGeometry P.cut,
      (∀ i : Fin N, ∃ jx : Fin Xe.count,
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
              (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2)))) ∧
      ∀ jx : Fin Xe.count, ∃ i : Fin N,
        (P.comp (Xe.componentEquiv jx)).1 = (γ' i).toFun '' Icc 0 1 := by
  obtain ⟨Psub, hP⟩ := C.exists_slimSubmersion dec
  exact C.slimExit_of_arcs dec zc P γ' hdisj hU Psub hP
    (fun y hy hs => C.exists_neighbourFace_of_face dec zc hεr hrd hrd4 hrdc hprem hθ hy hs)

include C in
theorem exists_slimExit_rel3 (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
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
      (∀ i : Fin N, ∃ jx : Fin Xe.count,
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
              (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2)))) ∧
      ∀ jx : Fin Xe.count, ∃ i : Fin N,
        (P.comp (Xe.componentEquiv jx)).1 = (γ' i).toFun '' Icc 0 1 := by
  obtain ⟨N, γ', hdisj, hU, hend, hnotface⟩ :=
    C.exists_slimD3Arcs dec hεr hrd hrd4 hrdc hprem hθ
  refine ⟨N, γ', ?_⟩
  exact (C.slimExit_rel3_of_arcs dec zc P hεr hrd hrd4 hrdc hprem hθ γ' hdisj hU).imp
    fun Xe h => ⟨hdisj, hU, hend, hnotface, h.1, h.2⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
