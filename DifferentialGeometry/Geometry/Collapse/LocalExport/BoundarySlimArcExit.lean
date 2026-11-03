module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimArcEnds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimArcProductEmbedding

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

local instance closureSphereConnected : ConnectedSpace ClosureSphere.{0} :=
  have hS : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere (by
      rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one)
  Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous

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
theorem sphereArcExit_of_product (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (P : ProperSmoothSurfaceSubmersion (𝓡 3) (W.pieceInterior ⊤)
      (dec.bases.base 2) (dec.bases.base 2))
    (hP : ∀ x, P.toFun x = C.slimF x) {k₀ : ℕ} {E : BoundaryTori W k₀} {Z : ZeroDomains W}
    {Cu : CuspCores W E}
    (hface : ∀ y ∈ C.toChain.stageMap 2 '' (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2),
      IsPreconnected (dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {y}) →
      ∃ F : NeighbourFace Z Cu,
        dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {y} = neighbourSet F)
    (γ' : SmoothEmbeddedBaseArc (dec.bases.base 2))
    (m : ClosureSphere.{0} × Icc (0 : ℝ) 1 → W.Carrier)
    (hm : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) W.model ∞ m) (hinj : Injective m)
    (hfr : ∀ z, Injective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) W.model m z))
    (hproj : ∀ z, C.toChain.stageMap 2 (m z) = γ'.toFun z.2)
    (hrange : range m = dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' (γ'.toFun '' Icc 0 1))
    (hends : ∀ b, range (fun z => m (z, iccEnd b)) =
      dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {γ'.toFun (iccEnd b)}) :
    ∃ x : SlimPieceExit Z Cu,
      range x.piece.map = dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' (γ'.toFun '' Icc 0 1) ∧
      ((∃ a : SphereArcExit Z Cu, x = .sphereArc a ∧
          (∀ z, C.toChain.stageMap 2 (a.F z) = γ'.toFun z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) =
            dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {γ'.toFun (iccEnd b)}) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
              (e : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
              IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier), C.toChain.stageMap 2 y ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier), a.ends.fn b y = e (C.toChain.stageMap 2 y)) ∧
          ∀ b : Bool, a.ends.kind b = none ↔
            γ'.toFun (iccEnd b) ∉ C.toChain.stageMap 2 ''
              (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2)) ∨
        (∃ a : TorusArcExit Z Cu, x = .torusArc a ∧
          (∀ z, C.toChain.stageMap 2 (a.F z) = γ'.toFun z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) =
            dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {γ'.toFun (iccEnd b)}) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
              (e : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
              IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier), C.toChain.stageMap 2 y ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier), a.ends.fn b y = e (C.toChain.stageMap 2 y)) ∧
          ∀ b : Bool, a.ends.kind b = none ↔
            γ'.toFun (iccEnd b) ∉ C.toChain.stageMap 2 ''
              (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2))) := by
  have hconn : ∀ b, IsPreconnected (range fun z => m (z, iccEnd b)) := fun b =>
    isPreconnected_range (hm.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨ends, hfree, hiff⟩ := C.exists_arcEnds dec P hP hface γ'
    (pieceSet := range m) (slice := fun b => range fun z => m (z, iccEnd b)) hrange hends hconn
  let a : SphereArcExit Z Cu := ⟨m, hm, hinj, hfr, ends⟩
  refine ⟨.sphereArc a, (range_sphereIntervalPiece a.F a.smooth (sphereArc_bijective74 a)
    a.injective).trans hrange, Or.inl ⟨a, rfl, hproj, hends, fun b hk => ?_, hiff⟩⟩
  obtain ⟨e', he, hfe⟩ := hfree b hk
  exact ⟨univ, e', isOpen_univ, he.contDiffOn, fun _ _ => trivial, fun y _ => hfe y⟩

include C in
theorem torusArcExit_of_product (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (P : ProperSmoothSurfaceSubmersion (𝓡 3) (W.pieceInterior ⊤)
      (dec.bases.base 2) (dec.bases.base 2))
    (hP : ∀ x, P.toFun x = C.slimF x) {k₀ : ℕ} {E : BoundaryTori W k₀} {Z : ZeroDomains W}
    {Cu : CuspCores W E}
    (hface : ∀ y ∈ C.toChain.stageMap 2 '' (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2),
      IsPreconnected (dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {y}) →
      ∃ F : NeighbourFace Z Cu,
        dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {y} = neighbourSet F)
    (γ' : SmoothEmbeddedBaseArc (dec.bases.base 2))
    (m : Torus × Icc (0 : ℝ) 1 → W.Carrier)
    (hm : ContMDiff (torusModel.prod (𝓡∂ 1)) W.model ∞ m) (hinj : Injective m)
    (hfr : ∀ z, Injective (mfderiv (torusModel.prod (𝓡∂ 1)) W.model m z))
    (hproj : ∀ z, C.toChain.stageMap 2 (m z) = γ'.toFun z.2)
    (hrange : range m = dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' (γ'.toFun '' Icc 0 1))
    (hends : ∀ b, range (fun z => m (z, iccEnd b)) =
      dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {γ'.toFun (iccEnd b)}) :
    ∃ x : SlimPieceExit Z Cu,
      range x.piece.map = dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' (γ'.toFun '' Icc 0 1) ∧
      ((∃ a : SphereArcExit Z Cu, x = .sphereArc a ∧
          (∀ z, C.toChain.stageMap 2 (a.F z) = γ'.toFun z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) =
            dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {γ'.toFun (iccEnd b)}) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
              (e : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
              IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier), C.toChain.stageMap 2 y ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier), a.ends.fn b y = e (C.toChain.stageMap 2 y)) ∧
          ∀ b : Bool, a.ends.kind b = none ↔
            γ'.toFun (iccEnd b) ∉ C.toChain.stageMap 2 ''
              (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2)) ∨
        (∃ a : TorusArcExit Z Cu, x = .torusArc a ∧
          (∀ z, C.toChain.stageMap 2 (a.F z) = γ'.toFun z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) =
            dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {γ'.toFun (iccEnd b)}) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
              (e : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
              IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier), C.toChain.stageMap 2 y ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier), a.ends.fn b y = e (C.toChain.stageMap 2 y)) ∧
          ∀ b : Bool, a.ends.kind b = none ↔
            γ'.toFun (iccEnd b) ∉ C.toChain.stageMap 2 ''
              (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2))) := by
  have hmc : Continuous m := hm.continuous
  have hconn : ∀ b, IsPreconnected (range fun z => m (z, iccEnd b)) := fun b =>
    isPreconnected_range (hmc.comp (continuous_id.prodMk continuous_const))
  obtain ⟨ends, hfree, hiff⟩ := C.exists_arcEnds dec P hP hface γ'
    (pieceSet := range m) (slice := fun b => range fun z => m (z, iccEnd b)) hrange hends hconn
  let a : TorusArcExit Z Cu := ⟨m, hm, hinj, hfr, ends⟩
  refine ⟨.torusArc a, (range_torusIntervalPiece a.F a.smooth (torusArc_bijective74 a)
    a.injective).trans hrange, Or.inr ⟨a, rfl, hproj, hends, fun b hk => ?_, hiff⟩⟩
  obtain ⟨e', he, hfe⟩ := hfree b hk
  exact ⟨univ, e', isOpen_univ, he.contDiffOn, fun _ _ => trivial, fun y _ => hfe y⟩

include C in
theorem exists_slimArcExit (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (P : ProperSmoothSurfaceSubmersion (𝓡 3) (W.pieceInterior ⊤)
      (dec.bases.base 2) (dec.bases.base 2))
    (hP : ∀ x, P.toFun x = C.slimF x) {k₀ : ℕ} {E : BoundaryTori W k₀} {Z : ZeroDomains W}
    {Cu : CuspCores W E}
    (hface : ∀ y ∈ C.toChain.stageMap 2 '' (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2),
      IsPreconnected (dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {y}) →
      ∃ F : NeighbourFace Z Cu,
        dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {y} = neighbourSet F)
    (γ' : SmoothEmbeddedBaseArc (dec.bases.base 2)) :
    ∃ x : SlimPieceExit Z Cu,
      range x.piece.map = dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' (γ'.toFun '' Icc 0 1) ∧
      ((∃ a : SphereArcExit Z Cu, x = .sphereArc a ∧
          (∀ z, C.toChain.stageMap 2 (a.F z) = γ'.toFun z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) =
            dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {γ'.toFun (iccEnd b)}) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
              (e : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
              IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier), C.toChain.stageMap 2 y ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier), a.ends.fn b y = e (C.toChain.stageMap 2 y)) ∧
          ∀ b : Bool, a.ends.kind b = none ↔
            γ'.toFun (iccEnd b) ∉ C.toChain.stageMap 2 ''
              (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2)) ∨
        (∃ a : TorusArcExit Z Cu, x = .torusArc a ∧
          (∀ z, C.toChain.stageMap 2 (a.F z) = γ'.toFun z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) =
            dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {γ'.toFun (iccEnd b)}) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)))
              (e : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ),
              IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier), C.toChain.stageMap 2 y ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier), a.ends.fn b y = e (C.toChain.stageMap 2 y)) ∧
          ∀ b : Bool, a.ends.kind b = none ↔
            γ'.toFun (iccEnd b) ∉ C.toChain.stageMap 2 ''
              (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2))) := by
  rcases C.exists_arcProduct dec P hP γ' with
    ⟨m, hm, hinj, hfr, hproj, hrange, hends⟩ | ⟨m, hm, hinj, hfr, hproj, hrange, hends⟩
  · exact C.sphereArcExit_of_product dec P hP hface γ' m hm hinj hfr hproj hrange hends
  · exact C.torusArcExit_of_product dec P hP hface γ' m hm hinj hfr hproj hrange hends

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
