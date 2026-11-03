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

local instance closureSphereConnectedGlob : ConnectedSpace ClosureSphere.{0} :=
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
theorem sphereArcExitGlob_of_product (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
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
    (hrange : range m = dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' (γ'.toFun '' Icc 0 1))
    (hends : ∀ b, range (fun z => m (z, iccEnd b)) =
      dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {γ'.toFun (iccEnd b)}) :
    ∃ x : SlimPieceExit Z Cu,
      range x.piece.map = dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' (γ'.toFun '' Icc 0 1) ∧
      ∃ hI : slimModelIsInterval x.model, ∀ b : Bool,
        x.slice b = dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {γ'.toFun (iccEnd b)} ∧
        (x.endKind b hI = none ↔ γ'.toFun (iccEnd b) ∉ C.toChain.stageMap 2 ''
          (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2)) ∧
        (x.endKind b hI = none → ∃ a : BoundaryAmbient S.IntTag
          (Fin S.boundaryCollar.cusp.count) → ℝ, ContDiff ℝ ∞ a ∧
            ∀ y, x.endFn b hI y = a (C.toChain.stageMap 2 y)) := by
  have hmc : Continuous m := hm.continuous
  have hconn : ∀ b, IsPreconnected (range fun z => m (z, iccEnd b)) := fun b =>
    isPreconnected_range (hmc.comp (continuous_id.prodMk continuous_const))
  obtain ⟨ends, hfree, hiff⟩ := C.exists_arcEnds dec P hP hface γ'
    (pieceSet := range m) (slice := fun b => range fun z => m (z, iccEnd b)) hrange hends hconn
  let a : SphereArcExit Z Cu := ⟨m, hm, hinj, hfr, ends⟩
  exact ⟨.sphereArc a, (range_sphereIntervalPiece a.F a.smooth
    (sphereArc_bijective74 a) a.injective).trans hrange, trivial,
    fun b => ⟨hends b, hiff b, hfree b⟩⟩

include C in
theorem torusArcExitGlob_of_product (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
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
    (hrange : range m = dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' (γ'.toFun '' Icc 0 1))
    (hends : ∀ b, range (fun z => m (z, iccEnd b)) =
      dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {γ'.toFun (iccEnd b)}) :
    ∃ x : SlimPieceExit Z Cu,
      range x.piece.map = dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' (γ'.toFun '' Icc 0 1) ∧
      ∃ hI : slimModelIsInterval x.model, ∀ b : Bool,
        x.slice b = dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {γ'.toFun (iccEnd b)} ∧
        (x.endKind b hI = none ↔ γ'.toFun (iccEnd b) ∉ C.toChain.stageMap 2 ''
          (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2)) ∧
        (x.endKind b hI = none → ∃ a : BoundaryAmbient S.IntTag
          (Fin S.boundaryCollar.cusp.count) → ℝ, ContDiff ℝ ∞ a ∧
            ∀ y, x.endFn b hI y = a (C.toChain.stageMap 2 y)) := by
  have hmc : Continuous m := hm.continuous
  have hconn : ∀ b, IsPreconnected (range fun z => m (z, iccEnd b)) := fun b =>
    isPreconnected_range (hmc.comp (continuous_id.prodMk continuous_const))
  obtain ⟨ends, hfree, hiff⟩ := C.exists_arcEnds dec P hP hface γ'
    (pieceSet := range m) (slice := fun b => range fun z => m (z, iccEnd b)) hrange hends hconn
  let a : TorusArcExit Z Cu := ⟨m, hm, hinj, hfr, ends⟩
  exact ⟨.torusArc a, (range_torusIntervalPiece a.F a.smooth
    (torusArc_bijective74 a) a.injective).trans hrange, trivial,
    fun b => ⟨hends b, hiff b, hfree b⟩⟩

include C in
theorem exists_slimArcExit_glob (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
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
      ∃ hI : slimModelIsInterval x.model, ∀ b : Bool,
        x.slice b = dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {γ'.toFun (iccEnd b)} ∧
        (x.endKind b hI = none ↔ γ'.toFun (iccEnd b) ∉ C.toChain.stageMap 2 ''
          (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2)) ∧
        (x.endKind b hI = none → ∃ a : BoundaryAmbient S.IntTag
          (Fin S.boundaryCollar.cusp.count) → ℝ, ContDiff ℝ ∞ a ∧
            ∀ y, x.endFn b hI y = a (C.toChain.stageMap 2 y)) := by
  rcases C.exists_arcProduct dec P hP γ' with
    ⟨m, hm, hinj, hfr, -, hrange, hends⟩ | ⟨m, hm, hinj, hfr, -, hrange, hends⟩
  · exact C.sphereArcExitGlob_of_product dec P hP hface γ' m hm hinj hfr hrange hends
  · exact C.torusArcExitGlob_of_product dec P hP hface γ' m hm hinj hfr hrange hends

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
