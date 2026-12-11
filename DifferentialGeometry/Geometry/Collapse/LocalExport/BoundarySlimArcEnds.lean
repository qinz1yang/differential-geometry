module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimFreeEnd
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopModel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimCircle

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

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
theorem exists_arcEnds (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (P : ProperSmoothSurfaceSubmersion (𝓡 3) (W.pieceInterior ⊤)
      (dec.bases.base 2) (dec.bases.base 2))
    (hP : ∀ x, P.toFun x = C.slimF x) {k₀ : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W k₀} {Z : ZeroDomains W}
    {Cu : CuspCores W E}
    (hface : ∀ y ∈ C.toChain.stageMap 2 '' (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2),
      IsPreconnected (dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {y}) →
      ∃ F : NeighbourFace Z Cu,
        dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {y} = neighbourSet F)
    (γ' : SmoothEmbeddedBaseArc (dec.bases.base 2)) {pieceSet : Set W.Carrier}
    {slice : Bool → Set W.Carrier}
    (hpiece : pieceSet = dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' (γ'.toFun '' Icc 0 1))
    (hslice : ∀ b, slice b =
      dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {γ'.toFun (iccEnd b)})
    (hconn : ∀ b, IsPreconnected (slice b)) :
    ∃ ends : ArcEnds Z Cu pieceSet slice,
      (∀ b, ends.kind b = none → ∃ a : BoundaryAmbient S.IntTag
        (Fin S.boundaryCollar.cusp.count) → ℝ, ContDiff ℝ ∞ a ∧
          ∀ x, ends.fn b x = a (C.toChain.stageMap 2 x)) ∧
      ∀ b, ends.kind b = none ↔
        γ'.toFun (iccEnd b) ∉ C.toChain.stageMap 2 ''
          (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2) := by
  classical
  have hend : ∀ b : Bool, ((iccEnd b : Icc (0 : ℝ) 1) : ℝ) = 0 ∨
      ((iccEnd b : Icc (0 : ℝ) 1) : ℝ) = 1 := fun b => by
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hb : ∀ b : Bool, ∃ (kd : Option (NeighbourFace Z Cu))
      (a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ)
      (near : TopologicalSpace.Opens W.Carrier),
      (∀ F, kd = some F → slice b = neighbourSet F) ∧
      (kd = none → (near : Set W.Carrier) ⊆ W.interior) ∧
      (kd = none → ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ (fun x => a (C.toChain.stageMap 2 x)) near) ∧
      (kd = none → ∀ x ∈ near, a (C.toChain.stageMap 2 x) = 0 →
        mfderiv W.model 𝓘(ℝ, ℝ) (fun x => a (C.toChain.stageMap 2 x)) x ≠ 0) ∧
      (kd = none → slice b = {x | x ∈ near ∧ a (C.toChain.stageMap 2 x) = 0}) ∧
      (kd = none → pieceSet ∩ near = {x | x ∈ near ∧ a (C.toChain.stageMap 2 x) ≤ 0}) ∧
      (kd = none → ContDiff ℝ ∞ a) ∧
      (kd = none ↔ γ'.toFun (iccEnd b) ∉ C.toChain.stageMap 2 ''
        (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2)) := by
    intro b
    by_cases hy : γ'.toFun (iccEnd b) ∈ C.toChain.stageMap 2 ''
        (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2)
    · obtain ⟨F, hF⟩ := hface _ hy ((hslice b) ▸ hconn b)
      refine ⟨some F, fun _ => 0, ⊥, fun F' hF' => ?_, fun h => absurd h (Option.some_ne_none _),
        fun h => absurd h (Option.some_ne_none _), fun h => absurd h (Option.some_ne_none _),
        fun h => absurd h (Option.some_ne_none _), fun h => absurd h (Option.some_ne_none _),
        fun h => absurd h (Option.some_ne_none _), ⟨fun h => absurd h (Option.some_ne_none _),
          fun h => absurd hy h⟩⟩
      cases Option.some.inj hF'
      rw [hslice b]
      exact hF
    · obtain ⟨a, near, ha, hint, hsm, hreg, hlev, hside⟩ :=
        C.exists_freeEnd dec P hP γ' (hend b)
      refine ⟨none, a, near, fun F hF => absurd hF.symm (Option.some_ne_none F), fun _ => hint,
        fun _ => hsm, fun _ => hreg, fun _ => (hslice b).trans hlev,
        fun _ => by rw [hpiece]; exact hside, fun _ => ha, ⟨fun _ => hy, fun _ => rfl⟩⟩
  choose kd a near h1 h2 h3 h4 h5 h6 h7 h8 using hb
  exact ⟨{
    kind := kd
    fn := fun b x => a b (C.toChain.stageMap 2 x)
    near := near
    shared_eq := fun b F hk => h1 b F hk
    near_interior := fun b hk => h2 b hk
    fn_smooth := fun b hk => h3 b hk
    fn_regular := fun b hk => h4 b hk
    fn_level := fun b hk => h5 b hk
    fn_eq := fun b hk => h6 b hk },
    fun b hk => ⟨a b, h7 b hk, fun x => rfl⟩, fun b => h8 b⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
