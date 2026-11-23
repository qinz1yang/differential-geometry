module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspBaseEquation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryDecompositionSourceBufferedFive
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStageSource
public import DifferentialGeometry.Geometry.Manifold.SubmersionOfCharts
public import DifferentialGeometry.Geometry.Metric.Gluing

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold Topology TopologicalSpace
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

theorem exists_stageProj_of_charts {W : CompactCarrier.{0}} {k : ℕ}
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (f : W.Carrier → H) {X : Set W.Carrier} (hX : IsOpen X) (hXi : X ⊆ (W.interior : Set W.Carrier))
    (B : Set H) (hf : ∀ p ∈ X, ContMDiffAt W.model 𝓘(ℝ, H) ∞ f p) (hmaps : ∀ p ∈ X, f p ∈ B)
    (hchart : ∀ y ∈ B, ∃ (σ : EuclideanSpace ℝ (Fin k) → H) (O : Set H), σ 0 = y ∧
      ContDiff ℝ ∞ σ ∧ IsEmbedding σ ∧ (∀ x, Injective (fderiv ℝ σ x)) ∧ IsOpen O ∧
      range σ = B ∩ O)
    (hrank : ∀ p ∈ X, Module.finrank ℝ (LinearMap.range
      ((mvfderiv W.model f p : TangentSpace W.model p →L[ℝ] H) :
        TangentSpace W.model p →ₗ[ℝ] H)) = k) :
    ∃ (Q : SmoothSubmersion W k) (ι : Q.Base → H), StageIdentSrc Q f ι X ∧ range ι = B := by
  let Xo : Opens W.Carrier := ⟨X, hX⟩
  obtain ⟨N, instTop, instCharts, instManifold, ι, hemb, hιsm, hrange, π, hπsm, hsubm, hcomm⟩ :=
    DifferentialGeometry.Geometry.Manifold.exists_smooth_submersion_of_charts
      (f := f) (k := k) (X := Xo) (B := B) (I := W.model) hf hmaps hchart hrank
  let Q : SmoothSubmersion W k :=
    { Base := N
      baseTop := instTop
      baseCharts := instCharts
      baseSmooth := instManifold
      baseT2 := hemb.t2Space
      parent := Xo
      parent_interior := hXi
      proj := ⟨π, hπsm.continuous⟩
      proj_smooth := hπsm
      proj_submersion := hsubm }
  refine ⟨Q, ι, ?_, hrange⟩
  refine ⟨hemb, fun z => hcomm z, ?_⟩
  change (Xo : Set W.Carrier) = X
  rfl

end DifferentialGeometry.Geometry.Collapse

end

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

attribute [local instance] interiorCharted interiorManifold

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
theorem source_subset_interior (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (st : Fin 3) : dec.bases.source st ⊆ (W.interior : Set W.Carrier) := fun p hp =>
  mem_interior_of_distanceToBoundary_pos W g
    (lt_trans (ENNReal.ofReal_pos.2 (by norm_num)) (dec.fibres.source_buffered st hp))

include C in
theorem exists_circleStage (dec : BoundaryDecompositionSourceBufferedFive C.toChain) :
    ∃ (Q : SmoothSubmersion W 2)
      (ι : Q.Base → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      StageIdentSrc Q (C.toChain.stageMap 0) ι (dec.bases.source 0) ∧
        range ι = dec.bases.base 0 := by
  refine exists_stageProj_of_charts (C.toChain.stageMap 0)
    (dec.bases.isOpen_source 0 (by decide)) (C.source_subset_interior dec 0)
    (dec.bases.base 0) (fun p _ => C.contMDiff_stageMap 0 p)
    (fun p hp => (dec.bases.image_eq 0) ▸ mem_image_of_mem _ hp) ?_ ?_
  · intro y hy
    obtain ⟨σ, φ, O, h0, hs, he, hi, hO, hr, -⟩ := dec.fibres.circle_chart y hy
    exact ⟨σ, O, h0, hs, he, hi, hO, hr⟩
  · intro p hp
    exact dec.bases.rank_eq 0 p hp

include C in
theorem exists_slimStage (dec : BoundaryDecompositionSourceBufferedFive C.toChain) :
    ∃ (Q : SmoothSubmersion W 1)
      (ι : Q.Base → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      StageIdentSrc Q (C.toChain.stageMap 2) ι (dec.bases.source 2) ∧
        range ι = dec.bases.base 2 := by
  refine exists_stageProj_of_charts (C.toChain.stageMap 2)
    (dec.bases.isOpen_source 2 (by decide)) (C.source_subset_interior dec 2)
    (dec.bases.base 2) (fun p _ => C.contMDiff_stageMap 2 p)
    (fun p hp => (dec.bases.image_eq 2) ▸ mem_image_of_mem _ hp) ?_ ?_
  · intro y hy
    rcases dec.fibres.slim_chart y hy with h | h
    · obtain ⟨σ, φ, O, h0, hs, he, hi, hO, hr, -⟩ := h
      exact ⟨σ, O, h0, hs, he, hi, hO, hr⟩
    · obtain ⟨σ, φ, O, h0, hs, he, hi, hO, hr, -⟩ := h
      exact ⟨σ, O, h0, hs, he, hi, hO, hr⟩
  · intro p hp
    exact dec.bases.rank_eq 2 p hp

include C in
theorem exists_edgeStage (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (hint : dec.bases.edgeParent ⊆ (W.interior : Set W.Carrier)) :
    ∃ (E : EdgeHeightSubmersion W)
      (ι : E.Base → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      StageIdentSrc E.toSmoothSubmersion (C.toChain.stageMap 1) ι dec.bases.edgeParent ∧
        range ι = dec.bases.base 1 ∧ (∀ x : E.parent, E.height x = C.toChain.heightRatio x) ∧
        E.level = 4 * Δ := by
  obtain ⟨Q, ι, hid, hr⟩ := exists_stageProj_of_charts (C.toChain.stageMap 1)
    dec.bases.parent.isOpen_edgeParent hint (dec.bases.base 1)
    (fun p hp => (dec.bases.parent.edgeParent_smooth p hp).1)
    (fun p hp => dec.bases.parent.edgeParent_subset hp)
    (fun y hy => by
      obtain ⟨σ, φ, O, h0, hs, he, hi, hO, hr, -⟩ := dec.fibres.edge_chart y hy
      exact ⟨σ, O, h0, hs, he, hi, hO, hr⟩)
    (fun p hp => dec.bases.parent.edgeParent_rank p hp)
  have hpar : (Q.parent : Set W.Carrier) = dec.bases.parent.edgeParent := hid.parent_eq
  have hsm : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (fun x : Q.parent => C.toChain.heightRatio
      (x : W.Carrier)) :=
    fun x => ((dec.bases.parent.edgeParent_smooth x (by rw [← hpar]; exact x.2)).2).comp x
      ((contMDiff_subtype_val (I := W.model) (U := Q.parent)) x)
  let E : EdgeHeightSubmersion W :=
    { toSmoothSubmersion := Q
      height := fun x => C.toChain.heightRatio (x : W.Carrier)
      height_smooth := hsm
      level := 4 * Δ }
  exact ⟨E, ι, hid, hr, fun _ => rfl, rfl⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
