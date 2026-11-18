module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreRow
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceBases

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

section Generic

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def chainBoundaryUContinuousLinearMap (b : κ) : BlockSpace (fun _ : ι ⊕ κ => ℝ²) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).comp ((ContinuousLinearMap.fst ℝ ℝ² ℝ).comp
    (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ² ℝ : WithLp 2 (ℝ² × ℝ) ≃L[ℝ] ℝ² × ℝ) :
      WithLp 2 (ℝ² × ℝ) →L[ℝ] ℝ² × ℝ).comp
      (PiLp.proj 2 (fun _ : ι ⊕ κ => WithLp 2 (ℝ² × ℝ)) (Sum.inr b))))

theorem contMDiff_chainBoundaryU {E' H' M : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H' M] {E : M → BlockSpace (fun _ : ι ⊕ κ => ℝ²)}
    (hE : ContMDiff I 𝓘(ℝ, BlockSpace (fun _ : ι ⊕ κ => ℝ²)) ∞ E) (b : κ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (chainBoundaryU E b) := by
  have h := (chainBoundaryUContinuousLinearMap (ι := ι) b).contDiff.comp_contMDiff hE
  exact h

end Generic

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots S}

namespace BoundaryStageChain

variable {D : BoundaryAugmentedData S Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)

theorem stage_three : C.stage 3 = C.E :=
  rfl

include C in
theorem c_two_pos : 0 < c 2 := by
  obtain ⟨hj, h0, -, -, -, -, h1, -, -, -, -, h2, -, -⟩ := C.numbers
  obtain ⟨hΞ0, hS0, -⟩ := hj 0
  obtain ⟨hΞ1, hS1, -⟩ := hj 1
  obtain ⟨hΞ2, hS2, -⟩ := hj 2
  have hc0 : 0 < c 0 := lt_of_le_of_lt (by positivity) h0
  have hc1 : 0 < c 1 := by nlinarith
  nlinarith

theorem cuspCore_eq (i : Fin S.boundaryCollar.cusp.count) :
    C.cuspCore i = S.boundaryCollar.toBoundaryCollar.cuspCore i
      (chainBoundaryU C.E) (chainBoundaryV C.E) :=
  rfl

theorem cuspFront_eq (i : Fin S.boundaryCollar.cusp.count) :
    C.cuspFront i = S.boundaryCollar.toBoundaryCollar.cuspFront i
      (chainBoundaryU C.E) (chainBoundaryV C.E) :=
  rfl

theorem row_chain
    (hu : ∀ i, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (chainBoundaryU C.E i))
    {εd c₃ : ℝ} (hεd : εd < 1 / 1000000) (hc₃0 : 0 ≤ c₃) (hc₃ : c₃ < 1 / 100000)
    (hBI : ∀ (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      |(augmentedBoundaryCoord i (C.E p)).1 -
          (S.boundaryCollar.toBoundaryCollar.block i p).1| < εd ∧
        |(augmentedBoundaryCoord i (C.E p)).2 -
          (S.boundaryCollar.toBoundaryCollar.block i p).2| < εd)
    (hBFM : ∀ (i : Fin S.boundaryCollar.cusp.count),
      ∀ p ∈ S.boundaryCollar.toBoundaryCollar.safeBand i,
        (augmentedBoundaryCoord i (C.E p)).2 = 1)
    (hBD : ∀ (i : Fin S.boundaryCollar.cusp.count), ∀ x ∈ S.boundaryCollar.toBoundaryCollar.collarBand i,
      38 ≤ S.boundaryCollar.toBoundaryCollar.height i x →
      S.boundaryCollar.toBoundaryCollar.height i x ≤ 42 →
      ∀ v : TangentSpace W.model x,
        |mvfderiv W.model (fun y => chainBoundaryU C.E i y -
            S.boundaryCollar.toBoundaryCollar.height i y) x v| ≤ c₃ * Real.sqrt (g.inner x v v)) :
    (∀ i, S.boundaryCollar.toBoundaryCollar.BoundaryCuspCoreComponent
        (chainBoundaryU C.E) (chainBoundaryV C.E) i) ∧
      BoundaryCollar.BoundaryGeometricOutput S.boundaryCollar.toBoundaryCollar
        (chainBoundaryU C.E) (chainBoundaryV C.E)
        S.toBoundarySupplyCore.zeroBall :=
  row_of_separatedZeroBall S.collar S.boundaryCompletion S.scale S.charts S.geometricCases hu hεd hc₃0
    hc₃ hBI hBFM hBD

theorem cuspCore_disjoint_initialCores
    (h : S.boundaryCollar.toBoundaryCollar.BoundaryCuspCoreSpec (chainBoundaryU C.E)
      (chainBoundaryV C.E) S.toBoundarySupplyCore.zeroBall)
    (ZC : BoundaryInitialCoresSpec C) (i : Fin S.boundaryCollar.cusp.count) (k : Fin ZC.count) :
    Disjoint (C.cuspCore i) (ZC.core k) :=
  S.toBoundarySupplyCore.cuspCore_disjoint_of_subset_supplyZeroBall h ZC.core ZC.centre
    ZC.core_subset_ball i k

theorem output_chain_initialCores
    (hu : ∀ i, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (chainBoundaryU C.E i))
    {εd c₃ : ℝ} (hεd : εd < 1 / 1000000) (hc₃0 : 0 ≤ c₃) (hc₃ : c₃ < 1 / 100000)
    (hBI : ∀ (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      |(augmentedBoundaryCoord i (C.E p)).1 -
          (S.boundaryCollar.toBoundaryCollar.block i p).1| < εd ∧
        |(augmentedBoundaryCoord i (C.E p)).2 -
          (S.boundaryCollar.toBoundaryCollar.block i p).2| < εd)
    (hBFM : ∀ (i : Fin S.boundaryCollar.cusp.count),
      ∀ p ∈ S.boundaryCollar.toBoundaryCollar.safeBand i,
        (augmentedBoundaryCoord i (C.E p)).2 = 1)
    (hBD : ∀ (i : Fin S.boundaryCollar.cusp.count), ∀ x ∈ S.boundaryCollar.toBoundaryCollar.collarBand i,
      38 ≤ S.boundaryCollar.toBoundaryCollar.height i x →
      S.boundaryCollar.toBoundaryCollar.height i x ≤ 42 →
      ∀ v : TangentSpace W.model x,
        |mvfderiv W.model (fun y => chainBoundaryU C.E i y -
            S.boundaryCollar.toBoundaryCollar.height i y) x v| ≤ c₃ * Real.sqrt (g.inner x v v))
    (ZC : BoundaryInitialCoresSpec C) :
    BoundaryCollar.BoundaryGeometricOutput S.boundaryCollar.toBoundaryCollar
      (chainBoundaryU C.E) (chainBoundaryV C.E) ZC.core := by
  refine (S.boundaryCollar.toBoundaryCollar.cuspCore_row
    (cuspTolerance_le_thousandth _ _ _) hu hεd hc₃0 hc₃ hBI hBFM hBD ZC.core ?_).2
  rcases geometric_alternative S.collar S.boundaryCompletion S.scale S.charts S.geometricCases with
    hprod | ⟨hsep, hZ⟩
  · exact Or.inl hprod
  · refine Or.inr ⟨hsep, fun k i => ?_⟩
    obtain ⟨hk, hsub⟩ := ZC.core_subset_ball k
    exact (hZ ⟨ZC.centre k, hk⟩ i).mono_left hsub

end BoundaryStageChain

end DifferentialGeometry.Geometry.Collapse
