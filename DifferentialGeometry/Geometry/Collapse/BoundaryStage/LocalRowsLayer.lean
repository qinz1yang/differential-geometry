module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.FacesLabelsLayer
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspFrontComponent
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreProductEmbedding
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspPiece
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeCollarExits
public import DifferentialGeometry.Geometry.Collapse.EdgeDisk.HeightQuotient
public import DifferentialGeometry.Analysis.Calculus.Derivative.QuotientDifference
public import DifferentialGeometry.Analysis.LinearAlgebra.Conorm
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeConormalPerturbation
public import DifferentialGeometry.Topology.Maps.SaturatedFaces
public import DifferentialGeometry.Topology.Surface.Recognition.TorusComponentNoDisk
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BoundaryToriOfPieces
public import DifferentialGeometry.Topology.Connected.ComponentIn
public import DifferentialGeometry.Topology.Connected.Frontier
public import DifferentialGeometry.Analysis.Calculus.Manifold.RegularLevel

public section

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Boundary.connectedSpace_pieceInterior_top

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
      oM}
  {Φ : Slots P M F}
  {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

local notation "BI" => BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)
local notation "BA" => BoundaryAmbient BI (Fin P.cusp.count)



theorem deriv_lt_two (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    (p : W.Carrier) (v : TangentSpace W.model p) :
    ‖mvfderiv W.model (C.toChain.stage (Fin.succ 2)) p v -
        mvfderiv W.model (boundaryOriginalMap P M Bscale F) p v‖ ≤
      ((5 / 3 * Ξ 2 * Sg 2 + (1 + Ξ 2) * c 1) * bcut * (bder + c 1) + Ξ 2 * (bder + c 1) + eg 2 +
        2 * c 1) * Real.sqrt (g.inner p v v) := by
  have hN := C.toChain.numbers
  have hd1 : (5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0) * bcut * (bder + c 0) + Ξ 1 * (bder + c 0) +
      eg 1 + 2 * c 0 < c 1 := hN.2.2.2.2.2.2.2.2.1
  have hc := BoundaryStage.budgets C.toChain
  have h := FacesLabelsLayer.BoundaryStageChainWithBounds.deriv_stage C hmap hcore htr hztm 2 p hc.2.2.1 (fun v =>
    (FacesLabelsLayer.BoundaryStageChainWithBounds.deriv_lt_one C hmap hcore htr hztm p v).trans
      (mul_le_mul_of_nonneg_right hd1.le (Real.sqrt_nonneg _))) v
  refine h.trans (le_of_eq ?_)
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

theorem stage_derivative_lt (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F) :
    ∀ k : Fin 3, ∃ Hd : ℝ, Hd < c k ∧ ∀ (p : W.Carrier) (v : TangentSpace W.model p),
      ‖mvfderiv W.model (C.toChain.stage k.succ) p v -
          mvfderiv W.model (boundaryOriginalMap P M Bscale F) p v‖ ≤
        Hd * Real.sqrt (g.inner p v v) := by
  have hN := C.toChain.numbers
  intro k
  fin_cases k
  · exact ⟨_, hN.2.2.2.1, FacesLabelsLayer.BoundaryStageChainWithBounds.deriv_lt_zero C hmap hcore htr hztm⟩
  · exact ⟨_, hN.2.2.2.2.2.2.2.2.1, FacesLabelsLayer.BoundaryStageChainWithBounds.deriv_lt_one C hmap hcore htr hztm⟩
  · exact ⟨_, hN.2.2.2.2.2.2.2.2.2.2.2.2.2, deriv_lt_two C hmap hcore htr hztm⟩

theorem derivative_on_boundary_chain (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F) :
    ∀ (i : Fin P.cusp.count), ∀ x ∈ P.toBoundaryCollar.collarBand i,
      38 ≤ P.toBoundaryCollar.height i x →
      P.toBoundaryCollar.height i x ≤ 42 →
      ∀ v : TangentSpace W.model x,
        |mvfderiv W.model (fun y => chainBoundaryU C.toChain.E i y -
            P.toBoundaryCollar.height i y) x v| ≤ c 2 * Real.sqrt (g.inner x v v) := by
  intro i x hx h38 h42 v
  have hO : IsOpen (P.toBoundaryCollar.collarBand i ∩
      {y | 32 < P.toBoundaryCollar.height i y ∧ P.toBoundaryCollar.height i y < 78}) :=
    (P.toBoundaryCollar.isOpen_collarBand i).inter
      ((isOpen_lt continuous_const (P.toBoundaryCollar.contMDiff_height i).continuous).inter
      (isOpen_lt (P.toBoundaryCollar.contMDiff_height i).continuous continuous_const))
  have hη : ∀ᶠ y in 𝓝 x, (augmentedBoundaryCoord i (boundaryOriginalMap P M Bscale F y)).1 =
      P.toBoundaryCollar.height i y := by
    filter_upwards [hO.mem_nhds ⟨hx, by linarith, by linarith⟩] with y hy
    rw [CoreLayer1.augmentedBoundaryCoord_boundaryOriginalMap y i,
      P.toBoundaryCollar.block_eq_of_mem_safeBand i ⟨hy.1, hy.2.1.le, hy.2.2.le⟩]
  obtain ⟨hΛ, hΔ, hμ, hτ, hΔΛ, hV, hβ1, hb0, he, -⟩ := C.std
  have hEd := (C.stage_smooth hmap hcore htr hztm 3).mdifferentiableAt (x := x) (by simp)
  have hFd := (BoundaryStage.boundaryOriginalMap_smooth (P := P) hΛ hΔ hμ hτ hΔΛ hV hβ1 hb0 he
      htr
    hztm).mdifferentiableAt (x := x) (by simp)
  obtain ⟨Hd, hHd, hder⟩ := stage_derivative_lt C hmap hcore htr hztm 2
  exact (abs_mvfderiv_chainBoundaryU_sub_le i hEd hFd hη v).trans
    ((hder x v).trans (mul_le_mul_of_nonneg_right hHd.le (Real.sqrt_nonneg _)))



namespace WithBounds

theorem cuspCore_on_boundary_chain_component (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ
    cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    (∀ i, P.toBoundaryCollar.BoundaryCuspCoreComponent
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E) i) ∧
      BoundaryCollar.BoundaryGeometricOutput P.toBoundaryCollar
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)
        (CoreLayer1.zeroBall (M := M) (Bscale := Bscale) (F := F)) := by
  have hsep := DP.separated
  exact Chain.row_chain C.toChain (fun z i => hsep.2.1 z.1 z.2 i)
    (fun i => contMDiff_chainBoundaryU (C.stage_smooth hmap hcore htr hztm 3) i)
    (epsBoundary_lt hrd hrdc) (BoundaryStage.c_two_pos C.toChain).le
    C.validity.c_two_lt_one_hundred_thousandth
    ((FacesLabelsLayer.BoundaryStageChainWithBounds.augmentedBoundaryCoord_close_to_block C hmap hcusp hcore hrd
        hprem).2.1 3) ((FacesLabelsLayer.BoundaryStageChainWithBounds.augmentedBoundaryCoord_snd_eq_one_on_safeBand C
        hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hθ hrd hrd4 hprem).1 3)
    (BoundaryStage.derivative_on_boundary_chain C hmap hcore htr hztm)

theorem coreSpec_on_chain (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    BoundaryCollar.BoundaryCuspCoreSpec P.toBoundaryCollar
      (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)
      (CoreLayer1.zeroBall (M := M) (Bscale := Bscale) (F := F)) := by
  have hsep := DP.separated
  exact P.toBoundaryCollar.boundaryCuspCoreSpec
    (cuspTolerance_le_thousandth _ _ _)
    (fun i => contMDiff_chainBoundaryU (C.stage_smooth hmap hcore htr hztm 3) i)
    (epsBoundary_lt hrd hrdc) (BoundaryStage.c_two_pos C.toChain).le
    C.validity.c_two_lt_one_hundred_thousandth
    ((FacesLabelsLayer.BoundaryStageChainWithBounds.augmentedBoundaryCoord_close_to_block C hmap hcusp hcore hrd
        hprem).2.1 3) ((FacesLabelsLayer.BoundaryStageChainWithBounds.augmentedBoundaryCoord_snd_eq_one_on_safeBand C
        hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hθ hrd hrd4 hprem).1 3)
    (BoundaryStage.derivative_on_boundary_chain C hmap hcore htr hztm)
    (fun i j hij => (hsep.1 i j hij).1)
    (CoreLayer1.zeroBall (M := M) (Bscale := Bscale) (F := F)) (fun z i => hsep.2.1 z.1 z.2
        i)

end WithBounds



theorem cuspCore_disjoint_actualZeroDomain (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ
    cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    (i : Fin P.cusp.count) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) :
    Disjoint (C.toChain.cuspCore i) (C.toChain.actualZeroDomain k) :=
  CoreLayer1.cuspCore_disjoint_of_subset_supplyZeroBall
    (C.coreSpec_on_chain hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore htr hztm hrd hrd4
        hrdc hprem hθ) C.toChain.actualZeroDomain
    (fun k => k.1) (fun k => ⟨(Set.Finite.mem_toFinset _).mp k.2,
      FacesLabelsLayer.BoundaryStageChainWithBounds.actualZeroDomain_subset_ball C hmap hcore k (hzt k)⟩) i k

theorem cuspFront_subset_closure_interior (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ
    cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin P.cusp.count) :
    C.toChain.cuspFront i ⊆ closure (interior (C.toChain.cuspCore i)) := by
  have hεd := epsBoundary_lt hrd hrdc
  have hBI := (FacesLabelsLayer.BoundaryStageChainWithBounds.augmentedBoundaryCoord_close_to_block C hmap hcusp hcore
      hrd hprem).2.1 3 i
  have hBFM := (FacesLabelsLayer.BoundaryStageChainWithBounds.augmentedBoundaryCoord_snd_eq_one_on_safeBand C hmap
      hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hθ hrd hrd4 hprem).1 3 i
  have hc₃ := C.validity.c_two_lt_one_hundred_thousandth
  have hR := BoundaryCollar.register_R hεd hc₃
  have hu : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (chainBoundaryU C.toChain.E i) :=
    contMDiff_chainBoundaryU (C.stage_smooth hmap hcore htr hztm 3) i
  intro x hx
  change x ∈ P.toBoundaryCollar.cuspFront i (chainBoundaryU C.toChain.E)
    (chainBoundaryV C.toChain.E) at hx
  change x ∈ closure (interior (P.toBoundaryCollar.cuspCore i
    (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)))
  have hint := (P.toBoundaryCollar.mem_strip_of_mem_front hεd hBI hx).2
  have hx40 : P.toBoundaryCollar.coreLevel i (chainBoundaryU C.toChain.E i) x = 40 := by
    rw [P.toBoundaryCollar.cuspFront_eq hεd hBI hBFM] at hx
    exact hx
  have hreg := P.toBoundaryCollar.mfderiv_coreLevel_ne_zero i
    (cuspTolerance_le_thousandth _ _ _) hu (BoundaryStage.c_two_pos C.toChain).le hR
    (fun y _ => (hBI y).1) (derivative_on_boundary_chain C hmap hcore htr hztm i) (le_of_eq hx40)
  have hcl := mem_closure_lt_of_mfderiv_ne_zero hint hreg
  rw [hx40] at hcl
  refine closure_mono ?_ hcl
  rw [P.toBoundaryCollar.cuspCore_eq hεd hBI hBFM]
  exact interior_maximal (fun y (hy : P.toBoundaryCollar.coreLevel i
      (chainBoundaryU C.toChain.E i) y < 40) => le_of_lt hy)
    (isOpen_lt (P.toBoundaryCollar.contMDiff_coreLevel i hu).continuous continuous_const)

theorem frontier_M₁_of_defining (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    (Zd : BoundaryZeroDefining C.toChain)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    frontier C.toChain.zeroDomainCuspCoreInteriorComplement =
      (⋃ k, C.toChain.actualZeroFace k) ∪ ⋃ i, C.toChain.cuspFront i := by
  have hcomp := (C.cuspCore_on_boundary_chain_component hmap hcusp hcircle hedge hslim hrow0 hrow1
      hrow2 hcore htr hztm hrd hrd4 hrdc hprem hθ).1
  have hspec := C.coreSpec_on_chain hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore htr hztm
      hrd hrd4 hrdc hprem hθ
  have hM : C.toChain.zeroDomainCuspCoreInteriorComplement =
      (interior (⋃ t, Sum.elim C.toChain.actualZeroDomain C.toChain.cuspCore t))ᶜ := by
    rw [iUnion_sum]
    rfl
  have hR : (⋃ k, C.toChain.actualZeroFace k) ∪ ⋃ i, C.toChain.cuspFront i =
      ⋃ t, Sum.elim C.toChain.actualZeroFace C.toChain.cuspFront t := by
    rw [iUnion_sum]
    rfl
  rw [hM, hR]
  refine DifferentialGeometry.Topology.frontier_compl_interior_iUnion ?_ ?_ ?_ ?_
  · rintro (k | i)
    · exact (FacesLabelsLayer.BoundaryStageChainWithBounds.isCompact_actualZeroDomain C hmap hcore htr hztm k (hzt k)).isClosed
    · exact (hcomp i).compact_core.isClosed
  · rintro (k | i) (k' | i') hne
    · exact FacesLabelsLayer.BoundaryStageChainWithBounds.actualZeroDomain_pairwise_disjoint C hmap hcore hzt fun h => hne (congrArg Sum.inl h)
    · exact (cuspCore_disjoint_actualZeroDomain C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2
        hcore hzt htr hztm hrd hrd4 hrdc hprem hθ i' k).symm
    · exact cuspCore_disjoint_actualZeroDomain C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2
        hcore hzt htr hztm hrd hrd4 hrdc hprem hθ i k'
    · exact hspec.pairwise_disjoint i i' fun h => hne (congrArg Sum.inr h)
  · rintro (k | i)
    · exact Zd.frontier_eq k
    · exact (hcomp i).relative_frontier_eq
  · rintro (k | i)
    · exact FacesLabelsLayer.BoundaryStageChainWithBounds.actualZeroFace_subset_closure_interior C hmap hcore Zd k (hzt k)
    · exact cuspFront_subset_closure_interior C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2
        hcore htr hztm hrd hrd4 hrdc hprem hθ i



namespace WithBounds

theorem frontier_M₁ (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain} (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    frontier C.toChain.zeroDomainCuspCoreInteriorComplement =
      (⋃ k, C.toChain.actualZeroFace k) ∪ ⋃ i, C.toChain.cuspFront i :=
  BoundaryStage.frontier_M₁_of_defining C hmap hcusp hcircle hedge hslim hrow0 hrow1
      hrow2 hcore hzt htr hztm Z.toBoundaryZeroDefining hrd hrd4 hrdc hprem hθ

theorem faceFront_closed_disjoint (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    (Zd : BoundaryZeroDefining C.toChain)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    (∀ t, IsClosed (Sum.elim C.toChain.actualZeroFace C.toChain.cuspFront t)) ∧
      Pairwise (Disjoint on Sum.elim C.toChain.actualZeroFace C.toChain.cuspFront) := by
  have hcomp := (C.cuspCore_on_boundary_chain_component hmap hcusp hcircle hedge hslim hrow0 hrow1
      hrow2 hcore htr hztm hrd hrd4 hrdc hprem hθ).1
  have hspec := C.coreSpec_on_chain hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore htr hztm
      hrd hrd4 hrdc hprem hθ
  have hfZ : ∀ k, C.toChain.actualZeroFace k ⊆ C.toChain.actualZeroDomain k :=
    fun k x hx => by
      rw [Zd.face_eq k] at hx
      rw [Zd.domain_eq k]
      exact le_of_eq hx
  have hfC : ∀ i, C.toChain.cuspFront i ⊆ C.toChain.cuspCore i := fun i => by
    have h := (hcomp i).compact_core.isClosed.frontier_subset
    rw [(hcomp i).relative_frontier_eq] at h
    exact h
  refine ⟨?_, ?_⟩
  · rintro (k | i)
    · change IsClosed (C.toChain.actualZeroFace k)
      rw [Zd.face_eq k]
      exact isClosed_eq (Zd.defFn_smooth k).continuous continuous_const
    · have h := isClosed_frontier (s := P.toBoundaryCollar.cuspCore i
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E))
      rw [(hcomp i).relative_frontier_eq] at h
      exact h
  · rintro (k | i) (k' | i') hne
    · exact (FacesLabelsLayer.BoundaryStageChainWithBounds.actualZeroDomain_pairwise_disjoint C hmap hcore hzt
        fun h => hne (congrArg Sum.inl h)).mono (hfZ k) (hfZ k')
    · exact (BoundaryStage.cuspCore_disjoint_actualZeroDomain C hmap hcusp hcircle
        hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm hrd hrd4 hrdc hprem hθ
        i' k).symm.mono (hfZ k) (hfC i')
    · exact (BoundaryStage.cuspCore_disjoint_actualZeroDomain C hmap hcusp hcircle
        hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm hrd hrd4 hrdc hprem hθ
        i k').mono (hfC i) (hfZ k')
    · exact (hspec.pairwise_disjoint i i' fun h => hne (congrArg Sum.inr h)).mono (hfC i)
        (hfC i')

end WithBounds



theorem frontier_M₁_eq_iUnion_sum (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain} (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    frontier C.toChain.zeroDomainCuspCoreInteriorComplement =
      ⋃ t, Sum.elim C.toChain.actualZeroFace C.toChain.cuspFront t := by
  rw [C.frontier_M₁ hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4
      hrdc hprem hθ, iUnion_sum]
  rfl

theorem isClosed_edgeFaceSet (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain} (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) (ℓ : Kc.EdgeFaceLabel) :
    IsClosed (Kc.edgeFaceSet ℓ) := by
  obtain ⟨hcl, -⟩ := C.faceFront_closed_disjoint hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2
      hcore hzt htr hztm Z.toBoundaryZeroDefining hrd hrd4 hrdc hprem hθ
  rcases ℓ with k | i | ⟨j, e⟩
  · exact hcl (Sum.inl k)
  · exact hcl (Sum.inr i)
  · have hend : CompactSlimChoice.arcEnd e ∈ Icc (0 : ℝ) 1 := by
      cases e <;> simp [CompactSlimChoice.arcEnd]
    have hy : Kc.arc j (CompactSlimChoice.arcEnd e) ∈ Bs.base 2 :=
      Kc.arc_subset_base j ⟨_, hend, rfl⟩
    exact (Bs.proper 2 {Kc.arc j (CompactSlimChoice.arcEnd e)}
      (singleton_subset_iff.mpr hy) isCompact_singleton).isClosed

theorem M₁_inter_open_cusp (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin P.cusp.count) {U : Set W.Carrier} (hU : IsOpen U)
    (hZ : ∀ k, Disjoint U (C.toChain.actualZeroDomain k))
    (hC' : ∀ j, j ≠ i → Disjoint U (C.toChain.cuspCore j))
    (hN : Disjoint U (P.toBoundaryCollar.cuspNeighborhood i))
    (hv : ∀ x ∈ U, chainBoundaryV C.toChain.E i x = 1) :
    C.toChain.zeroDomainCuspCoreInteriorComplement ∩ U =
      {p | 40 * chainBoundaryV C.toChain.E i p ≤ chainBoundaryU C.toChain.E i p} ∩ U := by
  have hspec := C.coreSpec_on_chain hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore htr hztm
      hrd hrd4 hrdc hprem hθ
  have hcoreI := (hspec.strict_marker_equivalence i).1
  have hfront := (hspec.strict_marker_equivalence i).2
  have hfr := hspec.relative_frontier_eq i
  have hE := C.stage_smooth hmap hcore htr hztm 3
  have hvc : Continuous (chainBoundaryV C.toChain.E i) :=
    ((blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
      (Sum.inr i)).contDiff.comp_contMDiff hE).continuous
  have huc : Continuous (chainBoundaryU C.toChain.E i) :=
    (((EuclideanSpace.proj (0 : Fin 2)).comp (blockVectorCLM
      (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
      (Sum.inr i))).contDiff.comp_contMDiff hE).continuous
  have hA : ((⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores) ∩ U =
      C.toChain.cuspCore i ∩ U := by
    ext p
    constructor
    · rintro ⟨hp | hp, hpU⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hp
        exact absurd hk (Set.disjoint_left.mp (hZ k) hpU)
      · have hp' : p ∈ ⋃ j, C.toChain.cuspCore j := hp
        obtain ⟨j, hj⟩ := mem_iUnion.mp hp'
        by_cases hji : j = i
        · exact ⟨hji ▸ hj, hpU⟩
        · exact absurd hj (Set.disjoint_left.mp (hC' j hji) hpU)
    · rintro ⟨hp, hpU⟩
      have hp' : p ∈ ⋃ j, C.toChain.cuspCore j := mem_iUnion.mpr ⟨i, hp⟩
      exact ⟨Or.inr hp', hpU⟩
  have hint : interior ((⋃ k, C.toChain.actualZeroDomain k) ∪ C.toChain.cuspCores) ∩ U =
      interior (C.toChain.cuspCore i) ∩ U := by
    rw [← hU.interior_eq, ← interior_inter, hA, interior_inter, hU.interior_eq]
  have key : ∀ p ∈ U, (p ∈ interior (C.toChain.cuspCore i) ↔
      chainBoundaryU C.toChain.E i p < 40 * chainBoundaryV C.toChain.E i p) := by
    intro p hpU
    have hv1 := hv p hpU
    constructor
    · intro hpi
      by_contra hge
      have hge' : 40 * chainBoundaryV C.toChain.E i p ≤
          chainBoundaryU C.toChain.E i p := le_of_not_gt hge
      rcases eq_or_lt_of_le hge' with heq | hlt
      · have hpf : p ∈ C.toChain.cuspFront i := by
          change p ∈ P.toBoundaryCollar.cuspFront i
            (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)
          rw [hfront]
          exact ⟨by rw [hv1]; norm_num, heq.symm⟩
        have hpfr : p ∈ frontier (C.toChain.cuspCore i) := by
          change p ∈ frontier (P.toBoundaryCollar.cuspCore i
            (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E))
          rw [hfr]
          exact hpf
        exact hpfr.2 hpi
      · have hpc : p ∈ P.toBoundaryCollar.cuspCore i
            (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E) :=
          interior_subset hpi
        rw [hcoreI] at hpc
        rcases hpc with hpN | ⟨-, hle⟩
        · exact Set.disjoint_left.mp hN hpU hpN
        · exact absurd hle (not_le.mpr hlt)
    · intro hlt
      have hG : IsOpen {x | 9 / 10 < chainBoundaryV C.toChain.E i x ∧
          chainBoundaryU C.toChain.E i x < 40 * chainBoundaryV C.toChain.E i x} :=
        (isOpen_lt continuous_const hvc).inter (isOpen_lt huc (continuous_const.mul hvc))
      refine interior_maximal (fun x hx => ?_) hG ⟨by rw [hv1]; norm_num, hlt⟩
      change x ∈ P.toBoundaryCollar.cuspCore i
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)
      rw [hcoreI]
      exact Or.inr ⟨hx.1, hx.2.le⟩
  ext p
  constructor
  · rintro ⟨hpM, hpU⟩
    refine ⟨show 40 * chainBoundaryV C.toChain.E i p ≤ chainBoundaryU C.toChain.E i p
      from le_of_not_gt fun hlt => hpM ?_, hpU⟩
    exact (hint.symm.subset ⟨(key p hpU).mpr hlt, hpU⟩).1
  · rintro ⟨hle, hpU⟩
    refine ⟨fun hpi => ?_, hpU⟩
    have h := (key p hpU).mp (hint.subset ⟨hpi, hpU⟩).1
    have hle' : 40 * chainBoundaryV C.toChain.E i p ≤ chainBoundaryU C.toChain.E i p :=
      hle
    exact absurd hle' (not_le.mpr h)

theorem exists_open_M₁_zeroFace (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain} (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) :
    ∃ U : Set W.Carrier, IsOpen U ∧ C.toChain.actualZeroFace k ⊆ U ∧
      C.toChain.zeroDomainCuspCoreInteriorComplement ∩ U = {p | 0 ≤ Z.defFn k p} ∩ U := by
  have hcomp := (C.cuspCore_on_boundary_chain_component hmap hcusp hcircle hedge hslim hrow0 hrow1
      hrow2 hcore htr hztm hrd hrd4 hrdc hprem hθ).1
  obtain ⟨U, hUdef⟩ : ∃ U : Set W.Carrier,
      U = (⋂ j : {j : ZeroIdx (M := M) (Bscale := Bscale) (F := F) // j ≠ k},
        (C.toChain.actualZeroDomain j.1)ᶜ) ∩ ⋂ i, (C.toChain.cuspCore i)ᶜ := ⟨_, rfl⟩
  have hU : IsOpen U := by
    rw [hUdef]
    have h1 : ∀ j : {j : ZeroIdx (M := M) (Bscale := Bscale) (F := F) // j ≠ k},
        IsOpen (C.toChain.actualZeroDomain j.1)ᶜ := fun j =>
      (Z.isCompact_domain j.1).isClosed.isOpen_compl
    have h2 : ∀ i, IsOpen (C.toChain.cuspCore i)ᶜ := fun i =>
      (hcomp i).compact_core.isClosed.isOpen_compl
    exact (isOpen_iInter_of_finite h1).inter (isOpen_iInter_of_finite h2)
  have hZd : ∀ j, j ≠ k → Disjoint U (C.toChain.actualZeroDomain j) := by
    intro j hjk
    rw [hUdef]
    exact Set.disjoint_left.mpr fun p hp => mem_iInter.mp hp.1 ⟨j, hjk⟩
  have hCd : Disjoint U C.toChain.cuspCores := by
    rw [hUdef, Chain.cuspCores]
    exact Set.disjoint_left.mpr fun p hp hpc => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hpc
      exact mem_iInter.mp hp.2 i hi
  have hfU : C.toChain.actualZeroFace k ⊆ U := by
    intro p hp
    have hpZ : p ∈ C.toChain.actualZeroDomain k := by
      rw [Z.domain_eq k]
      rw [Z.face_eq k] at hp
      exact le_of_eq hp
    rw [hUdef]
    refine ⟨mem_iInter.mpr fun j => fun hpj => ?_, mem_iInter.mpr fun i => fun hpi => ?_⟩
    · exact Set.disjoint_left.mp (Z.pairwise_disjoint (Ne.symm j.2)) hpZ hpj
    · exact Set.disjoint_left.mp (cuspCore_disjoint_actualZeroDomain C hmap hcusp hcircle hedge
        hslim hrow0 hrow1 hrow2 hcore hzt htr hztm hrd hrd4 hrdc hprem hθ
        i k) hpi hpZ
  exact ⟨U, hU, hfU, M₁_inter_open Z.toBoundaryZeroDefining k hU hZd hCd⟩

theorem isConnected_cuspFront (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin P.cusp.count) :
    IsConnected (C.toChain.cuspFront i) := by
  have hcomp := (C.cuspCore_on_boundary_chain_component hmap hcusp hcircle hedge hslim hrow0 hrow1
      hrow2 hcore htr hztm hrd hrd4 hrdc hprem hθ).1 i
  have hfc : C.toChain.cuspFront i ⊆ C.toChain.cuspCore i := by
    have h := hcomp.compact_core.isClosed.frontier_subset
    rw [hcomp.relative_frontier_eq] at h
    exact h
  obtain ⟨cs, hcs⟩ := hcomp.labelled_smooth_product
  let _ := cs
  obtain ⟨-, -, -, D, -, hD1⟩ := hcs
  have hset : C.toChain.cuspFront i =
      (fun p => ((D p : C.toChain.cuspCore i) : W.Carrier)) '' {p | (p.2 : ℝ) = 1} := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := D.surjective ⟨x, hfc hx⟩
      have hp' : ((D p : C.toChain.cuspCore i) : W.Carrier) = x := congrArg Subtype.val hp
      exact ⟨p, (hD1 p).mp (by rw [hp']; exact hx), hp'⟩
    · rintro ⟨p, hp, rfl⟩
      exact (hD1 p).mpr hp
  rw [hset]
  have hP : IsConnected {p : Torus × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1} := by
    have : {p : Torus × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1} =
        (univ : Set Torus) ×ˢ {(⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)} := by
      ext ⟨t, q⟩
      constructor
      · intro h
        exact ⟨mem_univ t, Subtype.ext h⟩
      · rintro ⟨-, hq⟩
        exact congrArg Subtype.val hq
    rw [this]
    exact isConnected_univ.prod isConnected_singleton
  exact hP.image _ (continuous_subtype_val.comp D.continuous).continuousOn

theorem isPreconnected_cuspFront (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin P.cusp.count) :
    IsPreconnected (C.toChain.cuspFront i) :=
  (isConnected_cuspFront C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore htr hztm hrd hrd4
      hrdc hprem hθ i).isPreconnected

theorem cuspFront_split (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain} (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    {Kset : Set BA} (hK : BoundarySlimCut Bs Kset) (i : Fin P.cusp.count)
    (hi : C.toChain.cuspFront i ∩ Bs.source 2 = ∅) :
    ∃ Q : Set W.Carrier, IsClosed Q ∧ Disjoint (C.toChain.cuspFront i) Q ∧
      Bs.slimPieceOf Kset ⊆ Q ∧
      C.toChain.cuspFront i ⊆ frontier (Bs.M₂Of Kset) ∧
      frontier (Bs.M₂Of Kset) ⊆ C.toChain.cuspFront i ∪ Q := by
  have hF4c := frontier_M₁_eq_iUnion_sum C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore
      hzt htr hztm Z hrd hrd4 hrdc hprem hθ
  obtain ⟨hcl, hdisj⟩ := C.faceFront_closed_disjoint hmap hcusp hcircle hedge hslim hrow0 hrow1
      hrow2 hcore hzt htr hztm Z.toBoundaryZeroDefining hrd hrd4 hrdc hprem hθ
  have hSc : IsClosed (Bs.slimPieceOf Kset) :=
    Z.isClosed_slimPieceOf hK.isCompact hK.subset_base
  have hQ1c : IsClosed (⋃ t : {t : ZeroIdx (M := M) (Bscale := Bscale) (F := F) ⊕ Fin P.cusp.count
      //
        t ≠ Sum.inr i},
      Sum.elim C.toChain.actualZeroFace C.toChain.cuspFront t.1) :=
    isClosed_iUnion_of_finite fun t => hcl t.1
  have hHQ1 : Disjoint (C.toChain.cuspFront i)
      (⋃ t : {t : ZeroIdx (M := M) (Bscale := Bscale) (F := F) ⊕ Fin P.cusp.count //
          t ≠ Sum.inr i},
        Sum.elim C.toChain.actualZeroFace C.toChain.cuspFront t.1) :=
    Set.disjoint_iUnion_right.mpr fun t => hdisj (Ne.symm t.2)
  have hHS : Disjoint (C.toChain.cuspFront i) (Bs.slimPieceOf Kset) :=
    Set.disjoint_left.mpr fun x hx hxS => by
      have : x ∈ C.toChain.cuspFront i ∩ Bs.source 2 := ⟨hx, hxS.1⟩
      rw [hi] at this
      exact this
  have hHf : C.toChain.cuspFront i ⊆ frontier C.toChain.zeroDomainCuspCoreInteriorComplement :=
    fun x hx => hF4c ▸ mem_iUnion.mpr ⟨Sum.inr i, hx⟩
  obtain ⟨-, hG3, -⟩ := slimCut_faces Z hK
  refine ⟨(⋃ t : {t : ZeroIdx (M := M) (Bscale := Bscale) (F := F) ⊕ Fin P.cusp.count //
        t ≠ Sum.inr i},
      Sum.elim C.toChain.actualZeroFace C.toChain.cuspFront t.1) ∪
      Bs.slimPieceOf Kset, hQ1c.union hSc, hHQ1.union_right hHS, subset_union_right, ?_, ?_⟩
  · intro x hx
    rw [hG3]
    exact Or.inl ⟨hHf hx, fun hxS => Set.disjoint_left.mp hHS hx hxS⟩
  · intro x hx
    rw [hG3] at hx
    rcases hx with ⟨hx1, -⟩ | ⟨hx2, -⟩
    · obtain ⟨t, ht⟩ := mem_iUnion.mp (hF4c ▸ hx1)
      by_cases hti : t = Sum.inr i
      · subst hti
        exact Or.inl ht
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨t, hti⟩, ht⟩))
    · exact Or.inr (Or.inr (hSc.frontier_subset hx2))

theorem cuspFront_component_frontier_M₂ (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ
    cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain} (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    {Kset : Set BA} (hK : BoundarySlimCut Bs Kset) (i : Fin P.cusp.count)
    (hi : C.toChain.cuspFront i ∩ Bs.source 2 = ∅) {p : W.Carrier}
    (hp : p ∈ C.toChain.cuspFront i) :
    C.toChain.cuspFront i ⊆ frontier (Bs.M₂Of Kset) ∧
      Disjoint (C.toChain.cuspFront i) (Bs.slimPieceOf Kset) ∧
      C.toChain.cuspFront i = connectedComponentIn (frontier (Bs.M₂Of Kset)) p := by
  obtain ⟨Q, hQc, hHQ, hSQ, hHF, hF⟩ := cuspFront_split C hmap hcusp hcircle hedge hslim hrow0 hrow1
      hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ hK i hi
  obtain ⟨hcl, -⟩ := C.faceFront_closed_disjoint hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2
      hcore hzt htr hztm Z.toBoundaryZeroDefining hrd hrd4 hrdc hprem hθ
  exact ⟨hHF, hHQ.mono_right hSQ, DifferentialGeometry.Topology.eq_connectedComponentIn_of_closed_split (hcl (Sum.inr i)) hQc
    hHQ (isPreconnected_cuspFront C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore htr hztm
        hrd hrd4 hrdc hprem hθ i) hHF hF hp⟩

theorem cuspFront_component_frontier_remainder (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder
    κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain} (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) (hPe : IsClosed Kc.edgePiece)
    (i : Fin P.cusp.count) (hi : C.toChain.cuspFront i ∩ Bs.source 2 = ∅)
    (hdisk : Disjoint (C.toChain.cuspFront i) Kc.edgePiece) {p : W.Carrier}
    (hp : p ∈ C.toChain.cuspFront i) :
    p ∈ Kc.remainder ∧ C.toChain.cuspFront i = connectedComponentIn (frontier Kc.remainder) p ∧
      Disjoint (C.toChain.cuspFront i) Kc.edgePiece := by
  obtain ⟨Q, hQc, hHQ, -, hHF, hF⟩ := cuspFront_split C hmap hcusp hcircle hedge hslim hrow0 hrow1
      hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ Kc.slimCut i hi
  obtain ⟨hcl, -⟩ := C.faceFront_closed_disjoint hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2
      hcore hzt htr hztm Z.toBoundaryZeroDefining hrd hrd4 hrdc hprem hθ
  have hM₂c : IsClosed Kc.M₂ :=
    isClosed_sdiff_relInterior (BoundaryStage.isClosed_M₁ C.toChain) Kc.piece
  have hRc : IsClosed Kc.remainder := isClosed_sdiff_relInterior hM₂c Kc.edgePiece
  have hHM : C.toChain.cuspFront i ⊆ Kc.M₂ := fun x hx => hM₂c.frontier_subset (hHF hx)
  have hHR : C.toChain.cuspFront i ⊆ Kc.remainder := fun x hx =>
    ⟨hHM hx, fun hxr => Set.disjoint_left.mp hdisk hx
      (DifferentialGeometry.Geometry.Collapse.relInterior_subset_right Kc.M₂ Kc.edgePiece hxr)⟩
  have hHFR : C.toChain.cuspFront i ⊆ frontier Kc.remainder := fun x hx =>
    ⟨subset_closure (hHR hx), fun hxi => (hHF hx).2 (interior_mono sdiff_subset hxi)⟩
  have hFR : frontier Kc.remainder ⊆ C.toChain.cuspFront i ∪ (Q ∪ Kc.edgePiece) := by
    intro x hx
    rcases frontier_remainder_subset hM₂c hPe hx with hx1 | hx2
    · rcases hF hx1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr hx2)
  exact ⟨hHR hp, DifferentialGeometry.Topology.eq_connectedComponentIn_of_closed_split (hcl (Sum.inr i)) (hQc.union hPe)
    (hHQ.union_right hdisk) (isPreconnected_cuspFront C hmap hcusp hcircle hedge hslim hrow0 hrow1
        hrow2 hcore htr hztm hrd hrd4 hrdc hprem hθ i) hHFR hFR hp,
    hdisk⟩

theorem cuspFront_homeomorph_torus (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin P.cusp.count) :
    Nonempty (↥(C.toChain.cuspFront i) ≃ₜ Circle × Circle) := by
  have hcomp := (C.cuspCore_on_boundary_chain_component hmap hcusp hcircle hedge hslim hrow0 hrow1
      hrow2 hcore htr hztm hrd hrd4 hrdc hprem hθ).1 i
  have hfc : C.toChain.cuspFront i ⊆ C.toChain.cuspCore i := by
    have h := hcomp.compact_core.isClosed.frontier_subset
    rw [hcomp.relative_frontier_eq] at h
    exact h
  obtain ⟨cs, hcs⟩ := hcomp.labelled_smooth_product
  let _ := cs
  obtain ⟨-, -, -, D, -, hD1⟩ := hcs
  let one : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let gm : Circle × Circle → W.Carrier := fun t => ((D (t, one) : C.toChain.cuspCore i) :
    W.Carrier)
  have hgc : Continuous gm :=
    continuous_subtype_val.comp (D.continuous.comp (by fun_prop))
  have hgi : Injective gm := fun t t' h => by
    have := D.injective (Subtype.ext h)
    exact (Prod.mk.inj this).1
  have hemb : IsClosedEmbedding gm := hgc.isClosedEmbedding hgi
  have hrange : range gm = C.toChain.cuspFront i := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact (hD1 (t, one)).mpr rfl
    · intro hx
      obtain ⟨p, hp⟩ := D.surjective ⟨x, hfc hx⟩
      have hp' : ((D p : C.toChain.cuspCore i) : W.Carrier) = x := congrArg Subtype.val hp
      have hp1 : (p.2 : ℝ) = 1 := (hD1 p).mp (by rw [hp']; exact hx)
      have hp2 : p.2 = one := Subtype.ext hp1
      refine ⟨p.1, ?_⟩
      change ((D (p.1, one) : C.toChain.cuspCore i) : W.Carrier) = x
      rw [← hp2]
      exact hp'
  exact ⟨((hemb.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hrange)).symm⟩

theorem edgeFaceSet_inter_M₂_subset_frontier (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ
    cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain} (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) (ℓ : Kc.EdgeFaceLabel)
    {p : W.Carrier} (hpM : p ∈ Kc.M₂) (hpℓ : p ∈ Kc.edgeFaceSet ℓ) : p ∈ frontier Kc.M₂ := by
  have hF4c := C.frontier_M₁ hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z
      hrd hrd4 hrdc hprem hθ
  obtain ⟨hG1', hG2', -⟩ := slimCut_faces Z Kc.slimCut
  have hG1 : Kc.piece ∩ Kc.M₂ =
      frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := hG1'
  have hG2 : frontier Kc.M₂ =
      (frontier C.toChain.zeroDomainCuspCoreInteriorComplement \ Kc.piece) ∪
        (frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement) := hG2'
  have hM₁ : p ∈ C.toChain.zeroDomainCuspCoreInteriorComplement := hpM.1
  have hbd : p ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement →
      p ∈ frontier Kc.M₂ := fun hpf => by
    have hpS : p ∉ Kc.piece := fun hS => (hG1.subset ⟨hS, hpM⟩).2 hpf
    rw [hG2]
    exact Or.inl ⟨hpf, hpS⟩
  rcases ℓ with k | i | ⟨j, e⟩
  · exact hbd (hF4c ▸ Or.inl (mem_iUnion.mpr ⟨k, hpℓ⟩))
  · exact hbd (hF4c ▸ Or.inr (mem_iUnion.mpr ⟨i, hpℓ⟩))
  · have hpX : p ∈ Bs.source 2 := hpℓ.1
    have hpy : C.toChain.stageMap 2 p = Kc.arc j (CompactSlimChoice.arcEnd e) :=
      hpℓ.2
    have hend : CompactSlimChoice.arcEnd e ∈ Icc (0 : ℝ) 1 := by
      cases e <;> simp [CompactSlimChoice.arcEnd]
    have hyK : C.toChain.stageMap 2 p ∈ Kc.K₃ := hpy ▸ mem_iUnion.mpr ⟨j, _, hend, rfl⟩
    have hpS : p ∈ Kc.piece := ⟨hpX, hyK, p, ⟨hM₁, hpX⟩, rfl⟩
    have hp1 : p ∈ frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement :=
      hG1.subset ⟨hpS, hpM⟩
    rw [hG2]
    exact Or.inr hp1

theorem horizontalFace_eq_labelled (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain} (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc) :
    Kc.horizontalFace = {p | p ∈ Kc.M₂ ∩ Bs.source 1 ∧
      ∃ ℓ, er.faceFun ℓ (C.toChain.stageMap 1 p) = 0} := by
  have hM₂c : IsClosed Kc.M₂ :=
    isClosed_sdiff_relInterior (BoundaryStage.isClosed_M₁ C.toChain) Kc.piece
  ext p
  constructor
  · intro hp
    exact ⟨⟨hM₂c.frontier_subset hp.1, hp.2⟩, er.face_complete p hp⟩
  · rintro ⟨hpM, ℓ, hℓ⟩
    exact ⟨edgeFaceSet_inter_M₂_subset_frontier C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2
        hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ Kc ℓ hpM.1
      (er.face_label ℓ p hpM hℓ), hpM.2⟩

theorem horizontalFace_saturated (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain} (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc) :
    ∀ p ∈ Kc.horizontalFace, ∀ q ∈ Bs.fibre 1 (C.toChain.stageMap 1 p),
      q ∈ Kc.horizontalFace := by
  intro p hp q hq
  rw [horizontalFace_eq_labelled C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr
      hztm Z hrd hrd4 hrdc hprem hθ Kc er] at hp ⊢
  obtain ⟨⟨hpM, hpX⟩, ℓ, hℓ⟩ := hp
  have hqf : C.toChain.stageMap 1 q = C.toChain.stageMap 1 p := hq.2
  have hqsat : q ∈ Bs.source 1 ∩ C.toChain.stageMap 1 ⁻¹'
      (C.toChain.stageMap 1 '' (Kc.M₂ ∩ Bs.source 1)) := ⟨hq.1, p, ⟨hpM, hpX⟩, hqf.symm⟩
  rw [← er.saturated] at hqsat
  exact ⟨hqsat, ℓ, by rw [hqf]; exact hℓ⟩

theorem cuspFront_disjoint_edgePiece (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs)
    (er : RelativeEdgeRestriction Kc)
    (hVe : Kc.edgePiece ∩ Kc.remainder = Kc.verticalFace)
    (hpart : ∀ x ∈ frontier Kc.M₂, ∃ P : Surface.EmbeddedFacePartition
        ↥(connectedComponentIn (frontier Kc.M₂) x),
      (∀ i, ∃ y ∈ C.toChain.stageMap 1 '' Kc.horizontalFace,
        Subtype.val '' P.disk i = connectedComponentIn (frontier Kc.M₂) x ∩ Bs.fibre 1 y) ∧
      Subtype.val '' (⋃ j, P.piece j) = connectedComponentIn (frontier Kc.M₂) x ∩ Kc.remainder)
    (i : Fin P.cusp.count) (hi : C.toChain.cuspFront i ∩ Bs.source 2 = ∅) :
    Disjoint (C.toChain.cuspFront i) Kc.edgePiece := by
  obtain ⟨p, hp⟩ := (isConnected_cuspFront C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore
      htr hztm hrd hrd4 hrdc hprem hθ i).nonempty
  obtain ⟨hHF, -, hcomp⟩ := cuspFront_component_frontier_M₂ C hmap hcusp hcircle hedge hslim hrow0
      hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ
    Kc.slimCut i hi hp
  obtain ⟨e⟩ := cuspFront_homeomorph_torus C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore
      htr hztm hrd hrd4 hrdc hprem hθ i
  have hY : C.toChain.cuspFront i = connectedComponentIn (frontier Kc.M₂) p := hcomp
  let φ : ↥(connectedComponentIn (frontier Kc.M₂) p) ≃ₜ Circle × Circle :=
    (Homeomorph.setCongr hY.symm).trans e
  have hM₂c : IsClosed Kc.M₂ :=
    isClosed_sdiff_relInterior (BoundaryStage.isClosed_M₁ C.toChain) Kc.piece
  have hsat := horizontalFace_saturated C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt
      htr hztm Z hrd hrd4 hrdc hprem hθ Kc er
  obtain ⟨Pt, -, hpieces⟩ := hpart p (hHF hp)
  have hempty := Surface.component_inter_source_eq_empty_of_torus
    (fib₁ := Bs.fibre 1) (f₂ := C.toChain.stageMap 1) (T := C.toChain.heightRatio) (c := 4 * Δ)
    (X₂ := Bs.source 1) (Bd := frontier Kc.M₂) (Rc := Kc.remainder) (fun _ => rfl)
    (fun q hq z hz hzq => hsat q hq z ⟨hz, hzq⟩)
    (fun q hq => WF.edge_fibre _ (Bs.image_eq 1 ▸ ⟨q, hq.2, rfl⟩))
    (fun q hq hqR => (hVe ▸ (⟨⟨hM₂c.frontier_subset hq.1, hq.2⟩, hqR⟩ :
      q ∈ Kc.edgePiece ∩ Kc.remainder) : q ∈ Kc.verticalFace).2) φ Pt hpieces
  refine Set.disjoint_left.mpr fun x hxH hxP => ?_
  have hxY : x ∈ connectedComponentIn (frontier Kc.M₂) p := hY ▸ hxH
  have : x ∈ connectedComponentIn (frontier Kc.M₂) p ∩ Bs.source 1 := ⟨hxY, hxP.2⟩
  rw [hempty] at this
  exact this

theorem cuspFront_level_data (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin P.cusp.count) :
    ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (P.toBoundaryCollar.coreLevel i
      (chainBoundaryU C.toChain.E i)) ∧
    C.toChain.cuspFront i = {x | P.toBoundaryCollar.coreLevel i
      (chainBoundaryU C.toChain.E i) x = 40} ∧
    ∀ x ∈ C.toChain.cuspFront i, mfderiv W.model 𝓘(ℝ, ℝ)
      (P.toBoundaryCollar.coreLevel i (chainBoundaryU C.toChain.E i)) x ≠ 0 := by
  have hεd := epsBoundary_lt hrd hrdc
  have hBI := (FacesLabelsLayer.BoundaryStageChainWithBounds.augmentedBoundaryCoord_close_to_block C hmap hcusp hcore
      hrd hprem).2.1 3 i
  have hBFM := (FacesLabelsLayer.BoundaryStageChainWithBounds.augmentedBoundaryCoord_snd_eq_one_on_safeBand C hmap
      hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hθ hrd hrd4 hprem).1 3 i
  have hc₃ := C.validity.c_two_lt_one_hundred_thousandth
  have hR := BoundaryCollar.register_R hεd hc₃
  have hu : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (chainBoundaryU C.toChain.E i) :=
    contMDiff_chainBoundaryU (C.stage_smooth hmap hcore htr hztm 3) i
  have heq : C.toChain.cuspFront i = {x | P.toBoundaryCollar.coreLevel i
      (chainBoundaryU C.toChain.E i) x = 40} :=
    P.toBoundaryCollar.cuspFront_eq hεd hBI hBFM
  refine ⟨P.toBoundaryCollar.contMDiff_coreLevel i hu, heq, fun x hx => ?_⟩
  have hx40 : P.toBoundaryCollar.coreLevel i (chainBoundaryU C.toChain.E i) x = 40 := by
    rw [heq] at hx
    exact hx
  exact P.toBoundaryCollar.mfderiv_coreLevel_ne_zero i
    (cuspTolerance_le_thousandth _ _ _) hu (BoundaryStage.c_two_pos C.toChain).le hR
    (fun y _ => (hBI y).1) (derivative_on_boundary_chain C hmap hcore htr hztm i) (le_of_eq hx40)

theorem cuspFront_eq_fibre_of_nonempty_inter_source (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut
    bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain} (WF : BoundarySmoothWholeFiberSpec C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∀ i : Fin P.cusp.count, (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty →
      ∃ y ∈ Bs.base 2, C.toChain.cuspFront i = Bs.fibre 2 y := by
  rintro i ⟨p, hp, hpX⟩
  obtain ⟨hsm, hfeq, hreg⟩ := cuspFront_level_data C hmap hcusp hcircle hedge hslim hrow0 hrow1
      hrow2 hcore htr hztm hrd hrd4 hrdc hprem hθ i
  have hSX : C.toChain.cuspFront i ∩ Bs.source 2 = Bs.source 2 ∩ C.toChain.stageMap 2 ⁻¹'
      (C.toChain.stageMap 2 '' (C.toChain.cuspFront i ∩ Bs.source 2)) := by
    ext q
    constructor
    · rintro ⟨hq, hqX⟩
      exact ⟨hqX, q, ⟨hq, hqX⟩, rfl⟩
    · rintro ⟨hqX, p', ⟨hp', hpX'⟩, hpq⟩
      exact ⟨cuspFront_saturated 2 i hp' hpq.symm, hqX⟩
  have hfibsub := cuspFront_fibre_subset_direct (C := C.toChain) (Bs := Bs) i hp
  obtain ⟨O, hO, hOD⟩ := exists_isOpen_inter_image_eq_singleton WF hsm hpX (cc := 40)
    (fun q hq hqp => by
      have h : q ∈ C.toChain.cuspFront i := hfibsub ⟨hq, hqp⟩
      rw [hfeq] at h
      exact h)
    (fun q hq q' hq' hqq' hq0 => by
      have hqf : q ∈ C.toChain.cuspFront i ∩ Bs.source 2 :=
        ⟨by rw [hfeq]; exact hq0, hq⟩
      have h : q' ∈ C.toChain.cuspFront i ∩ Bs.source 2 := by
        rw [hSX]
        exact ⟨hq', q, hqf, hqq'⟩
      have h' : q' ∈ C.toChain.cuspFront i := h.1
      rw [hfeq] at h'
      exact h')
    (hreg p hp)
  rw [← hfeq] at hOD
  refine ⟨C.toChain.stageMap 2 p, Bs.image_eq 2 ▸ mem_image_of_mem _ hpX, ?_⟩
  exact DifferentialGeometry.Topology.eq_fiber_of_isPreconnected_of_isolated
    (C.toChain.stageMap 2) (Bs.source 2) (C.toChain.cuspFront i)
    (C.toChain.stageMap 2 '' (C.toChain.cuspFront i ∩ Bs.source 2))
    (Bs.isOpen_source 2 (by decide)) (BoundaryStage.continuousOn_stageMap C.toChain 2)
    (isPreconnected_cuspFront C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore htr hztm hrd
        hrd4 hrdc hprem hθ i) hSX ⟨O, hO, hOD⟩
    (Bs.proper 2 {C.toChain.stageMap 2 p}
      (singleton_subset_iff.mpr (Bs.image_eq 2 ▸ mem_image_of_mem _ hpX)) isCompact_singleton)
    ⟨p, hpX, rfl⟩

theorem cuspFace (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) (hPe : IsClosed Kc.edgePiece)
    (hdisk : ∀ i : Fin P.cusp.count, C.toChain.cuspFront i ∩ Bs.source 2 = ∅ →
      Disjoint (C.toChain.cuspFront i) Kc.edgePiece) :
    ∀ i : Fin P.cusp.count,
      (∃ y ∈ Bs.base 2, C.toChain.cuspFront i = Bs.fibre 2 y ∧
        C.toChain.cuspFront i ⊆ Kc.piece) ∨
      (∃ x ∈ Kc.remainder, C.toChain.cuspFront i =
          connectedComponentIn (frontier Kc.remainder) x ∧
        Disjoint (C.toChain.cuspFront i) Kc.edgePiece) := by
  intro i
  by_cases h : (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty
  · left
    obtain ⟨y, hyB, hfib⟩ := cuspFront_eq_fibre_of_nonempty_inter_source C hmap hcusp hcircle hedge
        hslim hrow0 hrow1 hrow2 hcore htr hztm WF hrd hrd4 hrdc hprem hθ i h
    refine ⟨y, hyB, hfib, ?_⟩
    obtain ⟨p, hp, hpX⟩ := h
    have hF := C.frontier_M₁ hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z
        hrd hrd4 hrdc hprem hθ
    have hHf : C.toChain.cuspFront i ⊆
        frontier C.toChain.zeroDomainCuspCoreInteriorComplement := fun x hx =>
      hF ▸ Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
    have hpy : C.toChain.stageMap 2 p = y := by
      have hp' : p ∈ Bs.fibre 2 y := hfib ▸ hp
      exact hp'.2
    have hpM : p ∈ C.toChain.zeroDomainCuspCoreInteriorComplement :=
      (BoundaryStage.isClosed_M₁ C.toChain).frontier_subset (hHf hp)
    have hyK : y ∈ Kc.K₃ := by
      have h := Kc.slimCut.faces_subset ⟨p, ⟨hHf hp, hpX⟩, hpy⟩
      obtain ⟨-, O, -, hyO, hOK⟩ := mem_relInterior_iff.mp h
      exact hOK ⟨hyO, (Bs.image_eq 2 ▸ ⟨p, hpX, hpy⟩ : y ∈ Bs.base 2)⟩
    have hyD : y ∈ Bs.slimBaseDomain := ⟨p, ⟨hpM, hpX⟩, hpy⟩
    intro q hq
    have hq' : q ∈ Bs.fibre 2 y := hfib ▸ hq
    exact ⟨hq'.1, by rw [mem_preimage, hq'.2]; exact ⟨hyK, hyD⟩⟩
  · right
    have hi : C.toChain.cuspFront i ∩ Bs.source 2 = ∅ := not_nonempty_iff_eq_empty.mp h
    obtain ⟨p, hp⟩ := (isConnected_cuspFront C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2
        hcore htr hztm hrd hrd4 hrdc hprem hθ i).nonempty
    obtain ⟨hpR, hcomp, hd⟩ := cuspFront_component_frontier_remainder C hmap hcusp hcircle hedge
        hslim hrow0 hrow1 hrow2 hcore hzt htr hztm Z hrd hrd4 hrdc hprem hθ
      Kc hPe i hi (hdisk i hi) hp
    exact ⟨p, hpR, hcomp, hd⟩

theorem rim_region (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (h0 : Φ.stageTags 0 = Finset.univ)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (h1 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 1)
    (h2 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 2)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (j : EdgeIdx (M := M) (Bscale := Bscale) (F := F)) {q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace M.metric; dist q j.1 < 100 * Δ * Bscale.rho j.1)
    (hη : |edgeEta M Bscale F j.1 q| < 401 / 100 * Δ)
    (ht : edgeHeightRaw M Bscale F q < 401 / 100 * Δ)
    (hT : C.toChain.heightRatio q.val = 4 * Δ) :
    ENNReal.ofReal 4 ≤ distanceToBoundary W g q.val ∧
      q ∈ CoreLayer1.edgeRegion (M := M) (Bscale := Bscale) (F := F) j ∧
      39 / 10 * Δ < edgeHeightRaw M Bscale F q ∧ edgeHeightRaw M Bscale F q < 41 / 10 * Δ ∧
      |C.toChain.height q.val - BoundaryStage.edgeSmoothing (M := M) (Bscale := Bscale)
        (F := F) q| < c 2 * Bscale.rho q.val ∧
      99 / 100 < Bscale.rho q.val / Bscale.rho j.1 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  obtain ⟨hΛ, hΔ0, -, -, hΔΛ, hV, hβ1, hb, -, hΔ1, hLΛ, -⟩ := C.std
  have hj : j.1 ∈ F.edgeB.centres := (Set.Finite.mem_toFinset _).mp j.2
  have hj10 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
    lt_trans (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by norm_num, by norm_num⟩)
      (F.edgeB.centres_subset hj)
  have hD4 := four_lt_distanceToBoundary_of_dist_lt hV hβ1 hb hΔ0.le htr hj10
    (C := 100 * Δ) (by positivity) (by linarith) hd
  have hrj := Bscale.rho_pos j.1
  have hρ99 : 99 / 100 < Bscale.rho q.val / Bscale.rho j.1 := by
    have h := abs_rho_sub_le_of_dist_lt hΛ hΔ1 hV hβ1 hb (fun j hj => (htr j hj).2) hj10
      (r := 100 * Δ) (by positivity) (by linarith) hd
    have hh1 := (abs_le.mp h).1
    rw [lt_div_iff₀ hrj]
    nlinarith [mul_pos hΔ0 hrj, mul_nonneg hΛ (mul_pos hΔ0 hrj).le]
  have hsb := FacesLabelsLayer.BoundaryStageChainWithBounds.scaleBlend_bounds C hmap h0 hcore h1 h2 htr hztm
  have hs := (hsb.2 q.val).2.1
  have hκ : 0 ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ :=
    mul_nonneg (by linarith [hsb.1]) hΛ
  have hAF := FacesLabelsLayer.BoundaryStageChainWithBounds.stage_error_lt C hmap hcore 2 q.val
  have hAerr : |C.toChain.height q.val -
      heightCoord M Bscale F P (boundaryOriginalMap P M Bscale F q.val)| <
      c 2 * Bscale.rho q.val := by
    have hh1 := CoreLayer1.abs_heightFun_le (P := P)
      (C.toChain.E q.val - boundaryOriginalMap P M Bscale F q.val)
    rw [map_sub] at hh1
    exact hh1.trans_lt hAF
  have hAP := CoreLayer1.heightCoord_boundaryOriginalMap_le (P := P) (M := M) (Bscale :=
      Bscale)
    (F := F) q
  have hη8 : |edgeEta M Bscale F j.1 q| < 8 * Δ := by linarith
  have hAFeq : 3 / 10 * Δ ≤ BoundaryStage.edgeSmoothing (M := M) (Bscale := Bscale)
        (F := F) q / Bscale.rho q.val →
      heightCoord M Bscale F P (boundaryOriginalMap P M Bscale F q.val) =
        BoundaryStage.edgeSmoothing (M := M) (Bscale := Bscale) (F := F) q := fun h3 => by
    have hm := BoundaryStage.edgeBMarker_eq_one hΔ0 j q hd hη8 h3 (by linarith)
    rw [CoreLayer1.heightCoord_boundaryOriginalMap, hm, one_mul]
    rfl
  have hPnn : 0 ≤ BoundaryStage.edgeSmoothing (M := M) (Bscale := Bscale) (F := F) q :=
    F.edgeB.smoothing_nonneg q
  obtain ⟨h39, h41, hAP'⟩ := rim_t_bounds hrj hρ99 hs hAP hAerr hAFeq hPnn ht hΔ1 hκ hC hc hT
  rw [← CoreLayer1.edgeHeightRaw_eq] at h39 h41
  have hreg : q ∈ CoreLayer1.edgeRegion (M := M) (Bscale := Bscale) (F := F) j :=
    ⟨mem_ball.mpr hd, hη8, by linarith, by linarith⟩
  exact ⟨hD4.le, hreg, h39, h41, hAP', hρ99⟩

theorem rim_mem_source_zero (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (h0 : Φ.stageTags 0 = Finset.univ)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (h1 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 1)
    (h2 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 2)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    (h3βc : 3 * βc ≤ β 2) (hβ2 : β 2 < 1) (hγ : 0 ≤ γ)
    (hγ34 : γ ≤ 3 / 4) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (Bs : Bases C.toChain) {p : W.Carrier} (hp : p ∈ Bs.source 1)
    (hT : C.toChain.heightRatio p = 4 * Δ) : p ∈ Bs.source 0 := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  obtain ⟨-, hΔ0, -⟩ := C.std
  obtain ⟨q, rfl, j, hj, hd, hη, ht⟩ := Bs.edge_localization p hp
  have hjB : j ∈ F.edgeB.centres := hj
  obtain ⟨-, -, h39, h41, -, -⟩ :=
    rim_region C hmap h0 hcore h1 h2 htr hztm hc hC ⟨j, (Set.Finite.mem_toFinset _).mpr hjB⟩ hd hη
        ht hT
  have hηj : edgeEta M Bscale F j q = F.edgeB.coordOfMem j hjB q := by
    unfold edgeEta
    rw [dite_eq_left hjB]
  have hηc : |F.edgeB.coordOfMem j hjB q| ≤ 10 * Δ := by
    rw [← hηj]
    linarith
  have hraw : edgeHeightRaw M Bscale F q = F.edgeB.smoothing q / Bscale.rho q.val := rfl
  obtain ⟨-, a, ha, -, hqa, hca, -⟩ := F.edgeB_collar_coveredByCircle h3βc hβ2 hγ hjB
    hd hηc (by rw [← hraw]; linarith) (by rw [← hraw]; linarith)
  refine Bs.circle_original_subset q a ha (by linarith [Bscale.rho_pos a]) ?_
  have hηa : circleEta M Bscale F a q = (let c := F.circle.chart a ha
      letI := (inducedMetricSpace M.metric).rescale (Bscale.rho a)⁻¹
        (inv_pos.mpr (Bscale.rho_pos a))
      c.coord) q := by
    unfold circleEta
    rw [dite_eq_left ha]
  rw [hηa]
  have h27 : 2 * (1 + γ) ≤ 7 / 2 := by linarith
  exact (lt_of_lt_of_le hca h27).le

theorem wholeDiskBoundary_eq_wholeCircleFiber (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder
    κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (h0 : Φ.stageTags 0 = Finset.univ)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (h1 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 1)
    (h2 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 2)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    (h3βc : 3 * βc ≤ β 2) (hβ2 : β 2 < 1)
    (hγ : 0 ≤ γ) (hγ34 : γ ≤ 3 / 4) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    {Bs : Bases C.toChain} (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) :
    ∀ y ∈ Bs.base 1, ∀ p ∈ Bs.fibre 1 y, C.toChain.heightRatio p = 4 * Δ →
      p ∈ Bs.source 0 ∧
        Bs.fibre 1 y ∩ {q | C.toChain.heightRatio q = 4 * Δ} =
          Bs.fibre 0 (C.toChain.stageMap 0 p) :=
  WF.diskRim_of_rim_subset_source h0 fun _ _ _ hp hT =>
    rim_mem_source_zero C hmap h0 hcore h1 h2 htr hztm h3βc hβ2 hγ hγ34 hc hC Bs hp.1 hT

theorem cuspFnLink (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin P.cusp.count) :
    ∃ near : TopologicalSpace.Opens W.Carrier,
      (near : Set W.Carrier) ⊆ W.interior ∧
      ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ (fun x => chainBoundaryU C.toChain.E i x -
        40 * chainBoundaryV C.toChain.E i x) near ∧
      (∀ x ∈ near, chainBoundaryU C.toChain.E i x -
          40 * chainBoundaryV C.toChain.E i x = 0 →
        mfderiv W.model 𝓘(ℝ, ℝ) (fun x => chainBoundaryU C.toChain.E i x -
          40 * chainBoundaryV C.toChain.E i x) x ≠ 0) ∧
      C.toChain.cuspFront i = {x | x ∈ near ∧ chainBoundaryU C.toChain.E i x -
        40 * chainBoundaryV C.toChain.E i x = 0} ∧
      C.toChain.cuspCore i ∩ near = {x | x ∈ near ∧ chainBoundaryU C.toChain.E i x -
        40 * chainBoundaryV C.toChain.E i x ≤ 0} := by
  have hεd := epsBoundary_lt hrd hrdc
  have hBI := (FacesLabelsLayer.BoundaryStageChainWithBounds.augmentedBoundaryCoord_close_to_block C hmap hcusp hcore
      hrd hprem).2.1 3
  have hBFM := (FacesLabelsLayer.BoundaryStageChainWithBounds.augmentedBoundaryCoord_snd_eq_one_on_safeBand C hmap
      hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hθ hrd hrd4 hprem).1 3
  have hspec := C.coreSpec_on_chain hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore htr hztm
      hrd hrd4 hrdc hprem hθ
  let PB := P.toBoundaryCollar
  let u := chainBoundaryU C.toChain.E
  let v := chainBoundaryV C.toChain.E
  have hu : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (u i) :=
    contMDiff_chainBoundaryU (C.stage_smooth hmap hcore htr hztm 3) i
  have hη : Continuous (PB.height i) := (PB.contMDiff_height i).continuous
  have hcoreEq : C.toChain.cuspCore i = {x | PB.coreLevel i (u i) x ≤ 40} :=
    PB.cuspCore_eq hεd (hBI i) (hBFM i)
  let N : Set W.Carrier := (W.interior : Set W.Carrier) ∩ (PB.coreStrip i ∩
    ({x | 79 / 2 < PB.height i x} ∩ {x | PB.height i x < 81 / 2})) ∩ interior {x | v i x = 1}
  have hNo : IsOpen N := (W.interior.isOpen.inter ((PB.isOpen_coreStrip i).inter
    ((isOpen_lt continuous_const hη).inter (isOpen_lt hη continuous_const)))).inter isOpen_interior
  have hNv : ∀ x ∈ N, v i x = 1 := fun x hx => by
    have h : x ∈ {x | v i x = 1} := interior_subset hx.2
    exact h
  have hNG : ∀ x ∈ N, PB.coreLevel i (u i) x = u i x := fun x hx => by
    rw [PB.coreLevel_eq_on_strip i (u i) hx.1.2.1,
      coreCutoff_eq_one hx.1.2.2.1.le hx.1.2.2.2.le]
    ring
  have hfN : ∀ x ∈ C.toChain.cuspFront i, x ∈ N := fun x hx => by
    have hint := (PB.mem_strip_of_mem_front hεd (hBI i) hx).2
    have hstrip := (PB.mem_strip_of_mem_front hεd (hBI i) hx).1
    have hloc := (hspec.front_localization i x hx).2
    have hv := hspec.marker_eq_one_near_front i x hx
    refine ⟨⟨(mem_pieceInterior_of_isInteriorPoint hint).2, hstrip, ?_, ?_⟩,
      mem_interior_iff_mem_nhds.mpr hv⟩
    · have := (abs_lt.mp hloc).1
      change 79 / 2 < PB.height i x
      linarith
    · have := (abs_lt.mp hloc).2
      change PB.height i x < 81 / 2
      linarith
  have hfront_def : ∀ x, x ∈ C.toChain.cuspFront i ↔ (9 / 10 : ℝ) ≤ v i x ∧
      u i x = 40 * v i x := fun x => Iff.rfl
  refine ⟨⟨N, hNo⟩, fun x hx => hx.1.1, ?_, ?_, ?_, ?_⟩
  · exact (hu.sub (contMDiff_const.mul contMDiff_const)).contMDiffOn.congr fun x hx => by
      change u i x - 40 * v i x = u i x - 40 * 1
      rw [hNv x hx]
  · intro x hx hx0
    have hx0' : u i x - 40 * v i x = 0 := hx0
    have hxF : x ∈ C.toChain.cuspFront i := by
      rw [hfront_def, hNv x hx]
      rw [hNv x hx] at hx0'
      exact ⟨by norm_num, by linarith⟩
    exact hspec.defining_differential_ne_zero i x hxF
  · ext x
    constructor
    · intro hx
      refine ⟨hfN x hx, ?_⟩
      have h := (hfront_def x).mp hx
      change u i x - 40 * v i x = 0
      linarith [h.2]
    · rintro ⟨hxN, hx0⟩
      rw [hfront_def, hNv x hxN]
      change u i x - 40 * v i x = 0 at hx0
      rw [hNv x hxN] at hx0
      exact ⟨by norm_num, by linarith⟩
  · ext x
    constructor
    · rintro ⟨hxC, hxN⟩
      refine ⟨hxN, ?_⟩
      have hG : PB.coreLevel i (u i) x ≤ 40 := by
        rw [hcoreEq] at hxC
        exact hxC
      change u i x - 40 * v i x ≤ 0
      rw [hNv x hxN, ← hNG x hxN]
      linarith
    · rintro ⟨hxN, hx0⟩
      refine ⟨?_, hxN⟩
      rw [hcoreEq]
      change PB.coreLevel i (u i) x ≤ 40
      change u i x - 40 * v i x ≤ 0 at hx0
      rw [hNv x hxN] at hx0
      rw [hNG x hxN]
      linarith

theorem labelled_product_embedding_on_chain (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ
    cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∀ i : Fin P.cusp.count,
      ∃ cs : ChartedSpace (EuclideanHalfSpace 3) (C.toChain.cuspCore i),
      letI := cs
      IsManifold (𝓡∂ 3) ∞ (C.toChain.cuspCore i) ∧
      ContMDiff (𝓡∂ 3) W.model ∞ (fun y : C.toChain.cuspCore i => (y : W.Carrier)) ∧
      (∀ y : C.toChain.cuspCore i, (𝓡∂ 3).IsBoundaryPoint y ↔
        ((y : W.Carrier) ∈ P.cusp.component i ∨
          (y : W.Carrier) ∈ C.toChain.cuspFront i)) ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Topology.Torus × Icc (0 : ℝ) 1)
          (C.toChain.cuspCore i) ∞,
        (∀ p, (D p : W.Carrier) ∈ P.cusp.component i ↔ (p.2 : ℝ) = 0) ∧
        (∀ p, (D p : W.Carrier) ∈ C.toChain.cuspFront i ↔ (p.2 : ℝ) = 1) ∧
        IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ (fun p => (D p : W.Carrier)) :=
  fun i =>
    P.toBoundaryCollar.cuspCore_labelled_product_embedding (b := i)
      (u := chainBoundaryU C.toChain.E) (v := chainBoundaryV C.toChain.E)
      (cuspTolerance_le_thousandth _ _ _)
      (contMDiff_chainBoundaryU (C.stage_smooth hmap hcore htr hztm 3) i)
      (epsBoundary_lt hrd hrdc) (BoundaryStage.c_two_pos C.toChain).le
      (BoundaryCollar.register_R (epsBoundary_lt hrd hrdc)
        C.validity.c_two_lt_one_hundred_thousandth)
      ((FacesLabelsLayer.BoundaryStageChainWithBounds.augmentedBoundaryCoord_close_to_block C hmap hcusp hcore hrd
          hprem).2.1 3 i)
          ((FacesLabelsLayer.BoundaryStageChainWithBounds.augmentedBoundaryCoord_snd_eq_one_on_safeBand C hmap hcusp
          hcircle hedge hslim hrow0 hrow1 hrow2 hcore hθ hrd hrd4 hprem).1 3 i)
      (derivative_on_boundary_chain C hmap hcore htr hztm i)

theorem cuspPieceEmb_of_same_product (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin P.cusp.count)
    (hE : ∃ cs : ChartedSpace (EuclideanHalfSpace 3) (C.toChain.cuspCore i),
      letI := cs
      IsManifold (𝓡∂ 3) ∞ (C.toChain.cuspCore i) ∧
      ContMDiff (𝓡∂ 3) W.model ∞ (fun y : C.toChain.cuspCore i => (y : W.Carrier)) ∧
      (∀ y : C.toChain.cuspCore i, (𝓡∂ 3).IsBoundaryPoint y ↔
        ((y : W.Carrier) ∈ P.cusp.component i ∨
          (y : W.Carrier) ∈ C.toChain.cuspFront i)) ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Torus × Icc (0 : ℝ) 1)
          (C.toChain.cuspCore i) ∞,
        (∀ p, (D p : W.Carrier) ∈ P.cusp.component i ↔ (p.2 : ℝ) = 0) ∧
        (∀ p, (D p : W.Carrier) ∈ C.toChain.cuspFront i ↔ (p.2 : ℝ) = 1) ∧
        IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ (fun p => (D p : W.Carrier))) :
    ∃ (Pe : PieceEmbedding W)
      (prod : (Torus × Icc (0 : ℝ) 1) ≃ₘ⟮torusModel.prod (𝓡∂ 1), 𝓡∂ 3⟯ Pe.Piece),
      range Pe.map = C.toChain.cuspCore i ∧
      (range fun t : Torus => Pe.map (prod (t, iccEnd false))) = P.cusp.component i ∧
      (range fun t : Torus => Pe.map (prod (t, iccEnd true))) = C.toChain.cuspFront i ∧
      IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ (fun p => Pe.map (prod p)) ∧
      ∃ F0 F1 : ModelBoundaryFace Pe,
        F1.1 = range (fun t : Torus => prod (t, iccEnd true)) ∧
        F0.1 = range (fun t : Torus => prod (t, iccEnd false)) ∧
        ∀ F : ModelBoundaryFace Pe, F = F1 ∨ F = F0 := by
  obtain ⟨cs, hman, hval, hbd, D, hD0, hD1, hemb⟩ := hE
  let _ := cs
  have hcomp := (C.cuspCore_on_boundary_chain_component hmap hcusp hcircle hedge hslim hrow0 hrow1
      hrow2 hcore htr hztm hrd hrd4 hrdc hprem hθ).1 i
  have hX : IsCompact (C.toChain.cuspCore i) := hcomp.compact_core
  obtain ⟨F0, F1, hF1, hF0, hall⟩ := exists_modelFaces_of_product hX D hval hemb hbd hD0 hD1
  have hcompSub : P.cusp.component i ⊆ C.toChain.cuspCore i := by
    intro x hx
    rw [← hcomp.boundary_label] at hx
    exact hx.1
  have hfrontSub : C.toChain.cuspFront i ⊆ C.toChain.cuspCore i := by
    have h := hX.isClosed.frontier_subset
    have hf : frontier (C.toChain.cuspCore i) = C.toChain.cuspFront i :=
      hcomp.relative_frontier_eq
    rw [hf] at h
    exact h
  refine ⟨pieceOfProduct hX D hval hemb, D, ?_, ?_, ?_, hemb, F0, F1, hF1, hF0, hall⟩
  · exact Subtype.range_coe
  · exact range_end_of_product D _ hcompSub (fun p => by rw [hD0 p, iccEnd_false_val])
  · exact range_end_of_product D _ hfrontSub (fun p => by rw [hD1 p, iccEnd_true_val])

theorem exists_cuspExit (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ (Et : Geometrization.GraphPresentation.BoundaryTori W P.cusp.count) (cc : CuspCores W Et),
      (∀ i, range (Et.torusMap i) = P.cusp.component i) ∧
      ∀ i, range (cc.piece i).map = C.toChain.cuspCore i ∧
        (range fun t => (cc.piece i).map (cc.product i (t, iccEnd true))) =
          C.toChain.cuspFront i ∧
        ∀ x ∈ cc.near i, cc.cuspFn i x =
          chainBoundaryU C.toChain.E i x - 40 * chainBoundaryV C.toChain.E i x := by
  have hspec := C.coreSpec_on_chain hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore htr hztm
      hrd hrd4 hrdc hprem hθ
  have hE := labelled_product_embedding_on_chain C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2
      hcore htr hztm hrd hrd4 hrdc hprem hθ
  have hpt := fun i => cuspPieceEmb_of_same_product C hmap hcusp hcircle hedge hslim hrow0 hrow1
      hrow2 hcore htr hztm hrd hrd4 hrdc hprem hθ i (hE i)
  choose piece product hrange hend0 hend1 hemb hfaces using hpt
  choose F0 F1 hF1 hF0 hFall using hfaces
  have hfn := fun i => cuspFnLink C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore htr hztm
      hrd hrd4 hrdc hprem hθ i
  choose near hnear hsm hreg hfront hnearEq using hfn
  have hdisj : Pairwise fun i j => Disjoint (range (piece i).map) (range (piece j).map) :=
    fun i j hij => by
      change Disjoint (range (piece i).map) (range (piece j).map)
      rw [hrange, hrange]
      exact hspec.pairwise_disjoint i j hij
  have hbd : ∀ i t, W.model.IsBoundaryPoint ((piece i).map (product i (t, iccEnd false))) := by
    intro i t
    have hmem : (piece i).map (product i (t, iccEnd false)) ∈ P.cusp.component i := by
      rw [← hend0 i]
      exact ⟨t, rfl⟩
    have hb : (piece i).map (product i (t, iccEnd false)) ∈ W.model.boundary W.Carrier := by
      rw [← P.cusp.covers]
      exact mem_iUnion.mpr ⟨i, hmem⟩
    exact hb
  obtain ⟨Et, hext, hown, hclos⟩ := boundaryTori_of_pieces W piece product hemb hbd hdisj
  refine ⟨Et, { ports := ?_
                piece := piece
                product := product
                external_end := hext
                collar_owned := hown
                collar_closure_off := hclos
                disjoint := hdisj
                cuspFn := fun i x => chainBoundaryU C.toChain.E i x -
                  40 * chainBoundaryV C.toChain.E i x
                near := near
                near_interior := hnear
                fn_smooth := hsm
                fn_regular := hreg
                internal_eq := fun i => by rw [hend1 i]; exact hfront i
                near_eq := fun i => by rw [hrange i]; exact hnearEq i
                internalModelFace := F1
                internalModelFace_eq := hF1
                externalModelFace := F0
                externalModelFace_eq := hF0
                modelFace_cases := hFall }, ?_, fun i => ⟨hrange i, hend1 i, fun _ _ => rfl⟩⟩
  · rw [← P.cusp.covers]
    ext x
    simp only [Geometrization.GraphPresentation.BoundaryTori.image, mem_iUnion]
    constructor
    · rintro ⟨i, hx⟩
      rw [← hend0 i] at hx
      obtain ⟨t, rfl⟩ := hx
      exact ⟨i, t, (hext i t).symm⟩
    · rintro ⟨i, t, ht⟩
      refine ⟨i, ?_⟩
      rw [← hend0 i, ← ht]
      exact ⟨t, hext i t⟩
  · intro i
    rw [← hend0 i]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, hext i t⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, (hext i t).symm⟩

theorem exists_zeroCuspExit_of_selectedSmoothCores (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut
    bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (Q : ∀ k : ZeroIdx (M := M) (Bscale := Bscale) (F := F),
      SelectedSmoothCore.{0, 0} {q : W.pieceInterior ⊤ | zeroRadial M Bscale F k q ≤ 2 / 5})
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    Nonempty (BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) := by
  obtain ⟨zero, σ, hz⟩ := exists_zeroDomains dec.zero Q
  obtain ⟨Et, cc, hEt, hcc⟩ := exists_cuspExit C hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2
      hcore htr hztm hrd hrd4 hrdc hprem hθ
  exact ⟨⟨Et, hEt, zero, ⟨σ, fun k => ⟨(hz k).1, (hz k).2.1⟩⟩, cc, hcc⟩⟩

theorem boundary_rows_of_smoothDecomposition (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ
    cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (Q : ∀ k : ZeroIdx (M := M) (Bscale := Bscale) (F := F),
      SelectedSmoothCore.{0, 0} {q : W.pieceInterior ⊤ | zeroRadial M Bscale F k q ≤ 2 / 5})
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    (hlift : ∀ zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec,
      ∃ X : BoundaryLandingExitsOfBufferedDecomposition C.toChain dec, X.zc = zc) :
    ∃ Et : Geometrization.GraphPresentation.BoundaryTori W P.cusp.count,
      (∀ i, range (Et.torusMap i) = P.cusp.component i) ∧
      ∃ Rw : Rows W Et, BoundaryRowsLinkSourceBufferedFive C.toChain dec Et Rw := by
  obtain ⟨zc⟩ := exists_zeroCuspExit_of_selectedSmoothCores C hmap hcusp hcircle hedge hslim hrow0
      hrow1 hrow2 hcore htr hztm dec Q hrd hrd4 hrdc hprem hθ
  obtain ⟨X, -⟩ := hlift zc
  exact boundary_rows_of_decomposition74b_of_exits C.toChain dec geom X



end DifferentialGeometry.Geometry.Collapse.BoundaryStage
