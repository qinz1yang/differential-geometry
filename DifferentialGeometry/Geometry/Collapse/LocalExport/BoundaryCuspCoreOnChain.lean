module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainEDerivative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageChainZeroDomains
public import DifferentialGeometry.Geometry.Manifold.MFDeriv.Contraction

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

section Generic

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem abs_chainBoundaryUContinuousLinearMap_le (b : κ) (w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) :
    |chainBoundaryUContinuousLinearMap (ι := ι) b w| ≤ ‖w‖ := by
  rw [← Real.norm_eq_abs]
  calc ‖chainBoundaryUContinuousLinearMap (ι := ι) b w‖ = ‖(w (Sum.inr b)).fst 0‖ := rfl
    _ ≤ ‖(w (Sum.inr b)).fst‖ := PiLp.norm_apply_le _ 0
    _ ≤ ‖w (Sum.inr b)‖ := WithLp.norm_fst_le (x := w (Sum.inr b))
    _ ≤ ‖w‖ := PiLp.norm_apply_le _ _

theorem abs_mvfderiv_chainBoundaryU_sub_le {E' H' M : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H' M] {E F : M → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)} {η : M → ℝ} {x : M}
    (b : κ) (hE : MDifferentiableAt I 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) E x)
    (hF : MDifferentiableAt I 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) F x)
    (hη : ∀ᶠ y in 𝓝 x, (augmentedBoundaryCoord b (F y)).1 = η y) (v : TangentSpace I x) :
    |mvfderiv I (fun y => chainBoundaryU E b y - η y) x v| ≤
      ‖mvfderiv I E x v - mvfderiv I F x v‖ := by
  have hL : ‖chainBoundaryUContinuousLinearMap (ι := ι) b‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro w
    rw [Real.norm_eq_abs, one_mul]
    exact abs_chainBoundaryUContinuousLinearMap_le b w
  have hLfun : ∀ y, chainBoundaryUContinuousLinearMap (ι := ι) b (E y) =
      chainBoundaryU E b y := fun y => rfl
  have hfun : (fun y => chainBoundaryUContinuousLinearMap (ι := ι) b (E y) - η y) =
      fun y => chainBoundaryU E b y - η y := by
    funext y
    rw [hLfun]
  simpa [hfun] using
    DifferentialGeometry.Geometry.Manifold.abs_mvfderiv_sub_le_of_eventuallyEq
      (I := I) (L := chainBoundaryUContinuousLinearMap (ι := ι) b) hL hE hF hη v

theorem epsBoundary_lt {c₂ rd : ℝ} (hrd : 0 < rd) (hrdc : 20 * (c₂ + 1) * rd < 1 / 1000000) :
    20 * c₂ * rd < 1 / 1000000 := by
  have h : 20 * (c₂ + 1) * rd = 20 * c₂ * rd + 20 * rd := by ring
  linarith only [h, hrdc, hrd]

end Generic

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem on_boundary_chain {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2) :
    (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier), 20 * rd < S.rho p →
      augmentedBoundaryCoord i (C.toChain.stage k p) = (0, 0) ∧
        S.boundaryCollar.toBoundaryCollar.block i p = (0, 0)) ∧
    (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      ‖S.boundaryBlockCLM i (C.toChain.stage k p) -
          S.boundaryBlockCLM i (S.boundaryOriginalMap p)‖ < 20 * c 2 * rd) ∧
    ∀ (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) (C.toChain.E p),
      ‖S.boundaryBlockCLM i z - S.boundaryBlockCLM i (S.boundaryOriginalMap p)‖ <
        20 * c 2 * rd := by
  obtain ⟨hΛ, -, -, -, -, -, -, -, -, hΔ, hΛΔ, -⟩ := C.std
  have hB := C.toChain.boundary_block_norm_lt
    (fun st => (actualSlots_stageCore S st).superset) hrd hprem hΛ hΔ hΛΔ
  refine ⟨(C.augmentedBoundaryCoord_close_to_block hrd hprem).1, fun k i p => ?_, fun i p z hz => ?_⟩
  · rw [← map_sub]
    exact hB k i p
  · rw [segment_eq_image'] at hz
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
    have h3 : ‖S.boundaryBlockCLM i (C.toChain.E p - S.boundaryOriginalMap p)‖ <
        20 * c 2 * rd := hB 3 i p
    rw [map_add, add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    calc t * ‖S.boundaryBlockCLM i (C.toChain.E p - S.boundaryOriginalMap p)‖ ≤
          1 * ‖S.boundaryBlockCLM i (C.toChain.E p - S.boundaryOriginalMap p)‖ :=
        mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
      _ < 20 * c 2 * rd := by rw [one_mul]; exact h3

theorem scalar_on_boundary_chain {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2) :
    ∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      |(augmentedBoundaryCoord i (C.toChain.stage k p)).1 -
          (S.boundaryCollar.toBoundaryCollar.block i p).1| < 20 * c 2 * rd ∧
      |(augmentedBoundaryCoord i (C.toChain.stage k p)).2 -
          (S.boundaryCollar.toBoundaryCollar.block i p).2| < 20 * c 2 * rd :=
  (C.augmentedBoundaryCoord_close_to_block hrd hprem).2.1

theorem derivative_on_boundary_chain :
    ∀ (i : Fin S.boundaryCollar.cusp.count), ∀ x ∈ S.boundaryCollar.toBoundaryCollar.collarBand i,
      38 ≤ S.boundaryCollar.toBoundaryCollar.height i x →
      S.boundaryCollar.toBoundaryCollar.height i x ≤ 42 →
      ∀ v : TangentSpace W.model x,
        |mvfderiv W.model (fun y => chainBoundaryU C.toChain.E i y -
            S.boundaryCollar.toBoundaryCollar.height i y) x v| ≤ c 2 * Real.sqrt (g.inner x v v) := by
  intro i x hx h38 h42 v
  have hO : IsOpen (S.boundaryCollar.toBoundaryCollar.collarBand i ∩
      {y | 32 < S.boundaryCollar.toBoundaryCollar.height i y ∧
        S.boundaryCollar.toBoundaryCollar.height i y < 78}) :=
    (S.boundaryCollar.toBoundaryCollar.isOpen_collarBand i).inter
      ((isOpen_lt continuous_const
        (S.boundaryCollar.toBoundaryCollar.contMDiff_height i).continuous).inter
      (isOpen_lt (S.boundaryCollar.toBoundaryCollar.contMDiff_height i).continuous
        continuous_const))
  have hη : ∀ᶠ y in 𝓝 x, (augmentedBoundaryCoord i (S.boundaryOriginalMap y)).1 =
      S.boundaryCollar.toBoundaryCollar.height i y := by
    filter_upwards [hO.mem_nhds ⟨hx, by linarith, by linarith⟩] with y hy
    rw [S.toBoundarySupplyCore.augmentedBoundaryCoord_boundaryOriginalMap y i,
      S.boundaryCollar.toBoundaryCollar.block_eq_of_mem_safeBand i
        ⟨hy.1, hy.2.1.le, hy.2.2.le⟩]
  obtain ⟨hΛ, hΔ, hμ, hτ, hΔΛ, hV, hβ1, hb0, he, -⟩ := C.std
  have hEd := (C.stage_smooth 3).mdifferentiableAt (x := x) (by simp)
  have hFd := (S.boundaryOriginalMap_smooth hΛ hΔ hμ hτ hΔΛ hV hβ1 hb0 he).mdifferentiableAt
    (x := x) (by simp)
  obtain ⟨Hd, hHd, hder⟩ := C.stage_derivative_lt 2
  exact (abs_mvfderiv_chainBoundaryU_sub_le i hEd hFd hη v).trans
    ((hder x v).trans (mul_le_mul_of_nonneg_right hHd.le (Real.sqrt_nonneg _)))

theorem marker_on_boundary_chain {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count),
      ∀ p ∈ S.boundaryCollar.toBoundaryCollar.safeBand i,
        (augmentedBoundaryCoord i (C.toChain.stage k p)).2 = 1) ∧
    ∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count),
      ∀ p ∈ interior (S.boundaryCollar.toBoundaryCollar.safeBand i),
        mvfderiv W.model (fun y => (augmentedBoundaryCoord i (C.toChain.stage k y)).2) p =
          0 := by
  have h1 := (C.augmentedBoundaryCoord_snd_eq_one_on_safeBand hθ hrd hrd4 hprem).1
  refine ⟨h1, fun k i p hp => ?_⟩
  have heq : (fun y => (augmentedBoundaryCoord i (C.toChain.stage k y)).2) =ᶠ[𝓝 p]
      fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_interior.mem_nhds hp] with y hy
    exact h1 k i y (interior_subset hy)
  rw [show mvfderiv W.model (fun y => (augmentedBoundaryCoord i (C.toChain.stage k y)).2) p =
      mvfderiv W.model (fun _ => (1 : ℝ)) p from
        ContinuousLinearMap.ext (fun v => DifferentialGeometry.Analysis.mvfderiv_congr heq v),
    mvfderiv_const]

theorem cuspCore_on_boundary_chain_component {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    (∀ i, S.boundaryCollar.toBoundaryCollar.BoundaryCuspCoreComponent
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E) i) ∧
      BoundaryCollar.BoundaryGeometricOutput S.boundaryCollar.toBoundaryCollar
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)
        S.toBoundarySupplyCore.zeroBall :=
  C.toChain.row_chain
    (fun i => contMDiff_chainBoundaryU (C.stage_smooth 3) i)
    (epsBoundary_lt hrd hrdc) C.toChain.c_two_pos.le C.validity.c_two_lt_one_hundred_thousandth
    ((C.augmentedBoundaryCoord_close_to_block hrd hprem).2.1 3) ((C.augmentedBoundaryCoord_snd_eq_one_on_safeBand hθ hrd hrd4 hprem).1 3)
    C.derivative_on_boundary_chain

theorem cuspCore_on_boundary_chain_output {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    BoundaryCollar.BoundaryGeometricOutput S.boundaryCollar.toBoundaryCollar
      (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)
      S.toBoundarySupplyCore.zeroBall :=
  (C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ).2

theorem coreSpec_on_chain {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    BoundaryCollar.BoundaryCuspCoreSpec S.boundaryCollar.toBoundaryCollar
      (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)
      S.toBoundarySupplyCore.zeroBall := by
  have hsep := DP.toBoundaryAugmentedData.separated
  exact S.boundaryCollar.toBoundaryCollar.boundaryCuspCoreSpec
    (cuspTolerance_le_thousandth _ _ _)
    (fun i => contMDiff_chainBoundaryU (C.stage_smooth 3) i)
    (epsBoundary_lt hrd hrdc) C.toChain.c_two_pos.le C.validity.c_two_lt_one_hundred_thousandth
    ((C.augmentedBoundaryCoord_close_to_block hrd hprem).2.1 3) ((C.augmentedBoundaryCoord_snd_eq_one_on_safeBand hθ hrd hrd4 hprem).1 3)
    C.derivative_on_boundary_chain (fun i j hij => (hsep.1 i j hij).1)
    S.toBoundarySupplyCore.zeroBall (fun z i => hsep.2.1 z.1 z.2 i)

theorem cuspCore_row {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ((∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier), 20 * rd < S.rho p →
      augmentedBoundaryCoord i (C.toChain.stage k p) = (0, 0) ∧
        S.boundaryCollar.toBoundaryCollar.block i p = (0, 0)) ∧
    (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      ‖S.boundaryBlockCLM i (C.toChain.stage k p) -
          S.boundaryBlockCLM i (S.boundaryOriginalMap p)‖ < 20 * c 2 * rd) ∧
    ∀ (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) (C.toChain.E p),
      ‖S.boundaryBlockCLM i z - S.boundaryBlockCLM i (S.boundaryOriginalMap p)‖ <
        20 * c 2 * rd) ∧
    (∀ (i : Fin S.boundaryCollar.cusp.count), ∀ x ∈ S.boundaryCollar.toBoundaryCollar.collarBand i,
      38 ≤ S.boundaryCollar.toBoundaryCollar.height i x →
      S.boundaryCollar.toBoundaryCollar.height i x ≤ 42 →
      ∀ v : TangentSpace W.model x,
        |mvfderiv W.model (fun y => chainBoundaryU C.toChain.E i y -
            S.boundaryCollar.toBoundaryCollar.height i y) x v| ≤
          c 2 * Real.sqrt (g.inner x v v)) ∧
    ((∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count),
      ∀ p ∈ S.boundaryCollar.toBoundaryCollar.safeBand i,
        (augmentedBoundaryCoord i (C.toChain.stage k p)).2 = 1) ∧
    ∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count),
      ∀ p ∈ interior (S.boundaryCollar.toBoundaryCollar.safeBand i),
        mvfderiv W.model (fun y => (augmentedBoundaryCoord i (C.toChain.stage k y)).2) p =
          0) ∧
    (∀ i, S.boundaryCollar.toBoundaryCollar.BoundaryCuspCoreComponent
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E) i) ∧
      BoundaryCollar.BoundaryGeometricOutput S.boundaryCollar.toBoundaryCollar
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)
        S.toBoundarySupplyCore.zeroBall :=
  ⟨C.on_boundary_chain hrd hprem, C.derivative_on_boundary_chain,
    C.marker_on_boundary_chain hrd hrd4 hprem hθ,
    C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
