module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesEdgeParentData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimChart
public import DifferentialGeometry.Topology.Fibration.ProductChartLocalRecord
public import DifferentialGeometry.Analysis.Calculus.ImplicitFunction.LocalRecord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.Arctan
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceCarrierNoncompact
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimSurfaceFactor
public import DifferentialGeometry.Geometry.Metric.Splitting.SplittingRegularity
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Order.ENatWithTop
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactorGeometry
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullbackOne
public import DifferentialGeometry.Geometry.Collapse.OrientedModelGeometry
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRegionalSlimValue
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimFibreStandardType
public import DifferentialGeometry.Topology.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface.SlimFibreDiffeomorph
public import DifferentialGeometry.Geometry.Collapse.Fibration.OriginalSlabs
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimLevelChain
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimLevelStandard
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFibreConnected
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimFibreLevel
public import DifferentialGeometry.Topology.Connected.LocallyConstant

open DifferentialGeometry.Geometry.Collapse

public section
section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β₁ Δ σs : ℝ} {K : ℕ} {j : X}

namespace SlimCentreOn

theorem _root_.DifferentialGeometry.Geometry.Collapse.SlimCentreOn.standard_level_embedding (c : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j)
    (hK : 5 ≤ K) (hΔ : 1 ≤ Δ) (oM : DifferentialGeometry.ManifoldOrientation (𝓡 3) X 3) :
    (∀ a : ℝ, |a| < 905 * 10 ^ 3 * Δ → ∃ e : ClosureSphere.{0} → X,
      IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, E3) ∞ e ∧
        range e = {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧ c.coord x = a}) ∨
    (∀ a : ℝ, |a| < 905 * 10 ^ 3 * Δ → ∃ e : Topology.Torus → X,
      IsSmoothEmbedding torusModel 𝓘(ℝ, E3) ∞ e ∧
        range e = {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧ c.coord x = a}) := by
  have hr := hρ j
  have hball1e6 : @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)).toPseudoMetricSpace j (10 ^ 6 * Δ) =
      @ball X mX.toPseudoMetricSpace j ((10 ^ 6 * Δ) * ρ j) := by
    have h := MetricSpace.rescale_ball (m := mX) (ρ j)⁻¹ (inv_pos.mpr hr) j ((10 ^ 6 * Δ) * ρ j)
    have hrad : (ρ j)⁻¹ * ((10 ^ 6 * Δ) * ρ j) = (10 ^ 6 * Δ) := by field_simp
    simpa [hrad] using h
  have hset : ∀ a : ℝ, {x | x ∈ @ball X (mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)).toPseudoMetricSpace
      j (10 ^ 6 * Δ) ∧ c.coord x = a} =
        {x | x ∈ ball j (10 ^ 6 * Δ * ρ j) ∧ c.coord x = a} := by
    intro a
    ext x
    exact and_congr_left' (Set.ext_iff.mp hball1e6 x)
  let P := c.zeroLevelChart
  let PM := c.model
  let iZ := c.instZ
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr hr)
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr hr)
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hr) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr hr)
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr hr)).mpr hMc
  obtain ⟨Q⟩ := SlimProductModel.nonempty_slimSurfaceFactor_of_oriented_source hK hΔ PM oM
  rcases P.toSlimChart.exists_standard_level_embedding.{0} hK hΔ PM Q with h | h
  · refine Or.inl fun a ha => ?_
    obtain ⟨e, he, hre⟩ := h a ha
    exact ⟨e, he, hre.trans (hset a)⟩
  · refine Or.inr fun a ha => ?_
    obtain ⟨e, he, hre⟩ := h a ha
    exact ⟨e, he, hre.trans (hset a)⟩

end SlimCentreOn

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

end
end

section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.slim_original_standard (hK : 5 ≤ K) (j : S.SlimIdx) :
    (∀ a : ℝ, |a| < 4 * (10 ^ 5 * Δ) → ∃ e₀ : ClosureSphere.{0} → W.pieceInterior ⊤,
      IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₀ ∧
        range e₀ = {y | y ∈ S.slimY j ∧ S.slimEta j.1 y = a}) ∨
    (∀ a : ℝ, |a| < 4 * (10 ^ 5 * Δ) → ∃ e₀ : Topology.Torus → W.pieceInterior ⊤,
      IsSmoothEmbedding torusModel (𝓡 3) ∞ e₀ ∧
        range e₀ = {y | y ∈ S.slimY j ∧ S.slimEta j.1 y = a}) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  obtain ⟨-, hΔ, -, -, -, -, -, -, -, h1Δ, -⟩ := C.std
  have hj : j.1 ∈ S.family.slim.centres := (Set.Finite.mem_toFinset _).mp j.2
  have e := S.slimEta_eq_coord_fun j
  have hset : ∀ a : ℝ, |a| < 4 * (10 ^ 5 * Δ) →
      {x | x ∈ ball j.1 (10 ^ 6 * Δ * S.rho j.1) ∧
        (S.family.slim.centre j.1 hj).coord x = a} =
      {y | y ∈ S.slimY j ∧ S.slimEta j.1 y = a} := by
    intro a ha
    ext x
    constructor
    · rintro ⟨hx, hxa⟩
      have hxa' : S.slimEta j.1 x = a := (congrFun e x).trans hxa
      refine ⟨⟨by rw [show (10 : ℝ) ^ 6 = 1000000 by norm_num] at hx; exact hx, ?_⟩, hxa'⟩
      rw [hxa']
      linarith only [ha, hΔ]
    · rintro ⟨⟨hx, -⟩, hxa⟩
      exact ⟨by rw [Metric.mem_ball, show (10 : ℝ) ^ 6 = 1000000 by norm_num]; exact hx,
        (congrFun e x).symm.trans hxa⟩
  have h4 : 4 * (10 ^ 5 * Δ) ≤ 905 * 10 ^ 3 * Δ := by nlinarith only [hΔ]
  rcases (S.family.slim.centre j.1 hj).standard_level_embedding hK h1Δ oM with h | h
  · refine Or.inl fun a ha => ?_
    obtain ⟨e₀, he₀, hr⟩ := h a (ha.trans_le h4)
    exact ⟨e₀, he₀, hr.trans (hset a ha)⟩
  · refine Or.inr fun a ha => ?_
    obtain ⟨e₀, he₀, hr⟩ := h a (ha.trans_le h4)
    exact ⟨e₀, he₀, hr.trans (hset a ha)⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

end
end

section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.slim_level_standard (hc : c 2 < 1 / 1000) (hK : 5 ≤ K) (j : S.SlimIdx) :
    (∀ a : ℝ, |a| < 4 * (10 ^ 5 * Δ) → ∃ ψ : ClosureSphere.{0} → W.pieceInterior ⊤,
      IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ψ ∧
        range ψ = {q | q ∈ S.slimY j ∧
          S.slimKappa j (C.toChain.stageMap 2 q.val) = a}) ∨
    (∀ a : ℝ, |a| < 4 * (10 ^ 5 * Δ) → ∃ ψ : Topology.Torus → W.pieceInterior ⊤,
      IsSmoothEmbedding torusModel (𝓡 3) ∞ ψ ∧
        range ψ = {q | q ∈ S.slimY j ∧
          S.slimKappa j (C.toChain.stageMap 2 q.val) = a}) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have : LocallyCompactSpace (W.pieceInterior ⊤) :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  obtain ⟨-, hΔ, -, -, -, -, -, -, -, h1Δ, -⟩ := C.std
  have hj : j.1 ∈ S.family.slim.centres := (Set.Finite.mem_toFinset _).mp j.2
  obtain ⟨H, hH0, hH1, hder⟩ := C.exists_slimKappa_comp_stageMap_deriv_close hc
  have hU := S.isOpen_slimY j
  have h56 : ∀ y ∈ S.slimY j, |S.slimEta j.1 y| < 6 * (10 ^ 5 * Δ) := fun y hy => by
    have := hy.2
    nlinarith
  have hη : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S.slimEta j.1) (S.slimY j) := by
    rw [S.slimEta_eq_coord_fun j]
    refine (S.family.slim.centre j.1 hj).contMDiffOn_coord.mono fun q hq => ?_
    have h := hq.1
    convert h using 2
    norm_num
  have hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun q : W.pieceInterior ⊤ => S.slimKappa j (C.toChain.stageMap 2 q.val))
      (S.slimY j) := (C.slim_adjusted_contMDiff j).contMDiffOn
  have hℓ : (1 : ℝ) ≤ 10 ^ 5 * Δ := by nlinarith
  have hgη : ∀ y ∈ S.slimY j,
      ‖S.slimKappa j (C.toChain.stageMap 2 y.val) - S.slimEta j.1 y‖ < 1 / 800 :=
    fun y hy => by
      rw [Real.norm_eq_abs]
      exact C.slim_value_close hc j hy.1 (h56 y hy)
  have hright : ∀ y ∈ S.slimY j, ∃ R : ℝ →L[ℝ] E3,
      (show E3 →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (S.slimEta j.1) y).comp R =
        ContinuousLinearMap.id ℝ ℝ ∧
        ∀ w, (fun (q : W.pieceInterior ⊤) (v : E3) =>
          (S.rho j.1)⁻¹ * Real.sqrt (S.completion.metric.inner q v v)) y (R w) ≤ 4 / 3 * ‖w‖ :=
    fun y hy => C.slim_right_inverse j hy.1 (h56 y hy)
  have hDg : ∀ y ∈ S.slimY j, ∀ v : E3,
      ‖(show E3 →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ)
          (fun q : W.pieceInterior ⊤ => S.slimKappa j (C.toChain.stageMap 2 q.val)) y) v -
        (show E3 →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (S.slimEta j.1) y) v‖ ≤
        H * (fun (q : W.pieceInterior ⊤) (v : E3) =>
          (S.rho j.1)⁻¹ * Real.sqrt (S.completion.metric.inner q v v)) y v :=
    fun y hy v => hder j hy.1 (h56 y hy) v
  have hQ := C.slim_slab_compact j
  have hcK : H * (4 / 3) < 1 := by linarith
  rcases C.slim_original_standard hK j with h | h
  · refine Or.inl fun a ha => ?_
    obtain ⟨e₀, he₀, hr⟩ := h a ha
    exact exists_embedding_adjusted_level (by simp) hU hη hg hℓ
      (by rw [Real.norm_eq_abs]; exact ha) hgη _ hH0 hcK hright hDg hQ (𝓡 2) e₀ he₀ hr
  · refine Or.inr fun a ha => ?_
    obtain ⟨e₀, he₀, hr⟩ := h a ha
    exact exists_embedding_adjusted_level (by simp) hU hη hg hℓ
      (by rw [Real.norm_eq_abs]; exact ha) hgη _ hH0 hcK hright hDg hQ torusModel e₀ he₀ hr

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

end
end

section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

end BoundarySupplyCore

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.slim_level_isPreconnected (hc : c 2 < 1 / 1000) (hK : 5 ≤ K) (j : S.SlimIdx)
    {a : ℝ} (ha : |a| < 4 * (10 ^ 5 * Δ)) :
    IsPreconnected {q | q ∈ S.slimY j ∧
      S.slimKappa j (C.toChain.stageMap 2 q.val) = a} := by
  rcases C.slim_level_standard hc hK j with h | h
  · obtain ⟨ψ, hψ, hr⟩ := h a ha
    rw [← hr]
    exact isPreconnected_range hψ.contMDiff.continuous
  · obtain ⟨ψ, hψ, hr⟩ := h a ha
    rw [← hr]
    exact isPreconnected_range hψ.contMDiff.continuous

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.slim_native_const (hc : c 2 < 1 / 1000) (hK : 5 ≤ K)
    (O : CloudManifold (gafStageDim 2) Kj (Ξ 2) (cw 2)
      ((actualSlots S).stageCloud 2) ((actualSlots S).stageCloudEnlarged 2)
      (DP.stageRadius 2 (Sg 2)) (DP.stagePlane 2))
    (hO : C.toChain.slot 2 = .active O) (j : S.SlimIdx) {a : ℝ}
    (ha : |a| < 4 * (10 ^ 5 * Δ)) :
    ∀ x ∈ {q | q ∈ S.slimY j ∧ S.slimKappa j (C.toChain.stageMap 2 q.val) = a},
      ∀ x' ∈ {q | q ∈ S.slimY j ∧ S.slimKappa j (C.toChain.stageMap 2 q.val) = a},
        C.toChain.nativeStageMap 2 x.val = C.toChain.nativeStageMap 2 x'.val := by
  obtain ⟨-, hΔ, -⟩ := C.std
  have hL := C.slim_level_isPreconnected hc hK j ha
  have hh : ContinuousOn (fun q : W.pieceInterior ⊤ => C.toChain.nativeStageMap 2 q.val)
      {q | q ∈ S.slimY j ∧ S.slimKappa j (C.toChain.stageMap 2 q.val) = a} :=
    ((C.continuous_native 2).comp continuous_subtype_val).continuousOn
  have h56 : ∀ y ∈ S.slimY j, |S.slimEta j.1 y| < 6 * (10 ^ 5 * Δ) := fun y hy => by
    linarith only [hy.2, hΔ]
  refine isConstant_of_isPreconnected_of_locallyInjOn hL hh (Zs := O.zeroSet) ?_ (S.slimKappa1 j)
    (c := realToFin1 a) ?_ ?_
  · rintro q ⟨hq, -⟩
    exact C.toChain.native_scope 2 O hO q.val
      (C.slim_plateau_cutoff j hq.1 (h56 q hq))
  · rintro q ⟨-, hqa⟩
    exact congrArg realToFin1 hqa
  · rintro q ⟨hq, -⟩
    obtain ⟨V, δ, ζ, hV, hmem, -, -, -, hl⟩ := C.slim_localInverse O hO j hq.1 (h56 q hq)
    exact ⟨V, hV, hmem, fun w hw w' hw' heq =>
      (hl w hw).2.symm.trans ((congrArg ζ heq).trans (hl w' hw').2)⟩

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.slim_fibre_eq_level (hc : c 2 < 1 / 1000) (hK : 5 ≤ K) (j : S.SlimIdx)
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.baseSet 2)
    (hyj : y ∈ ratioPiece (S.slimKappa j) (S.slimMarker j) (S.rho j.1)
      (10 ^ 5 * Δ)) :
    {x : W.pieceInterior ⊤ | x.val ∈ C.baseSource 2 ∧ C.toChain.stageMap 2 x.val = y} =
      {x | x ∈ S.slimY j ∧
        S.slimKappa j (C.toChain.stageMap 2 x.val) = S.slimKappa j y} := by
  obtain ⟨p₀, hp₀, hfp₀⟩ := hy
  obtain ⟨O, hO⟩ := C.exists_active_of_source 2 hp₀
  have hpiece₀ : C.toChain.stageMap 2 p₀ ∈
      ratioPiece (S.slimKappa j) (S.slimMarker j) (S.rho j.1) (10 ^ 5 * Δ) :=
    hfp₀.symm ▸ hyj
  have ha : |S.slimKappa j y| < 4 * (10 ^ 5 * Δ) :=
    hfp₀ ▸ C.slim_norm_kappa_lt j hpiece₀
  obtain ⟨q₀, hq₀, hq₀Y⟩ := C.slim_mem_Y_of_piece j hpiece₀
  have hq₀y : C.toChain.stageMap 2 q₀.val = y :=
    (congrArg (C.toChain.stageMap 2) hq₀).trans hfp₀
  have hq₀L : q₀ ∈ {x : W.pieceInterior ⊤ | x ∈ S.slimY j ∧
      S.slimKappa j (C.toChain.stageMap 2 x.val) = S.slimKappa j y} :=
    ⟨hq₀Y, congrArg (S.slimKappa j) hq₀y⟩
  apply Set.ext
  intro x
  constructor
  · rintro ⟨-, hxy⟩
    have hpiece : C.toChain.stageMap 2 x.val ∈
        ratioPiece (S.slimKappa j) (S.slimMarker j) (S.rho j.1) (10 ^ 5 * Δ) :=
      hxy.symm ▸ hyj
    obtain ⟨q, hq, hqY⟩ := C.slim_mem_Y_of_piece j hpiece
    have hqx : q = x := Subtype.ext hq
    exact ⟨hqx ▸ hqY, congrArg (S.slimKappa j) hxy⟩
  · intro hx
    have hconst := C.slim_native_const hc hK O hO j ha x hx q₀ hq₀L
    have hxy : C.toChain.stageMap 2 x.val = y := calc
      C.toChain.stageMap 2 x.val = _ := C.toChain.factor 2 x.val
      _ = _ := congrArg _ hconst
      _ = C.toChain.stageMap 2 q₀.val := (C.toChain.factor 2 q₀.val).symm
      _ = y := hq₀y
    refine ⟨⟨?_, fun h => absurd h (by decide)⟩, hxy⟩
    exact (hfp₀.trans hxy.symm) ▸ hp₀.1

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

end
end


set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.slim_chart_of_embedding (hc : c 2 < 1 / 1000) (hK : 5 ≤ K)
    {EF HF : Type} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
    [TopologicalSpace HF] (IF : ModelWithCorners ℝ EF HF) [IF.Boundaryless]
    {P : Type} [TopologicalSpace P] [ChartedSpace HF P] [IsManifold IF ∞ P]
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.baseSet 2) (j : S.SlimIdx)
    (hyj : y ∈ ratioPiece (S.slimKappa j) (S.slimMarker j) (S.rho j.1)
      (10 ^ 5 * Δ))
    (ψ : P → W.pieceInterior ⊤) (hψ : IsSmoothEmbedding IF (𝓡 3) ∞ ψ)
    (hψr : range ψ = {q | q ∈ S.slimY j ∧
      S.slimKappa j (C.toChain.stageMap 2 q.val) = S.slimKappa j y}) :
    SmoothProductChartAt W.model IF (F := P) 1 (C.toChain.stageMap 2)
      (C.baseSource 2) (C.baseSet 2) y := by
  have : LocallyCompactSpace (W.pieceInterior ⊤) :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  have hy' := hy
  obtain ⟨p₀, hp₀, hfp₀⟩ := hy'
  have hj : C.toChain.stageMap 2 p₀ ∈
      ratioPiece (S.slimKappa j) (S.slimMarker j) (S.rho j.1) (10 ^ 5 * Δ) := by
    rw [hfp₀]; exact hyj
  obtain ⟨q₀, hq₀, hq₀Y⟩ := C.slim_mem_Y_of_piece j hj
  have hq₀X : q₀.val ∈ C.baseSource 2 := hq₀ ▸ hp₀
  obtain ⟨O, hO⟩ := C.exists_active_of_source 2 hp₀
  have h56 : |S.slimEta j.1 q₀| < 6 * (10 ^ 5 * Δ) := by
    linarith only [hq₀Y.2, abs_nonneg (S.slimEta j.1 q₀)]
  obtain ⟨V, δ, ζ, hV, hmem, hδ, hζs, -, hl⟩ := C.slim_localInverse O hO j hq₀Y.1 h56
  have hq₀piece : C.toChain.stageMap 2 q₀.val ∈
      ratioPiece (S.slimKappa j) (S.slimMarker j) (S.rho j.1) (10 ^ 5 * Δ) := by
    rw [hq₀]; exact hj
  have hmap := DifferentialGeometry.Topology.map_nhds_eq_of_mfderiv_surjective_at
    (((C.slim_adjusted1_contMDiff j) q₀).of_le (by simp))
    (C.slim_submersion_interior j q₀ hq₀piece)
  obtain ⟨σ₀, Mk, Dset, hMk, hDo, hyMk, -, hσs, hσb, hσc⟩ :=
    DifferentialGeometry.Analysis.exists_localRecord (N := W.pieceInterior ⊤) continuous_subtype_val
      C.isOpen_slim_source_interior (C.continuous_native 2) (Zs := O.zeroSet)
      (fun p hp => C.toChain.native_scope 2 O hO p (C.baseSource_plateau 2 hp))
      (S.slimKappa1 j) (fun _ => rfl)
      (fun p _ => C.toChain.later_contDiffAt 2 p)
      Topology.IsEmbedding.subtypeVal hq₀X hV hmem hδ hζs (fun w hw => (hl w hw).2) hmap
  have hB : C.baseSet 2 = (fun x => x) ''
      (C.toChain.nativeStageMap 2 '' C.baseSource 2) := C.baseSet_eq_later_native 2
  have hy0 : C.toChain.nativeStageMap 2 q₀.val = y := by
    change C.toChain.stageMap 2 q₀.val = y
    rw [hq₀, hfp₀]
  have hyMk' : y ∈ Mk := hy0 ▸ hyMk
  have hfib := C.slim_fibre_eq_level hc hK j hy hyj
  have hXι : C.baseSource 2 ⊆ range (Subtype.val : W.pieceInterior ⊤ → W.Carrier) := by
    intro p hp
    obtain ⟨j', q, hq, -, -⟩ := C.slim_source_loc hp
    exact ⟨q, hq⟩
  have hprop := C.proper_of_source_eq C.baseSource C.baseSet
    (C.baseSource_eq_preimage (by decide)) C.baseSource_one_eq_preimage
    (C.baseSource_eq_preimage (by decide)) 2
  exact smoothProductChartAt_of_localRecord (by norm_num) (by simp) IF
    Subtype.val (isSmoothEmbedding_val_interior W) (isInteriorPoint_val_interior W)
    (C.toChain.stageMap 2) (C.baseSource 2) (C.baseSet 2) (S.slimKappa1 j) σ₀
    (C.baseSet 2) Mk univ
    (ratioPiece (S.slimKappa j) (S.slimMarker j) (S.rho j.1) (10 ^ 5 * Δ))
    hDo (inter_univ _).symm isOpen_univ hMk (isOpen_ratioPiece _ _ _ _) hσs
    (fun b hb => hB ▸ hσb b hb) (fun y' hy' => hσc y' (hB ▸ hy'))
    hXι rfl C.isOpen_slim_source_interior
    ((C.continuous_stageMap 2).comp continuous_subtype_val)
    (C.slim_adjusted1_contMDiff j)
    (fun x _ _ hxP => C.slim_submersion_interior j x hxP) hprop hy hyMk' hyj ψ hψ
    (hψr.trans hfib.symm)

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.slim_chart (hc : c 2 < 1 / 1000) (hK : 5 ≤ K)
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.baseSet 2) :
    SmoothProductChartAt W.model (𝓡 2) (F := ClosureSphere.{0}) 1 (C.toChain.stageMap 2)
        (C.baseSource 2) (C.baseSet 2) y ∨
      SmoothProductChartAt W.model ((𝓡 1).prod (𝓡 1)) (F := Circle × Circle) 1
        (C.toChain.stageMap 2) (C.baseSource 2) (C.baseSet 2) y := by
  have hy' := hy
  obtain ⟨p₀, hp₀, hfp₀⟩ := hy'
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp₀.1
  have hyj : y ∈ ratioPiece (S.slimKappa j) (S.slimMarker j) (S.rho j.1)
      (10 ^ 5 * Δ) := hfp₀ ▸ hj
  have ha : |S.slimKappa j y| < 4 * (10 ^ 5 * Δ) := by
    have h := C.slim_norm_kappa_lt j hj
    rwa [hfp₀] at h
  rcases C.slim_level_standard hc hK j with h | h
  · obtain ⟨ψ, hψ, hψr⟩ := h _ ha
    exact Or.inl (C.slim_chart_of_embedding hc hK (𝓡 2) hy j hyj ψ hψ hψr)
  · obtain ⟨ψ, hψ, hψr⟩ := h _ ha
    exact Or.inr (C.slim_chart_of_embedding hc hK torusModel hy j hyj ψ hψ hψr)

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport
