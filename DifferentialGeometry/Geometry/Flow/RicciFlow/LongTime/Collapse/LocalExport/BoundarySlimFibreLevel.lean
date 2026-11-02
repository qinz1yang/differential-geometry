import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCircleFibreLevel
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimLevelAdjusted
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimFibreLevel
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.BoundarySlimLevelAdjusted

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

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

theorem slim_level_isPreconnected (hc : c 2 < 1 / 1000) (hK : 5 ≤ K) (j : S.SlimIdx)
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

theorem slim_native_const (hc : c 2 < 1 / 1000) (hK : 5 ≤ K)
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
  refine eqOn_of_isPreconnected_of_locInjOn hL hh (Zs := O.zeroSet) ?_ (S.slimKappa1 j)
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

theorem slim_fibre_eq_level (hc : c 2 < 1 / 1000) (hK : 5 ≤ K) (j : S.SlimIdx)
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

end DifferentialGeometry.Geometry.Collapse
