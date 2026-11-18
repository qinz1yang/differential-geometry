module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesEdgeParentData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimChart
public import DifferentialGeometry.Topology.Fibration.ProductChartLocalRecord
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.BoundarySlimFibreLevel
public import DifferentialGeometry.Analysis.Calculus.ImplicitFunction.LocalRecord

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology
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

attribute [local instance] interiorCharted interiorManifold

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

theorem slim_chart_of_embedding (hc : c 2 < 1 / 1000) (hK : 5 ≤ K)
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

theorem slim_chart (hc : c 2 < 1 / 1000) (hK : 5 ≤ K)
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

end DifferentialGeometry.Geometry.Collapse
