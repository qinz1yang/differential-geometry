module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCircleFibreLevel
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorCompletion
public import DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryProductChartCircle
public import DifferentialGeometry.Topology.Manifold.OneManifold.CircleConsequences
public import DifferentialGeometry.Topology.Fibration.ProductChartLocalRecord
public import DifferentialGeometry.Analysis.Calculus.ImplicitFunction.LocalRecord

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology.Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [local instance] interiorCharted interiorManifold

variable (W : CompactCarrier.{0})

theorem isInteriorPoint_val_interior (x : W.pieceInterior ⊤) :
    W.model.IsInteriorPoint (x.val : W.Carrier) := by
  have hx : x.val ∈ W.model.interior W.Carrier := by
    rw [← DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top W]
    exact x.property
  exact hx

theorem isSmoothEmbedding_val_interior :
    IsSmoothEmbedding (𝓡 3) W.model ∞ (Subtype.val : W.pieceInterior ⊤ → W.Carrier) := by
  have hloc := isLocalDiffeomorph_pieceInterior_val W ⊤
  refine isSmoothEmbedding_of_injective_mfderiv_of_interior
    (by simp) hloc.contMDiff Topology.IsEmbedding.subtypeVal (fun x => ?_)
    (fun x => isInteriorPoint_val_interior W x)
  have hinv := (hloc x).isInvertible_mfderiv (by simp)
  obtain ⟨e, he⟩ := hinv
  rw [← he]
  exact e.injective

end DifferentialGeometry.Geometry.Collapse

end

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open scoped ENNReal
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

omit [ConnectedSpace W.Carrier] in
theorem surjective_mfderiv_comp_val {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : W.Carrier → F} (q : W.pieceInterior ⊤) (hf : MDifferentiableAt W.model 𝓘(ℝ, F) f q.val)
    (hs : Surjective (mfderiv W.model 𝓘(ℝ, F) f q.val)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, F) (fun x : W.pieceInterior ⊤ => f x.val) q) := by
  intro v
  obtain ⟨w, hw⟩ := hs v
  obtain ⟨u, rfl⟩ := exists_mfderiv_val_eq q w
  exact ⟨u, (mvfderiv_comp_val W f q hf u).trans hw⟩

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem circle_submersion_interior (hβ : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2)
    (j : S.CircleIdx) (x : W.pieceInterior ⊤)
    (hx : C.toChain.stageMap 0 x.val ∈
      ratioPiece (S.circleKappa j) (S.circleMarker j) (S.rho j.1) 1) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ²)
      (fun x : W.pieceInterior ⊤ => S.circleKappa j (C.toChain.stageMap 0 x.val)) x) := by
  obtain ⟨q, hq, hd, hη⟩ := C.circle_loc j hx
  have hqx : q = x := Subtype.ext hq
  subst hqx
  have hfd : MDifferentiableAt W.model 𝓘(ℝ, ℝ²)
      (fun p => S.circleKappa j (C.toChain.stageMap 0 p)) q.val :=
    ((S.circleKappa j).comp ((actualSlots S).stageProj 0)).differentiableAt
      |>.comp_mdifferentiableAt (((C.stage_smooth 3) q.val).mdifferentiableAt (by simp))
  exact surjective_mfderiv_comp_val q hfd
    (C.submersion_circle hβ hγ j hd (by linarith))

theorem isOpen_circle_source_interior :
    IsOpen ((Subtype.val : W.pieceInterior ⊤ → W.Carrier) ⁻¹' C.baseSource 0) := by
  have h : IsOpen (C.baseSource 0) := by
    rw [C.baseSource_zero_eq]
    exact (S.isOpen_ratioSet 0).preimage (C.continuous_stageMap 0)
  exact h.preimage continuous_subtype_val

theorem circle_chart (hc : c 2 < 1 / 1000) (hβ : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2)
    (hd : γ + β 2 < 1 / 10) {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.baseSet 0) :
    SmoothProductChartAt W.model (𝓡 1) (F := Circle) 2 (C.toChain.stageMap 0)
      (C.baseSource 0) (C.baseSet 0) y := by
  have : LocallyCompactSpace (W.pieceInterior ⊤) :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  obtain ⟨p₀, hp₀, hfp₀⟩ := hy
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp₀.1
  have hyj : y ∈ ratioPiece (S.circleKappa j) (S.circleMarker j) (S.rho j.1) 1 :=
    hfp₀ ▸ hj
  obtain ⟨q₀, hq₀, hq₀Y⟩ := C.circle_mem_Y_of_piece j hj
  have hq₀X : q₀.val ∈ C.baseSource 0 := hq₀ ▸ hp₀
  obtain ⟨O, hO⟩ := C.exists_active_of_source 0 hp₀
  obtain ⟨V, δ, ζ, hV, hmem, hδ, hζs, -, hl⟩ :=
    C.circle_localInverse hβ hγ O hO j hq₀Y.1 (by linarith [hq₀Y.2])
  have hfun : (fun x : W.pieceInterior ⊤ =>
      S.circleKappa j (C.toChain.nativeStageMap 0 x.val)) =
      fun x => S.circleKappa j (C.toChain.stageMap 0 x.val) :=
    funext fun x => (congrFun (C.circle_kappa_eq j) x.val).symm
  have hq₀piece : C.toChain.stageMap 0 q₀.val ∈
      ratioPiece (S.circleKappa j) (S.circleMarker j) (S.rho j.1) 1 := by
    rw [hq₀]; exact hj
  have hmap₀ := DifferentialGeometry.Topology.map_nhds_eq_of_mfderiv_surjective_at
    (((C.circle_adjusted_contMDiff j) q₀).of_le (by simp))
    (C.circle_submersion_interior hβ hγ j q₀ hq₀piece)
  have hmap : map (fun x : W.pieceInterior ⊤ =>
      S.circleKappa j (C.toChain.nativeStageMap 0 x.val)) (𝓝 q₀) =
      𝓝 (S.circleKappa j (C.toChain.nativeStageMap 0 q₀.val)) := by
    rw [hfun, (congrFun (C.circle_kappa_eq j) q₀.val).symm]
    exact hmap₀
  obtain ⟨σ₀, Mk, Dset, hMk, hDo, hyMk, -, hσs, hσb, hσc⟩ :=
    DifferentialGeometry.Analysis.exists_localRecord (N := W.pieceInterior ⊤) continuous_subtype_val
      C.isOpen_circle_source_interior (C.continuous_native 0) (Zs := O.zeroSet)
      (fun p hp => C.toChain.native_scope 0 O hO p (C.baseSource_plateau 0 hp))
      (S.circleKappa j) (C.circleKappa_later j)
      (fun p _ => C.toChain.later_contDiffAt 0 p)
      (C.circle_later_isEmbedding hc hβ hγ hd) hq₀X hV hmem hδ hζs
      (fun w hw => (hl w hw).2) hmap
  have hB : C.baseSet 0 = C.toChain.later 0 ''
      (C.toChain.nativeStageMap 0 '' C.baseSource 0) := C.baseSet_eq_later_native 0
  have hy0 : C.toChain.later 0 (C.toChain.nativeStageMap 0 q₀.val) = y := by
    rw [← C.toChain.factor 0 q₀.val, hq₀, hfp₀]
  rw [hy0] at hyMk
  have hy : y ∈ C.baseSet 0 := ⟨p₀, hp₀, hfp₀⟩
  refine smoothProductChartAt_circle_of_localRecord (by norm_num) (by simp)
    Subtype.val (isSmoothEmbedding_val_interior W) (isInteriorPoint_val_interior W)
    (C.toChain.stageMap 0) (C.baseSource 0) (C.baseSet 0) (S.circleKappa j) σ₀
    (C.baseSet 0) Mk univ
    (ratioPiece (S.circleKappa j) (S.circleMarker j) (S.rho j.1) 1) hDo
    (inter_univ _).symm isOpen_univ hMk (isOpen_ratioPiece _ _ _ _) hσs
    (fun b hb => by rw [hB]; exact hσb b hb) (fun y' hy' => hσc y' (by rw [← hB]; exact hy'))
    (fun p hp => ?_) rfl C.isOpen_circle_source_interior
    ((C.continuous_stageMap 0).comp continuous_subtype_val)
    (C.circle_adjusted_contMDiff j)
    (fun x _ _ hxP => C.circle_submersion_interior hβ hγ j x hxP)
    (C.proper_of_source_eq C.baseSource C.baseSet
      (C.baseSource_eq_preimage (by decide)) C.baseSource_one_eq_preimage
      (C.baseSource_eq_preimage (by decide)) 0) hy hyMk hyj
    (C.isConnected_circle_fibre hc hβ hγ hd j hy hyj)
  obtain ⟨j', q, hq, -, -⟩ := C.circle_source_loc hp
  exact ⟨q, hq⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
