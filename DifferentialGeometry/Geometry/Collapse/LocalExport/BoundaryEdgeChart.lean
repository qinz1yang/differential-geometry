module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCircleChart
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeDiskChart
public import DifferentialGeometry.Geometry.Boundary.InteriorDiskEmbedding
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeParentSet
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimFibreLevel
public import DifferentialGeometry.Analysis.Calculus.ImplicitFunction.LocalRecord
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def edgeKappa1 (j : S.EdgeIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ¹ :=
  (realToFin1 : ℝ →L[ℝ] ℝ¹).comp (S.edgeKappa j)

theorem edgeKappa1_apply (j : S.EdgeIdx)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.edgeKappa1 j y = realToFin1 (S.edgeKappa j y) :=
  rfl

end BoundarySupplyCore

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem edge_adjusted1_contMDiff (j : S.EdgeIdx) :
    ContMDiff (𝓡 3) (𝓡 1) ∞
      (fun q : W.pieceInterior ⊤ => S.edgeKappa1 j (C.toChain.stageMap 1 q.val)) :=
  ((S.edgeKappa1 j).comp ((actualSlots S).stageProj 1)).contDiff.comp_contMDiff
    ((C.stage_smooth 3).comp (isLocalDiffeomorph_pieceInterior_val W ⊤).contMDiff)

theorem edge_submersion_interior (hσ : σc ≤ 1 / 4) (hb : b ≤ 1 / (1000 * Δ))
    (j : S.EdgeIdx) (x : W.pieceInterior ⊤)
    (hx : C.toChain.stageMap 1 x.val ∈
      ratioPiece (S.edgeKappa j) (S.edgeMarker j) (S.rho j.1) Δ)
    (hT : C.toChain.heightRatio x.val ≤ 4 * Δ) :
    Surjective (mfderiv (𝓡 3) (𝓡 1)
      (fun x : W.pieceInterior ⊤ => S.edgeKappa1 j (C.toChain.stageMap 1 x.val)) x) := by
  have hΔ : 0 < Δ := C.std.2.1
  obtain ⟨q, hq, hqY⟩ := C.edge_mem_Y_of_piece j hx hT
  have hqx : q = x := Subtype.ext hq
  subst hqx
  obtain ⟨hd, hη5, ht5⟩ := hqY
  have hstage := C.contMDiff_stageMap 1
  have hfd := (((S.edgeKappa j).contDiff.comp_contMDiff hstage) q.val).mdifferentiableAt (by simp)
  have h1 := surjective_mfderiv_clm_equiv_comp realToFin1 hfd
    (C.submersion_edge hσ hb j hd
      (by linarith only [hη5, hΔ]) (by linarith only [ht5, hΔ]))
  have hfd1 : MDifferentiableAt W.model 𝓘(ℝ, ℝ¹)
      (fun p => S.edgeKappa1 j (C.toChain.stageMap 1 p)) q.val := by
    simpa only [BoundarySupplyCore.edgeKappa1, ContinuousLinearMap.comp_apply,
      Function.comp_def] using
      (realToFin1 : ℝ →L[ℝ] ℝ¹).differentiableAt.comp_mdifferentiableAt hfd
  exact surjective_mfderiv_comp_val q hfd1 h1

theorem edge_localInverse (hσ : σc ≤ 1 / 4) (hb : b ≤ 1 / (1000 * Δ))
    (O : CloudManifold (gafStageDim 1) Kj (Ξ 1) (cw 1)
      ((actualSlots S).stageCloud 1) ((actualSlots S).stageCloudEnlarged 1)
      (DP.stageRadius 1 (Sg 1)) (DP.stagePlane 1))
    (hO : C.toChain.slot 1 = .active O) (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 6 * Δ) (hh : S.edgeHeightRaw q < 6 * Δ) :
    ∃ (V : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) (δ : ℝ)
      (ζ : ℝ¹ → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      IsOpen V ∧ C.toChain.nativeStageMap 1 q.val ∈ V ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ ζ (ball (S.edgeKappa1 j (C.toChain.nativeStageMap 1 q.val)) δ) ∧
      (∀ b ∈ ball (S.edgeKappa1 j (C.toChain.nativeStageMap 1 q.val)) δ,
        ζ b ∈ O.zeroSet ∩ V ∧ S.edgeKappa1 j (ζ b) = b) ∧
      (∀ w ∈ O.zeroSet ∩ V,
        S.edgeKappa1 j w ∈ ball (S.edgeKappa1 j (C.toChain.nativeStageMap 1 q.val))
          δ ∧ ζ (S.edgeKappa1 j w) = w) := by
  have hnd : MDifferentiableAt W.model 𝓘(ℝ, ℝ)
      (fun p => S.edgeKappa j (C.toChain.nativeStageMap 1 p)) q.val :=
    ((S.edgeKappa j).comp ((actualSlots S).stageProj 1)).differentiableAt
      |>.comp_mdifferentiableAt (((C.stage_smooth 2) q.val).mdifferentiableAt (by simp))
  exact C.native_localInverse 1 (S.edgeKappa1 j)
    (fun y => congrArg realToFin1 (edgeKappa_stageProj j y)) (by simp [gafStageDim])
    O hO (S.edge_plateau_mem_nhds j hq hη hh)
    (fun q' hq' => C.edge_plateau_cutoff j hq'.1 hq'.2.1 hq'.2.2)
    (surjective_mfderiv_clm_equiv_comp realToFin1 hnd
      (C.stage_submersion_edge hσ hb j hq hη hh))

include C in
theorem edgeParent_native_image (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000) :
    C.toChain.nativeStageMap 1 '' C.edgeParentSet_near_four_delta =
      C.toChain.nativeStageMap 1 '' C.baseSource 1 := by
  obtain ⟨-, hΔ0, -⟩ := C.std
  refine Subset.antisymm ?_ (image_mono fun p hp =>
    (C.baseSource_one_eq_edgeParentSet_near_four_delta_inter_height_le ▸ hp : p ∈ C.edgeParentSet_near_four_delta ∩ _).1)
  rintro _ ⟨p, hp, rfl⟩
  by_cases hT4 : C.toChain.heightRatio p ≤ 4 * Δ
  · exact ⟨p, ⟨hp.1, fun _ => hT4⟩, rfl⟩
  push Not at hT4
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp.1
  obtain ⟨q, rfl, hqY, hη⟩ := C.edge_localization_near_four_delta hc hC j hj hp.2
  set a := S.edgeKappa j (C.toChain.stageMap 1 q.val) with ha_def
  have hga : S.edgeRatio j (C.toChain.E q.val) = a := (C.edgeKappa_stageMap j _).symm
  have ha : |a| < 81 / 20 * Δ := by
    have hcl := C.edge_value_close j hqY.1 (by linarith [hqY.2.1]) (by linarith [hqY.2.2])
    rw [← hga]
    have h1 := abs_sub_abs_le_abs_sub (S.edgeRatio j (C.toChain.E q.val))
      (S.edgeEta j.1 q)
    obtain ⟨-, -, -, -, -, -, -, -, -, hΔ1, -⟩ := C.std
    linarith
  set δ' := C.toChain.heightRatio q.val - 4 * Δ with hδ'
  have hδ0 : 0 ≤ δ' := by linarith
  have hδ1 : δ' ≤ Δ / 10 := by linarith [hp.2]
  obtain ⟨hpc, -⟩ := C.edgeDisk_preconnected_nonempty hμ hτ hσc hb hc hC hε0 hε hγc hγc1
    hβc1 j ha hδ0 hδ1
  obtain ⟨-, ⟨q₀, hq₀⟩⟩ := C.edgeDisk_preconnected_nonempty hμ hτ hσc hb hc hC hε0 hε hγc
    hγc1 hβc1 j ha le_rfl (by positivity)
  obtain ⟨O, hO⟩ := C.exists_active_of_edgeSource j hqY
  have hconst := C.edge_native_const (by linarith) hb O hO j hpc (fun x hx => hx.1)
    (a := a) (fun x hx => by rw [C.edgeKappa_stageMap]; exact hx.2.1)
  have hqD : q ∈ {x | x ∈ S.edgeSource j ∧ S.edgeRatio j (C.toChain.E x.val) = a ∧
      C.toChain.heightRatio x.val - δ' ≤ 4 * Δ} := ⟨hqY, hga, by linarith⟩
  have hq₀D : q₀ ∈ {x | x ∈ S.edgeSource j ∧ S.edgeRatio j (C.toChain.E x.val) = a ∧
      C.toChain.heightRatio x.val - δ' ≤ 4 * Δ} := ⟨hq₀.1, hq₀.2.1, by linarith [hq₀.2.2]⟩
  have h := hconst q hqD q₀ hq₀D
  have hff : C.toChain.stageMap 1 q.val = C.toChain.stageMap 1 q₀.val := by
    rw [C.toChain.factor 1 q.val, h, ← C.toChain.factor 1 q₀.val]
  refine ⟨q₀.val, ⟨?_, fun _ => by linarith [hq₀.2.2]⟩, h.symm⟩
  rw [← hff]
  exact hp.1

include C in
theorem edge_rim_pair_interior (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (j : S.EdgeIdx) (x : W.pieceInterior ⊤)
    (hx : C.toChain.stageMap 1 x.val ∈
      ratioPiece (S.edgeKappa j) (S.edgeMarker j) (S.rho j.1) Δ)
    (hT : C.toChain.heightRatio x.val = 4 * Δ) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ¹ × ℝ) (fun z : W.pieceInterior ⊤ =>
      (S.edgeKappa1 j (C.toChain.stageMap 1 z.val), C.toChain.heightRatio z.val)) x) := by
  obtain ⟨q, hq, hd, hη, ht⟩ := C.edge_loc j hx hT.le
  have hqx : q = x := Subtype.ext hq
  subst hqx
  have hsurj := C.rim_surjective_wdeg hc hC hε0 hε hγc hγc1 hβc1 j hd hη ht hT
  have hg := (C.edgeAdjusted_contMDiff j) q
  have hTc := (C.heightRatio_interior_contMDiff) q
  have hpair : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z : W.pieceInterior ⊤ =>
      (S.edgeRatio j (C.toChain.E z.val), C.toChain.heightRatio z.val)) q) :=
    DifferentialGeometry.Topology.Manifold.MFDeriv.surjective_mfderiv_prodMk_of_mvfderiv
      hg hTc fun y => by
      obtain ⟨u, hu⟩ := hsurj y
      exact ⟨u, congrArg Prod.fst hu, congrArg Prod.snd hu⟩
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ¹ × ℝ) := realToFin1.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hpd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z : W.pieceInterior ⊤ =>
      (S.edgeRatio j (C.toChain.E z.val), C.toChain.heightRatio z.val)) q :=
    (hg.prodMk_space hTc).mdifferentiableAt (by simp)
  have h := surjective_mfderiv_clm_equiv_comp L hpd hpair
  have hfun : (fun z : W.pieceInterior ⊤ =>
      L (S.edgeRatio j (C.toChain.E z.val), C.toChain.heightRatio z.val)) =
      fun z : W.pieceInterior ⊤ =>
        (S.edgeKappa1 j (C.toChain.stageMap 1 z.val), C.toChain.heightRatio z.val) :=
    funext fun z => by
      rw [S.edgeKappa1_apply, C.edgeKappa_stageMap]
      rfl
  rw [hfun] at h
  exact h

include C in
theorem edge_chart (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.baseSet 1) :
    SmoothDiskChartAt W.model 1 (C.toChain.stageMap 1) C.toChain.heightRatio (4 * Δ)
      (C.baseSource 1) (C.baseSet 1) y := by
  have : LocallyCompactSpace (W.pieceInterior ⊤) :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  obtain ⟨-, hΔ, -⟩ := C.std
  have hσ : σc ≤ 1 / 4 := le_trans hσc (by norm_num)
  have hy' := hy
  obtain ⟨p₀, hp₀, hfp₀⟩ := hy'
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp₀.1
  have hyj : y ∈ ratioPiece (S.edgeKappa j) (S.edgeMarker j) (S.rho j.1) Δ :=
    hfp₀ ▸ hj
  have hT₀ : C.toChain.heightRatio p₀ ≤ 4 * Δ := hp₀.2 rfl
  obtain ⟨q₀, hq₀, hq₀Y⟩ := C.edge_mem_Y_of_piece j hj hT₀
  have hq₀X : q₀.val ∈ C.baseSource 1 := hq₀ ▸ hp₀
  obtain ⟨O, hO⟩ := C.exists_active_of_source 1 hp₀
  obtain ⟨hd₀, hη₀, ht₀⟩ := hq₀Y
  obtain ⟨V, δ, ζ, hV, hmem, hδ, hζs, -, hl⟩ :=
    C.edge_localInverse hσ hb O hO j hd₀
      (by linarith only [hη₀, hΔ]) (by linarith only [ht₀, hΔ])
  have hq₀piece : C.toChain.stageMap 1 q₀.val ∈
      ratioPiece (S.edgeKappa j) (S.edgeMarker j) (S.rho j.1) Δ := by
    rw [hq₀]; exact hj
  have hmap₀ := DifferentialGeometry.Topology.map_nhds_eq_of_mfderiv_surjective_at
    (((C.edge_adjusted1_contMDiff j) q₀).of_le (by simp))
    (C.edge_submersion_interior hσ hb j q₀ hq₀piece (by rw [hq₀]; exact hT₀))
  have hκf : ∀ p, S.edgeKappa1 j (C.toChain.nativeStageMap 1 p) =
      S.edgeKappa1 j (C.toChain.stageMap 1 p) := fun p =>
    congrArg realToFin1 (congrFun (C.edge_kappa_eq j) p).symm
  have hfun : (fun x : W.pieceInterior ⊤ =>
      S.edgeKappa1 j (C.toChain.nativeStageMap 1 x.val)) =
      fun x => S.edgeKappa1 j (C.toChain.stageMap 1 x.val) :=
    funext fun x => hκf x.val
  have hmap : map (fun x : W.pieceInterior ⊤ =>
      S.edgeKappa1 j (C.toChain.nativeStageMap 1 x.val)) (𝓝 q₀) =
      𝓝 (S.edgeKappa1 j (C.toChain.nativeStageMap 1 q₀.val)) := by
    rw [hfun, hκf q₀.val]
    exact hmap₀
  have himgU := C.edgeParent_native_image hμ hτ hσc hb hc hC hε0 hε hγc hγc1 hβc1
  have hembU : Topology.IsEmbedding (fun x : C.toChain.nativeStageMap 1 ''
      C.edgeParentSet_near_four_delta => C.toChain.later 1 x) := by
    rw [himgU]
    exact C.edge_later_isEmbedding hμ hτ hσc hb hc hC hε0 hε hγc hγc1 hβc1
  have hUo : IsOpen ((Subtype.val : W.pieceInterior ⊤ → W.Carrier) ⁻¹' C.edgeParentSet_near_four_delta) :=
    C.isOpen_edgeParentSet_near_four_delta.preimage continuous_subtype_val
  have hZ : ∀ p ∈ C.edgeParentSet_near_four_delta, C.toChain.nativeStageMap 1 p ∈ O.zeroSet := by
    intro p hp
    obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp hp.1
    obtain ⟨q, rfl, ⟨hd, hη, ht⟩, -⟩ := C.edge_localization_near_four_delta hc hC j' hj' hp.2
    exact C.toChain.native_scope 1 O hO q.val
      (C.edge_plateau_cutoff j' hd
        (by linarith only [hη, hΔ]) (by linarith only [ht, hΔ]))
  have hq₀U : q₀.val ∈ C.edgeParentSet_near_four_delta :=
    (C.baseSource_one_eq_edgeParentSet_near_four_delta_inter_height_le ▸ hq₀X : q₀.val ∈ C.edgeParentSet_near_four_delta ∩ _).1
  obtain ⟨σ₀, Mk, Dset, hMk, hDo, hyMk, -, hσs, hσb, hσc'⟩ :=
    DifferentialGeometry.Analysis.exists_localRecord (N := W.pieceInterior ⊤) continuous_subtype_val hUo
      (C.continuous_native 1) (Zs := O.zeroSet) hZ (S.edgeKappa1 j)
      (fun x => congrArg realToFin1 (C.edgeKappa_later j x))
      (fun p _ => C.toChain.later_contDiffAt 1 p) hembU hq₀U hV hmem hδ hζs
      (fun w hw => (hl w hw).2) hmap
  have hB : C.baseSet 1 = C.toChain.later 1 ''
      (C.toChain.nativeStageMap 1 '' C.edgeParentSet_near_four_delta) := by
    rw [himgU]
    exact C.baseSet_eq_later_native 1
  have hy0 : C.toChain.later 1 (C.toChain.nativeStageMap 1 q₀.val) = y := by
    rw [← C.toChain.factor 1 q₀.val, hq₀, hfp₀]
  rw [hy0] at hyMk
  have ha : |S.edgeKappa j y| < 81 / 20 * Δ := by
    have h := C.edge_kappa_lt j hj hT₀
    rwa [hfp₀] at h
  obtain ⟨φ, hφ, hr, hrim⟩ := C.edge_wholeDisk hμ hτ hσc hb hc hC hε0 hε hγc hγc1 hβc1 j ha
    le_rfl (by positivity)
  have hfib := C.edge_fibre_eq_disk hμ hτ hσc hb hc hC hε0 hε hγc hγc1 hβc1 j hy hyj
  have hψr : range φ = {x : W.pieceInterior ⊤ | x.val ∈ C.baseSource 1 ∧
      C.toChain.stageMap 1 x.val = y} := hr.trans hfib.symm
  have hψrim : ∀ w, C.toChain.heightRatio (φ w).val = 4 * Δ ↔
      ‖(w : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    intro w
    constructor
    · intro hw
      have hmemr : φ w ∈ range φ := mem_range_self w
      rw [hr] at hmemr
      have hmemb : φ w ∈ range (φ ∘ cellBoundaryInclusion 2) := by
        rw [hrim]
        exact ⟨hmemr.1, hmemr.2.1, by rw [sub_zero]; exact hw⟩
      obtain ⟨w', hw'⟩ := hmemb
      have hww : cellBoundaryInclusion 2 w' = w := hφ.isEmbedding.injective hw'
      rw [← hww]
      exact w'.2
    · intro hw
      have hmemb : φ w ∈ range (φ ∘ cellBoundaryInclusion 2) := ⟨⟨w.1, hw⟩, rfl⟩
      rw [hrim] at hmemb
      have h := hmemb.2.2
      rwa [sub_zero] at h
  have hXι : C.baseSource 1 ⊆ range (Subtype.val : W.pieceInterior ⊤ → W.Carrier) := by
    intro p hp
    obtain ⟨j', q, hq, -, -⟩ := C.edge_source_loc hp
    exact ⟨q, hq⟩
  have hprop := C.proper_of_source_eq C.baseSource C.baseSet
    (C.baseSource_eq_preimage (by decide)) C.baseSource_one_eq_preimage
    (C.baseSource_eq_preimage (by decide)) 1
  exact smoothDiskChartAt_of_localRecord (by simp) Subtype.val
    Topology.IsEmbedding.subtypeVal (Boundary.isSmoothEmbedding_val_comp_diskChart W)
    (C.toChain.stageMap 1) C.toChain.heightRatio (4 * Δ) C.edgeParentSet_near_four_delta
    (C.baseSource 1) (C.baseSet 1) (S.edgeKappa1 j) σ₀ (C.baseSet 1) Mk univ
    (ratioPiece (S.edgeKappa j) (S.edgeMarker j) (S.rho j.1) Δ)
    hDo (inter_univ _).symm isOpen_univ hMk (isOpen_ratioPiece _ _ _ _) hσs
    (fun b' hb' => hB ▸ hσb b' hb') (fun y' hy' => hσc' y' (hB ▸ hy'))
    C.baseSource_one_eq_edgeParentSet_near_four_delta_inter_height_le hXι rfl hUo
    ((C.continuous_stageMap 1).comp continuous_subtype_val)
    (C.edge_adjusted1_contMDiff j) C.heightRatio_interior_contMDiff
    (fun x hxX _ hxP => C.edge_submersion_interior hσ hb j x hxP (hxX.2 rfl))
    (fun x _ hxT _ hxP => C.edge_rim_pair_interior hc hC hε0 hε hγc hγc1 hβc1 j x hxP hxT)
    hprop hy hyMk hyj φ hφ hψr hψrim

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
