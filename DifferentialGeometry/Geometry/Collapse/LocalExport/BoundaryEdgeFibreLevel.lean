module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCircleFibreLevel
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeWholeDisk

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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

theorem isPreconnected_range_closedCell_of_continuous {X : Type*} [TopologicalSpace X] {m : ℕ}
    {f : ClosedCell m → X} (hf : Continuous f) : IsPreconnected (range f) := by
  have h : IsPreconnected {x : EuclideanSpace ℝ (Fin m) | ‖x‖ ≤ 1} := by
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).isPreconnected
    simpa [Metric.closedBall, dist_zero_right] using this
  have : PreconnectedSpace (ClosedCell m) := Subtype.preconnectedSpace h
  rw [← image_univ]
  exact isPreconnected_univ.image f hf.continuousOn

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
theorem edgeKappa_stageMap (j : S.EdgeIdx) (p : W.Carrier) :
    S.edgeKappa j (C.toChain.stageMap 1 p) = S.edgeRatio j (C.toChain.E p) :=
  edgeKappa_stageProj j (C.toChain.E p)

include C in
theorem edge_mem_Y_of_piece (j : S.EdgeIdx) {p : W.Carrier}
    (hp : C.toChain.stageMap 1 p ∈
      ratioPiece (S.edgeKappa j) (S.edgeMarker j) (S.rho j.1) Δ)
    (hT : C.toChain.heightRatio p ≤ 4 * Δ) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ S.edgeSource j := by
  obtain ⟨-, hΔ0, -⟩ := C.std
  obtain ⟨q, hq, hd, hη, ht⟩ := C.edge_loc j hp hT
  exact ⟨q, hq, hd, by linarith, by linarith⟩

include C in
theorem edge_kappa_lt (j : S.EdgeIdx) {p : W.Carrier}
    (hp : C.toChain.stageMap 1 p ∈
      ratioPiece (S.edgeKappa j) (S.edgeMarker j) (S.rho j.1) Δ)
    (hT : C.toChain.heightRatio p ≤ 4 * Δ) :
    |S.edgeKappa j (C.toChain.stageMap 1 p)| < 81 / 20 * Δ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hΔ1, -⟩ := C.std
  obtain ⟨q, rfl, hd, hη, ht⟩ := C.edge_loc j hp hT
  have hcl := C.edge_value_close j hd (by linarith) (by linarith)
  rw [C.edgeKappa_stageMap]
  have h1 := abs_sub_abs_le_abs_sub (S.edgeRatio j (C.toChain.E q.val))
    (S.edgeEta j.1 q)
  linarith

include C in
theorem edgeDisk_preconnected_nonempty (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (j : S.EdgeIdx) {a δ : ℝ} (ha : |a| < 81 / 20 * Δ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ Δ / 10) :
    IsPreconnected {q | q ∈ S.edgeSource j ∧ S.edgeRatio j (C.toChain.E q.val) = a ∧
        C.toChain.heightRatio q.val - δ ≤ 4 * Δ} ∧
      {q | q ∈ S.edgeSource j ∧ S.edgeRatio j (C.toChain.E q.val) = a ∧
        C.toChain.heightRatio q.val - δ ≤ 4 * Δ}.Nonempty := by
  obtain ⟨φ, hφ, hr, -⟩ := C.edge_wholeDisk hμ hτ hσc hb hc hC hε0 hε hγc hγc1 hβc1 j ha
    hδ0 hδ
  rw [← hr]
  exact ⟨isPreconnected_range_closedCell_of_continuous hφ.isEmbedding.continuous,
    ⟨φ (closedCellCenter 2), mem_range_self _⟩⟩

theorem edge_native_const (hσ : σc ≤ 1 / 4) (hb : b ≤ 1 / (1000 * Δ))
    (O : CloudManifold (gafStageDim 1) Kj (Ξ 1) (cw 1)
      ((actualSlots S).stageCloud 1) ((actualSlots S).stageCloudEnlarged 1)
      (DP.stageRadius 1 (Sg 1)) (DP.stagePlane 1))
    (hO : C.toChain.slot 1 = .active O) (j : S.EdgeIdx) {L : Set (W.pieceInterior ⊤)}
    (hL : IsPreconnected L) (hLY : L ⊆ S.edgeSource j) {a : ℝ}
    (hLa : ∀ q ∈ L, S.edgeKappa j (C.toChain.stageMap 1 q.val) = a) :
    ∀ x ∈ L, ∀ x' ∈ L,
      C.toChain.nativeStageMap 1 x.val = C.toChain.nativeStageMap 1 x'.val := by
  obtain ⟨-, hΔ0, -⟩ := C.std
  have hh : ContinuousOn (fun q : W.pieceInterior ⊤ => C.toChain.nativeStageMap 1 q.val) L :=
    ((C.continuous_native 1).comp continuous_subtype_val).continuousOn
  refine eqOn_of_isPreconnected_of_locInjOn hL hh (Zs := O.zeroSet) ?_ (S.edgeKappa j)
    (c := a) ?_ ?_
  · intro q hq
    obtain ⟨hd, hη, ht⟩ := hLY hq
    exact C.toChain.native_scope 1 O hO q.val
      (C.edge_plateau_cutoff j hd (by linarith) (by linarith))
  · intro q hq
    exact (congrFun (C.edge_kappa_eq j) q.val).symm.trans (hLa q hq)
  · intro q hq
    obtain ⟨hd, hη, ht⟩ := hLY hq
    obtain ⟨V, δ', ζ', hV, hmem, -, -, -, hl⟩ :=
      C.native_localInverse 1 (S.edgeKappa j) (fun y => edgeKappa_stageProj j y)
        (by simp [gafStageDim]) O hO (S.edge_plateau_mem_nhds j hd (by linarith)
          (by linarith)) (fun q' hq' => C.edge_plateau_cutoff j hq'.1 hq'.2.1 hq'.2.2)
        (C.stage_submersion_edge hσ hb j hd (by linarith) (by linarith))
    exact ⟨V, hV, hmem, fun w hw w' hw' heq =>
      (hl w hw).2.symm.trans ((congrArg ζ' heq).trans (hl w' hw').2)⟩

include C in
theorem edge_fibre_eq_disk (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (j : S.EdgeIdx) {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ C.baseSet 1)
    (hyj : y ∈ ratioPiece (S.edgeKappa j) (S.edgeMarker j) (S.rho j.1) Δ) :
    {x : W.pieceInterior ⊤ | x.val ∈ C.baseSource 1 ∧ C.toChain.stageMap 1 x.val = y} =
      {q | q ∈ S.edgeSource j ∧
        S.edgeRatio j (C.toChain.E q.val) = S.edgeKappa j y ∧
        C.toChain.heightRatio q.val - 0 ≤ 4 * Δ} := by
  obtain ⟨-, hΔ0, -⟩ := C.std
  obtain ⟨p₀, hp₀, hfp₀⟩ := hy
  obtain ⟨O, hO⟩ := C.exists_active_of_source 1 hp₀
  have hpiece₀ : C.toChain.stageMap 1 p₀ ∈
      ratioPiece (S.edgeKappa j) (S.edgeMarker j) (S.rho j.1) Δ := by
    rw [hfp₀]; exact hyj
  have hT₀ : C.toChain.heightRatio p₀ ≤ 4 * Δ := hp₀.2 rfl
  obtain ⟨q₀, hq₀, hq₀Y⟩ := C.edge_mem_Y_of_piece j hpiece₀ hT₀
  have ha : |S.edgeKappa j y| < 81 / 20 * Δ := by
    have h := C.edge_kappa_lt j hpiece₀ hT₀
    rwa [hfp₀] at h
  obtain ⟨hpc, -⟩ := C.edgeDisk_preconnected_nonempty hμ hτ hσc hb hc hC hε0 hε hγc hγc1
    hβc1 j ha le_rfl (by positivity)
  have hconst := C.edge_native_const (by linarith) hb O hO j hpc (fun q hq => hq.1)
    (a := S.edgeKappa j y) (fun q hq => by rw [C.edgeKappa_stageMap]; exact hq.2.1)
  have hq₀D : q₀ ∈ {q | q ∈ S.edgeSource j ∧
      S.edgeRatio j (C.toChain.E q.val) = S.edgeKappa j y ∧
      C.toChain.heightRatio q.val - 0 ≤ 4 * Δ} :=
    ⟨hq₀Y, by rw [← C.edgeKappa_stageMap, hq₀, hfp₀], by rw [hq₀, sub_zero]; exact hT₀⟩
  ext x
  constructor
  · rintro ⟨hxX, hxy⟩
    have hpiece : C.toChain.stageMap 1 x.val ∈
        ratioPiece (S.edgeKappa j) (S.edgeMarker j) (S.rho j.1) Δ := by
      rw [hxy]; exact hyj
    obtain ⟨q, hq, hqY⟩ := C.edge_mem_Y_of_piece j hpiece (hxX.2 rfl)
    have hqx : q = x := Subtype.ext hq
    rw [← hqx]
    exact ⟨hqY, by rw [← C.edgeKappa_stageMap, hq, hxy], by rw [hq, sub_zero]; exact hxX.2 rfl⟩
  · intro hx
    have h := hconst x hx q₀ hq₀D
    have hxy : C.toChain.stageMap 1 x.val = y := by
      rw [C.toChain.factor 1 x.val, h,
        ← C.toChain.factor 1 q₀.val, hq₀, hfp₀]
    refine ⟨⟨?_, fun _ => by have := hx.2.2; rwa [sub_zero] at this⟩, hxy⟩
    rw [hxy, ← hfp₀]
    exact hp₀.1

include C in
theorem edge_later_isEmbedding (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000) :
    Topology.IsEmbedding (fun x : C.toChain.nativeStageMap 1 '' C.baseSource 1 =>
      C.toChain.later 1 x) := by
  have hfun : (fun p => C.toChain.later 1 (C.toChain.nativeStageMap 1 p)) =
      C.toChain.stageMap 1 := funext fun p => (C.toChain.factor 1 p).symm
  refine isEmbedding_of_proper_factor (C.continuous_native 1).continuousOn ?_ ?_ ?_
  · rintro _ ⟨p, -, rfl⟩
    exact (C.toChain.later_contDiffAt 1 p).continuousAt.continuousWithinAt
  · intro Kc hK hcK
    rw [hfun]
    have hK' : Kc ⊆ C.baseSet 1 := by rw [C.baseSet_eq_later_native 1]; exact hK
    exact C.proper_of_source_eq C.baseSource C.baseSet
      (C.baseSource_eq_preimage (by decide)) C.baseSource_one_eq_preimage
      (C.baseSource_eq_preimage (by decide)) 1 Kc hK' hcK
  · intro p hp p' hp' heq
    have hff : C.toChain.stageMap 1 p = C.toChain.stageMap 1 p' := by
      rw [C.toChain.factor 1 p, C.toChain.factor 1 p']
      exact heq
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp.1
    have hy : C.toChain.stageMap 1 p ∈ C.baseSet 1 := ⟨p, hp, rfl⟩
    have hfib := C.edge_fibre_eq_disk hμ hτ hσc hb hc hC hε0 hε hγc hγc1 hβc1 j hy hj
    obtain ⟨-, hΔ0, -⟩ := C.std
    obtain ⟨O, hO⟩ := C.exists_active_of_source 1 hp
    obtain ⟨q, hq, -⟩ := C.edge_mem_Y_of_piece j hj (hp.2 rfl)
    have hj' : C.toChain.stageMap 1 p' ∈
        ratioPiece (S.edgeKappa j) (S.edgeMarker j) (S.rho j.1) Δ := by
      rw [← hff]; exact hj
    obtain ⟨q', hq', -⟩ := C.edge_mem_Y_of_piece j hj' (hp'.2 rfl)
    have hqD : q ∈ {x : W.pieceInterior ⊤ | x.val ∈ C.baseSource 1 ∧
        C.toChain.stageMap 1 x.val = C.toChain.stageMap 1 p} := ⟨by rw [hq]; exact hp, by rw [hq]⟩
    have hq'D : q' ∈ {x : W.pieceInterior ⊤ | x.val ∈ C.baseSource 1 ∧
        C.toChain.stageMap 1 x.val = C.toChain.stageMap 1 p} :=
      ⟨by rw [hq']; exact hp', by rw [hq', hff]⟩
    rw [hfib] at hqD hq'D
    have ha := C.edge_kappa_lt j hj (hp.2 rfl)
    obtain ⟨hpc, -⟩ := C.edgeDisk_preconnected_nonempty hμ hτ hσc hb hc hC hε0 hε hγc hγc1
      hβc1 j ha le_rfl (by positivity)
    have hconst := C.edge_native_const (by linarith) hb O hO j hpc (fun x hx => hx.1)
      (a := S.edgeKappa j (C.toChain.stageMap 1 p))
      (fun x hx => by rw [C.edgeKappa_stageMap]; exact hx.2.1)
    have h := hconst q hqD q' hq'D
    rw [hq, hq'] at h
    exact h

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
