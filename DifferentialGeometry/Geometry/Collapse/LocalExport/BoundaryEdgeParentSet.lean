module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesCore
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesEdgeParentData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCircleFibreLevel
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeFaceHomotopy
public import DifferentialGeometry.Topology.Connected.LocallyConstant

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

attribute [local instance] interiorCharted interiorManifold

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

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

section BoundaryEdgeWholeDisk

include C in
theorem edge_wholeDisk (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (j : S.EdgeIdx) {a δ : ℝ} (ha : |a| < 81 / 20 * Δ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ Δ / 10) :
    ∃ φ : ClosedCell 2 → W.pieceInterior ⊤, IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ φ ∧
      range φ = {q | q ∈ S.edgeSource j ∧ S.edgeRatio j (C.toChain.E q.val) = a ∧
        C.toChain.heightRatio q.val - δ ≤ 4 * Δ} ∧
      range (φ ∘ cellBoundaryInclusion 2) = {q | q ∈ S.edgeSource j ∧
        S.edgeRatio j (C.toChain.E q.val) = a ∧
        C.toChain.heightRatio q.val - δ = 4 * Δ} := by
  obtain ⟨hΛ, hΔ0, -, -, -, -, -, -, -, hΔ1, hLΛ, -⟩ := C.std
  have hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8 := by nlinarith only [hLΛ]
  have hb8 : b * (1000 * Δ) ≤ 1 := by
    exact (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 1000) hΔ0)).mp hb
  obtain ⟨-, hηs, hHs, -, Q, hQc, hQY, hQi⟩ := S.edge_buffer hΔ1 hμ hτ hlam hσc hb8 j
  obtain ⟨φ₀, hφ₀, hφ₀r, hφ₀b⟩ := S.edge_zeroDisk hΔ0 j
  set Y := S.edgeSource j with hYdef
  set η := S.edgeEta j.1 with hηdef
  set H₀ := S.edgeH0 with hH₀def
  set gq : W.pieceInterior ⊤ → ℝ := fun z => S.edgeRatio j (C.toChain.E z.val) with hgq
  set Tq : W.pieceInterior ⊤ → ℝ := fun z => C.toChain.heightRatio z.val - δ with hTq
  have hYo : IsOpen Y := S.isOpen_edgeSource j
  let O : TopologicalSpace.Opens (W.pieceInterior ⊤) := ⟨Y, hYo⟩
  have hfst : ContMDiff ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) ∞
      (Prod.fst : W.pieceInterior ⊤ × ℝ → W.pieceInterior ⊤) := contMDiff_fst
  have hsnd : ContMDiff ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (Prod.snd : W.pieceInterior ⊤ × ℝ → ℝ) := contMDiff_snd
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun z => gq z - a) :=
    (C.edgeAdjusted_contMDiff j).sub contMDiff_const
  have hTs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Tq :=
    C.heightRatio_interior_contMDiff.sub contMDiff_const
  have hh : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun x : W.pieceInterior ⊤ × ℝ => (1 - x.2) * η x.1 + x.2 * (gq x.1 - a))
      ((O : Set (W.pieceInterior ⊤)) ×ˢ univ) :=
    ((contMDiff_const.sub hsnd).contMDiffOn.mul
      (hηs.comp hfst.contMDiffOn (fun x hx => hx.1))).add
      (hsnd.contMDiffOn.mul (hgs.comp hfst).contMDiffOn)
  have hT : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun x : W.pieceInterior ⊤ × ℝ => (1 - x.2) * H₀ x.1 + x.2 * Tq x.1)
      ((O : Set (W.pieceInterior ⊤)) ×ˢ univ) :=
    ((contMDiff_const.sub hsnd).contMDiffOn.mul
      (hHs.comp hfst.contMDiffOn (fun x hx => hx.1))).add
      (hsnd.contMDiffOn.mul (hTs.comp hfst).contMDiffOn)
  have hreg : ∀ τ' ∈ Icc (0 : ℝ) 1, ∀ y ∈ (O : Set (W.pieceInterior ⊤)),
      (1 - τ') * η y + τ' * (gq y - a) = 0 → (1 - τ') * H₀ y + τ' * Tq y ≤ 4 * Δ →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ) (fun z => (1 - τ') * η z + τ' * (gq z - a)) y) :=
    fun τ' hτ' y hy _ _ => C.homotopy_reg hμ hτ hσc hb hc j a hτ' hy
  have hface : ∀ τ' ∈ Icc (0 : ℝ) 1, ∀ y ∈ (O : Set (W.pieceInterior ⊤)),
      (1 - τ') * η y + τ' * (gq y - a) = 0 → (1 - τ') * H₀ y + τ' * Tq y = 4 * Δ →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z =>
        ((1 - τ') * η z + τ' * (gq z - a), (1 - τ') * H₀ z + τ' * Tq z)) y) :=
    fun τ' hτ' y hy hfib hrim =>
      C.homotopy_face hμ hτ hσc hb hc hC hε0 hε hγc hγc1 hβc1 j ha hτ' hδ0 hδ hy hfib hrim
  have hloc : ∀ τ' ∈ Icc (0 : ℝ) 1, ∀ y ∈ (O : Set (W.pieceInterior ⊤)),
      (1 - τ') * η y + τ' * (gq y - a) = 0 → (1 - τ') * H₀ y + τ' * Tq y ≤ 4 * Δ → y ∈ Q := by
    intro τ' hτ' y hy hfib hH
    obtain ⟨hη41, ht42, -⟩ := C.edge_trace hc hC j ha hτ' hδ0 hδ hy hfib hH
    exact interior_subset (hQi ⟨hy.1, by linarith only [hη41, hΔ0], ht42⟩)
  have hmemY : ∀ q, (letI := inducedMetricSpace S.completion.metric
      dist q j.1 < 100 * Δ * S.rho j.1) → η q = 0 → H₀ q ≤ 4 * Δ → q ∈ Y := by
    intro q hq hη hH
    have h5 : |η q| < 5 * Δ := by
      rw [hη, abs_zero]
      exact mul_pos (by norm_num) hΔ0
    refine ⟨hq, h5, ?_⟩
    have hraw := (edgeRowHeight_le_iff (F := S.edgeSmoothing) (ρ := fun x => S.rho x.val)
      hΔ0).mp hH
    change S.edgeSmoothing q / S.rho q.val < 5 * Δ
    linarith only [hraw, hΔ0]
  have hφ₀r' : range φ₀ = {y | y ∈ (O : Set (W.pieceInterior ⊤)) ∧
      (1 - 0) * η y + 0 * (gq y - a) = 0 ∧ (1 - 0) * H₀ y + 0 * Tq y ≤ 4 * Δ} := by
    rw [hφ₀r]
    ext q
    simp only [mem_ofPred_eq, sub_zero, one_mul, zero_mul, add_zero]
    constructor
    · rintro ⟨hq, hη, hH⟩
      exact ⟨hmemY q hq hη hH, hη, hH⟩
    · rintro ⟨hq, hη, hH⟩
      exact ⟨hq.1, hη, hH⟩
  have hφ₀b' : range (φ₀ ∘ cellBoundaryInclusion 2) =
      {y | y ∈ (O : Set (W.pieceInterior ⊤)) ∧ (1 - 0) * η y + 0 * (gq y - a) = 0 ∧
        (1 - 0) * H₀ y + 0 * Tq y = 4 * Δ} := by
    rw [hφ₀b]
    ext q
    simp only [mem_ofPred_eq, sub_zero, one_mul, zero_mul, add_zero]
    constructor
    · rintro ⟨hq, hη, hH⟩
      exact ⟨hmemY q hq hη hH.le, hη, hH⟩
    · rintro ⟨hq, hη, hH⟩
      exact ⟨hq.1, hη, hH⟩
  obtain ⟨φ, hφ, hr, hb', -⟩ :=
    wholeDisk_of_compact_transverse_trace_opens (I := 𝓡 3) O
      (fun x : W.pieceInterior ⊤ × ℝ => (1 - x.2) * η x.1 + x.2 * (gq x.1 - a))
      (fun x : W.pieceInterior ⊤ × ℝ => (1 - x.2) * H₀ x.1 + x.2 * Tq x.1)
      hh hT 0 (4 * Δ) hreg hface hQc hQY hloc hφ₀ hφ₀r' hφ₀b'
  refine ⟨φ, hφ, ?_, ?_⟩
  · rw [hr]
    ext q
    simp only [mem_ofPred_eq, sub_self, zero_mul, one_mul, zero_add, sub_eq_zero]
    rfl
  · rw [hb']
    ext q
    simp only [mem_ofPred_eq, sub_self, zero_mul, one_mul, zero_add, sub_eq_zero]
    rfl

end BoundaryEdgeWholeDisk

section BoundaryEdgeFibreLevel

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
  exact ⟨isPreconnected_range hφ.isEmbedding.continuous,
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
  refine isConstant_of_isPreconnected_of_locallyInjOn hL hh (Zs := O.zeroSet) ?_ (S.edgeKappa j)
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

end BoundaryEdgeFibreLevel

section BoundaryEdgeParentSet

def edgeParentSet_near_four_delta : Set W.Carrier :=
  {p | C.toChain.stageMap 1 p ∈ S.ratioSet 1 ∧ C.toChain.heightRatio p < 41 / 10 * Δ}

include C in
theorem isOpen_edgeParentSet_near_four_delta : IsOpen C.edgeParentSet_near_four_delta :=
  ((S.isOpen_ratioSet 1).preimage (C.continuous_stageMap 1)).inter
    (isOpen_lt C.continuous_heightRatio continuous_const)

include C in
theorem baseSource_one_eq_edgeParentSet_near_four_delta_inter_height_le : C.baseSource 1 =
    C.edgeParentSet_near_four_delta ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ} := by
  obtain ⟨-, hΔ, -⟩ := C.std
  ext p
  constructor
  · rintro ⟨hp, hT⟩
    exact ⟨⟨hp, by linarith only [hΔ, hT rfl]⟩, hT rfl⟩
  · rintro ⟨⟨hp, -⟩, hT⟩
    exact ⟨hp, fun _ => hT⟩

include C in
theorem edgeParent_rank_near_four_delta (hσ : σc ≤ 1 / 4) (hb : b ≤ 1 / (1000 * Δ)) {p : W.Carrier}
    (hp : p ∈ C.edgeParentSet_near_four_delta) : C.toChain.stageRank 1 p = 1 := by
  obtain ⟨-, hΔ, -⟩ := C.std
  exact C.edgeParent_rank hσ hb ⟨hp.1, by linarith only [hΔ, hp.2]⟩

include C in
theorem exists_active_of_edgeSource (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hq : q ∈ S.edgeSource j) :
    ∃ O : CloudManifold (gafStageDim 1) Kj (Ξ 1) (cw 1)
      ((actualSlots S).stageCloud 1) ((actualSlots S).stageCloudEnlarged 1)
      (DP.stageRadius 1 (Sg 1)) (DP.stagePlane 1), C.toChain.slot 1 = .active O := by
  obtain ⟨-, hΔ, -⟩ := C.std
  obtain ⟨hd, hη, ht⟩ := hq
  rcases hsl : C.toChain.slot 1 with O | ⟨hc, he⟩
  · exact ⟨O, rfl⟩
  · exfalso
    have hmem : q ∈ (actualSlots S).stageCore 1 :=
      Set.mem_iUnion₂.mpr ⟨Sum.inr (Sum.inr j), rfl, hd,
        by linarith only [hΔ, hη], by linarith only [hΔ, ht]⟩
    exact (Set.eq_empty_iff_forall_notMem.mp hc) q hmem

include C in
theorem edge_localization_near_four_delta (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (j : S.EdgeIdx) {p : W.Carrier}
    (hp : C.toChain.stageMap 1 p ∈
      ratioPiece (S.edgeKappa j) (S.edgeMarker j) (S.rho j.1) Δ)
    (hT : C.toChain.heightRatio p < 41 / 10 * Δ) :
    ∃ q : W.pieceInterior ⊤, q.val = p ∧ q ∈ S.edgeSource j ∧
      |S.edgeEta j.1 q| < 401 / 100 * Δ := by
  obtain ⟨-, hΔ0, -, -, -, -, -, -, -, hΔ1, -⟩ := C.std
  obtain ⟨q, rfl, hd, hη, ht6⟩ := C.edge_loc5 j hp
    (by linarith only [hΔ0, hT])
  obtain ⟨-, hhigh⟩ := C.edge_height_band hc hC j hd
    (by linarith only [hΔ0, hη]) ht6
  have ht5 : S.edgeHeightRaw q < 5 * Δ := by
    rcases le_or_gt (S.edgeHeightRaw q) (2 * Δ) with h2 | h2
    · linarith only [hΔ0, h2]
    · have := (abs_lt.mp (hhigh h2.le)).1
      linarith only [hΔ1, hT, this]
  exact ⟨q, rfl, ⟨hd, by linarith only [hΔ0, hη], ht5⟩, hη⟩

include C in
theorem edgeParent_sub (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000) :
    C.edgeParentSet_near_four_delta ⊆ C.toChain.stageMap 1 ⁻¹' C.baseSet 1 := by
  obtain ⟨-, hΔ0, -⟩ := C.std
  intro p hp
  by_cases hT4 : C.toChain.heightRatio p ≤ 4 * Δ
  · exact ⟨p, ⟨hp.1, fun _ => hT4⟩, rfl⟩
  push Not at hT4
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp.1
  obtain ⟨q, rfl, hqY, hη⟩ := C.edge_localization_near_four_delta hc hC j hj hp.2
  set a := S.edgeKappa j (C.toChain.stageMap 1 q.val) with ha_def
  have hga : S.edgeRatio j (C.toChain.E q.val) = a := (C.edgeKappa_stageMap j _).symm
  have ha : |a| < 81 / 20 * Δ := by
    have hcl := C.edge_value_close j hqY.1
      (by linarith only [hΔ0, hqY.2.1]) (by linarith only [hΔ0, hqY.2.2])
    rw [← hga]
    have h1 := abs_sub_abs_le_abs_sub (S.edgeRatio j (C.toChain.E q.val))
      (S.edgeEta j.1 q)
    obtain ⟨-, -, -, -, -, -, -, -, -, hΔ1, -⟩ := C.std
    linarith only [hcl, h1, hη, hΔ1]
  set δ' := C.toChain.heightRatio q.val - 4 * Δ with hδ'
  have hδ0 : 0 ≤ δ' := by linarith only [hT4, hδ']
  have hδ1 : δ' ≤ Δ / 10 := by linarith only [hp.2, hδ']
  obtain ⟨hpc, -⟩ := C.edgeDisk_preconnected_nonempty hμ hτ hσc hb hc hC hε0 hε hγc hγc1
    hβc1 j ha hδ0 hδ1
  obtain ⟨-, ⟨q₀, hq₀⟩⟩ := C.edgeDisk_preconnected_nonempty hμ hτ hσc hb hc hC hε0 hε hγc
    hγc1 hβc1 j ha le_rfl (by positivity)
  obtain ⟨O, hO⟩ := C.exists_active_of_edgeSource j hqY
  have hconst := C.edge_native_const (by linarith only [hσc]) hb O hO j hpc (fun x hx => hx.1)
    (a := a) (fun x hx => by rw [C.edgeKappa_stageMap]; exact hx.2.1)
  have hqD : q ∈ {x | x ∈ S.edgeSource j ∧ S.edgeRatio j (C.toChain.E x.val) = a ∧
      C.toChain.heightRatio x.val - δ' ≤ 4 * Δ} := ⟨hqY, hga, by linarith only [hδ']⟩
  have hq₀D : q₀ ∈ {x | x ∈ S.edgeSource j ∧ S.edgeRatio j (C.toChain.E x.val) = a ∧
      C.toChain.heightRatio x.val - δ' ≤ 4 * Δ} :=
    ⟨hq₀.1, hq₀.2.1, by linarith only [hδ0, hq₀.2.2]⟩
  have h := hconst q hqD q₀ hq₀D
  have hff : C.toChain.stageMap 1 q.val = C.toChain.stageMap 1 q₀.val := by
    rw [C.toChain.factor 1 q.val, h, ← C.toChain.factor 1 q₀.val]
  refine ⟨q₀.val, ⟨?_, fun _ => by linarith only [hq₀.2.2]⟩, hff.symm⟩
  rw [← hff]
  exact hp.1

theorem basesCore_hemb (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2) (hd : γ + β 2 < 1 / 10)
    (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000) :
    ∀ st, Topology.IsEmbedding (fun x : C.toChain.nativeStageMap st ''
        (C.basesCore hβ2 hγ (by linarith) hb).source st =>
      C.toChain.later st x) := by
  intro st
  fin_cases st
  · exact C.circle_later_isEmbedding (by linarith) hβ2 hγ hd
  · exact C.edge_later_isEmbedding hμ hτ hσc hb hc hC hε0 hε hγc hγc1 hβc1
  · exact Topology.IsEmbedding.subtypeVal

theorem basesCore_edgeParent (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2)
    (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000) :
    IsOpen C.edgeParentSet_near_four_delta ∧
      (C.basesCore hβ2 hγ (by linarith) hb).source 1 =
        C.edgeParentSet_near_four_delta ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ} ∧
      C.edgeParentSet_near_four_delta ⊆
        C.toChain.stageMap 1 ⁻¹' (C.basesCore hβ2 hγ (by linarith) hb).base 1 ∧
      ∀ p ∈ C.edgeParentSet_near_four_delta, C.toChain.stageRank 1 p = 1 :=
  ⟨C.isOpen_edgeParentSet_near_four_delta, C.baseSource_one_eq_edgeParentSet_near_four_delta_inter_height_le,
    C.edgeParent_sub hμ hτ hσc hb hc hC hε0 hε hγc hγc1 hβc1,
    fun _ hp => C.edgeParent_rank_near_four_delta (by linarith) hb hp⟩

end BoundaryEdgeParentSet

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
