module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesStageSubmersionEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeConormalPerturbation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeTrace
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeLevelDisk
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeTransverse
public import DifferentialGeometry.Topology.Manifold.MFDeriv.Surjectivity
public import DifferentialGeometry.Topology.Manifold.MFDeriv.Affine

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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def edgePlateau (j : S.EdgeIdx) : Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace S.completion.metric
  {z | z ∈ ball j.1 (100 * Δ * S.rho j.1) ∧ |S.edgeEta j.1 z| < 8 * Δ ∧
    S.edgeHeightRaw z < 8 * Δ}

theorem isOpen_edgePlateau (j : S.EdgeIdx) : IsOpen (S.edgePlateau j) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hη : IsOpen (ball j.1 (100 * Δ * S.rho j.1) ∩
      S.family.edgeB.coord j.1 ⁻¹' Ioo (-(8 * Δ)) (8 * Δ)) :=
    (S.family.edgeB.contMDiffOn_coord hj).continuousOn.isOpen_inter_preimage isOpen_ball
      isOpen_Ioo
  have ht : IsOpen (S.edgeHeightRaw ⁻¹' Iio (8 * Δ)) :=
    isOpen_Iio.preimage S.family.continuous_edgeBHeight
  convert hη.inter ht using 1
  ext z
  simp only [edgePlateau, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioo, mem_Iio,
    abs_lt, S.edgeEta_eq_coord j z]
  tauto

theorem edgeRatio_boundaryOriginalMap_plateau (hΔ : 0 < Δ) (j : S.EdgeIdx)
    {z : W.pieceInterior ⊤} (hz : z ∈ S.edgePlateau j) :
    S.edgeRatio j (S.boundaryOriginalMap z.val) = S.edgeEta j.1 z := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  obtain ⟨hd, hη, h8⟩ := hz
  have hζ := S.edgeCutoff_eq_one hΔ j z (mem_ball.mp hd) hη h8.le
  rw [S.edgeRatio_boundaryOriginalMap, hζ, one_mul, S.edgeEta_eq_coord j z]

end BoundarySupplyCore

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem edgeAdjusted_contMDiff (j : S.EdgeIdx) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun q : W.pieceInterior ⊤ => S.edgeRatio j (C.toChain.E q.val)) :=
  (S.edgeRatio j).contDiff.comp_contMDiff
    ((C.stage_smooth 3).comp (isLocalDiffeomorph_pieceInterior_val W ⊤).contMDiff)

theorem heightRatio_interior_contMDiff :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun q : W.pieceInterior ⊤ => C.toChain.heightRatio q.val) :=
  C.heightRatio_contMDiff.comp (isLocalDiffeomorph_pieceInterior_val W ⊤).contMDiff

include C in
theorem abs_dedge_sub_deta_plateau (hΔ : 0 < Δ) {Hd : ℝ}
    (hder : ∀ (p : W.Carrier) (v : TangentSpace W.model p),
      ‖mvfderiv W.model C.toChain.E p v - mvfderiv W.model S.boundaryOriginalMap p v‖ ≤
        Hd * Real.sqrt (g.inner p v v))
    (j : S.EdgeIdx) {q : W.pieceInterior ⊤} (hq : q ∈ S.edgePlateau j)
    (hD : ENNReal.ofReal 4 ≤ distanceToBoundary W g q.val) (u : TangentSpace (𝓡 3) q) :
    |mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => S.edgeRatio j (C.toChain.E z.val)) q u -
        mvfderiv (𝓡 3) (S.edgeEta j.1) q u| ≤
      (S.rho j.1)⁻¹ * (Hd * Real.sqrt (S.completion.metric.inner q u u)) := by
  have hE : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) C.toChain.E q.val :=
    ((C.stage_smooth 3) _).mdifferentiableAt (by simp)
  have hF := C.mdifferentiableAt_original q.val
  have hev : (fun z : W.pieceInterior ⊤ =>
      S.edgeRatio j (S.boundaryOriginalMap z.val)) =ᶠ[𝓝 q] S.edgeEta j.1 := by
    filter_upwards [(S.isOpen_edgePlateau j).mem_nhds hq] with z hz
    exact S.edgeRatio_boundaryOriginalMap_plateau hΔ j hz
  exact DifferentialGeometry.Analysis.abs_mvfderiv_sub_of_germ_of_deriv_close
    (I := W.model) (Iint := 𝓡 3) (Hm := W.kind.Space) (Hint := E3)
    (g := g) (ĝ := S.completion.metric) (val := Subtype.val) (ℓ := S.edgeRatio j)
    (Mconst := (S.rho j.1)⁻¹) (Hd := Hd) (inv_nonneg.mpr (S.rho_pos j.1).le)
    (fun w => by rw [← div_eq_inv_mul]; exact S.abs_edgeRatio_le j w) C.toChain.E
    S.boundaryOriginalMap q hE hF (mdifferentiableAt_val W q) _
    hev (fun v => hder _ v) (S.inner_dval q hD) u

include C in
theorem homotopy_reg (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000) (j : S.EdgeIdx) (a : ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) {q : W.pieceInterior ⊤} (hq : q ∈ S.edgeSource j) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z : W.pieceInterior ⊤ =>
      (1 - θ) * S.edgeEta j.1 z + θ * (S.edgeRatio j (C.toChain.E z.val) - a)) q) := by
  obtain ⟨hΛ, hΔ0, hμ', hτ', hΔΛ, hV, hβ1, hb0, he, hΔ1, hLΛ, -⟩ := C.std
  have hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8 := by nlinarith only [hLΛ]
  have hb8 : b * (1000 * Δ) ≤ 1 :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 1000 * Δ)).mp hb
  obtain ⟨-, hηs, -, hdη, -⟩ := S.edge_buffer hΔ1 hμ hτ hlam hσc hb8 j
  obtain ⟨w, hw, hlt⟩ := hdη q hq
  have hηc : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S.edgeEta j.1) q :=
    hηs.contMDiffAt ((S.isOpen_edgeSource j).mem_nhds hq)
  have hg0 := (C.edgeAdjusted_contMDiff j) q
  have hgc : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z : W.pieceInterior ⊤ =>
      S.edgeRatio j (C.toChain.E z.val) - a) q := hg0.sub contMDiffAt_const
  obtain ⟨hd, hη5, ht5⟩ := hq
  have hD4 := S.four_le_distanceToBoundary_of_edge_plateau hΛ hΔ0 hμ' hτ' hΔΛ hV hβ1 hb0 he
    j hd (by linarith only [hη5, hΔ0]) (by linarith only [ht5, hΔ0])
  obtain ⟨Hd, hHd, hder0⟩ := C.stage_derivative_lt 2
  have hder : ∀ (p : W.Carrier) (v : TangentSpace W.model p),
      ‖mvfderiv W.model C.toChain.E p v - mvfderiv W.model S.boundaryOriginalMap p v‖ ≤
        Hd * Real.sqrt (g.inner p v v) := hder0
  have hpl : q ∈ S.edgePlateau j :=
    ⟨hd, by linarith only [hη5, hΔ0], by linarith only [ht5, hΔ0]⟩
  have hcl := C.abs_dedge_sub_deta_plateau hΔ0 hder j hpl hD4 w
  have hrj := S.rho_pos j.1
  rw [hw, Real.sqrt_sq hrj.le] at hcl
  have hRR : (S.rho j.1)⁻¹ * (Hd * S.rho j.1) = Hd := by field_simp
  rw [hRR] at hcl
  have hHd0 : 0 ≤ Hd := (abs_nonneg _).trans hcl
  refine DifferentialGeometry.Topology.Manifold.MFDeriv.surjective_mfderiv_of_mvfderiv_ne_zero w ?_
  have e1 := DifferentialGeometry.Manifold.mvfderiv_convex_comb θ hηc hgc w
  beta_reduce at e1
  have e2 : mvfderiv (I := 𝓡 3) (fun z : W.pieceInterior ⊤ =>
      S.edgeRatio j (C.toChain.E z.val) - a) q w =
      mvfderiv (I := 𝓡 3) (fun z : W.pieceInterior ⊤ =>
        S.edgeRatio j (C.toChain.E z.val)) q w :=
    congrArg (fun L : TangentSpace (𝓡 3) q →L[ℝ] ℝ => L w)
      (DifferentialGeometry.Topology.Manifold.MFDeriv.mfderiv_sub_const (I := 𝓡 3)
        (f := fun z : W.pieceInterior ⊤ => S.edgeRatio j (C.toChain.E z.val)) (x := q) a)
  rw [e1, e2]
  have h1 := (abs_le.mp hcl).1
  have h2 : θ * (-Hd) ≤ θ * (mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ =>
      S.edgeRatio j (C.toChain.E z.val)) q w - mvfderiv (𝓡 3) (S.edgeEta j.1) q w) :=
    mul_le_mul_of_nonneg_left h1 hθ.1
  have h3 : θ * Hd ≤ 1 * Hd := mul_le_mul_of_nonneg_right hθ.2 hHd0
  intro h0
  nlinarith only [hlt, hHd, hc, h2, h3, h0]

include C in
theorem homotopy_rim_region (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 41 / 10 * Δ) (h39 : 19 / 5 * Δ < S.edgeHeightRaw q)
    (h41 : S.edgeHeightRaw q < 21 / 5 * Δ) :
    ENNReal.ofReal 4 ≤ distanceToBoundary W g q.val ∧ q ∈ S.edgeRegion j ∧
      |C.toChain.height q.val - S.edgeSmoothing q| < c 2 * S.rho q.val ∧
      99 / 100 < S.rho q.val / S.rho j.1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  obtain ⟨hΛ, hΔ0, -, -, hΔΛ, hV, hβ1, hb, -, hΔ1, hLΛ, -⟩ := C.std
  have hj : j.1 ∈ S.family.edgeB.centres := (Set.Finite.mem_toFinset _).mp j.2
  have hj10 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
    lt_trans (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by norm_num, by norm_num⟩)
      (S.family.edgeB.centres_subset hj)
  have hD4 := S.four_lt_distanceToBoundary_of_dist_lt hV hβ1 hb hΔ0.le hj10
    (C := 100 * Δ) (by positivity) (by linarith only [hΔ0]) hd
  have hrj := S.rho_pos j.1
  have hρ99 : 99 / 100 < S.rho q.val / S.rho j.1 := by
    have h := S.abs_rho_sub_le_of_dist_lt hΛ hΔ1 hV hβ1 hb hj10 (r := 100 * Δ)
      (by positivity) (by linarith only [hΔ0]) hd
    have h1 := (abs_le.mp h).1
    have hsmall : 100 * Δ * Λ < 1 / 100 := by nlinarith only [hLΛ]
    have hproduct := mul_lt_mul_of_pos_right hsmall hrj
    rw [lt_div_iff₀ hrj]
    nlinarith only [h1, hproduct]
  have hAF := C.stage_error_lt 2 q.val
  have hAerr : |C.toChain.height q.val - S.heightCoord (S.boundaryOriginalMap q.val)| <
      c 2 * S.rho q.val := by
    have h1 := S.abs_heightFun_le (C.toChain.E q.val - S.boundaryOriginalMap q.val)
    rw [map_sub] at h1
    exact h1.trans_lt hAF
  have hη8 : |S.edgeEta j.1 q| < 8 * Δ := by linarith only [hη, hΔ0]
  have hm := S.edgeBMarker_eq_one hΔ0 j q hd hη8
    (by linarith only [h39, hΔ0]) (by linarith only [h41, hΔ0])
  have hAFe : S.heightCoord (S.boundaryOriginalMap q.val) = S.edgeSmoothing q := by
    rw [S.heightCoord_boundaryOriginalMap, hm, one_mul]
    rfl
  rw [hAFe] at hAerr
  have hreg : q ∈ S.edgeRegion j :=
    ⟨mem_ball.mpr hd, hη8, by linarith only [h39, hΔ0], by linarith only [h41, hΔ0]⟩
  exact ⟨hD4.le, hreg, hAerr, hρ99⟩

include C in
theorem homotopy_face_pair (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (j : S.EdgeIdx) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1)
    (hη41 : |S.edgeEta j.1 q| < 41 / 10 * Δ) (h39 : 19 / 5 * Δ < S.edgeHeightRaw q)
    (h41 : S.edgeHeightRaw q < 21 / 5 * Δ) (y : ℝ × ℝ) :
    ∃ v : TangentSpace (𝓡 3) q,
      (1 - θ) * mvfderiv (𝓡 3) (S.edgeEta j.1) q v + θ * mvfderiv (𝓡 3)
          (fun z : W.pieceInterior ⊤ => S.edgeRatio j (C.toChain.E z.val)) q v = y.1 ∧
        (1 - θ) * mvfderiv (𝓡 3)
          (fun z : W.pieceInterior ⊤ => S.edgeSmoothing z / S.rho z.val) q v +
          θ * mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => C.toChain.heightRatio z.val) q v =
          y.2 := by
  obtain ⟨hΛ, hΔ0, -, -, -, -, -, -, -, hΔ1, -, -⟩ := C.std
  obtain ⟨hD4, hreg, hAP, hρ99⟩ := C.homotopy_rim_region j hd hη41 h39 h41
  obtain ⟨Hd, hHd, hder0⟩ := C.stage_derivative_lt 2
  have hder : ∀ (p : W.Carrier) (v : TangentSpace W.model p),
      ‖mvfderiv W.model C.toChain.E p v - mvfderiv W.model S.boundaryOriginalMap p v‖ ≤
        Hd * Real.sqrt (g.inner p v v) := hder0
  have hrj := S.rho_pos j.1
  have hρq := S.rho_pos q.val
  have hκ : 0 ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ :=
    mul_nonneg (by linarith only [C.scaleBlend_bounds.1]) hΛ
  have hΛκ : Λ ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ := by
    have hconst := mul_le_mul_of_nonneg_right (C.scaleBlend_bounds.1) hΛ
    linarith only [hconst, hΛ]
  have hηle : |S.edgeEta j.1 q| ≤ 10 * Δ := by linarith only [hη41, hΔ0]
  have h1' : Δ / 10 ≤ S.edgeHeightRaw q := by linarith only [h39, hΔ0]
  have h2' : S.edgeHeightRaw q ≤ 10 * Δ := by linarith only [h41, hΔ0]
  have hsph : ∀ u : TangentSpace (𝓡 3) q, S.completion.metric.inner q u u = S.rho j.1 ^ 2 →
      Real.sqrt (S.completion.metric.inner q u u) = S.rho j.1 := fun u hu => by
    rw [hu, Real.sqrt_sq hrj.le]
  have hsg : ∀ u : TangentSpace (𝓡 3) q, S.completion.metric.inner q u u = S.rho j.1 ^ 2 →
      Real.sqrt (g.inner q.val (mfderiv (𝓡 3) W.model Subtype.val q u)
        (mfderiv (𝓡 3) W.model Subtype.val q u)) = S.rho j.1 := fun u hu => by
    rw [S.inner_dval q hD4 u, hsph u hu]
  have hs := (C.scaleBlend_bounds.2 q.val).2.1
  have hS : |C.toChain.scale q.val / S.rho j.1 - S.rho q.val / S.rho j.1| ≤
      100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * (S.rho q.val / S.rho j.1) := by
    rw [← sub_div, abs_div, abs_of_pos hrj, div_le_iff₀ hrj]
    calc |C.toChain.scale q.val - S.rho q.val| ≤
          100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * S.rho q.val := hs
      _ = 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * (S.rho q.val / S.rho j.1) *
          S.rho j.1 := by field_simp
  have hB : |C.toChain.height q.val / S.rho j.1 - S.edgeSmoothing q / S.rho j.1| <
      c 2 * (S.rho q.val / S.rho j.1) := by
    rw [← sub_div, abs_div, abs_of_pos hrj, div_lt_iff₀ hrj]
    calc |C.toChain.height q.val - S.edgeSmoothing q| < c 2 * S.rho q.val := hAP
      _ = c 2 * (S.rho q.val / S.rho j.1) * S.rho j.1 := by field_simp
  have hnorm : S.edgeSmoothing q / S.rho j.1 / (S.rho q.val / S.rho j.1) =
      S.edgeHeightRaw q := by
    rw [S.edgeHeightRaw_eq]
    field_simp
  have ht0 : 0 ≤ S.edgeSmoothing q / S.rho j.1 / (S.rho q.val / S.rho j.1) := by
    rw [hnorm, S.edgeHeightRaw_eq]
    exact div_nonneg (S.edgeSmoothing_nonneg q) hρq.le
  have hco := S.edge_conorm hγc hγc1 hβc1 j hd hηle h1' h2'
  let dη : TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ := mvfderiv (𝓡 3) (S.edgeEta j.1) q
  let dg : TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ :=
    mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => S.edgeRatio j (C.toChain.E z.val)) q
  let dt : TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ :=
    mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => S.edgeSmoothing z / S.rho z.val) q
  let dT : TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ :=
    mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => C.toChain.heightRatio z.val) q
  have hpert := rim_pert_lt_half
    {u : TangentSpace (𝓡 3) q | S.completion.metric.inner q u u = S.rho j.1 ^ 2} dη
    (mvfderiv (𝓡 3) S.edgeSmoothing q : TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ)
    (mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => S.rho z.val) q : TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ)
    (mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => C.toChain.height z.val) q :
      TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ)
    (mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => C.toChain.scale z.val) q :
      TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ) dg dt dT
    hrj hρ99 hS hB ht0 (by rw [hnorm]; linarith only [h41, hΔ0]) hΔ1 hκ hC hc
    (fun u => S.dt_quotient j hd hηle h1' h2' u)
    (fun u => C.dT_quotient q u)
    (fun u hu => by
      have h := C.abs_dscale_le q u
      rw [hsg u hu] at h
      exact h.trans_eq (by ring))
    (fun u hu => by
      have h := abs_drho_le (S := S) hΛ q u
      rw [hsg u hu] at h
      exact h.trans (mul_le_mul_of_nonneg_right hΛκ hrj.le))
    (fun u hu => by
      have h := C.abs_dheight_sub_dsmoothing hΔ0 hder j hreg hD4 u
      rw [hsph u hu] at h
      exact h.trans_lt (mul_lt_mul_of_pos_right hHd hrj))
    (fun u hu => by
      have h := S.abs_dedgeSmoothing_le hε0 j hd hηle h1' h2' u
      rw [hsph u hu] at h
      exact h.trans_lt (mul_lt_mul_of_pos_right (by linarith only [hε]) hrj))
    (fun u hu => by
      have h := C.abs_dedge_sub_deta hΔ0 hder j hreg hD4 u
      rw [hsph u hu] at h
      refine h.trans_lt ?_
      calc (S.rho j.1)⁻¹ * (Hd * S.rho j.1) = Hd := by field_simp
        _ < c 2 := hHd)
  have hsurj := homotopy_pair_surjective_of_conorm
    {u : TangentSpace (𝓡 3) q | S.completion.metric.inner q u u = S.rho j.1 ^ 2} dη dt dg dT
    ((1 - θ) • dη + θ • dg) ((1 - θ) • dt + θ • dT) hθ (fun v => rfl) (fun v => rfl) hco hpert
  obtain ⟨v, hv⟩ := hsurj y
  exact ⟨v, congrArg Prod.fst hv, congrArg Prod.snd hv⟩

theorem continuous_edgeHeightRaw (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε
    γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM) : Continuous S.edgeHeightRaw := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  exact S.family.continuous_edgeBHeight

theorem edgeH0_eventuallyEq (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε
    γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM) (hΔ0 : 0 < Δ) {q : W.pieceInterior ⊤}
    (hq : 2 * Δ < S.edgeHeightRaw q) :
    S.edgeH0 =ᶠ[𝓝 q]
      (fun z : W.pieceInterior ⊤ => S.edgeSmoothing z / S.rho z.val) := by
  have ho : IsOpen (S.edgeHeightRaw ⁻¹' Ioi (2 * Δ)) :=
    isOpen_Ioi.preimage (continuous_edgeHeightRaw S)
  filter_upwards [ho.mem_nhds hq] with z hz
  exact edgeRowHeight_eq_self (F := S.edgeSmoothing) (ρ := fun x => S.rho x.val)
    hΔ0 (le_of_lt hz)

include C in
theorem homotopy_face (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (j : S.EdgeIdx) {a θ δ : ℝ} (ha : |a| < 81 / 20 * Δ) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ Δ / 10) {q : W.pieceInterior ⊤} (hq : q ∈ S.edgeSource j)
    (hfib : (1 - θ) * S.edgeEta j.1 q +
      θ * (S.edgeRatio j (C.toChain.E q.val) - a) = 0)
    (hrim : (1 - θ) * S.edgeH0 q + θ * (C.toChain.heightRatio q.val - δ) = 4 * Δ) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z : W.pieceInterior ⊤ =>
      ((1 - θ) * S.edgeEta j.1 z + θ * (S.edgeRatio j (C.toChain.E z.val) - a),
        (1 - θ) * S.edgeH0 z + θ * (C.toChain.heightRatio z.val - δ))) q) := by
  obtain ⟨hΛ, hΔ0, -, -, -, -, -, -, -, hΔ1, hLΛ, -⟩ := C.std
  have hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8 := by nlinarith only [hLΛ]
  have hb8 : b * (1000 * Δ) ≤ 1 :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 1000 * Δ)).mp hb
  obtain ⟨-, hηs, hHs, -, -⟩ := S.edge_buffer hΔ1 hμ hτ hlam hσc hb8 j
  have hYn := (S.isOpen_edgeSource j).mem_nhds hq
  have hηc : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S.edgeEta j.1) q := hηs.contMDiffAt hYn
  have hHc : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ S.edgeH0 q := hHs.contMDiffAt hYn
  have hg0 := (C.edgeAdjusted_contMDiff j) q
  have hgc : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z : W.pieceInterior ⊤ =>
      S.edgeRatio j (C.toChain.E z.val) - a) q := hg0.sub contMDiffAt_const
  have hT0 := (C.heightRatio_interior_contMDiff) q
  have hTc : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z : W.pieceInterior ⊤ =>
      C.toChain.heightRatio z.val - δ) q := hT0.sub contMDiffAt_const
  obtain ⟨hη41, -, hrimt⟩ := C.edge_trace hc hC j ha hθ hδ0 hδ hq hfib hrim.le
  obtain ⟨h39, h41⟩ := hrimt hrim
  have hdH := DifferentialGeometry.Analysis.mvfderiv_congr_of_eventuallyEq (I := 𝓡 3) (edgeH0_eventuallyEq S hΔ0 (by linarith only [h39, hΔ0]))
  refine DifferentialGeometry.Topology.Manifold.MFDeriv.surjective_mfderiv_prodMk_of_mvfderiv
    ((contMDiffAt_const.mul hηc).add (contMDiffAt_const.mul hgc))
    ((contMDiffAt_const.mul hHc).add (contMDiffAt_const.mul hTc)) fun y => ?_
  obtain ⟨v, hv1, hv2⟩ := C.homotopy_face_pair hc hC hε0 hε hγc hγc1 hβc1 j hθ hq.1 hη41 h39
    h41 y
  refine ⟨v, ?_, ?_⟩
  · have e1 := DifferentialGeometry.Manifold.mvfderiv_convex_comb θ hηc hgc v
    beta_reduce at e1
    have e2 : mvfderiv (I := 𝓡 3) (fun z : W.pieceInterior ⊤ =>
        S.edgeRatio j (C.toChain.E z.val) - a) q v =
        mvfderiv (I := 𝓡 3) (fun z : W.pieceInterior ⊤ =>
          S.edgeRatio j (C.toChain.E z.val)) q v :=
      congrArg (fun L : TangentSpace (𝓡 3) q →L[ℝ] ℝ => L v)
        (DifferentialGeometry.Topology.Manifold.MFDeriv.mfderiv_sub_const (I := 𝓡 3)
          (f := fun z : W.pieceInterior ⊤ => S.edgeRatio j (C.toChain.E z.val)) (x := q) a)
    rw [e1, e2]
    exact hv1
  · have e1 := DifferentialGeometry.Manifold.mvfderiv_convex_comb θ hHc hTc v
    beta_reduce at e1
    have e2 : mvfderiv (I := 𝓡 3) (fun z : W.pieceInterior ⊤ =>
        C.toChain.heightRatio z.val - δ) q v =
        mvfderiv (I := 𝓡 3) (fun z : W.pieceInterior ⊤ => C.toChain.heightRatio z.val) q v :=
      congrArg (fun L : TangentSpace (𝓡 3) q →L[ℝ] ℝ => L v)
        (DifferentialGeometry.Topology.Manifold.MFDeriv.mfderiv_sub_const (I := 𝓡 3)
          (f := fun z : W.pieceInterior ⊤ => C.toChain.heightRatio z.val) (x := q) δ)
    rw [e1, e2, hdH]
    exact hv2

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
