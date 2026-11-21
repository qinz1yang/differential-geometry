module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainEScaleB
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeCollarConormOn
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeParent
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeRimBlocks
public import DifferentialGeometry.Geometry.Collapse.EdgeDisk.HeightQuotient
public import DifferentialGeometry.Analysis.Calculus.Derivative.QuotientDifference
public import DifferentialGeometry.Analysis.LinearAlgebra.Conorm
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeConormalPerturbation
public import DifferentialGeometry.Geometry.Metric.Rank.PlanarObstruction

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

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
theorem mvfderiv_clm_comp_val {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ℓ : H →L[ℝ] ℝ) (f : W.Carrier → H) (q : W.pieceInterior ⊤)
    (hf : MDifferentiableAt W.model 𝓘(ℝ, H) f q.val) (u : TangentSpace (𝓡 3) q) :
    mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => ℓ (f z.val)) q u =
      ℓ (mvfderiv W.model f q.val (mfderiv (𝓡 3) W.model Subtype.val q u)) := by
  have hl : MDifferentiableAt W.model 𝓘(ℝ, ℝ) (fun y => ℓ (f y)) q.val :=
    ℓ.differentiableAt.mdifferentiableAt.comp q.val hf
  rw [mvfderiv_comp_val W (fun y => ℓ (f y)) q hl u, DifferentialGeometry.Analysis.mvfderiv_clm_comp ℓ hf]

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

theorem inner_dval (q : W.pieceInterior ⊤)
    (hD : ENNReal.ofReal 4 ≤ distanceToBoundary W g q.val) (u : TangentSpace (𝓡 3) q) :
    g.inner q.val (mfderiv (𝓡 3) W.model Subtype.val q u)
        (mfderiv (𝓡 3) W.model Subtype.val q u) = S.completion.metric.inner q u u :=
  inner_mfderiv_val W g S.completion.metric
    (fun x hx => S.completion.inner_eq_on_agree x (S.completion.far_subset_agree hx)) q hD u u

def heightFun :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).comp
    (blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
      (Sum.inl S.edgeTag))

theorem heightFun_apply
    (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.heightFun z = S.heightCoord z :=
  rfl

theorem abs_heightFun_le
    (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    |S.heightFun z| ≤ ‖z‖ :=
  DifferentialGeometry.Geometry.Collapse.abs_proj_blockVector_le (Sum.inl S.edgeTag) z

theorem edge_conorm (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| ≤ 10 * Δ) (h1 : Δ / 10 ≤ S.edgeHeightRaw q)
    (h2 : S.edgeHeightRaw q ≤ 10 * Δ) :
    ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 → ∃ u : TangentSpace (𝓡 3) q,
      S.completion.metric.inner q u u = S.rho j.1 ^ 2 ∧
      9 / 10 < mvfderiv (𝓡 3) (S.edgeEta j.1) q u * ξ 0 +
        mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => S.edgeSmoothing z / S.rho z.val) q u *
          ξ 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj : j.1 ∈ S.family.edgeB.centres := (Set.Finite.mem_toFinset _).mp j.2
  have hx : q ∈ ball j.1 (100 * Δ * S.rho j.1) := mem_ball.mpr hd
  have hηfun : S.edgeEta j.1 = S.family.edgeB.coord j.1 :=
    funext fun z => S.edgeEta_eq_coord j z
  have hη' : |S.family.edgeB.coord j.1 q| ≤ 10 * Δ := by
    rw [← hηfun]
    exact hη
  obtain ⟨-, hco⟩ := S.family.edgeB.collar_conorm hγc hγc1 hβc1 hj hx hη' h1 h2
  have hηc : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (S.family.edgeB.coord j.1) q :=
    (S.family.edgeB.contMDiffOn_coord hj).contMDiffAt (isOpen_ball.mem_nhds hx)
  have htc : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      (fun y => S.family.edgeB.smoothing y / S.rho y.val) q :=
    S.family.edgeB.contMDiffAt_height_of_collar hj hx hη' h1 h2
  have hFc : ∀ k, ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (![S.family.edgeB.coord j.1,
      fun y => S.family.edgeB.smoothing y / S.rho y.val] k) q := fun k => by
    fin_cases k
    · exact hηc
    · exact htc
  intro ξ hξ
  obtain ⟨u, hu, h9⟩ := hco ξ hξ
  refine ⟨u, hu, ?_⟩
  rw [DifferentialGeometry.MetricGeometry.inner_fin_two, Comparison.Toponogov.edgeReferenceCoordinates_derivative hFc u 0,
    Comparison.Toponogov.edgeReferenceCoordinates_derivative hFc u 1] at h9
  rw [hηfun]
  exact h9

theorem edgeSmoothing_nonneg (z : W.pieceInterior ⊤) : 0 ≤ S.edgeSmoothing z := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  exact S.family.edgeB.smoothing_nonneg z

theorem mdifferentiableAt_edgeSmoothing (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| ≤ 10 * Δ) (h1 : Δ / 10 ≤ S.edgeHeightRaw q)
    (h2 : S.edgeHeightRaw q ≤ 10 * Δ) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) S.edgeSmoothing q := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj : j.1 ∈ S.family.edgeB.centres := (Set.Finite.mem_toFinset _).mp j.2
  have hx : q ∈ ball j.1 (100 * Δ * S.rho j.1) := mem_ball.mpr hd
  have hη' : |S.family.edgeB.coord j.1 q| ≤ 10 * Δ := by
    rw [← S.edgeEta_eq_coord j q]
    exact hη
  have htc : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      (fun y => S.family.edgeB.smoothing y / S.rho y.val) q :=
    S.family.edgeB.contMDiffAt_height_of_collar hj hx hη' h1 h2
  have hρd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z : W.pieceInterior ⊤ => S.rho z.val) q :=
    ((S.scale_spec.1 q.val).mdifferentiableAt (by simp)).comp q (mdifferentiableAt_val W q)
  have hfun : S.edgeSmoothing = fun y : W.pieceInterior ⊤ =>
      (S.family.edgeB.smoothing y / S.rho y.val) * S.rho y.val := funext fun y => by
    have := S.rho_pos y.val
    change S.family.edgeB.smoothing y = _
    field_simp
  rw [hfun]
  exact (htc.mdifferentiableAt (by simp)).mul hρd

theorem dt_quotient (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| ≤ 10 * Δ) (h1 : Δ / 10 ≤ S.edgeHeightRaw q)
    (h2 : S.edgeHeightRaw q ≤ 10 * Δ) (u : TangentSpace (𝓡 3) q) :
    mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => S.edgeSmoothing z / S.rho z.val) q u =
      (S.rho q.val)⁻¹ * mvfderiv (𝓡 3) S.edgeSmoothing q u -
        S.edgeSmoothing q * (S.rho q.val ^ 2)⁻¹ *
          mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => S.rho z.val) q u := by
  let _ := inducedMetricSpace S.completion.metric
  have hFd := S.mdifferentiableAt_edgeSmoothing j hd hη h1 h2
  have hρd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z : W.pieceInterior ⊤ => S.rho z.val) q :=
    ((S.scale_spec.1 q.val).mdifferentiableAt (by simp)).comp q (mdifferentiableAt_val W q)
  exact mvfderiv_div_apply (F := S.edgeSmoothing)
    (ρ := fun z : W.pieceInterior ⊤ => S.rho z.val) hFd hρd (S.rho_pos q.val).ne' u

theorem abs_dedgeSmoothing_le (hε0 : 0 ≤ ε) (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| ≤ 10 * Δ) (h1 : Δ / 10 ≤ S.edgeHeightRaw q)
    (h2 : S.edgeHeightRaw q ≤ 10 * Δ) (u : TangentSpace (𝓡 3) q) :
    |mvfderiv (𝓡 3) S.edgeSmoothing q u| ≤
      (1 + ε) * Real.sqrt (S.completion.metric.inner q u u) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hFd := S.mdifferentiableAt_edgeSmoothing j hd hη h1 h2
  have hlip : LipschitzWith (Real.toNNReal (1 + ε)) S.edgeSmoothing :=
    S.family.edgeB.lipschitz_smoothing
  exact Geodesic.abs_mvfderiv_le_of_lipschitzWith_riemannianEDistOf S.completion.metric
    (inducedMetricSpace_hmetric S.completion.metric) (by linarith) hlip hFd u

theorem abs_rho_sub_le_of_dist_lt (hΛ : 0 ≤ Λ) (hΔ1 : 1 ≤ Δ) (hV : 0 ≤ V)
    (hβ1 : 0 < β 1) (hb : 0 < b) {j q : W.pieceInterior ⊤}
    (hj : ENNReal.ofReal 10 < distanceToBoundary W g j) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 2000000 * Δ)
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j < r * S.rho j) :
    |S.rho q - S.rho j| ≤ Λ * (r * S.rho j) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hΔ : 0 < Δ := by linarith
  have htr := (S.transportBall j hj).2
  have hK0 := baseConstant_le_augmentedConstant hΔ hV hβ1 hb
  have hrj := S.rho_pos j
  have hqK : q ∈ ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * S.rho j) := by
    rw [mem_ball]
    refine hq.trans_le (mul_le_mul_of_nonneg_right ?_ hrj.le)
    linarith
  have hjK : j ∈ ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * S.rho j) :=
    mem_ball_self (mul_pos (by nlinarith) hrj)
  have hdist : riemannianEDistOf g q.val j.val = edist q j := htr q hqK j hjK
  have hedist : edist q j < ENNReal.ofReal (r * S.rho j) := edist_lt_ofReal.mpr hq
  have hlip := S.scale_spec.2.1 q.val j.val
  have h1 : ENNReal.ofReal |S.rho q.val - S.rho j.val| ≤ ENNReal.ofReal (Λ * (r * S.rho j)) := by
    refine hlip.trans ?_
    rw [hdist, ENNReal.ofReal_mul hΛ]
    exact mul_le_mul_right hedist.le _
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

end BoundarySupplyCore

omit [ConnectedSpace W.Carrier] in
theorem abs_dclm_sub_germ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ℓ : H →L[ℝ] ℝ) {M Hd : ℝ} (hM0 : 0 ≤ M) (hM : ∀ w, |ℓ w| ≤ M * ‖w‖)
    (E F : W.Carrier → H) (q : W.pieceInterior ⊤)
    (hE : MDifferentiableAt W.model 𝓘(ℝ, H) E q.val)
    (hF : MDifferentiableAt W.model 𝓘(ℝ, H) F q.val) (φ : W.pieceInterior ⊤ → ℝ)
    (hev : (fun z : W.pieceInterior ⊤ => ℓ (F z.val)) =ᶠ[𝓝 q] φ)
    (hder : ∀ v : TangentSpace W.model q.val,
      ‖mvfderiv W.model E q.val v - mvfderiv W.model F q.val v‖ ≤
        Hd * Real.sqrt (g.inner q.val v v))
    (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))
    (hnorm : ∀ u : TangentSpace (𝓡 3) q, g.inner q.val (mfderiv (𝓡 3) W.model Subtype.val q u)
      (mfderiv (𝓡 3) W.model Subtype.val q u) = ĝ.inner q u u)
    (u : TangentSpace (𝓡 3) q) :
    |mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => ℓ (E z.val)) q u - mvfderiv (𝓡 3) φ q u| ≤
      M * (Hd * Real.sqrt (ĝ.inner q u u)) :=
  DifferentialGeometry.Analysis.abs_mvfderiv_sub_of_germ_of_deriv_close
    (I := W.model) (Iint := 𝓡 3) (Hm := W.kind.Space) (Hint := E3)
    (g := g) (ĝ := ĝ) (val := Subtype.val) (ℓ := ℓ) (Mconst := M) (Hd := Hd)
    hM0 hM E F q hE hF (mdifferentiableAt_val W q) φ hev hder hnorm u

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM)

theorem edgeRatio_stageProj_one (j : S.EdgeIdx)
    (x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    S.edgeRatio j ((actualSlots S).stageProj 1 x) = S.edgeRatio j x := by
  have hmem : (Sum.inl (.inr (.inr (.inl j))) : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) ∈
      (actualSlots S).stageTagsAug 1 := by
    unfold BoundaryInteriorSlots.stageTagsAug
    rw [Finset.mem_disjSum]
    exact Or.inl ⟨.inr (.inr (.inl j)), BoundarySupplyCore.mem_stageTags_one.mpr rfl, rfl⟩
  have h : S.edgeVector j ((actualSlots S).stageProj 1 x) =
      S.edgeVector j x := by
    unfold BoundarySupplyCore.edgeVector BoundaryInteriorSlots.stageProj
    simp only [blockVectorCLM_apply, blockRestrict_apply, hmem, ite_true]
  unfold BoundarySupplyCore.edgeRatio
  simp only [smul_apply, ContinuousLinearMap.comp_apply, h]

end BoundarySupply

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem abs_dheight_sub_dsmoothing (hΔ : 0 < Δ) {Hd : ℝ}
    (hder : ∀ (p : W.Carrier) (v : TangentSpace W.model p),
      ‖mvfderiv W.model C.toChain.E p v - mvfderiv W.model S.boundaryOriginalMap p v‖ ≤
        Hd * Real.sqrt (g.inner p v v))
    (j : S.EdgeIdx) {q : W.pieceInterior ⊤} (hq : q ∈ S.edgeRegion j)
    (hD : ENNReal.ofReal 4 ≤ distanceToBoundary W g q.val) (u : TangentSpace (𝓡 3) q) :
    |mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => C.toChain.height z.val) q u -
        mvfderiv (𝓡 3) S.edgeSmoothing q u| ≤
      Hd * Real.sqrt (S.completion.metric.inner q u u) := by
  have hE : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) C.toChain.E q.val :=
    ((C.stage_smooth 3) _).mdifferentiableAt (by simp)
  have hF := C.mdifferentiableAt_original q.val
  have hev : (fun z : W.pieceInterior ⊤ => S.heightFun (S.boundaryOriginalMap z.val)) =ᶠ[𝓝 q]
      S.edgeSmoothing := by
    filter_upwards [(S.isOpen_edgeRegion j).mem_nhds hq] with z hz
    exact S.heightCoord_boundaryOriginalMap_eq hΔ j hz
  have h := DifferentialGeometry.Analysis.abs_mvfderiv_sub_of_germ_of_deriv_close
    (I := W.model) (Iint := 𝓡 3) (Hm := W.kind.Space) (Hint := E3)
    (g := g) (ĝ := S.completion.metric) (val := Subtype.val) (ℓ := S.heightFun)
    (Mconst := 1) (Hd := Hd) zero_le_one
    (fun w => (one_mul ‖w‖).symm ▸ S.abs_heightFun_le w) C.toChain.E
    S.boundaryOriginalMap q hE hF (mdifferentiableAt_val W q) _ hev (fun v => hder _ v)
    (S.inner_dval q hD) u
  rw [one_mul] at h
  exact h

include C in
theorem abs_dedge_sub_deta (hΔ : 0 < Δ) {Hd : ℝ}
    (hder : ∀ (p : W.Carrier) (v : TangentSpace W.model p),
      ‖mvfderiv W.model C.toChain.E p v - mvfderiv W.model S.boundaryOriginalMap p v‖ ≤
        Hd * Real.sqrt (g.inner p v v))
    (j : S.EdgeIdx) {q : W.pieceInterior ⊤} (hq : q ∈ S.edgeRegion j)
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
    filter_upwards [(S.isOpen_edgeRegion j).mem_nhds hq] with z hz
    exact S.edgeRatio_boundaryOriginalMap_eq hΔ j hz
  exact DifferentialGeometry.Analysis.abs_mvfderiv_sub_of_germ_of_deriv_close
    (I := W.model) (Iint := 𝓡 3) (Hm := W.kind.Space) (Hint := E3)
    (g := g) (ĝ := S.completion.metric) (val := Subtype.val) (ℓ := S.edgeRatio j)
    (Mconst := (S.rho j.1)⁻¹) (Hd := Hd) (inv_nonneg.mpr (S.rho_pos j.1).le)
    (fun w => by rw [← div_eq_inv_mul]; exact S.abs_edgeRatio_le j w) C.toChain.E
    S.boundaryOriginalMap q hE hF (mdifferentiableAt_val W q) _
    hev (fun v => hder _ v) (S.inner_dval q hD) u

include C in
theorem rim_region (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 401 / 100 * Δ) (ht : S.edgeHeightRaw q < 401 / 100 * Δ)
    (hT : C.toChain.heightRatio q.val = 4 * Δ) :
    ENNReal.ofReal 4 ≤ distanceToBoundary W g q.val ∧ q ∈ S.edgeRegion j ∧
      39 / 10 * Δ < S.edgeHeightRaw q ∧ S.edgeHeightRaw q < 41 / 10 * Δ ∧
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
    (C := 100 * Δ) (by positivity) (by linarith) hd
  have hrj := S.rho_pos j.1
  have hρ99 : 99 / 100 < S.rho q.val / S.rho j.1 := by
    have h := S.abs_rho_sub_le_of_dist_lt hΛ hΔ1 hV hβ1 hb hj10 (r := 100 * Δ)
      (by positivity) (by linarith) hd
    have h1 := (abs_le.mp h).1
    rw [lt_div_iff₀ hrj]
    nlinarith [mul_pos hΔ0 hrj, mul_nonneg hΛ (mul_pos hΔ0 hrj).le]
  have hs := (C.scaleBlend_bounds.2 q.val).2.1
  have hκ : 0 ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ :=
    mul_nonneg (by linarith [C.scaleBlend_bounds.1]) hΛ
  have hAF := C.stage_error_lt 2 q.val
  have hAerr : |C.toChain.height q.val - S.heightCoord (S.boundaryOriginalMap q.val)| <
      c 2 * S.rho q.val := by
    have h1 := S.abs_heightFun_le (C.toChain.E q.val - S.boundaryOriginalMap q.val)
    rw [map_sub] at h1
    exact h1.trans_lt hAF
  have hAP := S.heightCoord_boundaryOriginalMap_le q
  have hη8 : |S.edgeEta j.1 q| < 8 * Δ := by linarith
  have hAFeq : 3 / 10 * Δ ≤ S.edgeSmoothing q / S.rho q.val →
      S.heightCoord (S.boundaryOriginalMap q.val) = S.edgeSmoothing q := fun h3 => by
    have hm := S.edgeBMarker_eq_one hΔ0 j q hd hη8 h3 (by linarith)
    rw [S.heightCoord_boundaryOriginalMap, hm, one_mul]
    rfl
  have hPnn : 0 ≤ S.edgeSmoothing q := S.family.edgeB.smoothing_nonneg q
  obtain ⟨h39, h41, hAP'⟩ := rim_t_bounds hrj hρ99 hs hAP hAerr hAFeq hPnn ht hΔ1 hκ hC hc hT
  rw [← S.edgeHeightRaw_eq] at h39 h41
  have hreg : q ∈ S.edgeRegion j :=
    ⟨mem_ball.mpr hd, hη8, by linarith, by linarith⟩
  exact ⟨hD4.le, hreg, h39, h41, hAP', hρ99⟩

include C in
theorem mdifferentiableAt_height (q : W.pieceInterior ⊤) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z : W.pieceInterior ⊤ => C.toChain.height z.val) q := by
  have hE : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) C.toChain.E q.val :=
    ((C.stage_smooth 3) _).mdifferentiableAt (by simp)
  have h : MDifferentiableAt W.model 𝓘(ℝ, ℝ) C.toChain.height q.val :=
    S.heightFun.differentiableAt.mdifferentiableAt.comp q.val hE
  exact h.comp q (mdifferentiableAt_val W q)

include C in
theorem mdifferentiableAt_scale (q : W.pieceInterior ⊤) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z : W.pieceInterior ⊤ => C.toChain.scale z.val) q :=
  ((C.scaleBlend_bounds.2 q.val).1).comp q (mdifferentiableAt_val W q)

omit C in
theorem mdifferentiableAt_rho (q : W.pieceInterior ⊤) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z : W.pieceInterior ⊤ => S.rho z.val) q :=
  ((S.scale_spec.1 q.val).mdifferentiableAt (by simp)).comp q (mdifferentiableAt_val W q)

include C in
theorem dT_quotient (q : W.pieceInterior ⊤) (u : TangentSpace (𝓡 3) q) :
    mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => C.toChain.heightRatio z.val) q u =
      (C.toChain.scale q.val)⁻¹ *
          mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => C.toChain.height z.val) q u -
        C.toChain.height q.val * ((C.toChain.scale q.val) ^ 2)⁻¹ *
          mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => C.toChain.scale z.val) q u := by
  let _ := inducedMetricSpace S.completion.metric
  exact mvfderiv_div_apply (F := fun z : W.pieceInterior ⊤ => C.toChain.height z.val)
    (ρ := fun z : W.pieceInterior ⊤ => C.toChain.scale z.val)
    (C.mdifferentiableAt_height q) (C.mdifferentiableAt_scale q)
    (C.scale_pos q.val).2.2.ne' u

include C in
theorem abs_dscale_le (q : W.pieceInterior ⊤) (u : TangentSpace (𝓡 3) q) :
    |mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => C.toChain.scale z.val) q u| ≤
      100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ *
        Real.sqrt (g.inner q.val (mfderiv (𝓡 3) W.model Subtype.val q u)
          (mfderiv (𝓡 3) W.model Subtype.val q u)) := by
  rw [mvfderiv_comp_val W C.toChain.scale q (C.scaleBlend_bounds.2 q.val).1 u]
  exact (C.scaleBlend_bounds.2 q.val).2.2.1 _

omit C in
theorem abs_drho_le (hΛ : 0 ≤ Λ) (q : W.pieceInterior ⊤) (u : TangentSpace (𝓡 3) q) :
    |mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => S.rho z.val) q u| ≤
      Λ * Real.sqrt (g.inner q.val (mfderiv (𝓡 3) W.model Subtype.val q u)
        (mfderiv (𝓡 3) W.model Subtype.val q u)) := by
  have hρ : MDifferentiableAt W.model 𝓘(ℝ, ℝ) S.rho q.val :=
    (S.scale_spec.1 q.val).mdifferentiableAt (by simp)
  rw [mvfderiv_comp_val W S.rho q hρ u]
  exact abs_mvfderiv_le_of_lipschitz_riemannianEDistOf g
    ((S.scale_spec.1 q.val).of_le (by exact_mod_cast le_top)) hΛ Filter.univ_mem
    (fun x _ y _ => S.scale_spec.2.1 x y) _

include C in
theorem rim_surjective_wdeg (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 401 / 100 * Δ) (ht : S.edgeHeightRaw q < 401 / 100 * Δ)
    (hT : C.toChain.heightRatio q.val = 4 * Δ) :
    Function.Surjective (fun u : TangentSpace (𝓡 3) q =>
      (mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => S.edgeRatio j (C.toChain.E z.val)) q u,
        mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => C.toChain.heightRatio z.val) q u)) := by
  obtain ⟨hΛ, hΔ0, -, -, -, -, -, -, -, hΔ1, -, -⟩ := C.std
  obtain ⟨hD4, hreg, h39, h41, hAP, hρ99⟩ := C.rim_region hc hC j hd hη ht hT
  obtain ⟨Hd, hHd, hder0⟩ := C.stage_derivative_lt 2
  have hder : ∀ (p : W.Carrier) (v : TangentSpace W.model p),
      ‖mvfderiv W.model C.toChain.E p v - mvfderiv W.model S.boundaryOriginalMap p v‖ ≤
        Hd * Real.sqrt (g.inner p v v) := fun p v => hder0 p v
  have hrj := S.rho_pos j.1
  have hρq := S.rho_pos q.val
  have hκ : 0 ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ :=
    mul_nonneg (by linarith only [C.scaleBlend_bounds.1]) hΛ
  have hΛκ : Λ ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ := by
    have := mul_le_mul_of_nonneg_right (C.scaleBlend_bounds.1) hΛ
    linarith only [this, hΛ]
  have hηle : |S.edgeEta j.1 q| ≤ 10 * Δ := by linarith only [hη, hΔ0]
  have h1' : Δ / 10 ≤ S.edgeHeightRaw q := by linarith only [h39, hΔ0]
  have h2' : S.edgeHeightRaw q ≤ 10 * Δ := by linarith only [h41, hΔ0]
  have hsph : ∀ u : TangentSpace (𝓡 3) q, S.completion.metric.inner q u u = S.rho j.1 ^ 2 →
      Real.sqrt (S.completion.metric.inner q u u) = S.rho j.1 := fun _ hu =>
    (congrArg Real.sqrt hu).trans (Real.sqrt_sq hrj.le)
  have hsg : ∀ u : TangentSpace (𝓡 3) q, S.completion.metric.inner q u u = S.rho j.1 ^ 2 →
      Real.sqrt (g.inner q.val (mfderiv (𝓡 3) W.model Subtype.val q u)
        (mfderiv (𝓡 3) W.model Subtype.val q u)) = S.rho j.1 := fun u hu =>
    (congrArg Real.sqrt (S.inner_dval q hD4 u)).trans (hsph u hu)
  have hs := (C.scaleBlend_bounds.2 q.val).2.1
  have hS : |C.toChain.scale q.val / S.rho j.1 - S.rho q.val / S.rho j.1| ≤
      100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * (S.rho q.val / S.rho j.1) := by
    rw [← sub_div, abs_div, abs_of_pos hrj, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hs hrj.le
  have hB : |C.toChain.height q.val / S.rho j.1 - S.edgeSmoothing q / S.rho j.1| <
      c 2 * (S.rho q.val / S.rho j.1) := by
    rw [← sub_div, abs_div, abs_of_pos hrj, ← mul_div_assoc]
    exact div_lt_div_of_pos_right hAP hrj
  have hnorm : S.edgeSmoothing q / S.rho j.1 / (S.rho q.val / S.rho j.1) =
      S.edgeHeightRaw q := by
    rw [S.edgeHeightRaw_eq]
    field_simp
  have ht0 : 0 ≤ S.edgeSmoothing q / S.rho j.1 / (S.rho q.val / S.rho j.1) := by
    rw [hnorm, S.edgeHeightRaw_eq]
    exact div_nonneg (S.edgeSmoothing_nonneg q) hρq.le
  have hco := S.edge_conorm hγc hγc1 hβc1 j hd hηle h1' h2'
  have hker := rim_pair_surjective_kernel
    {u : TangentSpace (𝓡 3) q | S.completion.metric.inner q u u = S.rho j.1 ^ 2}
    (mvfderiv (𝓡 3) (S.edgeEta j.1) q : TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ)
    (mvfderiv (𝓡 3) S.edgeSmoothing q : TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ)
    (mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => S.rho z.val) q : TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ)
    (mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => C.toChain.height z.val) q :
      TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ)
    (mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => C.toChain.scale z.val) q :
      TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ)
    (mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => S.edgeRatio j (C.toChain.E z.val)) q :
      TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ)
    (mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => S.edgeSmoothing z / S.rho z.val) q :
      TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ)
    (mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => C.toChain.heightRatio z.val) q :
      TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ)
    hrj hρ99 hS hB ht0 (by rw [hnorm]; linarith only [ht, h41, hΔ0]) hΔ1 hκ hC hc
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
      calc
        (S.rho j.1)⁻¹ * (Hd * S.rho j.1) = Hd := by
          rw [mul_left_comm, inv_mul_cancel₀ hrj.ne', mul_one]
        _ < c 2 := hHd)
    hco
  exact hker

include C in
theorem rim_surjective (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (j : S.EdgeIdx) {q : W.pieceInterior ⊤}
    (hd : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 100 * Δ * S.rho j.1)
    (hη : |S.edgeEta j.1 q| < 401 / 100 * Δ) (ht : S.edgeHeightRaw q < 401 / 100 * Δ)
    (hT : C.toChain.heightRatio q.val = 4 * Δ) :
    ∃ ℓ : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ,
      Function.Surjective (fun v : TangentSpace W.model q.val =>
        (mvfderiv W.model (fun z => ℓ (C.toChain.stageMap 1 z)) q.val v,
          mvfderiv W.model C.toChain.heightRatio q.val v)) := by
  refine ⟨S.edgeRatio j, ?_⟩
  have hE : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) C.toChain.E q.val :=
    ((C.stage_smooth 3) _).mdifferentiableAt (by simp)
  have hTd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio q.val :=
    (C.heightRatio_contMDiff q.val).mdifferentiableAt (by simp)
  have hfun : (fun z => S.edgeRatio j (C.toChain.stageMap 1 z)) =
      fun z => S.edgeRatio j (C.toChain.E z) :=
    funext fun z => S.edgeRatio_stageProj_one j (C.toChain.E z)
  rw [hfun]
  have hsurj := C.rim_surjective_wdeg hc hC hε0 hε hγc hγc1 hβc1 j hd hη ht hT
  intro y
  obtain ⟨u, hu⟩ := hsurj y
  refine ⟨mfderiv (𝓡 3) W.model Subtype.val q u, ?_⟩
  have e1 := mvfderiv_clm_comp_val (S.edgeRatio j) C.toChain.E q hE u
  have e1' := DifferentialGeometry.Analysis.mvfderiv_clm_comp (Iint := W.model) (S.edgeRatio j) hE
    (mfderiv (𝓡 3) W.model Subtype.val q u)
  have e2 := mvfderiv_comp_val W C.toChain.heightRatio q hTd u
  beta_reduce at hu ⊢
  rw [e1']
  rw [← e1, ← e2]
  exact hu

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
