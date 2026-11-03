module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainEDerivative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageChainZeroDomains
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainTransport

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
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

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

omit [ConnectedSpace W.Carrier] in
theorem mvfderiv_clm_comp_subtype_val {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) (f : W.Carrier → F)
    (x : W.pieceInterior ⊤) (hf : MDifferentiableAt W.model 𝓘(ℝ, F) f x)
    (u : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y : W.pieceInterior ⊤ => L (f y)) x u =
      L (mvfderiv W.model f x (mfderiv (𝓡 3) W.model Subtype.val x u)) := by
  rw [mvfderiv_comp_val W (fun y => L (f y)) x (L.differentiableAt.mdifferentiableAt.comp
    (x := (x : W.Carrier)) hf) u]
  have h := mvfderiv_comp_apply_of_differentiableAt (Ψ := L) hf L.differentiableAt
    (mfderiv (𝓡 3) W.model Subtype.val x u)
  rw [ContinuousLinearMap.fderiv] at h
  exact h

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM)

theorem cgpGlobalMap_eq_proj_original :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    globalBlockMap S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero =
      fun x : W.pieceInterior ⊤ => augIntProjCLM (ι := S.IntTag)
        (κ := Fin S.boundaryCollar.cusp.count) (S.boundaryOriginalMap x.val) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  rw [← S.interiorMapOn_eq_cgpGlobalMap]
  funext x
  rw [← S.interiorMapW_val x]
  rfl

theorem mvfderiv_cgpGlobalMap (p : W.pieceInterior ⊤) (v : TangentSpace (𝓡 3) p)
    (hFd : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) S.boundaryOriginalMap
        p.val) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    mvfderiv 𝓘(ℝ, E3) (globalBlockMap S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero) p v =
      augIntProjCLM (ι := S.IntTag) (κ := Fin S.boundaryCollar.cusp.count)
        (mvfderiv W.model S.boundaryOriginalMap p.val (mfderiv (𝓡 3) W.model Subtype.val p v)) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  exact (congrArg (fun f => mvfderiv 𝓘(ℝ, E3) f p v) S.cgpGlobalMap_eq_proj_original).trans
    (mvfderiv_clm_comp_subtype_val _ _ p hFd v)

end BoundarySupply

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem mdifferentiableAt_original (p : W.Carrier) :
    MDifferentiableAt W.model 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      S.boundaryOriginalMap p := by
  obtain ⟨hΛ, hΔ, hμ, hτ, hΔΛ, hV, hβ1, hb0, he, -⟩ := C.std
  exact (S.boundaryOriginalMap_smooth hΛ hΔ hμ hτ hΔΛ hV hβ1 hb0 he).mdifferentiableAt (by simp)

theorem mdifferentiableAt_E (p : W.Carrier) :
    MDifferentiableAt W.model 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      C.toChain.E p :=
  (C.stage_smooth 3).mdifferentiableAt (by simp)

theorem zeroBlockProjection_derivative_bound_of {Hd : ℝ} (hHd : 0 ≤ Hd)
    (hder : ∀ (p : W.Carrier) (v : TangentSpace W.model p),
      ‖mvfderiv W.model C.toChain.E p v - mvfderiv W.model S.boundaryOriginalMap p v‖ ≤
        Hd * Real.sqrt (g.inner p v v)) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    ∀ p (v : TangentSpace 𝓘(ℝ, E3) p),
    ‖mvfderiv 𝓘(ℝ, E3) C.toChain.zeroBindMap p v -
        mvfderiv 𝓘(ℝ, E3) (globalBlockMap S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero) p v‖ ≤
      Hd * Real.sqrt (S.completion.metric.inner p v v) := by
  intro p v
  have hEd : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) C.toChain.E p.val :=
    (C.stage_smooth 3).mdifferentiableAt (by simp)
  have hFd := C.mdifferentiableAt_original p.val
  have h1 := mvfderiv_clm_comp_subtype_val (augIntProjCLM (ι := S.IntTag)
    (κ := Fin S.boundaryCollar.cusp.count)) C.toChain.E p hEd v
  have e1 : mvfderiv 𝓘(ℝ, E3) C.toChain.zeroBindMap p v =
      augIntProjCLM (ι := S.IntTag) (κ := Fin S.boundaryCollar.cusp.count)
        (mvfderiv W.model C.toChain.E p.val (mfderiv (𝓡 3) W.model Subtype.val p v)) := h1
  have e2 := S.mvfderiv_cgpGlobalMap p v hFd
  have hg : g.inner p.val (mfderiv (𝓡 3) W.model Subtype.val p v)
      (mfderiv (𝓡 3) W.model Subtype.val p v) ≤ S.completion.metric.inner p v v := by
    rw [← pieceInteriorMetric_inner W g ⊤ p v v]
    exact S.completion.inner_le p v
  have key : ‖augIntProjCLM (ι := S.IntTag) (κ := Fin S.boundaryCollar.cusp.count)
        (mvfderiv W.model C.toChain.E p.val (mfderiv (𝓡 3) W.model Subtype.val p v)) -
      augIntProjCLM (ι := S.IntTag) (κ := Fin S.boundaryCollar.cusp.count)
        (mvfderiv W.model S.boundaryOriginalMap p.val (mfderiv (𝓡 3) W.model Subtype.val p v))‖ ≤
      Hd * Real.sqrt (S.completion.metric.inner p v v) := by
    rw [← map_sub]
    calc _ ≤ ‖mvfderiv W.model C.toChain.E p.val (mfderiv (𝓡 3) W.model Subtype.val p v) -
          mvfderiv W.model S.boundaryOriginalMap p.val
            (mfderiv (𝓡 3) W.model Subtype.val p v)‖ := norm_augIntProj_le _
      _ ≤ Hd * Real.sqrt (g.inner p.val (mfderiv (𝓡 3) W.model Subtype.val p v)
            (mfderiv (𝓡 3) W.model Subtype.val p v)) := hder p.val _
      _ ≤ Hd * Real.sqrt (S.completion.metric.inner p v v) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg) hHd
  exact (congrArg₂ (fun a b => ‖a - b‖) e1 e2).trans_le key

theorem exists_transport_to_actualZeroDomain (hεr : εr < 1 / 2) (k : S.ZeroIdx) :
    ∃ Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier,
      Ψ '' (Subtype.val '' {q | S.zeroRadial k q ≤ 2 / 5}) =
          C.toChain.actualZeroDomain k ∧
        Ψ '' (Subtype.val '' {q | S.zeroRadial k q = 2 / 5}) =
          C.toChain.actualZeroFace k := by
  obtain ⟨hΛ, -, hμ, hτ, hΔΛ, hV, hβ1, hb, -, hΔ, -, -, he, hT, -⟩ := C.std
  obtain ⟨Hd, hHd, hder⟩ := C.stage_derivative_lt 2
  exact C.toChain.transport_chain hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he hT hεr k
    ((max_lt hHd C.toChain.c_two_pos).trans (C.validity.c_two_lt.trans (by norm_num)))
    (C.zeroBlockProjection_derivative_bound_of (le_max_right Hd 0) fun p v => (hder p v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))

theorem zeroDomains_transport_placement (hεr : εr < 1 / 2) (he : e ≤ 1 / 1000) :
    (∀ k : S.ZeroIdx, ∃ Ψ : W.Carrier ≃ₘ⟮W.model, W.model⟯ W.Carrier,
      Ψ '' (Subtype.val '' {q | S.zeroRadial k q ≤ 2 / 5}) =
          C.toChain.actualZeroDomain k ∧
        Ψ '' (Subtype.val '' {q | S.zeroRadial k q = 2 / 5}) =
          C.toChain.actualZeroFace k) ∧
    (∀ k : S.ZeroIdx, C.toChain.actualZeroDomain k ⊆
      riemannianBallOf g k.1.val (S.zeroRadius k)) ∧
    (∀ (k : S.ZeroIdx) (q : W.pieceInterior ⊤),
      (letI := inducedMetricSpace S.completion.metric; dist q k.1) <
        38 / 100 * S.zeroRadius k →
      q.val ∈ interior (C.toChain.actualZeroDomain k)) ∧
    (∀ k : S.ZeroIdx, IsCompact (C.toChain.actualZeroDomain k)) ∧
    Pairwise (Disjoint on C.toChain.actualZeroDomain) :=
  ⟨C.exists_transport_to_actualZeroDomain hεr, C.actualZeroDomain_subset_ball,
    C.actualZeroDomain_cover he, C.isCompact_actualZeroDomain,
    C.actualZeroDomain_pairwise_disjoint⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
