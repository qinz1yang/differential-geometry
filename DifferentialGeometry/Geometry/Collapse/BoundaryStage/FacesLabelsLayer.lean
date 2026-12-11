module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.CuspZeroLayer
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainPlacement
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroCuspFrontier
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeParent
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRimBaseSmooth
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeRankTwoSubmersion
public import DifferentialGeometry.Geometry.Collapse.Fibration.ZeroDomainEstimates
public import DifferentialGeometry.Topology.Manifold.BoundaryExtrema
public import DifferentialGeometry.Analysis.Calculus.Manifold.RegularLevel

public section

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Boundary.connectedSpace_pieceInterior_top

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F}

local notation "BI" => BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)
local notation "BA" => BoundaryAmbient BI (Fin P.cusp.count)

private theorem finrank_range_prod_zero_P04 {V F : Type*} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : V →L[ℝ] F) :
    Module.finrank ℝ (LinearMap.range ((A.prod (0 : V →L[ℝ] ℝ) : V →L[ℝ] F × ℝ) :
      V →ₗ[ℝ] F × ℝ)) = Module.finrank ℝ (LinearMap.range (A : V →ₗ[ℝ] F)) := by
  have h : ((A.prod (0 : V →L[ℝ] ℝ) : V →L[ℝ] F × ℝ) : V →ₗ[ℝ] F × ℝ) =
      (LinearMap.inl ℝ F ℝ).comp (A : V →ₗ[ℝ] F) := by
    ext v <;> simp
  rw [h, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective (LinearMap.inl ℝ F ℝ) LinearMap.inl_injective
    (LinearMap.range (A : V →ₗ[ℝ] F))).finrank_eq.symm

private theorem surjective_const_of_ne_zero_P04 {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    [Subsingleton ι] (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) : Surjective fun v : V => fun _ : ι => ℓ v := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, ℓ v₀ ≠ 0 := by
    by_contra h
    exact hℓ (LinearMap.ext fun v => not_not.mp fun hv => h ⟨v, hv⟩)
  intro w
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    refine ⟨(w i₀ / ℓ v₀) • v₀, funext fun i => ?_⟩
    change ℓ ((w i₀ / ℓ v₀) • v₀) = w i
    rw [Subsingleton.elim i i₀, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀]
  · exact ⟨0, funext fun i => absurd ⟨i⟩ hι⟩

section Smooth

variable {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace Chain

theorem contMDiff_stage (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F) :
    ∀ k : Fin 4, ContMDiff W.model 𝓘(ℝ, BA) ∞ (C.stage k) := by
  have hF : ContMDiff W.model 𝓘(ℝ, BA) ∞ (boundaryOriginalMap P M Bscale F) :=
    BoundaryStage.boundaryOriginalMap_smooth hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he htr hztm
  have h1 : ContMDiff W.model 𝓘(ℝ, BA) ∞ C.g₁ := fun p =>
    (CuspZeroLayer.BoundaryStageChain.contDiffAt_adjust_zero C hmap hcore p).contMDiffAt.comp p
      (hF p)
  have h2 : ContMDiff W.model 𝓘(ℝ, BA) ∞ C.g₂ := fun p =>
    (CuspZeroLayer.BoundaryStageChain.contDiffAt_adjust_one C hmap hcore p).contMDiffAt.comp p
      (h1 p)
  have h3 : ContMDiff W.model 𝓘(ℝ, BA) ∞ C.E := fun p =>
    (CuspZeroLayer.BoundaryStageChain.contDiffAt_adjust_two C hmap hcore p).contMDiffAt.comp p
      (h2 p)
  exact Fin.cases hF (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (fun i => Fin.elim0 i))))

end Chain

namespace FacesLabelsLayer.BoundaryStageChain

theorem contMDiff_E_of_augmentedPlane (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F) :
    ContMDiff W.model 𝓘(ℝ, BA) ∞ C.E :=
  C.contMDiff_stage hmap hcore hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he htr hztm 3

end FacesLabelsLayer.BoundaryStageChain

end Smooth

section WithBoundsSmooth

variable {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace WithBounds

theorem stage_smooth (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F) :
    ∀ k : Fin 4, ContMDiff W.model 𝓘(ℝ, BA) ∞ (C.toChain.stage k) :=
  C.toChain.contMDiff_stage hmap hcore C.std.1 C.std.2.1 C.std.2.2.1 C.std.2.2.2.1
    C.std.2.2.2.2.1 C.std.2.2.2.2.2.1 C.std.2.2.2.2.2.2.1 C.std.2.2.2.2.2.2.2.1
    C.std.2.2.2.2.2.2.2.2.1 htr hztm

theorem heightRatio_contMDiff (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (h1 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 1)
    (h2 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 2)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F) :
    ContMDiff W.model 𝓘(ℝ, ℝ) ∞ C.toChain.heightRatio := by
  have hE := C.stage_smooth hmap hcore htr hztm 3
  have hh : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ C.toChain.height :=
    ((EuclideanSpace.proj (0 : Fin 2)).contDiff.comp
      (blockVectorCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
        (Sum.inl (edgeTag (M := M) (Bscale := Bscale) (F := F)))).contDiff).comp_contMDiff hE
  have hs : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ C.toChain.scale :=
    (scaleMarker M Bscale F P).contDiff.comp_contMDiff hE
  exact hh.div₀ hs fun p =>
    (CuspZeroLayer.BoundaryStageChainWithBounds.scale_pos C hmap hcore h1 h2 p).2.2.ne'

end WithBounds

namespace FacesLabelsLayer.BoundaryStageChainWithBounds

theorem contMDiff_stageMap (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F) (st : Fin 3) :
    ContMDiff W.model 𝓘(ℝ, BA) ∞ (C.toChain.stageMap st) :=
  (Φ.stageProj st).contDiff.comp_contMDiff (C.stage_smooth hmap hcore htr hztm 3)

theorem mdifferentiableAt_boundaryOriginalMap
    (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F) (p : W.Carrier) :
    MDifferentiableAt W.model 𝓘(ℝ, BA) (boundaryOriginalMap P M Bscale F) p :=
  ((BoundaryStage.boundaryOriginalMap_smooth C.std.1 C.std.2.1 C.std.2.2.1 C.std.2.2.2.1
    C.std.2.2.2.2.1 C.std.2.2.2.2.2.1 C.std.2.2.2.2.2.2.1 C.std.2.2.2.2.2.2.2.1
    C.std.2.2.2.2.2.2.2.2.1 htr hztm) p).mdifferentiableAt (by simp)

theorem contMDiff_chainBoundaryU_chainBoundaryV
    (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F) (i : Fin P.cusp.count) :
    ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (chainBoundaryU C.toChain.E i) ∧
      ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (chainBoundaryV C.toChain.E i) :=
  ⟨((EuclideanSpace.proj (0 : Fin 2)).comp (blockVectorCLM
      (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
      (Sum.inr i))).contDiff.comp_contMDiff (C.stage_smooth hmap hcore htr hztm 3),
    (blockMarkerCLM (V := fun _ : BI ⊕ Fin P.cusp.count => ℝ²)
      (Sum.inr i)).contDiff.comp_contMDiff (C.stage_smooth hmap hcore htr hztm 3)⟩

theorem stage_error_lt (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st) :
    ∀ (k : Fin 3) (p : W.Carrier),
      ‖C.toChain.stage k.succ p - boundaryOriginalMap P M Bscale F p‖ < c k * Bscale.rho p := by
  intro k p
  fin_cases k
  · exact CuspZeroLayer.BoundaryStageChain.g₁_error_lt_of_augmentedPlane C.toChain hmap hcore p
  · exact CuspZeroLayer.BoundaryStageChain.g₂_error_lt_of_augmentedPlane C.toChain hmap hcore p
  · exact CuspZeroLayer.BoundaryStageChain.E_error_lt C.toChain hmap hcore p

theorem deriv_stage (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    (st : Fin 3) (p : W.Carrier) {H₀ : ℝ} (hH₀ : 0 ≤ H₀)
    (hprior : ∀ v : TangentSpace W.model p,
      ‖mvfderiv W.model (C.toChain.stage st.castSucc) p v -
          mvfderiv W.model (boundaryOriginalMap P M Bscale F) p v‖ ≤
        H₀ * Real.sqrt (g.inner p v v))
    (v : TangentSpace W.model p) :
    ‖mvfderiv W.model (C.toChain.stage st.succ) p v -
        mvfderiv W.model (boundaryOriginalMap P M Bscale F) p v‖ ≤
      ((5 / 3 * Ξ st * Sg st + (1 + Ξ st) * ![0, c 0, c 1] st) * bcut * (bder + H₀) +
        Ξ st * (bder + H₀) + eg st + 2 * H₀) * Real.sqrt (g.inner p v v) := by
  have hN := C.toChain.numbers
  have hie := CuspZeroLayer.BoundaryStageChain.input_error C.toChain hmap hcore st p
  rw [← hmap] at hie hprior ⊢
  have hE0 : 0 ≤ ![0, c 0, c 1] st := by
    have hc := BoundaryStage.budgets C.toChain
    fin_cases st
    · exact le_rfl
    · exact hc.1
    · exact hc.2.2.1
  have hcd := BoundaryStage.cutoff_deriv C.toChain hmap st p
  have hk := deriv_step DP (C.toChain.slot st) (hN.1 st).1.le (hN.1 st).2.1
    (BoundaryStage.cutoff_mem_Icc C.toChain st) (C.toChain.stage st.castSucc) p
    ((C.stage_smooth hmap hcore htr hztm st.castSucc).mdifferentiableAt (by simp))
    (CuspZeroLayer.BoundaryStageChain.loc C.toChain hmap hcore st p) hE0 hie.2 hie.1 hcd.1
    (bcut_nonneg C.toChain p) hcd.2 (bder_nonneg C p) (C.deriv_bound p) hH₀ hprior
    (hN.1 st).2.2.2.1 v
  have hfun : C.toChain.stage st.succ =
      Φ.adjust st (C.toChain.slot st).map ∘ C.toChain.stage st.castSucc :=
    funext fun q => BoundaryStage.stage_succ_eq C.toChain st q
  exact (congrArg (fun f => ‖mvfderiv W.model f p v -
    mvfderiv W.model Φ.stageMap p v‖) hfun).trans_le hk

theorem deriv_lt_zero (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    (p : W.Carrier) (v : TangentSpace W.model p) :
    ‖mvfderiv W.model (C.toChain.stage (Fin.succ 0)) p v -
        mvfderiv W.model (boundaryOriginalMap P M Bscale F) p v‖ ≤
      (5 / 3 * Ξ 0 * Sg 0 * bcut * bder + Ξ 0 * bder + eg 0) * Real.sqrt (g.inner p v v) := by
  have h := deriv_stage C hmap hcore htr hztm 0 p le_rfl (fun v => by
    change ‖mvfderiv W.model (boundaryOriginalMap P M Bscale F) p v -
      mvfderiv W.model (boundaryOriginalMap P M Bscale F) p v‖ ≤ 0 * Real.sqrt (g.inner p v v)
    simp) v
  refine h.trans (le_of_eq ?_)
  simp only [Matrix.cons_val_zero, mul_zero, add_zero]

theorem deriv_lt_one (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    (p : W.Carrier) (v : TangentSpace W.model p) :
    ‖mvfderiv W.model (C.toChain.stage (Fin.succ 1)) p v -
        mvfderiv W.model (boundaryOriginalMap P M Bscale F) p v‖ ≤
      ((5 / 3 * Ξ 1 * Sg 1 + (1 + Ξ 1) * c 0) * bcut * (bder + c 0) + Ξ 1 * (bder + c 0) +
        eg 1 + 2 * c 0) * Real.sqrt (g.inner p v v) := by
  have hN := C.toChain.numbers
  have hd0 : 5 / 3 * Ξ 0 * Sg 0 * bcut * bder + Ξ 0 * bder + eg 0 < c 0 := hN.2.2.2.1
  have hc := BoundaryStage.budgets C.toChain
  have h := deriv_stage C hmap hcore htr hztm 1 p hc.1 (fun v =>
    (deriv_lt_zero C hmap hcore htr hztm p v).trans
      (mul_le_mul_of_nonneg_right hd0.le (Real.sqrt_nonneg _))) v
  refine h.trans (le_of_eq ?_)
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]

theorem scale_error_lt_of_mem_tsupport
    (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (h0 : Φ.stageTags 0 = Finset.univ)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (h1 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 1)
    (h2 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 2)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F) {p : W.Carrier}
    (hy : boundaryOriginalMap P M Bscale F p ∈ tsupport (Φ.cutoff 0)) :
    DifferentiableAt ℝ (fun z => scaleMarker M Bscale F P z + Φ.cutoff 0 z *
        (scaleMarker M Bscale F P ((C.toChain.slot 0).map z) - scaleMarker M Bscale F P z))
        (boundaryOriginalMap P M Bscale F p) ∧
      |C.toChain.scale p - Bscale.rho p| ≤ 80 / 3 * Λ * Bscale.rho p ∧
      ∀ v : TangentSpace W.model p, |mvfderiv W.model C.toChain.scale p v| ≤
        100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Real.sqrt (g.inner p v v) := by
  obtain ⟨hΛ, -, -, -, -, hV, hβ1, hb, -, hΔ1, hΛΔ, -⟩ := C.std
  have hN := C.toChain.numbers
  have hΞ0 : 0 < Ξ 0 := (hN.1 0).1
  have hsg : 0 < Sg 0 := (hN.1 0).2.1
  have hsgΞ : Sg 0 ≤ Ξ 0 / 10000 := (hN.1 0).2.2.2.2.1
  have hcw : 0 ≤ cw 0 := (hN.1 0).2.2.2.2.2
  have hbder := bder_nonneg C p
  have hbcut := bcut_nonneg C.toChain p
  have hF := mdifferentiableAt_boundaryOriginalMap C htr hztm p
  have hy' : Φ.stageMap p ∈ tsupport (Φ.cutoff 0) := by
    rw [hmap]
    exact hy
  obtain ⟨q, rfl, j, hj, hd, hη⟩ := C.toChain.cutoff_bindings.1.2.2.2.1 p hy'
  obtain ⟨hda, hval, hder⟩ := scale_smv_zero hmap h0 hcore DP hΛ hΔ1 hΛΔ hV hβ1 hb htr
    (C.toChain.slot 0) hΞ0 hsg hsgΞ hcw ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ q hd hη
  rw [hmap] at hda hval hder
  have hψ := BoundaryStage.cutoff_deriv_zero C.toChain q.val
  rw [hmap] at hψ
  have hψI := C.toChain.cutoff_bindings.1.2.1 (boundaryOriginalMap P M Bscale F q.val)
  obtain ⟨hφd, hφD⟩ := scaleBlend_hasFDerivAt (scaleMarker M Bscale F P) (C.toChain.slot 0).map
    (Φ.cutoff 0) hda hψ.1
  have hρ := Bscale.rho_pos q.val
  have hℓ := scaleMarker_boundaryOriginalMap P M Bscale F q.val
  have hs := CuspZeroLayer.BoundaryStageChain.scale_eq_blend C.toChain h0 h1 h2
  refine ⟨hφd, ?_, fun v => ?_⟩
  · rw [hs, Function.comp_apply, hℓ, add_sub_cancel_left, abs_mul,
      abs_of_nonneg hψI.1]
    have h1' := mul_le_mul hψI.2 hval (abs_nonneg _) zero_le_one
    linarith
  · rw [hs, mvfderiv_comp_apply_of_differentiableAt hF hφd v, hφD]
    have hG := Real.sqrt_nonneg (g.inner q.val v v)
    have hwN : ‖mvfderiv W.model (boundaryOriginalMap P M Bscale F) q.val v‖ ≤
        bder * Real.sqrt (g.inner q.val v v) := by
      have h := C.deriv_bound q.val v
      rwa [hmap] at h
    have hLa : |scaleMarker M Bscale F P (fderiv ℝ (C.toChain.slot 0).map
          (boundaryOriginalMap P M Bscale F q.val)
          (mvfderiv W.model (boundaryOriginalMap P M Bscale F) q.val v))| ≤
        800 / 9 * (cw 0 / Sg 0) * Λ * (bder * Real.sqrt (g.inner q.val v v)) := by
      have h1' : |((scaleMarker M Bscale F P).comp (fderiv ℝ (C.toChain.slot 0).map
          (boundaryOriginalMap P M Bscale F q.val)))
          (mvfderiv W.model (boundaryOriginalMap P M Bscale F) q.val v)| ≤
          ‖(scaleMarker M Bscale F P).comp (fderiv ℝ (C.toChain.slot 0).map
            (boundaryOriginalMap P M Bscale F q.val))‖ *
            ‖mvfderiv W.model (boundaryOriginalMap P M Bscale F) q.val v‖ := by
        rw [← Real.norm_eq_abs]
        exact ContinuousLinearMap.le_opNorm _ _
      exact h1'.trans (mul_le_mul hder hwN (norm_nonneg _) (by positivity))
    have hDψ : |fderiv ℝ (Φ.cutoff 0) (boundaryOriginalMap P M Bscale F q.val)
        (mvfderiv W.model (boundaryOriginalMap P M Bscale F) q.val v)| ≤
        bcut / Bscale.rho q.val * (bder * Real.sqrt (g.inner q.val v v)) := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hψ.2 hwN (norm_nonneg _) (by positivity))
    have hval' : |scaleMarker M Bscale F P ((C.toChain.slot 0).map
          (boundaryOriginalMap P M Bscale F q.val)) -
        scaleMarker M Bscale F P (boundaryOriginalMap P M Bscale F q.val)| ≤
          80 / 3 * Λ * Bscale.rho q.val :=
      (congrArg (fun t => |scaleMarker M Bscale F P ((C.toChain.slot 0).map
        (boundaryOriginalMap P M Bscale F q.val)) - t|) hℓ).trans_le hval
    have hb' := scaleBlend_deriv_le hψI (abs_scaleMarker_mvfderiv_le hΛ q.val hF v)
      hLa hDψ hval'
    exact hb'.trans (scaleBlend_derivative_coefficient_le hΛ hG hbder hbcut
      (div_nonneg hcw hsg.le) hρ)

theorem scale_eq_rho_of_not_mem_tsupport
    (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (h0 : Φ.stageTags 0 = Finset.univ)
    (h1 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 1)
    (h2 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 2)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F) {p : W.Carrier}
    (hy : boundaryOriginalMap P M Bscale F p ∉ tsupport (Φ.cutoff 0)) :
    DifferentiableAt ℝ (fun z => scaleMarker M Bscale F P z + Φ.cutoff 0 z *
        (scaleMarker M Bscale F P ((C.toChain.slot 0).map z) - scaleMarker M Bscale F P z))
        (boundaryOriginalMap P M Bscale F p) ∧
      C.toChain.scale p = Bscale.rho p ∧
      ∀ v : TangentSpace W.model p, |mvfderiv W.model C.toChain.scale p v| ≤
        Λ * Real.sqrt (g.inner p v v) := by
  have hΛ : 0 ≤ Λ := C.std.1
  have hev := BoundaryStage.scaleBlend_eq_of_notMem C.toChain hy
  have hφd := (scaleMarker M Bscale F P).differentiableAt.congr_of_eventuallyEq hev
  have hF := mdifferentiableAt_boundaryOriginalMap C htr hztm p
  have hs := CuspZeroLayer.BoundaryStageChain.scale_eq_blend C.toChain h0 h1 h2
  refine ⟨hφd, ?_, fun v => ?_⟩
  · rw [hs, Function.comp_apply, hev.eq_of_nhds, scaleMarker_boundaryOriginalMap]
  · rw [hs, mvfderiv_comp_apply_of_differentiableAt hF hφd v, hev.fderiv_eq,
      ContinuousLinearMap.fderiv]
    exact abs_scaleMarker_mvfderiv_le hΛ p hF v

theorem scaleBlend_bounds (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (h0 : Φ.stageTags 0 = Finset.univ)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (h1 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 1)
    (h2 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 2)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F) :
    100 ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) ∧
    ∀ p : W.Carrier, MDifferentiableAt W.model 𝓘(ℝ, ℝ) C.toChain.scale p ∧
      |C.toChain.scale p - Bscale.rho p| ≤
        100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Bscale.rho p ∧
      (∀ v : TangentSpace W.model p, |mvfderiv W.model C.toChain.scale p v| ≤
        100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Real.sqrt (g.inner p v v)) ∧
      0 < C.toChain.scale p := by
  have hN := C.toChain.numbers
  have hsg : 0 < Sg 0 := (hN.1 0).2.1
  have hcw : 0 ≤ cw 0 := (hN.1 0).2.2.2.2.2
  have hΛ : 0 ≤ Λ := C.std.1
  have p₀ : W.Carrier := Classical.arbitrary _
  have h100 := oneHundred_le_scaleBlendCoefficient (bder_nonneg C p₀) (bcut_nonneg C.toChain p₀)
    (div_nonneg hcw hsg.le)
  refine ⟨h100, fun p => ?_⟩
  have hF := mdifferentiableAt_boundaryOriginalMap C htr hztm p
  have hs := CuspZeroLayer.BoundaryStageChain.scale_eq_blend C.toChain h0 h1 h2
  have hρ := Bscale.rho_pos p
  have hΛρ : 0 ≤ Λ * Bscale.rho p := mul_nonneg hΛ hρ.le
  have hpos := (CuspZeroLayer.BoundaryStageChainWithBounds.scale_pos C hmap hcore h1 h2 p).2.2
  by_cases hy : boundaryOriginalMap P M Bscale F p ∈ tsupport (Φ.cutoff 0)
  · obtain ⟨hφd, hval, hder⟩ := scale_error_lt_of_mem_tsupport C hmap h0 hcore h1 h2 htr hztm hy
    refine ⟨?_, ?_, hder, hpos⟩
    · rw [hs]; exact hφd.comp_mdifferentiableAt hF
    · have : 80 / 3 * Λ * Bscale.rho p ≤
          100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Bscale.rho p := by
        have hC : (80 / 3 : ℝ) ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) :=
          (by norm_num : (80 / 3 : ℝ) ≤ 100).trans h100
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hC hΛρ
      exact hval.trans this
  · obtain ⟨hφd, hval, hder⟩ := scale_eq_rho_of_not_mem_tsupport C h0 h1 h2 htr hztm hy
    refine ⟨?_, ?_, fun v => ?_, hpos⟩
    · rw [hs]; exact hφd.comp_mdifferentiableAt hF
    · rw [hval, sub_self, abs_zero]
      have hC : 0 ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) :=
        (by norm_num : (0 : ℝ) ≤ 100).trans h100
      exact mul_nonneg (mul_nonneg hC hΛ) hρ.le
    · have hG := Real.sqrt_nonneg (g.inner p v v)
      have := mul_nonneg hΛ hG
      have h2' : Λ * Real.sqrt (g.inner p v v) ≤
          100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Real.sqrt (g.inner p v v) := by
        have hC : (1 : ℝ) ≤ 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) :=
          (by norm_num : (1 : ℝ) ≤ 100).trans h100
        simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hC this
      exact (hder v).trans h2'

end FacesLabelsLayer.BoundaryStageChainWithBounds

end WithBoundsSmooth

section Rows

variable {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace FacesLabelsLayer.BoundaryStageChain

theorem row (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hθ : θ < 1 / 100) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) :
    (∀ (k : Fin 4) (i : Fin P.cusp.count),
      ∀ p ∈ P.toBoundaryCollar.safeBand i,
        (augmentedBoundaryCoord i (C.stage k p)).2 = 1) ∧
    ∀ (k : Fin 4) (i : Fin P.cusp.count) (p : W.Carrier),
      p ∈ P.toBoundaryCollar.collarBand i →
      32 < P.toBoundaryCollar.height i p →
      P.toBoundaryCollar.height i p < 78 →
        ∀ᶠ q in 𝓝 p, (augmentedBoundaryCoord i (C.stage k q)).2 = 1 := by
  have h := CuspZeroLayer.BoundaryStageChain.augmentedBoundaryCoord_stage_snd_eq_one_on_safeBand C hmap hcusp hcircle hedge hslim
    hrow0 hrow1 hrow2 hcore hθ hrd hrd4 hprem hΛ hΔ hΛΔ
  refine ⟨h, fun k i p hp h1 h2 => ?_⟩
  have hO : IsOpen (P.toBoundaryCollar.collarBand i ∩
      {y | 32 < P.toBoundaryCollar.height i y ∧ P.toBoundaryCollar.height i y < 78}) :=
    (P.toBoundaryCollar.isOpen_collarBand i).inter
      ((isOpen_lt continuous_const (P.toBoundaryCollar.contMDiff_height i).continuous).inter
      (isOpen_lt (P.toBoundaryCollar.contMDiff_height i).continuous continuous_const))
  filter_upwards [hO.mem_nhds ⟨hp, h1, h2⟩] with q hq
  exact h k i q ⟨hq.1, hq.2.1.le, hq.2.2.le⟩

end FacesLabelsLayer.BoundaryStageChain

end Rows

section ZeroDomains

variable {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}

namespace FacesLabelsLayer.BoundaryStageChain

theorem zeroBind (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hT : 0 < T) (he : e < 1 / 40) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    (hzt : ∀ st, zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st) :
    letI := inducedMetricSpace M.metric
    letI := M.complete
    letI := F.instMetricN
    letI := F.instChartedN
    letI := F.instMetricC
    ∀ x : W.pieceInterior ⊤, ‖zeroBindMap C x (.inr (.inr (.inr (.inl k)))) -
        globalBlockMap F.toLocalChartFamilyWithEdgeFamilyOn F.zero x
          (.inr (.inr (.inr (.inl k))))‖ <
      200 * c 2 / T * (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  intro x
  have h := (CuspZeroLayer.BoundaryStageChain.zeroBlock_error_lt_on_chain C hmap hcore k hzt hT he x.val).1 3
  have hF : boundaryOriginalMap P M Bscale F x.val
      (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k)) =
      globalBlockMap F.toLocalChartFamilyWithEdgeFamilyOn F.zero x
        (.inr (.inr (.inr (.inl k)))) := by
    change interiorMapW M Bscale F x.val (zeroTag (M := M) (Bscale := Bscale) (F := F) k) = _
    rw [interiorMapW_val, CoreLayer1.interiorMapOn_eq_cgpGlobalMap]
    rfl
  change ‖C.E x.val (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k)) -
    globalBlockMap F.toLocalChartFamilyWithEdgeFamilyOn F.zero x
      (.inr (.inr (.inr (.inl k))))‖ < _
  rw [← hF]
  exact h

theorem exists_val_of_zeroMarker (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hT : 1 ≤ T) (he : e < 1 / 40) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    (hzt : ∀ st, zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    {p : W.Carrier} (hv : 9 / 10 * zeroRadius M Bscale F k ≤ C.zeroMarker k p) :
    ∃ x : W.pieceInterior ⊤, x.val = p := by
  by_contra hp
  have hT0 : 0 < T := by linarith only [hT]
  have h := (CuspZeroLayer.BoundaryStageChain.zeroBlock_error_lt_on_chain C hmap hcore k hzt hT0 he p).1 3
  have h0 := zeroBlock_original_of_notMem (P := P) k hp
  change ‖zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k
    (C.E p - boundaryOriginalMap P M Bscale F p)‖ < _ at h
  rw [map_sub, h0, sub_zero] at h
  have hR : 0 < zeroRadius M Bscale F k := by
    let _ := inducedMetricSpace M.metric
    let _ := M.complete
    let _ := F.instMetricN
    let _ := F.instChartedN
    let _ := F.instMetricC
    exact (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc2, -⟩ := C.numbers
  have hc2' : 200 * c 2 / T ≤ 200 / 512 := by
    rw [div_le_iff₀ hT0]
    have : 0 ≤ c 2 := ((c_pos_mono C).1.le.trans (c_pos_mono C).2.1).trans (c_pos_mono C).2.2
    nlinarith
  have hsnd := (EuclideanSpace.abs_withLp_prod_fst_zero_and_snd_le_norm
    (zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k (C.E p))).2
  have hm : C.zeroMarker k p =
      (zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k (C.E p)).snd := rfl
  have hb : 200 * c 2 / T * zeroRadius M Bscale F k ≤ 200 / 512 * zeroRadius M Bscale F k :=
    mul_le_mul_of_nonneg_right hc2' hR.le
  have habs := le_abs_self (zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k
    (C.E p)).snd
  rw [← hm] at habs hsnd
  linarith

theorem actualZeroDomain_eq_image (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hT : 1 ≤ T) (he : e < 1 / 40) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    (hzt : ∀ st, zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st) :
    letI := inducedMetricSpace M.metric
    letI := M.complete
    letI := F.instMetricN
    letI := F.instChartedN
    letI := F.instMetricC
    C.actualZeroDomain k = Subtype.val ''
      zeroDomain F.toLocalChartFamilyWithEdgeFamilyOn F.zero k (zeroBindMap C) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  have hc : (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center = k.1 :=
    F.zero.zero_center k.1 _
  ext p
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨hv, hu⟩)
    · refine ⟨x, Or.inl ?_, rfl⟩
      change x ∈ ball (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center _
      rw [hc]
      exact hx
    · obtain ⟨x, rfl⟩ := exists_val_of_zeroMarker C hmap hcore hT he k hzt hv
      exact ⟨x, Or.inr ⟨hv, hu⟩, rfl⟩
  · rintro ⟨x, hx | ⟨hv, hu⟩, rfl⟩
    · refine Or.inl ⟨x, ?_, rfl⟩
      change x ∈ ball (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center _ at hx
      rw [hc] at hx
      exact hx
    · exact Or.inr ⟨hv, hu⟩

theorem actualZeroFace_eq_image (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hT : 1 ≤ T) (he : e < 1 / 40) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    (hzt : ∀ st, zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st) :
    letI := inducedMetricSpace M.metric
    letI := M.complete
    letI := F.instMetricN
    letI := F.instChartedN
    letI := F.instMetricC
    C.actualZeroFace k = Subtype.val ''
      zeroFace F.toLocalChartFamilyWithEdgeFamilyOn F.zero k (zeroBindMap C) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  ext p
  constructor
  · rintro ⟨hv, hu⟩
    obtain ⟨x, rfl⟩ := exists_val_of_zeroMarker C hmap hcore hT he k hzt hv
    exact ⟨x, ⟨hv, hu⟩, rfl⟩
  · rintro ⟨x, ⟨hv, hu⟩, rfl⟩
    exact ⟨hv, hu⟩

theorem contMDiff_zeroBindMap (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BI => ℝ²)) ∞ (zeroBindMap C) :=
  (augIntProjCLM (ι := BI) (κ := Fin P.cusp.count)).contDiff.contMDiff.comp
    ((contMDiff_E_of_augmentedPlane C hmap hcore hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he htr hztm).comp
      (contMDiff_val_interior W))

theorem actualZeroDomain_subset_ball (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hΔ : 1 ≤ Δ) (hT : 1600 * (1000000 * Δ) ≤ T)
    (he : e < 1 / 40) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    (hzt : ∀ st, zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st) :
    C.actualZeroDomain k ⊆ riemannianBallOf g k.1.val (zeroRadius M Bscale F k) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  have hT1 : 1 ≤ T := by nlinarith only [hT, hΔ]
  have hT0 : 0 < T := by linarith only [hT1]
  have hR := (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  have hc : (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center = k.1 :=
    F.zero.zero_center k.1 _
  rw [actualZeroDomain_eq_image C hmap hcore hT1 he k hzt]
  rintro _ ⟨x, hx, rfl⟩
  have hsub := by
    with_reducible
      exact zspDomain_subset_ball F.toLocalChartFamilyWithEdgeFamilyOn F.zero k (zeroBindMap C)
        (delta_zero_lt C hΔ hT) (zeroBind C hmap hcore hT0 he k hzt)
  have hb := hsub hx
  rw [hc, mem_ball] at hb
  have hlt : dist x k.1 < zeroRadius M Bscale F k := by
    change dist x k.1 < (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius
    nlinarith
  have h1 := DifferentialGeometry.Geometry.Boundary.riemannianEDistOf_val_le_completion W g M.metric M.inner_le k.1 x
  rw [inducedMetricSpace_hmetric M.metric, dist_comm] at h1
  exact lt_of_le_of_lt h1 ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt dist_nonneg hlt)).mpr hlt)

theorem isCompact_actualZeroDomain (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    (hzt : ∀ st, zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st) :
    IsCompact (C.actualZeroDomain k) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  have hP : ProperSpace (W.pieceInterior ⊤) :=
    inducedMetricSpace_properSpace_of_riemannianMetricComplete
      ((riemannianMetricComplete_iff_completeSpace
        (inducedMetricSpace_hmetric M.metric)).mpr M.complete)
  have hT1 : 1 ≤ T := by nlinarith only [hT, hΔ]
  have hT0 : 0 < T := by linarith only [hT1]
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have he10 : e ≤ 1 / 10 := by linarith only [he]
  have hcl := by
    with_reducible
      exact isClosed_zspDomain F.toLocalChartFamilyWithEdgeFamilyOn F.zero k (zeroBindMap C)
        (contMDiff_zeroBindMap C hmap hcore hΛ hΔ0 hμ hτ hΔΛ hV hβ1 hb he10 htr hztm)
        (delta_zero_lt C hΔ hT) (zeroBind C hmap hcore hT0 he k hzt) he
  have hsub := by
    with_reducible
      exact zspDomain_subset_ball F.toLocalChartFamilyWithEdgeFamilyOn F.zero k
        (zeroBindMap C) (delta_zero_lt C hΔ hT) (zeroBind C hmap hcore hT0 he k hzt)
  have hK : IsCompact (zeroDomain F.toLocalChartFamilyWithEdgeFamilyOn F.zero k
      (zeroBindMap C)) :=
    (isCompact_closedBall _ _).of_isClosed_subset hcl (hsub.trans ball_subset_closedBall)
  rw [actualZeroDomain_eq_image C hmap hcore hT1 he k hzt]
  exact hK.image continuous_subtype_val

theorem actualZeroDomain_pairwise_disjoint
    (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hΔ : 1 ≤ Δ) (hT : 1600 * (1000000 * Δ) ≤ T) (he : e < 1 / 40)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st) :
    Pairwise (Disjoint on C.actualZeroDomain) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  have hT1 : 1 ≤ T := by nlinarith only [hT, hΔ]
  have hT0 : 0 < T := by linarith only [hT1]
  have hsub : ∀ k : ZeroIdx (M := M) (Bscale := Bscale) (F := F), C.actualZeroDomain k ⊆
      Subtype.val '' ball k.1 (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius := by
    intro k
    have hR := (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
    have hc : (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center = k.1 :=
      F.zero.zero_center k.1 _
    with_reducible_and_instances rw [actualZeroDomain_eq_image C hmap hcore hT1 he k (hzt k)]
    refine image_mono fun x hx => ?_
    have hsub := by
      with_reducible_and_instances
        exact zspDomain_subset_ball F.toLocalChartFamilyWithEdgeFamilyOn F.zero k
          (zeroBindMap C) (delta_zero_lt C hΔ hT) (zeroBind C hmap hcore hT0 he k (hzt k))
    have hb := hsub hx
    rw [hc, mem_ball] at hb
    rw [mem_ball]
    nlinarith
  intro i j hij
  have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
  have hd := by
    with_reducible_and_instances
      exact F.zero.disjoint i.1 ((Set.Finite.mem_toFinset _).mp i.2) j.1
        ((Set.Finite.mem_toFinset _).mp j.2) hne
  refine Disjoint.mono (hsub i) (hsub j) ?_
  rw [disjoint_image_iff Subtype.val_injective]
  exact hd

end FacesLabelsLayer.BoundaryStageChain

end ZeroDomains

theorem FacesLabelsLayer.BoundaryStageChain.zeroBlock_error_lt_on_actualSlots {Γ Sg eg : Fin 3 → ℝ}
    {DP : AugmentedPlaneModel P M Bscale F (BoundaryStage.actualSlots P M Bscale F) Γ Sg eg}
    {Kj : ℕ} {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (C : Chain DP.toAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hT : 0 < T) (he : e < 1 / 40) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    (p : W.Carrier) :
    (∀ j : Fin 4, ‖zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k
        (C.stage j p - boundaryOriginalMap P M Bscale F p)‖ <
      200 * c 2 / T * zeroRadius M Bscale F k) ∧
    ∀ z ∈ segment ℝ (boundaryOriginalMap P M Bscale F p) (C.E p),
      ‖zeroBlockCLM (P := P) (M := M) (Bscale := Bscale) (F := F) k
          (z - boundaryOriginalMap P M Bscale F p)‖ <
        200 * c 2 / T * zeroRadius M Bscale F k :=
  CuspZeroLayer.BoundaryStageChain.zeroBlock_error_lt_on_chain C rfl (fun _ _ hx => hx) k
    (fun st => zeroTag_mem_stageTags (P := P) st k) hT he p

section WithBoundsZero

variable {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace FacesLabelsLayer.BoundaryStageChainWithBounds

theorem augmentedBoundaryCoord_close_to_block
    (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2) :
    (∀ (k : Fin 4) (i : Fin P.cusp.count) (p : W.Carrier), 20 * rd < Bscale.rho p →
      augmentedBoundaryCoord i (C.toChain.stage k p) = (0, 0) ∧
        P.toBoundaryCollar.block i p = (0, 0)) ∧
    (∀ (k : Fin 4) (i : Fin P.cusp.count) (p : W.Carrier),
      |(augmentedBoundaryCoord i (C.toChain.stage k p)).1 - (P.toBoundaryCollar.block i p).1| <
          20 * c 2 * rd ∧
      |(augmentedBoundaryCoord i (C.toChain.stage k p)).2 - (P.toBoundaryCollar.block i p).2| <
          20 * c 2 * rd) ∧
    ∀ (i : Fin P.cusp.count) (p : W.Carrier),
      ∀ z ∈ segment ℝ (boundaryOriginalMap P M Bscale F p) (C.toChain.E p),
      |(augmentedBoundaryCoord i z).1 - (P.toBoundaryCollar.block i p).1| < 20 * c 2 * rd ∧
      |(augmentedBoundaryCoord i z).2 - (P.toBoundaryCollar.block i p).2| < 20 * c 2 * rd := by
  have hstd := C.std
  exact CuspZeroLayer.BoundaryStageChain.kernel C.toChain hmap hcusp hcore hrd hprem hstd.1
    hstd.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.1

theorem augmentedBoundaryCoord_snd_eq_one_on_safeBand
    (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcusp : ∀ (r : ℝ), 0 < r →
      1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (r / 4) ^ 2 →
      ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
        Bscale.rho ((P.cusp.collar i).toFun q) < r)
    (hcircle : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hedge : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hslim : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F)
    (hrow0 : DP.circleRow = circleRow P M Bscale F (h := hcircle))
    (hrow1 : DP.edgeRow = edgeRow P M Bscale F (h := hedge))
    (hrow2 : DP.slimRow = slimRow P M Bscale F (h := hslim))
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hθ : θ < 1 / 100) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2) :
    (∀ (k : Fin 4) (i : Fin P.cusp.count),
      ∀ p ∈ P.toBoundaryCollar.safeBand i,
        (augmentedBoundaryCoord i (C.toChain.stage k p)).2 = 1) ∧
    ∀ (k : Fin 4) (i : Fin P.cusp.count) (p : W.Carrier),
      p ∈ P.toBoundaryCollar.collarBand i →
      32 < P.toBoundaryCollar.height i p →
      P.toBoundaryCollar.height i p < 78 →
        ∀ᶠ q in 𝓝 p, (augmentedBoundaryCoord i (C.toChain.stage k q)).2 = 1 := by
  have hstd := C.std
  exact BoundaryStageChain.row C.toChain hmap hcusp hcircle hedge hslim hrow0 hrow1 hrow2 hcore hθ
    hrd hrd4 hprem hstd.1 hstd.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.1

theorem actualZeroDomain_subset_ball (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    (hzt : ∀ st, zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st) :
    C.toChain.actualZeroDomain k ⊆ riemannianBallOf g k.1.val (zeroRadius M Bscale F k) := by
  have hstd := C.std
  exact BoundaryStageChain.actualZeroDomain_subset_ball C.toChain hmap hcore
    hstd.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.1 k hzt

theorem isCompact_actualZeroDomain (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    (hzt : ∀ st, zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st) :
    IsCompact (C.toChain.actualZeroDomain k) := by
  have hstd := C.std
  exact BoundaryStageChain.isCompact_actualZeroDomain C.toChain hmap hcore hstd.1
    hstd.2.2.2.2.2.2.2.2.2.1 hstd.2.2.1 hstd.2.2.2.1 hstd.2.2.2.2.1 hstd.2.2.2.2.2.1
    hstd.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.1
    hstd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 htr hztm k hzt

theorem actualZeroDomain_pairwise_disjoint
    (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (hzt : ∀ (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) st,
      zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st) :
    Pairwise (Disjoint on C.toChain.actualZeroDomain) := by
  have hstd := C.std
  exact BoundaryStageChain.actualZeroDomain_pairwise_disjoint C.toChain hmap hcore
    hstd.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.1 hzt

theorem isInteriorPoint_of_mem_actualZeroFace
    (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    (hzt : ∀ st, zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st)
    {x : W.Carrier} (hx : x ∈ C.toChain.actualZeroFace k) : W.model.IsInteriorPoint x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hΔ, -, -, he, hT, -⟩ := C.std
  have hT1 : 1 ≤ T := by nlinarith only [hT, hΔ]
  rw [BoundaryStageChain.actualZeroFace_eq_image C.toChain hmap hcore hT1 he k hzt] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact y.property.2

theorem actualZeroFace_subset_closure_interior
    (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (Zd : BoundaryZeroDefining C.toChain) (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    (hzt : ∀ st, zeroTag (M := M) (Bscale := Bscale) (F := F) k ∈ Φ.stageTags st) :
    C.toChain.actualZeroFace k ⊆ closure (interior (C.toChain.actualZeroDomain k)) := by
  intro x hx
  have h0 : Zd.defFn k x = 0 := by
    have h := hx
    rw [Zd.face_eq k] at h
    exact h
  have hcl := mem_closure_lt_of_mfderiv_ne_zero
    (isInteriorPoint_of_mem_actualZeroFace C hmap hcore k hzt hx) (Zd.defFn_regular k x h0)
  rw [h0] at hcl
  refine closure_mono ?_ hcl
  rw [Zd.domain_eq k]
  exact interior_maximal (fun y (hy : Zd.defFn k y < 0) => le_of_lt hy)
    (isOpen_lt (Zd.defFn_smooth k).continuous continuous_const)

theorem mvfderiv_heightRatio_ne_zero (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    {Bs : Bases C.toChain} {p : W.Carrier}
    (hp : p ∈ Bs.edgeParent) (hT : C.toChain.heightRatio p = 4 * Δ) :
    mvfderiv W.model C.toChain.heightRatio p ≠ 0 := by
  intro h0
  have hrk2 := Bs.parent.edgeParent_rank_two p hp hT
  have hrk1 := Bs.parent.edgeParent_rank p hp
  have hf : MDifferentiableAt W.model 𝓘(ℝ, BA) (C.toChain.stageMap 1) p :=
    (Bs.parent.edgeParent_smooth p hp).1.mdifferentiableAt (by simp)
  have hTd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio p :=
    (Bs.parent.edgeParent_smooth p hp).2.mdifferentiableAt (by simp)
  have hpair : (mvfderiv W.model
      (fun q => (C.toChain.stageMap 1 q, C.toChain.heightRatio q)) p :
        TangentSpace W.model p →L[ℝ] BA × ℝ) =
      (mvfderiv W.model (C.toChain.stageMap 1) p).prod 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    simpa only [h0, ContinuousLinearMap.prod_apply] using mvfderiv_pair hf hTd v
  have hc := congrArg (fun L : TangentSpace W.model p →L[ℝ] BA × ℝ =>
    Module.finrank ℝ (LinearMap.range (L : TangentSpace W.model p →ₗ[ℝ] BA × ℝ))) hpair
  have h2 := hrk2
  have h1 := hrk1
  have := h2.symm.trans (hc.trans ((finrank_range_prod_zero_P04 _).trans h1))
  norm_num at this

theorem verticalOnly_localData (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (h0 : Φ.stageTags 0 = Finset.univ)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (h1 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 1)
    (h2 : scaleTag (M := M) (Bscale := Bscale) (F := F) ∉ Φ.stageTags 2)
    {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) {Kc : CompactSlimChoice Bs}
    (er : RelativeEdgeRestriction Kc)
    (hsat : Kc.remainder =
      Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder))
    {y : BA}
    (hy : y ∈ C.toChain.stageMap 0 '' Kc.remainder) (hV : Bs.fibre 0 y ⊆ Kc.verticalFace)
    (hH : ∀ ℓ : Kc.EdgeFaceLabel, ¬ Bs.fibre 0 y ⊆ Kc.edgeFaceSet ℓ) :
    ∃ (U : Set W.Carrier) (O : Set BA) (φ : CircleFaceLabel Kc → BA → ℝ),
      IsOpen U ∧ Bs.fibre 0 y ⊆ U ∧ IsOpen O ∧ y ∈ O ∧
      (∀ f ∈ circleLabelsAt Kc y, ContDiffOn ℝ ∞ (φ f) O ∧ φ f y = 0) ∧
      (∀ p ∈ Bs.source 0 ∩ U, p ∈ Kc.remainder ↔
        ∀ f ∈ circleLabelsAt Kc y, φ f (C.toChain.stageMap 0 p) ≤ 0) ∧
      (∀ f ∈ circleLabelsAt Kc y, ∀ p ∈ Kc.remainder ∩ U,
        p ∈ circleFaceSet Kc f ↔ φ f (C.toChain.stageMap 0 p) = 0) ∧
      (∀ p ∈ Bs.fibre 0 y, Surjective fun v : TangentSpace W.model p =>
        fun f : circleLabelsAt Kc y =>
          mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v) := by
  have hFM : Bs.fibre 0 y ⊆ Kc.M₂ := circleFibre_subset_M₂ hsat hy
  have hL : ∀ f ∈ circleLabelsAt Kc y, f = Sum.inr () := by
    intro f hf
    rw [mem_circleLabelsAt] at hf
    rcases f with ℓ | u
    · exact absurd hf (hH ℓ)
    · rfl
  have hvL : (Sum.inr () : CircleFaceLabel Kc) ∈ circleLabelsAt Kc y :=
    mem_circleLabelsAt.mpr hV
  have hFX₂ : ∀ q ∈ Bs.fibre 0 y, q ∈ Bs.source 1 := fun q hq => (hV hq).1.2
  have hFU₂ : ∀ q ∈ Bs.fibre 0 y, q ∈ Bs.edgeParent := fun q hq =>
    Bs.source_one_subset_edgeParent (hFX₂ q hq)
  have hFT : ∀ q ∈ Bs.fibre 0 y, C.toChain.heightRatio q = 4 * Δ := fun q hq => (hV hq).2
  have hFint : ∀ q ∈ Bs.fibre 0 y, q ∈ interior Kc.M₂ := by
    intro q hq
    by_contra hqi
    have hqfr : q ∈ frontier Kc.M₂ := ⟨subset_closure (hFM hq), hqi⟩
    obtain ⟨ℓ, hℓ⟩ := er.face_complete q ⟨hqfr, hFX₂ q hq⟩
    have hqℓ := er.face_label ℓ q ⟨hFM hq, hFX₂ q hq⟩ hℓ
    exact hH ℓ (fibre_subset_circleFace_of_mem C h0 hFM (Sum.inl ℓ) hq hqℓ)
  have hrem : Kc.remainder ⊆ Bs.source 0 := fun q hq => by
    rw [hsat] at hq
    exact hq.1
  obtain ⟨p₀, hp₀⟩ := circleFibre_nonempty hrem hy
  have hp₀y : C.toChain.stageMap 0 p₀ = y := hp₀.2
  have hTc : Continuous C.toChain.heightRatio := Bs.heightRatio_continuous
  have hTreg : ∀ q ∈ Bs.fibre 0 y,
      mvfderiv W.model (fun z => 4 * Δ - C.toChain.heightRatio z) q ≠ 0 := by
    intro q hq h0'
    have hTd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio q :=
      (Bs.parent.edgeParent_smooth q (hFU₂ q hq)).2.mdifferentiableAt (by simp)
    rw [show (fun z => 4 * Δ - C.toChain.heightRatio z) =
        (fun _ => 4 * Δ) - C.toChain.heightRatio from rfl,
      mvfderiv_sub mdifferentiableAt_const hTd, mvfderiv_const, zero_sub, neg_eq_zero] at h0'
    exact mvfderiv_heightRatio_ne_zero C (hFU₂ q hq) (hFT q hq) h0'
  have hcomp : ∀ z, 4 * Δ - BoundaryCircle.circleHeight (M := M) (Bscale := Bscale) (F := F)
      (C.toChain.stageMap 0 z) = 4 * Δ - C.toChain.heightRatio z := fun z => by
    rw [C.toChain.stageMap_zero_eq_E h0]
    rfl
  refine ⟨interior Kc.M₂ ∩ Bs.edgeParent, {x | scaleMarker M Bscale F P x ≠ 0},
    fun _ x => 4 * Δ - BoundaryCircle.circleHeight (M := M) (Bscale := Bscale) (F := F) x,
    isOpen_interior.inter Bs.parent.isOpen_edgeParent,
    fun q hq => ⟨hFint q hq, hFU₂ q hq⟩,
    isOpen_ne_fun (scaleMarker M Bscale F P).continuous continuous_const, ?_, ?_, ?_, ?_, ?_⟩
  · change scaleMarker M Bscale F P y ≠ 0
    rw [← hp₀y, C.toChain.stageMap_zero_eq_E h0]
    exact (CuspZeroLayer.BoundaryStageChainWithBounds.scale_pos C hmap hcore h1 h2 p₀).2.2.ne'
  · intro f _
    refine ⟨contDiffOn_const.sub contDiffOn_circleHeight, ?_⟩
    change 4 * Δ - BoundaryCircle.circleHeight (M := M) (Bscale := Bscale) (F := F) y = 0
    rw [← hp₀y, hcomp, hFT p₀ hp₀, sub_self]
  · rintro p ⟨hpX, hpint, hpU₂⟩
    have hval : (∀ f ∈ circleLabelsAt Kc y,
        (fun _ x => 4 * Δ - BoundaryCircle.circleHeight (M := M) (Bscale := Bscale) (F := F) x :
          CircleFaceLabel Kc → BA → ℝ) f
          (C.toChain.stageMap 0 p) ≤ 0) ↔ 4 * Δ ≤ C.toChain.heightRatio p := by
      constructor
      · intro h
        have h' := h _ hvL
        simp only [hcomp] at h'
        exact sub_nonpos.mp h'
      · intro h f _
        simp only [hcomp]
        exact sub_nonpos.mpr h
    rw [hval]
    have hpM : p ∈ Kc.M₂ := interior_subset hpint
    constructor
    · intro hpR
      by_contra hge
      have hlt : C.toChain.heightRatio p < 4 * Δ := lt_of_not_ge hge
      apply hpR.2
      refine mem_relInterior_iff.mpr ⟨hpM, interior Kc.M₂ ∩ Bs.edgeParent ∩
        {q | C.toChain.heightRatio q < 4 * Δ}, (isOpen_interior.inter
          Bs.parent.isOpen_edgeParent).inter (isOpen_lt hTc continuous_const),
        ⟨⟨hpint, hpU₂⟩, hlt⟩, fun q ⟨⟨⟨_, hqU₂⟩, hqT⟩, hqM⟩ => ⟨hqM, ?_⟩⟩
      rw [Bs.parent.edgeParent_cut]
      exact ⟨hqU₂, show C.toChain.heightRatio q ≤ 4 * Δ from le_of_lt hqT⟩
    · intro hle
      refine ⟨hpM, fun hrel => ?_⟩
      obtain ⟨-, N, hN, hpN, hNsub⟩ := mem_relInterior_iff.mp hrel
      have hP : ∀ q ∈ N ∩ interior Kc.M₂, C.toChain.heightRatio q ≤ 4 * Δ := by
        rintro q ⟨hqN, hqi⟩
        have hqP := hNsub ⟨hqN, interior_subset hqi⟩
        have hqX : q ∈ Bs.source 1 := hqP.2
        rw [Bs.parent.edgeParent_cut] at hqX
        exact hqX.2
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hmax : IsLocalMax C.toChain.heightRatio p :=
          Filter.eventually_of_mem ((hN.inter isOpen_interior).mem_nhds ⟨hpN, hpint⟩)
            fun q hq => (hP q hq).trans_eq heq
        have hreg : mfderiv W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio p ≠ 0 := by
          intro h0'
          apply mvfderiv_heightRatio_ne_zero C hpU₂ heq.symm
          ext v
          change mfderiv W.model 𝓘(ℝ, ℝ) C.toChain.heightRatio p v = 0
          rw [h0']
          rfl
        exact not_isBoundaryPoint_of_mem_source WF hpX
          (isBoundaryPoint_of_isLocalMax_of_mfderiv_ne_zero hmax hreg)
      · exact absurd (hP p ⟨hpN, hpint⟩) (not_le.mpr hlt)
  · rintro f hf p ⟨hpR, -, hpU₂⟩
    rw [hL f hf]
    change p ∈ Kc.verticalFace ↔
      4 * Δ - BoundaryCircle.circleHeight (M := M) (Bscale := Bscale) (F := F) (C.toChain.stageMap 0 p) = 0
    rw [hcomp, sub_eq_zero]
    constructor
    · intro hpV
      exact hpV.2.symm
    · intro hT
      refine ⟨⟨hpR.1, ?_⟩, hT.symm⟩
      rw [Bs.parent.edgeParent_cut]
      exact ⟨hpU₂, le_of_eq hT.symm⟩
  · intro p hp
    have : Subsingleton (circleLabelsAt Kc y) :=
      ⟨fun a b => Subtype.ext ((hL a.1 a.2).trans (hL b.1 b.2).symm)⟩
    have hfun : (fun q => 4 * Δ - BoundaryCircle.circleHeight (M := M) (Bscale := Bscale) (F := F)
        (C.toChain.stageMap 0 q)) = fun z => 4 * Δ - C.toChain.heightRatio z := funext hcomp
    have hne : (mvfderiv W.model (fun q => 4 * Δ - BoundaryCircle.circleHeight (M := M) (Bscale := Bscale)
        (F := F) (C.toChain.stageMap 0 q)) p : TangentSpace W.model p →ₗ[ℝ] ℝ) ≠ 0 := by
      rw [hfun]
      intro h0'
      exact hTreg p hp (ContinuousLinearMap.coe_injective (h0'.trans
        (by rfl : (0 : TangentSpace W.model p →ₗ[ℝ] ℝ) = ((0 : TangentSpace W.model p →L[ℝ] ℝ) :
          TangentSpace W.model p →ₗ[ℝ] ℝ))))
    exact surjective_const_of_ne_zero_P04 (ι := circleLabelsAt Kc y) _ hne

end FacesLabelsLayer.BoundaryStageChainWithBounds

end WithBoundsZero

section CircleCorners

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
  DifferentialGeometry.Topology.Handle.closedCellIsManifold

variable {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace FacesLabelsLayer.BoundaryStageChainWithBounds

theorem circle_corners_surj (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {dec : BoundaryDecompositionSourceBufferedFive C.toChain}
    {zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}
    (G : BoundaryStageGeometryOfBufferedDecomposition zc)
    {ι : Type*} (L : Finset ι) (φ : ι → BA → ℝ) {O : Set BA} (hO : IsOpen O)
    (hιc : ContMDiff (𝓡 2) 𝓘(ℝ, BA) ∞ G.ιcircle)
    {c' : G.cut.circleBaseOpen} (hyO : G.ιcircle c'.1 ∈ O)
    (hφ : ∀ f ∈ L, ContDiffOn ℝ ∞ (φ f) O)
    (hsurj : ∀ p ∈ dec.bases.fibre 0 (G.ιcircle c'.1),
      Surjective fun v : TangentSpace W.model p =>
        fun f : L => mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v) :
    Surjective fun w : TangentSpace (𝓡 2) c' =>
      fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
        (fun b : G.cut.circleBaseOpen => φ f (G.ιcircle b.1)) c' w := by
  have hy : G.ιcircle c'.1 ∈ dec.bases.base 0 := G.circle_range ⟨c'.1, rfl⟩
  obtain ⟨p, hp, hpf⟩ : ∃ p ∈ dec.bases.source 0, C.toChain.stageMap 0 p = G.ιcircle c'.1 := by
    rw [← dec.bases.image_eq 0] at hy
    exact hy
  have hpar : p ∈ G.circle.parent := by
    rw [← SetLike.mem_coe, G.circle_ident.parent_eq]
    exact hp
  have hproj : G.circle.proj ⟨p, hpar⟩ = c'.1 := by
    refine G.circle_ident.emb.injective ?_
    rw [G.circle_ident.proj_eq ⟨p, hpar⟩]
    exact hpf
  let z₀ : G.circle.restrictParent G.cut.circleBaseOpen :=
    ⟨p, G.circle.mem_restrictParent_of hpar (by rw [hproj]; exact c'.2)⟩
  let Pj := G.stageGeometry.circle.restrictProj G.cut.circleBaseOpen
  have hPx : Pj z₀ = c' := Subtype.ext hproj
  have hPj : ContMDiff W.model (𝓡 2) ∞ Pj := G.stageGeometry.circle.restrictProj_smooth _
  have hιV : ContMDiff (𝓡 2) 𝓘(ℝ, BA) ∞ (fun b : G.cut.circleBaseOpen => G.ιcircle b.1) :=
    hιc.comp (contMDiff_subtype_val (I := 𝓡 2) (U := G.cut.circleBaseOpen))
  intro t
  obtain ⟨v, hv⟩ := hsurj p ⟨hp, hpf⟩ t
  refine ⟨mfderiv W.model (𝓡 2) Pj z₀ v, ?_⟩
  funext f
  have hfq : ContMDiffAt W.model 𝓘(ℝ, ℝ) ∞ (fun q => φ f (C.toChain.stageMap 0 q)) p := by
    have h1 : ContDiffAt ℝ ∞ (φ f) (C.toChain.stageMap 0 p) := by
      rw [hpf]
      exact (hφ f f.2).contDiffAt (hO.mem_nhds hyO)
    exact h1.contMDiffAt.comp p ((contMDiff_stageMap C hmap hcore htr hztm 0) p)
  have hlhs : mvfderiv W.model ((fun b : G.cut.circleBaseOpen => φ f (G.ιcircle b.1)) ∘ Pj) z₀ =
      mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p :=
    mvfderiv_comp_subtype_val G.cut.circleSource
      (f := fun q => φ f (C.toChain.stageMap 0 q))
      (g := (fun b : G.cut.circleBaseOpen => φ f (G.ιcircle b.1)) ∘ Pj)
      (fun z => congrArg (φ f)
        (G.circle_ident.proj_eq (G.stageGeometry.circle.restrictIncl _ z))) z₀
      (hfq.mdifferentiableAt (by simp))
  have hGd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ)
      (fun b : G.cut.circleBaseOpen => φ f (G.ιcircle b.1)) c' := by
    have h1 : ContDiffAt ℝ ∞ (φ f) (G.ιcircle c'.1) := (hφ f f.2).contDiffAt (hO.mem_nhds hyO)
    exact (h1.contMDiffAt.comp c' (hιV c')).mdifferentiableAt (by simp)
  have hchain := mvfderiv_comp_apply_of_eq (x := z₀) hGd (hPj.mdifferentiableAt (by simp)) hPx v
  have hvf : mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v = t f := congrFun hv f
  have h2 : mvfderiv (𝓡 2) (fun b : G.cut.circleBaseOpen => φ f (G.ιcircle b.1)) c'
      (mfderiv W.model (𝓡 2) Pj z₀ v) = t f :=
    hchain.symm.trans ((congrArg (fun L => L v) hlhs).trans hvf)
  exact h2

end FacesLabelsLayer.BoundaryStageChainWithBounds

end CircleCorners

end DifferentialGeometry.Geometry.Collapse.BoundaryStage
