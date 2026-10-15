import DifferentialGeometry.Geometry.Fibration.ActualStageEdgeTest
import DifferentialGeometry.Geometry.Fibration.ActualStageSmallMarkers

/-!
# FC27's edge test with the plane rule (PP) for small markers

Blueprint `master207B.tex`, FC27 (B:1658) edge case with CFS27's plane rule (PP) (B:3633–3680) in
the form used by CFS28/CFS31's `hnear` (`stage_small_marker_near_GAF4`): the edge test of
`fc27_edge_test_GAF3` re-assembled from EGP07's pointwise coverage, with the extra clause

  for every `x ∈ S₂`, every preimage `q` of `x` and every retained marker `a` with
  `ρ(c_a) < ρ(q)/5`: `plane x ≤ ker v_a`.

The plane at `x = π₂𝓔⁰(p)` is `im DΦ_j(η_j p)` for EGP06's explicit model `Φ_j = egpModelGraph` at
a core witness `j`; (AS) at `q` with the full edge marker of `j` gives `ρ(q) ≤ 5ρ(j)/4`, hence
`ρ(c_a) < ρ(j)/4`, and such blocks are zero in the model (`egpModelGraph_smallMarker_GAF4`).

* `edge_witness_scale_GAF4`, `edge_pp_point_GAF4`: the two steps at one witness.
* `fc27_edge_test_pp_GAF4` (C14).
-/

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian GC.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Model

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

/-- (AS) at an edge core witness: every preimage `q` of `π₂𝓔⁰(p)` (`p` in the edge core of `j`)
has `ρ(q) ≤ 5ρ(j)/4` (the edge marker of `j` is full at `p`). -/
theorem edge_witness_scale_GAF4 (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4)
    (j : L.edge.finite_centres.toFinset) {p : X} (hp : p ∈ ball j.1 (100 * Δ * ρ j.1))
    (hη : |L.edge.coord j.1 p| ≤ 7 * Δ) (ht : cgpHeight L p ≤ 7 * Δ)
    {q : X} (hq : cgpProjMap L Z (cgpQ2Tags L Z) q = cgpProjMap L Z (cgpQ2Tags L Z) p) :
    ρ q ≤ 5 * ρ j.1 / 4 := by
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hcut : L.edge.cutoff j.1 p = 1 :=
    L.edge.cutoff_eq_one_of_le hΔ0 hj hp (by linarith only [hη, hΔ]) (by
      change cgpHeight L p ≤ 8 * Δ
      linarith only [ht, hΔ])
  have hpos : 0 < cgpMarker L Z (.inr (.inr j)) (cgpProjMap L Z (cgpQ2Tags L Z) q) := by
    rw [hq, cgpMarker_projMap L Z (edge_mem_cgpQ2Tags L Z j), cgpMarker, ← blockMarkerCLM_apply,
      (cgpGlobalMap_markerBlock_GAF2 L Z (.inr (.inr j)) p).2]
    change 0 < ρ j.1 * L.edge.cutoff j.1 p
    rw [hcut, mul_one]
    exact hρ j.1
  exact ((fc27_edge_cloud_scale L Z hΔ hΛ hsmall).1 j q hpos).2

/-- **(PP) at an edge core witness**: for every preimage `q` of `π₂𝓔⁰(p)` and every retained marker
with `ρ(c_a) < ρ(q)/5`, the model plane `im DΦ_j(η_j p)` lies in `ker v_a`. -/
theorem edge_pp_point_GAF4 (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (j : L.edge.finite_centres.toFinset) (sgn c : CGPTag L Z → ℝ) {p : X}
    (hp : p ∈ ball j.1 (100 * Δ * ρ j.1)) (hη : |L.edge.coord j.1 p| ≤ 7 * Δ)
    (ht : cgpHeight L p ≤ 7 * Δ) :
    ∀ q, cgpProjMap L Z (cgpQ2Tags L Z) q = cgpProjMap L Z (cgpQ2Tags L Z) p →
      ∀ a : CGPMarkerIndex L, ρ (cgpMarkerCentre L a) < ρ q / 5 →
        LinearMap.range (fderiv ℝ (egpModelGraph L Z j.1 sgn c) (L.edge.coord j.1 p) :
            ℝ →ₗ[ℝ] BlockSpace (fun _ : CGPTag L Z => ℝ²)) ≤
          LinearMap.ker ((blockMarkerCLM (V := fun _ : CGPTag L Z => ℝ²) (cgpMarkerTag L Z a) :
            BlockSpace (fun _ : CGPTag L Z => ℝ²) →L[ℝ] ℝ) :
              BlockSpace (fun _ : CGPTag L Z => ℝ²) →ₗ[ℝ] ℝ) := by
  intro q hq a ha
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by nlinarith only [hLΛ]
  have h1 := edge_witness_scale_GAF4 L Z hΔ hΛ hsmall j hp hη ht hq
  have hrj := hρ j.1
  have ha' : ρ (cgpMarkerCentre L a) ≤ 99 / 100 * ρ j.1 := by
    linarith only [h1, ha, hrj]
  rintro _ ⟨h, rfl⟩
  exact LinearMap.mem_ker.mpr (egpModelGraph_smallMarker_GAF4 L Z (by linarith only [hΔ]) hΛ hLΛ j.1 sgn c a
    ha' _ h)

end Model

/-- The model metrics of `LocalChartPacketsC14`, as a named local instance. -/
local instance instMetricNC14_GAF4e {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

/-- The model charts of `LocalChartPacketsC14`, as a named local instance. -/
local instance instChartedNC14_GAF4e {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

/-- The cone metrics of `LocalChartPacketsC14`, as a named local instance. -/
local instance instMetricCC14_GAF4e {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

private theorem fc27_use_thresholds_GAF4 {R : ℝ → ℝ → Prop} {Q : Prop}
    (h : ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧ R Lc η₀)
    (k : ∀ Lc η₀ : ℝ, 0 < Lc → 0 < η₀ → R Lc η₀ → Q) : Q := by
  obtain ⟨Lc, η₀, hLc, hη₀, hrow⟩ := h
  exact k Lc η₀ hLc hη₀ hrow

private theorem fc27_use_model_row_GAF4 {A B : Type*} {Q : Prop}
    {H1 H2 H3 H4 H5 H6 H7 H8 : A → B → Prop}
    (h : ∃ a b, H1 a b ∧ H2 a b ∧ H3 a b ∧ H4 a b ∧ H5 a b ∧ H6 a b ∧ H7 a b ∧ H8 a b)
    (k : ∀ a b, H4 a b → H5 a b → H7 a b → H8 a b → Q) : Q := by
  obtain ⟨a, b, hdata⟩ := h
  exact k a b hdata.2.2.2.1 hdata.2.2.2.2.1 hdata.2.2.2.2.2.2.1 hdata.2.2.2.2.2.2.2

private theorem fc27_forall_image_GAF4 {A B : Type*} {S : Set A} {f : A → B}
    {Q : B → Prop} (h : ∀ p ∈ S, Q (f p)) : ∀ x ∈ f '' S, Q x := by
  rintro x ⟨p, hp, rfl⟩
  exact h p hp

private theorem fc27_assemble_pointwise_planes_GAF4 {A B C : Type*} [Nonempty B]
    {S : Set A} {H : C → Prop} {D R K : (A → B) → A → Prop}
    {T : (A → B) → C → A → Prop}
    (hlocal : ∀ f x,
      (D (fun _ => f x) x ∧ (∀ c, H c → T (fun _ => f x) c x) ∧
        R (fun _ => f x) x ∧ K (fun _ => f x) x) →
      D f x ∧ (∀ c, H c → T f c x) ∧ R f x ∧ K f x)
    (h : ∀ x ∈ S, ∃ W : B, D (fun _ => W) x ∧
      (∀ c, H c → T (fun _ => W) c x) ∧ R (fun _ => W) x ∧ K (fun _ => W) x) :
    ∃ f : A → B, (∀ x ∈ S, D f x) ∧
      (∀ c, H c → ∀ x ∈ S, T f c x) ∧
      (∀ x ∈ S, R f x) ∧ ∀ x ∈ S, K f x := by
  classical
  choose! f hf using h
  have hf' (x : A) (hx : x ∈ S) := hlocal f x (hf x hx)
  exact ⟨f, fun x hx => (hf' x hx).1, fun c hc x hx => (hf' x hx).2.1 c hc,
    fun x hx => (hf' x hx).2.2.1, fun x hx => (hf' x hx).2.2.2⟩

/-- **FC27's edge test with (PP)** (`fc27_edge_test_GAF3` plus the small-marker plane rule:
for every `x ∈ S₂`, preimage `q` and retained marker with `ρ(c_a) < ρ(q)/5`,
`plane x ≤ ker v_a`). For (EP) `Γ ∈ (0,1)`, `0 < Σ < min(Γ/200, Γ³/(100C†))`,
`0 < e < min(1/100, ΓΣ/100, Σ/1000)` there are EGP07's thresholds such that on every actual
`LocalChartPacketsC14` with EGP07's hypotheses there are planes `plane x` over `S₂ = gafCloud 1`
(`im DΦ_i(η_i p)` at a core witness) with
(1) `dim plane x = gafStageDim 1` and `plane x ≤ gafStageQ 1 = Q₂`; (2) for ANY selection of
preimages over `S̃₂ = gafCloudEnlarged 1`, the (CS) test at quality `Γ`, radius `r = Σρ(sel x)`:
`hausdorffEDist (S̃₂ ∩ B(x, r/Γ)) ((x + plane x) ∩ B(x, r/Γ)) ≤ Γr`; (3) EGP07's all-preimage rank
clauses for `plane x` at every preimage `q` of `x` in the units of a reference edge centre `i`
(`D w = ρ(i)⁻¹dπ₂𝓔⁰_q(w)` on `ρ(i)⁻²g`-unit vectors: normal error `< e`, projection `≤ 3C†`, a unit
vector with projection `≥ 1/2`, and the projection onto `plane x` is onto). -/
theorem fc27_edge_test_pp_GAF4 {Δ β₂ Γ Sg eg : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂)
    (hβ₂1 : β₂ < 1 / 1000000) (hΓ : Γ ∈ Ioo (0 : ℝ) 1) (hS : 0 < Sg)
    (hSmin : Sg < min (Γ / 200) (Γ ^ 3 / (100 * egpGraphConst)))
    (heg : 0 < eg) (hemin : eg < min (1 / 100) (min (Γ * Sg / 100) (Sg / 1000))) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 →
        σc ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        μ * Δ < eg / (20 * egpGraphConst) / 100 → 0 < σs →
        σs ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        vs < eg / (20 * egpGraphConst) / 100 → e < 1 / 40 →
        1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T → 0 < ζ →
        ζ ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
        εr < eg / (20 * egpGraphConst) / (100 * (1000000 * Δ)) →
        ∃ plane : BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) →
            Submodule ℝ (BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)),
          (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
            Module.finrank ℝ (plane x) = gafStageDim 1 ∧
              plane x ≤ gafStageQ P.toLocalChartFamily P.zero 1) ∧
          (∀ sel : BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) → X,
            (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
              cgpProjMap P.toLocalChartFamily P.zero
                (gafStageTags P.toLocalChartFamily P.zero 1) (sel x) = x) →
            ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
              hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 1 ∩
                  ball x (Sg * ρ (sel x) / Γ))
                ((AffineSubspace.mk' x (plane x) :
                    Set (BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))) ∩
                  ball x (Sg * ρ (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (Sg * ρ (sel x)))) ∧
          (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∃ i ∈ P.edge.centres,
            ∀ q : X,
            cgpProjMap P.toLocalChartFamily P.zero (cgpQ2Tags P.toLocalChartFamily P.zero) q = x →
              (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
                ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                    (cgpQ2Tags P.toLocalChartFamily P.zero)) q w -
                  (plane x).starProjection
                    ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                      (cgpQ2Tags P.toLocalChartFamily P.zero)) q w)‖ < eg) ∧
              (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
                ‖(plane x).starProjection
                    ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                      (cgpQ2Tags P.toLocalChartFamily P.zero)) q w)‖ ≤ 3 * egpGraphConst) ∧
              (∃ w₀ : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w₀ w₀ = 1 ∧
                1 / 2 ≤ ‖(plane x).starProjection ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
                      (cgpProjMap P.toLocalChartFamily P.zero
                        (cgpQ2Tags P.toLocalChartFamily P.zero)) q w₀)‖) ∧
              (∀ k ∈ plane x, ∃ w : TangentSpace 𝓘(ℝ, E3) q,
                  (plane x).starProjection
                    ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                      (cgpQ2Tags P.toLocalChartFamily P.zero)) q w) = k)) ∧
          ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ q,
            cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) q =
              x →
            ∀ a : CGPMarkerIndex P.toLocalChartFamily,
              ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
              plane x ≤ LinearMap.ker ((blockMarkerCLM
                (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)
                (cgpMarkerTag P.toLocalChartFamily P.zero a) :
                  BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
                BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ) := by
  refine fc27_use_thresholds_GAF4 (egp07_coverage hΔ hβ₂ hβ₂1 hΓ hS hSmin heg hemin) ?_
  intro Lc η₀ hLc hη₀ hrow
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P hb
    hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs he hT hTz hζ0 hζθ hζL hεr
  have hrowP := hrow X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hb hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs he hT hTz hζ0 hζθ hζL hεr
  have hΔ0 : 0 ≤ Δ := le_trans zero_le_one hΔ
  refine fc27_assemble_pointwise_planes_GAF4 ?_ ?_
  · intro f x h
    with_reducible exact h
  · refine fc27_forall_image_GAF4 (S := fc27EdgeSet P.toLocalChartFamily 7)
      (f := cgpProjMap P.toLocalChartFamily P.zero (cgpQ2Tags P.toLocalChartFamily P.zero)) ?_
    intro p hp7
    refine Exists.elim hp7 (fun j hpj => ?_)
    have hp := hpj.1
    have hηp := hpj.2.1
    have htp := hpj.2.2
    have hj : j.1 ∈ P.edge.centres := (Set.Finite.mem_toFinset _).mp j.2
    refine fc27_use_model_row_GAF4 (hrowP j.1 hj) ?_
    intro sgn c hlow hQ2 hrk hcov
    have hx : cgpProjMap P.toLocalChartFamily P.zero (cgpQ2Tags P.toLocalChartFamily P.zero) p ∈
        gafCloud P.toLocalChartFamily P.zero 1 := ⟨p, hp7, rfl⟩
    have h78 : 7 * Δ ≤ 8 * Δ :=
      mul_le_mul_of_nonneg_right (by norm_num) hΔ0
    have hη8 : |P.edge.coord j.1 p| ≤ 8 * Δ := hηp.trans h78
    have ht8 : cgpHeight P.toLocalChartFamily p ≤ 8 * Δ := htp.trans h78
    refine ⟨LinearMap.range (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero j.1 sgn c)
        (P.edge.coord j.1 p) : ℝ →ₗ[ℝ]
          BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)), ⟨?_, ?_⟩, ?_,
      ⟨j.1, hj, ?_⟩, edge_pp_point_GAF4 P.toLocalChartFamily P.zero hΔ hΛ hLΛ j sgn c hp hηp htp⟩
    · exact finrank_range_fderiv_eq_one_GAF3 _ _ (hlow _)
    · classical
      exact range_fderiv_le_range_blockRestrict_GAF3 _ _ hQ2 _
    · intro sel hsel
      have hpx : cgpProjMap P.toLocalChartFamily P.zero (cgpQ2Tags P.toLocalChartFamily P.zero) p ∈
          gafCloudEnlarged P.toLocalChartFamily P.zero 1 :=
        gafCloud_subset_enlarged P.toLocalChartFamily P.zero hΔ0 1 hx
      exact hcov p hp hηp htp _ (hsel _ hpx)
    · intro q hq
      have hrkq := hrk p hp hη8 ht8 q hq
      with_reducible exact hrkq.2

end DifferentialGeometry.Geometry.Collapse
