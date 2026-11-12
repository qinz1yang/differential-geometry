module

public import DifferentialGeometry.Geometry.Fibration.EdgePlaneApproximation
public import DifferentialGeometry.Geometry.Fibration.StagePlaneTypes
public import DifferentialGeometry.Analysis.Calculus.FDeriv.Rank

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local instance instMetricNC14_PLNe {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14_PLNe {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14_PLNe {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

section C14

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

open Classical in
theorem edgeStagePlanes_of_row
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz)
    (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) {Γ Sg eg : ℝ}
    (hrow :
    ∀ i ∈ P.edge.centres,
      ∃ sgn c : GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ, (∀ t, |sgn t| ≤ 1) ∧
        ContDiff ℝ ∞ (egpModelGraph P.toLocalChartFamily P.zero i sgn c) ∧
        (∀ a, ‖fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c) a‖ ≤
            egpGraphConst ∧
          ‖fderiv ℝ (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)) a‖ ≤
            egpGraphConst) ∧
        (∀ a v : ℝ, ‖v‖ ≤ ‖fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c) a v‖) ∧
        (∀ a, blockRestrict (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)
          (egpModelGraph P.toLocalChartFamily P.zero i sgn c a) =
            egpModelGraph P.toLocalChartFamily P.zero i sgn c a) ∧
        (∀ x ∈ ball i (100 * Δ * ρ i), |P.edge.coord i x| ≤ 8 * Δ →
          cgpHeight P.toLocalChartFamily x ≤ 8 * Δ →
          ‖(ρ i)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero
              (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) x -
            egpModelGraph P.toLocalChartFamily P.zero i sgn c (P.edge.coord i x)‖ < eg ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
            ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) x w -
              fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
                (P.edge.coord i x) (mvfderiv 𝓘(ℝ, E3) (P.edge.coord i) x w)‖ < eg) ∧
        (∀ p ∈ ball i (100 * Δ * ρ i), |P.edge.coord i p| ≤ 8 * Δ →
          cgpHeight P.toLocalChartFamily p ≤ 8 * Δ → ∀ q : X,
          cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) q =
            cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) p →
          P.edge.coord i q = P.edge.coord i p ∧
          (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
            ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w -
              (LinearMap.range (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
                (P.edge.coord i p) : ℝ →ₗ[ℝ]
                  BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))).starProjection
                ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                  (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ < eg) ∧
          (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
            ‖(LinearMap.range (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
                (P.edge.coord i p) : ℝ →ₗ[ℝ]
                  BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))).starProjection
                ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                  (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ ≤ 3 * egpGraphConst) ∧
          (∃ w₀ : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w₀ w₀ = 1 ∧
            1 / 2 ≤ ‖(LinearMap.range (fderiv ℝ
                (egpModelGraph P.toLocalChartFamily P.zero i sgn c) (P.edge.coord i p) :
                ℝ →ₗ[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
                ).starProjection ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
                  (cgpProjMap P.toLocalChartFamily P.zero
                    (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w₀)‖) ∧
          (∀ k ∈ LinearMap.range (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
              (P.edge.coord i p) : ℝ →ₗ[ℝ]
                BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
            ∃ w : TangentSpace 𝓘(ℝ, E3) q,
              (LinearMap.range (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
                (P.edge.coord i p) : ℝ →ₗ[ℝ]
                  BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))).starProjection
                ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                  (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w) = k)) ∧
        ∀ p ∈ ball i (100 * Δ * ρ i), |P.edge.coord i p| ≤ 7 * Δ →
          cgpHeight P.toLocalChartFamily p ≤ 7 * Δ → ∀ p' : X,
          cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) p' =
            cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) p →
          hausdorffEDist (cgpProjMap P.toLocalChartFamily P.zero
              (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) '' edgeCloudSet P.toLocalChartFamily 8 ∩
              ball (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) p) (Sg * ρ p' / Γ))
            ((AffineSubspace.mk' (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) p)
                (LinearMap.range (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
                  (P.edge.coord i p) : ℝ →ₗ[ℝ]
                    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) :
                Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
              ball (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) p) (Sg * ρ p' / Γ)) ≤
            ENNReal.ofReal (Γ * (Sg * ρ p'))) :
    Nonempty (EdgeStagePlanes P Γ Sg eg) := by
  have hΔ0 : 0 ≤ Δ := zero_le_one.trans hΔ
  have hΔ78 : 7 * Δ ≤ 8 * Δ :=
    mul_le_mul_of_nonneg_right (by norm_num : (7 : ℝ) ≤ 8) hΔ0
  have hm : ∀ a : P.toLocalChartFamily.edge.finite_centres.toFinset, a.1 ∈ P.edge.centres :=
    fun a => (Set.Finite.mem_toFinset _).mp a.2
  choose sgnf cf hspec using fun a : P.toLocalChartFamily.edge.finite_centres.toFinset => hrow a.1
      (hm a)
  try clear hrow hm
  have hpt : ∀ x : gafCloud P.toLocalChartFamily P.zero 1,
      ∃ (p : X) (j : P.toLocalChartFamily.edge.finite_centres.toFinset),
        p ∈ ball j.1 (100 * Δ * ρ j.1) ∧ |P.edge.coord j.1 p| ≤ 7 * Δ ∧
        cgpHeight P.toLocalChartFamily p ≤ 7 * Δ ∧
        cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) p =
          x.1 := by
    intro x
    obtain ⟨p, hp, hpx⟩ := x.2
    have hp' : p ∈ edgeCloudSet P.toLocalChartFamily 7 := hp
    obtain ⟨j, hpj, hηj, htj⟩ := hp'
    exact ⟨p, j, hpj, hηj, htj, hpx⟩
  choose pre ref hpre using hpt
  try clear hpt
  have hrp : ∀ x : gafCloudEnlarged P.toLocalChartFamily P.zero 1, ∃ q : X,
      q ∈ gafStageEnlargement P.toLocalChartFamily P.zero 1 ∧
        cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) q =
          x.1 := fun x => x.2
  choose rpre hrpre using hrp
  try clear hrp
  let D : StagePlaneData X (BlockSpace
      (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ℝ
      P.toLocalChartFamily.edge.finite_centres.toFinset (gafCloud P.toLocalChartFamily P.zero 1)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 1) :=
    ⟨rpre, pre, ref, (fun a => egpModelGraph P.toLocalChartFamily P.zero a.1 (sgnf a) (cf a)),
      (fun _ => ContinuousLinearMap.id ℝ _), (fun a => P.edge.coord a.1)⟩
  have hDpl : ∀ x (hx : x ∈ gafCloud P.toLocalChartFamily P.zero 1),
      D.plane x = LinearMap.range (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero
        (ref ⟨x, hx⟩).1 (sgnf (ref ⟨x, hx⟩)) (cf (ref ⟨x, hx⟩)))
        (P.edge.coord (ref ⟨x, hx⟩).1 (pre ⟨x, hx⟩)) : ℝ →ₗ[ℝ]
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) := fun x hx => by
    exact D.plane_of_mem hx
  refine ⟨{ toStagePlaneData := D
            sgn := sgnf
            trans := cf
            model_eq := fun a => rfl
            prune_eq := fun a => rfl
            coord_eq := fun a => rfl
            sgn_le := fun a => (hspec a).1
            model_bounds := fun a => (hspec a).2.2.1
            model_lower := fun a => (hspec a).2.2.2.1
            model_mem_Q := fun a => (hspec a).2.2.2.2.1
            model_tg := fun a => (hspec a).2.2.2.2.2.1
            rpre_spec := fun x => hrpre x
            pre_spec := fun x => hpre x
            dimension := fun x hx => by
              rw [hDpl x hx]
              have hlow := (hspec (ref ⟨x, hx⟩)).2.2.2.1
                (P.edge.coord (ref ⟨x, hx⟩).1 (pre ⟨x, hx⟩))
              have hmem := (hspec (ref ⟨x, hx⟩)).2.2.2.2.1
              exact ⟨DifferentialGeometry.Analysis.finrank_range_fderiv_eq_one_of_norm_le
                  (egpModelGraph P.toLocalChartFamily P.zero (ref ⟨x, hx⟩).1
                    (sgnf (ref ⟨x, hx⟩)) (cf (ref ⟨x, hx⟩)))
                  (P.edge.coord (ref ⟨x, hx⟩).1 (pre ⟨x, hx⟩)) hlow,
                range_fderiv_le_range_blockRestrict
                  (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)
                  (egpModelGraph P.toLocalChartFamily P.zero (ref ⟨x, hx⟩).1
                    (sgnf (ref ⟨x, hx⟩)) (cf (ref ⟨x, hx⟩)))
                  hmem (P.edge.coord (ref ⟨x, hx⟩).1 (pre ⟨x, hx⟩))⟩
            cloudy := fun sel hsel x hx => by
              have hxT := gafCloud_subset_enlarged P.toLocalChartFamily P.zero hΔ0 1 hx
              have hpx := (hpre ⟨x, hx⟩).2.2.2
              have h := (hspec (ref ⟨x, hx⟩)).2.2.2.2.2.2.2 (pre ⟨x, hx⟩) (hpre ⟨x, hx⟩).1
                (hpre ⟨x, hx⟩).2.1 (hpre ⟨x, hx⟩).2.2.1 (sel x) ((hsel x hxT).trans hpx.symm)
              have hpx' : cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)
                  (pre ⟨x, hx⟩) = x := hpx
              rw [hpx'] at h
              rw [hDpl x hx]
              exact h
            normal := fun x hx q hq => by
              have hpx := (hpre ⟨x, hx⟩).2.2.2
              have h := (hspec (ref ⟨x, hx⟩)).2.2.2.2.2.2.1 (pre ⟨x, hx⟩) (hpre ⟨x, hx⟩).1
                (le_trans (hpre ⟨x, hx⟩).2.1 hΔ78) (le_trans (hpre ⟨x, hx⟩).2.2.1 hΔ78) q
                (hq.trans hpx.symm)
              change egpNormalSpec P eg (D.plane x) (ref ⟨x, hx⟩).1 q
              rw [hDpl x hx]
              unfold egpNormalSpec
              run_tac do
                let g ← Lean.Elab.Tactic.getMainGoal
                let mut hFvar? : Option Lean.FVarId := none
                for decl in (← g.getDecl).lctx do
                  if decl.userName.eraseMacroScopes == `h then
                    hFvar? := some decl.fvarId
                let some hFvar := hFvar? | throwError "normal clause h not found"
                let h2 := Lean.Expr.proj ``And 1 (Lean.mkFVar hFvar)
                g.assign h2
            small_pp := fun x hx q hq a ha => by
              have hpx := (hpre ⟨x, hx⟩).2.2.2
              rw [hDpl x hx]
              exact edge_pp_point P.toLocalChartFamily P.zero hΔ hΛ hLΛ (ref ⟨x, hx⟩)
                (sgnf (ref ⟨x, hx⟩)) (cf (ref ⟨x, hx⟩))
                (hpre ⟨x, hx⟩).1 (hpre ⟨x, hx⟩).2.1 (hpre ⟨x, hx⟩).2.2.1 q
                (hq.trans hpx.symm) a ha }⟩

theorem exists_edgeStagePlanes {Δ β₂ Γ Sg eg : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂)
    (hβ₂1 : β₂ < 1 / 1000000) (hΓ : Γ ∈ Ioo (0 : ℝ) 1) (hS : 0 < Sg)
    (hSmin : Sg < min (Γ / 200) (Γ ^ 3 / (100 * egpGraphConst)))
    (heg : 0 < eg) (hemin : eg < min (1 / 100) (min (Γ * Sg / 100) (Sg / 1000))) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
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
        Nonempty (EdgeStagePlanes P Γ Sg eg) := by
  obtain ⟨Lc, η₀, hLc, hη₀, hrow⟩ := edge_cloud_coverage hΔ hβ₂ hβ₂1 hΓ hS hSmin heg hemin
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P hb
    hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs he hT hTz hζ0 hζθ hζL hεr
  exact edgeStagePlanes_of_row P hΔ hΛ hLΛ
    (hrow X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P hb hs
      hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs he hT hTz hζ0 hζθ hζL hεr)

end C14

end DifferentialGeometry.Geometry.Collapse
