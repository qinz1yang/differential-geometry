module

public import DifferentialGeometry.Analysis.Calculus.FDeriv.ZeroBlock
public import DifferentialGeometry.Geometry.Fibration.ActiveSupportBound
public import DifferentialGeometry.Geometry.Fibration.StageChainE
public import DifferentialGeometry.Geometry.Fibration.StageEdgeTest
public import DifferentialGeometry.Geometry.Fibration.StageFirstTest
public import DifferentialGeometry.Geometry.Fibration.StagePlaneZeroBlock
public import DifferentialGeometry.Geometry.Fibration.StageSlimTestApplications
public import DifferentialGeometry.Geometry.Fibration.SupportScaleComparison
public import DifferentialGeometry.Topology.MetricSpace.WithLpProduct

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveCentres

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricNB
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNB
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCB
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem pointwise_active_le
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (x : X) :
    ({j | j ∈ P.circle.centres ∧ P.circle.cutoff j x ≠ 0}.ncard : ℝ) +
      {j | j ∈ P.slim.centres ∧ P.slim.cutoff j x ≠ 0}.ncard +
      {j | j ∈ P.edge.centres ∧ P.edge.cutoff j x ≠ 0}.ncard +
      {k | ∃ hk : k ∈ P.zero.centres,
        Calculus.annularCutoff Calculus.cutoffProfile ((P.zero.zero k hk).radial x) ≠ 0}.ncard ≤
      activeSupportBound := by
  have hcount := (localChartFamily_support_bounds P hΛ hΔ hμ hτ hLΛ hLmax he hT x).1
  have hx : x ∈ ball x (10 * ρ x) := mem_ball_self (mul_pos (by norm_num) (hρ x))
  have hC : {j | j ∈ P.circle.centres ∧ P.circle.cutoff j x ≠ 0}.ncard ≤
      {j | j ∈ P.circle.centres ∧
        (tsupport (P.circle.cutoff j) ∩ ball x (10 * ρ x)).Nonempty}.ncard :=
    Set.ncard_le_ncard (fun j hj => ⟨hj.1, x, subset_tsupport _ hj.2, hx⟩)
      (P.circle.finite_centres.subset fun _ hj => hj.1)
  have hS : {j | j ∈ P.slim.centres ∧ P.slim.cutoff j x ≠ 0}.ncard ≤
      {j | j ∈ P.slim.centres ∧
        (tsupport (P.slim.cutoff j) ∩ ball x (10 * ρ x)).Nonempty}.ncard :=
    Set.ncard_le_ncard (fun j hj => ⟨hj.1, x, subset_tsupport _ hj.2, hx⟩)
      (P.slim.finite_centres.subset fun _ hj => hj.1)
  have hE : {j | j ∈ P.edge.centres ∧ P.edge.cutoff j x ≠ 0}.ncard ≤
      {j | j ∈ P.edge.centres ∧
        (tsupport (P.edge.cutoff j) ∩ ball x (10 * ρ x)).Nonempty}.ncard :=
    Set.ncard_le_ncard (fun j hj => ⟨hj.1, x, subset_tsupport _ hj.2, hx⟩)
      (P.edge.finite_centres.subset fun _ hj => hj.1)
  have hZ : {k | ∃ hk : k ∈ P.zero.centres,
        Calculus.annularCutoff Calculus.cutoffProfile ((P.zero.zero k hk).radial x) ≠ 0}.ncard ≤
      (zeroMeetingList P.zero x 10).ncard := by
    refine Set.ncard_le_ncard ?_ (P.zero.finite_centres.subset fun _ hk => hk.choose)
    rintro k ⟨hk, hne⟩
    exact ⟨hk, x, subset_tsupport _ hne, hx⟩
  have hC' : ({j | j ∈ P.circle.centres ∧ P.circle.cutoff j x ≠ 0}.ncard : ℝ) ≤
      {j | j ∈ P.circle.centres ∧
        (tsupport (P.circle.cutoff j) ∩ ball x (10 * ρ x)).Nonempty}.ncard := by
    exact_mod_cast hC
  have hS' : ({j | j ∈ P.slim.centres ∧ P.slim.cutoff j x ≠ 0}.ncard : ℝ) ≤
      {j | j ∈ P.slim.centres ∧
        (tsupport (P.slim.cutoff j) ∩ ball x (10 * ρ x)).Nonempty}.ncard := by
    exact_mod_cast hS
  have hE' : ({j | j ∈ P.edge.centres ∧ P.edge.cutoff j x ≠ 0}.ncard : ℝ) ≤
      {j | j ∈ P.edge.centres ∧
        (tsupport (P.edge.cutoff j) ∩ ball x (10 * ρ x)).Nonempty}.ncard := by
    exact_mod_cast hE
  have hZ' : ({k | ∃ hk : k ∈ P.zero.centres,
        Calculus.annularCutoff Calculus.cutoffProfile ((P.zero.zero k hk).radial x) ≠ 0}.ncard :
          ℝ) ≤ (zeroMeetingList P.zero x 10).ncard := by
    exact_mod_cast hZ
  linarith


attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem exists_cloud_plane_approximation {Δ β₂ ν : ℝ} (hΔ : 1200 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000)
    (hν : 0 < ν) (hν1 : ν < 1) (Γ sg eg : Fin 3 → ℝ) (hΓ : ∀ st, 0 < Γ st ∧ Γ st < 1)
    (hsg : ∀ st, 0 < sg st ∧ sg st < min (Γ st / 200) (Γ st ^ 3 / (100 * gafGraphConst st)))
    (heg : ∀ st, 0 < eg st ∧
      eg st < min (1 / 100) (min (Γ st * sg st / 100) (sg st / 1000))) :
    ∃ σ η₂ γ₀ ηc θ η₁ θs Lc η₀ Lc' η₀' : ℝ,
      (0 < σ ∧ σ ≤ 1 / 1000 ∧ 0 < η₂ ∧ 0 < γ₀ ∧ 0 < ηc ∧ 0 < θ ∧ θ < 1 ∧ 0 < η₁ ∧
        0 < θs ∧ θs < 1 ∧ 0 < Lc ∧ 0 < η₀ ∧ 0 < Lc' ∧ 0 < η₀') ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 1000000 * Δ * Λ < 1 / 100000 →
        4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        0 ≤ ε → ε ≤ 1 → 0 ≤ σc → σc ≤ θ ^ 2 / 1000 → μ * Δ ≤ θ / 100 →
        3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → 0 < γc → γc ≤ γ₀ →
        βc ≤ ηc → b ≤ η₁ → β 1 ≤ η₁ → 0 < σs → σs ≤ θ ^ 2 / 1000 → vs ≤ θ / 100 → 0 < ζ →
        ζ ≤ θ ^ 2 / 1000 → εr ≤ θ / 100 → 20 * Λz ≤ T → σ⁻¹ ≤ Lmax →
        1000 * tcpGraphConst * Δ * Λ < eg 0 →
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → σs < θs ^ 2 / 10 ^ 6 → vs < θs / 100 →
        ζ < θs ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
        εr < θs / (100 * (1000000 * Δ)) →
        b ≤ η₀' → s < 1 / 1000000 → β 1 ≤ η₀' → Lc' ≤ Lmax →
        σc ≤ (eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        μ * Δ < eg 1 / (20 * egpGraphConst) / 100 →
        σs ≤ (eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        vs < eg 1 / (20 * egpGraphConst) / 100 →
        ζ ≤ (eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
        εr < eg 1 / (20 * egpGraphConst) / (100 * (1000000 * Δ)) →
        ∀ sel : Fin 3 → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
        (∀ st, ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
          cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st)
            (sel st x) = x) →
        ∃ plane : Fin 3 → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
            Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
          ∀ st, ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
            Module.finrank ℝ (plane st x) = gafStageDim st ∧
            plane st x ≤ gafStageQ P.toLocalChartFamily P.zero st ∧
            hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero st ∩
                ball x (sg st * ρ (sel st x) / Γ st))
              ((AffineSubspace.mk' x (plane st x) :
                  Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
                ball x (sg st * ρ (sel st x) / Γ st)) ≤
              ENNReal.ofReal (Γ st * (sg st * ρ (sel st x))) := by
  have hΔ1 : (1 : ℝ) ≤ Δ := by linarith
  have hm0 := (hsg 0).2
  have he0 := (heg 0).2
  have hsg0Γ : sg 0 < Γ 0 / 200 := lt_of_lt_of_le hm0 (min_le_left _ _)
  have hsg0C : sg 0 < Γ 0 ^ 3 / (100 * tcpGraphConst) := lt_of_lt_of_le hm0 (min_le_right _ _)
  have he01 : eg 0 < 1 / 100 := lt_of_lt_of_le he0 (min_le_left _ _)
  have he0Γ : eg 0 < Γ 0 * sg 0 / 100 :=
    lt_of_lt_of_le he0 ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨σ, hσ, hσ1, η₂, γ₀, ηc, θ, hη₂, hγ₀, hηc, hθ, hθ1, hrow0⟩ :=
    first_test (hΓ 0).1 (hΓ 0).2 (hsg 0).1 hsg0Γ hsg0C (heg 0).1 he01 he0Γ hν hν1
  obtain ⟨η₁, hη₁, h0⟩ := hrow0 Δ hΔ
  have hm2 := (hsg 2).2
  have he2 := (heg 2).2
  have hsg2Γ : sg 2 < Γ 2 / 200 := lt_of_lt_of_le hm2 (min_le_left _ _)
  have hsg2C : sg 2 < Γ 2 ^ 3 / (100 * sgpGraphBound) := lt_of_lt_of_le hm2 (min_le_right _ _)
  have he21 : eg 2 < 1 / 100 := lt_of_lt_of_le he2 (min_le_left _ _)
  have he2Γ : eg 2 < Γ 2 * sg 2 / 100 :=
    lt_of_lt_of_le he2 ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨θs, hθs, hθs1, Lc, η₀, hLc, hη₀, h2⟩ :=
    slim_test hΔ1 hβ₂ (by linarith) (hΓ 2).1 (hΓ 2).2 (hsg 2).1 hsg2Γ hsg2C
      (heg 2).1 he21 he2Γ
  obtain ⟨Lc', η₀', hLc', hη₀', h1⟩ :=
    edge_test hΔ1 hβ₂ hβ₂1 ⟨(hΓ 1).1, (hΓ 1).2⟩ (hsg 1).1 (hsg 1).2 (heg 1).1 (heg 1).2
  refine ⟨σ, η₂, γ₀, ηc, θ, η₁, θs, Lc, η₀, Lc', η₀',
    ⟨hσ, hσ1, hη₂, hγ₀, hηc, hθ, hθ1, hη₁, hθs, hθs1, hLc, hη₀, hLc', hη₀'⟩, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25
    t26 t27 t28 t29 t30 t31 s1 s2 s3 s4 s5 s6 s7 s8 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 sel hsel
  have T0 := h0 P t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21
    t22 t23 t24 t25 t26 t27 t28 t29 t30 t31
  have T1 := h1 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    e1 e2 e3 e4 t1 t4 t2 t3 e5 e6 t23 e7 e8 t6 t7 t29 t26 e9 e10 e11
  have T2 := h2 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    s1 s2 s3 t1 t4 t6 t7 t29 t23 s4 s5 t26 s6 s7 s8
  have hall : ∀ st : Fin 3, ∃ W : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
        Module.finrank ℝ (W x) = gafStageDim st ∧
        W x ≤ gafStageQ P.toLocalChartFamily P.zero st ∧
        hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero st ∩
            ball x (sg st * ρ (sel st x) / Γ st))
          ((AffineSubspace.mk' x (W x) :
              Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
            ball x (sg st * ρ (sel st x) / Γ st)) ≤
          ENNReal.ofReal (Γ st * (sg st * ρ (sel st x))) := by
    intro st
    fin_cases st
    · exact T0.elim fun W hW => ⟨W, fun x hx =>
        ⟨(hW.1 x hx).1, (hW.1 x hx).2, hW.2.1 (sel 0) (hsel 0) x hx⟩⟩
    · exact T1.elim fun W hW => ⟨W, fun x hx =>
        ⟨(hW.1 x hx).1, (hW.1 x hx).2, hW.2.1 (sel 1) (hsel 1) x hx⟩⟩
    · exact T2.elim fun W hW => ⟨W, fun x hx =>
        ⟨(hW.1 x hx).1, (hW.1 x hx).2, hW.2.1 (sel 2) (hsel 2) x hx⟩⟩
  choose plane hplane using hall
  exact ⟨plane, hplane⟩

end DifferentialGeometry.Geometry.Collapse

end MoveCentres

section MoveLocality

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

section Generic

variable {κ : Type*} [Finite κ] {W : κ → Type*} [∀ i, NormedAddCommGroup (W i)]
  [∀ i, InnerProductSpace ℝ (W i)]

end Generic

section Models

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

open Classical in
theorem egpModel_smallBlock (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (a : X) (sgn c : GlobalBlockIndex L Z → ℝ) (i : RetainedMarkerIndex L)
    (hi : ρ (cgpMarkerCentre L i) ≤ 99 / 100 * ρ a) (u : ℝ) :
    egpModelGraph L Z a sgn c u (cgpMarkerTag L Z i) = 0 := by
  have hra := hρ a
  rcases i with j | j | j
  · rfl
  · change egpModelComponent L Z a sgn c (.inr (.inl j)) u = 0
    have hS : j.1 ∉ egpSlimList L a := by
      intro hS
      have h1 := egpSlimList_ratio L hΔ hΛ hLΛ hS
      change ρ j.1 ≤ 99 / 100 * ρ a at hi
      linarith
    simp only [egpModelComponent, hS, ↓reduceIte]
    rfl
  · change egpModelComponent L Z a sgn c (.inr (.inr (.inl j))) u = 0
    have hja : j.1 ≠ a := by
      intro hja
      change ρ j.1 ≤ 99 / 100 * ρ a at hi
      rw [hja] at hi
      linarith
    have hS : j.1 ∉ egpEdgeList L a := by
      intro hS
      have h1 := egpEdgeList_ratio L hΔ hΛ hLΛ hS
      change ρ j.1 ≤ 99 / 100 * ρ a at hi
      linarith
    simp only [egpModelComponent, hja, hS, ↓reduceIte]
    rfl

open Classical in
theorem sgpFull_smallBlock (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (a : L.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ) (i : RetainedMarkerIndex L)
    (hi : ρ (cgpMarkerCentre L i) ≤ 99 / 100 * ρ a.1) (u : ℝ) :
    sgpFullGraph L Z a sgn c zsgn zc u (cgpMarkerTag L Z i) = 0 := by
  have hra := hρ a.1
  rcases i with j | j | j
  · rfl
  · change sgpSlimModelBlock L a sgn c j u = 0
    have hja : j ≠ a := by
      rintro rfl
      change ρ j.1 ≤ 99 / 100 * ρ j.1 at hi
      linarith
    have hS : j.1 ∉ sgpSlimList L.slim a.1 := by
      intro hS
      have h1 := (sgpSlimList_bounds L hΔ hΛ hLΛ hS).2.1
      have h2 := (lt_div_iff₀ hra).mp h1
      change ρ j.1 ≤ 99 / 100 * ρ a.1 at hi
      linarith
    unfold sgpSlimModelBlock
    rw [ite_eq_right hja, ite_eq_right hS]
  · rfl

theorem ratio_chain (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4)
    (st : Fin 3) (sel : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged L Z st, cgpProjMap L Z (gafStageTags L Z st) (sel x) = x)
    {εc σ : ℝ} (hε : 0 < εc) (hσ : 0 < σ) (hσε : 128 * εc⁻¹ * σ ≤ 1 / 5) {p q : X}
    {x y : BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)}
    (hpx : cgpProjMap L Z (gafStageTags L Z st) p = x) (hx : x ∈ gafCloud L Z st)
    (hy : y ∈ gafCloud L Z st) (hqy : cgpProjMap L Z (gafStageTags L Z st) q = y)
    (hmeet : (closedBall y (80 * εc⁻¹ * (σ * ρ (sel y))) ∩
      ball x (8 * εc⁻¹ * (σ * ρ (sel x)))).Nonempty) :
    27 / 125 * ρ p ≤ ρ q := by
  classical
  obtain ⟨z, hz1, hz2⟩ := hmeet
  have hεi : 0 < εc⁻¹ := inv_pos.mpr hε
  have hrx := hρ (sel x)
  have hry := hρ (sel y)
  have h1 := mem_closedBall.mp hz1
  have h2 := mem_ball.mp hz2
  have hd : dist y x ≤ 88 * εc⁻¹ * max (σ * ρ (sel y)) (σ * ρ (sel x)) := by
    have h3 : dist y x ≤ dist z y + dist z x := dist_triangle_left y x z
    have hm1 : σ * ρ (sel y) ≤ max (σ * ρ (sel y)) (σ * ρ (sel x)) := le_max_left _ _
    have hm2 : σ * ρ (sel x) ≤ max (σ * ρ (sel y)) (σ * ρ (sel x)) := le_max_right _ _
    nlinarith
  have hΔ0 : (0 : ℝ) ≤ Δ := by linarith
  have hxT := gafCloud_subset_enlarged L Z hΔ0 st hx
  have hyT := gafCloud_subset_enlarged L Z hΔ0 st hy
  have hLs : 88 * εc⁻¹ * σ ≤ 1 / 5 := by
    have : 0 ≤ εc⁻¹ * σ := by positivity
    nlinarith
  have hmcb := (gafCloud_mcb L Z hΔ hΛ hsmall st sel hsel hσ.le (by positivity) hLs x hxT y
    hyT hd).1
  have h5 : 3 / 5 * ρ (sel x) ≤ ρ (sel y) := by
    have h6 : σ * (3 / 5 * ρ (sel x)) ≤ σ * ρ (sel y) := by
      have : σ * ρ (sel x) / (5 / 3) = σ * (3 / 5 * ρ (sel x)) := by ring
      linarith
    exact le_of_mul_le_mul_left h6 hσ
  have h7 := (gafCloudEnlarged_two_preimages L Z hΔ hΛ hsmall st x hxT p (sel x)
    hpx (hsel x hxT)).1
  have h8 := (gafCloudEnlarged_two_preimages L Z hΔ hΛ hsmall st y hyT (sel y) q
    (hsel y hyT) hqy).1
  linarith only [h5, h7, h8]

theorem projMap_block_eq_zero (st : Fin 3) (i : RetainedMarkerIndex L) (q : X)
    (h0 : cgpMarkerCutoff L i q = 0) :
    cgpProjMap L Z (gafStageTags L Z st) q (cgpMarkerTag L Z i) = 0 := by
  classical
  by_cases hmem : cgpMarkerTag L Z i ∈ gafStageTags L Z st
  · rw [cgpProjMap_apply_of_mem L Z hmem]
    have hb := cgpGlobalMap_markerBlock L Z i q
    rw [h0, mul_zero, zero_smul] at hb
    exact DifferentialGeometry.Metric.withLp_prod_ext hb.1 hb.2
  · exact cgpProjMap_apply_of_not_mem L Z hmem q

end Models

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X]
  [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem markerCentre_scale_ge_four_fifths (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hsmall : Λ * (1000000 * Δ) ≤ 1 / 4)
    (a : RetainedMarkerIndex P.toLocalChartFamily) {q : X}
    (hq : q ∈ ball (cgpMarkerCentre P.toLocalChartFamily a)
      (cgpMarkerDomain P.toLocalChartFamily a * ρ (cgpMarkerCentre P.toLocalChartFamily a))) :
    4 / 5 * ρ q ≤ ρ (cgpMarkerCentre P.toLocalChartFamily a) := by
  have h := cgpMarker_domain_scale P.toLocalChartFamily hΔ hΛ hsmall a q
    (ball_subset_closedBall hq)
  linarith [h.2]

theorem whole_block_locality (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (st : Fin 3) {p : X}
    {x u : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hpx : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st) p =
      x) (hx : x ∈ gafCloud P.toLocalChartFamily P.zero st)
    (hu : u ∈ gafCloud P.toLocalChartFamily P.zero st)
    (hmeet : (closedBall u (80 * (Ξ st)⁻¹ * (S st * ρ (C.toChain.sel st u))) ∩
      ball x (8 * (Ξ st)⁻¹ * (S st * ρ (C.toChain.sel st x)))).Nonempty)
    (i : RetainedMarkerIndex P.toLocalChartFamily)
    (hi : ρ (cgpMarkerCentre P.toLocalChartFamily i) < ρ p / 16) :
    u (cgpMarkerTag P.toLocalChartFamily P.zero i) = 0 ∧
      ∀ w ∈ C.toChain.plane st u, w (cgpMarkerTag P.toLocalChartFamily P.zero i) = 0 := by
  classical
  obtain ⟨hΛ, hΔ, -, -, hLΛ, -, -, -, hσs, hσs1, -⟩ := C.toChain.std
  obtain ⟨hnum, -⟩ := C.toChain.numbers
  obtain ⟨hΞ, hsg, hmo, -⟩ := hnum st
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := C.toChain.small
  have hΔ0 : 0 < Δ := by linarith
  have hdat := gafMarker_data P.toLocalChartAtlas hΛ hΔ hLΛ hσs hσs1
  have key : ∀ q : X, cgpProjMap P.toLocalChartFamily P.zero
      (gafStageTags P.toLocalChartFamily P.zero st) q = u →
      27 / 125 * ρ p ≤ ρ q ∧ cgpMarkerCutoff P.toLocalChartFamily i q = 0 := by
    intro q hq
    have hr := ratio_chain P.toLocalChartFamily P.zero hΔ hΛ hsmall st (C.toChain.sel st)
      (C.toChain.hsel st) hΞ hsg hmo hpx hx hu hq hmeet
    refine ⟨hr, le_antisymm ?_ (hdat.1 i q)⟩
    by_contra hpos
    have h := hdat.2.2 i q (lt_of_not_ge hpos)
    have hp := hρ p
    nlinarith [h.2]
  have hcore : ∀ q : X, cgpProjMap P.toLocalChartFamily P.zero
      (gafStageTags P.toLocalChartFamily P.zero st) q = u →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        q ∈ ball (cgpMarkerCentre P.toLocalChartFamily a)
          (cgpMarkerDomain P.toLocalChartFamily a * ρ (cgpMarkerCentre P.toLocalChartFamily a)) →
        ρ (cgpMarkerCentre P.toLocalChartFamily i) ≤
          1 / 2 * ρ (cgpMarkerCentre P.toLocalChartFamily a) := by
    intro q hq a ha
    have h1 := (key q hq).1
    have h2 := markerCentre_scale_ge_four_fifths hΔ hΛ hsmall a ha
    have hp := hρ p
    nlinarith
  have hsel := C.toChain.hsel st
  have hΔ' : (0 : ℝ) ≤ Δ := hΔ0.le
  refine ⟨?_, ?_⟩
  · have hq := hsel u (gafCloud_subset_enlarged P.toLocalChartFamily P.zero hΔ' st hu)
    rw [← hq]
    exact projMap_block_eq_zero P.toLocalChartFamily P.zero st i _ (key _ hq).2
  · intro w hw
    fin_cases st
    · have hu0 : u ∈ gafCloud P.toLocalChartFamily P.zero 0 := hu
      change w ∈ C.toChain.plane 0 u at hw
      rw [C.plane_eq.1] at hw
      obtain ⟨hb, -, hpu⟩ := C.planes₀.pre_spec ⟨u, hu0⟩
      have hle := hcore _ hpu (.inl (C.planes₀.ref ⟨u, hu0⟩)) hb
      have hker := C.planes₀.small_block_plane hu0 i (by
        change _ ≤ 1 / 2 * ρ (C.planes₀.ref ⟨u, hu0⟩).1 at hle
        linarith only [hle])
      have hzero := hker hw
      change blockProjCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero i) w = 0 at hzero
      rw [blockProjCLM_apply] at hzero
      exact hzero
    · have hu0 : u ∈ gafCloud P.toLocalChartFamily P.zero 1 := hu
      change w ∈ C.toChain.plane 1 u at hw
      rw [C.plane_eq.2.1] at hw
      obtain ⟨hb, -, -, hpu⟩ := C.planes₁.pre_spec ⟨u, hu0⟩
      have hle := hcore _ hpu (.inr (.inr (C.planes₁.ref ⟨u, hu0⟩))) hb
      have hker := C.planes₁.small_block_plane hΔ0 hΛ hLΛ hu0 i (by
        change _ ≤ 1 / 2 * ρ (C.planes₁.ref ⟨u, hu0⟩).1 at hle
        have hra := hρ (C.planes₁.ref ⟨u, hu0⟩).1
        linarith only [hle, hra])
      have hzero := hker hw
      change blockProjCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero i) w = 0 at hzero
      rw [blockProjCLM_apply] at hzero
      exact hzero
    · have hu0 : u ∈ gafCloud P.toLocalChartFamily P.zero 2 := hu
      change w ∈ C.toChain.plane 2 u at hw
      rw [C.plane_eq.2.2] at hw
      obtain ⟨hb, -, hpu⟩ := C.planes₂.pre_spec ⟨u, hu0⟩
      have hle := hcore _ hpu (.inr (.inl (C.planes₂.ref ⟨u, hu0⟩))) (by
        change _ ∈ ball (C.planes₂.ref ⟨u, hu0⟩).1 (1000000 * Δ * ρ (C.planes₂.ref ⟨u, hu0⟩).1)
        convert hb using 2
        norm_num)
      have hker := C.planes₂.small_block_plane hΔ0 hΛ hLΛ hu0 i (by
        change _ ≤ 1 / 2 * ρ (C.planes₂.ref ⟨u, hu0⟩).1 at hle
        have hra := hρ (C.planes₂.ref ⟨u, hu0⟩).1
        linarith only [hle, hra])
      have hzero := hker hw
      change blockProjCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero i) w = 0 at hzero
      rw [blockProjCLM_apply] at hzero
      exact hzero

end DifferentialGeometry.Geometry.Collapse

end MoveLocality

end
