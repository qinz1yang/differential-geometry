module

public import DifferentialGeometry.Geometry.Fibration.StagePlaneTypes
public import DifferentialGeometry.Geometry.Fibration.SlimPlaneField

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

local instance instMetricNC14_PLNs {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14_PLNs {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14_PLNs {X : Type} [MetricSpace X] [ChartedSpace E3 X]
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

theorem slim_normal_of_rank
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) {eg : ℝ} (i : P.toLocalChartFamily.slim.finite_centres.toFinset)
    (sgn c zsgn zc : X → ℝ)
    (hrk :
      ∀ p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1),
        |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤
          7 * (10 ^ 5 * Δ) →
        ∀ q, cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q =
          cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p →
        let Tx := fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero i sgn c zsgn zc)
          ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p)
        let Pq := Tx.range.orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
          (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q)
        Function.Surjective Pq ∧
        (∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q v - (Pq v : BlockSpace _)‖ ≤
          eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
        (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
          1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
        ∀ v, ‖Pq v‖ ≤ 3 * sgpGraphBound * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) :
    ∀ p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1),
      |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤ 7 * (10 ^ 5 * Δ) →
      ∀ q, cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q =
        cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p →
      sgpNormalSpec P eg (LinearMap.range (fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero i
        sgn c zsgn zc) ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p) :
          ℝ →ₗ[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) i.1 q :=
  hrk

open Classical in
theorem slimStagePlanes_of_row
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz)
    (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 < σs) (hσ1 : σs < 1 / 100) {Γ sg eg : ℝ}
    (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg) (hsgΓ : sg < Γ / 200)
    (hsgC : sg < Γ ^ 3 / (100 * sgpGraphBound)) (heg : 0 < eg) (hegΓ : eg < Γ * sg / 100)
    (hrow :
    ∀ i : P.toLocalChartFamily.slim.finite_centres.toFinset, ∃ sgn c zsgn zc : X → ℝ,
      (∀ j, |sgn j| ≤ 1) ∧ (∀ k, |zsgn k| ≤ 1) ∧
      (∀ x ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1),
        |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord x| ≤
          8 * 10 ^ 5 * Δ →
        ‖(ρ i.1)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero) x -
          sgpFullGraph P.toLocalChartFamily P.zero i sgn c zsgn zc
            ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord x)‖ < eg ∧
        ∀ w : TangentSpace 𝓘(ℝ, E3) x,
          ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
              (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) x w -
            fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero i sgn c zsgn zc)
              ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord x)
              (mvfderiv 𝓘(ℝ, E3) (P.slim.centre i.1
                ((Set.Finite.mem_toFinset _).mp i.2)).coord x w)‖ ≤
            eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner x w w)) ∧
      ∀ p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1),
        |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤
          7 * (10 ^ 5 * Δ) →
        ∀ q, cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q =
          cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p →
        let Tx := fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero i sgn c zsgn zc)
          ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p)
        let Pq := Tx.range.orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
          (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q)
        Function.Surjective Pq ∧
        (∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q v - (Pq v : BlockSpace _)‖ ≤
          eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
        (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
          1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
        ∀ v, ‖Pq v‖ ≤ 3 * sgpGraphBound * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) :
    Nonempty (SlimStagePlanes P Γ sg eg) := by
  have hm : ∀ a : P.toLocalChartFamily.slim.finite_centres.toFinset, a.1 ∈ P.slim.centres :=
    fun a => (Set.Finite.mem_toFinset _).mp a.2
  choose sgnf cf zsgnf zcf hspec using hrow
  have hs01 := fun a : P.toLocalChartFamily.slim.finite_centres.toFinset =>
    slim_comparison_list P.toLocalChartAtlasWithResidual hΛ hΔ hLΛ he hT hσs.le hσ1.le (hm a)
  have hs0 : ∀ (a : P.toLocalChartFamily.slim.finite_centres.toFinset) k (hk : k ∈ P.zero.centres),
      sgpZeroMeets P.zero (Δ := Δ) (ρ := ρ) a.1 k hk → 1 ≤ (P.zero.zero k hk).radius / ρ a.1 :=
    fun a k hk hmt => (one_le_div_twenty hΔ hT).trans ((hs01 a).2.2.2.2.1 k hk hmt).1
  have hpt : ∀ x : gafCloud P.toLocalChartFamily P.zero 2,
      ∃ (p : X) (j : P.toLocalChartFamily.slim.finite_centres.toFinset),
        p ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| ≤ 7 * (10 ^ 5 * Δ) ∧
        cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) p =
          x.1 := by
    intro x
    obtain ⟨p, hp, hpx⟩ := x.2
    have hp' : p ∈ slimCloudSet P.toLocalChartFamily 7 := hp
    obtain ⟨j, hpj, hηj⟩ := hp'
    refine ⟨p, j, hpj, ?_, hpx⟩
    rw [← mul_assoc]
    exact hηj
  choose pre ref hpre using hpt
  have hrp : ∀ x : gafCloudEnlarged P.toLocalChartFamily P.zero 2, ∃ q : X,
      q ∈ gafStageEnlargement P.toLocalChartFamily P.zero 2 ∧
        cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) q =
          x.1 := fun x => x.2
  choose rpre hrpre using hrp
  let D : StagePlaneData X (BlockSpace
      (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ℝ
      P.toLocalChartFamily.slim.finite_centres.toFinset (gafCloud P.toLocalChartFamily P.zero 2)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 2) :=
    ⟨rpre, pre, ref,
      fun a => sgpFullGraph P.toLocalChartFamily P.zero a (sgnf a) (cf a) (zsgnf a) (zcf a),
      fun _ => ContinuousLinearMap.id ℝ _,
      fun a => (P.slim.centre a.1 ((Set.Finite.mem_toFinset _).mp a.2)).coord⟩
  have hDpl : ∀ x (hx : x ∈ gafCloud P.toLocalChartFamily P.zero 2),
      D.plane x = LinearMap.range (fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero
        (ref ⟨x, hx⟩) (sgnf (ref ⟨x, hx⟩)) (cf (ref ⟨x, hx⟩)) (zsgnf (ref ⟨x, hx⟩))
        (zcf (ref ⟨x, hx⟩)))
        ((P.slim.centre (ref ⟨x, hx⟩).1 ((Set.Finite.mem_toFinset _).mp (ref ⟨x, hx⟩).2)).coord
          (pre ⟨x, hx⟩)) : ℝ →ₗ[ℝ]
              BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
    fun x hx => D.plane_of_mem hx
  have hpoint := fun x (hx : x ∈ gafCloud P.toLocalChartFamily P.zero 2) =>
    point P.toLocalChartFamily P.zero hΔ hΛ hLΛ (ref ⟨x, hx⟩) (sgnf _) (cf _) (zsgnf _)
      (zcf _) (hspec (ref ⟨x, hx⟩)).1 (hspec (ref ⟨x, hx⟩)).2.1 (hs0 (ref ⟨x, hx⟩))
      (hs01 (ref ⟨x, hx⟩)).2.2.2.1 hΓ hΓ1 hsg hsgΓ hsgC heg hegΓ
      (fun y hy hyη => ((hspec (ref ⟨x, hx⟩)).2.2.1 y hy hyη).1) (hpre ⟨x, hx⟩).1
      (hpre ⟨x, hx⟩).2.1
  refine ⟨{ toStagePlaneData := D
            sgn := sgnf
            trans := cf
            zsgn := zsgnf
            ztrans := zcf
            model_eq := fun _ => rfl
            prune_eq := fun _ => rfl
            coord_eq := fun _ => rfl
            sgn_le := fun a => (hspec a).1
            zsgn_le := fun a => (hspec a).2.1
            model_bounds := fun a u => ?_
            model_mem_Q := fun a u => ?_
            model_tg := fun a => (hspec a).2.2.1
            rpre_spec := hrpre
            pre_spec := hpre
            dimension := fun x hx => ?_
            cloudy := fun sel hsel x hx => ?_
            normal := fun x hx q hq => ?_
            small_pp := fun x hx q hq a ha => ?_ }⟩
  · have h := full_model_bounds P.toLocalChartFamily P.zero hΔ hΛ hLΛ a (sgnf a) (cf a)
      (zsgnf a) (zcf a) (hspec a).1 (hspec a).2.1 (hs0 a) (hs01 a).2.2.2.1 u
    exact ⟨h.1, h.2.1⟩
  · exact sgpFullGraph_blockRestrict_eq P.toLocalChartFamily P.zero a _ _ _ _ u
  · rw [hDpl x hx]
    exact ⟨(hpoint x hx).1, range_fderiv_sgpFullGraph_le P.toLocalChartFamily P.zero _ _ _ _
      _ _⟩
  · have hpx : cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)
        (pre ⟨x, hx⟩) = x := (hpre ⟨x, hx⟩).2.2
    have h := (hpoint x hx).2 sel hsel
    rw [hpx] at h
    rw [hDpl x hx]
    exact h
  · have hpx : cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)
        (pre ⟨x, hx⟩) = x := (hpre ⟨x, hx⟩).2.2
    change sgpNormalSpec P eg (D.plane x) (D.ref ⟨x, hx⟩).1 q
    rw [hDpl x hx]
    exact slim_normal_of_rank P (ref ⟨x, hx⟩) (sgnf _) (cf _) (zsgnf _) (zcf _)
      (hspec (ref ⟨x, hx⟩)).2.2.2 (pre ⟨x, hx⟩) (hpre ⟨x, hx⟩).1 (hpre ⟨x, hx⟩).2.1 q
      (hq.trans hpx.symm)
  · have hpx := (hpre ⟨x, hx⟩).2.2
    rw [hDpl x hx]
    have hη : |(P.slim.centre (ref ⟨x, hx⟩).1
        ((Set.Finite.mem_toFinset _).mp (ref ⟨x, hx⟩).2)).coord (pre ⟨x, hx⟩)| ≤
        7 * 10 ^ 5 * Δ := by
      rw [mul_assoc]
      exact (hpre ⟨x, hx⟩).2.1
    exact slim_pp_point P.toLocalChartFamily P.zero hΔ hΛ hLΛ (ref ⟨x, hx⟩) (sgnf _) (cf _)
      (zsgnf _) (zcf _) (hpre ⟨x, hx⟩).1 hη q (hq.trans hpx.symm) a ha

theorem exists_slimStagePlanes {Δ β₂ Γ sg eg : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hΓ : 0 < Γ) (hΓ1 : Γ < 1) (hsg : 0 < sg) (hsgΓ : sg < Γ / 200)
    (hsgC : sg < Γ ^ 3 / (100 * sgpGraphBound)) (heg : 0 < eg) (heg1 : eg < 1 / 100)
    (hegΓ : eg < Γ * sg / 100) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T →
        0 < σs → σs < θ ^ 2 / 10 ^ 6 → vs < θ / 100 →
        0 < ζ → ζ < θ ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
        εr < θ / (100 * (1000000 * Δ)) →
        Nonempty (SlimStagePlanes P Γ sg eg) := by
  obtain ⟨θ, hθ, hθ1, Lc, η₀, hLc, hη₀, hrow⟩ := slim_rank hΔ hβ₂ hβ₂1 heg heg1
  have hθ2 : θ ^ 2 / 10 ^ 6 < 1 / 100 := by
    have : θ ^ 2 < 1 := by nlinarith
    rw [div_lt_iff₀ (by norm_num)]
    linarith
  refine ⟨θ, hθ, hθ1, Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hβ2 hβ1 hLmax hΛ hLΛ he hT hΛzT hσs hσθ hvθ hζ hζθ hζL hεr
  exact slimStagePlanes_of_row P hΔ hΛ hLΛ he hT hσs (hσθ.trans hθ2) hΓ hΓ1 hsg hsgΓ hsgC heg
    hegΓ (hrow X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
      P.toLocalChartAtlasWithSlimValueAndZeroShell hβ2 hβ1 hLmax hΛ hLΛ he hT hΛzT hσs hσθ hvθ hζ hζθ hζL hεr)

end C14

end DifferentialGeometry.Geometry.Collapse
