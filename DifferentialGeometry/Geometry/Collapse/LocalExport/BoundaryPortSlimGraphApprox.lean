import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimGraphModel
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimZeroComparison
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimQ3
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSupportRows
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortBlockBudgets
import DifferentialGeometry.Geometry.Fibration.ActualSlimGraphApprox

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Q3Map

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable (L : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

def sgpQ3Cutoff_BAUGP : CGPTag_BAUGP L Z → X → ℝ
  | .inr (.inl j) => cgpCutoff_BAUGP L Z (.inr (.inl j))
  | .inr (.inr (.inr (.inl k))) => cgpCutoff_BAUGP L Z (.inr (.inr (.inr (.inl k))))
  | _ => fun _ => 0

def sgpQ3Domain_BAUGP : CGPTag_BAUGP L Z → Set X
  | .inr (.inl j) => cgpDomain_BAUGP L Z (.inr (.inl j))
  | .inr (.inr (.inr (.inl k))) => cgpDomain_BAUGP L Z (.inr (.inr (.inr (.inl k))))
  | _ => ∅

theorem cgpProjMap_apply_of_not_mem_SGP4_BAUGP {t : Finset (CGPTag_BAUGP L Z)} {a : CGPTag_BAUGP L Z} (ha : a ∉ t)
    (p : X) : cgpProjMap_BPS L Z t p a = 0 := by
  simp only [cgpProjMap_BPS, blockRestrict_apply, ha, ite_false]

theorem cgpProjMap_Q3_eq_blockMap_SGP4_BAUGP :
    cgpProjMap_BPS L Z (cgpQ3Tags_BPS L Z) = blockMap (cgpRadius_BAUGP L Z) (sgpQ3Cutoff_BAUGP L Z) (cgpCoord_BAUGP L Z) := by
  funext p
  refine PiLp.ext fun t => ?_
  have hz : ∀ t, cgpInQ3_BPS L Z t = false → cgpProjMap_BPS L Z (cgpQ3Tags_BPS L Z) p t =
      blockMap (cgpRadius_BAUGP L Z) (sgpQ3Cutoff_BAUGP L Z) (cgpCoord_BAUGP L Z) p t := by
    intro t ht
    have hmem : t ∉ cgpQ3Tags_BPS L Z := by simp [cgpQ3Tags_BPS, ht]
    rw [cgpProjMap_apply_of_not_mem_SGP4_BAUGP L Z hmem, blockMap_apply]
    rcases t with j | j | j | k | bb <;> simp_all [cgpInQ3_BPS, sgpQ3Cutoff_BAUGP] <;> rfl
  have hq : ∀ t, cgpInQ3_BPS L Z t = true → cgpProjMap_BPS L Z (cgpQ3Tags_BPS L Z) p t =
      cgpGlobalMap_BAUGP L Z p t := by
    intro t ht
    exact cgpProjMap_apply_of_mem_BPS L Z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩) p
  rcases t with j | j | j | k | bb
  · exact hz _ rfl
  · rw [hq _ rfl]
    rfl
  · exact hz _ rfl
  · rw [hq _ rfl]
    rfl
  · exact hz _ rfl

theorem contMDiff_cgpProjMap_Q3_SGP4_BAUGP (hΔ : 0 < Δ) (he : e ≤ 1 / 8) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : CGPTag_BAUGP L Z => ℝ²)) ∞
      (cgpProjMap_BPS L Z (cgpQ3Tags_BPS L Z)) := by
  rw [cgpProjMap_Q3_eq_blockMap_SGP4_BAUGP]
  have hplane : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ²) ∞ planeAxis := planeAxis.contMDiff
  refine contMDiff_blockMap (U := sgpQ3Domain_BAUGP L Z) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (fun i => ?_) (fun i => ?_)
  · rcases i with j | j | j | i | bb
    · exact isOpen_empty
    · exact isOpen_ball
    · exact isOpen_empty
    · exact (Classical.choose_spec
        (Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial_spec.2.1).1
    · exact isOpen_empty
  · rcases i with j | j | j | i | bb
    · exact contMDiffOn_empty
    · have hj := (Set.Finite.mem_toFinset _).mp j.2
      exact hplane.comp_contMDiffOn (L.slim.centre j.1 hj).contMDiffOn_coord_BAUGA
    · exact contMDiffOn_empty
    · have hO := Classical.choose_spec
        (Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial_spec.2.1
      exact hplane.comp_contMDiffOn hO.2.2
    · exact contMDiffOn_empty
  · rcases i with j | j | j | i | bb
    · exact contMDiff_const
    · have hj := (Set.Finite.mem_toFinset _).mp j.2
      change ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (L.slim.cutoff_BCNT j.1)
      unfold SlimFamilyOn.cutoff_BCNT
      rw [dite_eq_left hj]
      exact (L.slim.centre j.1 hj).contMDiff_cutoff_BCNT
    · exact contMDiff_const
    · have hspec :=
        (Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial_spec.2.2.2.2.2.2.2.2.2.2.2
      exact hspec.choose_spec.2.2.1
    · exact contMDiff_const
  · rcases i with j | j | j | i | bb
    · exact contMDiff_const
    · exact contMDiff_const
    · exact contMDiff_const
    · exact contMDiff_const
    · cases bb
      · exact L.contMDiff_scale
      · exact L.contMDiff_scale
  · rcases i with j | j | j | i | bb
    · simp [sgpQ3Cutoff_BAUGP, tsupport]
    · have hj := (Set.Finite.mem_toFinset _).mp j.2
      obtain ⟨h1, h2, h3, -⟩ := fc18_slim_row_BAUGP L hΔ hj
      exact h1.trans (h2.trans h3)
    · simp [sgpQ3Cutoff_BAUGP, tsupport]
    · have hO := Classical.choose_spec
        (Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial_spec.2.1
      have hspec :=
        (Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial_spec.2.2.2.2.2.2.2.2.2.2.2
      have hts := hspec.choose_spec.2.2.2.2.2.1
      refine hts.trans (fun x hx => hO.2.1 ⟨?_, ?_⟩)
      · linarith [hx.1]
      · linarith [hx.2]
    · simp [sgpQ3Cutoff_BAUGP, tsupport]

theorem mvfderiv_cgpProjMap_Q3_apply_SGP4_BAUGP (hΔ : 0 < Δ) (he : e ≤ 1 / 8) (x : X)
    (w : TangentSpace 𝓘(ℝ, E3) x) (t : CGPTag_BAUGP L Z) :
    mvfderiv 𝓘(ℝ, E3) (cgpProjMap_BPS L Z (cgpQ3Tags_BPS L Z)) x w t =
      mvfderiv 𝓘(ℝ, E3)
        (fun y => blockMap (cgpRadius_BAUGP L Z) (sgpQ3Cutoff_BAUGP L Z) (cgpCoord_BAUGP L Z) y t) x w := by
  have hF := (contMDiff_cgpProjMap_Q3_SGP4_BAUGP L Z hΔ he x).mdifferentiableAt (by simp)
  rw [cgpProjMap_Q3_eq_blockMap_SGP4_BAUGP] at hF ⊢
  exact mvfderiv_blockMap_apply_apply hF w t

end Q3Map

section Tags

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable (Q : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

theorem q3_tag_eq_zero_SGP4_BAUGP (t : CGPTag_BAUGP Q Z) {x : X}
    (hx : x ∉ tsupport (sgpQ3Cutoff_BAUGP Q Z t)) (w : TangentSpace 𝓘(ℝ, E3) x) :
    blockMap (cgpRadius_BAUGP Q Z) (sgpQ3Cutoff_BAUGP Q Z)
        (cgpCoord_BAUGP Q Z) x t = 0 ∧
      mvfderiv 𝓘(ℝ, E3) (fun y => blockMap (cgpRadius_BAUGP Q Z)
        (sgpQ3Cutoff_BAUGP Q Z) (cgpCoord_BAUGP Q Z) y t) x w = 0 := by
  refine ⟨?_, mvfderiv_block_eq_zero_of_notMem_tsupport hx w⟩
  rw [blockMap_apply, image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_smul]
  rfl

theorem sgp04_slim_tag_SGP4_BAUGP (hΔ : 1 ≤ Δ) (i j : Q.slim.finite_centres.toFinset) {x : X}
    (hxj : x ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1)) (hs : 99 / 100 ≤ ρ j.1 / ρ i.1)
    {σ c a θ ν dη : ℝ} (hθ1 : θ ≤ 1) (w : TangentSpace 𝓘(ℝ, E3) x) (hν : 0 ≤ ν)
    (hval : |ρ j.1 / ρ i.1 * (Q.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord_BCG2 x -
      (σ * a + c)| ≤ θ)
    (hder : |ρ j.1 / ρ i.1 * mvfderiv 𝓘(ℝ, E3)
      (Q.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord_BCG2 x w - σ * dη| ≤ θ * ν)
    (hdv : |σ * dη| ≤ 2 * ν) :
    ‖(ρ i.1)⁻¹ • blockMap (cgpRadius_BAUGP Q Z) (sgpQ3Cutoff_BAUGP Q Z)
        (cgpCoord_BAUGP Q Z) x (.inr (.inl j)) -
      sgpBlockEmbed (sgpModelBlock (10 ^ 5 * Δ) (ρ j.1 / ρ i.1) (σ * a + c))‖ ≤
        4 * sgpBlockBound * θ ∧
    ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => blockMap (cgpRadius_BAUGP Q Z)
        (sgpQ3Cutoff_BAUGP Q Z) (cgpCoord_BAUGP Q Z) y (.inr (.inl j)))
        x w -
      sgpBlockEmbed (fderiv ℝ (sgpModelBlock (10 ^ 5 * Δ) (ρ j.1 / ρ i.1)) (σ * a + c)
        (σ * dη))‖ ≤ 4 * sgpBlockBound * θ * ν := by
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hri := hρ i.1
  have hrj := hρ j.1
  have hℓ : (1 : ℝ) ≤ 10 ^ 5 * Δ := by nlinarith
  have hP := le_max_left sgpProfileBound zeroProfileBound
  have hB : 50 * (sgpProfileBound + 1) ≤ sgpBlockBound := by unfold sgpBlockBound; linarith
  have hB0 : 0 ≤ sgpBlockBound := by linarith [one_le_sgpBlockBound]
  have hηd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (Q.slim.centre j.1 hj).coord_BCG2 x :=
    ((Q.slim.centre j.1 hj).contMDiffOn_coord_BAUGA.contMDiffAt
      (isOpen_ball.mem_nhds hxj)).mdifferentiableAt (by simp)
  have hU : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (fun y => ρ j.1 / ρ i.1 * (Q.slim.centre j.1 hj).coord_BCG2 y) x :=
    hηd.const_smul (ρ j.1 / ρ i.1)
  have heq : (fun y => blockMap (cgpRadius_BAUGP Q Z)
      (sgpQ3Cutoff_BAUGP Q Z) (cgpCoord_BAUGP Q Z) y (.inr (.inl j)))
        =ᶠ[𝓝 x]
      fun y => ρ i.1 • sgpBlockEmbed (sgpModelBlock (10 ^ 5 * Δ) (ρ j.1 / ρ i.1)
        (ρ j.1 / ρ i.1 * (Q.slim.centre j.1 hj).coord_BCG2 y)) := by
    filter_upwards [slim_cutoff_eventuallyEq_KA2_BAUGP Q hj hxj] with y hy
    change WithLp.toLp 2 ((ρ j.1 * Q.slim.cutoff_BCNT j.1 y) •
      planeAxis ((Q.slim.centre j.1 hj).coord_BCG2 y), ρ j.1 * Q.slim.cutoff_BCNT j.1 y) = _
    exact slim_block_eq_SGP4 hri hrj hy
  have hder' : |mvfderiv 𝓘(ℝ, E3) (fun y => ρ j.1 / ρ i.1 * (Q.slim.centre j.1 hj).coord_BCG2 y) x w -
      σ * dη| ≤ θ * ν := by
    rw [mvfderiv_const_mul_SGP4 hηd]
    exact hder
  exact block_c1_sub_le_SGP4 sgpBlockEmbed ((contDiff_sgpModelBlock _ _).of_le (by simp)) hB0
    (fun y => ((sgpModelBlock_derivative_bounds hℓ hs y).1).trans hB)
    (fun y => ((sgpModelBlock_derivative_bounds hℓ hs y).2).trans hB) hθ1 hri.ne' heq hU w hν
    hval hder' hdv

theorem sgp04_zero_tag_SGP4_BAUGP (i : Q.slim.finite_centres.toFinset) (k : Z.finite_centres.toFinset)
    {x : X} (hs0 : 1 ≤ (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i.1)
    (hrad : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x)
    {σ c a θ ν dη : ℝ} (hθ1 : θ ≤ 1) (w : TangentSpace 𝓘(ℝ, E3) x) (hν : 0 ≤ ν)
    (hval : |(Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i.1 *
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x - (σ * a + c)| ≤ θ)
    (hder : |(Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i.1 *
      mvfderiv 𝓘(ℝ, E3) (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x w -
        σ * dη| ≤ θ * ν)
    (hdv : |σ * dη| ≤ 2 * ν) :
    ‖(ρ i.1)⁻¹ • blockMap (cgpRadius_BAUGP Q Z) (sgpQ3Cutoff_BAUGP Q Z)
        (cgpCoord_BAUGP Q Z) x (.inr (.inr (.inr (.inl k)))) -
      sgpBlockEmbed (zeroModelBlock ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius /
        ρ i.1) (σ * a + c))‖ ≤ 4 * sgpBlockBound * θ ∧
    ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => blockMap (cgpRadius_BAUGP Q Z)
        (sgpQ3Cutoff_BAUGP Q Z) (cgpCoord_BAUGP Q Z) y
        (.inr (.inr (.inr (.inl k))))) x w -
      sgpBlockEmbed (fderiv ℝ (zeroModelBlock ((Z.zero k.1
        ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i.1)) (σ * a + c) (σ * dη))‖ ≤
        4 * sgpBlockBound * θ * ν := by
  set Zk := Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2) with hZk
  have hri := hρ i.1
  have hR := Zk.radius_pos
  have hP := le_max_right sgpProfileBound zeroProfileBound
  have hB : 50 * (zeroProfileBound + 1) ≤ sgpBlockBound := by unfold sgpBlockBound; linarith
  have hB0 : 0 ≤ sgpBlockBound := by linarith [one_le_sgpBlockBound]
  have hU : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => Zk.radius / ρ i.1 * Zk.radial y) x :=
    hrad.const_smul (Zk.radius / ρ i.1)
  have heq : (fun y => blockMap (cgpRadius_BAUGP Q Z)
      (sgpQ3Cutoff_BAUGP Q Z) (cgpCoord_BAUGP Q Z) y
        (.inr (.inr (.inr (.inl k))))) =ᶠ[𝓝 x]
      fun y => ρ i.1 • sgpBlockEmbed (zeroModelBlock (Zk.radius / ρ i.1)
        (Zk.radius / ρ i.1 * Zk.radial y)) := by
    refine Filter.Eventually.of_forall fun y => ?_
    change WithLp.toLp 2 ((Zk.radius * Calculus.annularCutoff Calculus.cutoffProfile
      (Zk.radial y)) • planeAxis (Zk.radial y), Zk.radius *
        Calculus.annularCutoff Calculus.cutoffProfile (Zk.radial y)) = _
    exact zero_block_eq_SGP4 hri hR
  have hder' : |mvfderiv 𝓘(ℝ, E3) (fun y => Zk.radius / ρ i.1 * Zk.radial y) x w - σ * dη| ≤
      θ * ν := by
    rw [mvfderiv_const_mul_SGP4 hrad]
    exact hder
  exact block_c1_sub_le_SGP4 sgpBlockEmbed ((contDiff_zeroModelBlock _).of_le (by simp)) hB0
    (fun y => ((zeroModelBlock_derivative_bounds hs0 y).1).trans hB)
    (fun y => ((zeroModelBlock_derivative_bounds hs0 y).2).trans hB) hθ1 hri.ne' heq hU w hν
    hval hder' hdv

end Tags

section TagBounds

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

open Classical in
def sgpTagWeight_BAUGP (L : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)
    (i : L.slim.finite_centres.toFinset) : CGPTag_BAUGP L Z → ℝ
  | .inr (.inl j) => if j = i ∨ j.1 ∈ sgpSlimList_BAUGP L.slim i.1 then 1 else 0
  | .inr (.inr (.inr (.inl k))) =>
      if sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k.1 ((Set.Finite.mem_toFinset _).mp k.2) then 1
      else 0
  | _ => 0

theorem sgpTagWeight_nonneg_BAUGP
    (L : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)
    (i : L.slim.finite_centres.toFinset) (t : CGPTag_BAUGP L Z) : 0 ≤ sgpTagWeight_BAUGP L Z i t := by
  rcases t with j | j | j | k | bb <;> simp only [sgpTagWeight_BAUGP] <;> (try split_ifs) <;> norm_num

theorem norm_le_of_tagWeight_SGP4_BAUGP
    (L : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)
    (i : L.slim.finite_centres.toFinset) (A : BlockSpace (fun _ : CGPTag_BAUGP L Z => ℝ²)) {κ Nc : ℝ}
    (hA : ∀ t, ‖A t‖ ≤ κ * sgpTagWeight_BAUGP L Z i t)
    (huniq : ∀ k₁ (hk₁ : k₁ ∈ Z.centres) k₂ (hk₂ : k₂ ∈ Z.centres),
      sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k₁ hk₁ → sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k₂ hk₂ →
      k₁ = k₂)
    (hN : ((sgpSlimList_BAUGP L.slim i.1).ncard : ℝ) ≤ Nc) :
    ‖A‖ ≤ Real.sqrt ((Nc + 2) * κ ^ 2) := by
  classical
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt ?_
  have hsq : ∀ t, ‖A t‖ ^ 2 ≤ κ ^ 2 * sgpTagWeight_BAUGP L Z i t := by
    intro t
    have h0 := norm_nonneg (A t)
    have hw := sgpTagWeight_nonneg_BAUGP L Z i t
    have hw1 : sgpTagWeight_BAUGP L Z i t ≤ 1 := by
      rcases t with j | j | j | k | bb <;> simp only [sgpTagWeight_BAUGP] <;> (try split_ifs) <;> norm_num
    have hw2 : sgpTagWeight_BAUGP L Z i t ^ 2 = sgpTagWeight_BAUGP L Z i t := by
      rcases t with j | j | j | k | bb <;> simp only [sgpTagWeight_BAUGP] <;> (try split_ifs) <;> norm_num
    calc ‖A t‖ ^ 2 ≤ (κ * sgpTagWeight_BAUGP L Z i t) ^ 2 := pow_le_pow_left₀ h0 (hA t) 2
      _ = κ ^ 2 * sgpTagWeight_BAUGP L Z i t := by rw [mul_pow, hw2]
  refine sum_cgpTag_le_SGP3_BAUGP L Z i (fun t => ‖A t‖ ^ 2) (by positivity) (fun j => ?_)
    (fun j => ?_) (fun j => ?_) ?_ (fun bb => ?_) hN
  · simpa [sgpTagWeight_BAUGP] using hsq (.inl j)
  · have h := hsq (.inr (.inl j))
    simp only [sgpTagWeight_BAUGP] at h
    split_ifs at h ⊢ <;> simpa using h
  · simpa [sgpTagWeight_BAUGP] using hsq (.inr (.inr (.inl j)))
  · refine sum_zeroTag_le_SGP3_BAUGP Z i.1 _ (by positivity) (fun k => ?_)
      (fun k₁ k₂ h₁ h₂ => Subtype.ext (huniq _ _ _ _ h₁ h₂))
    have h := hsq (.inr (.inr (.inr (.inl k))))
    simp only [sgpTagWeight_BAUGP] at h
    split_ifs at h ⊢ <;> simpa using h
  · simpa [sgpTagWeight_BAUGP] using hsq (.inr (.inr (.inr (.inr bb))))

end TagBounds

private theorem own_tag_plateau_bounds_SGP4_BAUGP {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : WithLp 2 (ℝ × ℝ) →ₗᵢ[ℝ] F) {ℓ a d r M1 M2 : ℝ} {v dv : F}
    (hℓ : 0 < ℓ) (ha : |a| ≤ 8 * ℓ)
    (hv : ‖r⁻¹ • v - ι (sgpModelBlock ℓ 1 a)‖ ≤ 0)
    (hdv : ‖r⁻¹ • dv - ι (fderiv ℝ (sgpModelBlock ℓ 1) a d)‖ ≤ 0)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) :
    ‖r⁻¹ • v - ι (WithLp.toLp 2 (a, (1 : ℝ)))‖ ≤ M1 ∧
      ‖r⁻¹ • dv - fderiv ℝ (fun y : ℝ => ι (WithLp.toLp 2 (y, (1 : ℝ)))) a d‖ ≤ M2 := by
  have hW : sgpModelBlock ℓ 1 a = WithLp.toLp 2 (a, (1 : ℝ)) := by
    have hp := sgpProfile_eq_one hℓ ha
    unfold sgpProfile at hp
    simp only [sgpModelBlock_apply, one_mul, hp]
  have hG : DifferentiableAt ℝ
      (fun y : ℝ => (WithLp.toLp 2 (y, (1 : ℝ)) : WithLp 2 (ℝ × ℝ))) a :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.differentiableAt).comp a
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hd := fderiv_isometry_comp_apply_SGP4 ι hG d
  rw [fderiv_ownScalar_apply_SGP4, ← fderiv_sgpModelBlock_one_apply_SGP3 hℓ ha d] at hd
  rw [hW] at hv
  rw [hd]
  exact ⟨hv.trans hM1, hdv.trans hM2⟩

private theorem own_tag_block_plateau_bounds_SGP4_BAUGP
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : WithLp 2 (ℝ × ℝ) →ₗᵢ[ℝ] F) {Bk : M → F} {U : M → ℝ} {x : M}
    {r ℓ M1 M2 : ℝ} (hr : r ≠ 0) (hℓ : 0 < ℓ) (ha : |U x| ≤ 8 * ℓ)
    (heq : Bk =ᶠ[𝓝 x] fun y => r • ι (sgpModelBlock ℓ 1 (U y)))
    (hU : MDifferentiableAt I 𝓘(ℝ, ℝ) U x) (w : TangentSpace I x)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) :
    ‖r⁻¹ • Bk x - ι (WithLp.toLp 2 (U x, (1 : ℝ)))‖ ≤ M1 ∧
      ‖r⁻¹ • mvfderiv I Bk x w -
        fderiv ℝ (fun y : ℝ => ι (WithLp.toLp 2 (y, (1 : ℝ)))) (U x)
          (mvfderiv I U x w)‖ ≤ M2 := by
  have hWd : Differentiable ℝ (sgpModelBlock ℓ 1) :=
    (contDiff_sgpModelBlock _ _).differentiable (by simp)
  have hBx : Bk x = r • ι (sgpModelBlock ℓ 1 (U x)) := heq.eq_of_nhds
  have hDx : mvfderiv I Bk x w =
      r • ι (fderiv ℝ (sgpModelBlock ℓ 1) (U x) (mvfderiv I U x w)) := by
    have hG : DifferentiableAt ℝ (fun u => r • ι (sgpModelBlock ℓ 1 u)) (U x) :=
      ((r • ι.toContinuousLinearMap).differentiableAt).comp (U x) (hWd (U x))
    have hm := (hG.hasFDerivAt.hasMFDerivAt.comp x hU.hasMFDerivAt).congr_of_eventuallyEq heq
    rw [mvfderiv_apply_LC, hm.mfderiv]
    change fderiv ℝ (fun u => r • ι (sgpModelBlock ℓ 1 u)) (U x) (mvfderiv I U x w) = _
    exact fderiv_clm_comp_apply_SGP4 (r • ι.toContinuousLinearMap) (hWd (U x))
      (mvfderiv I U x w)
  have hrr : ∀ v : F, r⁻¹ • r • v = v := fun v => by
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
  refine own_tag_plateau_bounds_SGP4_BAUGP ι hℓ ha ?_ ?_ hM1 hM2
  · simp only [hBx, hrr, sub_self, norm_zero, le_refl]
  · simp only [hDx, hrr, sub_self, norm_zero, le_refl]

section AllTags

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable (Q : LocalPacketsOnB X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

theorem sgp04_tag_bounds_SGP4_BAUGP (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (i : Q.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ) (hsgn : ∀ j, |sgn j| ≤ 1)
    (hzsgn : ∀ k, |zsgn k| ≤ 1) {x : X}
    (hxD : x ∈ ball i.1 (95 / 100 * (1000000 * Δ) * ρ i.1))
    (hxL : x ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1))
    (hη : |(Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x| ≤ 8 * 10 ^ 5 * Δ)
    {θ ν : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (w : TangentSpace 𝓘(ℝ, E3) x) (hν : 0 ≤ ν)
    (hdη : |mvfderiv 𝓘(ℝ, E3) (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x
      w| ≤ 2 * ν)
    (hslim : ∀ j (hj : j ∈ sgpSlimList_BAUGP Q.slim i.1), x ∈ ball j (10 ^ 6 * Δ * ρ j) →
      |ρ j / ρ i.1 * (Q.slim.centre j hj.1).coord_BCG2 x -
        (sgn j * (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x + c j)| ≤ θ ∧
      |ρ j / ρ i.1 * mvfderiv 𝓘(ℝ, E3) (Q.slim.centre j hj.1).coord_BCG2 x w -
        sgn j * mvfderiv 𝓘(ℝ, E3)
          (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x w| ≤ θ * ν)
    (hsupp : ∀ j ∈ sgpSlimList_BAUGP Q.slim i.1,
      slimCutoffProfile_LC87 ((sgn j * (Q.slim.centre i.1
        ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x + c j) / (ρ j / ρ i.1 * (10 ^ 5 * Δ))) ≠ 0 →
      x ∈ ball j (10 ^ 6 * Δ * ρ j))
    (hzero : ∀ k (hk : k ∈ Z.centres), sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k hk →
      1 ≤ (Z.zero k hk).radius / ρ i.1 ∧
      MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (Z.zero k hk).radial x ∧
      |(Z.zero k hk).radius / ρ i.1 * (Z.zero k hk).radial x -
        (zsgn k * (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x + zc k)| ≤ θ ∧
      |(Z.zero k hk).radius / ρ i.1 * mvfderiv 𝓘(ℝ, E3) (Z.zero k hk).radial x w -
        zsgn k * mvfderiv 𝓘(ℝ, E3)
          (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x w| ≤ θ * ν)
    (t : CGPTag_BAUGP Q Z) :
    ‖(ρ i.1)⁻¹ • blockMap (cgpRadius_BAUGP Q Z) (sgpQ3Cutoff_BAUGP Q Z)
        (cgpCoord_BAUGP Q Z) x t -
      sgpFullTag_BAUGP Q Z i sgn c zsgn zc t
        ((Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x)‖ ≤
        4 * sgpBlockBound * θ * sgpTagWeight_BAUGP Q Z i t ∧
    ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => blockMap (cgpRadius_BAUGP Q Z)
        (sgpQ3Cutoff_BAUGP Q Z) (cgpCoord_BAUGP Q Z) y t) x w -
      fderiv ℝ (sgpFullTag_BAUGP Q Z i sgn c zsgn zc t)
        ((Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x)
        (mvfderiv 𝓘(ℝ, E3) (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x w)‖ ≤
        4 * sgpBlockBound * θ * ν * sgpTagWeight_BAUGP Q Z i t := by
  classical
  have hΔ0 : 0 < Δ := lt_of_lt_of_le one_pos hΔ
  have hri := hρ i.1
  have hB := one_le_sgpBlockBound
  have hκ : 0 ≤ 4 * sgpBlockBound * θ :=
    mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hB)) hθ0
  have hκν : 0 ≤ 4 * sgpBlockBound * θ * ν := mul_nonneg hκ hν
  have hℓ : (0 : ℝ) < 10 ^ 5 * Δ := mul_pos (by norm_num) hΔ0
  set Fq := blockMap (cgpRadius_BAUGP Q Z) (sgpQ3Cutoff_BAUGP Q Z)
    (cgpCoord_BAUGP Q Z) with hFq
  have hdv : ∀ σ : ℝ, |σ| ≤ 1 → |σ * mvfderiv 𝓘(ℝ, E3)
      (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x w| ≤ 2 * ν := by
    intro σ hσ
    rw [abs_mul]
    calc |σ| * |mvfderiv 𝓘(ℝ, E3) (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2
          x w| ≤ 1 * (2 * ν) := mul_le_mul hσ hdη (abs_nonneg _) zero_le_one
      _ = 2 * ν := one_mul _
  have hnull : ∀ t, x ∉ tsupport (sgpQ3Cutoff_BAUGP Q Z t) →
      sgpFullTag_BAUGP Q Z i sgn c zsgn zc t = (fun _ => 0) →
      ‖(ρ i.1)⁻¹ • Fq x t - sgpFullTag_BAUGP Q Z i sgn c zsgn zc t
        ((Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x)‖ ≤
        4 * sgpBlockBound * θ * sgpTagWeight_BAUGP Q Z i t ∧
      ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => Fq y t) x w -
        fderiv ℝ (sgpFullTag_BAUGP Q Z i sgn c zsgn zc t)
          ((Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x)
          (mvfderiv 𝓘(ℝ, E3) (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x
            w)‖ ≤ 4 * sgpBlockBound * θ * ν * sgpTagWeight_BAUGP Q Z i t := by
    intro t hx hm
    obtain ⟨h1, h2⟩ := q3_tag_eq_zero_SGP4_BAUGP Q Z t hx w
    rw [hm]
    exact tag_errors_zero_SGP4 h1 h2 rfl (fderiv_const_apply_SGP4 _ _ _)
      (mul_nonneg hκ (sgpTagWeight_nonneg_BAUGP _ _ _ _))
      (mul_nonneg hκν (sgpTagWeight_nonneg_BAUGP _ _ _ _))
  have hempty : ∀ t, sgpQ3Cutoff_BAUGP Q Z t = (fun _ => 0) →
      x ∉ tsupport (sgpQ3Cutoff_BAUGP Q Z t) := by
    intro t hz
    rw [hz]
    simp [tsupport]
  have hown :
    ‖(ρ i.1)⁻¹ • blockMap (cgpRadius_BAUGP Q Z) (sgpQ3Cutoff_BAUGP Q Z)
        (cgpCoord_BAUGP Q Z) x (.inr (.inl i)) -
      sgpFullTag_BAUGP Q Z i sgn c zsgn zc (.inr (.inl i))
        ((Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x)‖ ≤
        4 * sgpBlockBound * θ * sgpTagWeight_BAUGP Q Z i (.inr (.inl i)) ∧
    ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => blockMap (cgpRadius_BAUGP Q Z)
        (sgpQ3Cutoff_BAUGP Q Z) (cgpCoord_BAUGP Q Z) y (.inr (.inl i))) x w -
      fderiv ℝ (sgpFullTag_BAUGP Q Z i sgn c zsgn zc (.inr (.inl i)))
        ((Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x)
        (mvfderiv 𝓘(ℝ, E3) (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x w)‖ ≤
        4 * sgpBlockBound * θ * ν * sgpTagWeight_BAUGP Q Z i (.inr (.inl i)) := by
    have hfull : sgpFullTag_BAUGP Q Z i sgn c zsgn zc (.inr (.inl i)) =
        sgpSlimModelBlock_BAUGP Q i sgn c i := rfl
    rw [hfull]
    have hw : sgpTagWeight_BAUGP Q Z i (.inr (.inl i)) = 1 := by
      change (if i = i ∨ i.1 ∈ sgpSlimList_BAUGP Q.slim i.1 then (1 : ℝ) else 0) = 1
      exact ite_eq_left (Or.inl rfl)
    rw [hw, mul_one, mul_one]
    have hi := (Set.Finite.mem_toFinset _).mp i.2
    have hηd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (Q.slim.centre i.1 hi).coord_BCG2 x :=
      ((Q.slim.centre i.1 hi).contMDiffOn_coord_BAUGA.contMDiffAt
        (isOpen_ball.mem_nhds hxL)).mdifferentiableAt (by simp)
    have heq : (fun y => blockMap (cgpRadius_BAUGP Q Z)
        (sgpQ3Cutoff_BAUGP Q Z) (cgpCoord_BAUGP Q Z) y (.inr (.inl i))) =ᶠ[𝓝 x]
        fun y => ρ i.1 • sgpBlockEmbed (sgpModelBlock (10 ^ 5 * Δ) 1
          ((Q.slim.centre i.1 hi).coord_BCG2 y)) := by
      filter_upwards [slim_cutoff_eventuallyEq_KA2_BAUGP Q hi hxL] with y hy
      change WithLp.toLp 2 ((ρ i.1 * Q.slim.cutoff_BCNT i.1 y) •
        planeAxis ((Q.slim.centre i.1 hi).coord_BCG2 y), ρ i.1 * Q.slim.cutoff_BCNT i.1 y) = _
      simpa only [div_self hri.ne', one_mul] using (slim_block_eq_SGP4 hri hri hy)
    have hmodel : sgpSlimModelBlock_BAUGP Q i sgn c i =
        fun y => sgpBlockEmbed (WithLp.toLp 2 (y, (1 : ℝ))) := by
      funext y
      unfold sgpSlimModelBlock_BAUGP
      rw [ite_eq_left rfl]
      rfl
    rw [hmodel]
    exact own_tag_block_plateau_bounds_SGP4_BAUGP sgpBlockEmbed hri.ne' hℓ
      (by simpa only [mul_assoc] using hη) heq hηd w hκ hκν
  rcases t with j | j | j | k | bb
  · exact hnull _ (hempty _ rfl) rfl
  ·
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    have hfull : sgpFullTag_BAUGP Q Z i sgn c zsgn zc (.inr (.inl j)) =
        sgpSlimModelBlock_BAUGP Q i sgn c j := rfl
    by_cases hji : j = i
    ·
      simpa only [hji] using hown
    rw [hfull]
    by_cases hjl : j.1 ∈ sgpSlimList_BAUGP Q.slim i.1
    · have hw : sgpTagWeight_BAUGP Q Z i (.inr (.inl j)) = 1 := by
        change (if j = i ∨ j.1 ∈ sgpSlimList_BAUGP Q.slim i.1 then (1 : ℝ) else 0) = 1
        exact ite_eq_left (Or.inr hjl)
      rw [hw, mul_one, mul_one]
      have hs := (sgpSlimList_bounds_BAUGP Q hΔ0 hΛ hLΛ hjl).2.1
      have hWd : Differentiable ℝ (sgpModelBlock (10 ^ 5 * Δ) (ρ j.1 / ρ i.1)) :=
        (contDiff_sgpModelBlock _ _).differentiable (by simp)
      have hmodel : sgpSlimModelBlock_BAUGP Q i sgn c j = fun y =>
          sgpBlockEmbed (sgpModelBlock (10 ^ 5 * Δ) (ρ j.1 / ρ i.1) (sgn j.1 * y + c j.1)) := by
        funext y
        simp only [sgpSlimModelBlock_BAUGP, ite_eq_right hji, ite_eq_left hjl]
      have hd := fderiv_isometry_comp_apply_SGP4 sgpBlockEmbed
        (G := fun y => sgpModelBlock (10 ^ 5 * Δ) (ρ j.1 / ρ i.1) (sgn j.1 * y + c j.1))
        (a := (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x)
        ((hWd _).comp _ (((differentiableAt_id.const_mul _).add_const _)))
        (mvfderiv 𝓘(ℝ, E3) (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x w)
      rw [fderiv_affine_comp_apply_SGP4 (hWd _)] at hd
      rw [hmodel, hd]
      by_cases hxj : x ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1)
      · obtain ⟨hv, hder⟩ := hslim j.1 hjl hxj
        exact sgp04_slim_tag_SGP4_BAUGP Q Z hΔ i j hxj hs.le hθ1 w hν hv hder (hdv _ (hsgn j.1))
      ·
        have hx : x ∉ tsupport (sgpQ3Cutoff_BAUGP Q Z (.inr (.inl j))) := by
          intro hx
          obtain ⟨h1, h2, h3, -⟩ := fc18_slim_row_BAUGP Q hΔ0 hj
          exact hxj (h3 (h2 (h1 hx)))
        have h0 : slimCutoffProfile_LC87 ((sgn j.1 * (Q.slim.centre i.1
            ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x + c j.1) /
              (ρ j.1 / ρ i.1 * (10 ^ 5 * Δ))) = 0 := by
          by_contra hne
          exact hxj (hsupp j.1 hjl hne)
        obtain ⟨h1, h2⟩ := q3_tag_eq_zero_SGP4_BAUGP Q Z _ hx w
        refine tag_errors_zero_SGP4 h1 h2 ?_ ?_ hκ hκν
        · beta_reduce
          rw [sgpModelBlock_eq_zero_SGP4 h0, map_zero]
        · rw [fderiv_sgpModelBlock_eq_zero_SGP3 h0, zero_apply, map_zero]
    ·
      have hx : x ∉ tsupport (sgpQ3Cutoff_BAUGP Q Z (.inr (.inl j))) := by
        intro hx
        exact hjl ⟨hj, x, hx, hxD⟩
      refine hnull _ hx ?_
      funext y
      simp only [sgpFullTag_BAUGP, sgpSlimModelBlock_BAUGP, ite_eq_right hji, ite_eq_right hjl]
  · exact hnull _ (hempty _ rfl) rfl
  ·
    have hk := (Set.Finite.mem_toFinset _).mp k.2
    have hfull : sgpFullTag_BAUGP Q Z i sgn c zsgn zc (.inr (.inr (.inr (.inl k)))) =
        sgpZeroModelBlock_BAUGP Q Z i zsgn zc k := rfl
    rw [hfull]
    by_cases hm : sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k.1 hk
    · have hw : sgpTagWeight_BAUGP Q Z i (.inr (.inr (.inr (.inl k)))) = 1 := by
        change (if sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k.1 hk then (1 : ℝ) else 0) = 1
        exact ite_eq_left hm
      rw [hw, mul_one, mul_one]
      obtain ⟨hs0, hrad, hv, hder⟩ := hzero k.1 hk hm
      have hWd : Differentiable ℝ (zeroModelBlock ((Z.zero k.1 hk).radius / ρ i.1)) :=
        (contDiff_zeroModelBlock _).differentiable (by simp)
      have hmodel : sgpZeroModelBlock_BAUGP Q Z i zsgn zc k = fun y =>
          sgpBlockEmbed (zeroModelBlock ((Z.zero k.1 hk).radius / ρ i.1)
            (zsgn k.1 * y + zc k.1)) := by
        funext y
        simp only [sgpZeroModelBlock_BAUGP, ite_eq_left hm]
      have hd := fderiv_isometry_comp_apply_SGP4 sgpBlockEmbed
        (G := fun y => zeroModelBlock ((Z.zero k.1 hk).radius / ρ i.1) (zsgn k.1 * y + zc k.1))
        (a := (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x)
        ((hWd _).comp _ (((differentiableAt_id.const_mul _).add_const _)))
        (mvfderiv 𝓘(ℝ, E3) (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x w)
      rw [fderiv_affine_comp_apply_SGP4 (hWd _)] at hd
      rw [hmodel, hd]
      exact sgp04_zero_tag_SGP4_BAUGP Q Z i k hs0 hrad hθ1 w hν hv hder (hdv _ (hzsgn k.1))
    · have hx :
          x ∉ tsupport (sgpQ3Cutoff_BAUGP Q Z (.inr (.inr (.inr (.inl k))))) := by
        intro hx
        exact hm ⟨x, hx, hxD⟩
      refine hnull _ hx ?_
      funext y
      simp only [sgpFullTag_BAUGP, sgpZeroModelBlock_BAUGP, ite_eq_right hm]
  · exact hnull _ (hempty _ rfl) rfl

theorem sgp04_approx_SGP4_BAUGP (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (he : e ≤ 1 / 8) (i : Q.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ)
    (hsgn : ∀ j, |sgn j| ≤ 1) (hzsgn : ∀ k, |zsgn k| ≤ 1) {x : X}
    (hxD : x ∈ ball i.1 (95 / 100 * (1000000 * Δ) * ρ i.1))
    (hxL : x ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1))
    (hη : |(Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x| ≤ 8 * 10 ^ 5 * Δ)
    {θ ν : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (w : TangentSpace 𝓘(ℝ, E3) x) (hν : 0 ≤ ν)
    (hdη : |mvfderiv 𝓘(ℝ, E3) (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x
      w| ≤ 2 * ν)
    (hslim : ∀ j (hj : j ∈ sgpSlimList_BAUGP Q.slim i.1), x ∈ ball j (10 ^ 6 * Δ * ρ j) →
      |ρ j / ρ i.1 * (Q.slim.centre j hj.1).coord_BCG2 x -
        (sgn j * (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x + c j)| ≤ θ ∧
      |ρ j / ρ i.1 * mvfderiv 𝓘(ℝ, E3) (Q.slim.centre j hj.1).coord_BCG2 x w -
        sgn j * mvfderiv 𝓘(ℝ, E3)
          (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x w| ≤ θ * ν)
    (hsupp : ∀ j ∈ sgpSlimList_BAUGP Q.slim i.1,
      slimCutoffProfile_LC87 ((sgn j * (Q.slim.centre i.1
        ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x + c j) / (ρ j / ρ i.1 * (10 ^ 5 * Δ))) ≠ 0 →
      x ∈ ball j (10 ^ 6 * Δ * ρ j))
    (hzero : ∀ k (hk : k ∈ Z.centres), sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k hk →
      1 ≤ (Z.zero k hk).radius / ρ i.1 ∧
      MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (Z.zero k hk).radial x ∧
      |(Z.zero k hk).radius / ρ i.1 * (Z.zero k hk).radial x -
        (zsgn k * (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x + zc k)| ≤ θ ∧
      |(Z.zero k hk).radius / ρ i.1 * mvfderiv 𝓘(ℝ, E3) (Z.zero k hk).radial x w -
        zsgn k * mvfderiv 𝓘(ℝ, E3)
          (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x w| ≤ θ * ν)
    (huniq : ∀ k₁ (hk₁ : k₁ ∈ Z.centres) k₂ (hk₂ : k₂ ∈ Z.centres),
      sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k₁ hk₁ → sgpZeroMeets_BAUGP Z (Δ := Δ) (ρ := ρ) i.1 k₂ hk₂ →
      k₁ = k₂) :
    ‖(ρ i.1)⁻¹ • cgpProjMap_BPS Q Z (cgpQ3Tags_BPS Q Z) x -
      sgpFullGraph_BAUGP Q Z i sgn c zsgn zc
        ((Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x)‖ ≤
      Real.sqrt ((((sgpSlimList_BAUGP Q.slim i.1).ncard : ℝ) + 2) * (4 * sgpBlockBound * θ) ^ 2) ∧
    ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
        (cgpProjMap_BPS Q Z (cgpQ3Tags_BPS Q Z)) x w -
      fderiv ℝ (sgpFullGraph_BAUGP Q Z i sgn c zsgn zc)
        ((Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x)
        (mvfderiv 𝓘(ℝ, E3) (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x
          w)‖ ≤
      Real.sqrt ((((sgpSlimList_BAUGP Q.slim i.1).ncard : ℝ) + 2) * (4 * sgpBlockBound * θ * ν) ^ 2) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le one_pos hΔ
  have htag := sgp04_tag_bounds_SGP4_BAUGP Q Z hΔ hΛ hLΛ i sgn c zsgn zc hsgn hzsgn hxD hxL hη hθ0 hθ1
    w hν hdη hslim hsupp hzero
  constructor
  · refine norm_le_of_tagWeight_SGP4_BAUGP Q Z i _ (fun t => ?_) huniq le_rfl
    rw [PiLp.sub_apply, PiLp.smul_apply, cgpProjMap_Q3_eq_blockMap_SGP4_BAUGP, sgpFullGraph_apply_BAUGP]
    exact (htag t).1
  · refine norm_le_of_tagWeight_SGP4_BAUGP Q Z i _ (fun t => ?_) huniq le_rfl
    have hcomp := mvfderiv_cgpProjMap_Q3_apply_SGP4_BAUGP Q Z hΔ0 he x w t
    have hfd := fderiv_orthogonalBlocks_apply_SGP4
      (sgpFullTag_BAUGP Q Z i sgn c zsgn zc)
      (a := (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x)
      (fun t => (contDiff_sgpFullTag_BAUGP Q Z i sgn c zsgn zc t).differentiable
        (by simp) _)
      (mvfderiv 𝓘(ℝ, E3) (Q.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x w) t
    rw [PiLp.sub_apply, PiLp.smul_apply, hcomp]
    change ‖(ρ i.1)⁻¹ • _ - fderiv ℝ (orthogonalBlocks (sgpFullTag_BAUGP Q Z i sgn c
      zsgn zc)) _ _ t‖ ≤ _
    rw [hfd]
    exact (htag t).2

end AllTags

section Row

local instance instMetricNRVZ_SGP4_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNRVZ_SGP4_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCRVZ_SGP4_BAUGP {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
    (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem sgp04_row_BAUGP {Δ β₂ eg : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1) (heg : 0 < eg)
    (heg1 : eg < 1 / 100) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompleteSpace X] [SigmaCompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (U₁ U₂ Ue₁ Ue₂ : Set X)
        (P : LocalPacketsOnBF X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂ Ue₁ Ue₂),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T →
        0 < σs → σs < θ ^ 2 / 10 ^ 6 → vs < θ / 100 →
        0 < ζ → ζ < θ ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
        εr < θ / (100 * (1000000 * Δ)) →
        ∀ i : P.toLocalPacketsOnB.slim.finite_centres.toFinset, ∃ sgn c zsgn zc : X → ℝ,
          (∀ j, |sgn j| ≤ 1) ∧ (∀ k, |zsgn k| ≤ 1) ∧
          ∀ x ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1),
            |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x| ≤
              8 * 10 ^ 5 * Δ →
            ‖(ρ i.1)⁻¹ • cgpProjMap_BPS P.toLocalPacketsOnB P.zero
                (cgpQ3Tags_BPS P.toLocalPacketsOnB P.zero) x -
              sgpFullGraph_BAUGP P.toLocalPacketsOnB P.zero i sgn c zsgn zc
                ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x)‖ < eg ∧
            ∀ w : TangentSpace 𝓘(ℝ, E3) x,
              ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap_BPS P.toLocalPacketsOnB P.zero
                  (cgpQ3Tags_BPS P.toLocalPacketsOnB P.zero)) x w -
                fderiv ℝ (sgpFullGraph_BAUGP P.toLocalPacketsOnB P.zero i sgn c zsgn zc)
                  ((P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x)
                  (mvfderiv 𝓘(ℝ, E3) (P.slim.centre i.1
                    ((Set.Finite.mem_toFinset _).mp i.2)).coord_BCG2 x w)‖ ≤
                eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner x w w) := by
  have hG := four_le_sgpGraphBound_SGP4
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = eg / (10 * sgpGraphBound) := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθdef]; positivity
  have hθ1 : θ < 1 := by
    rw [hθdef, div_lt_one (by positivity)]
    linarith only [heg1, hG]
  have hE : (0 : ℝ) < θ ^ 2 / (2 * 10 ^ 6) := by positivity
  have hEθ : θ ^ 2 / (2 * 10 ^ 6) < θ ^ 2 / 10 ^ 6 :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by norm_num)
  have hθ2 : θ ^ 2 / 10 ^ 6 < 1 / 100 := by
    have : θ ^ 2 < 1 := by nlinarith only [hθ, hθ1]
    rw [div_lt_iff₀ (by norm_num)]
    linarith only [this]
  have heg25 : 2 / 5 * eg < eg := by linarith only [heg]
  obtain ⟨Lc₁, η₁, hLc₁, hη₁, hrow₁⟩ := sgp03_row_BAUGP hΔ hβ₂ hβ₂1 hθ hθ1 hE hEθ
  obtain ⟨Lc₂, η₂, hLc₂, hη₂, hrow₂⟩ := sgp03_zero_row_BAUGP hΔ hβ₂ hβ₂1 hθ hθ1 hE hEθ
  refine ⟨θ, hθ, hθ1, max Lc₁ Lc₂, min η₁ η₂, lt_max_of_lt_left hLc₁, lt_min hη₁ hη₂, ?_⟩
  intro X _ _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂
    Ue₁ Ue₂ P
    hβ2 hβ1 hLmax hΛ hLΛ he hT hΛzT hσs hσθ hvθ hζ hζθ hζL hεr i
  classical
  have hi := (Set.Finite.mem_toFinset _).mp i.2
  have hΔ0 : 0 < Δ := lt_of_lt_of_le one_pos hΔ
  have hri := hρ i.1
  have hσ1 : σs ≤ 1 / 100 := (hσθ.trans hθ2).le
  have hσ2 : 1 + σs ≤ 2 := by linarith only [hσ1]
  have he8 : e ≤ 1 / 8 := he.le.trans (by norm_num)
  have hT20 : 1 ≤ T / 20 := one_le_div_twenty_SGP4 hΔ hT
  have hS := hrow₁ X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    U₁ U₂ Ue₁ Ue₂ P hβ2 (hβ1.trans (min_le_left _ _)) ((le_max_left _ _).trans hLmax)
    hΛ hLΛ hσs hσθ hvθ i.1 hi
  have hZ := hrow₂ X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz U₁ U₂
    Ue₁ Ue₂ P hβ2 (hβ1.trans (min_le_right _ _)) ((le_max_right _ _).trans hLmax) hΛ hLΛ he hT hΛzT hσs
    hσθ hvθ hζ hζθ hζL hεr i.1 hi
  obtain ⟨-, hN, -, huniq, hzero01, hcore⟩ := sgp01_row_BAUGP P hΛ hΔ hLΛ he hT
    hσs.le hσ1 hi
  obtain ⟨hT0, hℓ0, hsmall⟩ := sgp01_zero_smallness_ZERO hΔ hLΛ hT
  obtain ⟨sgn, hsgndef⟩ : ∃ sgn : X → ℝ, ∀ j, sgn j =
      if hj : j ∈ sgpSlimList_BAUGP P.slim i.1 then Classical.choose (hS j hj) else 0 :=
    ⟨_, fun j => rfl⟩
  obtain ⟨zsgn, hzsgndef⟩ : ∃ zsgn : X → ℝ, ∀ k, zsgn k =
      if hk : k ∈ P.zero.centres then
        (if hm : sgpZeroMeets_BAUGP P.zero (Δ := Δ) (ρ := ρ) i.1 k hk then Classical.choose (hZ k hk hm)
          else 0) else 0 :=
    ⟨_, fun k => rfl⟩
  obtain ⟨zc, hzcdef⟩ : ∃ zc : X → ℝ, ∀ k, zc k =
      if hk : k ∈ P.zero.centres then
        (P.zero.zero k hk).radius / ρ i.1 * (P.zero.zero k hk).radial i.1 else 0 :=
    ⟨_, fun k => rfl⟩
  have hsgn1 : ∀ j, |sgn j| ≤ 1 := by
    intro j
    rw [hsgndef]
    split_ifs with hj
    · rcases (Classical.choose_spec (hS j hj)).1 with h | h <;> rw [h] <;> norm_num
    · norm_num
  have hzsgn1 : ∀ k, |zsgn k| ≤ 1 := by
    intro k
    rw [hzsgndef]
    split_ifs with hk hm
    · rcases (Classical.choose_spec (hZ k hk hm)).1 with h | h <;> rw [h] <;> norm_num
    · norm_num
    · norm_num
  refine ⟨sgn, fun j => ρ j / ρ i.1 * sgpRaw_BAUGP P.slim j i.1, zsgn, zc, hsgn1, hzsgn1,
    fun x hxL hη => ?_⟩
  have h105 : (10 : ℝ) ^ 5 * Δ = 100000 * Δ := by norm_num
  have h106 : (10 : ℝ) ^ 6 * Δ = 1000000 * Δ := by norm_num
  have hL0 : 0 < 1000000 * Δ := by positivity
  have hxD : x ∈ ball i.1 (95 / 100 * (1000000 * Δ) * ρ i.1) := by
    have h := hcore x hxL (by rw [← h105]; linarith only [hη])
    refine ball_subset_ball ?_ h
    rw [h106]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hL0.le) hri.le
  have hsq : ∀ w : TangentSpace 𝓘(ℝ, E3) x, Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner x w w) =
      (ρ i.1)⁻¹ * Real.sqrt (g.inner x w w) := by
    intro w
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hdη : ∀ w : TangentSpace 𝓘(ℝ, E3) x,
      |mvfderiv 𝓘(ℝ, E3) (P.slim.centre i.1 hi).coord_BCG2 x w| ≤
        2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner x w w) := by
    intro w
    have hb := (P.slim.centre i.1 hi).abs_mvfderiv_le_SGP2_BAUGP hσs.le hxL w
    rw [hsq]
    have hg0 := Real.sqrt_nonneg (g.inner x w w)
    have hk : 0 ≤ (ρ i.1)⁻¹ * Real.sqrt (g.inner x w w) := by positivity
    calc |mvfderiv 𝓘(ℝ, E3) (P.slim.centre i.1 hi).coord_BCG2 x w|
        ≤ (1 + σs) * (ρ i.1)⁻¹ * Real.sqrt (g.inner x w w) := hb
      _ = (1 + σs) * ((ρ i.1)⁻¹ * Real.sqrt (g.inner x w w)) := mul_assoc _ _ _
      _ ≤ 2 * ((ρ i.1)⁻¹ * Real.sqrt (g.inner x w w)) := mul_le_mul_of_nonneg_right hσ2 hk
  have hsupp : ∀ j ∈ sgpSlimList_BAUGP P.slim i.1,
      slimCutoffProfile_LC87 ((sgn j * (P.slim.centre i.1 hi).coord_BCG2 x +
        ρ j / ρ i.1 * sgpRaw_BAUGP P.slim j i.1) / (ρ j / ρ i.1 * (10 ^ 5 * Δ))) ≠ 0 →
      x ∈ ball j (10 ^ 6 * Δ * ρ j) := by
    intro j hj hf
    have hsj : sgn j = Classical.choose (hS j hj) := by rw [hsgndef, dite_eq_left hj]
    obtain ⟨-, -, -, hM, -⟩ := Classical.choose_spec (hS j hj)
    rw [hsj, h105] at hf
    have h := hM x hxD hf
    refine ball_subset_ball ?_ h
    rw [h106]
    have h1 : 91 / 100 * (1000000 * Δ) ≤ 1000000 * Δ := by
      linarith only [hL0.le]
    exact mul_le_mul_of_nonneg_right h1 (hρ j).le
  have hslim : ∀ w : TangentSpace 𝓘(ℝ, E3) x, ∀ j (hj : j ∈ sgpSlimList_BAUGP P.slim i.1),
      x ∈ ball j (10 ^ 6 * Δ * ρ j) →
      |ρ j / ρ i.1 * (P.slim.centre j hj.1).coord_BCG2 x -
        (sgn j * (P.slim.centre i.1 hi).coord_BCG2 x + ρ j / ρ i.1 * sgpRaw_BAUGP P.slim j i.1)| ≤ θ ∧
      |ρ j / ρ i.1 * mvfderiv 𝓘(ℝ, E3) (P.slim.centre j hj.1).coord_BCG2 x w -
        sgn j * mvfderiv 𝓘(ℝ, E3) (P.slim.centre i.1 hi).coord_BCG2 x w| ≤
          θ * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner x w w) := by
    intro w j hj hxj
    have hsj : sgn j = Classical.choose (hS j hj) := by rw [hsgndef, dite_eq_left hj]
    obtain ⟨-, -, hD, -, hV⟩ := Classical.choose_spec (hS j hj)
    have hxj' : x ∈ ball j (1000000 * Δ * ρ j) := by rw [← h106]; exact hxj
    rw [hsj]
    exact ⟨(hV x hxD hxj').le, hD x hxD hxj' w⟩
  have hzero : ∀ w : TangentSpace 𝓘(ℝ, E3) x, ∀ k (hk : k ∈ P.zero.centres),
      sgpZeroMeets_BAUGP P.zero (Δ := Δ) (ρ := ρ) i.1 k hk →
      1 ≤ (P.zero.zero k hk).radius / ρ i.1 ∧
      MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (P.zero.zero k hk).radial x ∧
      |(P.zero.zero k hk).radius / ρ i.1 * (P.zero.zero k hk).radial x -
        (zsgn k * (P.slim.centre i.1 hi).coord_BCG2 x + zc k)| ≤ θ ∧
      |(P.zero.zero k hk).radius / ρ i.1 * mvfderiv 𝓘(ℝ, E3) (P.zero.zero k hk).radial x w -
        zsgn k * mvfderiv 𝓘(ℝ, E3) (P.slim.centre i.1 hi).coord_BCG2 x w| ≤
          θ * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner x w w) := by
    intro w k hk hm
    have hzk : zsgn k = Classical.choose (hZ k hk hm) := by
      rw [hzsgndef, dite_eq_left hk, dite_eq_left hm]
    have hzck : zc k = (P.zero.zero k hk).radius / ρ i.1 * (P.zero.zero k hk).radial i.1 := by
      rw [hzcdef, dite_eq_left hk]
    obtain ⟨-, -, hD, hV⟩ := Classical.choose_spec (hZ k hk hm)
    obtain ⟨hs0, -⟩ := hzero01 k hk hm
    obtain ⟨-, O, hOo, hOsub, hOc⟩ :=
      (zero_meeting_clauses_ZERO_BAUGP P hΛ he hT0 i.1 hℓ0 hsmall).2 k hk hm
    have hdiff : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (P.zero.zero k hk).radial x :=
      (hOc.contMDiffAt (hOo.mem_nhds (hOsub hxD))).mdifferentiableAt (by simp)
    rw [hzk, hzck]
    exact ⟨hT20.trans hs0, hdiff, (hV x hxD).le, hD x hxD w⟩
  have hN0 : (0 : ℝ) ≤ ((sgpSlimList_BAUGP P.slim i.1).ncard : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, fun w => ?_⟩
  · obtain ⟨hv, -⟩ := sgp04_approx_SGP4_BAUGP P.toLocalPacketsOnB P.zero hΔ hΛ hLΛ he8 i
      sgn (fun j => ρ j / ρ i.1 * sgpRaw_BAUGP P.slim j i.1) zsgn zc hsgn1 hzsgn1 hxD hxL hη hθ.le
      hθ1.le 0 (Real.sqrt_nonneg _) (hdη 0) (hslim 0) hsupp (hzero 0) huniq
    have hb := sgp04_budget_SGP4 hN0 hN heg zero_le_one
    rw [mul_one, mul_one, ← hθdef] at hb
    exact lt_of_le_of_lt (hv.trans hb) heg25
  · obtain ⟨-, hd⟩ := sgp04_approx_SGP4_BAUGP P.toLocalPacketsOnB P.zero hΔ hΛ hLΛ he8 i
      sgn (fun j => ρ j / ρ i.1 * sgpRaw_BAUGP P.slim j i.1) zsgn zc hsgn1 hzsgn1 hxD hxL hη hθ.le
      hθ1.le w (Real.sqrt_nonneg _) (hdη w) (hslim w) hsupp (hzero w) huniq
    have hb := sgp04_budget_SGP4 hN0 hN heg (Real.sqrt_nonneg ((ρ i.1)⁻¹ ^ 2 * g.inner x w w))
    rw [← hθdef] at hb
    exact hd.trans (hb.trans (mul_le_mul_of_nonneg_right heg25.le (Real.sqrt_nonneg _)))

end Row

end DifferentialGeometry.Geometry.Collapse
