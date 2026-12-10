module

public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Basic
public import DifferentialGeometry.Geometry.Comparison.AdaptedStabilityRiemannian
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.BoundaryLipschitzDerivative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightTransport
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedTransfer
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedTransferNormal
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceAugmented
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortBlockBudgets
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortGlobalBlockMap
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortInteriorMap
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSupportRows
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeSupportCount
public import DifferentialGeometry.Geometry.Collapse.Fibration.BlockBudgetsApplications
public import DifferentialGeometry.Geometry.Collapse.Fibration.GlobalDerivative
public import DifferentialGeometry.Geometry.Metric.BlockMapDerivative
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.FiniteSet
public import DifferentialGeometry.Topology.Support.Invariant

open DifferentialGeometry.Analysis.Calculus.Cutoff

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Analysis.Calculus.Cutoff DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Analysis DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace


def boundaryDerivBound : ℝ :=
  1000 * ((supportCountBound : ℝ) + 2) * cgpProfileBound ^ 2 + 2 * DifferentialGeometry.Geometry.Collapse.bmConst

section Generic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

theorem norm_planeBlockEmbed_sq_le (z : ℝ × ℝ) :
    ‖planeBlockEmbed z‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, planeBlockEmbed_fst, planeBlockEmbed_snd,
    norm_planeAxis, Real.norm_eq_abs, sq_abs, sq_abs]
  have h1 : |z.1| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le z
  have h2 : |z.2| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le z
  have h1' := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h2' := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at h1' h2'
  linarith

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem norm_mvfderiv_boundaryAugmentedMap_le {n : WithTop ℕ∞} (hn : n ≠ 0)
    {Fint : M → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)} {Bk : κ → M → ℝ × ℝ} {x : M}
    (hF : ContMDiffAt I 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) n Fint x)
    (hB : ∀ b, ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) n (Bk b) x) (v : TangentSpace I x) {a c : ℝ}
    (ha : ‖mvfderiv I Fint x v‖ ≤ a) (hc : ∑ b, ‖mvfderiv I (Bk b) x v‖ ≤ c) :
    ‖mvfderiv I (boundaryAugmentedMap Fint Bk) x v‖ ≤ a + 3 / 2 * c := by
  have hFd : MDifferentiableAt I 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²)) Fint x :=
    hF.mdifferentiableAt hn
  have hBd : ∀ b, MDifferentiableAt I 𝓘(ℝ, ℝ × ℝ) (Bk b) x := fun b =>
    (hB b).mdifferentiableAt hn
  have hAug : ContMDiffAt I 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)) n
      (boundaryAugmentedMap Fint Bk) x := by
    have hFpi := ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => WithLp 2 (ℝ² × ℝ) :
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι => ℝ²) →L[ℝ] ∀ _ : ι, WithLp 2 (ℝ² × ℝ))).contMDiff.contMDiffAt.comp
        x hF
    have hpi : ContMDiffAt I 𝓘(ℝ, ∀ _ : ι ⊕ κ, WithLp 2 (ℝ² × ℝ)) n
        (fun p => Sum.elim (fun i => Fint p i) (fun b => planeBlockEmbed (Bk b p))) x := by
      refine contMDiffAt_pi_module_iff.2 fun t => ?_
      rcases t with i | b
      · exact contMDiffAt_pi_module_iff.1 hFpi i
      · exact planeBlockEmbed.contMDiff.contMDiffAt.comp x (hB b)
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ⊕ κ => WithLp 2 (ℝ² × ℝ)).symm :
      (∀ _ : ι ⊕ κ, WithLp 2 (ℝ² × ℝ)) →L[ℝ] DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)).contMDiff.contMDiffAt.comp
        x hpi
  have hAd := hAug.mdifferentiableAt hn
  have hinl : ∀ i, mvfderiv I (boundaryAugmentedMap Fint Bk) x v (Sum.inl i) =
      mvfderiv I Fint x v i := by
    intro i
    rw [DifferentialGeometry.Analysis.mvfderiv_piLp_apply hAd, DifferentialGeometry.Analysis.mvfderiv_piLp_apply hFd]
    rfl
  have hinr : ∀ b, mvfderiv I (boundaryAugmentedMap Fint Bk) x v (Sum.inr b) =
      planeBlockEmbed (mvfderiv I (Bk b) x v) := by
    intro b
    rw [DifferentialGeometry.Analysis.mvfderiv_piLp_apply hAd]
    exact DifferentialGeometry.Analysis.mvfderiv_clm_comp planeBlockEmbed (hBd b) v
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hs0 : 0 ≤ ∑ b, ‖mvfderiv I (Bk b) x v‖ := Finset.sum_nonneg fun b _ => norm_nonneg _
  have hc0 : 0 ≤ c := hs0.trans hc
  have hsq : ‖mvfderiv I (boundaryAugmentedMap Fint Bk) x v‖ ^ 2 ≤ (a + 3 / 2 * c) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    simp only [hinl, hinr]
    have h1 : ∑ i, ‖mvfderiv I Fint x v i‖ ^ 2 = ‖mvfderiv I Fint x v‖ ^ 2 :=
      (PiLp.norm_sq_eq_of_L2 _ _).symm
    have h2 : ∑ b, ‖planeBlockEmbed (mvfderiv I (Bk b) x v)‖ ^ 2 ≤
        2 * (∑ b, ‖mvfderiv I (Bk b) x v‖) ^ 2 := by
      calc ∑ b, ‖planeBlockEmbed (mvfderiv I (Bk b) x v)‖ ^ 2
          ≤ ∑ b, 2 * ‖mvfderiv I (Bk b) x v‖ ^ 2 :=
            Finset.sum_le_sum fun b _ => norm_planeBlockEmbed_sq_le _
        _ = 2 * ∑ b, ‖mvfderiv I (Bk b) x v‖ ^ 2 := by rw [Finset.mul_sum]
        _ ≤ 2 * (∑ b, ‖mvfderiv I (Bk b) x v‖) ^ 2 := by
            gcongr
            exact Finset.sum_sq_le_sq_sum_of_nonneg fun b _ => norm_nonneg _
    have h3 : (∑ b, ‖mvfderiv I (Bk b) x v‖) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hs0 hc 2
    have h4 : ‖mvfderiv I Fint x v‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
    rw [h1]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

end Generic

section Transport

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]

theorem four_lt_distanceToBoundary_of_transport
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤)) {j x : W.pieceInterior ⊤}
    {r R R' : ℝ} (h4 : 4 * r ≤ R) (hrR' : r ≤ R') :
    letI := inducedMetricSpace ĝ
    Subtype.val '' Metric.ball j R = riemannianBallOf g j.val R →
    (∀ y ∈ Metric.ball j R', ∀ z ∈ Metric.ball j R',
      riemannianEDistOf g y.val z.val = edist y z) →
    ENNReal.ofReal 10 < distanceToBoundary W g j.val → x ∈ Metric.ball j r →
    ENNReal.ofReal 4 < distanceToBoundary W g x.val := by
  let _ := inducedMetricSpace ĝ
  intro hball hdist hj hx
  have hxr : dist x j < r := hx
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hxr
  have hR := ofReal_le_distanceToBoundary_of_image_ball (g := g) ĝ hball
  have hrc : ENNReal.ofReal (r + 4) ≤ distanceToBoundary W g j.val := by
    by_cases h2 : r ≤ 2
    · exact le_of_lt (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hj)
    · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hR
  have hjb : j ∈ Metric.ball j R' := mem_ball_self (lt_of_lt_of_le hr hrR')
  have hxb : x ∈ Metric.ball j R' := lt_of_lt_of_le hxr hrR'
  have hxg : x.val ∈ riemannianBallOf g j.val r := by
    change riemannianEDistOf g j.val x.val < ENNReal.ofReal r
    rw [hdist j hjb x hxb, edist_dist, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hxr
  exact riemannianBallOf_subset_lt_distanceToBoundary W g hr.le (by norm_num) hrc hxg

end Transport

section Profiles

end Profiles

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

end Generic

section Families

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax : ℝ}
  {τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem circle_block_derivative_bound
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂) {j : X}
    (hj : j ∈ L.circle.centres) {x : X} (hx : x ∈ tsupport (L.circle.cutoff j))
    (v : TangentSpace 𝓘(ℝ, E3) x) :
    ‖mvfderiv 𝓘(ℝ, E3) (fun y => WithLp.toLp 2 ((ρ j * L.circle.cutoff j y) •
        circleCoord L j hj y, ρ j * L.circle.cutoff j y)) x v‖ ≤
      (2 + 20 * cgpProfileBound) * Real.sqrt (g.inner x v v) := by
  have : CompleteSpace X := ‹CompleteSpace X›
  have hxb : x ∈ ball j (200 * ρ j) := L.circle.tsupport_subset_ball j hj hx
  obtain ⟨hP1, hψ, -⟩ := cgpProfileBound_spec
  have hrj := hρ j
  have hν : 0 ≤ Real.sqrt (g.inner x v v) := Real.sqrt_nonneg _
  set η := circleCoord L j hj with hηdef
  have hηd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) η x :=
    ((circleCoord_contMDiffOn L hj).contMDiffAt
      (isOpen_ball.mem_nhds hxb)).mdifferentiableAt (by simp)
  have hη : ‖mvfderiv 𝓘(ℝ, E3) η x v‖ ≤ 2 / ρ j * Real.sqrt (g.inner x v v) :=
    DifferentialGeometry.Geometry.Comparison.norm_mvfderiv_le_of_lipschitzOn_riemannianEDistOf
      g hmetric isOpen_ball hxb hηd (by positivity)
      (circleCoord_lipschitz L hj) v
  have hζd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (L.circle.cutoff j) x :=
    (L.circle.contMDiff_cutoff j hj x).mdifferentiableAt (by simp)
  have hψd : HasFDerivAt (circleCutoffBump : ℝ² → ℝ)
      (fderiv ℝ (circleCutoffBump : ℝ² → ℝ) (η x)) (η x) :=
    ((circleCutoffBump.contDiff (n := 1)).differentiable (by simp) (η x)).hasFDerivAt
  have hζ : |mvfderiv 𝓘(ℝ, E3) (L.circle.cutoff j) x v| ≤
      cgpProfileBound * (2 / ρ j * Real.sqrt (g.inner x v v)) := by
    rw [mvfderiv_congr (circleFamilyOn_cutoff_eventuallyEq L hj hxb) v,
      DifferentialGeometry.Analysis.mvfderiv_comp_hasFDerivAt hηd hψd v, ← Real.norm_eq_abs]
    exact ((fderiv ℝ (circleCutoffBump : ℝ² → ℝ) (η x)).le_opNorm _).trans
      (mul_le_mul (hψ _) hη (norm_nonneg _) (by linarith))
  have hC : ‖η x‖ ≤ 9 :=
    DifferentialGeometry.Topology.le_of_mem_tsupport (u := fun y => ‖η y‖) hx hηd.continuousAt.norm
      (fun y hy => (L.circle.coord_lt_of_cutoff_ne_zero j hj y hy).2)
  have ha : ρ j * ‖mvfderiv 𝓘(ℝ, E3) η x v‖ ≤ 2 * Real.sqrt (g.inner x v v) := by
    calc ρ j * ‖mvfderiv 𝓘(ℝ, E3) η x v‖ ≤ ρ j * (2 / ρ j * Real.sqrt (g.inner x v v)) :=
          mul_le_mul_of_nonneg_left hη hrj.le
      _ = 2 * Real.sqrt (g.inner x v v) := by field_simp [hrj.ne']
  have hb : ρ j * |mvfderiv 𝓘(ℝ, E3) (L.circle.cutoff j) x v| ≤
      2 * cgpProfileBound * Real.sqrt (g.inner x v v) := by
    calc ρ j * |mvfderiv 𝓘(ℝ, E3) (L.circle.cutoff j) x v| ≤
          ρ j * (cgpProfileBound * (2 / ρ j * Real.sqrt (g.inner x v v))) :=
          mul_le_mul_of_nonneg_left hζ hrj.le
      _ = 2 * cgpProfileBound * Real.sqrt (g.inner x v v) := by field_simp [hrj.ne']
  have hl : |mvfderiv 𝓘(ℝ, E3) (fun _ : X => ρ j) x v| ≤ 0 * Real.sqrt (g.inner x v v) := by
    rw [mvfderiv_const]
    simp
  have h := DifferentialGeometry.Geometry.Metric.norm_mvfderiv_block_le (R := fun _ : X => ρ j) (ζ := L.circle.cutoff j)
    (η := η) mdifferentiableAt_const hζd hηd v hrj.le (L.circle.cutoff_mem_Icc j hj x) hC ha hb hl
  have he : (2 + (9 + 1) * (2 * cgpProfileBound + 0)) * Real.sqrt (g.inner x v v) =
      (2 + 20 * cgpProfileBound) * Real.sqrt (g.inner x v v) := by ring
  rw [he] at h
  exact h

theorem slim_block_derivative_bound
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (hΔ : 0 < Δ) (hσs : 0 ≤ σs) {j : X} (hj : j ∈ L.slim.centres) {x : X}
    (hx : x ∈ tsupport (L.slim.cutoff j)) (v : TangentSpace 𝓘(ℝ, E3) x) :
    ‖mvfderiv 𝓘(ℝ, E3) (fun y => WithLp.toLp 2 ((ρ j * L.slim.cutoff j y) •
        planeAxis ((L.slim.centre j hj).coord y), ρ j * L.slim.cutoff j y)) x v‖ ≤
      ((1 + σs) + (89 * 10 ^ 4 * Δ + 1) * (cgpProfileBound * (1 + σs) / (10 ^ 5 * Δ))) *
        Real.sqrt (g.inner x v v) := by
  have : CompleteSpace X := ‹CompleteSpace X›
  obtain ⟨h1, h2, h3, hcm⟩ := slim_support L hΔ hj
  have hxb : x ∈ ball j (10 ^ 6 * Δ * ρ j) := h3 (h2 (h1 hx))
  obtain ⟨hP1, -, hφ, -⟩ := cgpProfileBound_spec
  have hrj := hρ j
  have hc0 : (0 : ℝ) < 10 ^ 5 * Δ := by positivity
  set ν := Real.sqrt (g.inner x v v) with hνdef
  have hν : 0 ≤ ν := Real.sqrt_nonneg _
  set u := (L.slim.centre j hj).coord with hudef
  have hud : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) u x :=
    (hcm.contMDiffAt (isOpen_ball.mem_nhds hxb)).mdifferentiableAt (by simp)
  have hu : |mvfderiv 𝓘(ℝ, E3) u x v| ≤ (1 + σs) / ρ j * ν :=
    DifferentialGeometry.Geometry.Comparison.abs_mvfderiv_le_of_lipschitzOn_riemannianEDistOf
      g hmetric isOpen_ball hxb hud
      (fun y _ z _ => slimCentreOn_coord_lipschitz _ (by linarith) y z) v
  have hηd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (fun y => planeAxis (u y)) x :=
    planeAxis.hasFDerivAt.differentiableAt.comp_mdifferentiableAt hud
  have hη : ‖mvfderiv 𝓘(ℝ, E3) (fun y => planeAxis (u y)) x v‖ = |mvfderiv 𝓘(ℝ, E3) u x v| := by
    rw [DifferentialGeometry.Analysis.mvfderiv_clm_comp planeAxis hud v, norm_planeAxis]
  have hζd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (L.slim.cutoff j) x := by
    rw [slimFamilyOn_cutoff_eq L hj]
    exact ((L.slim.centre j hj).contMDiff_cutoff x).mdifferentiableAt (by simp)
  have hφd : HasDerivAt (fun t => slimCutoffProfile (t / (10 ^ 5 * Δ)))
      (deriv slimCutoffProfile (u x / (10 ^ 5 * Δ)) * (1 / (10 ^ 5 * Δ))) (u x) := by
    have hd : DifferentiableAt ℝ slimCutoffProfile (u x / (10 ^ 5 * Δ)) :=
      ((contDiff_intervalPlateauProfile (-89 / 10 : ℝ) (-8) 8 (89 / 10)).differentiable
        (by simp)) _
    exact hd.hasDerivAt.comp (u x) ((hasDerivAt_id' (u x)).div_const (10 ^ 5 * Δ))
  have hζ : |mvfderiv 𝓘(ℝ, E3) (L.slim.cutoff j) x v| ≤
      cgpProfileBound * (1 / (10 ^ 5 * Δ)) * ((1 + σs) / ρ j * ν) := by
    rw [mvfderiv_congr (slimFamilyOn_cutoff_eventuallyEq L hj hxb) v,
      DifferentialGeometry.Analysis.mvfderiv_comp_hasFDerivAt hud hφd.hasFDerivAt v, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hc0)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hφ _) (one_div_pos.mpr hc0).le) hu
      (abs_nonneg _) (by positivity)
  have hC : ‖planeAxis (u x)‖ ≤ 89 * 10 ^ 4 * Δ := by
    rw [norm_planeAxis]
    refine DifferentialGeometry.Topology.le_of_mem_tsupport (u := fun y => |u y|) hx hud.continuousAt.abs fun y hy => ?_
    rw [slimFamilyOn_cutoff_eq L hj] at hy
    exact slimCentreOn_abs_coord_lt_of_cutoff_ne_zero _ hy
  have ha : ρ j * ‖mvfderiv 𝓘(ℝ, E3) (fun y => planeAxis (u y)) x v‖ ≤ (1 + σs) * ν := by
    rw [hη]
    calc ρ j * |mvfderiv 𝓘(ℝ, E3) u x v| ≤ ρ j * ((1 + σs) / ρ j * ν) :=
          mul_le_mul_of_nonneg_left hu hrj.le
      _ = (1 + σs) * ν := by field_simp [hrj.ne']
  have hb : ρ j * |mvfderiv 𝓘(ℝ, E3) (L.slim.cutoff j) x v| ≤
      cgpProfileBound * (1 + σs) / (10 ^ 5 * Δ) * ν := by
    calc ρ j * |mvfderiv 𝓘(ℝ, E3) (L.slim.cutoff j) x v| ≤
          ρ j * (cgpProfileBound * (1 / (10 ^ 5 * Δ)) * ((1 + σs) / ρ j * ν)) :=
          mul_le_mul_of_nonneg_left hζ hrj.le
      _ = cgpProfileBound * (1 + σs) / (10 ^ 5 * Δ) * ν := by field_simp [hrj.ne', hc0.ne']
  have hl : |mvfderiv 𝓘(ℝ, E3) (fun _ : X => ρ j) x v| ≤ 0 * ν := by
    rw [mvfderiv_const]
    simp
  have h := DifferentialGeometry.Geometry.Metric.norm_mvfderiv_block_le (R := fun _ : X => ρ j) (ζ := L.slim.cutoff j)
    (η := fun y => planeAxis (u y)) mdifferentiableAt_const hζd hηd v hrj.le
    ((slimFamilyOn_cutoff_eq L hj) ▸ (L.slim.centre j hj).cutoff_mem_Icc x)
    hC ha hb hl
  rw [add_zero] at h
  exact h

theorem zero_block_derivative_bound {N' C' : X → Type} [∀ a, MetricSpace (N' a)]
    [∀ a, ChartedSpace E3 (N' a)] [∀ a, MetricSpace (C' a)] {o' : ∀ a, C' a} {δ' εr e : ℝ}
    (Zb : ZeroModelBall 𝓘(ℝ, E3) X g N' C' o' δ' εr e)
    (hmet : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) (hεr : 0 ≤ εr)
    (he : e ≤ 1 / 8) {x : X} (hx : x ∈ tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile (Zb.radial y)))
    (v : TangentSpace 𝓘(ℝ, E3) x) :
    ‖mvfderiv 𝓘(ℝ, E3) (fun y => WithLp.toLp 2
        ((Zb.radius * Calculus.annularCutoff Calculus.cutoffProfile (Zb.radial y)) •
          planeAxis (Zb.radial y),
        Zb.radius * Calculus.annularCutoff Calculus.cutoffProfile (Zb.radial y))) x v‖ ≤
      ((1 + εr) + (9 / 10 + 2 * e + 1) * (cgpProfileBound * (1 + εr))) *
        Real.sqrt (g.inner x v v) := by
  have : CompleteSpace X := ‹CompleteSpace X›
  obtain ⟨hlip, hnn, hclose, hts, O, hO, hOsub, hOsm⟩ :=
    zeroModelBall_radial_facts Zb (by linarith)
  have hxs := hts hx
  have hxO : x ∈ O := hOsub ⟨by linarith [hxs.1], by linarith [hxs.2]⟩
  obtain ⟨hP1, -, -, -, -, hΦ, -⟩ := cgpProfileBound_spec
  have hr := Zb.radius_pos
  set ν := Real.sqrt (g.inner x v v) with hνdef
  have hν : 0 ≤ ν := Real.sqrt_nonneg _
  set u := Zb.radial with hudef
  have hud : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) u x :=
    (hOsm.contMDiffAt (hO.mem_nhds hxO)).mdifferentiableAt (by simp)
  have hu : |mvfderiv 𝓘(ℝ, E3) u x v| ≤ (1 + εr) / Zb.radius * ν :=
    DifferentialGeometry.Geometry.Comparison.abs_mvfderiv_le_of_lipschitzOn_riemannianEDistOf
      g hmet isOpen_univ (mem_univ x) hud
      (fun y _ z _ => hlip y z) v
  have hηd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (fun y => planeAxis (u y)) x :=
    planeAxis.hasFDerivAt.differentiableAt.comp_mdifferentiableAt hud
  have hη : ‖mvfderiv 𝓘(ℝ, E3) (fun y => planeAxis (u y)) x v‖ = |mvfderiv 𝓘(ℝ, E3) u x v| := by
    rw [DifferentialGeometry.Analysis.mvfderiv_clm_comp planeAxis hud v, norm_planeAxis]
  have hΦd : HasDerivAt (Calculus.annularCutoff Calculus.cutoffProfile)
      (deriv (Calculus.annularCutoff Calculus.cutoffProfile) (u x)) (u x) :=
    ((Calculus.annularCutoff_contDiff Calculus.cutoffProfile_contDiff).differentiable (by simp)
      (u x)).hasDerivAt
  have hζd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (fun y => Calculus.annularCutoff Calculus.cutoffProfile (u y)) x :=
    hΦd.differentiableAt.comp_mdifferentiableAt hud
  have hζ : |mvfderiv 𝓘(ℝ, E3) (fun y => Calculus.annularCutoff Calculus.cutoffProfile (u y)) x v|
      ≤ cgpProfileBound * ((1 + εr) / Zb.radius * ν) := by
    rw [DifferentialGeometry.Analysis.mvfderiv_comp_hasFDerivAt hud hΦd.hasFDerivAt v, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm, abs_mul]
    exact mul_le_mul (hΦ _) hu (abs_nonneg _) (by linarith)
  have hC : ‖planeAxis (u x)‖ ≤ 9 / 10 + 2 * e := by
    rw [norm_planeAxis, abs_of_nonneg (hnn x)]
    have h := abs_lt.mp (hclose x)
    linarith [hxs.2]
  have ha : Zb.radius * ‖mvfderiv 𝓘(ℝ, E3) (fun y => planeAxis (u y)) x v‖ ≤ (1 + εr) * ν := by
    rw [hη]
    calc Zb.radius * |mvfderiv 𝓘(ℝ, E3) u x v| ≤ Zb.radius * ((1 + εr) / Zb.radius * ν) :=
          mul_le_mul_of_nonneg_left hu hr.le
      _ = (1 + εr) * ν := by field_simp [hr.ne']
  have hb : Zb.radius *
      |mvfderiv 𝓘(ℝ, E3) (fun y => Calculus.annularCutoff Calculus.cutoffProfile (u y)) x v| ≤
      cgpProfileBound * (1 + εr) * ν := by
    calc Zb.radius *
          |mvfderiv 𝓘(ℝ, E3) (fun y => Calculus.annularCutoff Calculus.cutoffProfile (u y)) x v|
        ≤ Zb.radius * (cgpProfileBound * ((1 + εr) / Zb.radius * ν)) :=
          mul_le_mul_of_nonneg_left hζ hr.le
      _ = cgpProfileBound * (1 + εr) * ν := by field_simp [hr.ne']
  have hl : |mvfderiv 𝓘(ℝ, E3) (fun _ : X => Zb.radius) x v| ≤ 0 * ν := by
    rw [mvfderiv_const]
    simp
  have hz : Calculus.annularCutoff Calculus.cutoffProfile (u x) ∈ Icc (0 : ℝ) 1 :=
    Calculus.annularCutoff_mem_Icc Calculus.cutoffProfile_mem_Icc _
  have h := DifferentialGeometry.Geometry.Metric.norm_mvfderiv_block_le (R := fun _ : X => Zb.radius)
    (ζ := fun y => Calculus.annularCutoff Calculus.cutoffProfile (u y))
    (η := fun y => planeAxis (u y)) mdifferentiableAt_const hζd hηd v hr.le hz hC ha hb hl
  rw [add_zero] at h
  exact h

theorem EdgeFamilyOn.cutoff_deriv_budget {β : ℕ → ℝ}
    (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) (hΔ : 0 < Δ) (hσc : 0 ≤ σc)
    (hγc : 0 ≤ γc) (hρc : Continuous ρ) {j : X} (hj : j ∈ F.centres) {x : X}
    (hxb : x ∈ ball j (100 * Δ * ρ j)) (v : TangentSpace 𝓘(ℝ, E3) x) :
    ρ j * |mvfderiv 𝓘(ℝ, E3) (F.cutoff j) x v| ≤
      cgpProfileBound * ((1 + σc) + 100 / 99 * (1 + γc)) / Δ * Real.sqrt (g.inner x v v) := by
  have : CompleteSpace X := ‹CompleteSpace X›
  obtain ⟨hP1, -, -, hf, hg, -⟩ := cgpProfileBound_spec
  have hrj := hρ j
  have hrx := hρ x
  set ν := Real.sqrt (g.inner x v v) with hνdef
  have hν : 0 ≤ ν := Real.sqrt_nonneg _
  have hK : 0 ≤ cgpProfileBound * ((1 + σc) + 100 / 99 * (1 + γc)) / Δ * ν := by positivity
  have hfd : Differentiable ℝ edgeCoordinateProfile :=
    edgeProfiles_contDiff.1.differentiable (by simp)
  have hgd : Differentiable ℝ edgeHeightProfile :=
    edgeProfiles_contDiff.2.1.differentiable (by simp)
  set u := F.coord j with hudef
  set t : X → ℝ := fun y => F.smoothing y / ρ y with htdef
  have hball : ball j (100 * Δ * ρ j) ∈ 𝓝 x := isOpen_ball.mem_nhds hxb
  have heq : F.cutoff j =ᶠ[𝓝 x] fun y => edgeCoordinateProfile (u y / Δ) *
      edgeHeightProfile (t y / Δ) := by
    filter_upwards [hball] with y hy
    exact F.cutoff_eq_formula hj hy
  have hud : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) u x :=
    ((F.contMDiffOn_coord hj).contMDiffAt hball).mdifferentiableAt (by simp)
  have hu : |mvfderiv 𝓘(ℝ, E3) u x v| ≤ (1 + σc) / ρ j * ν :=
    DifferentialGeometry.Geometry.Comparison.abs_mvfderiv_le_of_lipschitzOn_riemannianEDistOf
      g hmetric isOpen_univ (mem_univ x) hud
      (fun y _ z _ => F.coord_lipschitz_of_nonneg (by linarith) hj y z) v
  obtain ⟨hAd, hA⟩ := abs_mvfderiv_comp_div_le hfd hf hΔ hud v
  have htc : Continuous fun y => t y / Δ :=
    (F.lipschitz_smoothing.continuous.div hρc fun y => (hρ y).ne').div_const Δ
  have hzero : F.cutoff j =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) →
      ρ j * |mvfderiv 𝓘(ℝ, E3) (F.cutoff j) x v| ≤
        cgpProfileBound * ((1 + σc) + 100 / 99 * (1 + γc)) / Δ * ν := by
    intro h0
    rw [mvfderiv_congr h0 v, mvfderiv_const]
    simpa using hK
  rw [mvfderiv_congr heq v]
  by_cases hcx : 9 * Δ < |u x|
  · have hA0 : (fun y => edgeCoordinateProfile (u y / Δ)) =ᶠ[𝓝 x] fun _ => 0 := by
      have hcc : ContinuousAt u x := hud.continuousAt
      rcases lt_abs.mp hcx with hpos | hneg
      · filter_upwards [hcc.eventually (lt_mem_nhds hpos)] with y hy
        refine intervalPlateauProfile_zero_right (by norm_num) ?_
        rw [le_div_iff₀ hΔ]
        linarith only [hy]
      · have hneg' : u x < -(9 * Δ) := by linarith only [hneg]
        filter_upwards [hcc.eventually (gt_mem_nhds hneg')] with y hy
        refine intervalPlateauProfile_zero_left (by norm_num) ?_
        rw [div_le_iff₀ hΔ]
        linarith only [hy]
    have h0 : (fun y => edgeCoordinateProfile (u y / Δ) * edgeHeightProfile (t y / Δ)) =ᶠ[𝓝 x]
        fun _ => (0 : ℝ) := by
      filter_upwards [hA0] with y hy
      rw [hy, zero_mul]
    rw [mvfderiv_congr h0 v, mvfderiv_const]
    simpa using hK
  rw [not_lt] at hcx
  by_cases h9 : 9 < t x / Δ
  · have h0 : (fun y => edgeCoordinateProfile (u y / Δ) * edgeHeightProfile (t y / Δ)) =ᶠ[𝓝 x]
        fun _ => (0 : ℝ) := by
      filter_upwards [htc.continuousAt.eventually (lt_mem_nhds h9)] with y hy
      rw [show edgeHeightProfile (t y / Δ) = 0 from
        descendingIntervalProfile_zero (by norm_num) hy.le, mul_zero]
    rw [mvfderiv_congr h0 v, mvfderiv_const]
    simpa using hK
  rw [not_lt] at h9
  by_cases h8 : t x / Δ < 8
  · have h1 : (fun y => edgeCoordinateProfile (u y / Δ) * edgeHeightProfile (t y / Δ)) =ᶠ[𝓝 x]
        fun y => edgeCoordinateProfile (u y / Δ) := by
      filter_upwards [htc.continuousAt.eventually (gt_mem_nhds h8)] with y hy
      rw [show edgeHeightProfile (t y / Δ) = 1 from
        descendingIntervalProfile_one (by norm_num) hy.le, mul_one]
    rw [mvfderiv_congr h1 v]
    calc ρ j * |mvfderiv 𝓘(ℝ, E3) (fun y => edgeCoordinateProfile (u y / Δ)) x v|
        ≤ ρ j * (cgpProfileBound / Δ * ((1 + σc) / ρ j * ν)) :=
          mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
            hrj.le
      _ = cgpProfileBound * (1 + σc) / Δ * ν := by field_simp [hrj.ne', hΔ.ne']
      _ ≤ cgpProfileBound * ((1 + σc) + 100 / 99 * (1 + γc)) / Δ * ν := by
          have h0 : 0 ≤ cgpProfileBound * (100 / 99 * (1 + γc)) / Δ * ν := by positivity
          have he : cgpProfileBound * ((1 + σc) + 100 / 99 * (1 + γc)) / Δ * ν =
              cgpProfileBound * (1 + σc) / Δ * ν +
                cgpProfileBound * (100 / 99 * (1 + γc)) / Δ * ν := by ring
          linarith only [he, h0]
  rw [not_lt] at h8
  have htx : t x = Δ * (t x / Δ) := by field_simp [hΔ.ne']
  have hc1 : Δ / 10 ≤ F.smoothing x / ρ x := by
    change Δ / 10 ≤ t x
    rw [htx]
    nlinarith only [h8, hΔ]
  have hc2 : F.smoothing x / ρ x ≤ 10 * Δ := by
    change t x ≤ 10 * Δ
    rw [htx]
    nlinarith only [h9, hΔ]
  have hcoord10 : |F.coord j x| ≤ 10 * Δ := by
    change |u x| ≤ 10 * Δ
    linarith only [hcx, hΔ]
  obtain ⟨hratio, htlip⟩ := F.height_lipschitz_of_collar hj hxb hcoord10 hc1 hc2
  have htd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) t x :=
    (F.contMDiffAt_height_of_collar hj hxb hcoord10 hc1 hc2).mdifferentiableAt (by simp)
  have hx100 : x ∈ ball x (100 * ρ x) := mem_ball_self (by positivity)
  have ht : |mvfderiv 𝓘(ℝ, E3) t x v| ≤ (1 + γc) / ρ x * ν :=
    DifferentialGeometry.Geometry.Comparison.abs_mvfderiv_le_of_lipschitzOn_riemannianEDistOf
      g hmetric isOpen_ball hx100 htd htlip v
  obtain ⟨hBd, hB⟩ := abs_mvfderiv_comp_div_le hgd hg hΔ htd v
  rw [Connection.mvfderiv_mul_apply hAd hBd v]
  have hfx := (edgeProfiles_mem_Icc (u x / Δ)).1
  have hgx := (edgeProfiles_mem_Icc (t x / Δ)).2.1
  have hratio' : ρ j / ρ x ≤ 100 / 99 := by
    rw [div_le_iff₀ hrx]
    rw [le_div_iff₀ hrj] at hratio
    linarith only [hratio]
  have hT1 : |edgeCoordinateProfile (u x / Δ) *
      mvfderiv 𝓘(ℝ, E3) (fun y => edgeHeightProfile (t y / Δ)) x v| ≤
      cgpProfileBound / Δ * ((1 + γc) / ρ x * ν) := by
    rw [abs_mul, abs_of_nonneg hfx.1]
    calc edgeCoordinateProfile (u x / Δ) *
          |mvfderiv 𝓘(ℝ, E3) (fun y => edgeHeightProfile (t y / Δ)) x v|
        ≤ 1 * (cgpProfileBound / Δ * |mvfderiv 𝓘(ℝ, E3) t x v|) :=
          mul_le_mul hfx.2 hB (abs_nonneg _) zero_le_one
      _ ≤ cgpProfileBound / Δ * ((1 + γc) / ρ x * ν) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left ht (by positivity)
  have hT2 : |edgeHeightProfile (t x / Δ) *
      mvfderiv 𝓘(ℝ, E3) (fun y => edgeCoordinateProfile (u y / Δ)) x v| ≤
      cgpProfileBound / Δ * ((1 + σc) / ρ j * ν) := by
    rw [abs_mul, abs_of_nonneg hgx.1]
    calc edgeHeightProfile (t x / Δ) *
          |mvfderiv 𝓘(ℝ, E3) (fun y => edgeCoordinateProfile (u y / Δ)) x v|
        ≤ 1 * (cgpProfileBound / Δ * |mvfderiv 𝓘(ℝ, E3) u x v|) :=
          mul_le_mul hgx.2 hA (abs_nonneg _) zero_le_one
      _ ≤ cgpProfileBound / Δ * ((1 + σc) / ρ j * ν) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hsum := (abs_add_le _ _).trans (add_le_add hT1 hT2)
  have hrjx : ρ j * ((1 + γc) / ρ x) ≤ 100 / 99 * (1 + γc) := by
    rw [mul_div_assoc', mul_comm (ρ j), mul_div_assoc]
    calc (1 + γc) * (ρ j / ρ x) ≤ (1 + γc) * (100 / 99) :=
          mul_le_mul_of_nonneg_left hratio' (by linarith only [hγc])
      _ = 100 / 99 * (1 + γc) := by ring
  calc ρ j * |edgeCoordinateProfile (u x / Δ) *
          mvfderiv 𝓘(ℝ, E3) (fun y => edgeHeightProfile (t y / Δ)) x v +
        edgeHeightProfile (t x / Δ) *
          mvfderiv 𝓘(ℝ, E3) (fun y => edgeCoordinateProfile (u y / Δ)) x v|
      ≤ ρ j * (cgpProfileBound / Δ * ((1 + γc) / ρ x * ν) +
          cgpProfileBound / Δ * ((1 + σc) / ρ j * ν)) := mul_le_mul_of_nonneg_left hsum hrj.le
    _ = cgpProfileBound / Δ * ν * (ρ j * ((1 + γc) / ρ x)) +
          cgpProfileBound * (1 + σc) / Δ * ν := by field_simp [hrj.ne', hrx.ne', hΔ.ne']
    _ ≤ cgpProfileBound / Δ * ν * (100 / 99 * (1 + γc)) +
          cgpProfileBound * (1 + σc) / Δ * ν := by gcongr
    _ = cgpProfileBound * ((1 + σc) + 100 / 99 * (1 + γc)) / Δ * ν := by ring

theorem edgeFamilyOn_block_budget {β : ℕ → ℝ}
    (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) (hΔ : 0 < Δ) (hσc : 0 ≤ σc)
    (hγc : 0 ≤ γc) (hρc : Continuous ρ) {j : X} (hj : j ∈ F.centres)
    (hm : tsupport (F.cutoff j) ⊆ ball j (100 * Δ * ρ j)) {x : X}
    (hx : x ∈ tsupport (F.cutoff j)) (v : TangentSpace 𝓘(ℝ, E3) x) :
    ‖mvfderiv 𝓘(ℝ, E3) (fun y => WithLp.toLp 2 ((ρ j * F.cutoff j y) • planeAxis (F.coord j y),
        ρ j * F.cutoff j y)) x v‖ ≤
      ((1 + σc) + (9 * Δ + 1) * (cgpProfileBound * ((1 + σc) + 100 / 99 * (1 + γc)) / Δ)) *
        Real.sqrt (g.inner x v v) := by
  have : CompleteSpace X := ‹CompleteSpace X›
  have hxb := hm hx
  have hrj := hρ j
  set ν := Real.sqrt (g.inner x v v) with hνdef
  have hball : ball j (100 * Δ * ρ j) ∈ 𝓝 x := isOpen_ball.mem_nhds hxb
  have hud : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (F.coord j) x :=
    ((F.contMDiffOn_coord hj).contMDiffAt hball).mdifferentiableAt (by simp)
  have hu : |mvfderiv 𝓘(ℝ, E3) (F.coord j) x v| ≤ (1 + σc) / ρ j * ν :=
    DifferentialGeometry.Geometry.Comparison.abs_mvfderiv_le_of_lipschitzOn_riemannianEDistOf
      g hmetric isOpen_univ (mem_univ x) hud
      (fun y _ z _ => F.coord_lipschitz_of_nonneg (by linarith) hj y z) v
  have hηd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (fun y => planeAxis (F.coord j y)) x :=
    planeAxis.hasFDerivAt.differentiableAt.comp_mdifferentiableAt hud
  have hζd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (F.cutoff j) x :=
    (F.contMDiff_cutoff_of_margin hΔ hρc hm x).mdifferentiableAt (by simp)
  have ha : ρ j * ‖mvfderiv 𝓘(ℝ, E3) (fun y => planeAxis (F.coord j y)) x v‖ ≤
      (1 + σc) * ν := by
    rw [DifferentialGeometry.Analysis.mvfderiv_clm_comp planeAxis hud v, norm_planeAxis]
    calc ρ j * |mvfderiv 𝓘(ℝ, E3) (F.coord j) x v| ≤ ρ j * ((1 + σc) / ρ j * ν) :=
          mul_le_mul_of_nonneg_left hu hrj.le
      _ = (1 + σc) * ν := by field_simp [hrj.ne']
  have hb := F.cutoff_deriv_budget hΔ hσc hγc hρc hj hxb v
  have hC : ‖planeAxis (F.coord j x)‖ ≤ 9 * Δ := by
    rw [norm_planeAxis]
    exact DifferentialGeometry.Topology.le_of_mem_tsupport (u := fun y => |F.coord j y|) hx hud.continuousAt.abs
      fun y hy => (F.mem_of_cutoff_ne_zero hΔ hy).2.2.1
  have hl : |mvfderiv 𝓘(ℝ, E3) (fun _ : X => ρ j) x v| ≤ 0 * ν := by
    rw [mvfderiv_const]
    simp
  have h := DifferentialGeometry.Geometry.Metric.norm_mvfderiv_block_le (R := fun _ : X => ρ j) (ζ := F.cutoff j)
    (η := fun y => planeAxis (F.coord j y)) mdifferentiableAt_const hζd hηd v hrj.le
    (F.cutoff_mem_Icc hΔ j x) hC ha hb hl
  rw [add_zero] at h
  exact h

open Classical in
theorem edgeMarker_block_derivative_bound
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂) (hΔ : 0 < Δ)
    (hΛ : 0 ≤ Λ) (hσc : 0 ≤ σc) (hγc : 0 ≤ γc)
    (hmargin : ∀ j ∈ L.edgeB.centres, tsupport (L.edgeB.cutoff j) ⊆ ball j (100 * Δ * ρ j))
    {x : X} (hx : x ∈ tsupport (edgeMarker L)) (v : TangentSpace 𝓘(ℝ, E3) x) :
    ‖mvfderiv 𝓘(ℝ, E3) (fun y => WithLp.toLp 2 ((ρ y * edgeMarker L y) •
        planeAxis (edgeHeight L y), ρ y * edgeMarker L y)) x v‖ ≤
      ((1 + γc) + (10 * Δ + 1) * (cgpProfileBound * (1 + γc) / Δ +
        cgpProfileBound * ((Finset.univ.filter fun i : L.edgeB.finite_centres.toFinset =>
          x ∈ tsupport (L.edgeB.cutoff i)).card : ℝ) *
          ((1 + 100 * Δ * Λ) * (cgpProfileBound * ((1 + σc) + 100 / 99 * (1 + γc)) / Δ)) +
        Λ)) * Real.sqrt (g.inner x v v) := by
  have : CompleteSpace X := ‹CompleteSpace X›
  obtain ⟨hP1, -, -, -, -, -, hH, hRmp⟩ := cgpProfileBound_spec
  set Kb := cgpProfileBound * ((1 + σc) + 100 / 99 * (1 + γc)) / Δ with hKdef
  set ν := Real.sqrt (g.inner x v v) with hνdef
  set n : ℝ := ((Finset.univ.filter fun i : L.edgeB.finite_centres.toFinset =>
    x ∈ tsupport (L.edgeB.cutoff i)).card : ℝ) with hndef
  have hν : 0 ≤ ν := Real.sqrt_nonneg _
  have hK0 : 0 ≤ Kb := by positivity
  have hrx := hρ x
  have hρc : Continuous ρ := L.contMDiff_scale.continuous
  obtain ⟨k, hk, hxk, hck, hk1, hk2⟩ := tsupport_edgeMarker_subset_edgeSmoothDomain L hΔ hmargin hx
  obtain ⟨-, htlip⟩ := L.edgeB.height_lipschitz_of_collar hk hxk hck.le hk1.le hk2.le
  have htd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (edgeHeight L) x :=
    (L.edgeB.contMDiffAt_height_of_collar hk hxk hck.le hk1.le hk2.le).mdifferentiableAt (by simp)
  have hx100 : x ∈ ball x (100 * ρ x) := mem_ball_self (by positivity)
  have ht : |mvfderiv 𝓘(ℝ, E3) (edgeHeight L) x v| ≤ (1 + γc) / ρ x * ν :=
    DifferentialGeometry.Geometry.Comparison.abs_mvfderiv_le_of_lipschitzOn_riemannianEDistOf
      g hmetric isOpen_ball hx100 htd htlip v
  have hρd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ρ x :=
    (L.contMDiff_scale x).mdifferentiableAt (by simp)
  have hρv : |mvfderiv 𝓘(ℝ, E3) ρ x v| ≤ Λ * ν :=
    DifferentialGeometry.Geometry.Metric.Splitting.abs_mvfderiv_le_of_lipschitzWith_riemannianEDistOf g hmetric hΛ L.lipschitz_scale
      hρd v
  have hcut_d : ∀ i : L.edgeB.finite_centres.toFinset,
      MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (L.edgeB.cutoff i) x := fun i =>
    (L.edgeB.contMDiff_cutoff_of_margin hΔ hρc (hmargin i.1 ((Set.Finite.mem_toFinset _).mp i.2))
      x).mdifferentiableAt (by simp)
  have hSd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (edgeCutoffSum L) x :=
    (continuous_edgeCutoffSum L hΔ hmargin x).mdifferentiableAt (by simp)
  have hSv : mvfderiv 𝓘(ℝ, E3) (edgeCutoffSum L) x v =
      ∑ i : L.edgeB.finite_centres.toFinset, mvfderiv 𝓘(ℝ, E3) (L.edgeB.cutoff i) x v :=
    mvfderiv_finset_sum_apply Finset.univ (fun i : L.edgeB.finite_centres.toFinset =>
      L.edgeB.cutoff i) v (fun i _ => hcut_d i)
  have hterm : ∀ i : L.edgeB.finite_centres.toFinset,
      ρ x * |mvfderiv 𝓘(ℝ, E3) (L.edgeB.cutoff i) x v| ≤
        if x ∈ tsupport (L.edgeB.cutoff i) then (1 + 100 * Δ * Λ) * Kb * ν else 0 := by
    intro i
    have hi' := (Set.Finite.mem_toFinset _).mp i.2
    split_ifs with hi
    · have hxbi := hmargin i.1 hi' hi
      have hbi := L.edgeB.cutoff_deriv_budget hΔ hσc hγc hρc hi' hxbi v
      have hri := hρ i.1
      have hlip := L.lipschitz_scale.dist_le_mul x i.1
      rw [Real.coe_toNNReal _ hΛ, Real.dist_eq] at hlip
      have hdi : dist x i.1 < 100 * Δ * ρ i.1 := mem_ball.mp hxbi
      have hratio : ρ x ≤ (1 + 100 * Δ * Λ) * ρ i.1 := by
        have h1 := (abs_le.mp hlip).2
        have h2 : Λ * dist x i.1 ≤ Λ * (100 * Δ * ρ i.1) :=
          mul_le_mul_of_nonneg_left hdi.le hΛ
        calc
          ρ x = (ρ x - ρ i.1) + ρ i.1 := (sub_add_cancel _ _).symm
          _ ≤ Λ * (100 * Δ * ρ i.1) + ρ i.1 := add_le_add (h1.trans h2) le_rfl
          _ = (1 + 100 * Δ * Λ) * ρ i.1 := by ring
      calc ρ x * |mvfderiv 𝓘(ℝ, E3) (L.edgeB.cutoff i) x v|
          ≤ (1 + 100 * Δ * Λ) * ρ i.1 * |mvfderiv 𝓘(ℝ, E3) (L.edgeB.cutoff i) x v| :=
            mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
        _ = (1 + 100 * Δ * Λ) * (ρ i.1 * |mvfderiv 𝓘(ℝ, E3) (L.edgeB.cutoff i) x v|) := mul_assoc _ _ _
        _ ≤ (1 + 100 * Δ * Λ) * (Kb * ν) :=
            mul_le_mul_of_nonneg_left hbi (by positivity)
        _ = (1 + 100 * Δ * Λ) * Kb * ν := (mul_assoc _ _ _).symm
    · have h0 := notMem_tsupport_iff_eventuallyEq.mp hi
      rw [mvfderiv_congr h0 v, mvfderiv_zero]
      simp
  have hS : ρ x * |mvfderiv 𝓘(ℝ, E3) (edgeCutoffSum L) x v| ≤ n * ((1 + 100 * Δ * Λ) * Kb * ν) := by
    rw [hSv]
    calc ρ x * |∑ i : L.edgeB.finite_centres.toFinset, mvfderiv 𝓘(ℝ, E3) (L.edgeB.cutoff i) x v|
        ≤ ρ x * ∑ i : L.edgeB.finite_centres.toFinset,
            |mvfderiv 𝓘(ℝ, E3) (L.edgeB.cutoff i) x v| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hrx.le
      _ = ∑ i : L.edgeB.finite_centres.toFinset,
            ρ x * |mvfderiv 𝓘(ℝ, E3) (L.edgeB.cutoff i) x v| :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ i : L.edgeB.finite_centres.toFinset, (if x ∈ tsupport (L.edgeB.cutoff i) then
            (1 + 100 * Δ * Λ) * Kb * ν else 0) := Finset.sum_le_sum fun i _ => hterm i
      _ = n * ((1 + 100 * Δ * Λ) * Kb * ν) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨hAd, hA⟩ := abs_mvfderiv_comp_div_le (cgpEdgeH_contDiff.differentiable (by simp))
    hH hΔ htd v
  have hRd : HasDerivAt (cfsRamp edgeTransition (1 / 2) 1)
      (deriv (cfsRamp edgeTransition (1 / 2) 1) (edgeCutoffSum L x)) (edgeCutoffSum L x) :=
    (((contDiff_cfsRamp edgeTransition_contDiff (1 / 2) 1).differentiable (by simp))
      (edgeCutoffSum L x)).hasDerivAt
  have hBd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (fun y => cfsRamp edgeTransition (1 / 2) 1 (edgeCutoffSum L y)) x :=
    hRd.differentiableAt.comp_mdifferentiableAt hSd
  have hB : |mvfderiv 𝓘(ℝ, E3) (fun y => cfsRamp edgeTransition (1 / 2) 1 (edgeCutoffSum L y))
      x v| ≤ cgpProfileBound * |mvfderiv 𝓘(ℝ, E3) (edgeCutoffSum L) x v| := by
    rw [DifferentialGeometry.Analysis.mvfderiv_comp_hasFDerivAt hSd hRd.hasFDerivAt v, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm, abs_mul]
    exact mul_le_mul_of_nonneg_right (hRmp _) (abs_nonneg _)
  have hzv : mvfderiv 𝓘(ℝ, E3) (edgeMarker L) x v =
      cgpEdgeH (edgeHeight L x / Δ) *
          mvfderiv 𝓘(ℝ, E3) (fun y => cfsRamp edgeTransition (1 / 2) 1 (edgeCutoffSum L y)) x v +
        cfsRamp edgeTransition (1 / 2) 1 (edgeCutoffSum L x) *
          mvfderiv 𝓘(ℝ, E3) (fun y => cgpEdgeH (edgeHeight L y / Δ)) x v :=
    Connection.mvfderiv_mul_apply hAd hBd v
  have hHx := cgpEdgeH_mem_Icc (edgeHeight L x / Δ)
  have hRx := cfsRamp_mem_Icc edgeTransition_mem_Icc (1 / 2) 1 (edgeCutoffSum L x)
  have hzd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (edgeMarker L) x :=
    (contMDiff_edgeMarker L hΔ hmargin x).mdifferentiableAt (by simp)
  have hρt : ρ x * |mvfderiv 𝓘(ℝ, E3) (edgeHeight L) x v| ≤ (1 + γc) * ν := by
    calc ρ x * |mvfderiv 𝓘(ℝ, E3) (edgeHeight L) x v| ≤ ρ x * ((1 + γc) / ρ x * ν) :=
          mul_le_mul_of_nonneg_left ht hrx.le
      _ = (1 + γc) * ν := by field_simp [hrx.ne']
  have hb : ρ x * |mvfderiv 𝓘(ℝ, E3) (edgeMarker L) x v| ≤
      (cgpProfileBound * (1 + γc) / Δ + cgpProfileBound * n * ((1 + 100 * Δ * Λ) * Kb)) * ν := by
    rw [hzv]
    have hT1 : |cgpEdgeH (edgeHeight L x / Δ) *
        mvfderiv 𝓘(ℝ, E3) (fun y => cfsRamp edgeTransition (1 / 2) 1 (edgeCutoffSum L y)) x v| ≤
        cgpProfileBound * |mvfderiv 𝓘(ℝ, E3) (edgeCutoffSum L) x v| := by
      rw [abs_mul, abs_of_nonneg hHx.1]
      calc cgpEdgeH (edgeHeight L x / Δ) *
            |mvfderiv 𝓘(ℝ, E3) (fun y => cfsRamp edgeTransition (1 / 2) 1 (edgeCutoffSum L y))
              x v| ≤ 1 * (cgpProfileBound * |mvfderiv 𝓘(ℝ, E3) (edgeCutoffSum L) x v|) :=
            mul_le_mul hHx.2 hB (abs_nonneg _) zero_le_one
        _ = cgpProfileBound * |mvfderiv 𝓘(ℝ, E3) (edgeCutoffSum L) x v| := one_mul _
    have hT2 : |cfsRamp edgeTransition (1 / 2) 1 (edgeCutoffSum L x) *
        mvfderiv 𝓘(ℝ, E3) (fun y => cgpEdgeH (edgeHeight L y / Δ)) x v| ≤
        cgpProfileBound / Δ * |mvfderiv 𝓘(ℝ, E3) (edgeHeight L) x v| := by
      rw [abs_mul, abs_of_nonneg hRx.1]
      calc cfsRamp edgeTransition (1 / 2) 1 (edgeCutoffSum L x) *
            |mvfderiv 𝓘(ℝ, E3) (fun y => cgpEdgeH (edgeHeight L y / Δ)) x v|
          ≤ 1 * (cgpProfileBound / Δ * |mvfderiv 𝓘(ℝ, E3) (edgeHeight L) x v|) :=
            mul_le_mul hRx.2 hA (abs_nonneg _) zero_le_one
        _ = cgpProfileBound / Δ * |mvfderiv 𝓘(ℝ, E3) (edgeHeight L) x v| := one_mul _
    have hsum := (abs_add_le _ _).trans (add_le_add hT1 hT2)
    have hP0 : 0 ≤ cgpProfileBound := le_trans zero_le_one hP1
    calc ρ x * |cgpEdgeH (edgeHeight L x / Δ) *
            mvfderiv 𝓘(ℝ, E3) (fun y => cfsRamp edgeTransition (1 / 2) 1 (edgeCutoffSum L y))
              x v +
          cfsRamp edgeTransition (1 / 2) 1 (edgeCutoffSum L x) *
            mvfderiv 𝓘(ℝ, E3) (fun y => cgpEdgeH (edgeHeight L y / Δ)) x v|
        ≤ ρ x * (cgpProfileBound * |mvfderiv 𝓘(ℝ, E3) (edgeCutoffSum L) x v| +
            cgpProfileBound / Δ * |mvfderiv 𝓘(ℝ, E3) (edgeHeight L) x v|) :=
          mul_le_mul_of_nonneg_left hsum hrx.le
      _ = cgpProfileBound * (ρ x * |mvfderiv 𝓘(ℝ, E3) (edgeCutoffSum L) x v|) +
            cgpProfileBound / Δ * (ρ x * |mvfderiv 𝓘(ℝ, E3) (edgeHeight L) x v|) := by
          rw [mul_add, mul_left_comm (ρ x) cgpProfileBound,
            mul_left_comm (ρ x) (cgpProfileBound / Δ)]
      _ ≤ cgpProfileBound * (n * ((1 + 100 * Δ * Λ) * Kb * ν)) +
            cgpProfileBound / Δ * ((1 + γc) * ν) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hS hP0)
            (mul_le_mul_of_nonneg_left hρt (div_nonneg hP0 hΔ.le))
      _ = (cgpProfileBound * (1 + γc) / Δ + cgpProfileBound * n * ((1 + 100 * Δ * Λ) * Kb)) *
            ν := by ring
  have hηd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (fun y => planeAxis (edgeHeight L y)) x :=
    planeAxis.hasFDerivAt.differentiableAt.comp_mdifferentiableAt htd
  have ha : ρ x * ‖mvfderiv 𝓘(ℝ, E3) (fun y => planeAxis (edgeHeight L y)) x v‖ ≤
      (1 + γc) * ν := by
    rw [DifferentialGeometry.Analysis.mvfderiv_clm_comp planeAxis htd v, norm_planeAxis]
    exact hρt
  have hC : ‖planeAxis (edgeHeight L x)‖ ≤ 10 * Δ := by
    rw [norm_planeAxis, abs_of_nonneg (edgeHeight_nonneg L x)]
    exact hk2.le
  have h := DifferentialGeometry.Geometry.Metric.norm_mvfderiv_block_le (R := ρ) (ζ := edgeMarker L)
    (η := fun y => planeAxis (edgeHeight L y)) hρd hzd hηd v hrx.le (edgeMarker_mem_Icc L x)
    hC ha hb hρv
  exact h

end Families

section Arithmetic

end Arithmetic

section Tags

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {τ γ vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem global_scaleBlock_budget
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (hΛ : 0 ≤ Λ) (x : X)
    (v : TangentSpace 𝓘(ℝ, E3) x) :
    ‖mvfderiv 𝓘(ℝ, E3) (fun y => globalBlockMap L Z y (scaleBlockTag L Z)) x v‖ ≤
      Λ * Real.sqrt (g.inner x v v) := by
  have : CompleteSpace X := ‹CompleteSpace X›
  exact DifferentialGeometry.Geometry.Metric.norm_mvfderiv_scaleBlock_le_of_lipschitz (W := ℝ²) g hmetric hΛ L.lipschitz_scale
    ((L.contMDiff_scale x).mdifferentiableAt (by simp)) (hρ x).le v

theorem global_remainingBlock_budget
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (hΔ : 1 ≤ Δ)
    (hσs : σs ∈ Icc (0 : ℝ) 1) (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1)
    (hεr : εr ∈ Icc (0 : ℝ) 1) (he : e ≤ 1 / 20)
    (hmargin : ∀ j ∈ L.edgeB.centres, tsupport (L.edgeB.cutoff j) ⊆ ball j (100 * Δ * ρ j))
    (i : BlockTag L Z) (hiρ : i ≠ scaleBlockTag L Z)
    (hiE : i ≠ edgeMarkerBlockTag L Z) {x : X}
    (hx : x ∈ tsupport (blockCutoff L Z i)) (v : TangentSpace 𝓘(ℝ, E3) x) :
    ‖mvfderiv 𝓘(ℝ, E3) (fun y => globalBlockMap L Z y i) x v‖ ≤
      (2 + 80 * cgpProfileBound) * Real.sqrt (g.inner x v v) := by
  have hP1 := cgpProfileBound_spec.1
  have hν : 0 ≤ Real.sqrt (g.inner x v v) := Real.sqrt_nonneg _
  have hΔ0 : 0 < Δ := by linarith
  rcases i with j | j | j | i | bb
  · have h := circle_block_derivative_bound L ((Set.Finite.mem_toFinset _).mp j.2) hx v
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hν)
    linarith
  · have h := slim_block_derivative_bound L hΔ0 hσs.1 ((Set.Finite.mem_toFinset _).mp j.2) hx v
    exact h.trans (mul_le_mul_of_nonneg_right
      (slim_budget_le hP1 hΔ hσs.1 hσs.2) hν)
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    have h := edgeFamilyOn_block_budget L.edgeB hΔ0 hσc.1 hγc.1 L.contMDiff_scale.continuous hj
      (hmargin j.1 hj) hx v
    exact h.trans (mul_le_mul_of_nonneg_right
      (edge_budget_le hP1 hΔ hσc.1 hσc.2 hγc.1 hγc.2) hν)
  · have h := zero_block_derivative_bound (Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)) hmetric
      hεr.1 (by linarith) hx v
    exact h.trans (mul_le_mul_of_nonneg_right
      (zero_budget_le hP1 hεr.1 hεr.2 he) hν)
  · cases bb
    · exact absurd rfl hiρ
    · exact absurd rfl hiE

open Classical in
theorem global_edgeMarker_block_budget
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (hΔ : 1 ≤ Δ) (hΛ : 0 ≤ Λ)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1)
    (hmargin : ∀ j ∈ L.edgeB.centres, tsupport (L.edgeB.cutoff j) ⊆ ball j (100 * Δ * ρ j))
    {x : X} (hx : x ∈ tsupport (blockCutoff L Z (edgeMarkerBlockTag L Z)))
    (v : TangentSpace 𝓘(ℝ, E3) x) :
    ‖mvfderiv 𝓘(ℝ, E3) (fun y => globalBlockMap L Z y (edgeMarkerBlockTag L Z)) x v‖ ≤
      500 * (((Finset.univ.filter fun i : L.edgeB.finite_centres.toFinset =>
        x ∈ tsupport (L.edgeB.cutoff i)).card : ℝ) + 1) * cgpProfileBound ^ 2 *
        Real.sqrt (g.inner x v v) := by
  have hP1 := cgpProfileBound_spec.1
  have hν : 0 ≤ Real.sqrt (g.inner x v v) := Real.sqrt_nonneg _
  have h := edgeMarker_block_derivative_bound L (by linarith) hΛ hσc.1 hγc.1 hmargin hx v
  exact h.trans (mul_le_mul_of_nonneg_right (edgeMarker_budget_le hP1 hΔ hσc.1 hσc.2 hγc.1
    hγc.2 hΛ hΔΛ (Nat.cast_nonneg _)) hν)

end Tags

section BFRZ

attribute [local instance] LocalChartFamilyWithZeroModelsOn.instMetricN LocalChartFamilyWithZeroModelsOn.instChartedN
  LocalChartFamilyWithZeroModelsOn.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem active_blockTag_excluding_scale_and_edge_ncard_le_supportBound_add_one
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (x : X) :
    {i : BlockTag F.toLocalChartFamilyWithEdgeFamilyOn F.zero |
        i ≠ scaleBlockTag F.toLocalChartFamilyWithEdgeFamilyOn F.zero ∧
        i ≠ edgeMarkerBlockTag F.toLocalChartFamilyWithEdgeFamilyOn F.zero ∧
        x ∈ tsupport (blockCutoff F.toLocalChartFamilyWithEdgeFamilyOn F.zero i)}.ncard ≤
      supportCountBound + 1 := by
  have hx : x ∈ ball x (10 * ρ x) := mem_ball_self (mul_pos (by norm_num) (hρ x))
  set L := F.toLocalChartFamilyWithEdgeFamilyOn with hL
  set Z := F.zero with hZ
  let SC : Set L.circle.finite_centres.toFinset := {j | x ∈ tsupport (L.circle.cutoff j)}
  let SS : Set L.slim.finite_centres.toFinset := {j | x ∈ tsupport (L.slim.cutoff j)}
  let SE : Set L.edgeB.finite_centres.toFinset := {j | x ∈ tsupport (L.edgeB.cutoff j)}
  let SZ : Set Z.finite_centres.toFinset := {i | x ∈ tsupport (fun y =>
    Calculus.annularCutoff Calculus.cutoffProfile
      ((Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial y))}
  let fC : L.circle.finite_centres.toFinset → BlockTag L Z := Sum.inl
  let fS : L.slim.finite_centres.toFinset → BlockTag L Z := fun j => Sum.inr (Sum.inl j)
  let fE : L.edgeB.finite_centres.toFinset → BlockTag L Z :=
    fun j => Sum.inr (Sum.inr (Sum.inl j))
  let fZ : Z.finite_centres.toFinset → BlockTag L Z :=
    fun i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
  have hsub : {i : BlockTag L Z | i ≠ scaleBlockTag L Z ∧ i ≠ edgeMarkerBlockTag L Z ∧
      x ∈ tsupport (blockCutoff L Z i)} ⊆ fC '' SC ∪ fS '' SS ∪ fE '' SE ∪ fZ '' SZ := by
    rintro (j | j | j | i | bb) ⟨h1, h2, h3⟩
    · exact Or.inl (Or.inl (Or.inl ⟨j, h3, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨j, h3, rfl⟩))
    · exact Or.inl (Or.inr ⟨j, h3, rfl⟩)
    · exact Or.inr ⟨i, h3, rfl⟩
    · cases bb
      · exact absurd rfl h1
      · exact absurd rfl h2
  have h1 := Set.ncard_le_ncard hsub
  have h2 := (Set.ncard_union_le (fC '' SC ∪ fS '' SS ∪ fE '' SE) (fZ '' SZ)).trans
    (Nat.add_le_add_right ((Set.ncard_union_le (fC '' SC ∪ fS '' SS) (fE '' SE)).trans
      (Nat.add_le_add_right (Set.ncard_union_le (fC '' SC) (fS '' SS)) _)) _)
  have hC : (fC '' SC).ncard ≤
      (F.circle.centres ∩ {j | x ∈ tsupport (F.circle.cutoff j)}).ncard :=
    (Set.ncard_image_le).trans (Set.Finite.ncard_subtype_le_of_imp L.circle.finite_centres
      (p := fun y => x ∈ tsupport (L.circle.cutoff y))
      (q := fun y => x ∈ tsupport (L.circle.cutoff y)) fun _ _ hy => hy)
  have hS : (fS '' SS).ncard ≤
      (F.slim.centres ∩ {j | x ∈ tsupport (F.slim.cutoff j)}).ncard :=
    (Set.ncard_image_le).trans (Set.Finite.ncard_subtype_le_of_imp L.slim.finite_centres
      (p := fun y => x ∈ tsupport (L.slim.cutoff y))
      (q := fun y => x ∈ tsupport (L.slim.cutoff y)) fun _ _ hy => hy)
  have hE : (fE '' SE).ncard ≤
      (F.edgeB.centres ∩ {j | x ∈ tsupport (F.edgeB.cutoff j)}).ncard :=
    (Set.ncard_image_le).trans (Set.Finite.ncard_subtype_le_of_imp L.edgeB.finite_centres
      (p := fun y => x ∈ tsupport (L.edgeB.cutoff y))
      (q := fun y => x ∈ tsupport (L.edgeB.cutoff y)) fun _ _ hy => hy)
  have hZc : (fZ '' SZ).ncard ≤ (zeroMeetingListOn F.zero x 10).ncard := by
    refine (Set.ncard_image_le).trans ?_
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine Set.ncard_le_ncard ?_ (F.zero.finite_centres.subset fun _ hk => hk.choose)
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨(Set.Finite.mem_toFinset _).mp i.2, x, hi, hx⟩
  have hlpa := pointwise_le F hΛ hΔ hLΛ hLmax x
  have hzero := zero_list_le_one F hΛ hΔ hLΛ he hT x (ℓ := 10) (by norm_num) (by nlinarith)
  omega

open Classical in
theorem cgp_active_edge_card_le
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (x : X) :
    ((Finset.univ.filter fun i : F.edgeB.finite_centres.toFinset =>
        x ∈ tsupport (F.edgeB.cutoff i)).card : ℝ) ≤ supportCountBound := by
  have hcard : (Finset.univ.filter fun i : F.edgeB.finite_centres.toFinset =>
      x ∈ tsupport (F.edgeB.cutoff i)).card ≤
        (F.edgeB.centres ∩ {j | x ∈ tsupport (F.edgeB.cutoff j)}).ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    simp only [Finset.mem_univ, true_and]
    exact Set.Finite.ncard_subtype_le_of_imp F.edgeB.finite_centres
      (p := fun y => x ∈ tsupport (F.edgeB.cutoff y))
      (q := fun y => x ∈ tsupport (F.edgeB.cutoff y)) fun _ _ hy => hy
  have hlpa := pointwise_le F hΛ hΔ hLΛ hLmax x
  have h : (Finset.univ.filter fun i : F.edgeB.finite_centres.toFinset =>
      x ∈ tsupport (F.edgeB.cutoff i)).card ≤ supportCountBound := by omega
  exact_mod_cast h

theorem norm_mvfderiv_globalBlockMap_le_of_localChartAtlas
    (F : BoundaryLocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz U₁ U₂ Ue₁ Ue₂ oM)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : σs ∈ Icc (0 : ℝ) 1)
    (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1) (x : X)
    (v : TangentSpace 𝓘(ℝ, E3) x) :
    ‖mvfderiv 𝓘(ℝ, E3) (globalBlockMap F.toLocalChartFamilyWithEdgeFamilyOn F.zero) x v‖ ≤
      1000 * ((supportCountBound : ℝ) + 2) * cgpProfileBound ^ 2 * Real.sqrt (g.inner x v v) := by
  have hP1 := cgpProfileBound_spec.1
  have hν : 0 ≤ Real.sqrt (g.inner x v v) := Real.sqrt_nonneg _
  have hΔ0 : 0 < Δ := by linarith
  have hΔΛ : 100 * Δ * Λ ≤ 1 / 100 := by nlinarith
  have hΛ1 : Λ ≤ 1 := by nlinarith
  set L := F.toLocalChartFamilyWithEdgeFamilyOn with hL
  set Z := F.zero with hZ
  have hmargin : ∀ j ∈ L.edgeB.centres,
      tsupport (L.edgeB.cutoff j) ⊆ ball j (100 * Δ * ρ j) := fun _ hj =>
    (L.tsupport_edgeB_cutoff_subset hΛ hΔ0 hμ hτ hΔΛ hj).2.2
  have hF : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²))
      (DifferentialGeometry.Geometry.Metric.blockMap (blockRadius L Z) (blockCutoff L Z) (blockCoord L Z)) x :=
    (contMDiff_cgpGlobalMap_family L Z hΛ hΔ0 hμ hτ hΔΛ (by linarith) x).mdifferentiableAt
      (by simp)
  have hN0 : (0 : ℝ) ≤ supportCountBound := Nat.cast_nonneg _
  have hρE : scaleBlockTag L Z ≠ edgeMarkerBlockTag L Z := by simp
  have hscale := global_scaleBlock_budget L Z hΛ x v
  have hEblock : x ∈ tsupport (blockCutoff L Z (edgeMarkerBlockTag L Z)) →
      ‖mvfderiv 𝓘(ℝ, E3) (fun y => DifferentialGeometry.Geometry.Metric.blockMap (blockRadius L Z) (blockCutoff L Z)
        (blockCoord L Z) y (edgeMarkerBlockTag L Z)) x v‖ ≤
        500 * ((supportCountBound : ℝ) + 1) * cgpProfileBound ^ 2 *
          Real.sqrt (g.inner x v v) := by
    intro hx
    refine (global_edgeMarker_block_budget L Z hΔ hΛ hΔΛ hσc hγc hmargin hx v).trans
      (mul_le_mul_of_nonneg_right ?_ hν)
    have hn := cgp_active_edge_card_le F hΛ hΔ hLΛ hLmax x
    have hP2 : 0 ≤ cgpProfileBound ^ 2 := sq_nonneg _
    gcongr
  have hblock : ∀ i, i ≠ scaleBlockTag L Z → i ≠ edgeMarkerBlockTag L Z →
      x ∈ tsupport (blockCutoff L Z i) →
      ‖mvfderiv 𝓘(ℝ, E3) (fun y => DifferentialGeometry.Geometry.Metric.blockMap (blockRadius L Z) (blockCutoff L Z)
        (blockCoord L Z) y i) x v‖ ≤
        (2 + 80 * cgpProfileBound) * Real.sqrt (g.inner x v v) := fun i h1 h2 hx =>
    global_remainingBlock_budget L Z hΔ hσs hσc hγc hεr (by linarith) hmargin i h1 h2
      hx v
  have hcount := active_blockTag_excluding_scale_and_edge_ncard_le_supportBound_add_one F hΛ hΔ hLΛ hLmax he hT x
  have h := DifferentialGeometry.Geometry.Metric.norm_mvfderiv_blockMap_le_of_two_distinguished (R := blockRadius L Z)
    (ζ := blockCutoff L Z) (η := blockCoord L Z) hF v hν _ _ hρE hscale hEblock hblock
    hcount
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hν)
  have hB0 : (0 : ℝ) ≤ 2 + 80 * cgpProfileBound := by linarith
  have hcast : (((supportCountBound + 1 : ℕ) : ℝ)) = (supportCountBound : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  exact early_derivative_constant hN0 hP1 hΛ hΛ1 hB0 le_rfl (by positivity) le_rfl

end BFRZ

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

namespace BoundarySupplyCore

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    W g δn n B oM)

theorem norm_mvfderiv_interiorMapOn_le (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (he : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : σs ∈ Icc (0 : ℝ) 1) (hσc : σc ∈ Icc (0 : ℝ) 1)
    (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1) (x : W.pieceInterior ⊤)
    (u : TangentSpace 𝓘(ℝ, E3) x) :
    ‖mvfderiv 𝓘(ℝ, E3) S.interiorMapOn x u‖ ≤
      1000 * ((supportCountBound : ℝ) + 2) * cgpProfileBound ^ 2 *
        Real.sqrt (S.completion.metric.inner x u u) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  rw [S.interiorMapOn_eq_cgpGlobalMap]
  exact norm_mvfderiv_globalBlockMap_le_of_localChartAtlas S.family hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσc hγc hεr x u

end BoundarySupplyCore

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

namespace BoundarySupplyCore

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    W g δn n B oM)

theorem four_lt_distanceToBoundary_of_mem_tsupport_slot (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ)
    (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V)
    (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10) {t : S.IntTag}
    (ht : t ≠ S.scaleTag) {x : W.pieceInterior ⊤}
    (hx : x ∈ tsupport (fun y => S.interiorMapOn y t)) :
    ENNReal.ofReal 4 < distanceToBoundary W g x.val := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  have hK0 := DifferentialGeometry.Geometry.Collapse.BoundarySupplyCore.baseConstant_le_augmentedConstant hΔ hV hβ1 hb
  rcases t with j | j | j | i | bb
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    have hj1 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
      (S.family.circle.centres_subset hj).1
    have htr := S.transportBall j.1 hj1
    have hrj := S.rho_pos j.1
    have hxs : x ∈ Metric.ball j.1 (200 * S.rho j.1) :=
      S.family.circle.tsupport_subset_ball j.1 hj
        (DifferentialGeometry.Topology.tsupport_smul_prod_subset (fun _ => S.rho j.1) (S.family.circle.cutoff j.1)
          (S.family.circle.coord j.1) hx)
    exact four_lt_distanceToBoundary_of_transport g S.completion.metric
      (by nlinarith) (by nlinarith) htr.1 htr.2 hj1 hxs
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    have hj1 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
      (S.family.slim.centres_subset hj).1
    have htr := S.transportBall j.1 hj1
    have hrj := S.rho_pos j.1
    have hpos := mul_pos hΔ hrj
    have hS : tsupport (S.family.slim.cutoff j.1) ⊆
        Metric.ball j.1 (10 ^ 6 * Δ * S.rho j.1) :=
      (S.family.slim.tsupport_cutoff_subset j.1).trans
        (closedBall_subset_ball (by nlinarith))
    have hxs : x ∈ Metric.ball j.1 (10 ^ 6 * Δ * S.rho j.1) :=
      hS (DifferentialGeometry.Topology.tsupport_smul_prod_subset (fun _ => S.rho j.1) (S.family.slim.cutoff j.1)
        (fun y => planeAxis ((S.family.slim.centre j.1 hj).coord y)) hx)
    exact four_lt_distanceToBoundary_of_transport g S.completion.metric
      (by nlinarith) (by nlinarith) htr.1 htr.2 hj1 hxs
  · have hj := (Set.Finite.mem_toFinset _).mp j.2
    have hj2 : ENNReal.ofReal 20 < distanceToBoundary W g j.1 :=
      S.family.edgeB.centres_subset hj
    have hj1 : ENNReal.ofReal 10 < distanceToBoundary W g j.1 :=
      lt_trans (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by norm_num, by norm_num⟩) hj2
    have htr := S.transportBall j.1 hj1
    have hrj := S.rho_pos j.1
    have hpos := mul_pos hΔ hrj
    have hS := (S.family.tsupport_edgeB_cutoff_subset hΛ hΔ hμ hτ hΔΛ hj).2.2
    have hxs : x ∈ Metric.ball j.1 (100 * Δ * S.rho j.1) :=
      hS (DifferentialGeometry.Topology.tsupport_smul_prod_subset (fun _ => S.rho j.1) (S.family.edgeB.cutoff j.1)
        (fun y => planeAxis (S.family.edgeB.coord j.1 y)) hx)
    exact four_lt_distanceToBoundary_of_transport g S.completion.metric
      (by nlinarith) (by nlinarith) htr.1 htr.2 hj1 hxs
  · have hi := (Set.Finite.mem_toFinset _).mp i.2
    have hi1 : ENNReal.ofReal 10 < distanceToBoundary W g i.1 :=
      S.family.zero.centres_subset hi
    have hI := S.transportZeroBallMetrics i.1 hi
    have hcen := S.family.zero.zero_center i.1 hi
    have hr := (S.family.zero.zero i.1 hi).radius_pos
    have hspec := (S.family.zero.zero i.1 hi).radial_spec.2.2.2.2.2.2.2.2.2.2.2
    have hts := hspec.choose_spec.2.2.2.2.2.1
    have hball : tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((S.family.zero.zero i.1 hi).radial y)) ⊆
        Metric.ball i.1 (S.family.zero.zero i.1 hi).radius := by
      intro y hy
      have h := (hts hy).2
      have h' : ((S.family.zero.zero i.1 hi).radius)⁻¹ *
          dist y (S.family.zero.zero i.1 hi).center < 9 / 10 + e := h
      rw [hcen, inv_mul_lt_iff₀ hr] at h'
      rw [Metric.mem_ball]
      nlinarith
    have hxs : x ∈ Metric.ball i.1 (S.family.zero.zero i.1 hi).radius :=
      hball (DifferentialGeometry.Topology.tsupport_smul_prod_subset (fun _ => (S.family.zero.zero i.1 hi).radius)
        (fun y => Calculus.annularCutoff Calculus.cutoffProfile
          ((S.family.zero.zero i.1 hi).radial y))
        (fun y => planeAxis ((S.family.zero.zero i.1 hi).radial y)) hx)
    exact four_lt_distanceToBoundary_of_transport g S.completion.metric
      (by linarith) (by linarith) hI.1 hI.2 hi1 hxs
  · cases bb
    · exact absurd rfl ht
    · have h : ENNReal.ofReal 10 < distanceToBoundary W g x :=
        S.family.tsupport_edgeBMarker_subset_region hΛ hΔ hμ hτ hΔΛ
          ((DifferentialGeometry.Topology.tsupport_smul_prod_subset (fun y : W.pieceInterior ⊤ => S.rho y)
            S.family.edgeBMarker
            (fun y => planeAxis (S.family.edgeBHeight y))) hx)
      exact lt_trans (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by norm_num, by norm_num⟩) h

theorem intSlotW_eventuallyEq_zero (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (he : e ≤ 1 / 10) {t : S.IntTag} (ht : t ≠ S.scaleTag) {p : W.Carrier}
    (hp : distanceToBoundary W g p < ENNReal.ofReal 4) :
    S.intSlotW t =ᶠ[𝓝 p] fun _ => 0 := by
  have hO : ∀ᶠ y in 𝓝 p, distanceToBoundary W g y < ENNReal.ofReal 4 :=
    upperSemicontinuous_distanceToBoundary W g p _ hp
  filter_upwards [hO] with y hy
  simp only [intSlotW, ht, ↓reduceIte]
  by_cases hyr : ∃ x : W.pieceInterior ⊤, x.val = y
  · obtain ⟨x, rfl⟩ := hyr
    rw [Subtype.val_injective.extend_apply]
    have hx : x ∉ tsupport (fun z => S.interiorMapOn z t) := fun hx =>
      (lt_irrefl _) (hy.trans
        (S.four_lt_distanceToBoundary_of_mem_tsupport_slot hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he
          ht hx))
    exact image_eq_zero_of_notMem_tsupport (f := fun z => S.interiorMapOn z t) hx
  · rw [Function.extend_apply' _ _ _ hyr]
    rfl

theorem norm_mvfderiv_interiorMapW_le_of_lt_four (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ)
    (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V)
    (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10) {p : W.Carrier}
    (hp : distanceToBoundary W g p < ENNReal.ofReal 4) (v : TangentSpace W.model p) :
    ‖mvfderiv W.model S.interiorMapW p v‖ ≤ Λ * Real.sqrt (g.inner p v v) := by
  have hF : MDifferentiableAt W.model 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
      S.interiorMapW p :=
    (S.contMDiff_interiorMapW hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he p).mdifferentiableAt (by simp)
  have hcomp : ∀ t, mvfderiv W.model S.interiorMapW p v t =
      mvfderiv W.model (S.intSlotW t) p v := fun t =>
    DifferentialGeometry.Analysis.mvfderiv_piLp_apply hF v t
  have hzero : ∀ t, t ≠ S.scaleTag → mvfderiv W.model S.interiorMapW p v t = 0 := by
    intro t ht
    rw [hcomp]
    rw [DifferentialGeometry.Analysis.mvfderiv_apply,
      (S.intSlotW_eventuallyEq_zero hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he ht hp).mfderiv_eq,
      mfderiv_const]
    rfl
  let L0 : ℝ →L[ℝ] WithLp 2 (ℝ² × ℝ) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ² ℝ).symm : (ℝ² × ℝ) →L[ℝ] WithLp 2 (ℝ² × ℝ)).comp
      (ContinuousLinearMap.inr ℝ ℝ² ℝ)
  have hρd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) S.rho p :=
    (S.scale_spec.1 p).mdifferentiableAt (by simp)
  have hscale : mvfderiv W.model S.interiorMapW p v S.scaleTag =
      WithLp.toLp 2 ((0 : ℝ²), mvfderiv W.model S.rho p v) := by
    rw [hcomp]
    have hfun : S.intSlotW S.scaleTag = fun y => L0 (S.rho y) := by
      funext y
      unfold intSlotW
      split_ifs with h
      · rfl
      · exact absurd rfl h
    rw [hfun]
    exact DifferentialGeometry.Analysis.mvfderiv_clm_comp L0 hρd v
  have hsq : ‖mvfderiv W.model S.interiorMapW p v‖ ^ 2 =
      |mvfderiv W.model S.rho p v| ^ 2 := by
    have hnorm : ‖(WithLp.toLp 2 ((0 : ℝ²), mvfderiv W.model S.rho p v) :
        WithLp 2 (ℝ² × ℝ))‖ = |mvfderiv W.model S.rho p v| := by
      rw [WithLp.prod_norm_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single S.scaleTag
      (fun t _ ht => by rw [hzero t ht, norm_zero]; ring) (by simp), hscale, hnorm]
  have hnorm : ‖mvfderiv W.model S.interiorMapW p v‖ = |mvfderiv W.model S.rho p v| :=
    (pow_left_inj₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).mp hsq
  rw [hnorm]
  exact abs_mvfderiv_le_of_lipschitz_riemannianEDistOf g
    ((S.scale_spec.1 p).of_le (by exact_mod_cast le_top)) hΛ Filter.univ_mem
    (fun x _ y _ => S.scale_spec.2.1 x y) v

theorem norm_mvfderiv_interiorMapW_le_of_four_le (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ)
    (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V)
    (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10) (hΔ1 : 1 ≤ Δ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he40 : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : σs ∈ Icc (0 : ℝ) 1)
    (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1)
    {p : W.Carrier} (hp : ENNReal.ofReal 4 ≤ distanceToBoundary W g p)
    (v : TangentSpace W.model p) :
    ‖mvfderiv W.model S.interiorMapW p v‖ ≤
      1000 * ((supportCountBound : ℝ) + 2) * cgpProfileBound ^ 2 * Real.sqrt (g.inner p v v) := by
  have hpos : 0 < distanceToBoundary W g p :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hp
  have hint := mem_interior_of_distanceToBoundary_pos W g hpos
  have hmem : p ∈ W.pieceInterior ⊤ := by
    rw [← SetLike.mem_coe, DifferentialGeometry.Geometry.Boundary.coe_pieceInterior_top]
    exact hint
  obtain ⟨x, rfl⟩ : ∃ x : W.pieceInterior ⊤, x.val = p := ⟨⟨p, hmem⟩, rfl⟩
  obtain ⟨u, rfl⟩ := ((Comparison.Volume.BishopGromovBoundaryBuffer.isLocalDiffeomorph_pieceInterior_val W ⊤).mfderivToContinuousLinearEquiv
    (by simp) x).surjective v
  have hcoe : ((Comparison.Volume.BishopGromovBoundaryBuffer.isLocalDiffeomorph_pieceInterior_val W ⊤).mfderivToContinuousLinearEquiv
      (by simp) x) u = mfderiv 𝓘(ℝ, E3) W.model Subtype.val x u := rfl
  rw [hcoe]
  have heq : ∀ y : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g y →
      S.completion.metric.inner y = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner y := fun y hy =>
    S.completion.inner_eq_on_agree y (S.completion.far_subset_agree hy)
  have hF0 := S.contMDiff_interiorMapW hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he
  have hF := (hF0 x.val).mdifferentiableAt (by simp)
  have hD := mvfderiv_comp_val W S.interiorMapW x hF u
  have hfun : (fun y : W.pieceInterior ⊤ => S.interiorMapW y) = S.interiorMapOn :=
    funext S.interiorMapW_val
  have hD2 := (congrArg (fun f => mvfderiv 𝓘(ℝ, E3) f x u) hfun).symm.trans hD
  rw [← hD2, inner_mfderiv_val W g S.completion.metric heq x hp u u]
  exact S.norm_mvfderiv_interiorMapOn_le hΛ hΔ1 hμ hτ hLΛ hLmax he40 hT hσs hσc hγc hεr x u

theorem norm_mvfderiv_interiorMapW_le (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (he : e ≤ 1 / 10) (hΔ1 : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (he40 : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : σs ∈ Icc (0 : ℝ) 1) (hσc : σc ∈ Icc (0 : ℝ) 1)
    (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1) (p : W.Carrier)
    (v : TangentSpace W.model p) :
    ‖mvfderiv W.model S.interiorMapW p v‖ ≤
      1000 * ((supportCountBound : ℝ) + 2) * cgpProfileBound ^ 2 * Real.sqrt (g.inner p v v) := by
  by_cases hp : ENNReal.ofReal 4 ≤ distanceToBoundary W g p
  · exact S.norm_mvfderiv_interiorMapW_le_of_four_le hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he hΔ1 hLΛ
      hLmax he40 hT hσs hσc hγc hεr hp v
  · push Not at hp
    refine (S.norm_mvfderiv_interiorMapW_le_of_lt_four hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he hp
      v).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have hP1 := cgpProfileBound_spec.1
    have hP2 : 1 ≤ cgpProfileBound ^ 2 := one_le_pow₀ hP1
    have hΛ1 : Λ ≤ 1 := by
      have hprod : Λ ≤ Δ * Λ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hΔ1 hΛ
      linarith only [hprod, hLΛ]
    have hN0 : (0 : ℝ) ≤ supportCountBound := Nat.cast_nonneg _
    have h2 : 2000 ≤ 1000 * ((supportCountBound : ℝ) + 2) := by linarith only [hN0]
    have hC : 0 ≤ 1000 * ((supportCountBound : ℝ) + 2) :=
      le_trans (by norm_num) h2
    have hCP : 1000 * ((supportCountBound : ℝ) + 2) ≤
        1000 * ((supportCountBound : ℝ) + 2) * cgpProfileBound ^ 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hP2 hC
    have h1 : 1 ≤ 1000 * ((supportCountBound : ℝ) + 2) := by linarith only [h2]
    exact hΛ1.trans (h1.trans hCP)

theorem norm_mvfderiv_boundaryOriginalMap_le
    (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10)
    (hΔ1 : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (he40 : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : σs ∈ Icc (0 : ℝ) 1) (hσc : σc ∈ Icc (0 : ℝ) 1)
    (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1)
    (hsep : S.SeparatedCollarZero) (p : W.Carrier) (v : TangentSpace W.model p) :
    ‖mvfderiv W.model S.boundaryOriginalMap p v‖ ≤
      boundaryDerivBound * Real.sqrt (g.inner p v v) := by
  have hν := Real.sqrt_nonneg (g.inner p v v)
  have hP0 : 0 ≤ DifferentialGeometry.Geometry.Collapse.bmConst := by
    linarith only [one_le_bmConst]
  have hint := S.norm_mvfderiv_interiorMapW_le hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he hΔ1 hLΛ hLmax
    he40 hT hσs hσc hγc hεr p v
  have hdisj : ∀ i j : Fin S.boundaryCollar.cusp.count, i ≠ j →
      Disjoint ((S.boundaryCollar.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((S.boundaryCollar.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) := fun i j hij =>
    (hsep.1 i j hij).1
  have hbd := S.boundaryCollar.toBoundaryCollar.sum_norm_mvfderiv_block_le
    (cuspTolerance_le_thousandth _ _ _) hdisj norm_fderiv_boundaryBlock_le_bmConst p v
  have hF := S.contMDiff_interiorMapW hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he p
  have hB : ∀ bb, ContMDiffAt W.model 𝓘(ℝ, ℝ × ℝ) ∞ (S.boundaryCollar.toBoundaryCollar.block bb) p :=
    fun bb => S.boundaryCollar.toBoundaryCollar.contMDiff_block bb p
  have h := norm_mvfderiv_boundaryAugmentedMap_le (by simp) hF hB v hint hbd
  change ‖mvfderiv W.model (boundaryAugmentedMap S.interiorMapW
    S.boundaryCollar.toBoundaryCollar.block) p v‖ ≤ _
  refine h.trans ?_
  unfold boundaryDerivBound
  nlinarith only [mul_nonneg hP0 hν]

end BoundarySupplyCore

namespace BoundarySupply

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

theorem norm_mvfderiv_boundaryOriginalMap_le
    (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ
      W g δn n B oM)
    (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10)
    (hΔ1 : 1 ≤ Δ) (hLΛ : 1000000 * Δ * Λ < 1 / 100000)
    (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax) (he40 : e < 1 / 40)
    (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : σs ∈ Icc (0 : ℝ) 1) (hσc : σc ∈ Icc (0 : ℝ) 1)
    (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1)
    (hsep : ¬ S.toBoundarySupplyCore.LabelledWholeProduct) (p : W.Carrier)
    (v : TangentSpace W.model p) :
    ‖mvfderiv W.model S.toBoundarySupplyCore.boundaryOriginalMap p v‖ ≤
      boundaryDerivBound * Real.sqrt (g.inner p v v) :=
  S.toBoundarySupplyCore.norm_mvfderiv_boundaryOriginalMap_le hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he
    hΔ1 hLΛ hLmax he40 hT hσs hσc hγc hεr
    (S.toBoundarySupplyCore.labelledWholeProduct_or_separatedCollarZero.resolve_left hsep) p v

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse
