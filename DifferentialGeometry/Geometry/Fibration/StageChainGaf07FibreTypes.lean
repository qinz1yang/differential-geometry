import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimFibreStandardTypeGaf07
import DifferentialGeometry.Geometry.Fibration.StageChainEGaf07Circle
import DifferentialGeometry.Geometry.Fibration.StageChainGaf07LevelSlim

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

theorem surjective_mfderiv_straightLine_restrict {M : Type*} [TopologicalSpace M]
    [ChartedSpace E3 M] (U : TopologicalSpace.Opens M) (η f : M → ℝ) (y : U) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hη : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) η y)
    (hf : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) f y) (ν : E3 → ℝ) {c K : ℝ} (hc : 0 ≤ c)
    (hcK : c * K < 1)
    (hR : ∃ R : ℝ →L[ℝ] E3, (show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) η y).comp R =
      ContinuousLinearMap.id ℝ ℝ ∧ ∀ w, ν (R w) ≤ K * ‖w‖)
    (hD : ∀ v : E3, ‖(show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) f y) v -
      (show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) η y) v‖ ≤ c * ν v) :
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z : U => (1 - τ) • η z + τ • f z) y) := by
  rw [DifferentialGeometry.mfderiv_restrict_open (fun x => (1 - τ) • η x + τ • f x) U y]
  have hd := (hη.hasMFDerivAt.const_smul (1 - τ)).add (hf.hasMFDerivAt.const_smul τ)
  rw [show (fun x => (1 - τ) • η x + τ • f x) = (1 - τ) • η + τ • f from rfl, hd.mfderiv]
  obtain ⟨R, hRid, hRn⟩ := hR
  set Dη : E3 →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) η y
  set Df : E3 →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) f y
  refine surjective_of_right_inverse_perturbation_nu Dη ((1 - τ) • Dη + τ • Df) R hRid ν
    hRn (fun v => ?_) hc hcK
  have hdiff : ((1 - τ) • Dη + τ • Df) v - Dη v = τ • (Df v - Dη v) := by
    have hap : ((1 - τ) • Dη + τ • Df) v = (1 - τ) • Dη v + τ • Df v := rfl
    rw [hap, sub_smul, one_smul, smul_sub]
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
  have h1 := hD v
  have h0 : 0 ≤ ‖Df v - Dη v‖ := norm_nonneg _
  calc τ * ‖Df v - Dη v‖ ≤ 1 * ‖Df v - Dη v‖ := mul_le_mul_of_nonneg_right hτ.2 h0
    _ ≤ c * ν v := by rw [one_mul]; exact h1

theorem nonempty_homeomorph_circleLevel_circle (P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs
    K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset)
    {a : ℝ²} (ha : ‖a‖ < 100) :
    Nonempty ({p | p ∈ ball i.1 (200 * ρ i.1) ∧
      cgpCoord P.toLocalChartFamily P.zero (.inl i) p = a} ≃ₜ Circle) := by
  have hj := (Set.Finite.mem_toFinset _).mp i.2
  have hr := hρ i.1
  have hc0 := P.circle.chart_center i.1 hj
  let c := P.circle.chart i.1 hj
  let mR : MetricSpace X := mX.rescale (ρ i.1)⁻¹ (inv_pos.mpr hr)
  have hc : c.center = i.1 := hc0
  have hz : a ∈ planeBallOpens 100 := mem_planeBallOpens_iff.mpr ha
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hmem : ∀ x : X, x ∈ @ball X mX.toPseudoMetricSpace i.1 (200 * ρ i.1) ↔
      x ∈ @ball X mR.toPseudoMetricSpace c.center 200 := by
    intro x
    rw [hc]
    exact (mem_ball_rescale_iff_FPRE (m := mX) hr (k := 200)).symm
  let _ := regularFiberChartedSpace (diskPreimageMap (ball c.center 200) isOpen_ball c.coord
      c.contMDiffOn_coord.continuousOn 100) ⟨a, hz⟩
    (contMDiff_diskPreimageMap isOpen_ball c.contMDiffOn_coord 100)
    (fun x _ ↦ surjective_mfderiv_diskPreimageMap isOpen_ball c.contMDiffOn_coord c.rank 100 x)
  obtain ⟨φ⟩ := c.nonempty_circle_diffeomorph hdim ⟨a, hz⟩
  refine ⟨Homeomorph.trans ?_ φ.toHomeomorph.symm⟩
  exact
    { toFun := fun p => ⟨⟨p.1, (hmem p.1).mp p.2.1, by
          change c.coord p.1 ∈ ball (0 : ℝ²) 100
          have h2 : c.coord p.1 = a := p.2.2
          rw [h2, mem_ball_zero_iff]
          exact ha⟩, Subtype.ext p.2.2⟩
      invFun := fun y => ⟨y.1.1, (hmem y.1.1).mpr y.1.2.1, congrArg Subtype.val y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) }

namespace Gaf02Chain

variable {P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem slim_gauge (C : Gaf02Chain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000) :
    ∃ H : ℝ, 0 ≤ H ∧ H < 1 / 1000 ∧
      ∀ (i : P.toLocalChartFamily.slim.finite_centres.toFinset), ∀ y ∈ gaf07SlimY P i,
        (∃ R : ℝ →L[ℝ] E3,
          (show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
            (P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord y).comp R =
              ContinuousLinearMap.id ℝ ℝ ∧
            ∀ w, Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner y (R w) (R w)) ≤ 4 / 3 * ‖w‖) ∧
        ∀ v : E3, ‖(show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (C.gaf07SlimCoord i) y) v -
          (show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
            (P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord y) v‖ ≤
          H * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner y v v) := by
  obtain ⟨-, hΔ1, -⟩ := C.std
  obtain ⟨H, hH, hder⟩ := C.slim_derivative
  refine ⟨max H 0, le_max_right _ _, max_lt (hH.trans hc) (by norm_num), fun i y hy => ⟨?_, ?_⟩⟩
  · have hj := (Set.Finite.mem_toFinset _).mp i.2
    set cc := P.slim.centre i.1 hj with hcc
    have hball : ball i.1 (1000000 * Δ * ρ i.1) = ball i.1 (10 ^ 6 * Δ * ρ i.1) := by norm_num
    have hyd : dist y i.1 < 91 / 100 * (10 ^ 6 * Δ) * ρ i.1 :=
      cc.dist_lt_of_abs_coord_le (hball ▸ hy.1) (by nlinarith [hy.2, abs_nonneg (cc.coord y)])
    obtain ⟨w, hw1, hw⟩ := cc.derivative hyd
    set d : ℝ := mvfderiv 𝓘(ℝ, E3) cc.coord y w with hd
    have hd0 : 0 < d := by linarith
    refine ⟨ContinuousLinearMap.toSpanSingleton ℝ (d⁻¹ • w), ?_, fun t => ?_⟩
    · refine ContinuousLinearMap.ext fun t => ?_
      change (mvfderiv 𝓘(ℝ, E3) cc.coord y) (t • d⁻¹ • w) = t
      rw [map_smul, map_smul, ← hd, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hd0.ne', mul_one]
    · change Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner y (t • d⁻¹ • w) (t • d⁻¹ • w)) ≤ 4 / 3 * ‖t‖
      have hsc : g.inner y (t • d⁻¹ • w) (t • d⁻¹ • w) = (t * d⁻¹) ^ 2 * g.inner y w w := by
        rw [smul_smul, map_smul, map_smul]
        simp only [smul_apply, smul_eq_mul]
        ring
      rw [hsc, show (ρ i.1)⁻¹ ^ 2 * ((t * d⁻¹) ^ 2 * g.inner y w w) =
        (t * d⁻¹) ^ 2 * ((ρ i.1)⁻¹ ^ 2 * g.inner y w w) by ring, hw1, mul_one,
        Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hd0), Real.norm_eq_abs]
      have h43 : d⁻¹ ≤ 4 / 3 := by
        rw [inv_le_comm₀ hd0 (by norm_num)]
        linarith
      calc |t| * d⁻¹ ≤ |t| * (4 / 3) := mul_le_mul_of_nonneg_left h43 (abs_nonneg t)
        _ = 4 / 3 * |t| := by ring
  · intro v
    rw [Real.norm_eq_abs]
    refine (hder i y hy.1 (by nlinarith [hy.2]) v).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)

end Gaf02Chain

namespace Gaf02ChainE

variable {vs ζ Λz : ℝ}
  {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem circle_whole_fibre_circle (C : Gaf02ChainE P Kj Ξ Γ S eg c cw)
    (hc : c 2 < 1 / 1000) (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
    (w : BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))
    (hW : w ∈ C.toChain.finalBase 0)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset)
    (hm : 9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)
      (.inl i) w)
    (hr : ‖blockVectorCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inl i) w‖ <
      4 * blockMarkerCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) (.inl i) w) :
    Nonempty ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection
      (C.toChain.E p)) ⁻¹' {w} ≃ₜ Circle) := by
  obtain ⟨ha, -, ⟨φ⟩, -⟩ := C.circle_whole_fibre hc hβ hd w hW i hm hr
  obtain ⟨ψ⟩ := nonempty_homeomorph_circleLevel_circle P.toLocalChartPackets i
    (a := (ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)
      (.inl i) w) (by linarith)
  have hset : {p | p ∈ gaf07CircleY P.toLocalChartPackets i ∧
      cgpCoord P.toLocalChartFamily P.zero (.inl i) p =
        (ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)
          (.inl i) w} =
      {p | p ∈ ball i.1 (200 * ρ i.1) ∧ cgpCoord P.toLocalChartFamily P.zero (.inl i) p =
        (ρ i.1)⁻¹ • blockVectorCLM (V := fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)
          (.inl i) w} := by
    ext p
    constructor
    · rintro ⟨⟨hp, -⟩, hpa⟩
      exact ⟨hp, hpa⟩
    · rintro ⟨hp, hpa⟩
      exact ⟨⟨hp, by rw [hpa]; linarith⟩, hpa⟩
  exact ⟨(φ.trans (Homeomorph.setCongr hset)).trans ψ⟩

end Gaf02ChainE

end DifferentialGeometry.Geometry.Collapse
