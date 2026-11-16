module

public import DifferentialGeometry.Analysis.LinearAlgebra.RankTwoSurjective
public import DifferentialGeometry.Geometry.Collapse.EdgeDisk.HeightQuotient
public import DifferentialGeometry.Analysis.Calculus.Derivative.QuotientDifference
public import DifferentialGeometry.Geometry.Fibration.EdgeBufferCollar
public import DifferentialGeometry.Geometry.Fibration.EdgeScaleBounds
public import DifferentialGeometry.Geometry.Fibration.StageChainEdpBlocks
public import DifferentialGeometry.Analysis.Normed.Euclidean

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

local instance instMetricN_EDPEh
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN_EDPEh
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC_EDPEh
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem StageChain.edge_height
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz}
    (C : StageChain L.toLocalChartAtlas Kj Ξ Γ S eg c cw) (hcw : 0 ≤ cw 0)
    (hSΞ : S 0 ≤ Ξ 0 / 10000) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) {j : X} (hj : j ∈ L.edge.centres) :
    let κ := 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ
    let t : X → ℝ := fun z => L.edge.smoothing z / ρ z
    let A : X → ℝ := fun z => EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector L.toLocalChartFamily L.zero (C.E z))
    let Tq : X → ℝ := fun z => A z / C.scale z
    50 * (c 2 + κ * Δ) < 1 / 1000 ∧
    (∀ p ∈ ball j (100 * Δ * ρ j), |L.edge.coord j p| < 5 * Δ → 3 / 10 * Δ ≤ t p →
      t p < 5 * Δ → |Tq p - t p| < 50 * (c 2 + κ * Δ)) ∧
    ∀ p ∈ ball j (100 * Δ * ρ j), |L.edge.coord j p| < 5 * Δ → 3 / 10 * Δ < t p →
      t p < 5 * Δ → ∀ W : TangentSpace 𝓘(ℝ, E3) p, (ρ j)⁻¹ ^ 2 * g.inner p W W = 1 →
        |mvfderiv 𝓘(ℝ, E3) Tq p W - mvfderiv 𝓘(ℝ, E3) t p W| < 50 * (c 2 + κ * Δ) := by
  intro κ t A Tq
  obtain ⟨hΛ, hΔ, -, -, hLΛ, -⟩ := C.std
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  obtain ⟨hc0, hc01, hc12⟩ := C.accuracy_order
  have hc2 : 0 < c 2 := lt_trans hc0 (lt_trans hc01 hc12)
  obtain ⟨hC100, hsd⟩ := C.scale_bounds hcw hSΞ
  have hκ : 0 ≤ κ := by
    have : 0 ≤ 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) := by
      linarith only [hC100]
    exact mul_nonneg this hΛ
  have hΛκ : Λ ≤ κ := by
    have h := mul_le_mul_of_nonneg_right hC100 hΛ
    change Λ ≤ 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ
    linarith only [h, hΛ]
  have hrj := hρ j
  have inputs : ∀ p ∈ ball j (100 * Δ * ρ j), |L.edge.coord j p| < 5 * Δ → 3 / 10 * Δ ≤ t p →
      t p < 5 * Δ →
      99 / 100 < ρ p / ρ j ∧ |C.scale p / ρ j - ρ p / ρ j| ≤ κ * (ρ p / ρ j) ∧
        |A p / ρ j - L.edge.smoothing p / ρ j| < c 2 * (ρ p / ρ j) ∧
        0 ≤ L.edge.smoothing p / ρ j / (ρ p / ρ j) ∧
        L.edge.smoothing p / ρ j / (ρ p / ρ j) < 5 * Δ ∧
        A p / ρ j / (C.scale p / ρ j) = Tq p ∧
        L.edge.smoothing p / ρ j / (ρ p / ρ j) = t p := by
    intro p hp hη ht3 ht5
    have hrp := hρ p
    have hsp := (C.scale_pos p).2
    have hq := scale_ratio_ball L.toLocalChartAtlas hΛ hp
    have hz := edgeMarker_eq_one L.toLocalChartAtlas hΔ0 hj hp
      (by linarith only [hη, hΔ0]) ht3 (by linarith only [ht5, hΔ0])
    have hAv := (C.heightAxis_value p).1
    rw [hz, one_mul] at hAv
    have htp : t p = L.edge.smoothing p / ρ p := rfl
    have hFt : L.edge.smoothing p / ρ j / (ρ p / ρ j) = t p := by
      rw [htp]
      field_simp [hrj.ne', hrp.ne']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hFt⟩
    · have := (abs_le.mp hq).1
      nlinarith only [this, hLΛ]
    · have h := (hsd p).2.1
      rw [← sub_div, abs_div, abs_of_pos hrj, div_le_iff₀ hrj]
      calc |C.scale p - ρ p| ≤ κ * ρ p := h
        _ = κ * (ρ p / ρ j) * ρ j := by field_simp [hrj.ne']
    · rw [← sub_div, abs_div, abs_of_pos hrj, div_lt_iff₀ hrj]
      calc |A p - L.edge.smoothing p| < c 2 * ρ p := hAv
        _ = c 2 * (ρ p / ρ j) * ρ j := by field_simp [hrj.ne']
    · rw [hFt, htp]
      exact div_nonneg (L.edge.smoothing_nonneg p) hrp.le
    · rw [hFt]
      exact ht5
    · change A p / ρ j / (C.scale p / ρ j) = A p / C.scale p
      field_simp [hrj.ne', hsp.ne']
  have hϑ' : κ * Δ < 1 / 1000000 := hϑ
  refine ⟨by linarith only [hc, hϑ'], fun p hp hη ht3 ht5 => ?_,
    fun p hp hη ht3 ht5 W hW => ?_⟩
  · obtain ⟨hq, hS, hB, ht0, ht, hT, hFt⟩ := inputs p hp hη ht3 ht5
    have h := EdgeDisk.edgeHeight_quotient_value_lt hq hS hB ht0 ht hΔ hκ hϑ'
    rw [hT, hFt] at h
    have : 0 ≤ κ * Δ := mul_nonneg hκ hΔ0.le
    linarith only [h, this, hc2]
  · obtain ⟨hq, hS, hB, ht0, ht, hT, hFt⟩ := inputs p hp hη ht3.le ht5
    have hrp := hρ p
    have hsp := (C.scale_pos p).2
    obtain ⟨hAsm, hssm, -, -, -⟩ := C.contMDiff_height_scale_and_normalized_coordinates
    obtain ⟨Hd, hHd, -, -, hband, -⟩ := C.derivative
    have hgW : g.inner p W W = ρ j ^ 2 := by
      have hr2 : 0 < ρ j ^ 2 := by positivity
      field_simp [hrj.ne'] at hW
      linarith only [hW]
    have hsqrt : Real.sqrt (g.inner p W W) = ρ j := by rw [hgW, Real.sqrt_sq hrj.le]
    have hAd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) A p := (hAsm p).mdifferentiableAt (by simp)
    have hsd' : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) C.scale p :=
      (hssm p).mdifferentiableAt (by simp)
    have htd : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ t p :=
      L.edge.contMDiffAt_height_of_collar hj hp (by linarith only [hη, hΔ0])
        (by linarith only [ht3, hΔ0]) (by linarith only [ht5, hΔ0])
    have hρd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ρ p :=
      (L.contMDiff_scale p).mdifferentiableAt (by simp)
    have hFfun : L.edge.smoothing = fun y => t y * ρ y := funext fun y => by
      have := hρ y
      change L.edge.smoothing y = L.edge.smoothing y / ρ y * ρ y
      field_simp [(hρ y).ne']
    have hFd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) L.edge.smoothing p := by
      rw [hFfun]
      exact (htd.mdifferentiableAt (by simp)).mul hρd
    have hdT : mvfderiv 𝓘(ℝ, E3) Tq p W = (C.scale p)⁻¹ * mvfderiv 𝓘(ℝ, E3) A p W -
        A p * (C.scale p ^ 2)⁻¹ * mvfderiv 𝓘(ℝ, E3) C.scale p W :=
      mvfderiv_div_apply hAd hsd' hsp.ne' W
    have hdt : mvfderiv 𝓘(ℝ, E3) t p W = (ρ p)⁻¹ * mvfderiv 𝓘(ℝ, E3) L.edge.smoothing p W -
        L.edge.smoothing p * (ρ p ^ 2)⁻¹ * mvfderiv 𝓘(ℝ, E3) ρ p W :=
      mvfderiv_div_apply hFd hρd hrp.ne' W
    have b1 : |mvfderiv 𝓘(ℝ, E3) C.scale p W| ≤ κ * ρ j := by
      have h := (hsd p).2.2.1 W
      rw [hsqrt] at h
      exact h
    have b2 : |mvfderiv 𝓘(ℝ, E3) ρ p W| ≤ Λ * ρ j := by
      have h := abs_mvfderiv_scale_le L.toLocalChartAtlas hΛ p W
      rw [hsqrt] at h
      exact h
    have hjF : j ∈ L.edge.finite_centres.toFinset := (Set.Finite.mem_toFinset _).mpr hj
    have b3 : |mvfderiv 𝓘(ℝ, E3) A p W - mvfderiv 𝓘(ℝ, E3) L.edge.smoothing p W| ≤
        Hd * ρ j := by
      have h := hband ⟨j, hjF⟩ p hp (by linarith only [hη, hΔ0]) ht3
        (by linarith only [ht5, hΔ0]) W
      rw [hsqrt] at h
      exact h
    have b4 : |mvfderiv 𝓘(ℝ, E3) L.edge.smoothing p W| ≤ (1 + ε) * ρ j := by
      have h := Geodesic.abs_mvfderiv_le_of_lipschitzWith_riemannianEDistOf g hmetric
        (by linarith only [hε0]) L.edge.lipschitz_smoothing hFd W
      rw [hsqrt] at h
      exact h
    have k := EdgeDisk.edgeHeight_quotient_deriv_lt (V := ℝ)
      (dp := mvfderiv 𝓘(ℝ, E3) L.edge.smoothing p W / ρ j)
      (dq := mvfderiv 𝓘(ℝ, E3) ρ p W / ρ j) (dS := mvfderiv 𝓘(ℝ, E3) C.scale p W / ρ j)
      (dB := mvfderiv 𝓘(ℝ, E3) A p W / ρ j) hq hS hB ht0 ht hΔ hκ hϑ' hc ?_ ?_ ?_ ?_
    · rw [Real.norm_eq_abs] at k
      have heq : (C.scale p / ρ j)⁻¹ * (mvfderiv 𝓘(ℝ, E3) A p W / ρ j -
          mvfderiv 𝓘(ℝ, E3) L.edge.smoothing p W / ρ j) +
          ((C.scale p / ρ j)⁻¹ - (ρ p / ρ j)⁻¹) * (mvfderiv 𝓘(ℝ, E3) L.edge.smoothing p W / ρ j) -
          (A p / ρ j / (C.scale p / ρ j) / (C.scale p / ρ j)) *
            (mvfderiv 𝓘(ℝ, E3) C.scale p W / ρ j) +
          (L.edge.smoothing p / ρ j / (ρ p / ρ j) / (ρ p / ρ j)) *
            (mvfderiv 𝓘(ℝ, E3) ρ p W / ρ j) =
          mvfderiv 𝓘(ℝ, E3) Tq p W - mvfderiv 𝓘(ℝ, E3) t p W := by
        rw [hdT, hdt]
        field_simp [hrj.ne', hrp.ne', hsp.ne']
        ring
      simp only [smul_eq_mul] at k
      rw [heq] at k
      have : 0 ≤ κ * Δ := mul_nonneg hκ hΔ0.le
      linarith only [k, this, hc2]
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos hrj, div_le_iff₀ hrj]
      exact b1
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos hrj, div_le_iff₀ hrj]
      exact b2.trans (mul_le_mul_of_nonneg_right hΛκ hrj.le)
    · rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hrj, div_lt_iff₀ hrj]
      exact lt_of_le_of_lt b3 (mul_lt_mul_of_pos_right hHd hrj)
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos hrj, div_lt_iff₀ hrj]
      exact lt_of_le_of_lt b4 (mul_lt_mul_of_pos_right (by linarith only [hε]) hrj)

theorem norm_le_abs_add_abs (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ≤ |v 0| + |v 1| := by
  simpa only [Fin.sum_univ_two] using
    DifferentialGeometry.Analysis.EuclideanSpace.norm_le_sum_abs (n := 2) v

section Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem mvfderiv_homotopyPair {f₁ f₂ h₁ h₂ : M → ℝ} {x : M} (τ : ℝ)
    (hf₁ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f₁ x) (hf₂ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f₂ x)
    (hh₁ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ h₁ x) (hh₂ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ h₂ x)
    (W : TangentSpace I x) :
    mvfderiv I (Comparison.Toponogov.edgeReferenceCoordinates ![fun z => (1 - τ) * f₁ z + τ * h₁ z,
        fun z => (1 - τ) * f₂ z + τ * h₂ z]) x W =
      (1 - τ) • mvfderiv I (Comparison.Toponogov.edgeReferenceCoordinates ![f₁, f₂]) x W +
        τ • mvfderiv I (Comparison.Toponogov.edgeReferenceCoordinates ![h₁, h₂]) x W := by
  have hc : ∀ (f h : M → ℝ), ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ h x →
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z => (1 - τ) * f z + τ * h z) x := fun f h hf hh =>
    (contMDiffAt_const.mul hf).add (contMDiffAt_const.mul hh)
  have hd : ∀ (f h : M → ℝ), ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ h x →
      mvfderiv I (fun z => (1 - τ) * f z + τ * h z) x W =
        (1 - τ) * mvfderiv I f x W + τ * mvfderiv I h x W := fun f h hf hh => by
    have hf' := hf.mdifferentiableAt (by simp)
    have hh' := hh.mdifferentiableAt (by simp)
    have hf'' : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => (1 - τ) * f z) x :=
      (contMDiffAt_const.mul hf).mdifferentiableAt (by simp)
    have hh'' : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => τ * h z) x :=
      (contMDiffAt_const.mul hh).mdifferentiableAt (by simp)
    rw [mvfderiv_fun_add hf'' hh'', add_apply, DifferentialGeometry.mvfderiv_const_mul _ _ hf',
      DifferentialGeometry.mvfderiv_const_mul _ _ hh']
    rfl
  have hA : ∀ k, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (![fun z => (1 - τ) * f₁ z + τ * h₁ z,
      fun z => (1 - τ) * f₂ z + τ * h₂ z] k) x := fun k => by
    fin_cases k
    · exact hc f₁ h₁ hf₁ hh₁
    · exact hc f₂ h₂ hf₂ hh₂
  have hF : ∀ k, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (![f₁, f₂] k) x := fun k => by
    fin_cases k
    · exact hf₁
    · exact hf₂
  have hH : ∀ k, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (![h₁, h₂] k) x := fun k => by
    fin_cases k
    · exact hh₁
    · exact hh₂
  ext k
  rw [Comparison.Toponogov.edgeReferenceCoordinates_derivative hA W k, PiLp.add_apply, PiLp.smul_apply,
    PiLp.smul_apply, Comparison.Toponogov.edgeReferenceCoordinates_derivative hF W k,
    Comparison.Toponogov.edgeReferenceCoordinates_derivative hH W k]
  fin_cases k
  · exact hd f₁ h₁ hf₁ hh₁
  · exact hd f₂ h₂ hf₂ hh₂

end Pair

theorem StageChain.edge_homotopy_conorm
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz}
    (C : StageChain L.toLocalChartAtlas Kj Ξ Γ S eg c cw) (hcw : 0 ≤ cw 0)
    (hSΞ : S 0 ≤ Ξ 0 / 10000) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) {j : X} (hj : j ∈ L.edge.centres) :
    let κ := 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ
    let jF : L.edge.finite_centres.toFinset := ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩
    let η := L.edge.coord j
    let t : X → ℝ := fun z => L.edge.smoothing z / ρ z
    let H₀ := edgeRowHeight Δ L.edge.smoothing ρ
    let A : X → ℝ := fun z => EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector L.toLocalChartFamily L.zero (C.E z))
    let Tq : X → ℝ := fun z => A z / C.scale z
    let gq : X → ℝ := fun z => EuclideanSpace.proj (0 : Fin 2)
      (gafEdgeVector L.toLocalChartFamily L.zero jF (C.E z)) / ρ j
    c 2 + 50 * (c 2 + κ * Δ) < 1 / 500 ∧
    ∀ p ∈ ball j (100 * Δ * ρ j), |η p| < 5 * Δ → 39 / 10 * Δ < t p → t p < 41 / 10 * Δ →
      ∀ θ ∈ Icc (0 : ℝ) 1, ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 →
        ∃ W : TangentSpace 𝓘(ℝ, E3) p, g.inner p W W = ρ j ^ 2 ∧
          9 / 10 - (c 2 + 50 * (c 2 + κ * Δ)) < inner ℝ (mvfderiv 𝓘(ℝ, E3)
            (Comparison.Toponogov.edgeReferenceCoordinates ![fun z => (1 - θ) * η z + θ * gq z,
              fun z => (1 - θ) * H₀ z + θ * Tq z]) p W) ξ := by
  intro κ jF η t H₀ A Tq gq
  obtain ⟨hΛ, hΔ, -⟩ := C.std
  have hΔ0 : 0 < Δ := by linarith
  have hEH := C.edge_height hcw hSΞ hc hϑ hε0 hε hj
  obtain ⟨hhs, -, hEHd⟩ := hEH
  refine ⟨by linarith, fun p hp hη ht1 ht2 θ hθ ξ hξ => ?_⟩
  have hrj := hρ j
  obtain ⟨-, hco⟩ := L.edge.collar_conorm_phys hγc hγc1 hβc1 hΔ0 hj hp hη ht1 ht2
  obtain ⟨hev, hD, -, -⟩ := L.edge.collar_height_conorm hγc hγc1 hβc1 hΔ0 hj hp hη ht1 ht2
  obtain ⟨-, -, -, hT, hg⟩ := C.contMDiff_height_scale_and_normalized_coordinates
  obtain ⟨Hd, hHd, -, -, -, hedge⟩ := C.derivative
  have hηc : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ η p :=
    (L.edge.contMDiffOn_coord hj).contMDiffAt (isOpen_ball.mem_nhds hp)
  have htc : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ t p :=
    L.edge.contMDiffAt_height_of_collar hj hp (by linarith) (by linarith) (by linarith)
  have hHc : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ H₀ p := htc.congr_of_eventuallyEq hev
  have hgc : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ gq p := hg jF p
  have hTc : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ Tq p := hT p
  have hpair : ∀ W : TangentSpace 𝓘(ℝ, E3) p,
      mvfderiv 𝓘(ℝ, E3) (Comparison.Toponogov.edgeReferenceCoordinates ![fun z => (1 - θ) * η z + θ * gq z,
        fun z => (1 - θ) * H₀ z + θ * Tq z]) p W =
      (1 - θ) • mvfderiv 𝓘(ℝ, E3) (Comparison.Toponogov.edgeReferenceCoordinates ![η, t]) p W +
        θ • mvfderiv 𝓘(ℝ, E3) (Comparison.Toponogov.edgeReferenceCoordinates ![gq, Tq]) p W := fun W => by
    rw [mvfderiv_homotopyPair θ hηc hHc hgc hTc W]
    change _ = (1 - θ) • mvfderiv 𝓘(ℝ, E3)
      (Comparison.Toponogov.edgeReferenceCoordinates ![L.edge.coord j, fun z => L.edge.smoothing z / ρ z]) p W + _
    rw [← hD]
  have hFc : ∀ k, ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (![η, t] k) p := fun k => by
    fin_cases k
    · exact hηc
    · exact htc
  have hGc : ∀ k, ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (![gq, Tq] k) p := fun k => by
    fin_cases k
    · exact hgc
    · exact hTc
  have hab : ∀ W ∈ {W : TangentSpace 𝓘(ℝ, E3) p | g.inner p W W = ρ j ^ 2},
      ‖mvfderiv 𝓘(ℝ, E3) (Comparison.Toponogov.edgeReferenceCoordinates ![gq, Tq]) p W -
        mvfderiv 𝓘(ℝ, E3) (Comparison.Toponogov.edgeReferenceCoordinates ![η, t]) p W‖ ≤
        c 2 + 50 * (c 2 + κ * Δ) := by
    intro W hW
    have hW' : g.inner p W W = ρ j ^ 2 := hW
    have hunit : (ρ j)⁻¹ ^ 2 * g.inner p W W = 1 := by
      rw [hW']
      field_simp
    refine (norm_le_abs_add_abs _).trans ?_
    rw [PiLp.sub_apply, PiLp.sub_apply, Comparison.Toponogov.edgeReferenceCoordinates_derivative hGc W 0,
      Comparison.Toponogov.edgeReferenceCoordinates_derivative hFc W 0, Comparison.Toponogov.edgeReferenceCoordinates_derivative hGc W 1,
      Comparison.Toponogov.edgeReferenceCoordinates_derivative hFc W 1]
    have h0 := hedge jF p hp (by linarith) (by linarith) W
    rw [hunit, Real.sqrt_one, mul_one] at h0
    have h1 := hEHd p hp hη (by linarith) (by linarith) W hunit
    change |mvfderiv 𝓘(ℝ, E3) gq p W - mvfderiv 𝓘(ℝ, E3) η p W| +
      |mvfderiv 𝓘(ℝ, E3) Tq p W - mvfderiv 𝓘(ℝ, E3) t p W| ≤ c 2 + 50 * (c 2 + κ * Δ)
    linarith
  have ha : ∀ ξ' : EuclideanSpace ℝ (Fin 2), ‖ξ'‖ = 1 →
      ∃ W ∈ {W : TangentSpace 𝓘(ℝ, E3) p | g.inner p W W = ρ j ^ 2},
        9 / 10 < inner ℝ (mvfderiv 𝓘(ℝ, E3) (Comparison.Toponogov.edgeReferenceCoordinates ![η, t]) p W) ξ' :=
    fun ξ' hξ' => by
      obtain ⟨W, hW, -, h9⟩ := hco ξ' hξ'
      exact ⟨W, hW, h9⟩
  obtain ⟨W, hW, hlt⟩ :=
    DifferentialGeometry.Analysis.conorm_homotopy _ _ _ ha hab hθ.1 hθ.2 ξ hξ
  exact ⟨W, hW, by rw [hpair W]; exact hlt⟩

theorem StageChain.edge_trace
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz}
    (C : StageChain L.toLocalChartAtlas Kj Ξ Γ S eg c cw) (hcw : 0 ≤ cw 0)
    (hSΞ : S 0 ≤ Ξ 0 / 10000) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) {j : X} (hj : j ∈ L.edge.centres) :
    let κ := 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ
    let jF : L.edge.finite_centres.toFinset := ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩
    let η := L.edge.coord j
    let t : X → ℝ := fun z => L.edge.smoothing z / ρ z
    let H₀ := edgeRowHeight Δ L.edge.smoothing ρ
    let A : X → ℝ := fun z => EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector L.toLocalChartFamily L.zero (C.E z))
    let Tq : X → ℝ := fun z => A z / C.scale z
    let gq : X → ℝ := fun z => EuclideanSpace.proj (0 : Fin 2)
      (gafEdgeVector L.toLocalChartFamily L.zero jF (C.E z)) / ρ j
    ∀ θ ∈ Icc (0 : ℝ) 1, ∀ p ∈ ball j (100 * Δ * ρ j), |η p| < 5 * Δ → t p < 5 * Δ →
      ∀ a : ℝ, |a| < 4 * Δ → (1 - θ) * η p + θ * gq p = a →
        (1 - θ) * H₀ p + θ * Tq p ≤ 4 * Δ →
        |η p| < 401 / 100 * Δ ∧ t p < 401 / 100 * Δ ∧
          ((1 - θ) * H₀ p + θ * Tq p = 4 * Δ →
            |t p - 4 * Δ| < 50 * (c 2 + κ * Δ) ∧ 39 / 10 * Δ < t p ∧ t p < 41 / 10 * Δ) := by
  intro κ jF η t H₀ A Tq gq θ hθ p hp hη ht5 a ha hfib hH
  obtain ⟨hΛ, hΔ, -⟩ := C.std
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  obtain ⟨hhs, hEHv, -⟩ := C.edge_height hcw hSΞ hc hϑ hε0 hε hj
  obtain ⟨-, hlow, -⟩ := C.low_branch hc
  obtain ⟨hc0, hc01, hc12⟩ := C.accuracy_order
  have hκ0 : 0 ≤ κ * Δ := by
    have hκ : 0 ≤ κ := by
      obtain ⟨hnum, -⟩ := C.numbers
      have hS0 : 0 < S 0 := (hnum 0).2.1
      have h1 := one_le_gafDerivativeBound
      have h2 := gafCutoffConstant_nonneg
      have h3 : 0 ≤ 1 * cw 0 / S 0 := div_nonneg (by linarith only [hcw]) hS0.le
      have : 0 ≤ 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) := by
        positivity
      exact mul_nonneg this hΛ
    exact mul_nonneg hκ hΔ0.le
  have hgη := ((C.edgeAxis_value jF p).2 hp (by linarith only [hη, hΔ0])
    (by linarith only [ht5, hΔ0])).2
  change |gq p - η p| < 5 / 4 * c 2 at hgη
  have hθ0 := hθ.1
  have hθ1 := hθ.2
  have hηa : η p - a = θ * (η p - gq p) := by rw [← hfib]; ring
  have hηa' : |η p - a| ≤ |gq p - η p| := by
    rw [hηa, abs_mul, abs_of_nonneg hθ0, abs_sub_comm]
    calc θ * |gq p - η p| ≤ 1 * |gq p - η p| :=
          mul_le_mul_of_nonneg_right hθ1 (abs_nonneg _)
      _ = |gq p - η p| := one_mul _
  have hη401 : |η p| < 401 / 100 * Δ := by
    have := abs_sub_abs_le_abs_sub (η p) a
    linarith only [this, hηa', hgη, ha, hc, hΔ]
  have ht0 : 0 ≤ t p := div_nonneg (L.edge.smoothing_nonneg p) (hρ p).le
  have hlowT : t p ≤ 2 * Δ → Tq p < 2 * Δ + 50 * (c 2 + κ * Δ) := fun h2 => by
    rcases lt_or_ge (t p) (3 / 10 * Δ) with h3 | h3
    · have := hlow p h3
      linarith only [this, hκ0, hc0, hc01, hc12, hΔ0]
    · have := hEHv p hp hη h3 ht5
      have := (abs_lt.mp this).2
      linarith only [this, h2]
  have hH₀2 : t p ≤ 2 * Δ → H₀ p ≤ 2 * Δ := fun h2 => edgeRowHeight_le_two hΔ0 h2
  have hH₀t : 2 * Δ ≤ t p → H₀ p = t p := fun h2 => edgeRowHeight_eq_self hΔ0 h2
  have hhigh : 2 * Δ < t p → |Tq p - t p| < 50 * (c 2 + κ * Δ) := fun h2 =>
    hEHv p hp hη (by linarith only [h2, hΔ0]) ht5
  refine ⟨hη401, ?_, fun hrim => ?_⟩
  · rcases le_or_gt (t p) (2 * Δ) with h2 | h2
    · linarith only [h2, hΔ0]
    · have hE := hhigh h2
      rw [hH₀t h2.le] at hH
      have hle : t p - 4 * Δ ≤ θ * (t p - Tq p) := by linarith only [hH]
      have hθT : θ * (t p - Tq p) ≤ |Tq p - t p| := by
        rw [← abs_sub_comm]
        calc θ * (t p - Tq p) ≤ θ * |t p - Tq p| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hθ0
          _ ≤ 1 * |t p - Tq p| := mul_le_mul_of_nonneg_right hθ1 (abs_nonneg _)
          _ = |t p - Tq p| := one_mul _
      linarith only [hle, hθT, hE, hhs, hΔ]
  · have h2 : 2 * Δ < t p := by
      by_contra hcon
      rw [not_lt] at hcon
      have hA := hH₀2 hcon
      have hB := hlowT hcon
      have hsum : (1 - θ) * H₀ p + θ * Tq p < 4 * Δ := by
        have e1 : (1 - θ) * H₀ p ≤ (1 - θ) * (2 * Δ) :=
          mul_le_mul_of_nonneg_left hA (by linarith only [hθ1])
        have e2 : θ * Tq p ≤ θ * (2 * Δ + 50 * (c 2 + κ * Δ)) :=
          mul_le_mul_of_nonneg_left hB.le hθ0
        nlinarith only [e1, e2, hθ0, hθ1, hhs, hΔ]
      linarith only [hsum, hrim]
    have hE := hhigh h2
    rw [hH₀t h2.le] at hrim
    have heq : t p - 4 * Δ = θ * (t p - Tq p) := by linarith only [hrim]
    have hθT : |θ * (t p - Tq p)| ≤ |Tq p - t p| := by
      rw [abs_mul, abs_of_nonneg hθ0, abs_sub_comm]
      calc θ * |Tq p - t p| ≤ 1 * |Tq p - t p| :=
            mul_le_mul_of_nonneg_right hθ1 (abs_nonneg _)
        _ = |Tq p - t p| := one_mul _
    have hfin : |t p - 4 * Δ| < 50 * (c 2 + κ * Δ) := by
      rw [heq]
      exact lt_of_le_of_lt hθT hE
    refine ⟨hfin, ?_, ?_⟩
    · have := (abs_lt.mp hfin).1
      linarith only [this, hhs, hΔ]
    · have := (abs_lt.mp hfin).2
      linarith only [this, hhs, hΔ]

theorem StageChain.edge_vertical_rank
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz}
    (C : StageChain L.toLocalChartAtlas Kj Ξ Γ S eg c cw) (hcw : 0 ≤ cw 0)
    (hSΞ : S 0 ≤ Ξ 0 / 10000) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) {j : X} (hj : j ∈ L.edge.centres) :
    let κ := 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ
    let jF : L.edge.finite_centres.toFinset := ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩
    let η := L.edge.coord j
    let t : X → ℝ := fun z => L.edge.smoothing z / ρ z
    let A : X → ℝ := fun z => EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector L.toLocalChartFamily L.zero (C.E z))
    let Tq : X → ℝ := fun z => A z / C.scale z
    let gq : X → ℝ := fun z => EuclideanSpace.proj (0 : Fin 2)
      (gafEdgeVector L.toLocalChartFamily L.zero jF (C.E z)) / ρ j
    ∀ p ∈ ball j (100 * Δ * ρ j), |η p| < 5 * Δ → t p < 5 * Δ → |gq p| < 4 * Δ →
      Tq p = 4 * Δ →
      |η p| < 401 / 100 * Δ ∧ |t p - 4 * Δ| < 50 * (c 2 + κ * Δ) ∧
        50 * (c 2 + κ * Δ) < 1 / 1000 ∧
        Function.Surjective (mvfderiv 𝓘(ℝ, E3) (Comparison.Toponogov.edgeReferenceCoordinates ![gq, Tq]) p) ∧
        ∀ (bf : ℝ → ℝ) (bd : ℝ), HasDerivAt bf bd (gq p) → bd ≠ 0 →
          Function.Surjective (fun W : TangentSpace 𝓘(ℝ, E3) p =>
            (mvfderiv 𝓘(ℝ, E3) (fun z => bf (gq z)) p W, mvfderiv 𝓘(ℝ, E3) Tq p W)) := by
  intro κ jF η t A Tq gq p hp hη ht5 hga hT4
  have htr := C.edge_trace hcw hSΞ hc hϑ hε0 hε hj 1 ⟨zero_le_one, le_rfl⟩ p hp hη ht5
    (gq p) hga (by ring) (by rw [sub_self, zero_mul, zero_add, one_mul]; exact le_of_eq hT4)
  obtain ⟨hη401, -, hrim⟩ := htr
  obtain ⟨hband, ht1, ht2⟩ := hrim (by rw [sub_self, zero_mul, zero_add, one_mul]; exact hT4)
  obtain ⟨hhs, -, -⟩ := C.edge_height hcw hSΞ hc hϑ hε0 hε hj
  obtain ⟨hsmall, hco⟩ := C.edge_homotopy_conorm hcw hSΞ hc hϑ hε0 hε hγc hγc1 hβc1 hj
  have hco1 := hco p hp hη ht1 ht2 1 ⟨zero_le_one, le_rfl⟩
  have hfun : Comparison.Toponogov.edgeReferenceCoordinates ![fun z => (1 - 1) * η z + 1 * gq z,
      fun z => (1 - 1) * edgeRowHeight Δ L.edge.smoothing ρ z + 1 * Tq z] =
      Comparison.Toponogov.edgeReferenceCoordinates ![gq, Tq] := by
    congr 1
    funext k
    fin_cases k <;> funext z <;> simp
  rw [hfun] at hco1
  have hsurj : Function.Surjective (mvfderiv 𝓘(ℝ, E3) (Comparison.Toponogov.edgeReferenceCoordinates ![gq, Tq]) p) := by
    refine surjective_of_conorm_pos
      (mvfderiv 𝓘(ℝ, E3) (Comparison.Toponogov.edgeReferenceCoordinates ![gq, Tq]) p).toLinearMap (fun ξ hξ => ?_)
    obtain ⟨W, -, hW⟩ := hco1 ξ hξ
    refine ⟨W, ?_⟩
    change 0 < inner ℝ (mvfderiv 𝓘(ℝ, E3) (Comparison.Toponogov.edgeReferenceCoordinates ![gq, Tq]) p W) ξ
    linarith only [hW, hsmall]
  obtain ⟨-, -, -, hT, hg⟩ := C.contMDiff_height_scale_and_normalized_coordinates
  have hGc : ∀ k, ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (![gq, Tq] k) p := fun k => by
    fin_cases k
    · exact hg jF p
    · exact hT p
  have hpair : Function.Surjective (fun W : TangentSpace 𝓘(ℝ, E3) p =>
      (mvfderiv 𝓘(ℝ, E3) gq p W, mvfderiv 𝓘(ℝ, E3) Tq p W)) := by
    intro y
    obtain ⟨W, hW⟩ := hsurj (WithLp.toLp 2 ![y.1, y.2])
    refine ⟨W, ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hW
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hW
    simp only at h0 h1
    rw [Comparison.Toponogov.edgeReferenceCoordinates_derivative hGc W 0] at h0
    rw [Comparison.Toponogov.edgeReferenceCoordinates_derivative hGc W 1] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Prod.ext h0 h1
  refine ⟨hη401, hband, hhs, hsurj, fun bf bd hbf hbd => ?_⟩
  have hgd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) gq p := (hg jF p).mdifferentiableAt (by simp)
  have hs := LinearAlgebra.pair_surjective_smul_left (mvfderiv 𝓘(ℝ, E3) gq p).toLinearMap
    (mvfderiv 𝓘(ℝ, E3) Tq p).toLinearMap hbd hpair
  intro y
  obtain ⟨W, hW⟩ := hs y
  refine ⟨W, ?_⟩
  change (mvfderiv 𝓘(ℝ, E3) (fun z => bf (gq z)) p W, mvfderiv 𝓘(ℝ, E3) Tq p W) = y
  rw [mvfderiv_comp_hasDerivAt hgd hbf W]
  exact hW

end DifferentialGeometry.Geometry.Collapse
