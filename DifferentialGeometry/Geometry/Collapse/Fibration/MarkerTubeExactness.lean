module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Analysis.InnerProductSpace.Projection
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.StagePlaneFullMarker

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

namespace StageChain

theorem eg_bounds {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P Kj Ξ Γ S eg c cw) : ∀ j, 0 ≤ eg j ∧ eg j < 1 / 100 := by
  obtain ⟨hnum, h0, hc0, hd0, -, -, a1, hc1, hd1, -, -, -, hc2, hd2⟩ := C.numbers
  have hb := gafCutoffConstant_nonneg
  have hL := one_le_gafDerivativeBound
  have hpos : ∀ j, 0 < Ξ j ∧ 0 < S j := fun j => ⟨(hnum j).1, (hnum j).2.1⟩
  have hc0p : 0 < c 0 := by
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 5 / 3) (hpos 0).1) (hpos 0).2
    linarith
  have hc1p : 0 < c 1 := by
    have u1 := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 5 / 3) (hpos 1).1) (hpos 1).2
    have u2 : 0 ≤ (1 + Ξ 1) * c 0 := mul_nonneg (by linarith [(hpos 1).1]) hc0p.le
    linarith
  intro j
  refine ⟨(hnum j).2.2.2, ?_⟩
  fin_cases j
  · have t1 : 0 ≤ 5 / 3 * Ξ 0 * S 0 * gafCutoffConstant * gafDerivativeBound :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hpos 0).1.le) (hpos 0).2.le) hb)
        (by linarith)
    have t2 : 0 ≤ Ξ 0 * gafDerivativeBound := mul_nonneg (hpos 0).1.le (by linarith)
    simp only [Fin.zero_eta, Fin.isValue]
    linarith
  · have t0 : 0 ≤ 5 / 3 * Ξ 1 * S 1 + (1 + Ξ 1) * c 0 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hpos 1).1.le) (hpos 1).2.le)
        (mul_nonneg (by linarith [(hpos 1).1]) hc0p.le)
    have t1 : 0 ≤ (5 / 3 * Ξ 1 * S 1 + (1 + Ξ 1) * c 0) * gafCutoffConstant *
        (gafDerivativeBound + c 0) :=
      mul_nonneg (mul_nonneg t0 hb) (by linarith)
    have t2 : 0 ≤ Ξ 1 * (gafDerivativeBound + c 0) := mul_nonneg (hpos 1).1.le (by linarith)
    simp only [Fin.mk_one, Fin.isValue]
    linarith
  · have t0 : 0 ≤ 5 / 3 * Ξ 2 * S 2 + (1 + Ξ 2) * c 1 :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hpos 2).1.le) (hpos 2).2.le)
        (mul_nonneg (by linarith [(hpos 2).1]) hc1p.le)
    have t1 : 0 ≤ (5 / 3 * Ξ 2 * S 2 + (1 + Ξ 2) * c 1) * gafCutoffConstant *
        (gafDerivativeBound + c 1) :=
      mul_nonneg (mul_nonneg t0 hb) (by linarith)
    have t2 : 0 ≤ Ξ 2 * (gafDerivativeBound + c 1) := mul_nonneg (hpos 2).1.le (by linarith)
    simp only [Fin.reduceFinMk, Fin.isValue]
    linarith

theorem marker_eq_on_tube_circle {vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (A : FirstStagePlanes P (Γ 0) (S 0) (eg 0)) (x₀ : X) (hsel : C.sel 0 = A.rsel x₀)
    (hplane : C.plane 0 = A.plane) (hSΞ : S 0 ≤ Ξ 0 / 10000)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (200 * ρ i.1))
    (hηp : ‖cgpCircleCoord P.toLocalChartFamily i.1 ((Set.Finite.mem_toFinset _).mp i.2) p‖ ≤ 7) :
    (∀ y ∈ gafCloud P.toLocalChartFamily P.zero 0,
      (closedBall y (80 * (Ξ 0)⁻¹ * (S 0 * ρ (C.sel 0 y))) ∩
        ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) p)
          (8 * (Ξ 0)⁻¹ * (S 0 * ρ (C.sel 0 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
              P.toLocalChartFamily P.zero 0) p))))).Nonempty →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) y = ρ i.1 ∧
        C.plane 0 y ≤ LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
            P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)) ∧
    ∀ z ∈ ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
        p)
        (S 0 * ρ (C.sel 0 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
            P.toLocalChartFamily P.zero 0) p))),
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) ((C.slot 0).map z) = ρ i.1 := by
  obtain ⟨hΛ, hΔ, -, -, hLΛ, -⟩ := C.std
  obtain ⟨heg0, heg⟩ := C.eg_bounds 0
  obtain ⟨hnum, -⟩ := C.numbers
  have hε : 0 < Ξ 0 := (hnum 0).1
  have hS : 0 < S 0 := (hnum 0).2.1
  have hFM : ∀ y ∈ gafCloud P.toLocalChartFamily P.zero 0,
      (closedBall y (80 * (Ξ 0)⁻¹ * (S 0 * ρ (C.sel 0 y))) ∩
        ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) p)
          (8 * (Ξ 0)⁻¹ * (S 0 * ρ (C.sel 0 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
              P.toLocalChartFamily P.zero 0) p))))).Nonempty →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) y = ρ i.1 ∧
        C.plane 0 y ≤ LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
            P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ) := by
    intro y hy hmeet
    rw [hsel] at hmeet
    rw [hplane]
    exact A.full_marker hΔ hΛ hLΛ heg0 heg hε hS.le hSΞ x₀ i hpi hηp rfl hy hmeet
  refine ⟨hFM, fun z hz => ?_⟩
  have hx : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) p ∈
      gafCloud P.toLocalChartFamily P.zero 0 :=
    ⟨p, (show p ∈ circleCloudSet P.toLocalChartFamily P.zero 7 from ⟨i, hpi, hηp⟩), rfl⟩
  have hloc := ((C.slot 0).bounds _ hx z hz).2.2.2
    (LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))ᗮ
    ((LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i)) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))ᗮ.starProjection
              (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0)
                  p))
    (fun y hy hmeet => by
      rw [hsel] at hmeet
      rw [hplane]
      obtain ⟨hvy, hpl⟩ := A.full_marker hΔ hΛ hLΛ heg0 heg hε hS.le hSΞ x₀ i hpi hηp rfl hy hmeet
      have hcutp : P.circle.cutoff i.1 p = 1 :=
        circle_cutoff_eq_one_of_coord_le P.toLocalChartFamilyE.toLocalChartFamilyQ P.zero i hpi
          (le_trans hηp (by norm_num))
      have hvx : cgpMarker P.toLocalChartFamily P.zero (.inl i)
          (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) p) =
            ρ i.1 := by
        rw [cgpMarker_projMap P.toLocalChartFamily P.zero
          (t := gafStageTags P.toLocalChartFamily P.zero 0) (Finset.mem_univ _)]
        change ρ i.1 * P.circle.cutoff i.1 p = ρ i.1
        rw [hcutp, mul_one]
      exact Submodule.starProjection_orthogonal_ker_eq_and_le_of_eq_of_le _ _ (hvy.trans hvx.symm) hpl)
  have hr : 0 < ρ (C.sel 0 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
      P.toLocalChartFamily P.zero 0) p)) := hρ _
  have hself := hFM _ hx ⟨_, mem_closedBall_self (by positivity), mem_ball_self (by positivity)⟩
  let v : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ :=
    blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpMarkerTag P.toLocalChartFamily P.zero (.inl i))
  exact (Submodule.apply_starProjection_orthogonal_ker v ((C.slot 0).map z)).symm.trans
    ((congrArg v hloc).trans ((Submodule.apply_starProjection_orthogonal_ker v _).trans hself.1))

theorem edge {vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (A : EdgeStagePlanes P (Γ 1) (S 1) (eg 1)) (x₀ : X) (hsel : C.sel 1 = A.rsel x₀)
    (hplane : C.plane 1 = A.plane) (hSΞ : S 1 ≤ Ξ 1 / 10000)
    (i : P.toLocalChartFamily.edge.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (100 * Δ * ρ i.1)) (hηp : |P.edge.coord i.1 p| ≤ 7 * Δ)
    (htp : cgpHeight P.toLocalChartFamily p ≤ 7 * Δ) :
    (∀ y ∈ gafCloud P.toLocalChartFamily P.zero 1,
      (closedBall y (80 * (Ξ 1)⁻¹ * (S 1 * ρ (C.sel 1 y))) ∩
        ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) p)
          (8 * (Ξ 1)⁻¹ * (S 1 * ρ (C.sel 1 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
              P.toLocalChartFamily P.zero 1) p))))).Nonempty →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i))) y = ρ i.1 ∧
        C.plane 1 y ≤ LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
            P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i))) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)) ∧
    ∀ z ∈ ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1)
        p)
        (S 1 * ρ (C.sel 1 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
            P.toLocalChartFamily P.zero 1) p))),
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i))) ((C.slot 1).map z) = ρ i.1 :=
              by
  obtain ⟨hΛ, hΔ, -, -, hLΛ, -⟩ := C.std
  obtain ⟨heg0, heg⟩ := C.eg_bounds 1
  obtain ⟨hnum, -⟩ := C.numbers
  have hε : 0 < Ξ 1 := (hnum 1).1
  have hS : 0 < S 1 := (hnum 1).2.1
  have hFM : ∀ y ∈ gafCloud P.toLocalChartFamily P.zero 1,
      (closedBall y (80 * (Ξ 1)⁻¹ * (S 1 * ρ (C.sel 1 y))) ∩
        ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) p)
          (8 * (Ξ 1)⁻¹ * (S 1 * ρ (C.sel 1 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
              P.toLocalChartFamily P.zero 1) p))))).Nonempty →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i))) y = ρ i.1 ∧
        C.plane 1 y ≤ LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
            P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i))) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ) := by
    intro y hy hmeet
    rw [hsel] at hmeet
    rw [hplane]
    exact A.full_marker hΔ hΛ hLΛ heg0 heg hε hS.le hSΞ x₀ i hpi hηp htp rfl hy hmeet
  refine ⟨hFM, fun z hz => ?_⟩
  have hx : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) p ∈
      gafCloud P.toLocalChartFamily P.zero 1 :=
    ⟨p, (show p ∈ edgeCloudSet P.toLocalChartFamily 7 from ⟨i, hpi, hηp, htp⟩), rfl⟩
  let v : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ :=
    blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr i)))
  have hvalue : |v ((C.slot 1).map z) - ρ i.1| ≤ 0 :=
    ((C.slot 1).mean _ hx z hz v
      (fun y hy hmeet => (hFM y hy hmeet).2) (ρ i.1) 0
      (fun y hy hmeet => by
        rw [show v y = ρ i.1 from (hFM y hy hmeet).1, sub_self, abs_zero])).1
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hvalue)

theorem slim {vs ζ Λz : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (A : SlimStagePlanes P (Γ 2) (S 2) (eg 2)) (x₀ : X) (hsel : C.sel 2 = A.rsel x₀)
    (hplane : C.plane 2 = A.plane) (hSΞ : S 2 ≤ Ξ 2 / 10000)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {p : X}
    (hpi : p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1))
    (hηp : |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤ 7 * (10 ^ 5 * Δ)) :
    (∀ y ∈ gafCloud P.toLocalChartFamily P.zero 2,
      (closedBall y (80 * (Ξ 2)⁻¹ * (S 2 * ρ (C.sel 2 y))) ∩
        ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) p)
          (8 * (Ξ 2)⁻¹ * (S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
              P.toLocalChartFamily P.zero 2) p))))).Nonempty →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i))) y = ρ i.1 ∧
        C.plane 2 y ≤ LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
            P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i))) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)) ∧
    ∀ z ∈ ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2)
        p)
        (S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
            P.toLocalChartFamily P.zero 2) p))),
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i))) ((C.slot 2).map z) = ρ i.1 :=
              by
  obtain ⟨hΛ, hΔ, -, -, hLΛ, -⟩ := C.std
  obtain ⟨heg0, heg⟩ := C.eg_bounds 2
  obtain ⟨hnum, -⟩ := C.numbers
  have hε : 0 < Ξ 2 := (hnum 2).1
  have hS : 0 < S 2 := (hnum 2).2.1
  have hFM : ∀ y ∈ gafCloud P.toLocalChartFamily P.zero 2,
      (closedBall y (80 * (Ξ 2)⁻¹ * (S 2 * ρ (C.sel 2 y))) ∩
        ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) p)
          (8 * (Ξ 2)⁻¹ * (S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
              P.toLocalChartFamily P.zero 2) p))))).Nonempty →
      blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i))) y = ρ i.1 ∧
        C.plane 2 y ≤ LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
            P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i))) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ) := by
    intro y hy hmeet
    rw [hsel] at hmeet
    rw [hplane]
    exact A.full_marker hΔ hΛ hLΛ heg0 heg hε hS.le hSΞ x₀ i hpi hηp rfl hy hmeet
  refine ⟨hFM, fun z hz => ?_⟩
  have hx : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) p ∈
      gafCloud P.toLocalChartFamily P.zero 2 :=
    ⟨p, (show p ∈ slimCloudSet P.toLocalChartFamily 7 from ⟨i, hpi, by linarith⟩), rfl⟩
  have hloc := ((C.slot 2).bounds _ hx z hz).2.2.2
    (LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i))) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))ᗮ
    ((LinearMap.ker ((blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i))) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ))ᗮ.starProjection
              (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2)
                  p))
    (fun y hy hmeet => by
      rw [hsel] at hmeet
      rw [hplane]
      obtain ⟨hvy, hpl⟩ := A.full_marker hΔ hΛ hLΛ heg0 heg hε hS.le hSΞ x₀ i hpi hηp rfl hy hmeet
      have hi := (Set.Finite.mem_toFinset _).mp i.2
      have hcutp : P.slim.cutoff i.1 p = 1 := by
        rw [slimFamily_cutoff_eq P.toLocalChartFamily hi]
        exact SlimCentre.cutoff_eq_one_of_abs_coord_le _ hpi (by linarith)
      have hvx : cgpMarker P.toLocalChartFamily P.zero (.inr (.inl i))
          (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) p) =
            ρ i.1 := by
        rw [cgpMarker_projMap P.toLocalChartFamily P.zero
          (t := gafStageTags P.toLocalChartFamily P.zero 2)
          (slim_marker_mem_cgpSlimProjectionTags P.toLocalChartFamily P.zero i)]
        change ρ i.1 * P.slim.cutoff i.1 p = ρ i.1
        rw [hcutp, mul_one]
      exact Submodule.starProjection_orthogonal_ker_eq_and_le_of_eq_of_le _ _ (hvy.trans hvx.symm) hpl)
  have hr : 0 < ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
      P.toLocalChartFamily P.zero 2) p)) := hρ _
  have hself := hFM _ hx ⟨_, mem_closedBall_self (by positivity), mem_ball_self (by positivity)⟩
  let v : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ :=
    blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl i)))
  exact (Submodule.apply_starProjection_orthogonal_ker v ((C.slot 2).map z)).symm.trans
    ((congrArg v hloc).trans ((Submodule.apply_starProjection_orthogonal_ker v _).trans hself.1))

end StageChain

theorem family_slot_marker {vs ζ Λz : ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (x₀ : X)
    (A₁ : EdgeStagePlanes P.toLocalChartFamilyWithZeroCurvatureAndEdgeSections (Γ 1) (S 1) (eg 1))
    (A₂ : SlimStagePlanes P.toLocalChartFamilyWithZeroCurvatureAndEdgeSections (Γ 2) (S 2) (eg 2))
    (hsel₁ : C.sel 1 = A₁.rsel x₀) (hplane₁ : C.plane 1 = A₁.plane)
    (hsel₂ : C.sel 2 = A₂.rsel x₀) (hplane₂ : C.plane 2 = A₂.plane)
    (hSΞ₁ : S 1 ≤ Ξ 1 / 10000) (hSΞ₂ : S 2 ≤ Ξ 2 / 10000) {p : X} :
    (∀ i : P.toLocalChartFamily.edge.finite_centres.toFinset,
      p ∈ ball i.1 (100 * Δ * ρ i.1) → |P.edge.coord i.1 p| ≤ 7 * Δ →
      cgpHeight P.toLocalChartFamily p ≤ 7 * Δ →
      ∀ z ∈ ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero
          1) p) (S 1 * ρ (C.sel 1 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
              P.toLocalChartFamily P.zero 1) p))),
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inr (.inl
            i))) ((C.slot 1).map z) = ρ i.1) ∧
    ∀ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
      p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1) →
      |(P.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤ 7 * (10 ^ 5 * Δ) →
      ∀ z ∈ ball (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero
          2) p) (S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero (gafStageTags
              P.toLocalChartFamily P.zero 2) p))),
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
            ((C.slot 2).map z) = ρ i.1 :=
  ⟨fun i hpi hηp htp => (StageChain.edge (P := P.toLocalChartFamilyWithZeroCurvatureAndEdgeSections) C A₁ x₀ hsel₁
      hplane₁ hSΞ₁ i hpi hηp htp).2,
    fun i hpi hηp => (StageChain.slim (P := P.toLocalChartFamilyWithZeroCurvatureAndEdgeSections) C A₂ x₀ hsel₂
      hplane₂ hSΞ₂ i hpi hηp).2⟩

end DifferentialGeometry.Geometry.Collapse
