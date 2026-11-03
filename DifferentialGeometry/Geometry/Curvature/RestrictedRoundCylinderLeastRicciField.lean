module

public import DifferentialGeometry.Geometry.Curvature.RicciEigenpairUniqueness
public import DifferentialGeometry.Geometry.Curvature.SmoothRestrictedRoundCylinderLeastRicci
public import DifferentialGeometry.Geometry.Gradient.CylinderPerturbation

@[expose] public section

noncomputable section
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Curvature

theorem exists_smooth_least_ricci_field_on_restricted_roundCylinder
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    (O : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ))
    (g : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) O)
    {U : Set O} (hU : IsOpen U)
    (ε : ℝ) (hε : ε < 1 / 200000)
    (hsmall : ∀ x ∈ U, ∀ k : ℕ, k ≤ 2 →
      metricDerivNorm k g ((roundCylinderMetric (E := E) (n := 2)).restrictOpen O)
        ((roundCylinderMetric (E := E) (n := 2)).restrictOpen O) x ≤ ε) :
    ∃ (μ : O → ℝ)
      (w : ∀ x : O, TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x),
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ μ U ∧
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)).tangent ∞
        (fun x ↦ (⟨x, w x⟩ : TangentBundle ((𝓡 2).prod 𝓘(ℝ)) O)) U ∧
      ∀ x ∈ U, g.inner x (w x) (w x) = 1 ∧ ricciSharp g x (w x) = μ x • w x ∧
        (∀ z : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x,
          g.inner x z z = 1 → μ x ≤ ricciTensor g x z z) ∧
        |μ x| ≤ 5772 * ε ∧
        Module.End.eigenspace (ricciSharp g x).toLinearMap (μ x) = Submodule.span ℝ {w x} ∧
        0 < mvfderiv ((𝓡 2).prod 𝓘(ℝ)) (fun y : O ↦ (y : Metric.sphere (0 : E) 1 × ℝ).2) x (w x) ∧
        Real.sqrt (((roundCylinderMetric (E := E) (n := 2)).restrictOpen O).inner x
          (w x - restrictedCylinderAxis O x) (w x - restrictedCylinderAxis O x)) ≤ 92354 * ε := by
  classical
  let IC := (𝓡 2).prod 𝓘(ℝ)
  let P : ∀ x : O, TangentSpace IC x → Prop := fun x w =>
    ∃ μ : ℝ,
      g.inner x w w = 1 ∧ ricciSharp g x w = μ • w ∧
      (∀ z : TangentSpace IC x, g.inner x z z = 1 → μ ≤ ricciTensor g x z z) ∧
      |μ| ≤ 5772 * ε ∧
      Module.End.eigenspace (ricciSharp g x).toLinearMap μ = Submodule.span ℝ {w} ∧
      0 < mvfderiv IC (fun y : O => (y : Metric.sphere (0 : E) 1 × ℝ).2) x w ∧
      Real.sqrt (((roundCylinderMetric (E := E) (n := 2)).restrictOpen O).inner x
        (w - restrictedCylinderAxis O x) (w - restrictedCylinderAxis O x)) ≤ 92354 * ε
  have hlocal : ∀ x ∈ U, ∃ W : Set O, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∃ s : ∀ y : O, TangentSpace IC y,
        ContMDiffOn IC IC.tangent ∞
          (fun y => (⟨y, s y⟩ : TangentBundle IC O)) W ∧
        ∀ y ∈ W, P y (s y) := by
    intro x hx
    obtain ⟨W, hWo, hxW, hWU, μ, w, hμ, hw, hprop⟩ :=
      exists_smooth_least_ricci_direction_on_restricted_roundCylinder O g hU ε hε hsmall hx
    exact ⟨W, hWo, hxW, hWU, w, hw, fun y hy => ⟨μ y, hprop y hy⟩⟩
  have huniq : ∀ x, x ∈ U → ∀ ⦃v w : TangentSpace IC x⦄,
      P x v → P x w → v = w := by
    intro x _hx v w hv hw
    obtain ⟨μ, hμ⟩ := hv
    obtain ⟨ν, hν⟩ := hw
    exact (least_ricci_eigenpair_eq_of_positive_functional g x
      (mvfderiv IC (fun y : O => (y : Metric.sphere (0 : E) 1 × ℝ).2) x).toLinearMap
      μ ν v w hμ.1 hν.1 hμ.2.1 hν.2.1 hμ.2.2.1 hν.2.2.1
      hν.2.2.2.2.1 hμ.2.2.2.2.2.1 hν.2.2.2.2.2.1).2
  obtain ⟨w, hw, hwP⟩ := exists_contMDiffSection_on_open_of_locally_unique
    (I := IC) (F := EuclideanSpace ℝ (Fin 2) × ℝ)
    (V := TangentSpace IC) (U := U) (P := P) hlocal huniq
  let μ : O → ℝ := fun x =>
    if hx : x ∈ U then Classical.choose (hwP x hx) else 0
  have hμQ : ∀ x (hx : x ∈ U),
      g.inner x (w x) (w x) = 1 ∧ ricciSharp g x (w x) = μ x • w x ∧
      (∀ z : TangentSpace IC x, g.inner x z z = 1 → μ x ≤ ricciTensor g x z z) ∧
      |μ x| ≤ 5772 * ε ∧
      Module.End.eigenspace (ricciSharp g x).toLinearMap (μ x) = Submodule.span ℝ {w x} ∧
      0 < mvfderiv IC (fun y : O => (y : Metric.sphere (0 : E) 1 × ℝ).2) x (w x) ∧
      Real.sqrt (((roundCylinderMetric (E := E) (n := 2)).restrictOpen O).inner x
        (w x - restrictedCylinderAxis O x)
        (w x - restrictedCylinderAxis O x)) ≤ 92354 * ε := by
    intro x hx
    have h := hwP x hx
    simp only [μ, dite_eq_left hx, P] at h ⊢
    exact Classical.choose_spec h
  have hμ : ContMDiffOn IC 𝓘(ℝ) ∞ μ U := by
    intro x hx
    obtain ⟨W, hWo, hxW, hWU, μloc, wloc, hμloc, hwloc, hprop⟩ :=
      exists_smooth_least_ricci_direction_on_restricted_roundCylinder O g hU ε hε hsmall hx
    have hw_local : ∀ᶠ y in 𝓝 x, w y = wloc y := by
      filter_upwards [hWo.mem_nhds hxW] with y hy
      exact huniq y (hWU hy) (hwP y (hWU hy)) ⟨μloc y, hprop y hy⟩
    have hμ_local : ∀ᶠ y in 𝓝 x, μ y = μloc y := by
      filter_upwards [hWo.mem_nhds hxW] with y hy
      have hyU : y ∈ U := hWU hy
      have hw_y : w y = wloc y := huniq y hyU (hwP y hyU) ⟨μloc y, hprop y hy⟩
      have hμ_y := hμQ y hyU
      have hμl := hprop y hy
      rw [← hw_y] at hμl
      exact (least_ricci_eigenpair_eq_of_positive_functional g y
        (mvfderiv IC (fun z : O => (z : Metric.sphere (0 : E) 1 × ℝ).2) y).toLinearMap
        (μ y) (μloc y) (w y) (w y) hμ_y.1 hμl.1 hμ_y.2.1 hμl.2.1
        hμ_y.2.2.1 hμl.2.2.1 hμl.2.2.2.2.1
        hμ_y.2.2.2.2.2.1 hμl.2.2.2.2.2.1).1
    exact ((hμloc.contMDiffAt (hWo.mem_nhds hxW)).congr_of_eventuallyEq hμ_local).contMDiffWithinAt
  refine ⟨μ, w, hμ, hw, ?_⟩
  intro x hx
  exact hμQ x hx

theorem exists_smooth_least_ricci_field_close_to_gradient_on_restricted_roundCylinder
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    (O : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ))
    (g : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) O)
    {U : Set O} (hU : IsOpen U)
    (ε : ℝ) (hε : ε < 1 / 200000)
    (hsmall : ∀ x ∈ U, ∀ k : ℕ, k ≤ 2 →
      metricDerivNorm k g ((roundCylinderMetric (E := E) (n := 2)).restrictOpen O)
        ((roundCylinderMetric (E := E) (n := 2)).restrictOpen O) x ≤ ε) :
    ∃ (μ : O → ℝ)
      (w : ∀ x : O, TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x),
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ μ U ∧
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)).tangent ∞
        (fun x ↦ (⟨x, w x⟩ : TangentBundle ((𝓡 2).prod 𝓘(ℝ)) O)) U ∧
      ∀ x ∈ U, g.inner x (w x) (w x) = 1 ∧ ricciSharp g x (w x) = μ x • w x ∧
        (∀ z : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x,
          g.inner x z z = 1 → μ x ≤ ricciTensor g x z z) ∧
        |μ x| ≤ 5772 * ε ∧
        Module.End.eigenspace (ricciSharp g x).toLinearMap (μ x) = Submodule.span ℝ {w x} ∧
        0 < mvfderiv ((𝓡 2).prod 𝓘(ℝ)) (fun y : O ↦ (y : Metric.sphere (0 : E) 1 × ℝ).2) x (w x) ∧
        Real.sqrt (((roundCylinderMetric (E := E) (n := 2)).restrictOpen O).inner x
          (w x - restrictedCylinderAxis O x) (w x - restrictedCylinderAxis O x)) ≤ 92354 * ε ∧
        let d := w x - DifferentialGeometry.Geometry.Operator.gradFun g
          (fun y : O ↦ (y : Metric.sphere (0 : E) 1 × ℝ).2) x
        Real.sqrt (g.inner x d d) ≤ 184712 * ε := by
  obtain ⟨μ, w, hμ, hw, hprop⟩ :=
    exists_smooth_least_ricci_field_on_restricted_roundCylinder O g hU ε hε hsmall
  refine ⟨μ, w, hμ, hw, ?_⟩
  intro x hx
  obtain ⟨hwn, hwe, hwm, hwa, hws, hwp, hwd⟩ := hprop x hx
  refine ⟨hwn, hwe, hwm, hwa, hws, hwp, hwd, ?_⟩
  let gS := scaleMetric 2 (by norm_num) (roundMetric (E := E) (n := 2))
  have hsmall₀ := hsmall x hx 0 (by decide)
  have hε0 : 0 ≤ ε := (Real.sqrt_nonneg _).trans hsmall₀
  have hb := DifferentialGeometry.Geometry.Gradient.sqrt_inner_sub_gradFun_restricted_height_le
    gS O g x ε (by linarith) hsmall₀ (w x) (92354 * ε) hwd
  have hsqrt : Real.sqrt (1 + ε) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  calc
    _ ≤ Real.sqrt (1 + ε) * (92354 * ε + 2 * ε) := hb
    _ ≤ 2 * (92354 * ε + 2 * ε) := mul_le_mul_of_nonneg_right hsqrt (by positivity)
    _ = _ := by ring

end DifferentialGeometry.Geometry.Curvature
