module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.EdgeCollarSingularMargin
public import DifferentialGeometry.Analysis.LinearAlgebra.Conorm
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

theorem collar_mem_band {Δ η t : ℝ} (hΔ : 0 < Δ) (hη : |η| < 5 * Δ)
    (ht1 : 39 / 10 * Δ < t) (ht2 : t < 41 / 10 * Δ) :
    |η| ≤ 10 * Δ ∧ Δ / 10 ≤ t ∧ t ≤ 10 * Δ :=
  ⟨by linarith, by linarith, by linarith⟩

theorem band_mem_band {Δ η t h : ℝ} (hΔ : 1 ≤ Δ) (hh : h ≤ 1 / 1000)
    (hη : |η| < 401 / 100 * Δ) (ht : |t - 4 * Δ| < h) :
    |η| ≤ 10 * Δ ∧ Δ / 10 ≤ t ∧ t ≤ 10 * Δ := by
  have h1 := (abs_lt.mp ht).1
  have h2 := (abs_lt.mp ht).2
  exact ⟨by linarith, by linarith, by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [mM : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem EdgeChart.collar_ratio {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {Δ σ μ b γ β : ℝ} {A : Set M} {ρ F : M → ℝ} (c : EdgeChart g hEnorm Δ σ μ b γ β A ρ F)
    {x : M} (hx : x ∈ ball c.center (100 * Δ)) (hη : |c.coord x| ≤ 10 * Δ)
    (hF1 : Δ / 10 ≤ F x / ρ x) (hF2 : F x / ρ x ≤ 10 * Δ) :
    99 / 100 ≤ ρ x ∧ ρ x ≤ 101 / 100 := by
  obtain ⟨hq, -⟩ := c.collar x hx hη hF1 hF2
  exact hq

theorem EdgeChart.collar_conorm_anchor {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm g} {Δ σ μ b γ β : ℝ} {A : Set M} {ρ F : M → ℝ}
    (c : EdgeChart g hEnorm Δ σ μ b γ β A ρ F) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 100)
    (hβ1 : β ≤ 1 / 100000) {x : M} (hx : x ∈ ball c.center (100 * Δ)) (hη : |c.coord x| ≤ 10 * Δ)
    (hF1 : Δ / 10 ≤ F x / ρ x) (hF2 : F x / ρ x ≤ 10 * Δ) {y : M} (hy : y ∈ ball x (100 * ρ x))
    (ξ : EuclideanSpace ℝ (Fin 2)) (hξ : ‖ξ‖ = 1) :
    ∃ W : TangentSpace I y, g.inner y W W = 1 ∧
      (1 - (γ + β)) / ρ x < inner ℝ (mvfderiv (I := I)
        (Comparison.Toponogov.edgeReferenceCoordinates ![c.coord, fun z => F z / ρ z]) y W) ξ ∧
      9 / 10 < inner ℝ (mvfderiv (I := I)
        (Comparison.Toponogov.edgeReferenceCoordinates ![c.coord, fun z => F z / ρ z]) y W) ξ := by
  have hq := c.collar_ratio hx hη hF1 hF2
  obtain ⟨W, hW, hlow, -⟩ := c.collar_singular_margin hγ hγ1 hβ1 hx hη hF1 hF2 hy ξ hξ
  have hρx : 0 < ρ x := by linarith [hq.1]
  have hsc : inner ℝ (ρ x • mvfderiv (I := I)
      (Comparison.Toponogov.edgeReferenceCoordinates ![c.coord, fun z => F z / ρ z]) y W) ξ =
      ρ x * inner ℝ (mvfderiv (I := I)
        (Comparison.Toponogov.edgeReferenceCoordinates ![c.coord, fun z => F z / ρ z]) y W) ξ :=
    real_inner_smul_left _ ξ (ρ x)
  rw [hsc] at hlow
  have h1 : (1 - (γ + β)) / ρ x < inner ℝ (mvfderiv (I := I)
      (Comparison.Toponogov.edgeReferenceCoordinates ![c.coord, fun z => F z / ρ z]) y W) ξ := by
    rw [div_lt_iff₀ hρx]
    linarith
  have h2 : 9 / 10 ≤ (1 - (γ + β)) / ρ x := by
    rw [le_div_iff₀ hρx]
    linarith [hq.2]
  exact ⟨W, hW, h1, by linarith⟩

end DifferentialGeometry.Geometry.Collapse

section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {Δ σc μ b s b' s' ε γc βc : ℝ}

theorem EdgeFamily.collar_conorm
    (Fe : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc) (hγc : 0 < γc)
    (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000) {j : X} (hj : j ∈ Fe.centres) :
    let c := Fe.chart j hj
    let Fs := Fe.smoothing
    let hMc : CompleteSpace X := complete_of_compact
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
      scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g
    ∀ x ∈ ball j (100 * Δ), |c.coord x| ≤ 10 * Δ →
      Δ / 10 ≤ Fs x / ρ j / (ρ x / ρ j) → Fs x / ρ j / (ρ x / ρ j) ≤ 10 * Δ →
      (99 / 100 ≤ ρ x / ρ j ∧ ρ x / ρ j ≤ 101 / 100) ∧
      ∀ y ∈ ball x (100 * (ρ x / ρ j)), ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 →
        ∃ W : TangentSpace 𝓘(ℝ, E3) y, gR.inner y W W = 1 ∧
          (1 - (γc + βc)) / (ρ x / ρ j) < inner ℝ (mvfderiv (I := 𝓘(ℝ, E3))
            (Comparison.Toponogov.edgeReferenceCoordinates ![c.coord, fun z => Fs z / ρ j / (ρ z / ρ j)]) y W) ξ ∧
          9 / 10 < inner ℝ (mvfderiv (I := 𝓘(ℝ, E3))
            (Comparison.Toponogov.edgeReferenceCoordinates ![c.coord, fun z => Fs z / ρ j / (ρ z / ρ j)]) y W) ξ := by
  have hcc0 := Fe.chart_center j hj
  intro c Fs hMc gR x hx hη hF1 hF2
  let _ := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let _ := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let _ : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let _ : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let _ : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hcc : c.center = j := hcc0
  have hx' : x ∈ ball c.center (100 * Δ) := by
    rw [hcc]
    exact hx
  refine ⟨c.collar_ratio hx' hη hF1 hF2, fun y hy ξ hξ => ?_⟩
  exact c.collar_conorm_anchor hγc hγc1 hβc1 hx' hη hF1 hF2 hy ξ hξ

variable {Λ : ℝ} {Δ σs : ℝ} {K : ℕ} {Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem collar_conorm
    (L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000) (hΔ : 0 < Δ)
    {j : X} (hj : j ∈ L.edge.centres) :
    let c := L.edge.chart j hj
    let Fs := L.edge.smoothing
    let hMc : CompleteSpace X := complete_of_compact
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
      scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g
    ∀ x ∈ ball j (100 * Δ), |c.coord x| < 5 * Δ →
      39 / 10 * Δ < Fs x / ρ j / (ρ x / ρ j) → Fs x / ρ j / (ρ x / ρ j) < 41 / 10 * Δ →
      Function.Surjective (mvfderiv (I := 𝓘(ℝ, E3))
        (Comparison.Toponogov.edgeReferenceCoordinates ![c.coord, fun z => Fs z / ρ j / (ρ z / ρ j)]) x) ∧
      ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 →
        ∃ W : TangentSpace 𝓘(ℝ, E3) x, gR.inner x W W = 1 ∧
          9 / 10 < inner ℝ (mvfderiv (I := 𝓘(ℝ, E3))
            (Comparison.Toponogov.edgeReferenceCoordinates ![c.coord, fun z => Fs z / ρ j / (ρ z / ρ j)]) x W) ξ := by
  intro c Fs hMc gR x hx hη ht1 ht2
  obtain ⟨hη', hF1, hF2⟩ := collar_mem_band hΔ hη ht1 ht2
  obtain ⟨-, h⟩ := L.edge.collar_conorm hγc hγc1 hβc1 hj x hx hη' hF1 hF2
  let _ := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let _ := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let _ : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let _ : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let _ : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hxx : x ∈ ball x (100 * (ρ x / ρ j)) :=
    mem_ball_self (mul_pos (by norm_num) (div_pos (hρ x) (hρ j)))
  have hco : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 →
      ∃ W : TangentSpace 𝓘(ℝ, E3) x, gR.inner x W W = 1 ∧
        9 / 10 < inner ℝ (mvfderiv (I := 𝓘(ℝ, E3))
          (Comparison.Toponogov.edgeReferenceCoordinates ![c.coord, fun z => Fs z / ρ j / (ρ z / ρ j)]) x W) ξ :=
    fun ξ hξ => by
      obtain ⟨W, hW, -, h9⟩ := h x hxx ξ hξ
      exact ⟨W, hW, h9⟩
  refine ⟨?_, hco⟩
  refine DifferentialGeometry.Analysis.surjective_of_conorm_pos (mvfderiv (I := 𝓘(ℝ, E3))
    (Comparison.Toponogov.edgeReferenceCoordinates ![c.coord, fun z => Fs z / ρ j / (ρ z / ρ j)]) x).toLinearMap
    (fun ξ hξ => ?_)
  obtain ⟨W, -, h9⟩ := hco ξ hξ
  exact ⟨W, by
    change 0 < inner ℝ (mvfderiv (I := 𝓘(ℝ, E3))
      (Comparison.Toponogov.edgeReferenceCoordinates ![c.coord, fun z => Fs z / ρ j / (ρ z / ρ j)]) x W) ξ
    linarith⟩

end DifferentialGeometry.Geometry.Collapse
end
end
