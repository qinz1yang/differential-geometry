module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimFibreStandardType
public import DifferentialGeometry.Topology.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface.SlimFibreDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Function Metric WithLp Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] SlimProductModel.instMetricN SlimProductModel.instChartedN
  SlimProductModel.instManifoldN SlimProductModel.instProperN SlimProductModel.instConnectedN
  SlimProductModel.instBundleN SlimProductModel.instRiemannianN SlimProductModel.instMetricW
  SlimProductModel.instCompactW

attribute [local instance] SlimSurfaceFactor.instMetricS SlimSurfaceFactor.instChartedS
  SlimSurfaceFactor.instManifoldS SlimSurfaceFactor.instBundleS SlimSurfaceFactor.instRiemannianS

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "𝓘S" => 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ)

universe u

variable {M : Type*} [MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]

theorem SlimChart.zero_fibre_standard_type {g : SmoothRiemannianMetric 𝓘(ℝ, E3) M}
    {hEnorm : DifferentialGeometry.Geometry.Riemannian.IsMetricNorm g} {Δ σ : ℝ}
    {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
    {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β}
    (c : SlimChart g hEnorm Δ σ α) {K : ℕ} (hK : 5 ≤ K) (hΔ : 1 ≤ Δ)
    (P : SlimProductModel c K) (Q : SlimSurfaceFactor P) :
    letI := c.fibreChartedSpace le_rfl
      (Collapse.SlimChart.zeroPoint (lt_of_lt_of_le zero_lt_one hΔ))
    Nonempty ({x // c.slabMap (905 * 10 ^ 3 * Δ) x =
        Collapse.SlimChart.zeroPoint (lt_of_lt_of_le zero_lt_one hΔ)} ≃ₘ⟮𝓘S, 𝓡 2⟯
          ClosureSphere.{u}) ∨
      Nonempty ({x // c.slabMap (905 * 10 ^ 3 * Δ) x =
        Collapse.SlimChart.zeroPoint (lt_of_lt_of_le zero_lt_one hΔ)} ≃ₘ⟮𝓘S, torusModel⟯ Torus) := by
  let _ := c.fibreChartedSpace le_rfl
    (Collapse.SlimChart.zeroPoint (lt_of_lt_of_le zero_lt_one hΔ))
  obtain ⟨-, h⟩ := slimSurfaceFactor_zeroFibre_diffeomorph hK hΔ P Q
  rcases h with ⟨⟨d⟩⟩ | ⟨⟨d⟩⟩
  · exact Or.inl ⟨d.trans sphereClosureSphereDiffeomorph⟩
  · exact Or.inr ⟨d.trans addTorusDiffeomorph⟩

theorem SlimChart.exists_standard_level_embedding {g : SmoothRiemannianMetric 𝓘(ℝ, E3) M}
    {hEnorm : DifferentialGeometry.Geometry.Riemannian.IsMetricNorm g} {Δ σ : ℝ}
    {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
    {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β}
    (c : SlimChart g hEnorm Δ σ α) {K : ℕ} (hK : 5 ≤ K) (hΔ : 1 ≤ Δ)
    (P : SlimProductModel c K) (Q : SlimSurfaceFactor P) :
    (∀ a : ℝ, |a| < 905 * 10 ^ 3 * Δ → ∃ e : ClosureSphere.{u} → M,
      IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, E3) ∞ e ∧
        range e = {x | x ∈ ball p (10 ^ 6 * Δ) ∧ c.coord x = a}) ∨
    (∀ a : ℝ, |a| < 905 * 10 ^ 3 * Δ → ∃ e : Torus → M,
      IsSmoothEmbedding torusModel 𝓘(ℝ, E3) ∞ e ∧
        range e = {x | x ∈ ball p (10 ^ 6 * Δ) ∧ c.coord x = a}) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  let _ := c.fibreChartedSpace le_rfl (Collapse.SlimChart.zeroPoint hΔ0)
  have _ := regularFiberIsManifold (c.slabMap (905 * 10 ^ 3 * Δ))
    (Collapse.SlimChart.zeroPoint hΔ0) (c.contMDiff_slabMap _)
    (fun x _ => c.surjective_mfderiv_slabMap le_rfl x)
  have hemb : ∀ a : ℝ, |a| < 905 * 10 ^ 3 * Δ → ∃ ι : {x //
      c.slabMap (905 * 10 ^ 3 * Δ) x = Collapse.SlimChart.zeroPoint hΔ0} → M,
      ContMDiff 𝓘S 𝓘(ℝ, E3) ∞ ι ∧ Topology.IsEmbedding ι ∧
        (∀ y, Injective (mfderiv 𝓘S 𝓘(ℝ, E3) ι y)) ∧
        range ι = {x | x ∈ ball p (10 ^ 6 * Δ) ∧ c.coord x = a} := fun a ha =>
    c.exists_embedding_fibre hΔ0 ⟨a, mem_normedBallOpens_iff.mpr (by rw [Real.norm_eq_abs]; exact ha)⟩
  rcases c.zero_fibre_standard_type hK hΔ P Q with ⟨⟨d⟩⟩ | ⟨⟨d⟩⟩
  · refine Or.inl fun a ha => ?_
    obtain ⟨ι, hι, he, hi, hr⟩ := hemb a ha
    obtain ⟨h1, h2⟩ := IsSmoothEmbedding.comp_diffeomorph_symm ι hι he hi d
    exact ⟨ι ∘ d.symm, h1, h2.trans hr⟩
  · refine Or.inr fun a ha => ?_
    obtain ⟨ι, hι, he, hi, hr⟩ := hemb a ha
    obtain ⟨h1, h2⟩ := IsSmoothEmbedding.comp_diffeomorph_symm ι hι he hi d
    exact ⟨ι ∘ d.symm, h1, h2.trans hr⟩
end DifferentialGeometry.Geometry.Collapse
