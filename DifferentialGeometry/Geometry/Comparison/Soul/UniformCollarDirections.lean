module

public import DifferentialGeometry.Geometry.Comparison.Soul.InwardMinimizingDirections
public import DifferentialGeometry.Geometry.Metric.UniformCollar

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem continuous_tangent_smul
    {P : Type*} [TopologicalSpace P] {b : P → M}
    {v : (x : P) → TangentSpace I (b x)} {f : P → ℝ}
    (hv : Continuous (fun x => (⟨b x, v x⟩ : TangentBundle I M)))
    (hf : Continuous f) :
    Continuous (fun x => (⟨b x, f x • v x⟩ : TangentBundle I M)) :=
  (VectorBundle.continuous_totalSpace_smul (𝕜 := ℝ) (F := E) (V := TangentSpace I)).comp
    (hf.prodMk hv)

theorem exists_uniform_collar_of_strict_point_directions_of_radius
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (n : M) {R : ℝ} {C₀ O : Set M} (hC₀ : IsCompact C₀) (hC₀n : C₀ ⊆ ball n R \ {n})
    (hO : IsOpen O) (hC₀O : C₀ ⊆ O) (V : (y : M) → TangentSpace I y)
    (hV : ContinuousOn (fun y => (⟨y, V y⟩ : TangentBundle I M)) O)
    (hneg : ∀ q ∈ C₀, ∀ v ∈ inwardMinimizingDirections (I := I) g hEnorm n q,
      g.inner q (V q) v < 0) :
    ∃ α B : ℝ, 0 < α ∧ 0 < B ∧ ∃ U : Set M, IsOpen U ∧ C₀ ⊆ U ∧ IsCompact (closure U) ∧
      closure U ⊆ (ball n R \ {n}) ∩ O ∧
      ∀ q ∈ closure U, g.inner q (V q) (V q) ≤ B ^ 2 ∧
        ∀ v ∈ inwardMinimizingDirections (I := I) g hEnorm n q, g.inner q (V q) v ≤ -(2 * α) :=
  DifferentialGeometry.Geometry.Metric.exists_uniform_collar_of_strict_point_directions
    (I := I) g hEnorm n hC₀ hC₀n hO hC₀O V hV hneg

theorem exists_uniform_collar_of_strict_point_directions
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (n : M) {C₀ O : Set M} (hC₀ : IsCompact C₀) (hC₀n : C₀ ⊆ ball n 3 \ {n})
    (hO : IsOpen O) (hC₀O : C₀ ⊆ O) (V : (y : M) → TangentSpace I y)
    (hV : ContinuousOn (fun y => (⟨y, V y⟩ : TangentBundle I M)) O)
    (hneg : ∀ q ∈ C₀, ∀ v ∈ inwardMinimizingDirections (I := I) g hEnorm n q,
      g.inner q (V q) v < 0) :
    ∃ α B : ℝ, 0 < α ∧ 0 < B ∧ ∃ U : Set M, IsOpen U ∧ C₀ ⊆ U ∧ IsCompact (closure U) ∧
      closure U ⊆ (ball n 3 \ {n}) ∩ O ∧
      ∀ q ∈ closure U, g.inner q (V q) (V q) ≤ B ^ 2 ∧
        ∀ v ∈ inwardMinimizingDirections (I := I) g hEnorm n q, g.inner q (V q) v ≤ -(2 * α) :=
  DifferentialGeometry.Geometry.Metric.exists_uniform_collar_of_strict_point_directions
    (I := I) g hEnorm n hC₀ hC₀n hO hC₀O V hV hneg

end DifferentialGeometry.Geometry.Collapse
