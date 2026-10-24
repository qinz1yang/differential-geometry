import DifferentialGeometry.Geometry.Collapse.SublevelCore.Defs
import DifferentialGeometry.Geometry.Metric.UniformCollar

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

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem continuousOn_metric_inner (g : SmoothRiemannianMetric I M)
    {P : Type*} [TopologicalSpace P] {s : Set P} {b : P → M}
    {v w : (x : P) → TangentSpace I (b x)}
    (hv : ContinuousOn (fun x => (⟨b x, v x⟩ : TangentBundle I M)) s)
    (hw : ContinuousOn (fun x => (⟨b x, w x⟩ : TangentBundle I M)) s) :
    ContinuousOn (fun x => g.inner (b x) (v x) (w x)) s := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  exact hv.inner_bundle hw

theorem isClosed_inwardMinimizing_unitTangent (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g) (n : M) :
    IsClosed {z : MetricUnitTangent (I := I) g |
      intrinsicGeodesic (I := I) g hEnorm (MetricUnitTangent.base z) (MetricUnitTangent.vec z)
        (dist n (MetricUnitTangent.base z)) = n} := by
  let b : MetricUnitTangent (I := I) g → M := MetricUnitTangent.base
  let v : (z : MetricUnitTangent (I := I) g) → TangentSpace I (b z) := MetricUnitTangent.vec
  have hb : Continuous b :=
    (FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_subtype_val
  have hv : Continuous (fun z => (⟨b z, v z⟩ : TangentBundle I M)) := continuous_subtype_val
  have hscale := continuous_tangent_smul (I := I) (f := fun z => dist n (b z)) hv
    (continuous_const.dist hb)
  have hend : Continuous (fun z => expMapIntrinsic (I := I) g hEnorm (b z)
      (dist n (b z) • v z)) := (intrinsicExp_smooth (I := I) g hEnorm).continuous.comp hscale
  have hset : {z : MetricUnitTangent (I := I) g |
      intrinsicGeodesic (I := I) g hEnorm (b z) (v z) (dist n (b z)) = n} =
      {z | expMapIntrinsic (I := I) g hEnorm (b z) (dist n (b z) • v z) = n} := by
    ext z
    simp only [mem_ofPred_eq, expMapIntrinsic_def, intrinsicGeodesic_smul]
  exact hset ▸ isClosed_eq hend continuous_const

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
