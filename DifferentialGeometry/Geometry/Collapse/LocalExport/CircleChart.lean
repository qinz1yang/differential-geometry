module

public import DifferentialGeometry.Geometry.Coordinates.DiskPreimage
public import DifferentialGeometry.Topology.Manifold.OneManifold.CircleConsequences

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

structure CircleChart where
  center : M
  coord : M → ℝ²
  contMDiffOn_coord : ContMDiffOn I 𝓘(ℝ, ℝ²) ∞ coord (ball center 200)
  rank : ∀ x ∈ ball center 200, Surjective (mfderiv I 𝓘(ℝ, ℝ²) coord x)
  lipschitz : LipschitzOnWith 2 coord (ball center 200)
  coord_center : coord center = 0
  enclosure : ∀ x ∈ ball center 200, ‖coord x‖ < 100 → x ∈ ball center 102
  zero_enclosure : ∀ x ∈ ball center 200, coord x = 0 → x ∈ ball center 2
  isProperMap : IsProperMap
    (diskPreimageMap (ball center 200) isOpen_ball coord contMDiffOn_coord.continuousOn 100)
  surjective : Surjective
    (diskPreimageMap (ball center 200) isOpen_ball coord contMDiffOn_coord.continuousOn 100)
  fibres : ∀ z,
    IsCompact (diskPreimageMap (ball center 200) isOpen_ball coord
      contMDiffOn_coord.continuousOn 100 ⁻¹' {z}) ∧
    IsConnected (diskPreimageMap (ball center 200) isOpen_ball coord
      contMDiffOn_coord.continuousOn 100 ⁻¹' {z})
  trivial : ∀ R (hR : 0 < R) (hRr : R < 100),
    let f := diskPreimageMap (ball center 200) isOpen_ball coord contMDiffOn_coord.continuousOn 100
    let y₀ : DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ²) 100 := ⟨0, DifferentialGeometry.Topology.FiberBundle.zero_mem_normedBallOpens (hR.trans hRr)⟩
    let _ := regularFiberChartedSpace f y₀ (contMDiff_diskPreimageMap isOpen_ball contMDiffOn_coord 100)
      (fun x _ ↦ surjective_mfderiv_diskPreimageMap isOpen_ball contMDiffOn_coord rank 100 x)
    let U : TopologicalSpace.Opens
        (diskPreimageOpens (ball center 200) isOpen_ball coord contMDiffOn_coord.continuousOn 100) :=
      ⟨f ⁻¹' DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R,
        (DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R).isOpen.preimage (continuous_diskPreimageMap isOpen_ball _ 100)⟩
    ∃ (hy : y₀ ∈ DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R) (Θ : Diffeomorph
        (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ²) → ℝ).prod 𝓘(ℝ, ℝ²)) I
        ({x // f x = y₀} × DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallInner (F := ℝ²) 100 R) U ∞),
      (∀ q, f (Θ q).1 = q.2.1) ∧ (∀ x, (Θ (x, ⟨y₀, hy⟩)).1 = x.1)

variable {I M}

namespace CircleChart

theorem contMDiff_restrict (c : CircleChart I M) :
    ContMDiff I 𝓘(ℝ, ℝ²) ∞ (diskPreimageMap (ball c.center 200) isOpen_ball c.coord
      c.contMDiffOn_coord.continuousOn 100) :=
  contMDiff_diskPreimageMap isOpen_ball c.contMDiffOn_coord 100

theorem surjective_mfderiv_restrict (c : CircleChart I M)
    (x : diskPreimageOpens (ball c.center 200) isOpen_ball c.coord
      c.contMDiffOn_coord.continuousOn 100) :
    Surjective (mfderiv I 𝓘(ℝ, ℝ²) (diskPreimageMap (ball c.center 200) isOpen_ball c.coord
      c.contMDiffOn_coord.continuousOn 100) x) :=
  surjective_mfderiv_diskPreimageMap isOpen_ball c.contMDiffOn_coord c.rank 100 x

theorem nonempty_circle_diffeomorph (c : CircleChart I M) (hdim : Module.finrank ℝ E = 3)
    (z : DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ²) 100) :
    let f := diskPreimageMap (ball c.center 200) isOpen_ball c.coord
      c.contMDiffOn_coord.continuousOn 100
    letI := regularFiberChartedSpace f z (contMDiff_diskPreimageMap isOpen_ball c.contMDiffOn_coord 100)
      (fun x _ ↦ surjective_mfderiv_diskPreimageMap isOpen_ball c.contMDiffOn_coord c.rank 100 x)
    Nonempty (Circle ≃ₘ⟮𝓡 1, 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ ℝ²) → ℝ)⟯
      {x // f x = z}) := by
  intro f
  have hdim' : Module.finrank ℝ E = Module.finrank ℝ ℝ² + 1 := by
    rw [hdim, finrank_euclideanSpace_fin]
  exact OneManifold.nonempty_circle_diffeomorph_regularFiber f z c.contMDiff_restrict
    (fun x _ => c.surjective_mfderiv_restrict x) hdim' (c.fibres z).1 (c.fibres z).2

end CircleChart

end Data

section Producer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

def CircleChart.ofLocalModel (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {p : M} {η : M → ℝ²} (hη : ContMDiffOn I 𝓘(ℝ, ℝ²) ∞ η (ball p 200))
    (hrank : ∀ x ∈ ball p 200, Surjective (mfderiv I 𝓘(ℝ, ℝ²) η x))
    (hlip : LipschitzOnWith 2 η (ball p 200)) (hp : η p = 0)
    (h102 : ∀ x ∈ ball p 200, ‖η x‖ < 100 → x ∈ ball p 102)
    (h2 : ∀ x ∈ ball p 200, η x = 0 → x ∈ ball p 2) : CircleChart I M where
  center := p
  coord := η
  contMDiffOn_coord := hη
  rank := hrank
  lipschitz := hlip
  coord_center := hp
  enclosure := h102
  zero_enclosure := h2
  isProperMap := (diskPreimageMap_local_model g hEnorm hη hrank hlip hp h102 h2).2.2.1
  surjective := (diskPreimageMap_local_model g hEnorm hη hrank hlip hp h102 h2).2.2.2.1
  fibres := (diskPreimageMap_local_model g hEnorm hη hrank hlip hp h102 h2).2.2.2.2.1
  trivial := (diskPreimageMap_local_model g hEnorm hη hrank hlip hp h102 h2).2.2.2.2.2

theorem CircleChart.ofLocalModel_center (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {p : M} {η : M → ℝ²} (hη : ContMDiffOn I 𝓘(ℝ, ℝ²) ∞ η (ball p 200))
    (hrank : ∀ x ∈ ball p 200, Surjective (mfderiv I 𝓘(ℝ, ℝ²) η x))
    (hlip : LipschitzOnWith 2 η (ball p 200)) (hp : η p = 0)
    (h102 : ∀ x ∈ ball p 200, ‖η x‖ < 100 → x ∈ ball p 102)
    (h2 : ∀ x ∈ ball p 200, η x = 0 → x ∈ ball p 2) :
    (CircleChart.ofLocalModel g hEnorm hη hrank hlip hp h102 h2).center = p :=
  rfl

end Producer

end DifferentialGeometry.Geometry.Collapse
