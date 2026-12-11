module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageCloudDefs
public import DifferentialGeometry.Geometry.Metric.BlockMap

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology InnerProductSpace

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Generic

variable {κ : Type*} [DecidableEq κ] {V : κ → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]

variable [Fintype κ] [∀ i, FiniteDimensional ℝ (V i)]

end Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

open Classical in
def gafStageQ (st : Fin 3) : Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) :=
  (DifferentialGeometry.Geometry.Metric.blockRestrict (gafStageTags L Z st)).range

open Classical in
theorem gafStageQ_starProjection (st : Fin 3) :
    (gafStageQ L Z st).starProjection = DifferentialGeometry.Geometry.Metric.blockRestrict (gafStageTags L Z st) :=
  DifferentialGeometry.Geometry.Metric.blockRestrict_eq_starProjection _

open Classical in
theorem gafStageQ_starProjection_globalMap (st : Fin 3) (p : X) :
    (gafStageQ L Z st).starProjection (cgpGlobalMap L Z p) =
      cgpProjMap L Z (gafStageTags L Z st) p := by
  rw [gafStageQ_starProjection]
  rfl

variable {L Z} in
open Classical in
theorem mem_gafStageQ_iff {st : Fin 3} {v : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)} :
    v ∈ gafStageQ L Z st ↔ DifferentialGeometry.Geometry.Metric.blockRestrict (gafStageTags L Z st) v = v :=
  DifferentialGeometry.Geometry.Metric.mem_range_blockRestrict_iff

theorem gafStageQ_zero : gafStageQ L Z 0 = ⊤ := by
  classical
  rw [eq_top_iff]
  intro v _
  rw [mem_gafStageQ_iff]
  change DifferentialGeometry.Geometry.Metric.blockRestrict Finset.univ v = v
  rw [DifferentialGeometry.Geometry.Metric.blockRestrict_univ]
  rfl

theorem gafCloudEnlarged_subset_gafStageQ (st : Fin 3) :
    gafCloudEnlarged L Z st ⊆ (gafStageQ L Z st : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))) := by
  classical
  rintro _ ⟨p, -, rfl⟩
  exact ⟨cgpGlobalMap L Z p, rfl⟩

theorem gafCloud_subset_gafStageQ (st : Fin 3) :
    gafCloud L Z st ⊆ (gafStageQ L Z st : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))) := by
  classical
  rintro _ ⟨p, -, rfl⟩
  exact ⟨cgpGlobalMap L Z p, rfl⟩

end DifferentialGeometry.Geometry.Collapse
