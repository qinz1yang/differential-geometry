module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStageSource
public import DifferentialGeometry.Geometry.Manifold.SubmersionOfCharts
public import DifferentialGeometry.Geometry.Metric.Gluing

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold Topology TopologicalSpace
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

theorem exists_stageProj_of_charts_smooth {W : CompactCarrier.{0}} {k : ℕ}
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (f : W.Carrier → H) {X : Set W.Carrier} (hX : IsOpen X) (hXi : X ⊆ (W.interior : Set W.Carrier))
    (B : Set H) (hf : ∀ p ∈ X, ContMDiffAt W.model 𝓘(ℝ, H) ∞ f p) (hmaps : ∀ p ∈ X, f p ∈ B)
    (hchart : ∀ y ∈ B, ∃ (σ : EuclideanSpace ℝ (Fin k) → H) (O : Set H), σ 0 = y ∧
      ContDiff ℝ ∞ σ ∧ IsEmbedding σ ∧ (∀ x, Injective (fderiv ℝ σ x)) ∧ IsOpen O ∧
      range σ = B ∩ O)
    (hrank : ∀ p ∈ X, Module.finrank ℝ (LinearMap.range
      ((mvfderiv W.model f p : TangentSpace W.model p →L[ℝ] H) :
        TangentSpace W.model p →ₗ[ℝ] H)) = k) :
    ∃ (Q : SmoothSubmersion W k) (ι : Q.Base → H), StageIdentSrc Q f ι X ∧ range ι = B ∧
      ContMDiff (𝓡 k) 𝓘(ℝ, H) ∞ ι := by
  let Xo : Opens W.Carrier := ⟨X, hX⟩
  obtain ⟨N, instTop, instCharts, instManifold, ι, hemb, hιsm, hrange, π, hπsm, hsubm, hcomm⟩ :=
    DifferentialGeometry.Geometry.Manifold.exists_smooth_submersion_of_charts
      (f := f) (k := k) (X := Xo) (B := B) (I := W.model) hf hmaps hchart hrank
  let Q : SmoothSubmersion W k :=
    { Base := N
      baseTop := instTop
      baseCharts := instCharts
      baseSmooth := instManifold
      baseT2 := hemb.t2Space
      parent := Xo
      parent_interior := hXi
      proj := ⟨π, hπsm.continuous⟩
      proj_smooth := hπsm
      proj_submersion := hsubm }
  refine ⟨Q, ι, ?_, hrange, hιsm⟩
  refine ⟨hemb, fun z => hcomm z, ?_⟩
  change (Xo : Set W.Carrier) = X
  rfl

end DifferentialGeometry.Geometry.Collapse
