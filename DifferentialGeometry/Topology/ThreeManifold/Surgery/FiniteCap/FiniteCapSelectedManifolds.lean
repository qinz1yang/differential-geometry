module

public import DifferentialGeometry.Topology.Manifold.CylinderCollar.Coordinates
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapComponentSelection
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapSmoothManifold
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev SelectedE3 := EuclideanSpace ℝ (Fin 3)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M]

include I in
theorem originalModel_locallyPathConnected (hdim : Module.finrank ℝ E = 3) : LocallyPathConnectedSpace M := by
  let : LocallyPathConnectedSpace H := (modelThreeHomeomorph I hdim).isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H M

variable {ι : Type*} [Finite ι] [T2Space M] [IsManifold I ∞ M]
variable {precision : ι → ℝ} {L : ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hL : 0 < L) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
local notation "CappedQ" => FiniteCapQuotient hL hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj

theorem finiteCapSelected_isManifold
    (hs : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ∞ (f i)) (R : Set (ConnectedComponents (cutCore f))) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace SelectedE3 CappedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    IsManifold (𝓡 3) ∞ (finiteCapRetained hL hδ f hf hdisj R) ∧
      IsManifold (𝓡 3) ∞ (finiteCapDiscarded hL hδ f hf hdisj R) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace SelectedE3 CappedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ CappedQ := finiteCapQuotient_isManifold hdim hL hδ f hf hdisj hs
  exact ⟨inferInstance, inferInstance⟩

theorem finiteCapSelected_closedManifold_properties [CompactSpace M]
    (hs : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ∞ (f i)) (R : Set (ConnectedComponents (cutCore f))) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
    let : ChartedSpace SelectedE3 CappedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
    IsManifold (𝓡 3) ∞ (finiteCapRetained hL hδ f hf hdisj R) ∧
      IsManifold (𝓡 3) ∞ (finiteCapDiscarded hL hδ f hf hdisj R) ∧
      CompactSpace (finiteCapRetained hL hδ f hf hdisj R) ∧
      CompactSpace (finiteCapDiscarded hL hδ f hf hdisj R) ∧
      T2Space (finiteCapRetained hL hδ f hf hdisj R) ∧
      T2Space (finiteCapDiscarded hL hδ f hf hdisj R) ∧
      SecondCountableTopology (finiteCapRetained hL hδ f hf hdisj R) ∧
      SecondCountableTopology (finiteCapDiscarded hL hδ f hf hdisj R) := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I hdim
  let : ChartedSpace SelectedE3 CappedQ := finiteCapChartedSpace I hdim hL hδ f hf hdisj
  have htop := finiteCapQuotient_topological_properties I hdim hL hδ f hf hdisj
  let : T2Space CappedQ := htop.2.1
  let : SecondCountableTopology CappedQ := htop.2.2.1
  have hc := finiteCapRetained_discarded_compactSpace hL hδ f hf hdisj R
  have hs' := finiteCapSelected_isManifold I hdim hL hδ f hf hdisj hs R
  exact ⟨hs'.1, hs'.2, hc.1, hc.2, inferInstance, inferInstance, inferInstance, inferInstance⟩
end DifferentialGeometry.Topology.ThreeManifold.Surgery

section FiniteCapNeckManifold

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev NeckE3 := EuclideanSpace ℝ (Fin 3)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem contMDiff_neckAmbientMap (U : Opens M) {g : SmoothRiemannianMetric I U}
    {x₀ : U} {δ : ℝ} {k : ℕ} (d : normalizedDatum g x₀ δ k) :
    ContMDiff DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ∞ (neckAmbientMap U d) :=
  (contMDiff_subtype_val (I := I) (U := U)).comp d.smooth

theorem neckAmbientMap_mfderiv (U : Opens M) {g : SmoothRiemannianMetric I U}
    {x₀ : U} {δ : ℝ} {k : ℕ} (d : normalizedDatum g x₀ δ k) (x : bufferedCylinder δ) :
    mfderiv DifferentialGeometry.Topology.Manifold.SphereCylinderModel I (neckAmbientMap U d) x = mfderiv DifferentialGeometry.Topology.Manifold.SphereCylinderModel I d.map x := by
  change mfderiv DifferentialGeometry.Topology.Manifold.SphereCylinderModel I ((Subtype.val : U → M) ∘ d.map) x = _
  rw [mfderiv_comp x
    ((contMDiff_subtype_val (I := I) (U := U) (n := ∞)).mdifferentiable (by decide) (d.map x))
    (d.smooth.mdifferentiable (by decide) x), mfderiv_subtype_val]
  rfl

theorem normalizedNeckFamily_isManifold {ι : Type*} [Finite ι] {precision : ι → ℝ}
    {L : ℝ} (hL : 0 < L) (U : Opens M) (g : SmoothRiemannianMetric I U)
    (x₀ : ι → U) (order : ι → ℕ) (d : ∀ i, normalizedDatum g (x₀ i) (precision i) (order i))
    (hdisj : Pairwise (fun i j => Disjoint (range (neckAmbientMap U (d i))) (range (neckAmbientMap U (d j))))) :
    let f := fun i => neckAmbientMap U (d i)
    let hf := fun i => isOpenEmbedding_neckAmbientMap U (d i)
    let hδ := fun i => (d i).precision_pos
    let Q := FiniteCapQuotient hL hδ f (fun i => (hf i).injective) hdisj
    let : ChartedSpace NeckE3 Q := finiteCapChartedSpace I Fact.out hL hδ f hf hdisj
    IsManifold (𝓡 3) ∞ Q := by
  dsimp only
  apply finiteCapQuotient_isManifold_of_immersion Fact.out hL (fun i => (d i).precision_pos)
    (fun i => neckAmbientMap U (d i)) (fun i => isOpenEmbedding_neckAmbientMap U (d i)) hdisj
    (fun i => contMDiff_neckAmbientMap U (d i))
  intro i x
  rw [neckAmbientMap_mfderiv]
  exact (d i).immersion x
end DifferentialGeometry.Topology.ThreeManifold.Surgery

end

end FiniteCapNeckManifold
