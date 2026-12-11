module

public import DifferentialGeometry.Geometry.Neck.ScalarRetainedCore
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.Reindex

public section

noncomputable section
open Set Function TopologicalSpace Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Neck
variable {M : Type*} [TopologicalSpace M] {ι κ : Type*} {δ : ι → ℝ}
  (f : ∀ i, bufferedCylinder (δ i) → M) (e : κ ≃ ι)
  (hδ : ∀ i, 0 < δ i) (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
section Scalar
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

theorem scalarSublevelComponents_preimage_reindex
    (U : Opens M) (g : DifferentialGeometry.SmoothRiemannianMetric I U) (K : ℝ) :
    scalarSublevelComponents U g (fun j => f (e j)) K =
      (Homeomorph.setCongr (DifferentialGeometry.Topology.ThreeManifold.Surgery.cutCore_reindex f e)).continuous.connectedComponentsMap ⁻¹'
        scalarSublevelComponents U g f K :=
by
  let hcore := DifferentialGeometry.Topology.ThreeManifold.Surgery.cutCore_reindex f e
  let ec := Homeomorph.setCongr hcore
  have hinj : Injective ec.continuous.connectedComponentsMap := by
    intro a b hab
    have he (a : ConnectedComponents (DifferentialGeometry.Topology.ThreeManifold.Surgery.cutCore (fun j => f (e j)))) :
        ec.symm.continuous.connectedComponentsMap (ec.continuous.connectedComponentsMap a) = a := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      change ConnectedComponents.mk (ec.symm (ec x)) = ConnectedComponents.mk x
      rw [ec.symm_apply_apply]
    have hh := congrArg ec.symm.continuous.connectedComponentsMap hab
    rw [he, he] at hh
    exact hh
  ext a
  constructor
  · rintro ⟨x, hx, hm, he⟩
    refine ⟨x, hx, hcore ▸ hm, ?_⟩
    rw [← he]
    rfl
  · rintro ⟨x, hx, hm, he⟩
    refine ⟨x, hx, hcore.symm ▸ hm, ?_⟩
    apply hinj
    exact he

theorem retainedCore_image_reindex
    (U : Opens M) (g : DifferentialGeometry.SmoothRiemannianMetric I U) (K : ℝ) :
    (Subtype.val : DifferentialGeometry.Topology.ThreeManifold.Surgery.cutCore (fun j => f (e j)) → M) ''
      DifferentialGeometry.Topology.ThreeManifold.Surgery.retainedCore (fun j => f (e j)) (scalarSublevelComponents U g (fun j => f (e j)) K) =
      (Subtype.val : DifferentialGeometry.Topology.ThreeManifold.Surgery.cutCore f → M) '' DifferentialGeometry.Topology.ThreeManifold.Surgery.retainedCore f (scalarSublevelComponents U g f K) :=
by
  rw [scalarSublevelComponents_preimage_reindex f e U g K]
  let ec := Homeomorph.setCongr (DifferentialGeometry.Topology.ThreeManifold.Surgery.cutCore_reindex f e)
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨ec p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨ec.symm p, ?_, rfl⟩
    change ConnectedComponents.mk (ec (ec.symm p)) ∈ scalarSublevelComponents U g f K
    rw [ec.apply_symm_apply]
    exact hp

theorem cuttingSphereComponent_mem_reindex
    (U : Opens M) (g : DifferentialGeometry.SmoothRiemannianMetric I U) (K : ℝ) (b : κ × Bool) :
    DifferentialGeometry.Topology.ThreeManifold.Surgery.cuttingSphereComponent (fun j => hδ (e j)) (fun j => f (e j)) (fun j => hf (e j))
      (DifferentialGeometry.Topology.ThreeManifold.Surgery.pairwise_disjoint_reindex f e hdisj) b ∈ scalarSublevelComponents U g (fun j => f (e j)) K ↔
      DifferentialGeometry.Topology.ThreeManifold.Surgery.cuttingSphereComponent hδ f hf hdisj (e b.1, b.2) ∈ scalarSublevelComponents U g f K := by
  rw [scalarSublevelComponents_preimage_reindex f e U g K]
  rfl

end Scalar
end DifferentialGeometry.Geometry.Neck
