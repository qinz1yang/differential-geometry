module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.HalfCollarOfEmbedding
public import DifferentialGeometry.Topology.Collar

public section

set_option autoImplicit false

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

universe u

theorem closure_halfCollar_disjoint {X : Type*} [TopologicalSpace X] [T2Space X]
    (Φ : Torus × Icc (0 : ℝ) 1 → X) (hc : Continuous Φ) (hinj : Injective Φ) :
    Disjoint (closure (Φ '' {p | (p.2 : ℝ) < 1 / 2}))
      (range fun t : Torus => Φ (t, iccEnd true)) := by
  exact DifferentialGeometry.Topology.closure_image_prod_Iio_disjoint_farEnd Φ hc hinj

theorem boundaryTori_of_embeddings (W : CompactCarrier.{u}) {n : ℕ}
    (Φ : Fin n → Torus × Icc (0 : ℝ) 1 → W.Carrier)
    (hΦ : ∀ i, IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ (Φ i))
    (h0 : ∀ i t, W.model.IsBoundaryPoint (Φ i (t, iccEnd false)))
    (hdisj : Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j))) :
    ∃ Et : Geometrization.GraphPresentation.BoundaryTori W n,
      (∀ i t, Φ i (t, iccEnd false) = Et.torusMap i t) ∧
      (∀ i, (Et.collar i).target ⊆ range (Φ i)) ∧
      (∀ i, Disjoint (closure (Et.collar i).target)
        (range fun t : Torus => Φ i (t, iccEnd true))) := by
  choose d hs ht hv using fun i => halfCollar_of_boundary_embedding W (Φ i) (hΦ i) (h0 i)
  have hz : ∀ i t, d i (t, halfZero) = Φ i (t, iccEnd false) := fun i t =>
    hv i t halfZero (iccEnd false) (by change (0 : ℝ) < 1; norm_num)
      (by change ((iccEnd false : Icc (0 : ℝ) 1) : ℝ) = 0 / 2; simp [iccEnd])
  have hsub : ∀ i, (d i).target ⊆ range (Φ i) := fun i => by
    rw [ht i]
    exact image_subset_range _ _
  refine ⟨{ collar := d
            source_eq := hs
            boundary_zero := fun i t => by rw [hz]; exact h0 i t
            disjoint := fun i j hij => (hdisj hij).mono (hsub i) (hsub j) }, ?_, hsub, ?_⟩
  · intro i t
    exact (hz i t).symm
  · intro i
    change Disjoint (closure (d i).target) _
    rw [ht i]
    exact closure_halfCollar_disjoint (Φ i) (hΦ i).contMDiff.continuous
      (hΦ i).isEmbedding.injective

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
