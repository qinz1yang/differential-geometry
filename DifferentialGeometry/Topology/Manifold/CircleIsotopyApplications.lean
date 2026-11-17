module

public import DifferentialGeometry.Topology.Manifold.AddCircle.CircleIsotopy

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry Manifold
open DifferentialGeometry.Topology.Manifold.AddCircle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_circleIsotopy_from_refl_of_preservesOrientation
    (o : ManifoldOrientation (𝓡 1) Circle 1)
    (f : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) (hf : f.preservesOrientation o o) :
    ∃ K : ℝ → (Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle),
      ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞ (fun x : Circle × ℝ => K x.2 x.1) ∧
      ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞ (fun x : Circle × ℝ => (K x.2).symm x.1) ∧
      ∃ ε : ℝ, 0 < ε ∧ (∀ t x, t < ε → K t x = x) ∧ (∀ t x, 1 - ε < t → K t x = f x) := by
  obtain ⟨L, hL, hLi, ε, hε, hlo, hhi⟩ := exists_circleIsotopy_of_preservesOrientation o f hf
  have hrev : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun x : Circle × ℝ => (x.1, 1 - x.2)) :=
    contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)
  exact ⟨fun t => L (1 - t), hL.comp hrev, hLi.comp hrev, ε, hε,
    fun t x ht => hhi (1 - t) x (by linarith),
    fun t x ht => hlo (1 - t) x (by linarith)⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
