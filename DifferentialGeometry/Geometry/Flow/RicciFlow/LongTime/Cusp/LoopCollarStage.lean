module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspExterior
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.LoopCollarFamilyBicollar

@[expose] public section

open DifferentialGeometry.Geometry.Hyperbolic

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.MinimalSurface
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} {cores : PersistentHyperbolicCores F K}

theorem region_eq_familyRegion (E : PersistentCuspExterior cores) (t : ℝ)
    (ht : E.start ≤ t) :
    E.region t = familyRegion E.truncation (fun i => cores.map i t (E.after_cores.trans ht)) := by
  unfold PersistentCuspExterior.region familyRegion
  rw [dite_eq_left ht]

theorem range_truncation_inclusion_subset_domain (E : PersistentCuspExterior cores) (t : ℝ)
    (ht : E.start ≤ t) (i : Fin cores.count) :
    range (E.truncation i).inclusion ⊆ (cores.domain i t : Set (cores.model i).Carrier) :=
  (E.in_ball i t ht).trans (cores.advertised_ball i t (E.after_cores.trans ht))

theorem exists_bicollar_of_exterior (E : PersistentCuspExterior cores) (t : ℝ)
    (ht : E.start ≤ t) [Nonempty (TorusIdx E.truncation)] :
    ∃ σ : OpenPartialHomeomorph ((TorusIdx E.truncation × Torus) × ℝ)
        (postStage F.observation t).Carrier,
      σ.source = {p | -1 < p.2 ∧ p.2 < 1} ∧
      (∀ (j : TorusIdx E.truncation) (z : Torus),
        σ ((j, z), 0) = cores.map j.1 t (E.after_cores.trans ht)
          ((E.truncation j.1).cuspMap j.2 (z, halfZero))) ∧
      (∀ p ∈ σ.source, σ p ∈ E.region t ↔ 0 ≤ p.2) ∧
      IsClosed (E.region t) ∧
      E.region t \ range (fun x : TorusIdx E.truncation × Torus => σ (x, 0)) ⊆
        interior (E.region t) := by
  have hT := E.after_cores.trans ht
  rw [region_eq_familyRegion E t ht]
  exact exists_family_bicollar E.truncation (fun i => (cores.domain i t : Set _))
    (fun i => cores.map i t hT) (fun i => (cores.domain i t).isOpen)
    (fun i => (cores.smooth i t hT).continuousOn)
    (fun i x hx y hy h => by
      have := (cores.embedding i t hT).isEmbedding.injective
        (show (fun x : cores.domain i t => cores.map i t hT x) ⟨x, hx⟩ =
          (fun x : cores.domain i t => cores.map i t hT x) ⟨y, hy⟩ from h)
      exact congrArg Subtype.val this)
    (fun i i' hii => cores.disjoint t hT hii)
    (fun i => range_truncation_inclusion_subset_domain E t ht i)

end DifferentialGeometry.RicciFlow.LongTime
