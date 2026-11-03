module

public import Mathlib.Analysis.Complex.Basic
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsCombinatorialTriangulation
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Topology
open DifferentialGeometry DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

private def circleHomeoSphere :
    Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
    change z ∈ Metric.sphere (0 : ℂ) 1 ↔
      Complex.orthonormalBasisOneI.repr z ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
      Complex.orthonormalBasisOneI.repr.norm_map]

theorem isCombinatorialManifold_two_of_homeomorph_family_torus {ι : Type}
    [TopologicalSpace ι] [DiscreteTopology ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (g : (ι × Torus) ≃ₜ L.space) : IsCombinatorialManifold 2 L := by
  classical
  intro v hv
  have hvL : v ∈ L.space :=
    L.mem_space_iff.mpr ⟨_, hv, subset_convexHull ℝ _ (Finset.mem_singleton_self v)⟩
  obtain ⟨⟨j, t0⟩, ht0⟩ := g.surjective ⟨v, hvL⟩
  have hvZ : v ∈ connectedComponentIn L.space v := mem_connectedComponentIn hvL
  have hZ : connectedComponentIn L.space v = range (fun t : Torus => (g (j, t) : E)) := by
    apply Subset.antisymm
    · rw [connectedComponentIn_eq_image hvL]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨⟨i, t⟩, rfl⟩ := g.surjective x
      have hf : Continuous fun y : L.space => (g.symm y).1 := continuous_fst.comp g.symm.continuous
      have h1 := hf.image_connectedComponent_eq_singleton (a := (⟨v, hvL⟩ : L.space))
      have h2 : (g.symm (g (i, t))).1 ∈ (fun y : L.space => (g.symm y).1) ''
          connectedComponent (⟨v, hvL⟩ : L.space) := ⟨_, hx, rfl⟩
      rw [h1] at h2
      have h3 : (g.symm ⟨v, hvL⟩).1 = j := by rw [← ht0]; simp
      simp only [mem_singleton_iff, Homeomorph.symm_apply_apply, h3] at h2
      exact ⟨t, by rw [h2]⟩
    · have hc : Continuous fun t : Torus => g (j, t) :=
        g.continuous.comp (Continuous.prodMk continuous_const continuous_id)
      have hpre : IsPreconnected (range fun t : Torus => (g (j, t) : E)) :=
        isPreconnected_range (continuous_subtype_val.comp hc)
      refine hpre.subset_connectedComponentIn ⟨t0, by change ((g (j, t0) : L.space) : E) = v; rw [ht0]⟩ ?_
      rintro _ ⟨t, rfl⟩
      exact (g (j, t)).2
  set Z' := restrict L (connectedComponentIn L.space v) with hZ'
  have hspace : Z'.space = connectedComponentIn L.space v := restrict_connectedComponentIn_space L v
  have hfin : Finite Z'.faces := (restrict_faces_finite L _).to_subtype
  have hmem : ∀ t : Torus, (g (j, t) : E) ∈ Z'.space := fun t => by
    rw [hspace, hZ]; exact ⟨t, rfl⟩
  let f : Torus → Z'.space := fun t => ⟨g (j, t), hmem t⟩
  have hfc : Continuous f :=
    (continuous_subtype_val.comp (g.continuous.comp
      (Continuous.prodMk continuous_const continuous_id))).subtype_mk _
  have hfi : Function.Injective f := fun s t hst => by
    have h2 : ((g (j, s) : L.space) : E) = (g (j, t) : L.space) := by
      have := congrArg Subtype.val hst
      exact this
    have := g.injective (Subtype.ext h2)
    simpa using this
  have hfs : Function.Surjective f := by
    rintro ⟨y, hy⟩
    have hy' := hy
    rw [hspace, hZ] at hy'
    obtain ⟨t, rfl⟩ := hy'
    exact ⟨t, rfl⟩
  let Ψ : Torus ≃ₜ Z'.space :=
    hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩)
  have hM : IsCombinatorialManifold 2 Z' :=
    isCombinatorialManifold_two_of_homeomorph_sphere_prod Z'
      (Ψ.symm.trans (circleHomeoSphere.prodCongr circleHomeoSphere))
  have hvc : ({v} : Finset E) ∈ Z'.faces := by
    rw [hZ', mem_restrict_faces_iff]
    refine ⟨hv, ?_⟩
    simpa using hvZ
  have := hM v hvc
  rw [hZ', geometricLink_restrict_connectedComponentIn L hvZ] at this
  exact this

end DifferentialGeometry.Topology.PiecewiseLinear
