import DifferentialGeometry.Topology.PiecewiseLinear.LoopTamingMain
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceComplex

set_option autoImplicit false

noncomputable section
open Set Topology
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Topology
universe u

theorem isCombinatorialManifold_two_of_homeomorph_family_torus {ι : Type}
    [TopologicalSpace ι] [DiscreteTopology ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (g : (ι × Torus) ≃ₜ L.space) : IsCombinatorialManifold 2 L :=
  _root_.DifferentialGeometry.Topology.PiecewiseLinear.isCombinatorialManifold_two_of_homeomorph_family_torus L g

theorem hasPLPresentation_surface_of_openPartialHomeomorph_family {ι : Type} [Finite ι]
    [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι] {X : Type u} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (σ : OpenPartialHomeomorph ((ι × Torus) × ℝ) X) (hσ : σ.source = {p | -1 < p.2 ∧ p.2 < 1})
    (τ : ι × Torus → X) (hτ : ∀ x, τ x = σ (x, 0)) (hO : IsTriangulationOrientable X) :
    ∃ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
      (_ : Finite K.faces) (h : K.space ≃ₜ X), IsCombinatorialManifold 3 K ∧ IsOrientable 3 K ∧
        ∃ (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))) (_ : Finite L.faces),
          IsCombinatorialManifold 2 L ∧
            L.space = ((↑) : K.space → EuclideanSpace ℝ (Fin N)) '' (h ⁻¹' range τ) := by
  obtain ⟨N, K, hKf, h, hK, hKo, hpoly⟩ :=
    hasPLPresentation_of_openPartialHomeomorph_family σ hσ τ hτ hO
  obtain ⟨L, hLfin, hLspace⟩ := hpoly.exists_simplicialComplex
  have : Finite L.faces := hLfin.to_subtype
  have h0 : ∀ x : ι × Torus, (x, (0 : ℝ)) ∈ σ.source := fun x => by
    rw [hσ]; exact ⟨by norm_num, by norm_num⟩
  have hτc : Continuous τ := by
    have : Continuous (σ ∘ fun x : ι × Torus => (x, (0 : ℝ))) :=
      σ.continuousOn.comp_continuous (by fun_prop) h0
    convert this using 1
    funext x
    exact hτ x
  have hτi : Function.Injective τ := fun x y hxy => by
    rw [hτ, hτ] at hxy
    have := σ.injOn (h0 x) (h0 y) hxy
    exact (Prod.mk.inj this).1
  have hmem : ∀ x, ((h.symm (τ x) : K.space) : EuclideanSpace ℝ (Fin N)) ∈ L.space := fun x => by
    rw [hLspace]; exact ⟨h.symm (τ x), by simp, rfl⟩
  let f : ι × Torus → L.space := fun x => ⟨h.symm (τ x), hmem x⟩
  have hfc : Continuous f :=
    (continuous_subtype_val.comp (h.symm.continuous.comp hτc)).subtype_mk _
  have hfi : Function.Injective f := fun x y hxy =>
    hτi (h.symm.injective (Subtype.ext (by
      have h2 : ((h.symm (τ x) : K.space) : EuclideanSpace ℝ (Fin N)) = h.symm (τ y) := by
        have := congrArg Subtype.val hxy
        exact this
      exact h2)))
  have hfs : Function.Surjective f := by
    rintro ⟨y, hy⟩
    have hy' := hy
    rw [hLspace] at hy'
    obtain ⟨k, hk, rfl⟩ := hy'
    obtain ⟨x, hx⟩ := hk
    exact ⟨x, Subtype.ext (by simp [f, hx])⟩
  let g : (ι × Torus) ≃ₜ L.space := hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfs⟩)
  exact ⟨N, K, hKf, h, hK, hKo, L, hLfin.to_subtype,
    isCombinatorialManifold_two_of_homeomorph_family_torus L g, hLspace⟩

end DifferentialGeometry.RicciFlow.LongTime
