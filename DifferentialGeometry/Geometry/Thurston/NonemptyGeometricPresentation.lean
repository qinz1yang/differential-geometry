module

public import DifferentialGeometry.Geometry.Thurston.StandardFactorGeometry
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardDiscarded

@[expose] public section

namespace DifferentialGeometry.Geometry.Thurston
open scoped _root_.Manifold ContDiff
set_option autoImplicit false
noncomputable section
universe u

def nonemptyStandardFactors : List (DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3) →
    List (DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
  | [] => [DifferentialGeometry.Topology.standardThreeSphereLift]
  | F :: L => F :: L

def nonemptyStandardPresentation
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (P : DifferentialGeometry.Topology.PoincareStandardPresentation M) : DifferentialGeometry.Topology.PoincareStandardPresentation M := by
  rcases P with ⟨L, h, f⟩
  cases L with
  | nil =>
    exact ⟨[DifferentialGeometry.Topology.standardThreeSphereLift], by
      intro F hF
      simpa only [List.mem_singleton.mp hF] using DifferentialGeometry.Topology.isStandardFactor_standardThreeSphereLift,
      f⟩
  | cons F L => exact ⟨F :: L, h, f⟩

theorem nonemptyStandardPresentation_properties
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (P : DifferentialGeometry.Topology.PoincareStandardPresentation M) :
    (nonemptyStandardPresentation P).factors = nonemptyStandardFactors P.factors ∧
    (nonemptyStandardPresentation P).factors ≠ [] ∧
    HEq (nonemptyStandardPresentation P).diffeomorph P.diffeomorph := by
  rcases P with ⟨L,h,f⟩
  cases L <;> exact ⟨rfl, List.cons_ne_nil _ _, HEq.rfl⟩

theorem _root_.DifferentialGeometry.Topology.OrientedPoincareStandardPresentation.factor_geometry
    {M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3} (P : DifferentialGeometry.Topology.OrientedPoincareStandardPresentation M)
    (i : Fin P.factors.length) :
    ∃ (tag : Geometry.ElementaryModel)
      (g : SmoothRiemannianMetric (𝓡 3) (P.factors.get i).Carrier),
      Geometry.ElementaryGeometry g tag :=
  Geometry.standard_factor_complete_geometry (P.factors.get i)
    (P.standard _ (List.get_mem _ _))

end
end DifferentialGeometry.Geometry.Thurston

namespace DifferentialGeometry.Geometry
open DifferentialGeometry.Topology
open scoped _root_.Manifold ContDiff
set_option autoImplicit false
noncomputable section
universe u

structure StandardGeometricPresentation (M : ClosedOrientedManifold.{u} 3) where
  presentation : OrientedPoincareStandardPresentation M
  factors_nonempty : presentation.factors ≠ []

theorem standard_geometric_presentation
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (P : PoincareStandardPresentation M.Carrier) :
    ∃ G : StandardGeometricPresentation M.toClosedOrientedManifold,
      G.presentation.factors = DifferentialGeometry.Geometry.Thurston.nonemptyStandardFactors P.factors ∨
      G.presentation.factors = (DifferentialGeometry.Geometry.Thurston.nonemptyStandardFactors P.factors).map
        ConnectedClosedOrientedManifold.opposite := by
  obtain ⟨hlist,hnonempty,-⟩ := DifferentialGeometry.Geometry.Thurston.nonemptyStandardPresentation_properties P
  obtain ⟨Q,hQ⟩ := oriented_presentation_with_original_list M
    (DifferentialGeometry.Geometry.Thurston.nonemptyStandardPresentation P)
  have hne : Q.factors ≠ [] := by
    rcases hQ with h | h
    · simpa only [h] using hnonempty
    · intro hn
      apply hnonempty
      exact List.map_eq_nil_iff.mp (h.symm.trans hn)
  refine ⟨⟨Q,hne⟩, ?_⟩
  simpa only [hlist] using hQ

theorem StandardGeometricPresentation.factor_index_nonempty
    {M : ClosedOrientedManifold.{u} 3} (G : StandardGeometricPresentation M) :
    Nonempty (Fin G.presentation.factors.length) := by
  exact Fin.pos_iff_nonempty.mp (List.length_pos_iff.mpr G.factors_nonempty)

def StandardGeometricPresentation.pullback
    {M N : ClosedOrientedManifold.{u} 3}
    (G : StandardGeometricPresentation N)
    (f : ClosedOrientedManifold.OrientedDiffeomorph M N) :
    StandardGeometricPresentation M where
  presentation := ⟨G.presentation.factors,G.presentation.standard,
    f.trans G.presentation.diffeomorph⟩
  factors_nonempty := G.factors_nonempty

theorem StandardGeometricPresentation.pullback_data
    {M N : ClosedOrientedManifold.{u} 3}
    (G : StandardGeometricPresentation N)
    (f : ClosedOrientedManifold.OrientedDiffeomorph M N) :
    (G.pullback f).presentation.factors = G.presentation.factors ∧
    (G.pullback f).presentation.diffeomorph = f.trans G.presentation.diffeomorph := ⟨rfl,rfl⟩

theorem sphere_unit_geometric_presentation :
    ∃ G : StandardGeometricPresentation standardThreeSphereLift.{u}.toClosedOrientedManifold,
      G.presentation.factors = [standardThreeSphereLift] ∨
      G.presentation.factors = [standardThreeSphereLift.opposite] := by
  let P : PoincareStandardPresentation standardThreeSphereLift.{u}.Carrier :=
    ⟨[],by simp,Diffeomorph.refl _ _ ∞⟩
  exact standard_geometric_presentation standardThreeSphereLift P

end
end DifferentialGeometry.Geometry
