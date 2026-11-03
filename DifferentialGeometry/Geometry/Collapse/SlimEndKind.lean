module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSlimDomainComponents74
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPiecesOfExits

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem exit_cover_comp_of_rel {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}
    {A : SmoothDecompositionGeometry W E} {D : CutChoice A}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {Bs : Set H}
    (Dc : SmoothCompactOneDomain Bs) (comp : Component D.D₃ ≃ Component Dc.carrier)
    (Xe : SlimExit A D) (Parc : Fin Dc.m → Fin Xe.count → Prop)
    (Ploop : Fin Dc.l → Fin Xe.count → Prop)
    (harc : ∀ k : Fin Dc.m, ∃ jx : Fin Xe.count,
      (comp (Xe.componentEquiv jx)).1 = Dc.arc k '' Icc 0 1 ∧ Parc k jx)
    (hloop : ∀ j : Fin Dc.l, ∃ jx : Fin Xe.count,
      (comp (Xe.componentEquiv jx)).1 = range (Dc.loop j) ∧ Ploop j jx) (jx : Fin Xe.count) :
    (∃ k, (comp (Xe.componentEquiv jx)).1 = Dc.arc k '' Icc 0 1 ∧ Parc k jx) ∨
      ∃ j, (comp (Xe.componentEquiv jx)).1 = range (Dc.loop j) ∧ Ploop j jx := by
  have hinj : Injective fun j : Fin Xe.count => comp (Xe.componentEquiv j) :=
    comp.injective.comp Xe.componentEquiv.injective
  have hc : Dc.componentEquiv (Dc.componentEquiv.symm (comp (Xe.componentEquiv jx))) =
      comp (Xe.componentEquiv jx) := Dc.componentEquiv.apply_symm_apply _
  rcases hi : Dc.componentEquiv.symm (comp (Xe.componentEquiv jx)) with k | j
  · obtain ⟨jx', h1, hP⟩ := harc k
    have h2 : comp (Xe.componentEquiv jx') = comp (Xe.componentEquiv jx) := by
      apply Subtype.ext
      rw [h1, ← hc, hi]
      rfl
    have h3 : jx' = jx := hinj h2
    subst h3
    exact Or.inl ⟨k, h1, hP⟩
  · obtain ⟨jx', h1, hP⟩ := hloop j
    have h2 : comp (Xe.componentEquiv jx') = comp (Xe.componentEquiv jx) := by
      apply Subtype.ext
      rw [h1, ← hc, hi]
      rfl
    have h3 : jx' = jx := hinj h2
    subst h3
    exact Or.inr ⟨j, h1, hP⟩

theorem slimPieceExit_noEnd {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}
    {Z : ZeroDomains W} {C : CuspCores W E} (x : SlimPieceExit Z C)
    (hx : (∃ l : SphereLoopExit W, x = .sphereLoop l) ∨ ∃ l : TorusLoopExit W,
      x = .torusLoop l) (h : slimModelIsInterval x.model) : False := by
  rcases hx with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · exact h.elim
  · exact h.elim

theorem slimPieceExit_slice_endKind {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}
    {Z : ZeroDomains W} {C : CuspCores W E} (x : SlimPieceExit Z C)
    (Sl : Bool → Set W.Carrier) (Pb : Bool → Prop)
    (hx : (∃ a : SphereArcExit Z C, x = .sphereArc a ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) = Sl b) ∧
          ∀ b : Bool, a.ends.kind b = none ↔ Pb b) ∨
      (∃ a : TorusArcExit Z C, x = .torusArc a ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) = Sl b) ∧
          ∀ b : Bool, a.ends.kind b = none ↔ Pb b))
    (b : Bool) (h : slimModelIsInterval x.model) :
    x.slice b = Sl b ∧ (x.endKind b h = none ↔ Pb b) := by
  rcases hx with ⟨a, rfl, hsl, hiff⟩ | ⟨a, rfl, hsl, hiff⟩
  · exact ⟨hsl b, hiff b⟩
  · exact ⟨hsl b, hiff b⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

section At

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
