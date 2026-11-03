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

theorem exit_cover_of_rel {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}
    {A : SmoothDecompositionGeometry W E} {D : CutChoice A}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {Bs : Set H}
    (Dc : SmoothCompactOneDomain Bs) (comp : Component D.D₃ ≃ Component Dc.carrier)
    (Xe : SlimExit A D) (Parc : Fin Dc.m → Fin Xe.count → Prop)
    (Ploop : Fin Dc.l → Fin Xe.count → Prop)
    (harc : ∀ k : Fin Dc.m, ∃ jx : Fin Xe.count,
      (comp (Xe.componentEquiv jx)).1 = Dc.arc k '' Icc 0 1 ∧ Parc k jx)
    (hloop : ∀ j : Fin Dc.l, ∃ jx : Fin Xe.count,
      (comp (Xe.componentEquiv jx)).1 = range (Dc.loop j) ∧ Ploop j jx) (jx : Fin Xe.count) :
    (∃ k, Parc k jx) ∨ ∃ j, Ploop j jx := by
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
    exact Or.inl ⟨k, h3 ▸ hP⟩
  · obtain ⟨jx', h1, hP⟩ := hloop j
    have h2 : comp (Xe.componentEquiv jx') = comp (Xe.componentEquiv jx) := by
      apply Subtype.ext
      rw [h1, ← hc, hi]
      rfl
    have h3 : jx' = jx := hinj h2
    exact Or.inr ⟨j, h3 ▸ hP⟩

theorem slimPieceExit_endCoord {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n}
    {Z : ZeroDomains W} {C : CuspCores W E} {Hs : Type*} [NormedAddCommGroup Hs]
    [NormedSpace ℝ Hs] (f : W.Carrier → Hs) (x : SlimPieceExit Z C)
    (hx : (∃ a : SphereArcExit Z C, x = .sphereArc a ∧ ∀ b : Bool, a.ends.kind b = none →
          ∃ (Ne : Set Hs) (e : Hs → ℝ), IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
            (∀ y ∈ (a.ends.near b : Set W.Carrier), f y ∈ Ne) ∧
            ∀ y ∈ (a.ends.near b : Set W.Carrier), a.ends.fn b y = e (f y)) ∨
      (∃ a : TorusArcExit Z C, x = .torusArc a ∧ ∀ b : Bool, a.ends.kind b = none →
          ∃ (Ne : Set Hs) (e : Hs → ℝ), IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
            (∀ y ∈ (a.ends.near b : Set W.Carrier), f y ∈ Ne) ∧
            ∀ y ∈ (a.ends.near b : Set W.Carrier), a.ends.fn b y = e (f y)) ∨
      (∃ l : SphereLoopExit W, x = .sphereLoop l) ∨ ∃ l : TorusLoopExit W, x = .torusLoop l)
    (b : Bool) (h : slimModelIsInterval x.model) (hk : x.endKind b h = none) :
    ∃ (Ne : Set Hs) (e : Hs → ℝ), IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
      (∀ y ∈ (x.endNear b h : Set W.Carrier), f y ∈ Ne) ∧
      ∀ y ∈ (x.endNear b h : Set W.Carrier), x.endFn b h y = e (f y) := by
  rcases hx with ⟨a, rfl, hend⟩ | ⟨a, rfl, hend⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · exact hend b hk
  · exact hend b hk
  · exact h.elim
  · exact h.elim

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

section At

end At

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
