module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPiecesOfExits

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem slimPieceExit_isInterval {W : CompactCarrier.{0}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
    {Z : ZeroDomains W} {C : CuspCores W E} (x : SlimPieceExit Z C)
    (hx : (∃ a : SphereArcExit Z C, x = .sphereArc a) ∨ ∃ a : TorusArcExit Z C,
      x = .torusArc a) : slimModelIsInterval x.model := by
  rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact trivial
  · exact trivial

theorem slimPieceExit_endData {W : CompactCarrier.{0}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
    {Z : ZeroDomains W} {Cu : CuspCores W E} {Amb : Type*} [NormedAddCommGroup Amb]
    [NormedSpace ℝ Amb] (q : W.Carrier → Amb) (src : Set W.Carrier) (g : ℝ → Amb)
    (Fs : Set Amb) (x : SlimPieceExit Z Cu)
    (hx : (∃ a : SphereArcExit Z Cu, x = .sphereArc a ∧ (∀ z, q (a.F z) = g z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) = src ∩ q ⁻¹' {g (iccEnd b)}) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set Amb) (e : Amb → ℝ), IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier), q y ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier), a.ends.fn b y = e (q y)) ∧
          ∀ b : Bool, a.ends.kind b = none ↔ g (iccEnd b) ∉ Fs) ∨
        (∃ a : TorusArcExit Z Cu, x = .torusArc a ∧ (∀ z, q (a.F z) = g z.2) ∧
          (∀ b, range (fun z => a.F (z, iccEnd b)) = src ∩ q ⁻¹' {g (iccEnd b)}) ∧
          (∀ b : Bool, a.ends.kind b = none →
            ∃ (Ne : Set Amb) (e : Amb → ℝ), IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
              (∀ y ∈ (a.ends.near b : Set W.Carrier), q y ∈ Ne) ∧
              ∀ y ∈ (a.ends.near b : Set W.Carrier), a.ends.fn b y = e (q y)) ∧
          ∀ b : Bool, a.ends.kind b = none ↔ g (iccEnd b) ∉ Fs))
    (b : Bool) (h : slimModelIsInterval x.model) :
    x.slice b = src ∩ q ⁻¹' {g (iccEnd b)} ∧ (x.endKind b h = none ↔ g (iccEnd b) ∉ Fs) ∧
      (x.endKind b h = none →
        ∃ (Ne : Set Amb) (e : Amb → ℝ), IsOpen Ne ∧ ContDiffOn ℝ ∞ e Ne ∧
          (∀ y ∈ (x.endNear b h : Set W.Carrier), q y ∈ Ne) ∧
          ∀ y ∈ (x.endNear b h : Set W.Carrier), x.endFn b h y = e (q y)) := by
  rcases hx with ⟨a, rfl, -, hsl, hco, hiff⟩ | ⟨a, rfl, -, hsl, hco, hiff⟩
  · exact ⟨hsl b, hiff b, hco b⟩
  · exact ⟨hsl b, hiff b, hco b⟩

theorem exit_of_component {W : CompactCarrier.{0}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
    {A : SmoothDecompositionGeometry W E} {D : CutChoice A} {Bs : Type*} [TopologicalSpace Bs]
    {Dtot : Set Bs}
    (comp : Component D.D₃ ≃ Component Dtot) (Xe : SlimExit A D) {N : ℕ}
    (pc : Fin N → Set Bs) (Q : Fin N → SlimPieceExit A.zero A.cusp → Prop)
    (harc : ∀ i, ∃ jx : Fin Xe.count,
      (comp (Xe.componentEquiv jx)).1 = pc i ∧ Q i (Xe.exit jx))
    (hcov : ∀ jx : Fin Xe.count, ∃ i, (comp (Xe.componentEquiv jx)).1 = pc i)
    (jx : Fin Xe.count) :
    ∃ i, (comp (Xe.componentEquiv jx)).1 = pc i ∧ Q i (Xe.exit jx) := by
  obtain ⟨i, hi⟩ := hcov jx
  obtain ⟨jx', hi', hQ⟩ := harc i
  have h2 : comp (Xe.componentEquiv jx') = comp (Xe.componentEquiv jx) :=
    Subtype.ext (hi'.trans hi.symm)
  have h3 : jx' = jx := Xe.componentEquiv.injective (comp.injective h2)
  subst h3
  exact ⟨i, hi, hQ⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
