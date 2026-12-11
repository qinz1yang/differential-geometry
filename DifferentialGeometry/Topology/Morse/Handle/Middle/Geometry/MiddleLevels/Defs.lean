module

public import DifferentialGeometry.Topology.Morse.Cancellation.Setup.CancelModel
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Homology.MiddleHandleHomology
public import DifferentialGeometry.Analysis.ODE.Flow.IsotopyGenerator

@[expose] public section

set_option autoImplicit false

open Set Filter
open DifferentialGeometry.Topology.Morse.Attachment.ModelCell (morseNorm morseNormalForm negPart posPart
  recombine)

namespace DifferentialGeometry.Topology

open scoped _root_.Manifold ContDiff _root_.Topology

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

namespace GradientLikeStrip

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

def sphereUnion (D : GradientLikeStrip I f a b crit) (L R : Finset M) (ε c : ℝ) : Set M :=
  (⋃ (q : M) (hq : q ∈ crit) (_ : q ∈ L), D.leftSphere q hq ε c) ∪
    ⋃ (p : M) (hp : p ∈ crit) (_ : p ∈ R), D.rightSphere p hp ε c

end GradientLikeStrip

def coordN {m : ℕ} (y : Fin m → ℝ) (j : ℕ) : ℝ := if h : j < m then y ⟨j, h⟩ else 0

namespace GradientLikeStrip

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

structure CollarChart (D : GradientLikeStrip I f a b crit) (c κ : ℝ) where
  U : Set (Fin (n - 1) → ℝ)
  isOpen_U : IsOpen U
  φ : (Fin (n - 1) → ℝ) → M
  smooth : ContMDiffOn 𝓘(ℝ, Fin (n - 1) → ℝ) I ∞ φ U
  immersion : ∀ y ∈ U, Function.Injective (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ y)
  inj : InjOn φ U
  level : ∀ y ∈ U, f (φ y) = c
  open_image : ∀ V ⊆ U, IsOpen V → ∃ G : Set M, IsOpen G ∧ φ '' V = G ∩ f ⁻¹' {c}
  hκ : 0 < κ
  strip : a ≤ c - κ ∧ c + κ ≤ b
  avoid : ∀ y ∈ U, ∀ s ∈ Icc (-κ) κ, ∀ x (hx : x ∈ crit),
    D.flow s (φ y) ∉ (D.chart x hx).χ '' {z | morseNorm n z < D.rm x hx}

def CollarChart.realizes {D : GradientLikeStrip I f a b crit} {c κ : ℝ} (Ch : D.CollarChart c κ)
    (K : Set (Fin (n - 1) → ℝ)) (H₁ : (Fin (n - 1) → ℝ) → (Fin (n - 1) → ℝ))
    (Z : (x : M) → TangentSpace I x) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    IsCompact (tsupport Z) ∧ (∀ x, dfV I f Z x = 0) ∧
    tsupport Z ⊆ (fun p : (Fin (n - 1) → ℝ) × ℝ => D.flow p.2 (Ch.φ p.1)) '' (K ×ˢ Ioo (-κ) κ) ∧
    ∀ E : GradientLikeStrip I f a b crit, (∀ x, E.V x = D.V x + Z x) →
      ∀ y ∈ Ch.U, E.flow (2 * κ) (D.flow (-κ) (Ch.φ y)) = D.flow κ (Ch.φ (H₁ y))

end GradientLikeStrip

structure LevelField (I : ModelWithCorners ℝ (Fin n → ℝ) H) [IsManifold I ∞ M] (f : M → ℝ) where
  Y : (x : M) → TangentSpace I x
  smooth : ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M))
  compact : IsCompact (tsupport Y)
  level : ∀ x, dfV I f Y x = 0

namespace LevelField

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ}

def flow (Z : LevelField I f) (t : ℝ) (x : M) : M :=
  DifferentialGeometry.Analysis.ODE.curveAt Z.Y
    (DifferentialGeometry.Analysis.ODE.exists_globalIntegralCurve_of_compactSupport Z.Y Z.smooth
      Z.compact) x t

end LevelField

section FlowCharts

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

def flowChart {f : M → ℝ} (d r : ℕ) (Ys : Fin r → LevelField I f) (base : (Fin d → ℝ) → M) {m : ℕ}
    (y : Fin m → ℝ) : M :=
  (List.finRange r).foldl (fun x j => (Ys j).flow (coordN y (d + j)) x) (base fun i => coordN y i)

end FlowCharts

end

end DifferentialGeometry.Topology
