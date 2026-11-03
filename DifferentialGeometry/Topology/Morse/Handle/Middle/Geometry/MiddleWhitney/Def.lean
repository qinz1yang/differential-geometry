module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.TietzeExtension
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleLevels

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart
  recombine)
open scoped Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.Topology
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

def whitneyDom (m : ℕ) (η : ℝ) : Set (Fin m → ℝ) :=
  {y | coordN y 0 ^ 2 + coordN y 1 ^ 2 < (1 + η) ^ 2 ∧ -η < coordN y 1 ∧
    ∀ j, 2 ≤ j → |coordN y j| < η}

def whitneyA (m r : ℕ) : Set (Fin m → ℝ) :=
  {y | coordN y 1 = 0 ∧ ∀ j, r + 1 ≤ j → coordN y j = 0}

def whitneyB (m r : ℕ) : Set (Fin m → ℝ) :=
  {y | coordN y 0 ^ 2 + coordN y 1 ^ 2 = 1 ∧ ∀ j, 2 ≤ j → j ≤ r → coordN y j = 0}

def whitneyPt (m : ℕ) (σ : ℝ) : Fin m → ℝ := fun i => if (i : ℕ) = 0 then σ else 0

def whitneyHalf : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 ≤ 1 ∧ 0 ≤ y 1}

def whitneyBand (r : ℝ) : Set (Fin 2 → ℝ) :=
  {y | y ∈ whitneyHalf ∧ (y 1 ≤ r ∨ (1 - r) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2)}

def blockMat {m ℓ : ℕ} (A : Fin ℓ → Fin m → ℝ) (B : Fin (m - ℓ) → Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if h : (j : ℕ) < ℓ then A ⟨j, h⟩ i
    else B ⟨(j : ℕ) - ℓ, by have := j.isLt; omega⟩ i

def frameVec {d r N : ℕ} (E : (Fin d → ℝ) → Fin r → (Fin N → ℝ)) (y : Fin d → ℝ)
    (c : Fin r → ℝ) : Fin N → ℝ :=
  ∑ k, c k • E y k

structure IsWhitneyFrame {m ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ + 2 ≤ m)
    (T : (Fin 2 → ℝ) → Fin 2 → (Fin m → ℝ)) (SL : (Fin 2 → ℝ) → Fin ℓ → (Fin m → ℝ))
    (SR : (Fin 2 → ℝ) → Fin (m - ℓ) → (Fin m → ℝ)) : Prop where
  contT : ContinuousOn T whitneyHalf
  indT : ∀ y ∈ whitneyHalf, LinearIndependent ℝ (T y)
  contL : ContinuousOn SL (whitneyHalf ∩ {y | y 1 = 0})
  contR : ContinuousOn SR (whitneyHalf ∩ {y | y 0 ^ 2 + y 1 ^ 2 = 1})
  indL : ∀ y ∈ whitneyHalf, y 1 = 0 → LinearIndependent ℝ (Fin.cons (T y 1) (SL y))
  headL : ∀ y ∈ whitneyHalf, y 1 = 0 → SL y ⟨0, by omega⟩ = T y 0
  indR : ∀ y ∈ whitneyHalf, y 0 ^ 2 + y 1 ^ 2 = 1 →
    LinearIndependent ℝ (Fin.cons (y 0 • T y 0 + y 1 • T y 1) (SR y))
  headR : ∀ y ∈ whitneyHalf, y 0 ^ 2 + y 1 ^ 2 = 1 →
    SR y ⟨0, by omega⟩ = (-(y 1)) • T y 0 + y 0 • T y 1
  sign : SignType.sign (blockMat (SL ![-1, 0]) (SR ![-1, 0])).det =
    -SignType.sign (blockMat (SL ![1, 0]) (SR ![1, 0])).det
  det_ne : (blockMat (SL ![-1, 0]) (SR ![-1, 0])).det ≠ 0

def whitneyAngle (y : Fin 2 → ℝ) : ℝ :=
  Real.pi / 2 - 2 * Real.arctan (y 0 / (Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1))

def isInjImmersionOn (I : ModelWithCorners ℝ (Fin n → ℝ) H) {m : ℕ} (ψ : (Fin m → ℝ) → M)
    (Q : Set (Fin m → ℝ)) : Prop :=
  (∀ y ∈ Q, Function.Injective (mfderiv 𝓘(ℝ, Fin m → ℝ) I ψ y)) ∧ InjOn ψ Q

namespace GradientLikeStrip
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

structure WhitneyDisc (D : GradientLikeStrip I f a b crit) (c : ℝ) {p q : M} (hp : p ∈ crit)
    (hq : q ∈ crit) (ε : ℝ) (x₁ x₂ : M) where
  W : Set (Fin 2 → ℝ)
  isOpen_W : IsOpen W
  half_subset : whitneyHalf ⊆ W
  ψ : (Fin 2 → ℝ) → M
  smooth : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ ψ W
  immersion : ∀ y ∈ W, Function.Injective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I ψ y)
  inj : InjOn ψ W
  level : ∀ y ∈ W, f (ψ y) = c
  memA : ∀ y ∈ W, ψ y ∈ D.leftSphere q hq ε c ↔ y 1 = 0
  memB : ∀ y ∈ W, ψ y ∈ D.rightSphere p hp ε c ↔ y 0 ^ 2 + y 1 ^ 2 = 1
  transA : ∀ y ∈ W, y 1 = 0 →
    fderiv ℝ (fun y => D.leftCoord q hq ε (ψ y)) y (Pi.single 1 1) ≠ 0
  transB : ∀ y ∈ W, y 0 ^ 2 + y 1 ^ 2 = 1 → fderiv ℝ (fun y => D.rightCoord p hp ε (ψ y)) y y ≠ 0
  corner₁ : ψ ![-1, 0] = x₁
  corner₂ : ψ ![1, 0] = x₂

structure IsWhitneyCollar (D : GradientLikeStrip I f a b crit) (c : ℝ) {p q : M} (hp : p ∈ crit)
    (hq : q ∈ crit) (ε : ℝ) (x₁ x₂ : M) (N : Set (Fin 2 → ℝ)) (ψ : (Fin 2 → ℝ) → M) : Prop where
  isOpen_N : IsOpen N
  smooth : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ ψ N
  immersion : ∀ y ∈ N, Function.Injective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I ψ y)
  inj : InjOn ψ N
  level : ∀ y ∈ N, f (ψ y) = c
  memA : ∀ y ∈ N, ψ y ∈ D.leftSphere q hq ε c ↔ y 1 = 0
  memB : ∀ y ∈ N, ψ y ∈ D.rightSphere p hp ε c ↔ y 0 ^ 2 + y 1 ^ 2 = 1
  transA : ∀ y ∈ N, y 1 = 0 →
    fderiv ℝ (fun y => D.leftCoord q hq ε (ψ y)) y (Pi.single 1 1) ≠ 0
  transB : ∀ y ∈ N, y 0 ^ 2 + y 1 ^ 2 = 1 → fderiv ℝ (fun y => D.rightCoord p hp ε (ψ y)) y y ≠ 0
  corner₁ : ψ ![-1, 0] = x₁
  corner₂ : ψ ![1, 0] = x₂

structure IsCornerChart (D : GradientLikeStrip I f a b crit) (c : ℝ) {p q : M} (hp : p ∈ crit)
    (hq : q ∈ crit) (ε : ℝ) (ℓ : ℕ) (x : M) (U : Set (Fin (n - 1) → ℝ))
    (φ : (Fin (n - 1) → ℝ) → M) : Prop where
  isOpen_U : IsOpen U
  zero_mem : (0 : Fin (n - 1) → ℝ) ∈ U
  smooth : ContMDiffOn 𝓘(ℝ, Fin (n - 1) → ℝ) I ∞ φ U
  immersion : ∀ y ∈ U, Function.Injective (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ y)
  inj : InjOn φ U
  level : ∀ y ∈ U, f (φ y) = c
  center : φ 0 = x
  coordR : ∀ y ∈ U, ∀ i : Fin (D.chart p hp).k, D.rightCoord p hp ε (φ y) i = coordN y i
  coordL : ∀ y ∈ U, ∀ i : Fin (n - (D.chart q hq).k), D.leftCoord q hq ε (φ y) i = coordN y (ℓ + i)
  memL : ∀ y ∈ U, φ y ∈ D.leftSphere q hq ε c ↔ ∀ j, ℓ ≤ j → coordN y j = 0
  memR : ∀ y ∈ U, φ y ∈ D.rightSphere p hp ε c ↔ ∀ j, j < ℓ → coordN y j = 0
  open_image : ∀ V ⊆ U, IsOpen V → ∃ G : Set M, IsOpen G ∧ φ '' V = G ∩ f ⁻¹' {c}

structure IsWhitneyArcs (D : GradientLikeStrip I f a b crit) (c : ℝ) {p q : M} (hp : p ∈ crit)
    (hq : q ∈ crit) (ε : ℝ) (ℓ : ℕ) (φ₁ φ₂ : (Fin (n - 1) → ℝ) → M) (U₁ U₂ : Set (Fin (n - 1) → ℝ))
    (γA γB : ℝ → M) (a₁ a₂ b₁ b₂ : Fin (n - 1) → ℝ) (δ : ℝ) : Prop where
  hδ : 0 < δ
  smoothA : ContMDiff 𝓘(ℝ, ℝ) I ∞ γA
  smoothB : ContMDiff 𝓘(ℝ, ℝ) I ∞ γB
  immA : ∀ t ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I γA t 1 ≠ 0
  immB : ∀ t ∈ Icc (0 : ℝ) Real.pi, mfderiv 𝓘(ℝ, ℝ) I γB t 1 ≠ 0
  injA : InjOn γA (Icc (-1) 1)
  injB : InjOn γB (Icc 0 Real.pi)
  memA : ∀ t ∈ Icc (-1 : ℝ) 1, γA t ∈ D.leftSphere q hq ε c ∧
    (γA t ∈ D.rightSphere p hp ε c ↔ t = -1 ∨ t = 1)
  memB : ∀ t ∈ Icc (0 : ℝ) Real.pi, γB t ∈ D.rightSphere p hp ε c ∧
    (γB t ∈ D.leftSphere q hq ε c ↔ t = 0 ∨ t = Real.pi)
  dirA : a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ (∀ j, ℓ ≤ j → coordN a₁ j = 0) ∧ ∀ j, ℓ ≤ j → coordN a₂ j = 0
  dirB : b₁ ≠ 0 ∧ b₂ ≠ 0 ∧ (∀ j, j < ℓ → coordN b₁ j = 0) ∧ ∀ j, j < ℓ → coordN b₂ j = 0
  endA₁ : ∀ t, |t + 1| < δ → (t + 1) • a₁ ∈ U₁ ∧ γA t = φ₁ ((t + 1) • a₁)
  endA₂ : ∀ t, |t - 1| < δ → (1 - t) • a₂ ∈ U₂ ∧ γA t = φ₂ ((1 - t) • a₂)
  endB₂ : ∀ t, |t| < δ → t • b₂ ∈ U₂ ∧ γB t = φ₂ (t • b₂)
  endB₁ : ∀ t, |t - Real.pi| < δ → (Real.pi - t) • b₁ ∈ U₁ ∧ γB t = φ₁ ((Real.pi - t) • b₁)

end GradientLikeStrip

end DifferentialGeometry.Topology
end
