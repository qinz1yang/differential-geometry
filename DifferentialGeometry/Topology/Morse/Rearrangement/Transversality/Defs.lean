module

public import DifferentialGeometry.Topology.Morse.Strip.StripFlow
public import DifferentialGeometry.Topology.Compactness.Separation
public import DifferentialGeometry.Analysis.InnerProductSpace.QuadraticForm
public import DifferentialGeometry.Analysis.ODE.Uniqueness
public import DifferentialGeometry.Topology.Morse.Strip.Foundations.GradientLike
public import DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField
public import DifferentialGeometry.Topology.Morse.NormalCharts
public import DifferentialGeometry.Topology.Morse.Attachment.ModelCell.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace DifferentialGeometry.Topology

open scoped _root_.Manifold ContDiff _root_.Topology
open Set Filter DifferentialGeometry DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Topology.Morse.Attachment.ModelCell (morseNorm morseNormalForm morseNorm_piNorm_le negPart posPart morseNorm_sq_eq_negPart_add_posPart morseNormalForm_split recombine recombine_decompose)
open DifferentialGeometry.Topology.Morse.Attachment (morseNorm_sq_recombine)

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] {f : M → ℝ} {a b : ℝ}
  {crit : Finset M}

namespace GradientLikeStrip

variable (D : GradientLikeStrip I f a b crit)

variable {D}

section AddPush

variable (p : M) (hp : p ∈ crit) (Y : (Fin n → ℝ) → Fin n → ℝ)

def addPush : (x : M) → TangentSpace I x := fun x => D.V x + (D.chart p hp).push Y x

end AddPush

section Twisted

variable (p : M) (hp : p ∈ crit) (η ρ : ℝ) (z : EuclideanSpace ℝ (Fin (D.chart p hp).k))

def twistY : (Fin n → ℝ) → Fin n → ℝ :=
  Morse.Strip.Foundations.twist (D.chart p hp).hk (f p) η ρ z

def twistR (η ρ : ℝ) : ℝ := Real.sqrt (2 * η + 18 * ρ ^ 2 / η)

def twistedV : (x : M) → TangentSpace I x := addPush (D := D) p hp (twistY (D := D) p hp η ρ z)

end Twisted

section Shrink

variable (p : M) (hp : p ∈ crit) (r₀' : ℝ)

def shrinkY : (Fin n → ℝ) → Fin n → ℝ := fun y =>
  Morse.Strip.Foundations.modelField (D.chart p hp).k r₀' y - Morse.Strip.Foundations.modelField (D.chart p hp).k (D.chart p hp).r₀ y

def shrunkV : (x : M) → TangentSpace I x := addPush (D := D) p hp (shrinkY (D := D) p hp r₀')

variable {p hp r₀'}

variable [T2Space M]

open Classical in
def shrinkChart (hr₀' : 0 < r₀') (hle : r₀' ≤ (D.chart p hp).r₀) (q : M) (hq : q ∈ crit) :
    MorseNormalChart I f q :=
  { D.chart q hq with
    r₀ := if q = p then r₀' else (D.chart q hq).r₀
    hr₀ := by split_ifs <;> [exact hr₀'; exact (D.chart q hq).hr₀]
    hr₀R := by
      split_ifs with h
      · subst h; linarith [(D.chart q hq).hr₀R]
      · exact (D.chart q hq).hr₀R }

end Shrink

end GradientLikeStrip

namespace MorseNormalChart

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} {f : M → ℝ} {q : M} (e : MorseNormalChart I f q)

def toE (w : Fin e.k → ℝ) : EuclideanSpace ℝ (Fin e.k) := (EuclideanSpace.equiv (Fin e.k) ℝ).symm w

def sphereParam (ε : ℝ) (w : Fin e.k → ℝ) : Fin n → ℝ :=
  recombine e.hk ((Real.sqrt (2 * ε) / ‖e.toE w‖) • e.toE w) 0

end MorseNormalChart

namespace GradientLikeStrip

variable [T2Space M] [I.Boundaryless] (D : GradientLikeStrip I f a b crit)

def rightTube (p : M) (hp : p ∈ crit) (ε δ : ℝ) : Set (Fin n → ℝ) :=
  {y | morseNormalForm (D.chart p hp).hk (f p) y = f p + ε ∧ ‖negPart (D.chart p hp).hk y‖ ^ 2 ≤ δ}

def leftTube (q : M) (hq : q ∈ crit) (ε δ : ℝ) : Set (Fin n → ℝ) :=
  {y | morseNormalForm (D.chart q hq).hk (f q) y = f q - ε ∧ ‖posPart (D.chart q hq).hk y‖ ^ 2 ≤ δ}

section Sard

variable (p : M) {q : M} (hq : q ∈ crit) (ε c η : ℝ)

def landing (w : Fin (D.chart q hq).k → ℝ) : M :=
  D.flow (c - (f p + η)) (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w)))

variable (hp : p ∈ crit)

def sardMap (w : Fin (D.chart q hq).k → ℝ) : EuclideanSpace ℝ (Fin (D.chart p hp).k) :=
  Morse.Strip.Foundations.scaledNegativePart (D.chart p hp).hk ((D.chart p hp).χ.symm (D.landing p hq ε c η w))

def sardDom : Set (Fin (D.chart q hq).k → ℝ) :=
  {w | w ≠ 0} ∩ D.landing p hq ε c η ⁻¹' ((D.chart p hp).χ '' {y | morseNorm n y < (D.chart p hp).R})

end Sard

end GradientLikeStrip

end

end DifferentialGeometry.Topology
