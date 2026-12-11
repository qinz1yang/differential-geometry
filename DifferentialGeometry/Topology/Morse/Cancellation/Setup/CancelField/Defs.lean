module

public import DifferentialGeometry.Topology.Morse.Cancellation.Setup.CancelTransverse

@[expose] public section

open Set Filter

namespace DifferentialGeometry.Topology

open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Topology.Morse.Attachment.ModelCell (morseNorm morseNormalForm negPart posPart
  recombine morseNorm_sq_eq_negPart_add_posPart morseNormalForm_split recombine_decompose)
open DifferentialGeometry.Topology.Morse.Cancellation.Setup

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H}

variable {f : M → ℝ}


namespace GradientLikeStrip

variable [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

namespace IndexZeroCancellingPair

variable [DecidableEq M] {a' b' : ℝ} {p q : M} (c : IndexZeroCancellingPair I f a' b' p q)

def m' : ℝ := 3 / c.e.r₀ + 3 / c.d.r₀ + 1

def lo₁ : ℝ := c.c₁ - c.η / 4
def lo₂ : ℝ := c.c₁ + c.η / 4
def hi₁ : ℝ := c.c₂ - c.η / 4
def hi₂ : ℝ := c.c₂ + c.η / 4

def ρA : ℝ := Real.sqrt (2 * c.ε₁ - c.η / 2)
def ρB : ℝ := Real.sqrt (2 * c.ε₁ + c.η / 2)

def uA : ℝ := Real.sqrt (2 * c.ε₂ - c.η / 2)
def uB : ℝ := Real.sqrt (2 * c.ε₂ + c.η / 2)

def e₁ : Fin n → ℝ := (Real.sqrt (2 * c.ε))⁻¹ • c.y₀

def σ : ℝ := if c.i = 0 then 1 else -1

def e₀' : Fin n → ℝ := e₀ c.d.hk c.hkq

def pBall' : Set M := c.e.χ '' {y | morseNorm n y ^ 2 < 3 * c.ε}

def qBall' : Set M := c.d.χ '' {y | morseNorm n y ^ 2 < 3 * c.ε}

def orientedChartTube : Set M := c.openChartTube ∩ {x | 0 < c.σ * uq c.d.hk c.hkq (c.w x)}

def ψm (x : M) : ℝ := plateau c.lo₁ c.lo₂ c.hi₁ c.hi₂ (f x)

def ψm' (x : M) : ℝ := plateau (c.c₁ - c.η / 2) c.lo₁ c.hi₂ (c.c₂ + c.η / 2) (f x)

def pTransverseField (y : Fin n → ℝ) : Fin n → ℝ :=
  mfderiv I 𝓘(ℝ, Fin n → ℝ) c.e.χ.symm (c.e.χ y) (c.transverseField (c.e.χ y))

def qTransverseField (y : Fin n → ℝ) : Fin n → ℝ :=
  mfderiv I 𝓘(ℝ, Fin n → ℝ) c.d.χ.symm (c.d.χ y) (c.transverseField (c.d.χ y))

def lam : ℝ := 1 / (c.ε₂ - c.η) + 1

structure CancelConsts where
  δ : ℝ
  δ' : ℝ
  τ : ℝ
  hδ : 0 < δ
  hδδ' : 2 * δ < δ'
  hδ'ε : δ' ^ 2 < c.ε
  hτ : 0 < τ
  hτ1 : τ ^ 2 ≤ 1 / 4
  hdB : ∀ y : Fin n → ℝ, morseNorm n y ^ 2 < 3 * c.ε → c.e.χ y ∈ c.orientedChartTube →
    0 < ‖c.ζ (c.e.χ y)‖ → ‖c.ζ (c.e.χ y)‖ < δ' →
    axialDefectDeriv c.e₁ y (c.pTransverseField y) < 0
  hcone : ∀ y : Fin n → ℝ, c.ρA ≤ morseNorm n y → morseNorm n y ≤ c.ρB →
    perpSq c.e₁ y < (τ ^ 2 + 2 * δ ^ 2 / c.ρA ^ 2) * morseNorm n y ^ 2 →
    0 < axial c.e₁ y →
    c.e.χ y ∈ c.orientedChartTube ∧ ‖c.ζ (c.e.χ y)‖ < δ'


namespace CancelConsts

variable {c} (k : c.CancelConsts)

def βm (x : M) : ℝ := cut (k.δ ^ 2) ((2 * k.δ) ^ 2) (‖c.ζ x‖ ^ 2)

def βm' (x : M) : ℝ := cut ((2 * k.δ) ^ 2) (k.δ' ^ 2) (‖c.ζ x‖ ^ 2)

def pPerturbationField : (Fin n → ℝ) → Fin n → ℝ := Morse.Cancellation.Setup.pPerturbationField c.m' k.δ k.τ c.ρA c.ρB c.e₁

def qPerturbationField : (Fin n → ℝ) → Fin n → ℝ := Morse.Cancellation.Setup.qPerturbationField c.d.hk c.hkq k.δ k.τ c.σ c.m' c.uA c.uB

def middlePerturbation (x : M) : TangentSpace I x :=
  (2 * (k.βm x * c.ψm x)) • (-c.D.V x) + (2 * (c.lam * (k.βm' x * c.ψm' x))) • c.transverseField x

def localizedMiddlePerturbation : (x : M) → TangentSpace I x :=
  fun x =>
    (Set.indicator (M := Fin n → ℝ) c.orientedChartTube (fun x => (k.middlePerturbation x : Fin n → ℝ)) x :
      Fin n → ℝ)

def cancellationField : (x : M) → TangentSpace I x :=
  fun x => c.D.V x + c.e.push k.pPerturbationField x + c.d.push k.qPerturbationField x + k.localizedMiddlePerturbation x

def qTubeCoordinates : Set (Fin n → ℝ) :=
  {y | morseNorm n y ^ 2 ≤ 2 * k.δ' ^ 2 + 2 * c.ε₂ ∧ 0 ≤ c.σ * uq c.d.hk c.hkq y}

def closedFlowTube : Set M :=
  {x | f x ∈ Icc (c.c₁ - c.η / 2) (c.c₂ + c.η / 2)} ∩
    c.D.π c.c₂ ⁻¹' (c.d.χ '' k.qTubeCoordinates)

def perturbationSupportRegion : Set M :=
  c.e.χ '' pSupportRegion k.δ k.τ c.e₁ c.ρB ∪ c.d.χ '' qSupportRegion c.d.hk c.hkq k.δ k.τ c.σ c.uB ∪ k.closedFlowTube


end CancelConsts

section Holonomy

open scoped RealInnerProductSpace

def sheet (v : EuclideanSpace ℝ (Fin (n - c.d.k))) : Fin n → ℝ :=
  (c.σ * Real.sqrt (2 * c.ε₂ + ‖v‖ ^ 2)) • c.e₀' + recombine c.d.hk 0 v

def flowedSheet (v : EuclideanSpace ℝ (Fin (n - c.d.k))) : M :=
  c.D.flow (c.c₂ - c.c₁) (c.d.χ (c.sheet v))

def pSheetCoordinates (v : EuclideanSpace ℝ (Fin (n - c.d.k))) : Fin n → ℝ := c.e.χ.symm (c.flowedSheet v)

def sheetProjection (y : Fin n → ℝ) : EuclideanSpace ℝ (Fin (n - c.d.k)) :=
  posPart c.d.hk (c.d.χ.symm (c.D.flow (c.c₁ - c.c₂) (c.e.χ y)))

def perpL (e₁ : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.id ℝ _ - (dotL e₁).smulRight e₁

def transverseSheetMap (v : EuclideanSpace ℝ (Fin (n - c.d.k))) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (perp c.e₁ (c.pSheetCoordinates v))


end Holonomy

end IndexZeroCancellingPair

end GradientLikeStrip

end

end DifferentialGeometry.Topology
