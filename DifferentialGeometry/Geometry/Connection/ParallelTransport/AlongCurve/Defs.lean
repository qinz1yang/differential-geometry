module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import DifferentialGeometry.Geometry.Geodesic.Equation.Defs
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram

@[expose] public section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace AlongCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Geodesic

@[ext] structure SectionAlongCurve (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (_γ : ℝ → M) where
  toFun : ℝ → E

namespace SectionAlongCurve

variable {γ : ℝ → M}

def zero : SectionAlongCurve I M γ := ⟨fun _ => 0⟩

def add (X Y : SectionAlongCurve I M γ) : SectionAlongCurve I M γ :=
  ⟨fun t => X.toFun t + Y.toFun t⟩

def neg (X : SectionAlongCurve I M γ) : SectionAlongCurve I M γ :=
  ⟨fun t => - X.toFun t⟩

def sub (X Y : SectionAlongCurve I M γ) : SectionAlongCurve I M γ :=
  ⟨fun t => X.toFun t - Y.toFun t⟩

def smul (a : ℝ) (X : SectionAlongCurve I M γ) : SectionAlongCurve I M γ :=
  ⟨fun t => a • X.toFun t⟩

omit [Module.Finite ℝ E] in
def smulFun (f : ℝ → ℝ) (X : SectionAlongCurve I M γ) : SectionAlongCurve I M γ :=
  ⟨fun t => f t • X.toFun t⟩

def ContMDiffOnInChart (n : WithTop ℕ∞) (X : SectionAlongCurve I M γ) (s : Set ℝ) : Prop :=
  ContDiffOn ℝ n X.toFun s

def ContMDiffAtInChart (n : WithTop ℕ∞) (X : SectionAlongCurve I M γ) (t : ℝ) : Prop :=
  ContDiffAt ℝ n X.toFun t

def DifferentiableOnAlong (X : SectionAlongCurve I M γ) (s : Set ℝ) : Prop :=
  DifferentiableOn ℝ X.toFun s

def DifferentiableAtAlong (X : SectionAlongCurve I M γ) (t : ℝ) : Prop :=
  DifferentiableAt ℝ X.toFun t

end SectionAlongCurve

def chartCurve (α : M) (γ : ℝ → M) : ℝ → E :=
  fun t => extChartAt I α (γ t)

def chartCovDerivAlong (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (X : ℝ → E) (t : ℝ) : E :=
  deriv X t +
    chartChristoffelContraction (I := I) g α
      (deriv (chartCurve (I := I) α γ) t) (X t)
      (chartCurve (I := I) α γ t)

def IsCovDerivAlongChart (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (uPrime : ℝ → E) (Y W : ℝ → E) (s : Set ℝ) : Prop :=
  (∀ t ∈ s, HasDerivAt (chartCurve (I := I) α γ) (uPrime t) t) ∧
    ∀ t ∈ s, HasDerivAt Y
      (W t - chartChristoffelContraction (I := I) g α (uPrime t) (Y t)
          (chartCurve (I := I) α γ t)) t

def IsParallelChart (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (uPrime : ℝ → E) (Y : ℝ → E) (s : Set ℝ) : Prop :=
  IsCovDerivAlongChart (I := I) g α γ uPrime Y (fun _ => (0 : E)) s

def HasParallelTransportChart (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (uPrime : ℝ → E) (t₀ : ℝ) (v₀ : E) (Y : ℝ → E) (s : Set ℝ) : Prop :=
  IsParallelChart (I := I) g α γ uPrime Y s ∧ Y t₀ = v₀

section MetricCompatibilityAlongCurve

open DifferentialGeometry.Integral.DivergenceTheorem

variable {g : SmoothRiemannianMetric I M} {α : M} {γ : ℝ → M}

def chartSectionCoord (X : ℝ → E) (i : Fin (Module.finrank ℝ E)) : ℝ → ℝ :=
  fun t => chartCoord (E := E) i (X t)

def chartGramAlongCurve (g : SmoothRiemannianMetric I M) (α : M) (γ : ℝ → M)
    (V W : ℝ → E) (t : ℝ) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    chartGramOnE (I := I) g α i j (chartCurve (I := I) α γ t) *
      chartCoord (E := E) i (V t) * chartCoord (E := E) j (W t)

end MetricCompatibilityAlongCurve

end AlongCurve
end Riemannian
end Geometry
end DifferentialGeometry
