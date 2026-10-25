import DifferentialGeometry.Geometry.Connection.LeviCivita.Variation.MetricDerivative
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
import DifferentialGeometry.Geometry.Connection.LeviCivita.Variation.Hessian

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Operator

open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional Real E] [IsManifold I ∞ M] [T2Space M]

theorem hessianSec_hasDerivAt
    [I.Boundaryless]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (f : Real → M → Real) (hfs : ∀ r, ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) (f r))
    (ft : M → Real) (hft : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) ft)
    {t : Real}
    (hf : ∀ y, ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun p : Real × M => f p.1 p.2) (t, y))
    (ht : ∀ y, HasDerivAt (fun r => f r y) (ft y) t)
    (x : M) (v w : TangentSpace I x) :
    HasDerivAt
      (fun r => hessianSec (I := I) cov hcov (f r) (hfs r) x (vec2 (I := I) v w))
      (hessianSec (I := I) cov hcov ft hft x (vec2 (I := I) v w)) t :=
  DifferentialGeometry.Geometry.Connection.hasDerivAt_hessianSec
    cov hcov f hfs ft hft hf ht x v w

end DifferentialGeometry.Geometry.Operator

end

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Operator

open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

theorem hessianSec_leviCivita_hasDerivAt
    (g : Real → SmoothRiemannianMetric I M)
    (h : Tensor0SField (𝕜 := Real) (I := I) (M := M) (n := ∞) 2) (t : Real)
    (hg : ∀ x v w, HasDerivAt (fun r => (g r).inner x v w) (h x (vec2 v w)) t)
    (hgs : ∀ (Y Z : ContMDiffSection I E ∞ (TangentSpace I)), ∀ x,
      ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) 2
        (fun p : Real × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x))
    (f : Real → M → Real) (hfs : ∀ r, ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) (f r))
    (ft : M → Real) (hft : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) ft)
    (hf : ∀ y, ContMDiffAt (𝓘(Real, Real).prod I) 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun p : Real × M => f p.1 p.2) (t, y))
    (ht : ∀ y, HasDerivAt (fun r => f r y) (ft y) t)
    (x : M) (slots : Fin 2 → TangentSpace I x) :
    HasDerivAt
      (fun r => hessianSec (I := I) (LeviCivita (g r))
        (leviCivita_contMDiffCovariantDerivativeLocally (g r)) (f r) (hfs r) x slots)
      ((hessianSec (I := I) (LeviCivita (g t))
          (leviCivita_contMDiffCovariantDerivativeLocally (g t)) ft hft x -
        bilinearCovectorComp (I := I) (leviCivitaVariation g t x)
          (duSec (I := I) (f t) (hfs t) x)) slots) t := by
  exact DifferentialGeometry.Geometry.Connection.hasDerivAt_hessianSec_leviCivita
    g h t hg hgs f hfs ft hft hf ht x slots

end DifferentialGeometry.Geometry.Operator

end
