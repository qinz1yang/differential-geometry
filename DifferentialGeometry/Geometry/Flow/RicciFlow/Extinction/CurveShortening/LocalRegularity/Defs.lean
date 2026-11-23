module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Product
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CurveMap

def arcLength (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M) (p q t : ℝ) : ℝ :=
  ∫ x in p..q, c.speed g x t

def arcTotalCurvature (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (p q t : ℝ) : ℝ :=
  ∫ x in p..q, c.curvature g x t * c.speed g x t

def arcEnergy (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M) (p q t : ℝ) : ℝ :=
  ∫ x in p..q, c.curvatureSq g x t * c.speed g x t

structure SliceRegularity (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) : Prop where
  speed_continuous : Continuous fun x => c.speed g x t
  curvatureSq_continuous : Continuous fun x => c.curvatureSq g x t
  curvatureSq_speed_periodic : Function.Periodic (fun x => c.curvatureSq g x t * c.speed g x t) 1

end CurveMap

namespace ProductCurve

structure SliceRegularity (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda t : ℝ) : Prop where
  speed_continuous : Continuous fun x => c.speed g lambda x t
  curvatureSq_continuous : Continuous fun x => c.curvatureSq g lambda x t
  curvatureSq_speed_periodic :
    Function.Periodic (fun x => c.curvatureSq g lambda x t * c.speed g lambda x t) 1

end ProductCurve

variable [SigmaCompactSpace M] [t2M : T2Space M]

variable [compactM : CompactSpace M] [nonemptyM : Nonempty M] [hBoundary : I.Boundaryless]
include t2M compactM nonemptyM hBoundary
variable {D : RealTimeInterval} {a b : ℝ}

structure CurveShorteningRegularityInput (B : RicciBackground (I := I) (M := M) D a b)
    (L₀ Θ₀ : ℝ) where
  delta : ℝ
  radius : ℝ
  coefficient : ℕ → ℝ
  delta_pos : 0 < delta
  delta_lt_one : delta < 1
  radius_pos : 0 < radius
  radius_le_one : radius ≤ 1
  coefficient_pos : ∀ m, 0 < coefficient m
  curve : ∀ (T : ℝ), a < T → T ≤ b → ∀ J : Set ℝ, (J = Ico a T ∨ J = Icc a T) →
    ∀ c : CurveMap M, c.IsSolutionOn B.family.metric J →
      c.length B.family.metric a ≤ L₀ → c.totalCurvature B.family.metric a ≤ Θ₀ →
      ∀ tstar ∈ Ico a T, ∀ r : ℝ, 0 < r → r ≤ radius →
        r ≤ c.length B.family.metric tstar →
        (∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
          c.arcLength B.family.metric p q tstar = r →
          c.arcTotalCurvature B.family.metric p q tstar ≤ delta) →
        ∀ m x t, t ∈ J → tstar < t → t ≤ tstar + delta * r ^ 2 →
          c.normSq B.family.metric
            (c.iteratedDs B.family.metric m (c.curvatureVector B.family.metric)) x t ≤
              coefficient m * (t - tstar) ^ (-((m : ℤ) + 1))
  product : ∀ lambda : ℝ, 0 < lambda → lambda ≤ 1 →
    ∀ (T : ℝ), a < T → T ≤ b → ∀ J : Set ℝ, (J = Ico a T ∨ J = Icc a T) →
    ∀ c : ProductCurve M, c.IsSolutionOn B.family.metric lambda J →
      c.length B.family.metric lambda a ≤ L₀ → c.totalCurvature B.family.metric lambda a ≤ Θ₀ →
      ∀ tstar ∈ Ico a T, ∀ r : ℝ, 0 < r → r ≤ radius →
        r ≤ c.length B.family.metric lambda tstar →
        (∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
          c.arcLength B.family.metric lambda p q tstar = r →
          c.arcTotalCurvature B.family.metric lambda p q tstar ≤ delta) →
        ∀ m x t, t ∈ J → tstar < t → t ≤ tstar + delta * r ^ 2 →
          c.normSq B.family.metric lambda
            (c.iteratedDs B.family.metric lambda m (c.curvatureVector B.family.metric lambda)) x t ≤
              coefficient m * (t - tstar) ^ (-((m : ℤ) + 1))

structure CurveShorteningEnergyInput (B : RicciBackground (I := I) (M := M) D a b)
    (L₀ : ℝ) where
  slice_product : ∀ lambda : ℝ, 0 < lambda → lambda ≤ 1 →
    ∀ (T : ℝ), a < T → T ≤ b → ∀ J : Set ℝ, (J = Ico a T ∨ J = Icc a T) →
    ∀ c : ProductCurve M, c.IsSolutionOn B.family.metric lambda J →
      c.length B.family.metric lambda a ≤ L₀ →
      ∀ t ∈ J, c.SliceRegularity B.family.metric lambda t
  energy : ∀ (T : ℝ), a < T → T ≤ b → ∀ J : Set ℝ, (J = Ico a T ∨ J = Icc a T) →
    ∀ c : CurveMap M, c.IsSolutionOn B.family.metric J → c.length B.family.metric a ≤ L₀ →
      ∀ s u : ℝ, a ≤ s → s ≤ u → u ∈ J →
        IntegrableOn (c.energy B.family.metric) (Icc s u) ∧
          (∫ v in s..u, c.energy B.family.metric v) ≤ Real.exp (B.B₀ * (b - a)) * L₀
  energy_product : ∀ lambda : ℝ, 0 < lambda → lambda ≤ 1 →
    ∀ (T : ℝ), a < T → T ≤ b → ∀ J : Set ℝ, (J = Ico a T ∨ J = Icc a T) →
    ∀ c : ProductCurve M, c.IsSolutionOn B.family.metric lambda J →
      c.length B.family.metric lambda a ≤ L₀ →
      ∀ s u : ℝ, a ≤ s → s ≤ u → u ∈ J →
        IntegrableOn (c.energy B.family.metric lambda) (Icc s u) ∧
          (∫ v in s..u, c.energy B.family.metric lambda v) ≤ Real.exp (B.B₀ * (b - a)) * L₀

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
