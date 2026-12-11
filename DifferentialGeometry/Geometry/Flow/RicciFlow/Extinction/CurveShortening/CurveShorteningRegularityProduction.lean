module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.CurveShorteningRegularityProduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LocalRegularity.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LocalRegularityFrontier
public import DifferentialGeometry.Analysis.SpecialFunctions.Pow.ZPow

@[expose] public section

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}

abbrev productCurveShorteningEstimateStatement (B : RicciBackground (I := I) (M := M) D a b)
    (L₀ Θ₀ delta radius : ℝ) (coefficient : ℕ → ℝ) : Prop :=
  ∀ (lambda : ℝ), 0 < lambda → lambda ≤ 1 →
    ∀ (T : ℝ), a < T → T ≤ b → ∀ J : Set ℝ, (J = Ico a T ∨ J = Icc a T) →
      ∀ c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M, c.IsSolutionOn B.family.metric lambda J →
        c.length B.family.metric lambda a ≤ L₀ →
          c.totalCurvature B.family.metric lambda a ≤ Θ₀ →
          ∀ tstar ∈ Ico a T, ∀ r : ℝ, 0 < r → r ≤ radius →
            r ≤ c.length B.family.metric lambda tstar →
            (∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
              c.arcLength B.family.metric lambda p q tstar = r →
              c.arcTotalCurvature B.family.metric lambda p q tstar ≤ delta) →
            ∀ m x t, t ∈ J → tstar < t → t ≤ tstar + delta * r ^ 2 →
              c.normSq B.family.metric lambda
                (c.iteratedDs B.family.metric lambda m
                  (c.curvatureVector B.family.metric lambda)) x t ≤
                coefficient m * (t - tstar) ^ (-((m : ℤ) + 1))

structure CurveShorteningRegularityEstimate (B : RicciBackground (I := I) (M := M) D a b)
    (L₀ Θ₀ : ℝ) (data : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveShorteningRegularityData) : Prop where
  curve : CurveDerivativeEstimate B L₀ Θ₀ data.delta data.radius data.coefficient
  product : productCurveShorteningEstimateStatement B L₀ Θ₀ data.delta data.radius data.coefficient

structure CurveShorteningRegularityCurveEstimate (B : RicciBackground (I := I) (M := M) D a b)
    (L₀ Θ₀ : ℝ) (data : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveShorteningRegularityData) : Prop where
  curve : CurveDerivativeEstimate B L₀ Θ₀ data.delta data.radius data.coefficient

structure CurveShorteningRegularityProductEstimate (B : RicciBackground (I := I) (M := M) D a b)
    (L₀ Θ₀ : ℝ) (data : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveShorteningRegularityData) : Prop where
  product : productCurveShorteningEstimateStatement B L₀ Θ₀ data.delta data.radius data.coefficient

theorem curveShorteningRegularityEstimate_iff_curve_and_product
    (B : RicciBackground (I := I) (M := M) D a b) (L₀ Θ₀ : ℝ)
    (data : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveShorteningRegularityData) :
    CurveShorteningRegularityEstimate B L₀ Θ₀ data ↔
      CurveShorteningRegularityCurveEstimate B L₀ Θ₀ data ∧
        CurveShorteningRegularityProductEstimate B L₀ Θ₀ data :=
  ⟨fun h => ⟨⟨h.curve⟩, ⟨h.product⟩⟩, fun h => ⟨h.1.curve, h.2.product⟩⟩

theorem curveShorteningRegularityEstimate_mono
    (B : RicciBackground (I := I) (M := M) D a b) (data : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveShorteningRegularityData)
    {L₀ L₀' Θ₀ Θ₀' : ℝ} (hL : L₀ ≤ L₀') (hΘ : Θ₀ ≤ Θ₀')
    (h : CurveShorteningRegularityEstimate B L₀' Θ₀' data) :
    CurveShorteningRegularityEstimate B L₀ Θ₀ data :=
  ⟨fun T hT hTb J hJ c hc hlen hcurv tstar ht r hr hrR hlenr harc m x t htJ hlt hle =>
    h.curve T hT hTb J hJ c hc (le_trans hlen hL) (le_trans hcurv hΘ) tstar ht r hr hrR hlenr harc
      m x t htJ hlt hle,
   fun lambda hlambda hlambda_one T hT hTb J hJ c hc hlen hcurv tstar ht r hr hrR hlenr harc
      m x t htJ hlt hle =>
    h.product lambda hlambda hlambda_one T hT hTb J hJ c hc (le_trans hlen hL) (le_trans hcurv hΘ)
      tstar ht r hr hrR hlenr harc m x t htJ hlt hle⟩

structure CurveShorteningRegularityCurvatureFrontier
    (B : RicciBackground (I := I) (M := M) D a b) (L₀ Θ₀ : ℝ)
    (data : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveShorteningRegularityData) : Prop where
  product : ∀ (lambda : ℝ), 0 < lambda → lambda ≤ 1 →
    ∀ c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M, c.IsSolutionOn B.family.metric lambda (Icc a b) →
      c.length B.family.metric lambda a ≤ L₀ →
      c.totalCurvature B.family.metric lambda a ≤ Θ₀ →
      ∀ tstar ∈ Ico a b, ∀ r : ℝ, 0 < r → r ≤ data.radius →
        r ≤ c.length B.family.metric lambda tstar →
        (∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
          c.arcLength B.family.metric lambda p q tstar = r →
          c.arcTotalCurvature B.family.metric lambda p q tstar ≤ data.delta) →
        ∀ x t, t ∈ Icc a b → tstar < t → t ≤ tstar + data.delta * r ^ 2 →
          c.normSq B.family.metric lambda
            (c.curvatureVector B.family.metric lambda) x t ≤
              data.coefficient 0 * (t - tstar) ^ (-(1 : ℤ))

theorem curveShorteningRegularityCurvatureFrontier_of_estimate
    (B : RicciBackground (I := I) (M := M) D a b) (L₀ Θ₀ : ℝ)
    (data : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveShorteningRegularityData)
    (h : CurveShorteningRegularityEstimate B L₀ Θ₀ data) :
    CurveShorteningRegularityCurvatureFrontier B L₀ Θ₀ data :=
  ⟨fun lambda hlambda hlambda_one c hc hlen hcurv tstar ht r hr hrR hlenr harc x t htJ hlt hle =>
    h.product lambda hlambda hlambda_one b B.lt le_rfl (Icc a b) (Or.inr rfl) c hc hlen hcurv
      tstar ht r hr hrR hlenr harc 0 x t htJ hlt hle⟩

def curveShorteningRegularityInputOfEstimate
    (B : RicciBackground (I := I) (M := M) D a b) (L₀ Θ₀ : ℝ)
    (data : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveShorteningRegularityData)
    (h : CurveShorteningRegularityEstimate B L₀ Θ₀ data) :
    CurveShorteningRegularityInput B L₀ Θ₀ where
  delta := data.delta
  radius := data.radius
  coefficient := fun m => max (data.coefficient m) 1
  delta_pos := data.delta_pos
  delta_lt_one := data.delta_lt_one
  radius_pos := data.radius_pos
  radius_le_one := data.radius_le_one
  coefficient_pos := fun m => lt_of_lt_of_le one_pos (le_max_right (data.coefficient m) 1)
  curve := fun T hT hTb J hJ c hc hlen hcurv tstar ht r hr hrR hlenr harc m x t htJ hlt hle =>
    le_trans (h.curve T hT hTb J hJ c hc hlen hcurv tstar ht r hr hrR hlenr harc m x t htJ hlt hle)
      (mul_le_mul_of_nonneg_right (le_max_left (data.coefficient m) 1)
        (DifferentialGeometry.Analysis.zpow_neg_succ_nonneg hlt.le m))
  product := fun lambda hlambda hlambda_one T hT hTb J hJ c hc hlen hcurv tstar ht r hr hrR hlenr
      harc m x t htJ hlt hle =>
    le_trans (h.product lambda hlambda hlambda_one T hT hTb J hJ c hc hlen hcurv tstar ht r hr hrR
      hlenr harc m x t htJ hlt hle)
      (mul_le_mul_of_nonneg_right (le_max_left (data.coefficient m) 1)
        (DifferentialGeometry.Analysis.zpow_neg_succ_nonneg hlt.le m))

theorem curveShorteningRegularityEstimate_of_input
    (B : RicciBackground (I := I) (M := M) D a b) (L₀ Θ₀ : ℝ)
    (K : CurveShorteningRegularityInput B L₀ Θ₀) :
    CurveShorteningRegularityEstimate B L₀ Θ₀
      { delta := K.delta
        radius := K.radius
        coefficient := K.coefficient
        delta_pos := K.delta_pos
        delta_lt_one := K.delta_lt_one
        radius_pos := K.radius_pos
        radius_le_one := K.radius_le_one } :=
  ⟨K.curve, K.product⟩

theorem curveShorteningRegularityInput_iff_exists_estimate
    (B : RicciBackground (I := I) (M := M) D a b) (L₀ Θ₀ : ℝ) :
    Nonempty (CurveShorteningRegularityInput B L₀ Θ₀) ↔
      ∃ data : DifferentialGeometry.Geometry.Flow.CurveShortening.CurveShorteningRegularityData, CurveShorteningRegularityEstimate B L₀ Θ₀ data :=
  ⟨fun ⟨K⟩ => ⟨_, curveShorteningRegularityEstimate_of_input B L₀ Θ₀ K⟩,
    fun ⟨data, h⟩ => ⟨curveShorteningRegularityInputOfEstimate B L₀ Θ₀ data h⟩⟩

def curveShorteningRegularityInputMono
    (B : RicciBackground (I := I) (M := M) D a b)
    {L₀ L₀' Θ₀ Θ₀' : ℝ} (hL : L₀ ≤ L₀') (hΘ : Θ₀ ≤ Θ₀')
    (K : CurveShorteningRegularityInput B L₀' Θ₀') :
    CurveShorteningRegularityInput B L₀ Θ₀ where
  delta := K.delta
  radius := K.radius
  coefficient := K.coefficient
  delta_pos := K.delta_pos
  delta_lt_one := K.delta_lt_one
  radius_pos := K.radius_pos
  radius_le_one := K.radius_le_one
  coefficient_pos := K.coefficient_pos
  curve := fun T hT hTb J hJ c hc hlen hcurv tstar ht r hr hrR hlenr harc m x t htJ hlt hle =>
    K.curve T hT hTb J hJ c hc (le_trans hlen hL) (le_trans hcurv hΘ) tstar ht r hr hrR hlenr harc
      m x t htJ hlt hle
  product := fun lambda hlambda hlambda_one T hT hTb J hJ c hc hlen hcurv tstar ht r hr hrR hlenr
      harc m x t htJ hlt hle =>
    K.product lambda hlambda hlambda_one T hT hTb J hJ c hc (le_trans hlen hL) (le_trans hcurv hΘ)
      tstar ht r hr hrR hlenr harc m x t htJ hlt hle

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
