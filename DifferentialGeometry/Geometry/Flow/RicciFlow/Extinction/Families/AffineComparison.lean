module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolution.Basic
public import DifferentialGeometry.Analysis.ODE.AffineComparison

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.RicciFlow.Extinction.Families

open CurveShortening

private def factor (rho : ℝ → ℝ) (s t : ℝ) : ℝ :=
  affineComparisonFactor rho s t

private def affine (rho : ℝ → ℝ) (s t z : ℝ) : ℝ :=
  affineComparisonMap rho s t z

private theorem factor_cocycle {rho : ℝ → ℝ} {a b s u t : ℝ}
    (hc : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b)
    (hu : u ∈ Icc a b) (ht : t ∈ Icc a b) :
    factor rho s t = factor rho s u * factor rho u t := by
  simpa only [factor] using affineComparisonFactor_cocycle hc hs hu ht

private theorem affine_cocycle {rho : ℝ → ℝ} {a b s u t : ℝ}
    (hc : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b)
    (hu : u ∈ Icc a b) (ht : t ∈ Icc a b) (z : ℝ) :
    affine rho u t (affine rho s u z) = affine rho s t z := by
  simpa only [affine] using affineComparisonMap_cocycle hc hs hu ht z

private theorem affine_deriv {rho : ℝ → ℝ} {a b s t : ℝ}
    (hc : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (z : ℝ) :
    HasDerivWithinAt (fun v => affine rho s v z)
      (-2 * Real.pi - rho t * affine rho s t z) (Icc a b) t := by
  simpa only [affine] using affineComparisonMap_hasDerivWithinAt hc hs ht z

private theorem factor_bounds {rho : ℝ → ℝ} {a b s t M : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hbound : ∀ v ∈ Icc a b, |rho v| ≤ M) :
    Real.exp (-M * (t - s)) ≤ factor rho s t ∧
      factor rho s t ≤ Real.exp (M * (t - s)) := by
  simpa only [factor] using affineComparisonFactor_bounds hs ht hst hbound

private theorem affine_lipschitz {rho : ℝ → ℝ} {a b s t M : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hM : 0 ≤ M) (hbound : ∀ v ∈ Icc a b, |rho v| ≤ M) (z z' : ℝ) :
    |affine rho s t z' - affine rho s t z| ≤ Real.exp (M * (b - a)) * |z' - z| := by
  simpa only [affine] using affineComparisonMap_lipschitz hs ht hst hM hbound z z'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [SigmaCompactSpace Q] [hT2 : T2Space Q] [hCompact : CompactSpace Q]
    [hNonempty : Nonempty Q] [hBoundary : I.Boundaryless]

def halfScalarMinimum (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := Q)) (t : ℝ) : ℝ :=
  DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum G t / 2

def scalarComparisonBound (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := Q)) (a b : ℝ) : ℝ :=
  sSup ((fun t => |halfScalarMinimum G t|) '' Icc a b)

def affineComparison (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := Q)) (s t z : ℝ) : ℝ :=
  (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor G s t)⁻¹ *
    (z - 2 * Real.pi * ∫ v in s..t, DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor G s v)

omit [SigmaCompactSpace Q] hT2 hCompact hNonempty hBoundary in
private theorem areaIntegratingFactor_eq_factor (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := Q)) (s t : ℝ) :
    DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor G s t = affineComparisonFactor (halfScalarMinimum G) s t := by
  unfold DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor affineComparisonFactor halfScalarMinimum
  rw [intervalIntegral.integral_div]
  congr 1
  ring

omit [SigmaCompactSpace Q] hT2 hCompact hNonempty hBoundary in
private theorem affineComparison_eq_affine (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := Q)) (s t z : ℝ) :
    affineComparison G s t z = affine (halfScalarMinimum G) s t z := by
  unfold affineComparison affine affineComparisonMap
  simp only [← areaIntegratingFactor_eq_factor]

omit [SigmaCompactSpace Q] hT2 hCompact hNonempty hBoundary in
@[simp] theorem affineComparison_self (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := Q)) (s z : ℝ) :
    affineComparison G s s z = z := by
  rw [affineComparison_eq_affine]
  simpa only [affine] using affineComparisonMap_self (halfScalarMinimum G) s z

omit [SigmaCompactSpace Q] hT2 hCompact hNonempty hBoundary in
theorem affineComparison_sub (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := Q)) (s t z z' : ℝ) :
    affineComparison G s t z' - affineComparison G s t z =
      (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor G s t)⁻¹ * (z' - z) := by
  simp only [affineComparison_eq_affine]
  simp only [affine]
  rw [affineComparisonMap_sub, areaIntegratingFactor_eq_factor]

omit [SigmaCompactSpace Q] hT2 hCompact hNonempty hBoundary in
theorem affineComparison_strictMono (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := Q)) (s t : ℝ) :
    StrictMono (affineComparison G s t) := by
  intro z z' h
  have hpos : 0 < DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor G s t := by
    simpa only [DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor] using Real.exp_pos _
  unfold affineComparison
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (inv_pos.mpr hpos)

variable [hConnected : ConnectedSpace Q] {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
include hT2 hCompact hNonempty hBoundary hConnected

omit [SigmaCompactSpace Q] hCompact hNonempty hBoundary hConnected in
private theorem scalar_window_cont (B : RicciBackground (I := I) (M := Q) D a b) :
    Continuous (fun p : Icc a b × Q => B.family.scalar p.1 p.2) := by
  have hraw : ContinuousOn (fun p : ℝ × Q => B.family.scalar p.1 p.2)
      (D.carrier ×ˢ (univ : Set Q)) := by
    simpa only [] using B.equation.scalarCont
  have hmap : Continuous (fun p : Icc a b × Q => ((p.1 : ℝ), p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hmem : ∀ p : Icc a b × Q, ((p.1 : ℝ), p.2) ∈ D.carrier ×ˢ (univ : Set Q) :=
    fun p => ⟨D.regular_subset (B.regular p.1.property), mem_univ p.2⟩
  exact hraw.comp_continuous (f := fun p : Icc a b × Q => ((p.1 : ℝ), p.2)) hmap hmem

omit [SigmaCompactSpace Q] hBoundary hConnected in
theorem rfs_width_flow_background
    (B : RicciBackground (I := I) (M := Q) D a b) :
    ContinuousOn (halfScalarMinimum B.family) (Icc a b) ∧
      (∀ t ∈ Icc a b, ∃ q : Q,
        B.family.scalar t q / 2 = halfScalarMinimum B.family t) ∧
      0 ≤ scalarComparisonBound B.family a b ∧
      (∀ t ∈ Icc a b,
        |halfScalarMinimum B.family t| ≤ scalarComparisonBound B.family a b) ∧
      ∃ t ∈ Icc a b,
        |halfScalarMinimum B.family t| = scalarComparisonBound B.family a b := by
  have hscalar := scalar_window_cont B
  have hcontinuous : ContinuousOn (halfScalarMinimum B.family) (Icc a b) := by
    change ContinuousOn (fun t => DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum B.family t / 2) (Icc a b)
    exact (RicciBackground.continuousOn_scalarMinimum B).div_const (2 : ℝ)
  have hattain : ∀ t ∈ Icc a b, ∃ q : Q, B.family.scalar t q / 2 = halfScalarMinimum B.family t := by
    intro t ht
    have htcont : Continuous (B.family.scalar t) :=
      hscalar.comp (g := fun p : Icc a b × Q => B.family.scalar p.1 p.2)
        (f := fun q : Q => ((⟨t, ht⟩ : Icc a b), q))
        (continuous_const.prodMk continuous_id :
        Continuous (fun q : Q => ((⟨t, ht⟩ : Icc a b), q)))
    obtain ⟨q, _, hq⟩ := (isCompact_univ : IsCompact (univ : Set Q)).exists_sInf_image_eq
      Set.univ_nonempty htcont.continuousOn
    refine ⟨q, ?_⟩
    simpa only [image_univ, halfScalarMinimum, DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.scalarMinimum] using congrArg (fun x : ℝ => x / 2) hq.symm
  obtain ⟨t, ht, hM, hmax⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge
    (nonempty_Icc.mpr B.lt.le) hcontinuous.abs
  have hbound : ∀ v ∈ Icc a b, |halfScalarMinimum B.family v| ≤ scalarComparisonBound B.family a b := by
    intro v hv
    exact (hmax v hv).trans_eq hM.symm
  exact ⟨hcontinuous, hattain, (abs_nonneg _).trans (hbound t ht), hbound, t, ht, hM.symm⟩

omit [SigmaCompactSpace Q] hBoundary hConnected in
theorem areaIntegratingFactor_continuousOn
    (B : RicciBackground (I := I) (M := Q) D a b) {s : ℝ} (hs : s ∈ Icc a b) :
    ContinuousOn (DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor B.family s) (Icc a b) := by
  have hfun : DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor B.family s =
      affineComparisonFactor (halfScalarMinimum B.family) s :=
    funext (areaIntegratingFactor_eq_factor B.family s)
  rw [hfun]
  exact affineComparisonFactor_continuousOn (rfs_width_flow_background B).1 hs

omit [SigmaCompactSpace Q] hBoundary hConnected in
theorem rfs_width_affine_comparison
    (B : RicciBackground (I := I) (M := Q) D a b) :
    (∀ s ∈ Icc a b, ∀ z t, t ∈ Icc a b →
      HasDerivWithinAt (fun v => affineComparison B.family s v z)
        (-2 * Real.pi - halfScalarMinimum B.family t * affineComparison B.family s t z)
        (Icc a b) t) ∧
    (∀ s ∈ Icc a b, ∀ u ∈ Icc s b, ∀ t ∈ Icc u b, ∀ z,
      affineComparison B.family u t (affineComparison B.family s u z) =
        affineComparison B.family s t z) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
      Real.exp (-scalarComparisonBound B.family a b * (t - s)) ≤
          DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor B.family s t ∧
        DifferentialGeometry.Geometry.Flow.CurveShortening.AreaEvolution.Basic.areaIntegratingFactor B.family s t ≤
          Real.exp (scalarComparisonBound B.family a b * (t - s))) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc s b, ∀ z z' : ℝ,
      |affineComparison B.family s t z' - affineComparison B.family s t z| ≤
        Real.exp (scalarComparisonBound B.family a b * (b - a)) * |z' - z|) := by
  obtain ⟨hc, _, hM, hbound, _⟩ := rfs_width_flow_background B
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs z t ht
    simpa only [affineComparison_eq_affine, affine] using affine_deriv hc hs ht z
  · intro s hs u hu t ht z
    have hu' : u ∈ Icc a b := ⟨hs.1.trans hu.1, hu.2⟩
    have ht' : t ∈ Icc a b := ⟨hu'.1.trans ht.1, ht.2⟩
    simpa only [affineComparison_eq_affine, affine] using affine_cocycle hc hs hu' ht' z
  · intro s hs t ht
    have ht' : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2⟩
    simpa only [areaIntegratingFactor_eq_factor, factor] using factor_bounds hs ht' ht.1 hbound
  · intro s hs t ht z z'
    have ht' : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2⟩
    simpa only [affineComparison_eq_affine, affine] using
      affine_lipschitz hs ht' ht.1 hM hbound z z'

end DifferentialGeometry.RicciFlow.Extinction.Families
