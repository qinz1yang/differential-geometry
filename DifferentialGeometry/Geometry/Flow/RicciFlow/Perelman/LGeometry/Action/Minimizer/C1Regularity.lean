module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Regularity.C1
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.CarrierC1Regularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.RegularizedC1Attainment

public section

open DifferentialGeometry.Analysis.Parabolic

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Function Set
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [CompactSpace M] in
theorem lMinCurve_c1
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T a b : Real) (hab : a < b) {m : Nat} (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b) (p : Fin m → M)
    (gamma : Real → M) (hgamma : Continuous gamma)
    (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrc : ∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ))
      (chartAt H (p i)).source)
    (hrep : ∀ i, EqOn (u i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular)
    (hmin : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma (Icc a b) := by
  classical
  obtain ⟨k, s, _q, p', u', hs, _hq, hs0, hslast, _hseg, _hp,
      hsrc', hrep'⟩ := exists_strict_chart_partition (I := I) t htmono p u gamma hsrc hrep
  have hs0a : s 0 = a := hs0.trans ht0
  have hslastb : s (Fin.last k) = b := hslast.trans htlast
  have hk : 0 < k := by
    cases k with
    | zero =>
        exfalso
        apply hab.ne
        exact hs0a.symm.trans ((congrArg s (Fin.ext (by simp))).trans hslastb)
    | succ k => omega
  have hpos : ∀ i : Fin k, s i.castSucc < s i.succ := by
    intro i
    exact hs Fin.castSucc_lt_succ
  exact lRegularizedAction_minimizer_contMDiffOn_one_of_chart_partition (I := I) S hS T a b hk s hs0a hslastb p' gamma
    hgamma u' hpos hsrc' hrep' hreg hmin

end DifferentialGeometry.RicciFlow.Perelman

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Analysis.Parabolic

open Set MeasureTheory
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [TopologicalSpace.PseudoMetrizableSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem lMinCurve_c1_of_absolutelyContinuousOnInterval
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T a b : ℝ) (hab : a < b) (gamma : ℝ → M)
    (hgamma : Manifold.absolutelyContinuousOnInterval I gamma a b)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T gamma) volume a b)
    (hreg : ∀ r ∈ Icc a b, T - r ^ 2 ∈ D.regular)
    (hmin : ∀ delta : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Icc a b) := by
  apply lMinCurve_c1_of_absolutelyContinuousOnInterval_of_spatial_derivatives
    S hS T a b hab gamma hgamma hint D.regular D.regular_subset hreg
    (fun r hr => hreg r (Ioo_subset_Icc_self hr)) _ _ hmin
  · intro p
    have hs := DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_smooth hS.smoothMetric p
      (K := interior (extChartAt I p).target) Subset.rfl
    have hfd := hs.continuousOn_fderiv_of_isOpen
      (D.regular_isOpen.prod isOpen_interior) (by simp)
    have hc := ((ContinuousLinearMap.compL ℝ E (ℝ × E) (E →L[ℝ] E)).flip
      (ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp_continuousOn hfd
    exact hc.congr fun z hz =>
      DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_spatial_fderiv_eq (S.family D) hS.smoothMetric p hz.1 hz.2
  · intro p
    exact (chartScalCov_smooth S hS p).continuousOn.congr fun z hz =>
      (chartScalCov_eq S hS p hz.1 hz.2).symm

end DifferentialGeometry.RicciFlow.Perelman

end
set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Function Set
open scoped ContDiff _root_.Manifold

open DifferentialGeometry.Geometry

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

theorem exists_lRegularizedMinC1On
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T t0 t1 : Real)
    (a b : Real) (hab : a < b)
    (htime : Icc t0 t1 ⊆ D.carrier)
    (hback : ∀ s ∈ Icc a b, T - s ^ 2 ∈ Icc t0 t1)
    (x y : M) (alpha0 : Real → M)
    (halpha0 : ContMDiff (modelWithCornersSelf Real Real) I 1 alpha0)
    (h0a : alpha0 a = x) (h0b : alpha0 b = y)
    (hreg : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.regular) :
    ∃ gamma : Real → M,
      ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma (Icc a b) ∧
        gamma a = x ∧ gamma b = y ∧
        lRegularizedAction S T gamma a b = lRegularizedCostC1 S T a b x y ∧
        ∀ delta : Real → M,
          ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
          delta a = x → delta b = y →
          lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b := by
  obtain ⟨gamma, m, t, p, uLim, _beta, _u, hgamma, hga, hgb, hcost,
      hmin, htmono, ht0, htlast, hsrc, hrep, _rest⟩ :=
    exists_lRegularizedMinC1 (I := I) S hS T t0 t1 a b hab.le htime hback x y
      alpha0 halpha0 h0a h0b hreg
  have hmin' : ∀ delta : Real → M,
      ContMDiff (modelWithCornersSelf Real Real) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b :=
    fun delta hdelta hda hdb => hmin delta hdelta (hda.trans hga) (hdb.trans hgb)
  exact ⟨gamma,
    lMinCurve_c1 (I := I) S hS T a b hab t htmono ht0 htlast p gamma
      hgamma uLim hsrc hrep hreg hmin',
    hga, hgb, hcost, hmin⟩

end DifferentialGeometry.RicciFlow.Perelman

end
