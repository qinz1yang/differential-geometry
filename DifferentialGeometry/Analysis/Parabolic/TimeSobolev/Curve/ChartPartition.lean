import DifferentialGeometry.Analysis.Calculus.Manifold.AbsolutelyContinuous
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Curve.Partition
import DifferentialGeometry.Topology.Manifold.CurveChart.Subdivision

noncomputable section

open Filter Function Set
open scoped Manifold ContDiff Topology Interval

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
theorem exists_timeH1_chart_partition_of_absolutelyContinuous
    {a b : ℝ} (hab : a ≤ b) {alpha : ℝ → M}
    (hAC : Manifold.absolutelyContinuousOnInterval I alpha a b)
    (hpiece : ∀ (A B : ℝ), A ≤ B → Icc A B ⊆ Icc a b → ∀ p : M,
      MapsTo alpha (Icc A B) (chartAt H p).source →
      ∃ u : timeH1 E (B - A),
        EqOn u.toFun (fun r => extChartAt I p (alpha (A + r))) (Icc 0 (B - A)) ∧
        u.deriv =ᵐ[timeMeasure (B - A)]
          deriv (fun r => extChartAt I p (alpha (A + r)))) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (p : Fin m → M)
      (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i)),
      t 0 = a ∧ Monotone t ∧ t (Fin.last m) = b ∧
      (∀ i, MapsTo alpha (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source) ∧
      (∀ i, EqOn (u i).toFun (fun r => extChartAt I (p i) (alpha (t i.castSucc + r)))
        (Icc 0 (partitionIntervalLength t i))) ∧
      ∀ i, (u i).deriv =ᵐ[timeMeasure (partitionIntervalLength t i)]
        deriv (fun r => extChartAt I (p i) (alpha (t i.castSucc + r))) := by
  have hc : ContinuousOn alpha (Icc a b) := hAC.1.mono Icc_subset_uIcc
  obtain ⟨q, hq0, hqmono, ⟨m, hqm⟩, hpieces⟩ :=
    DifferentialGeometry.Geometry.exists_chart_subdivision (H := H) hab hc
  let t : Fin (m + 1) → ℝ := fun i => (q i).1
  have htmono : Monotone t := fun i j hij => hqmono hij
  have ht0 : t 0 = a := congrArg Subtype.val hq0
  have htlast : t (Fin.last m) = b := congrArg Subtype.val (hqm m le_rfl)
  choose p hp using fun i : Fin m => hpieces i
  have hseg (i : Fin m) : t i.castSucc ≤ t i.succ := htmono Fin.castSucc_lt_succ.le
  have hsub (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc a b := by
    intro s hs
    exact ⟨(q i.castSucc).property.1.trans hs.1, hs.2.trans (q i.succ).property.2⟩
  have hsrc (i : Fin m) : MapsTo alpha
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source := by
    simpa only [t, Fin.val_castSucc, Fin.val_succ] using hp i
  choose u hu using fun i : Fin m =>
    hpiece (t i.castSucc) (t i.succ) (hseg i) (hsub i) (p i) (hsrc i)
  exact ⟨m, t, p, u, ht0, htmono, htlast, hsrc, fun i => (hu i).1, fun i => (hu i).2⟩

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
