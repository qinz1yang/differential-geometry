module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.MetricLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.Regularity
public import DifferentialGeometry.Geometry.Metric.Convergence.Compactness.ChartGramRegularity
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.RiemannTensor
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CoordRiemann

public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Coordinates.Frame
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M] [IsManifold I 1 M]

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : Foundations.PointedFlowSeq (I := I)}
variable {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
variable {subseq : Nat → Nat}
variable (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)

omit [NeZero (Module.finrank ℝ E)] in
theorem ricciCont_window
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ}
    {β ψ : Real}
    (cLow : Real) (hcLow : 0 < cLow)
    (hbound : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : IsManifold I ∞ P.M := P.smooth
      ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ →
        ∀ (y : Foundations.SourceDomain (I := I) Φ k)
          (v : letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomCharted (I := I) Φ k
            TangentSpace I y),
          cLow * R.inner (y : P.M) v v ≤
            letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomCharted (I := I) Φ k
            letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomSmooth (I := I) Φ k
            (sourceMetric (I := I) Φ k t).inner y v v)
    (hcovTail : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : T2Space P.M := P.t2
        letI : IsManifold I ∞ P.M := P.smooth
        letI : SigmaCompactSpace P.M := P.sigmaCompact
      ∀ q : Nat, q ≤ 2 → ∃ C : Real, ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ →
        ∀ z : P.M, z ∈ bf.grow k →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
            (gSeqExt (I := I) Φ R bf hsrc k t) R z ≤ C)
    (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc β ψ)
    (hkcont : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : T2Space P.M := P.t2
        letI : IsManifold I ∞ P.M := P.smooth
        letI : SigmaCompactSpace P.M := P.sigmaCompact
      ∀ (k : Nat) (x₀ : P.M) (i j : Fin (Module.finrank Real E)),
        ContinuousOn
          (fun q : Real × P.M =>
            chartRicciTensor (I := I) (gSeqExt (I := I) Φ R bf hsrc (co.φ k) q.1)
              x₀ i j (extChartAt I x₀ q.2))
          (Set.Icc β ψ ×ˢ
            (chartLeviCivitaGoodSet (I := I) x₀ ∩ bf.grow (co.φ k)))) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 2 (Set.Icc β ψ)
      (fun t x => metricRicciAt (I := I) (co.gInf t) x) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace H P.M
  let lam : Real := min cLow 1
  have hlam : 0 < lam := by
    change 0 < min cLow 1
    exact lt_min hcLow one_pos
  have hlowSeqAll : ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ →
      ∀ (x : P.M) (v : TangentSpace I x),
        lam * R.inner x v v ≤ (gSeqExt (I := I) Φ R bf hsrc k t).inner x v v := by
    intro k t ht x v
    exact gSeqExt_lower (I := I) Φ R bf hsrc cLow β ψ hcLow hbound k t ht x v
  have hlowInfAll : ∀ (t : Real), t ∈ Set.Icc β ψ →
      ∀ (x : P.M) (v : TangentSpace I x),
        lam * R.inner x v v ≤ (co.gInf t).inner x v v :=
    FlowMetricConvergenceData.lower_of (I := I) (Φ := Φ) co
      (fun k t ht x v => hlowSeqAll (co.φ k) t ht x v)
  choose C hC using hcovTail
  let Cmax : Real := max (C 0 (by omega)) (max (C 1 (by omega)) (C 2 le_rfl))
  let B0 : Real := max 0 (Cmax + 1)
  have hCmax : ∀ (a : Nat) (ha : a ≤ 2), C a ha ≤ Cmax := by
    intro a ha
    interval_cases a
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hric : ∀ x₀ : P.M, ∃ Kc : Set P.M, IsCompact Kc ∧ Kc ∈ 𝓝 x₀ ∧
      Kc ⊆ chartLeviCivitaGoodSet (I := I) x₀ ∧
      ∀ i j : Fin (Module.finrank ℝ E),
        ContinuousOn
          (fun q : ℝ × P.M =>
            chartRicciTensor (I := I) (co.gInf q.1)
              x₀ i j (extChartAt I x₀ q.2))
          (Set.Icc β ψ ×ˢ Kc) := by
      intro x₀
      obtain ⟨Kc, hKcc, hxKc, hKcgood⟩ :=
        exists_compact_subset (x := x₀) (chartLeviCivitaGoodSet_isOpen (I := I) x₀)
          (self_mem_chartLeviCivitaGoodSet (I := I) (α := x₀))
      obtain ⟨kgrow, hkgrow⟩ := bf.grow_cover Kc hKcc
      refine ⟨Kc, hKcc,
        Filter.mem_of_superset (isOpen_interior.mem_nhds hxKc) interior_subset,
        hKcgood, ?_⟩
      intro i j
      have hKchart : Kc ⊆ (chartAt H x₀).source := by
        intro y hy
        rw [← extChartAt_source_eq_chartAt_source (I := I)]
        exact (hKcgood hy).1.1
      have hbddSeq : ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ → ∀ y ∈ Kc, ∀ a : Nat, a ≤ 2 →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a
            (gSeqExt (I := I) Φ R bf hsrc (co.φ (k + kgrow)) t) R y ≤ B0 := by
        intro k t ht y hy a ha
        have hgrow : Kc ⊆ bf.grow (co.φ (k + kgrow)) :=
          hkgrow _ (le_trans (Nat.le_add_left kgrow k) (co.strictMono.id_le (k + kgrow)))
        exact (hC a ha (co.φ (k + kgrow)) t ht y (hgrow hy)).trans
          ((hCmax a ha).trans
            ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)))
      have hconv : ∀ ε : Real, 0 < ε → ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k →
          ∀ t ∈ Set.Icc β ψ,
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) Kc 2
              (gSeqExt (I := I) Φ R bf hsrc (co.φ (k + kgrow)) t) (co.gInf t) R < ε := by
        intro ε hε
        obtain ⟨k0, hk0⟩ := co.convergence Kc hKcc 2 ε hε
        refine ⟨k0, fun k hk t ht => hk0 (k + kgrow) ?_ t ht⟩
        exact le_trans hk (Nat.le_add_right k kgrow)
      obtain ⟨kconv, hkconv⟩ := hconv 1 one_pos
      have hbddInf : ∀ (t : Real), t ∈ Set.Icc β ψ → ∀ y ∈ Kc, ∀ a : Nat, a ≤ 2 →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a (co.gInf t) R y ≤ B0 := by
        intro t ht y hy a ha
        have hdiff : DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (co.gInf t)
            (gSeqExt (I := I) Φ R bf hsrc (co.φ (kconv + kgrow)) t) R y < 1 := by
          rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNorm_symm (I := I) a (co.gInf t)
            (gSeqExt (I := I) Φ R bf hsrc (co.φ (kconv + kgrow)) t) R y]
          exact (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup (I := I) hKcc ha
            (gSeqExt (I := I) Φ R bf hsrc (co.φ (kconv + kgrow)) t) (co.gInf t) R hy).trans_lt
              (hkconv kconv le_rfl t ht)
        have htri := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covNorm_le_add (I := I) a (co.gInf t)
          (gSeqExt (I := I) Φ R bf hsrc (co.φ (kconv + kgrow)) t) R y
        calc
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a (co.gInf t) R y
              ≤ DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a
                  (gSeqExt (I := I) Φ R bf hsrc (co.φ (kconv + kgrow)) t) R y +
                DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (co.gInf t)
                  (gSeqExt (I := I) Φ R bf hsrc (co.φ (kconv + kgrow)) t) R y := htri
          _ ≤ Cmax + 1 := add_le_add
            ((hC a ha _ t ht y (hkgrow _
              (le_trans (Nat.le_add_left kgrow kconv) (co.strictMono.id_le (kconv + kgrow))) hy)).trans
              (hCmax a ha)) hdiff.le
          _ ≤ B0 := le_max_right _ _
      have hlowSeq : ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ → ∀ y ∈ Kc, ∀ ξ : TangentSpace I y,
          lam * R.inner y ξ ξ ≤
            (gSeqExt (I := I) Φ R bf hsrc (co.φ (k + kgrow)) t).inner y ξ ξ :=
        fun k t ht y _ ξ => hlowSeqAll (co.φ (k + kgrow)) t ht y ξ
      have hlowInf : ∀ (t : Real), t ∈ Set.Icc β ψ → ∀ y ∈ Kc, ∀ ξ : TangentSpace I y,
          lam * R.inner y ξ ξ ≤ (co.gInf t).inner y ξ ξ :=
        fun t ht y _ ξ => hlowInfAll t ht y ξ
      have hkcontK : ∀ k : Nat, ContinuousOn
          (fun q : Real × P.M =>
            chartRicciTensor (I := I)
              (gSeqExt (I := I) Φ R bf hsrc (co.φ (k + kgrow)) q.1) x₀ i j
              (extChartAt I x₀ q.2))
          (Set.Icc β ψ ×ˢ Kc) := by
        intro k
        refine (hkcont (k + kgrow) x₀ i j).mono (Set.prod_mono Set.Subset.rfl ?_)
        intro y hy
        exact ⟨hKcgood hy,
          hkgrow _ (le_trans (Nat.le_add_left kgrow k) (co.strictMono.id_le (k + kgrow))) hy⟩
      exact DifferentialGeometry.Geometry.Metric.Convergence.Curvature.chartRicciLim_contOn (I := I) R x₀ hKcc hKchart
        (fun k t => gSeqExt (I := I) Φ R bf hsrc (co.φ (k + kgrow)) t) (co.gInf)
        β ψ lam B0 hlam hlowSeq hlowInf hbddSeq hbddInf hconv i j hkcontK
  choose Kc hKcc hKcn hKcgood hKch using hric
  apply DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet_of_chartBasisComp (N := Kc) (hN := hKcn)
  intro x₀ idx
  have hmap : ContinuousOn (fun q : {t : ℝ // t ∈ Set.Icc β ψ} × P.M => ((q.1 : ℝ), q.2))
      {q : {t : ℝ // t ∈ Set.Icc β ψ} × P.M | q.2 ∈ Kc x₀} :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
  have hmaps : Set.MapsTo (fun q : {t : ℝ // t ∈ Set.Icc β ψ} × P.M => ((q.1 : ℝ), q.2))
      {q : {t : ℝ // t ∈ Set.Icc β ψ} × P.M | q.2 ∈ Kc x₀}
      (Set.Icc β ψ ×ˢ Kc x₀) :=
    fun q hq => ⟨q.1.2, hq⟩
  refine (((hKch x₀ (idx 0) (idx 1)).comp hmap hmaps)).congr ?_
  intro q hq
  have hq' : q.2 ∈ chartLeviCivitaGoodSet (I := I) x₀ := hKcgood x₀ hq
  have hvec : (fun k : Fin 2 => chartBasisVecFiber (I := I) x₀ (idx k) q.2) =
      vec2 (chartBasisVecFiber (I := I) x₀ (idx 0) q.2)
        (chartBasisVecFiber (I := I) x₀ (idx 1) q.2) := by
    funext k
    fin_cases k <;> rfl
  change metricRicciAt (I := I) (co.gInf (q.1 : ℝ)) q.2
      (fun k : Fin 2 => chartBasisVecFiber (I := I) x₀ (idx k) q.2)
    = chartRicciTensor (I := I) (co.gInf (q.1 : ℝ)) x₀ (idx 0) (idx 1)
        (extChartAt I x₀ q.2)
  rw [hvec, metricRicciAt_apply_eq_ricciTensor]
  exact ricciTensor_chartBasisVec_alpha_eq (I := I) (co.gInf (q.1 : ℝ)) x₀ (idx 0) (idx 1) hq'

omit [NeZero (Module.finrank ℝ E)] in
theorem rm04Cont_window
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} (htgt : TargetIsSigmaCompact Φ)
    {β ψ : Real} (hwin : Set.Icc β ψ ⊆ X.D.carrier)
    (cLow : Real) (hcLow : 0 < cLow)
    (hbound : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : IsManifold I ∞ P.M := P.smooth
      ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ →
        ∀ (y : Foundations.SourceDomain (I := I) Φ k)
          (v : letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomCharted (I := I) Φ k
            TangentSpace I y),
          cLow * R.inner (y : P.M) v v ≤
            letI : TopologicalSpace (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomCharted (I := I) Φ k
            letI : IsManifold I ∞ (Foundations.SourceDomain (I := I) Φ k) :=
              Foundations.sourceDomSmooth (I := I) Φ k
            (sourceMetric (I := I) Φ k t).inner y v v)
    (hcovTail : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : T2Space P.M := P.t2
        letI : IsManifold I ∞ P.M := P.smooth
        letI : SigmaCompactSpace P.M := P.sigmaCompact
      ∀ q : Nat, q ≤ 2 → ∃ C : Real, ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ →
        ∀ z : P.M, z ∈ bf.grow k →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
            (gSeqExt (I := I) Φ R bf hsrc k t) R z ≤ C)
    (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc β ψ)
    (hkcont : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : T2Space P.M := P.t2
        letI : IsManifold I ∞ P.M := P.smooth
        letI : SigmaCompactSpace P.M := P.sigmaCompact
      ∀ (k : Nat) (x₀ : P.M) (i j k' l : Fin (Module.finrank Real E)),
        ContinuousOn
          (fun q : Real × P.M =>
            chartRiemannTensor (I := I) (gSeqExt (I := I) Φ R bf hsrc (co.φ k) q.1)
              x₀ i j k' l (extChartAt I x₀ q.2))
          (Set.Icc β ψ ×ˢ
            (chartLeviCivitaGoodSet (I := I) x₀ ∩ bf.grow (co.φ k)))) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 4 (Set.Icc β ψ)
      (fun t x => metricRm04At (I := I) (co.gInf t) x) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : IsManifold I 1 P.M :=
    IsManifold.of_le (I := I) (M := P.M) (n := ∞) (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace H P.M
  let lam : Real := min cLow 1
  have hlam : 0 < lam := by
    change 0 < min cLow 1
    exact lt_min hcLow one_pos
  have hlowSeqAll : ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ →
      ∀ (x : P.M) (v : TangentSpace I x),
        lam * R.inner x v v ≤ (gSeqExt (I := I) Φ R bf hsrc k t).inner x v v := by
    intro k t ht x v
    exact gSeqExt_lower (I := I) Φ R bf hsrc cLow β ψ hcLow hbound k t ht x v
  have hlowInfAll : ∀ (t : Real), t ∈ Set.Icc β ψ →
      ∀ (x : P.M) (v : TangentSpace I x),
        lam * R.inner x v v ≤ (co.gInf t).inner x v v :=
    FlowMetricConvergenceData.lower_of (I := I) (Φ := Φ) co
      (fun k t ht x v => hlowSeqAll (co.φ k) t ht x v)
  choose C hC using hcovTail
  let Cmax : Real := max (C 0 (by omega)) (max (C 1 (by omega)) (C 2 le_rfl))
  let B0 : Real := max 0 (Cmax + 1)
  have hCmax : ∀ (a : Nat) (ha : a ≤ 2), C a ha ≤ Cmax := by
    intro a ha
    interval_cases a
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hric : ∀ x₀ : P.M, ∃ Kc : Set P.M, IsCompact Kc ∧ Kc ∈ 𝓝 x₀ ∧
      Kc ⊆ chartLeviCivitaGoodSet (I := I) x₀ ∧
      (∀ i j k' l : Fin (Module.finrank ℝ E),
        ContinuousOn
          (fun q : ℝ × P.M =>
            chartRiemannTensor (I := I) (co.gInf q.1)
              x₀ i j k' l (extChartAt I x₀ q.2))
          (Set.Icc β ψ ×ˢ Kc)) ∧
      ∀ i j : Fin (Module.finrank ℝ E),
        ContinuousOn
          (fun q : ℝ × P.M =>
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (co.gInf q.1)
              x₀ q.2 i j)
          (Set.Icc β ψ ×ˢ Kc) := by
      intro x₀
      obtain ⟨Kc, hKcc, hxKc, hKcgood⟩ :=
        exists_compact_subset (x := x₀) (chartLeviCivitaGoodSet_isOpen (I := I) x₀)
          (self_mem_chartLeviCivitaGoodSet (I := I) (α := x₀))
      obtain ⟨kgrow, hkgrow⟩ := bf.grow_cover Kc hKcc
      have hKcbase : Kc ⊆ (trivializationAt E (TangentSpace I) x₀).baseSet :=
        fun y hy => chartLeviCivitaGoodSet_mem_baseSet (I := I) (hKcgood hy)
      refine ⟨Kc, hKcc,
        Filter.mem_of_superset (isOpen_interior.mem_nhds hxKc) interior_subset,
        hKcgood, ?_, ?_⟩
      · intro i j k' l
        have hKchart : Kc ⊆ (chartAt H x₀).source := by
          intro y hy
          rw [← extChartAt_source_eq_chartAt_source (I := I)]
          exact (hKcgood hy).1.1
        have hbddSeq : ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ → ∀ y ∈ Kc, ∀ a : Nat, a ≤ 2 →
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a
              (gSeqExt (I := I) Φ R bf hsrc (co.φ (k + kgrow)) t) R y ≤ B0 := by
          intro k t ht y hy a ha
          have hgrow : Kc ⊆ bf.grow (co.φ (k + kgrow)) :=
            hkgrow _ (le_trans (Nat.le_add_left kgrow k) (co.strictMono.id_le (k + kgrow)))
          exact (hC a ha (co.φ (k + kgrow)) t ht y (hgrow hy)).trans
            ((hCmax a ha).trans
              ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)))
        have hconv : ∀ ε : Real, 0 < ε → ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k →
            ∀ t ∈ Set.Icc β ψ,
              DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) Kc 2
                (gSeqExt (I := I) Φ R bf hsrc (co.φ (k + kgrow)) t) (co.gInf t) R < ε := by
          intro ε hε
          obtain ⟨k0, hk0⟩ := co.convergence Kc hKcc 2 ε hε
          refine ⟨k0, fun k hk t ht => hk0 (k + kgrow) ?_ t ht⟩
          exact le_trans hk (Nat.le_add_right k kgrow)
        obtain ⟨kconv, hkconv⟩ := hconv 1 one_pos
        have hbddInf : ∀ (t : Real), t ∈ Set.Icc β ψ → ∀ y ∈ Kc, ∀ a : Nat, a ≤ 2 →
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a (co.gInf t) R y ≤ B0 := by
          intro t ht y hy a ha
          have hdiff : DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (co.gInf t)
              (gSeqExt (I := I) Φ R bf hsrc (co.φ (kconv + kgrow)) t) R y < 1 := by
            rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNorm_symm (I := I) a (co.gInf t)
              (gSeqExt (I := I) Φ R bf hsrc (co.φ (kconv + kgrow)) t) R y]
            exact (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup (I := I) hKcc ha
              (gSeqExt (I := I) Φ R bf hsrc (co.φ (kconv + kgrow)) t) (co.gInf t) R hy).trans_lt
                (hkconv kconv le_rfl t ht)
          have htri := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covNorm_le_add (I := I) a (co.gInf t)
            (gSeqExt (I := I) Φ R bf hsrc (co.φ (kconv + kgrow)) t) R y
          calc
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a (co.gInf t) R y
                ≤ DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a
                    (gSeqExt (I := I) Φ R bf hsrc (co.φ (kconv + kgrow)) t) R y +
                  DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (co.gInf t)
                    (gSeqExt (I := I) Φ R bf hsrc (co.φ (kconv + kgrow)) t) R y := htri
            _ ≤ Cmax + 1 := add_le_add
              ((hC a ha _ t ht y (hkgrow _
                (le_trans (Nat.le_add_left kgrow kconv)
                  (co.strictMono.id_le (kconv + kgrow))) hy)).trans
                (hCmax a ha)) hdiff.le
            _ ≤ B0 := le_max_right _ _
        have hlowSeq : ∀ (k : Nat) (t : Real), t ∈ Set.Icc β ψ → ∀ y ∈ Kc, ∀ ξ : TangentSpace I y,
            lam * R.inner y ξ ξ ≤
              (gSeqExt (I := I) Φ R bf hsrc (co.φ (k + kgrow)) t).inner y ξ ξ :=
          fun k t ht y _ ξ => hlowSeqAll (co.φ (k + kgrow)) t ht y ξ
        have hlowInf : ∀ (t : Real), t ∈ Set.Icc β ψ → ∀ y ∈ Kc, ∀ ξ : TangentSpace I y,
            lam * R.inner y ξ ξ ≤ (co.gInf t).inner y ξ ξ :=
          fun t ht y _ ξ => hlowInfAll t ht y ξ
        have hkcontK : ∀ k : Nat, ContinuousOn
            (fun q : Real × P.M =>
              chartRiemannTensor (I := I)
                (gSeqExt (I := I) Φ R bf hsrc (co.φ (k + kgrow)) q.1) x₀ i j k' l
                (extChartAt I x₀ q.2))
            (Set.Icc β ψ ×ˢ Kc) := by
          intro k
          refine (hkcont (k + kgrow) x₀ i j k' l).mono (Set.prod_mono Set.Subset.rfl ?_)
          intro y hy
          exact ⟨hKcgood hy,
            hkgrow _ (le_trans (Nat.le_add_left kgrow k) (co.strictMono.id_le (k + kgrow))) hy⟩
        exact DifferentialGeometry.Geometry.Metric.Convergence.Curvature.chartRiemannLim_contOn (I := I) R x₀ hKcc hKchart
          (fun k t => gSeqExt (I := I) Φ R bf hsrc (co.φ (k + kgrow)) t) (co.gInf)
          β ψ lam B0 hlam hlowSeq hlowInf hbddSeq hbddInf hconv i j k' l hkcontK
      · intro i j
        refine (DifferentialGeometry.Geometry.Metric.Convergence.Compactness.chartGramLim_contOn (I := I)
          (fun k t => gSeqExt (I := I) Φ R bf hsrc (co.φ (k + kgrow)) t) (co.gInf) R β ψ
          (fun K hK ε hε => ?_) x₀ i j (fun k => ?_)).mono
          (Set.prod_mono Set.Subset.rfl hKcbase)
        · obtain ⟨k0, hk0⟩ := co.convergencePt K hK 0 ε hε
          exact ⟨k0, fun k hk t ht x hx => hk0 (k + kgrow) (le_trans hk (Nat.le_add_right k kgrow))
            t ht 0 le_rfl x hx⟩
        · exact (gSeqExt_gram_cont (I := I) Φ R bf hsrc htgt (co.φ (k + kgrow)) x₀ i j).mono
            (Set.prod_mono hwin Set.Subset.rfl)
  choose Kc hKcc hKcn hKcgood hKch hKcg using hric
  apply DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet_of_chartBasisComp (N := Kc) (hN := hKcn)
  intro x₀ idx
  have hmap : ContinuousOn (fun q : {t : ℝ // t ∈ Set.Icc β ψ} × P.M => ((q.1 : ℝ), q.2))
      {q : {t : ℝ // t ∈ Set.Icc β ψ} × P.M | q.2 ∈ Kc x₀} :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
  have hmaps : Set.MapsTo (fun q : {t : ℝ // t ∈ Set.Icc β ψ} × P.M => ((q.1 : ℝ), q.2))
      {q : {t : ℝ // t ∈ Set.Icc β ψ} × P.M | q.2 ∈ Kc x₀}
      (Set.Icc β ψ ×ˢ Kc x₀) :=
    fun q hq => ⟨q.1.2, hq⟩
  have hsum : ContinuousOn
      (fun q : ℝ × P.M =>
        ∑ l : Fin (Module.finrank ℝ E),
          chartRiemannTensor (I := I) (co.gInf (q.1 : ℝ)) x₀ (idx 2) (idx 0) (idx 1) l
              (extChartAt I x₀ q.2) *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (co.gInf (q.1 : ℝ)) x₀ q.2 (idx 3) l)
      (Set.Icc β ψ ×ˢ Kc x₀) := by
    refine continuousOn_finsetSum _ (fun l _ => ?_)
    exact (hKch x₀ (idx 2) (idx 0) (idx 1) l).mul (hKcg x₀ (idx 3) l)
  refine ((hsum.comp hmap hmaps)).congr ?_
  intro q hq
  have hq' : q.2 ∈ chartLeviCivitaGoodSet (I := I) x₀ := hKcgood x₀ hq
  simp only [Function.comp_apply]
  exact coord_eq (I := I) (co.gInf (q.1 : ℝ)) x₀ idx hq'


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData
