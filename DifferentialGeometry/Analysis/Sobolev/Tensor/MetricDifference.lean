module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Jet.CompactBound
public import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Wkp.Basic
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Metric.IntrinsicThirdJet
public import DifferentialGeometry.Geometry.Metric.Convergence.Compactness.Precompactness

public section

section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Family
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma norm_iteratedFDeriv_mul_le_uniform_three
    (f g : E → ℝ) (s : Set E) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (P R : ℝ) (hP : 0 ≤ P) (hR : 0 ≤ R)
    (x : E) (hx : x ∈ s)
    (hf_bound : ∀ l : ℕ, l ≤ 3 → ‖iteratedFDerivWithin ℝ l f s x‖ ≤ P)
    (hg_bound : ∀ l : ℕ, l ≤ 3 → ‖iteratedFDerivWithin ℝ l g s x‖ ≤ R)
    (j : ℕ) (hj : j ≤ 3) :
    ‖iteratedFDeriv ℝ j (fun z => f z * g z) x‖ ≤
      ∑ q ∈ Finset.range 4,
        ∑ l ∈ Finset.range (q + 1), (q.choose l : ℝ) * P * R := by
  have hLeib := norm_iteratedFDerivWithin_mul_le
    (𝕜 := ℝ) (f := f) (g := g) (n := j) hf hg
    (hs.uniqueDiffOn (𝕜 := ℝ)) hx (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ)
    (f := fun z => f z * g z) j hs hx] at hLeib
  have hterm : ∀ l ∈ Finset.range (j + 1),
      (j.choose l : ℝ) * ‖iteratedFDerivWithin ℝ l f s x‖ *
          ‖iteratedFDerivWithin ℝ (j - l) g s x‖ ≤
        (j.choose l : ℝ) * P * R := by
    intro l hl
    have hlj : l ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    have hchoose : 0 ≤ (j.choose l : ℝ) := Nat.cast_nonneg _
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (hf_bound l (hlj.trans hj)) hchoose)
      (hg_bound (j - l) ((Nat.sub_le j l).trans hj))
      (norm_nonneg _) (mul_nonneg hchoose hP)
  exact hLeib.trans ((Finset.sum_le_sum hterm).trans
    (Finset.single_le_sum
      (f := fun q : ℕ =>
        ∑ l ∈ Finset.range (q + 1), (q.choose l : ℝ) * P * R)
      (fun q _ => Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hP) hR)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))

omit [BoundarylessManifold I M] in
private lemma metricDifference_raw_chart_derivative_le
    (gBase g : SmoothRiemannianMetric I M)
    (α : M) (a c : Fin (Module.finrank ℝ E))
    (Q : ℝ) (hQ : 0 ≤ Q)
    (hseq : ∀ m : ℕ, m ≤ 3 → ∀ x ∈ tsupport
      ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
      ‖iteratedFDeriv ℝ m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a c)
        (extChartAt I α x)‖ ≤ Q)
    (hbase : ∀ m : ℕ, m ≤ 3 → ∀ x ∈ tsupport
      ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
      ‖iteratedFDeriv ℝ m (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) gBase α a c)
        (extChartAt I α x)‖ ≤ Q)
    (m : ℕ) (hm : m ≤ 3) (y : EuclN)
    (hyK : y ∈ Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) α) :
    ‖iteratedFDeriv ℝ m
      (tensorComponentEuclideanChart (I := I) (M := M) gBase 0 2
        (metricDifferenceCcTensor (I := I) (M := M) gBase g) α
        (![] : Fin 0 → Fin (Module.finrank ℝ E)) ![a, c]) y‖ ≤
      ∑ q ∈ Finset.range 4,
        ‖((toEuclidean (E := E)).symm : EuclN →L[ℝ] E)‖ ^ q * (Q + Q) := by
  classical
  let e : E ≃L[ℝ] EuclN := toEuclidean (E := E)
  let T : SmoothCcTensor gBase 0 2 :=
    metricDifferenceCcTensor (I := I) (M := M) gBase g
  rw [Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel] at hyK
  obtain ⟨z, ⟨x, hx, hxz⟩, hzy⟩ := hyK
  have hcoord : e.symm y = extChartAt I α x := by
    calc
      e.symm y = e.symm (toEuclidean (E := E) z) := by rw [hzy]
      _ = z := e.symm_apply_apply z
      _ = extChartAt I α x := hxz.symm
  have hx_source : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source]
    exact Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate (I := I) (M := M) α hx
  have hx_int : extChartAt I α x ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hx_source)
  have hy_int : e.symm y ∈ interior (extChartAt I α).target := by rwa [hcoord]
  have hbridge := norm_iteratedFDeriv_rawPullR_le_iteratedFDerivWithin_rawCompOnE
    (I := I) (M := M) gBase T α ![a, c] m hy_int
  have hrawComp :
      ‖iteratedFDerivWithin ℝ m
        (tensorChartComponentOnModel (I := I) (M := M) gBase T α ![a, c])
        (interior (extChartAt I α).target) (e.symm y)‖ ≤ Q + Q := by
    have heq := Intrinsic.DeTurckCoefficients.Metric.gramDiff_eqOn (I := I) (M := M) gBase g gBase α a c
    change Set.EqOn
      (fun w : E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a c w -
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) gBase α a c w)
      (tensorChartComponentOnModel (I := I) (M := M) gBase T α ![a, c])
      (interior (extChartAt I α).target) at heq
    rw [← iteratedFDerivWithin_congr (𝕜 := ℝ) heq hy_int m]
    rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) m isOpen_interior hy_int]
    have hseq_cd : ContDiffAt ℝ ∞
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a c) (e.symm y) :=
      ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) g α a c).mono
        interior_subset).contDiffAt (isOpen_interior.mem_nhds hy_int)
    have hbase_cd : ContDiffAt ℝ ∞
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) gBase α a c) (e.symm y) :=
      ((DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_contDiffOn (I := I) gBase α a c).mono
        interior_subset).contDiffAt (isOpen_interior.mem_nhds hy_int)
    change ‖iteratedFDeriv ℝ m
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α a c - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) gBase α a c)
      (e.symm y)‖ ≤ Q + Q
    rw [iteratedFDeriv_sub_apply
      (hseq_cd.of_le (by exact_mod_cast le_top))
      (hbase_cd.of_le (by exact_mod_cast le_top))]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [hcoord]
      exact hseq m hm x hx
    · rw [hcoord]
      exact hbase m hm x hx
  exact hbridge.trans
    ((mul_le_mul_of_nonneg_left hrawComp (pow_nonneg (norm_nonneg _) m)).trans
      (Finset.single_le_sum
        (f := fun q : ℕ => ‖(e.symm : EuclN →L[ℝ] E)‖ ^ q * (Q + Q))
        (fun q _ => mul_nonneg (pow_nonneg (norm_nonneg _) q) (add_nonneg hQ hQ))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))))

omit [BoundarylessManifold I M] in
theorem metricDifference_chart_derivative_uniform_bound
    {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (B : ℝ)
    (hbdd : ∀ k : ι, ∀ q : ℕ, q ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ q (gSeq k) gBase B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : M) (k : ι)
        (Jdx : Fin 2 → Fin (Module.finrank ℝ E))
        (j : ℕ), j ≤ 3 → ∀ y : EuclN,
        ‖iteratedFDeriv ℝ j
          (tensorChartComp (I := I) (M := M) gBase 0 2
            (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k))
            α (![] : Fin 0 → Fin (Module.finrank ℝ E)) Jdx) y‖ ≤ C := by
  classical
  obtain ⟨B₀, hB₀⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivNorm_bddOn (I := I) isCompact_univ 0 gBase gBase
  obtain ⟨B₁, hB₁⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivNorm_bddOn (I := I) isCompact_univ 1 gBase gBase
  obtain ⟨B₂, hB₂⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivNorm_bddOn (I := I) isCompact_univ 2 gBase gBase
  obtain ⟨B₃, hB₃⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivNorm_bddOn (I := I) isCompact_univ 3 gBase gBase
  let BBase : ℝ := max (max B₀ B₁) (max B₂ B₃)
  have hbase : ∀ q : ℕ, q ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ q gBase gBase BBase := by
    intro q hq x hx
    interval_cases q
    · exact (hB₀ x hx).trans
        ((le_max_left B₀ B₁).trans (le_max_left (max B₀ B₁) (max B₂ B₃)))
    · exact (hB₁ x hx).trans
        ((le_max_right B₀ B₁).trans (le_max_left (max B₀ B₁) (max B₂ B₃)))
    · exact (hB₂ x hx).trans
        ((le_max_left B₂ B₃).trans (le_max_right (max B₀ B₁) (max B₂ B₃)))
    · exact (hB₃ x hx).trans
        ((le_max_right B₂ B₃).trans (le_max_right (max B₀ B₁) (max B₂ B₃)))
  let BAll : ℝ := max B BBase
  let gAll : Option ι → SmoothRiemannianMetric I M := fun k => k.elim gBase gSeq
  have hAllBdd : ∀ k : Option ι, ∀ q : ℕ, q ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ q (gAll k) gBase BAll := by
    intro k q hq
    cases k with
    | none =>
        intro x hx
        exact (hbase q hq x hx).trans (le_max_right B BBase)
    | some k =>
        intro x hx
        exact (hbdd k q hq x hx).trans (le_max_left B BBase)
  have hGramPer : ∀ m : Fin 4, ∃ Cm : ℝ, 0 ≤ Cm ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k : Option ι, ∀ x ∈ tsupport
          ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ a c : Fin (Module.finrank ℝ E),
            ‖iteratedFDeriv ℝ m
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gAll k) α a c)
              (extChartAt I α x)‖ ≤ Cm := by
    intro m
    exact DifferentialGeometry.Geometry.Metric.Convergence.Compactness.chartGram_pou_le (I := I) gBase gAll m BAll
      (fun k q hq => hAllBdd k q (hq.trans (Nat.le_of_lt_succ m.isLt)))
  choose CGram hCGram_nn hCGram using hGramPer
  let Q : ℝ := ∑ m : Fin 4, CGram m
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun m _ => hCGram_nn m
  have hGram : ∀ m : ℕ, m ≤ 3 →
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k : Option ι, ∀ x ∈ tsupport
          ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ a c : Fin (Module.finrank ℝ E),
            ‖iteratedFDeriv ℝ m
              (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (gAll k) α a c)
              (extChartAt I α x)‖ ≤ Q := by
    intro m hm α hα k x hx a c
    let mf : Fin 4 := ⟨m, Nat.lt_succ_of_le hm⟩
    exact (hCGram mf α hα k x hx a c).trans
      (Finset.single_le_sum (fun q _ => hCGram_nn q) (Finset.mem_univ mf))
  have hPouPer : ∀ α : M, ∃ Cα : ℝ, 0 ≤ Cα ∧
      ∀ l ≤ 3, ∀ y ∈ Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) α,
        ‖iteratedFDeriv ℝ l
          (Integration.Measure.Chart.chartPushedRaw I α
            ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y‖ ≤ Cα := by
    intro α
    exact exists_iteratedFDeriv_norm_bound_on_compactR
      (Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative.chartPushedRaw_chartAtlasPOU_contDiffOn (I := I) (M := M) α)
      (chartTargetEuclid_isOpen (I := I) (M := M) α)
      (Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel_isCompact (I := I) (M := M) α)
      (Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α) 3
  choose CPou hCPou_nn hCPou using hPouPer
  let P : ℝ := ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), CPou α
  have hP_nn : 0 ≤ P := Finset.sum_nonneg fun α _ => hCPou_nn α
  have hCPou_le : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M), CPou α ≤ P := by
    intro α hα
    exact Finset.single_le_sum (fun β _ => hCPou_nn β) hα
  let R : ℝ := ∑ m ∈ Finset.range 4,
    ‖((toEuclidean (E := E)).symm : EuclN →L[ℝ] E)‖ ^ m * (Q + Q)
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun m _ =>
    mul_nonneg (pow_nonneg (norm_nonneg _) m) (add_nonneg hQ_nn hQ_nn)
  let C : ℝ := ∑ j ∈ Finset.range 4,
    ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * P * R
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hP_nn) hR_nn
  refine ⟨C, hC_nn, ?_⟩
  intro α k Jdx j hj y
  by_cases hα : α ∈ chartAtlasPOUFinset (I := I) (M := M)
  · let a : Fin (Module.finrank ℝ E) := Jdx 0
    let c : Fin (Module.finrank ℝ E) := Jdx 1
    have hJdx : Jdx = ![a, c] := by
      funext q
      fin_cases q <;> rfl
    rw [hJdx]
    let T : SmoothCcTensor gBase 0 2 :=
      metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k)
    by_cases hyK : y ∈ Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) α
    · have hyT : y ∈ chartTargetEuclid (I := I) (M := M) α :=
        Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α hyK
      set ρ : EuclN → ℝ :=
        Integration.Measure.Chart.chartPushedRaw I α
          ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) with hρ_def
      set raw : EuclN → ℝ :=
        Integration.Measure.Chart.chartPushedRaw I α
          (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) gBase 0 2 T α
            (![] : Fin 0 → Fin (Module.finrank ℝ E)) ![a, c]) with hraw_def
      have hev :
          tensorChartComp (I := I) (M := M) gBase 0 2 T α
              (![] : Fin 0 → Fin (Module.finrank ℝ E)) ![a, c] =ᶠ[nhds y]
            (fun z => ρ z * raw z) := by
        simpa only [tensorChartComp_def, hρ_def, hraw_def] using
          Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative.tensorChartComponent_eventuallyEq_chartPushedRaw_pou_mul_chartPushedRaw
            (I := I) (M := M) gBase 0 2 T α
            (![] : Fin 0 → Fin (Module.finrank ℝ E)) ![a, c] hyT
      change ‖iteratedFDeriv ℝ j
        (tensorChartComp (I := I) (M := M) gBase 0 2 T α
          (![] : Fin 0 → Fin (Module.finrank ℝ E)) ![a, c]) y‖ ≤ C
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev j).self_of_nhds]
      have hρ_cd : ContDiffOn ℝ ∞ ρ
          (chartTargetEuclid (I := I) (M := M) α) := by
        simpa only [hρ_def] using
          Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative.chartPushedRaw_chartAtlasPOU_contDiffOn (I := I) (M := M) α
      have hraw_cd : ContDiffOn ℝ ∞ raw
          (chartTargetEuclid (I := I) (M := M) α) := by
        refine (rawPullR_contDiffOn (I := I) (M := M) gBase 0 2 T α
          (![] : Fin 0 → Fin (Module.finrank ℝ E)) ![a, c]).congr ?_
        intro z hz
        rw [hraw_def, Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hz]
        rfl
      have hraw_bound : ∀ m : ℕ, m ≤ 3 →
          ‖iteratedFDerivWithin ℝ m raw
            (chartTargetEuclid (I := I) (M := M) α) y‖ ≤ R := by
        intro m hm
        rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := raw) m
          (chartTargetEuclid_isOpen (I := I) (M := M) α) hyT]
        have hraw_ev : raw =ᶠ[nhds y]
            tensorComponentEuclideanChart (I := I) (M := M) gBase 0 2 T α
              (![] : Fin 0 → Fin (Module.finrank ℝ E)) ![a, c] := by
          filter_upwards [
            (chartTargetEuclid_isOpen (I := I) (M := M) α).mem_nhds hyT] with z hz
          rw [hraw_def, Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hz]
          rfl
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hraw_ev m).self_of_nhds]
        exact metricDifference_raw_chart_derivative_le
          (I := I) (M := M) gBase (gSeq k) α a c Q hQ_nn
          (fun m hm x hx => by
            simpa only [gAll, Option.elim] using hGram m hm α hα (some k) x hx a c)
          (fun m hm x hx => by
            simpa only [gAll, Option.elim] using hGram m hm α hα none x hx a c)
          m hm y hyK
      exact norm_iteratedFDeriv_mul_le_uniform_three
        ρ raw (chartTargetEuclid (I := I) (M := M) α)
        (chartTargetEuclid_isOpen (I := I) (M := M) α) hρ_cd hraw_cd
        P R hP_nn hR_nn y hyT
        (fun l hl => by
          rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := ρ) l
            (chartTargetEuclid_isOpen (I := I) (M := M) α) hyT]
          exact (hCPou α l hl y hyK).trans (hCPou_le α hα))
        hraw_bound j hj
    · have hev0 :
          tensorChartComp (I := I) (M := M) gBase 0 2 T α
              (![] : Fin 0 → Fin (Module.finrank ℝ E)) ![a, c] =ᶠ[nhds y]
            (fun _ : EuclN => (0 : ℝ)) := by
        have hclosed := (Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel_isCompact (I := I) (M := M) α).isClosed
        filter_upwards [hclosed.isOpen_compl.mem_nhds hyK] with z hz
        exact Tensor.EllipticBridge.EigenvectorWeakSolution.tensorChartComponent_eq_zero_off_chartPouKernel
          (I := I) (M := M) gBase 0 2 T α
          (![] : Fin 0 → Fin (Module.finrank ℝ E)) ![a, c] hz
      change ‖iteratedFDeriv ℝ j
        (tensorChartComp (I := I) (M := M) gBase 0 2 T α
          (![] : Fin 0 → Fin (Module.finrank ℝ E)) ![a, c]) y‖ ≤ C
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev0 j).self_of_nhds,
        iteratedFDeriv_fun_zero]
      simpa using hC_nn
  · have hzero := tensorChartComp_eq_zero_of_notMem_chartAtlasPOU_finset
      (I := I) (M := M) gBase 0 2
      (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k))
      hα (![] : Fin 0 → Fin (Module.finrank ℝ E)) Jdx
    rw [hzero, iteratedFDeriv_fun_zero]
    simpa using hC_nn

omit [BoundarylessManifold I M] in
theorem metricDifference_chart_sobolev_uniform_bound
    {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (B : ℝ)
    (hbdd : ∀ k : ι, ∀ q : ℕ, q ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ q (gSeq k) gBase B)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∀ α : M, ∃ A : ℝ≥0∞, A < ⊤ ∧
      ∀ w : ι × (Fin 2 → Fin (Module.finrank ℝ E)),
        MemWkp (d := Module.finrank ℝ E) 3 p
          (tensorChartComp (I := I) (M := M) gBase 0 2
            (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq w.1))
            α (![] : Fin 0 → Fin (Module.finrank ℝ E)) w.2)
          (chartTargetEuclid (I := I) (M := M) α) ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 3 p
          (tensorChartComp (I := I) (M := M) gBase 0 2
            (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq w.1))
            α (![] : Fin 0 → Fin (Module.finrank ℝ E)) w.2)
          (chartTargetEuclid (I := I) (M := M) α) ≤ A := by
  obtain ⟨C, hC, hjet⟩ := metricDifference_chart_derivative_uniform_bound
    (I := I) (M := M) gBase gSeq B hbdd
  intro α
  exact wkp_bdd_of_jet
    (d := Module.finrank ℝ E)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel_isCompact (I := I) (M := M) α)
    (Tensor.EllipticBridge.EigenvectorWeakSolution.chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α)
    hp 3
    (fun w : ι × (Fin 2 → Fin (Module.finrank ℝ E)) =>
      tensorChartComp (I := I) (M := M) gBase 0 2
        (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq w.1))
        α (![] : Fin 0 → Fin (Module.finrank ℝ E)) w.2)
    (fun w => tensorChartComp_contDiff (I := I) (M := M) gBase 0 2
      (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq w.1))
      α (![] : Fin 0 → Fin (Module.finrank ℝ E)) w.2)
    (fun w => by
      simpa only [tensorChartComp_def] using
        Tensor.EllipticBridge.EigenvectorWeakSolution.tensorChartComponent_tsupport_subset_chartPouKernel
          (I := I) (M := M) gBase 0 2
          (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq w.1))
          α (![] : Fin 0 → Fin (Module.finrank ℝ E)) w.2)
    C hC (fun w j hj y => hjet α w.1 w.2 j hj y)

end DifferentialGeometry.Analysis.Sobolev

end

end

section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Family
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [BoundarylessManifold I M] in
private lemma secComp_to_smooth
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    secChartComp (I := I) (M := M) r s S.toSection α Idx Jdx =
      tensorChartComp (I := I) (M := M) g r s S α Idx Jdx := rfl

omit [BoundarylessManifold I M] in
theorem metric_difference_weak_sobolev_three_uniform_bound
    {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (B : ℝ)
    (hbdd : ∀ k : ι, ∀ q : ℕ, q ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ q (gSeq k) gBase B)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι,
      MemWkpTensor (I := I) (M := M) 3 p
          (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k)).toSection ∧
        wkpTensorNorm (I := I) (M := M) 3 p
          (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k)).toSection ≤
            ENNReal.ofReal C := by
  classical
  have hper : ∀ α : M, ∃ A : ℝ≥0∞, A < ⊤ ∧
      ∀ w : ι × (Fin 2 → Fin (Module.finrank ℝ E)),
        MemWkp (d := Module.finrank ℝ E) 3 p
          (tensorChartComp (I := I) (M := M) gBase 0 2
            (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq w.1))
            α (![] : Fin 0 → Fin (Module.finrank ℝ E)) w.2)
          (chartTargetEuclid (I := I) (M := M) α) ∧
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 3 p
          (tensorChartComp (I := I) (M := M) gBase 0 2
            (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq w.1))
            α (![] : Fin 0 → Fin (Module.finrank ℝ E)) w.2)
          (chartTargetEuclid (I := I) (M := M) α) ≤ A := by
    exact metricDifference_chart_sobolev_uniform_bound (I := I) (M := M) gBase gSeq B hbdd hp
  choose A hA_top hA using hper
  let R : ℝ≥0∞ :=
    ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∑ Idx : Fin 0 → Fin (Module.finrank ℝ E),
        ∑ _Jdx : Fin 2 → Fin (Module.finrank ℝ E), A α
  have hR_top : R < ⊤ := by
    dsimp [R]
    refine ENNReal.sum_lt_top.mpr ?_
    intro α hα
    refine ENNReal.sum_lt_top.mpr ?_
    intro Idx hIdx
    refine ENNReal.sum_lt_top.mpr ?_
    intro Jdx hJdx
    exact hA_top α
  have hR_ne : R ≠ ⊤ := hR_top.ne
  refine ⟨R.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro k
  have hmem : MemWkpTensor (I := I) (M := M) 3 p
      (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k)).toSection := by
    intro α Idx Jdx
    have hIdx : Idx = (![] : Fin 0 → Fin (Module.finrank ℝ E)) :=
      Subsingleton.elim _ _
    rw [hIdx, secComp_to_smooth]
    exact (hA α (k, Jdx)).1
  refine ⟨hmem, ?_⟩
  unfold wkpTensorNorm
  have hcollapse :
      (∑' α : M,
        ∑ Idx : Fin 0 → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin 2 → Fin (Module.finrank ℝ E),
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 3 p
              (secChartComp (I := I) (M := M) 0 2
                (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k)).toSection
                α Idx Jdx)
              (chartTargetEuclid (I := I) (M := M) α)) =
        ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          ∑ Idx : Fin 0 → Fin (Module.finrank ℝ E),
            ∑ Jdx : Fin 2 → Fin (Module.finrank ℝ E),
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 3 p
                (secChartComp (I := I) (M := M) 0 2
                  (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k)).toSection
                  α Idx Jdx)
                (chartTargetEuclid (I := I) (M := M) α) := by
    rw [tsum_eq_sum (s := chartAtlasPOUFinset (I := I) (M := M))]
    intro α hα
    refine Finset.sum_eq_zero ?_
    intro Idx hIdx
    refine Finset.sum_eq_zero ?_
    intro Jdx hJdx
    rw [secComp_zero_off (I := I) (M := M) 0 2
      (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k)).toSection
      hα Idx Jdx]
    exact wkpNorm_zero_fun_zero (d := Module.finrank ℝ E) hp
      (chartTargetEuclid_isOpen (I := I) (M := M) α)
  rw [hcollapse]
  calc
    (∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          ∑ Idx : Fin 0 → Fin (Module.finrank ℝ E),
            ∑ Jdx : Fin 2 → Fin (Module.finrank ℝ E),
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 3 p
                (secChartComp (I := I) (M := M) 0 2
                  (metricDifferenceCcTensor (I := I) (M := M) gBase (gSeq k)).toSection
                  α Idx Jdx)
                (chartTargetEuclid (I := I) (M := M) α)) ≤ R := by
      dsimp [R]
      refine Finset.sum_le_sum ?_
      intro α hα
      refine Finset.sum_le_sum ?_
      intro Idx hIdx
      refine Finset.sum_le_sum ?_
      intro Jdx hJdx
      have hIdx0 : Idx = (![] : Fin 0 → Fin (Module.finrank ℝ E)) :=
        Subsingleton.elim _ _
      rw [hIdx0, secComp_to_smooth]
      exact (hA α (k, Jdx)).2
    _ = ENNReal.ofReal R.toReal := (ENNReal.ofReal_toReal hR_ne).symm

end DifferentialGeometry.Analysis.Sobolev

end

end
