module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Conjugate.MeasureZero
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.ChartLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.LowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.LocalCostBranch
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CostChartLipComplete
public import DifferentialGeometry.Analysis.Calculus.Rademacher.ManifoldRademacher

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem lActBranch_upper_of_bdd
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M) (Z : TangentSpace I x) (tau : ℝ)
    (hdom : (Z, tau) ∈ lExpPosDom S D T x)
    (hconj : ¬ IsLConjugate S D T x Z tau)
    (hbdd : ∀ᶠ y in nhds (lExp S D T x Z tau),
      BddBelow {r : ℝ | ∃ gamma : ℝ → M,
        ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 gamma ∧
          gamma 0 = x ∧ gamma (Real.sqrt tau) = y ∧
          lRegularizedAction S T gamma 0 (Real.sqrt tau) = r}) :
    (fun y : M => lCost S T x y tau) ≤ᶠ[nhds (lExp S D T x Z tau)]
      lActBranch S hS T x Z tau hdom hconj := by
  let z : E := Z
  let hloc : IsLocalDiffeomorphAt (modelWithCornersSelf ℝ E) I ∞
      (fun W : E => lExp S D T x W tau) z :=
    lExp_localDiffeo S hS T x Z tau hdom hconj
  let y0 : M := lExp S D T x Z tau
  let U : Set E := {W : E | (W, tau) ∈ lExpPosDom S D T x}
  have hUopen : IsOpen U := by
    have hpair : Continuous (fun W : E => (W, tau)) :=
      continuous_id.prodMk continuous_const
    exact (lExpPosDom_open S hS T x).preimage hpair
  have hzU : z ∈ U := hdom
  have hinv : hloc.localInverse y0 = z :=
    hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hsrc : hloc.localInverse.source ∈ nhds y0 :=
    hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source
  have hpre : hloc.localInverse ⁻¹' U ∈ nhds y0 := by
    apply hloc.contMDiffAt_localInverse.continuousAt.preimage_mem_nhds
    rw [hinv]
    exact hUopen.mem_nhds hzU
  filter_upwards [hsrc, hpre, hbdd] with y hySrc hyU hybdd
  let W : E := hloc.localInverse y
  have hWpos : (W, tau) ∈ lExpPosDom S D T x := hyU
  rcases (mem_lExpPosDom S T x W tau).1 hWpos with
    ⟨htau, _hTtau, hWdom⟩
  have hright : lExp S D T x W tau = y :=
    hloc.localInverse_right_inv hySrc
  have hWbdd : BddBelow {r : ℝ | ∃ gamma : ℝ → M,
      ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 gamma ∧
        gamma 0 = x ∧
        gamma (Real.sqrt tau) = lExp S D T x W tau ∧
        lRegularizedAction S T gamma 0 (Real.sqrt tau) = r} := by
    rw [hright]
    exact hybdd
  have hle := lCost_le_ray_bdd (I := I) S hS T x W
    (Real.sqrt tau) (Real.sqrt_pos.2 htau) hWdom hWbdd
  have hle' : lCost S T x (lExp S D T x W tau) tau ≤
      lRegularizedAction S T (lRegularizedCurve S D T x W) 0 (Real.sqrt tau) := by
    simpa only [lExp, Real.sq_sqrt htau.le] using hle
  change lCost S T x y tau ≤
    lRegularizedAction S T (lRegularizedCurve S D T x W) 0 (Real.sqrt tau)
  simpa only [hright] using hle'

theorem lActBranch_upper_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (K T : ℝ) (x : M) (Z : TangentSpace I x) (tau : ℝ)
    (hdom : (Z, tau) ∈ lExpPosDom S D T x)
    (hconj : ¬ IsLConjugate S D T x Z tau)
    (hRm : ∀ t ∈ Icc (T - tau) T, ∀ y : M,
      normSq0S (I := I) (S.metric t) y 4
        (S.rm04 t y) ≤ K) :
    (fun y : M => lCost S T x y tau) ≤ᶠ[nhds (lExp S D T x Z tau)]
      lActBranch S hS T x Z tau hdom hconj := by
  have htau : 0 < tau := ((mem_lExpPosDom S T x Z tau).1 hdom).1
  have hreg : Icc (T - tau) T ⊆ D.regular := by
    intro t ht
    have hnonneg : 0 ≤ T - t := sub_nonneg.mpr ht.2
    have hback : T - t ≤ tau := by
      linarith [ht.1]
    have hsqrt : Real.sqrt (T - t) ∈
        Icc (0 : ℝ) (Real.sqrt tau) :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hback⟩
    have hclock := lExpPosDom_regularity S T x Z hdom hsqrt
    have heq : T - (Real.sqrt (T - t)) ^ 2 = t := by
      rw [Real.sq_sqrt hnonneg]
      ring
    simpa only [heq] using hclock
  apply lActBranch_upper_of_bdd (I := I) S hS T x Z tau hdom hconj
  exact Filter.Eventually.of_forall (fun y =>
    lRegularizedCosts_bdd_rm (I := I) S hS K T 0 (Real.sqrt tau)
      le_rfl (Real.sqrt_nonneg tau)
      (by simpa only [Real.sq_sqrt htau.le] using hreg)
      (by simpa only [Real.sq_sqrt htau.le] using hRm)
      x y)

theorem lCost_nondiff_two_of_bdd
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M) {Z W : TangentSpace I x} {tau : ℝ}
    (hZmin : (Z, tau) ∈ lMinDomain S D T x)
    (hWmin : (W, tau) ∈ lMinDomain S D T x)
    (hZconj : ¬ IsLConjugate S D T x Z tau)
    (hWconj : ¬ IsLConjugate S D T x W tau)
    (hZW : Z ≠ W)
    (hpos : lExp S D T x Z tau = lExp S D T x W tau)
    (hbdd : ∀ᶠ y in nhds (lExp S D T x Z tau),
      BddBelow {r : ℝ | ∃ gamma : ℝ → M,
        ContMDiff 𝓘(ℝ, ℝ) I 1 gamma ∧ gamma 0 = x ∧ gamma (Real.sqrt tau) = y ∧
          lRegularizedAction S T gamma 0 (Real.sqrt tau) = r}) :
    ¬ MDifferentiableAt I (modelWithCornersSelf ℝ ℝ)
      (fun y : M => lCost S T x y tau) (lExp S D T x Z tau) := by
  let hZdom : (Z, tau) ∈ lExpPosDom S D T x :=
    ((mem_lMinDomain S T x Z tau).1 hZmin).1
  let hWdom : (W, tau) ∈ lExpPosDom S D T x :=
    ((mem_lMinDomain S T x W tau).1 hWmin).1
  let b : ℝ := Real.sqrt tau
  let y : M := lExp S D T x Z tau
  let hZbranch : IsMinimizingBranch (I := I) (S.metric (T - tau))
      (fun q : M => lCost S T x q tau) y :=
    { branch := lActBranch S hS T x Z tau hZdom hZconj
      differentiableAt := (lActBranch_hasMFDerivAt S hS T x Z tau hZdom hZconj).mdifferentiableAt
      upper := by
        simpa only [y] using lActBranch_upper_of_bdd S hS T x Z tau hZdom hZconj hbdd
      touch := by
        simpa only [y, hZdom] using lActBranch_touch S hS T x Z tau hZmin hZconj
      velocity := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (lRegularizedCurve S D T x Z) b
      mfderiv_branch := (lActBranch_hasMFDerivAt S hS T x Z tau hZdom hZconj).mfderiv }
  have hbddW : ∀ᶠ y in nhds (lExp S D T x W tau),
      BddBelow {r : ℝ | ∃ gamma : ℝ → M,
        ContMDiff 𝓘(ℝ, ℝ) I 1 gamma ∧ gamma 0 = x ∧
          gamma (Real.sqrt tau) = y ∧
          lRegularizedAction S T gamma 0 (Real.sqrt tau) = r} := by
    rw [← hpos]
    exact hbdd
  let hWbranch : IsMinimizingBranch (I := I) (S.metric (T - tau))
      (fun q : M => lCost S T x q tau) y :=
    { branch := lActBranch S hS T x W tau hWdom hWconj
      differentiableAt := by
        change MDifferentiableAt I (modelWithCornersSelf ℝ ℝ)
          (lActBranch S hS T x W tau hWdom hWconj) (lExp S D T x Z tau)
        rw [hpos]
        exact (lActBranch_hasMFDerivAt S hS T x W tau hWdom hWconj).mdifferentiableAt
      upper := by
        change (fun q : M => lCost S T x q tau) ≤ᶠ[nhds (lExp S D T x Z tau)]
          lActBranch S hS T x W tau hWdom hWconj
        rw [hpos]
        exact lActBranch_upper_of_bdd S hS T x W tau hWdom hWconj hbddW
      touch := by
        change lActBranch S hS T x W tau hWdom hWconj (lExp S D T x Z tau) =
          lCost S T x (lExp S D T x Z tau) tau
        rw [hpos]
        simpa only [hWdom] using lActBranch_touch S hS T x W tau hWmin hWconj
      velocity := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (lRegularizedCurve S D T x W) b
      mfderiv_branch := by
        change mfderiv I (modelWithCornersSelf ℝ ℝ)
          (lActBranch S hS T x W tau hWdom hWconj) (lExp S D T x Z tau) =
          LinearMap.toContinuousLinearMap
            (DifferentialGeometry.Geometry.Metric.metricFlatMap (S.metric (T - tau))
              (lExp S D T x Z tau)
              (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (lRegularizedCurve S D T x W) (Real.sqrt tau)))
        rw [hpos]
        exact (lActBranch_hasMFDerivAt S hS T x W tau hWdom hWconj).mfderiv }
  have hvelNe : hZbranch.velocity ≠ hWbranch.velocity := by
    rcases (mem_lExpPosDom S T x Z tau).1 hZdom with ⟨_htau, _hZtau, hZb⟩
    rcases (mem_lExpPosDom S T x W tau).1 hWdom with ⟨_hWtau, _hWtau0, hWb⟩
    change DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (lRegularizedCurve S D T x Z) b ≠
      DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (lRegularizedCurve S D T x W) b
    apply lRegularizedCurve_endpoint_velocity_ne_of_initialVector_ne_of_endpoint_eq
      S hS T x hZb hWb hZW
    simpa only [b, lExp] using hpos
  exact not_differentiableAt_value_of_two_minimizing_branches hZbranch hWbranch hvelNe

theorem lCost_nondiff_two_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (K T : ℝ) (x : M) {Z W : TangentSpace I x} {tau : ℝ}
    (hZmin : (Z, tau) ∈ lMinDomain S D T x)
    (hWmin : (W, tau) ∈ lMinDomain S D T x)
    (hZconj : ¬ IsLConjugate S D T x Z tau)
    (hWconj : ¬ IsLConjugate S D T x W tau)
    (hZW : Z ≠ W)
    (hpos : lExp S D T x Z tau = lExp S D T x W tau)
    (hRm : ∀ t ∈ Icc (T - tau) T, ∀ y : M,
      normSq0S (I := I) (S.metric t) y 4
        (S.rm04 t y) ≤ K) :
    ¬ MDifferentiableAt I (modelWithCornersSelf ℝ ℝ)
      (fun y : M => lCost S T x y tau) (lExp S D T x Z tau) := by
  have hdom := ((mem_lMinDomain S T x Z tau).mp hZmin).1
  have htau := ((mem_lExpPosDom S T x Z tau).mp hdom).1
  have hreg : Icc (T - tau) T ⊆ D.regular := by
    intro t ht
    have hnonneg : 0 ≤ T - t := sub_nonneg.mpr ht.2
    have hback : T - t ≤ tau := by linarith [ht.1]
    have hsqrt : Real.sqrt (T - t) ∈ Icc (0 : ℝ) (Real.sqrt tau) :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hback⟩
    have hclock := lExpPosDom_regularity S T x Z hdom hsqrt
    have heq : T - (Real.sqrt (T - t)) ^ 2 = t := by rw [Real.sq_sqrt hnonneg]; ring
    simpa only [heq] using hclock
  apply lCost_nondiff_two_of_bdd S hS T x hZmin hWmin hZconj hWconj hZW hpos
  exact Filter.Eventually.of_forall (fun y =>
    lRegularizedCosts_bdd_rm (I := I) S hS K T 0 (Real.sqrt tau) le_rfl (Real.sqrt_nonneg tau)
      (by simpa only [Real.sq_sqrt htau.le] using hreg)
      (by simpa only [Real.sq_sqrt htau.le] using hRm) x y)

end DifferentialGeometry.RicciFlow

end
end

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem lCost_nondiff_null_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (K T : ℝ)
    (hg : RiemannianMetricComplete (I := I) (S.metric T))
    (x : M) (tau : ℝ) (htau : 0 < tau)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ t ∈ Icc (T - tau) T, ∀ y : M,
      normSq0S (I := I) (S.metric t) y 4
        (S.rm04 t y) ≤ K)
    (g : SmoothRiemannianMetric I M) :
    riemannianVolumeMeasure (I := I) (M := M) g
      {y : M | ¬ MDifferentiableAt I (modelWithCornersSelf ℝ ℝ)
        (fun z : M ↦ lCost S T x z tau) y} = 0 := by
  apply DifferentialGeometry.Analysis.Calculus.Rademacher.riemannianVolumeMeasure_nondiff_null
    (I := I) g (fun z : M ↦ lCost S T x z tau)
  intro p
  exact lCost_chart_lip_of_rm (I := I) S hS K T hg x tau
    htau hreg hRm p

omit [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] in
theorem lMinimizingVector_nonunique_image_null_on_of_locallyLipschitz
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D) (T : ℝ) (x : M) (tau : ℝ)
    {U : Set M} (hU : IsOpen U)
    (hlip : ∀ p : M, LocallyLipschitzOn ((extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' U)
      ((fun y : M => lCost S T x y tau) ∘ (extChartAt I p).symm))
    (hbdd : ∀ Z : TangentSpace I x, (Z, tau) ∈ lMinDomain S D T x → lExp S D T x Z tau ∈ U →
      ∀ᶠ y in nhds (lExp S D T x Z tau),
        BddBelow {r : ℝ | ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 γ ∧ γ 0 = x ∧
          γ (Real.sqrt tau) = y ∧ lRegularizedAction S T γ 0 (Real.sqrt tau) = r})
    (g : SmoothRiemannianMetric I M) :
    riemannianVolumeMeasure (I := I) (M := M) g
      {y : M | y ∈ U ∧ ∃ Z W : TangentSpace I x, Z ≠ W ∧ (Z, tau) ∈ lMinDomain S D T x ∧
        (W, tau) ∈ lMinDomain S D T x ∧ lExp S D T x Z tau = y ∧ lExp S D T x W tau = y} = 0 := by
  refine measure_mono_null ?_
    (measure_union_null
      (DifferentialGeometry.Analysis.Calculus.Rademacher.riemannianVolumeMeasure_nondiff_null_on g
        (fun y : M => lCost S T x y tau) hU hlip)
      (lConjugateImage_null S hS T x tau g))
  rintro y ⟨hyU, Z, W, hZW, hZ, hW, hZy, hWy⟩
  by_cases hZconj : IsLConjugate S D T x Z tau
  · exact Or.inr ⟨Z, hZconj, hZy⟩
  by_cases hWconj : IsLConjugate S D T x W tau
  · exact Or.inr ⟨W, hWconj, hWy⟩
  · have hn := lCost_nondiff_two_of_bdd S hS T x hZ hW hZconj hWconj hZW
      (hZy.trans hWy.symm) (hbdd Z hZ (hZy.symm ▸ hyU))
    exact Or.inl ⟨hyU, hZy ▸ hn⟩

omit [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] in
theorem lMinimizingVector_nonunique_image_null_of_locallyLipschitz
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D) (T : ℝ) (x : M) (tau : ℝ)
    (hlip : ∀ p : M, LocallyLipschitzOn (extChartAt I p).target
      ((fun y : M => lCost S T x y tau) ∘ (extChartAt I p).symm))
    (hbdd : ∀ Z : TangentSpace I x, (Z, tau) ∈ lMinDomain S D T x →
      ∀ᶠ y in nhds (lExp S D T x Z tau),
        BddBelow {r : ℝ | ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 γ ∧ γ 0 = x ∧
          γ (Real.sqrt tau) = y ∧ lRegularizedAction S T γ 0 (Real.sqrt tau) = r})
    (g : SmoothRiemannianMetric I M) :
    riemannianVolumeMeasure (I := I) (M := M) g
      {y : M | ∃ Z W : TangentSpace I x, Z ≠ W ∧ (Z, tau) ∈ lMinDomain S D T x ∧
        (W, tau) ∈ lMinDomain S D T x ∧ lExp S D T x Z tau = y ∧ lExp S D T x W tau = y} = 0 := by
  have hn := lMinimizingVector_nonunique_image_null_on_of_locallyLipschitz S hS T x tau
    (U := univ) isOpen_univ (by simpa only [preimage_univ, inter_univ] using hlip)
    (fun Z hZ _ => hbdd Z hZ) g
  simpa only [mem_univ, true_and] using hn

theorem lCutMulti_null_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (K T : ℝ)
    (hg : RiemannianMetricComplete (I := I) (S.metric T))
    (x : M) (tau : ℝ) (htau : 0 < tau)
    (hreg : Icc (T - tau) T ⊆ D.regular)
    (hRm : ∀ t ∈ Icc (T - tau) T, ∀ y : M,
      normSq0S (I := I) (S.metric t) y 4
        (S.rm04 t y) ≤ K)
    (g : SmoothRiemannianMetric I M) :
    riemannianVolumeMeasure (I := I) (M := M) g
      (lCutMulti S D T x tau) = 0 := by
  apply measure_mono_null ?_
    (lMinimizingVector_nonunique_image_null_of_locallyLipschitz S hS T x tau
      (fun p => lCost_chart_lip_of_rm S hS K T hg x tau htau hreg hRm p) ?_ g)
  · rintro y ⟨Z, hZcut, W, hWne, hWmin, hend, rfl⟩
    exact ⟨Z, W, hWne.symm, ((mem_lCutDomain S T x tau Z).mp hZcut).1, hWmin, rfl, hend⟩
  · intro Z _
    exact Filter.Eventually.of_forall (fun y =>
      lRegularizedCosts_bdd_rm (I := I) S hS K T 0 (Real.sqrt tau) le_rfl (Real.sqrt_nonneg tau)
        (by simpa only [Real.sq_sqrt htau.le] using hreg)
        (by simpa only [Real.sq_sqrt htau.le] using hRm) x y)

end DifferentialGeometry.RicciFlow

end
