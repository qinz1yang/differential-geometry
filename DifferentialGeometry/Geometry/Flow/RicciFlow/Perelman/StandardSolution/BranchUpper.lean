import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.ChartLipschitz
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.LowerBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.LocalCostBranch
import DifferentialGeometry.Geometry.Metric.Defs
import DifferentialGeometry.Geometry.Metric.SolutionBasic
import DifferentialGeometry.Geometry.Comparison.Variation.CutLocus

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Variation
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
  {D : RealTimeInterval}

theorem lActBranch_upper_of_bdd
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (x : M) (Z : TangentSpace I x) (tau : ℝ)
    (hdom : (Z, tau) ∈ lExpPosDom S T x)
    (hconj : ¬ IsLConjugate S T x Z tau)
    (hbdd : ∀ᶠ y in nhds (lExp S T x Z tau),
      BddBelow {r : ℝ | ∃ gamma : ℝ → M,
        ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 gamma ∧
          gamma 0 = x ∧ gamma (Real.sqrt tau) = y ∧
          lRegularizedAction S T gamma 0 (Real.sqrt tau) = r}) :
    (fun y : M => lCost S T x y tau) ≤ᶠ[nhds (lExp S T x Z tau)]
      lActBranch S hS T x Z tau hdom hconj := by
  let z : E := Z
  let hloc : IsLocalDiffeomorphAt (modelWithCornersSelf ℝ E) I ∞
      (fun W : E => lExp S T x W tau) z :=
    lExp_localDiffeo S hS T x Z tau hdom hconj
  let y0 : M := lExp S T x Z tau
  let U : Set E := {W : E | (W, tau) ∈ lExpPosDom S T x}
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
  have hWpos : (W, tau) ∈ lExpPosDom S T x := hyU
  rcases (mem_lExpPosDom S T x W tau).1 hWpos with
    ⟨htau, _hTtau, hWdom⟩
  have hright : lExp S T x W tau = y :=
    hloc.localInverse_right_inv hySrc
  have hWbdd : BddBelow {r : ℝ | ∃ gamma : ℝ → M,
      ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 gamma ∧
        gamma 0 = x ∧
        gamma (Real.sqrt tau) = lExp S T x W tau ∧
        lRegularizedAction S T gamma 0 (Real.sqrt tau) = r} := by
    rw [hright]
    exact hybdd
  have hle := lCost_le_ray_bdd (I := I) S hS T x W
    (Real.sqrt tau) (Real.sqrt_pos.2 htau) hWdom hWbdd
  have hle' : lCost S T x (lExp S T x W tau) tau ≤
      lRegularizedAction S T (lRegularizedCurve S T x W) 0 (Real.sqrt tau) := by
    simpa only [lExp, Real.sq_sqrt htau.le] using hle
  change lCost S T x y tau ≤
    lRegularizedAction S T (lRegularizedCurve S T x W) 0 (Real.sqrt tau)
  simpa only [hright] using hle'

theorem lActBranch_upper_of_rm
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (K T : ℝ) (x : M) (Z : TangentSpace I x) (tau : ℝ)
    (hdom : (Z, tau) ∈ lExpPosDom S T x)
    (hconj : ¬ IsLConjugate S T x Z tau)
    (hRm : ∀ t ∈ Icc (T - tau) T, ∀ y : M,
      normSq0S (I := I) (S.base.metric t) y 4
        (S.base.rm04 t y) ≤ K) :
    (fun y : M => lCost S T x y tau) ≤ᶠ[nhds (lExp S T x Z tau)]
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
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (T : ℝ) (x : M) {Z W : TangentSpace I x} {tau : ℝ}
    (hZmin : (Z, tau) ∈ lMinDomain S T x)
    (hWmin : (W, tau) ∈ lMinDomain S T x)
    (hZconj : ¬ IsLConjugate S T x Z tau)
    (hWconj : ¬ IsLConjugate S T x W tau)
    (hZW : Z ≠ W)
    (hpos : lExp S T x Z tau = lExp S T x W tau)
    (hbdd : ∀ᶠ y in nhds (lExp S T x Z tau),
      BddBelow {r : ℝ | ∃ gamma : ℝ → M,
        ContMDiff 𝓘(ℝ, ℝ) I 1 gamma ∧ gamma 0 = x ∧ gamma (Real.sqrt tau) = y ∧
          lRegularizedAction S T gamma 0 (Real.sqrt tau) = r}) :
    ¬ MDifferentiableAt I (modelWithCornersSelf ℝ ℝ)
      (fun y : M => lCost S T x y tau) (lExp S T x Z tau) := by
  let hZdom : (Z, tau) ∈ lExpPosDom S T x :=
    ((mem_lMinDomain S T x Z tau).1 hZmin).1
  let hWdom : (W, tau) ∈ lExpPosDom S T x :=
    ((mem_lMinDomain S T x W tau).1 hWmin).1
  let b : ℝ := Real.sqrt tau
  let y : M := lExp S T x Z tau
  let hZbranch : IsMinimizingBranch (I := I) (S.base.metric (T - tau))
      (fun q : M => lCost S T x q tau) y :=
    { branch := lActBranch S hS T x Z tau hZdom hZconj
      differentiableAt := (lActBranch_hasMFD S hS T x Z tau hZdom hZconj).mdifferentiableAt
      upper := by
        simpa only [y] using lActBranch_upper_of_bdd S hS T x Z tau hZdom hZconj hbdd
      touch := by
        simpa only [y, hZdom] using lActBranch_touch S hS T x Z tau hZmin hZconj
      velocity := lVelocity (I := I) (lRegularizedCurve S T x Z) b
      mfderiv_branch := (lActBranch_hasMFD S hS T x Z tau hZdom hZconj).mfderiv }
  have hbddW : ∀ᶠ y in nhds (lExp S T x W tau),
      BddBelow {r : ℝ | ∃ gamma : ℝ → M,
        ContMDiff 𝓘(ℝ, ℝ) I 1 gamma ∧ gamma 0 = x ∧
          gamma (Real.sqrt tau) = y ∧
          lRegularizedAction S T gamma 0 (Real.sqrt tau) = r} := by
    rw [← hpos]
    exact hbdd
  let hWbranch : IsMinimizingBranch (I := I) (S.base.metric (T - tau))
      (fun q : M => lCost S T x q tau) y :=
    { branch := lActBranch S hS T x W tau hWdom hWconj
      differentiableAt := by
        change MDifferentiableAt I (modelWithCornersSelf ℝ ℝ)
          (lActBranch S hS T x W tau hWdom hWconj) (lExp S T x Z tau)
        rw [hpos]
        exact (lActBranch_hasMFD S hS T x W tau hWdom hWconj).mdifferentiableAt
      upper := by
        change (fun q : M => lCost S T x q tau) ≤ᶠ[nhds (lExp S T x Z tau)]
          lActBranch S hS T x W tau hWdom hWconj
        rw [hpos]
        exact lActBranch_upper_of_bdd S hS T x W tau hWdom hWconj hbddW
      touch := by
        change lActBranch S hS T x W tau hWdom hWconj (lExp S T x Z tau) =
          lCost S T x (lExp S T x Z tau) tau
        rw [hpos]
        simpa only [hWdom] using lActBranch_touch S hS T x W tau hWmin hWconj
      velocity := lVelocity (I := I) (lRegularizedCurve S T x W) b
      mfderiv_branch := by
        change mfderiv I (modelWithCornersSelf ℝ ℝ)
          (lActBranch S hS T x W tau hWdom hWconj) (lExp S T x Z tau) =
          LinearMap.toContinuousLinearMap
            (Geometry.Operator.metricFlatMap (S.base.metric (T - tau))
              (lExp S T x Z tau)
              (lVelocity (I := I) (lRegularizedCurve S T x W) (Real.sqrt tau)))
        rw [hpos]
        exact (lActBranch_hasMFD S hS T x W tau hWdom hWconj).mfderiv }
  have hvelNe : hZbranch.velocity ≠ hWbranch.velocity := by
    rcases (mem_lExpPosDom S T x Z tau).1 hZdom with ⟨_htau, _hZtau, hZb⟩
    rcases (mem_lExpPosDom S T x W tau).1 hWdom with ⟨_hWtau, _hWtau0, hWb⟩
    change lVelocity (I := I) (lRegularizedCurve S T x Z) b ≠
      lVelocity (I := I) (lRegularizedCurve S T x W) b
    apply lRegularizedCurve_endpoint_velocity_ne_of_initialVector_ne_of_endpoint_eq
      S hS T x hZb hWb hZW
    simpa only [b, lExp] using hpos
  exact not_differentiableAt_value_of_two_minimizing_branches hZbranch hWbranch hvelNe

theorem lCost_nondiff_two_of_rm
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (K T : ℝ) (x : M) {Z W : TangentSpace I x} {tau : ℝ}
    (hZmin : (Z, tau) ∈ lMinDomain S T x)
    (hWmin : (W, tau) ∈ lMinDomain S T x)
    (hZconj : ¬ IsLConjugate S T x Z tau)
    (hWconj : ¬ IsLConjugate S T x W tau)
    (hZW : Z ≠ W)
    (hpos : lExp S T x Z tau = lExp S T x W tau)
    (hRm : ∀ t ∈ Icc (T - tau) T, ∀ y : M,
      normSq0S (I := I) (S.base.metric t) y 4
        (S.base.rm04 t y) ≤ K) :
    ¬ MDifferentiableAt I (modelWithCornersSelf ℝ ℝ)
      (fun y : M => lCost S T x y tau) (lExp S T x Z tau) := by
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
