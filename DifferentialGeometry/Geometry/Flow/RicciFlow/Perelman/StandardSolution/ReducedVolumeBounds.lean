module

public import DifferentialGeometry.Analysis.Integration.Gaussian.PositiveDefiniteTail
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Jacobian.SourceGaussian
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ShortTime.JacobianLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ShortTime.ReducedLengthLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MinPrefix
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MinVector
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.RedJacobian
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ReducedVolumeComplete
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ReducedVolumeMonotonicity
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

private theorem lInjDomain_eq_iUnion_rat_of_down
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : ℝ) (x : M) (tau : ℝ)
    (hdown : ∀ {Z : E} {sigma rho : ℝ},
      (Z, sigma) ∈ lMinDomain S D T x →
      0 < rho → rho ≤ sigma →
      (Z, rho) ∈ lMinDomain S D T x) :
    lInjDomain S D T x tau =
      ⋃ q : {q : ℚ // max tau 0 < (q : ℝ)},
        {Z : E | (Z, (q.1 : ℝ)) ∈ lMinDomain S D T x} := by
  ext Z
  change (∃ sigma > tau, (Z, sigma) ∈ lMinDomain S D T x) ↔ _
  constructor
  · rintro ⟨sigma, hsigma, hmin⟩
    have hsigmaPos : 0 < sigma :=
      lMinDomain_pos S T x Z sigma hmin
    obtain ⟨q, hqlo, hqhi⟩ :=
      exists_rat_btwn (max_lt hsigma hsigmaPos)
    refine mem_iUnion.mpr ⟨⟨q, hqlo⟩, ?_⟩
    exact hdown hmin ((le_max_right tau 0).trans_lt hqlo) hqhi.le
  · intro hZ
    rcases mem_iUnion.mp hZ with ⟨q, hq⟩
    exact ⟨(q.1 : ℝ), (le_max_left tau 0).trans_lt q.2, hq⟩

private theorem lCutDomain_eq_diff
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : ℝ) (x : M) (tau : ℝ) :
    lCutDomain S D T x tau =
      {Z : E | (Z, tau) ∈ lMinDomain S D T x} \
        lInjDomain S D T x tau := by
  ext Z
  exact mem_lCutDomain S T x tau Z

noncomputable def lCutTime
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
    (T : ℝ) (x : M) (Z : E) : ℝ≥0∞ :=
  ⨆ sigma : {sigma : ℝ // (Z, sigma) ∈ lMinDomain S D T x},
    ENNReal.ofReal sigma.1

theorem ofReal_lt_lCutTime_iff
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : ℝ) (x : M) (tau : ℝ) (Z : E) :
    ENNReal.ofReal tau < lCutTime S D T x Z ↔
      Z ∈ lInjDomain S D T x tau := by
  unfold lCutTime
  rw [lt_iSup_iff]
  constructor
  · rintro ⟨sigma, hsigma⟩
    refine ⟨sigma.1, ?_, sigma.2⟩
    exact (ENNReal.ofReal_lt_ofReal_iff
      (lMinDomain_pos S T x Z sigma.1 sigma.2)).1 hsigma
  · rintro ⟨sigma, hsigma, hmin⟩
    refine ⟨⟨sigma, hmin⟩, ?_⟩
    exact (ENNReal.ofReal_lt_ofReal_iff
      (lMinDomain_pos S T x Z sigma hmin)).2 hsigma

theorem mem_lCutDomain_iff_lCutTime_eq
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : ℝ) (x : M) (tau : ℝ) (Z : E) :
    Z ∈ lCutDomain S D T x tau ↔
      (Z, tau) ∈ lMinDomain S D T x ∧ lCutTime S D T x Z = ENNReal.ofReal tau := by
  rw [mem_lCutDomain S T x tau Z]
  constructor
  · rintro ⟨hmin, hnot⟩
    refine ⟨hmin, le_antisymm ?_ ?_⟩
    · exact le_of_not_gt (fun h => hnot ((ofReal_lt_lCutTime_iff S T x tau Z).mp h))
    · exact le_iSup_of_le (⟨tau, hmin⟩ : {sigma : ℝ // (Z, sigma) ∈ lMinDomain S D T x}) le_rfl
  · rintro ⟨hmin, heq⟩
    refine ⟨hmin, ?_⟩
    intro hinj
    have hlt := (ofReal_lt_lCutTime_iff S T x tau Z).mpr hinj
    rw [heq] at hlt
    exact (lt_irrefl _) hlt

section Measurable

variable [MeasurableSpace E]

private theorem lInjDomain_meas_of_down
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : ℝ) (x : M) (tau : ℝ)
    (hdown : ∀ {Z : E} {sigma rho : ℝ},
      (Z, sigma) ∈ lMinDomain S D T x →
      0 < rho → rho ≤ sigma →
      (Z, rho) ∈ lMinDomain S D T x)
    (hslice : ∀ rho : ℝ, 0 < rho →
      MeasurableSet {Z : E | (Z, rho) ∈ lMinDomain S D T x}) :
    MeasurableSet (lInjDomain S D T x tau) := by
  rw [lInjDomain_eq_iUnion_rat_of_down S T x tau hdown]
  apply MeasurableSet.iUnion
  intro q
  exact hslice (q.1 : ℝ) ((le_max_right tau 0).trans_lt q.2)

end Measurable

private theorem downward_minimality_of_regular_slab_bounds
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.metric t) z 4 (S.rm04 t z) ≤ K) :
    ∀ {Z : E} {sigma rho : ℝ}, (Z, sigma) ∈ lMinDomain S D T x →
      0 < rho → rho ≤ sigma → (Z, rho) ∈ lMinDomain S D T x := by
  intro Z sigma rho hmin hrho hle
  have hdom := ((mem_lMinDomain S T x Z sigma).mp hmin).1
  have hsigma := lMinDomain_pos S T x Z sigma hmin
  have hreg : Icc (T - sigma) T ⊆ D.regular := by
    intro t ht
    have ht0 : 0 ≤ T - t := sub_nonneg.mpr ht.2
    have htS : T - t ≤ sigma := by linarith only [ht.1]
    have hsqrt : Real.sqrt (T - t) ∈ Icc (0 : ℝ) (Real.sqrt sigma) :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt htS⟩
    have h := lExpPosDom_regularity S T x Z hdom hsqrt
    have heq : T - (Real.sqrt (T - t)) ^ 2 = t := by rw [Real.sq_sqrt ht0]; ring
    simpa only [heq] using h
  obtain ⟨K, hK⟩ := hRm sigma hsigma hreg
  exact lMinDomain_down_of_rm S hS K T x Z hmin hrho hle hK

theorem measurableSet_lInjDomain_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.metric t) z 4 (S.rm04 t z) ≤ K)
    (tau : ℝ) : @MeasurableSet E (borel E) (lInjDomain S D T x tau) := by
  let : MeasurableSpace E := borel E
  exact lInjDomain_meas_of_down S T x tau
    (downward_minimality_of_regular_slab_bounds S hS T x hRm)
    (fun rho _hrho => measurableSet_lMinDomain_slice_of_rm S hS T x hRm rho)

theorem measurableSet_lCutDomain_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.metric t) z 4 (S.rm04 t z) ≤ K)
    (tau : ℝ) : @MeasurableSet E (borel E) (lCutDomain S D T x tau) := by
  let : MeasurableSpace E := borel E
  rw [lCutDomain_eq_diff S T x tau]
  exact (measurableSet_lMinDomain_slice_of_rm S hS T x hRm tau).diff
    (measurableSet_lInjDomain_of_rm S hS T x hRm tau)

theorem measurable_lCutTime_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
        normSq0S (I := I) (S.metric t) z 4 (S.rm04 t z) ≤ K) :
    @Measurable E ℝ≥0∞ (borel E) (borel ℝ≥0∞) (lCutTime S D T x) := by
  let : MeasurableSpace E := borel E
  apply measurable_of_Ioi (f := lCutTime S D T x)
  intro a
  by_cases ha : a = (∞ : ℝ≥0∞)
  · subst a
    simpa only [Ioi_top, preimage_empty] using
      (MeasurableSet.empty : MeasurableSet (∅ : Set E))
  · have heq :
        (lCutTime S D T x) ⁻¹' Ioi a =
          lInjDomain S D T x a.toReal := by
      ext Z
      change a < lCutTime S D T x Z ↔ _
      simpa only [ENNReal.ofReal_toReal ha] using
        (ofReal_lt_lCutTime_iff S T x a.toReal Z)
    rw [heq]
    exact measurableSet_lInjDomain_of_rm S hS T x hRm a.toReal
end DifferentialGeometry.RicciFlow
end
end

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

private theorem original_min_terminal_regular
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (x : M)
    (Z : TangentSpace I x) {sigma : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x) :
    T ∈ D.regular := by
  have hdom : (Z, sigma) ∈ lExpPosDom S D T x :=
    ((mem_lMinDomain S T x Z sigma).mp hmin).1
  have hclock := lExpPosDom_regularity S T x Z hdom
    (show (0 : ℝ) ∈ Icc (0 : ℝ) (Real.sqrt sigma) from
      ⟨le_rfl, Real.sqrt_nonneg sigma⟩)
  simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero] using hclock

theorem lRedLen_sq_lim_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (K T : ℝ) (x : M)
    (Z : TangentSpace I x) {sigma : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (hRm : ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
      normSq0S (I := I) (S.metric t) y 4
        (S.rm04 t y) ≤ K) :
    Tendsto
      (fun s : ℝ ↦ redLength S T x (lExp S D T x Z (s ^ 2)) (s ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 ((S.metric T).inner x Z Z)) := by
  have hsigma : 0 < sigma := lMinDomain_pos S T x Z sigma hmin
  have hT : T ∈ D.regular := original_min_terminal_regular S T x Z hmin
  have hsToZero : Tendsto (fun s : Real ↦ s ^ 2)
      (𝓝[>] (0 : Real)) (𝓝 (0 : Real)) := by
    have hid : Tendsto (fun s : Real ↦ s) (𝓝[>] (0 : Real))
        (𝓝 (0 : Real)) :=
      tendsto_id.mono_left inf_le_left
    simpa only [zero_pow (by norm_num : (2 : Nat) ≠ 0)] using hid.pow 2
  have hsLt : ∀ᶠ s in 𝓝[>] (0 : Real), s ^ 2 < sigma :=
    hsToZero.eventually (Iio_mem_nhds hsigma)
  have hEq :
      (fun s : Real ↦
        lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 s / (2 * s)) =ᶠ[𝓝[>] (0 : Real)]
      fun s : Real ↦
        redLength (I := I) S T x (lExp (I := I) S D T x Z (s ^ 2))
          (s ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, hsLt] with s hs hsSq
    have hs0 : 0 < s ^ 2 := sq_pos_of_pos hs
    have hminSq : (Z, s ^ 2) ∈ lMinDomain S D T x :=
      lMinDomain_down_of_rm S hS K T x Z hmin hs0 hsSq.le hRm
    have hcost := ((mem_lMinDomain S T x Z (s ^ 2)).1 hminSq).2
    have hlen :
        lLength S T (fun r : Real ↦ lExp S D T x Z r) 0 (s ^ 2) =
          lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 s := by
      change lLength S T (squareRootReparametrization (lRegularizedCurve S D T x Z)) 0 (s ^ 2) = _
      have hlenSq := lLength_squareRootReparametrization_eq_lRegularizedAction (I := I) S T
        (lRegularizedCurve S D T x Z) (s ^ 2) hs0.le
      rw [Real.sqrt_sq hs.le] at hlenSq
      exact hlenSq
    change lRegularizedAction S T (lRegularizedCurve S D T x Z) 0 s / (2 * s) =
      lCost S T x (lExp S D T x Z (s ^ 2)) (s ^ 2) /
        (2 * Real.sqrt (s ^ 2))
    rw [Real.sqrt_sq hs.le]
    exact congrArg (fun q : Real ↦ q / (2 * s)) (hlen.symm.trans hcost)
  exact (tendsto_lRegularizedAction_div_at_zero S hS T x Z hT).congr' hEq

theorem lRedJac_zero_lim_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (K T : ℝ) (x : M)
    (Z : TangentSpace I x) {sigma : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (hRm : ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
      normSq0S (I := I) (S.metric t) y 4
        (S.rm04 t y) ≤ K) :
    Tendsto (fun s : ℝ ↦ lReducedJacobian S D T x Z (s ^ 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
        Real.exp (-(S.metric T).inner x Z Z))) := by
  have hsigma : 0 < sigma := lMinDomain_pos S T x Z sigma hmin
  have hT : T ∈ D.regular := original_min_terminal_regular S T x Z hmin
  have hden := tendsto_normalized_lExpDensity_at_zero S hS T x Z hT
  have hlen := lRedLen_sq_lim_of_rm S hS K T x Z hmin hRm
  have hexp : Tendsto
      (fun s : Real ↦ Real.exp
        (-redLength S T x (lExp S D T x Z (s ^ 2)) (s ^ 2)))
      (𝓝[>] (0 : Real))
      (𝓝 (Real.exp (-(S.metric T).inner x Z Z))) :=
    by simpa only [Real.exp_eq_exp_ℝ] using hlen.neg.exp
  have hpi : Tendsto
      (fun _ : Real ↦ ((Real.pi : Real) ^
        ((Module.finrank Real E : Real) / 2))⁻¹)
      (𝓝[>] (0 : Real))
      (𝓝 (((Real.pi : Real) ^
        ((Module.finrank Real E : Real) / 2))⁻¹)) :=
    tendsto_const_nhds
  have hcore : Tendsto
      (fun s : Real ↦
        (lExpDensity S D T x Z (s ^ 2) /
            (2 * s) ^ (Module.finrank Real E)) *
          ((Real.pi : Real) ^
            ((Module.finrank Real E : Real) / 2))⁻¹ *
          Real.exp
            (-redLength S T x (lExp S D T x Z (s ^ 2)) (s ^ 2)))
      (𝓝[>] (0 : Real))
      (𝓝 (lSourceDensity S T x *
        ((Real.pi : Real) ^
          ((Module.finrank Real E : Real) / 2))⁻¹ *
        Real.exp (-(S.metric T).inner x Z Z))) :=
    (hden.mul hpi).mul hexp
  have hsToZero : Tendsto (fun s : Real ↦ s ^ 2)
      (𝓝[>] (0 : Real)) (𝓝 (0 : Real)) := by
    have hid : Tendsto (fun s : Real ↦ s) (𝓝[>] (0 : Real))
        (𝓝 (0 : Real)) :=
      tendsto_id.mono_left inf_le_left
    simpa only [zero_pow (by norm_num : (2 : Nat) ≠ 0)] using hid.pow 2
  have hsLt : ∀ᶠ s in 𝓝[>] (0 : Real), s ^ 2 < sigma :=
    hsToZero.eventually (Iio_mem_nhds hsigma)
  have heq :
      (fun s : Real ↦ lReducedJacobian S D T x Z (s ^ 2) * lSourceDensity S T x) =ᶠ[𝓝[>] (0 : Real)]
      fun s : Real ↦
        (lExpDensity S D T x Z (s ^ 2) /
            (2 * s) ^ (Module.finrank Real E)) *
          ((Real.pi : Real) ^
            ((Module.finrank Real E : Real) / 2))⁻¹ *
          Real.exp
            (-redLength S T x (lExp S D T x Z (s ^ 2)) (s ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin, hsLt] with s hs hsSq
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hsSq0 : 0 < s ^ 2 := sq_pos_of_pos hs
    have hdomSq : (Z, s ^ 2) ∈ lExpPosDom S D T x :=
      lExpPosDom_down S T x Z
        (((mem_lMinDomain S T x Z sigma).mp hmin).1) hsSq0 hsSq.le
    have hnconjSq : ¬ IsLConjugate S D T x Z (s ^ 2) :=
      lMinVec_nconj_lt_of_rm S hS K T x hmin hsSq hRm
    have hsPow : Real.exp
        ((Module.finrank Real E : Real) / 2 * Real.log (s ^ 2)) =
        s ^ (Module.finrank Real E) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hsSq0, ← Real.rpow_two s,
        ← Real.rpow_mul hs.le]
      rw [show (2 : Real) * ((Module.finrank Real E : Real) / 2) =
          (Module.finrank Real E : Real) by ring, Real.rpow_natCast]
    have hfourPi : 0 < (4 : Real) * Real.pi :=
      mul_pos (by norm_num) Real.pi_pos
    have hfourPow : Real.exp
        ((Module.finrank Real E : Real) / 2 * Real.log (4 * Real.pi)) =
        (2 : Real) ^ (Module.finrank Real E) *
          (Real.pi : Real) ^ ((Module.finrank Real E : Real) / 2) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hfourPi]
      rw [show (4 : Real) * Real.pi = (2 : Real) ^ 2 * Real.pi by ring,
        Real.mul_rpow (sq_nonneg (2 : Real)) Real.pi_pos.le,
        ← Real.rpow_two (2 : Real),
        ← Real.rpow_mul (by norm_num : (0 : Real) ≤ 2)]
      rw [show (2 : Real) * ((Module.finrank Real E : Real) / 2) =
          (Module.finrank Real E : Real) by ring, Real.rpow_natCast]
    have hpi0 : (Real.pi : Real) ^
        ((Module.finrank Real E : Real) / 2) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos Real.pi_pos _)
    rw [lRedJac_mul_src_of_nonconj S T x Z (s ^ 2) hdomSq hnconjSq]
    unfold DifferentialGeometry.RicciFlow.Perelman.redDensity
    rw [Real.exp_sub, Real.exp_sub, hsPow, hfourPow]
    field_simp [hs0, hpi0]
    ring
  have hprod : Tendsto
      (fun s : Real ↦ lReducedJacobian S D T x Z (s ^ 2) * lSourceDensity S T x)
      (𝓝[>] (0 : Real))
      (𝓝 (lSourceDensity S T x *
        ((Real.pi : Real) ^
          ((Module.finrank Real E : Real) / 2))⁻¹ *
        Real.exp (-(S.metric T).inner x Z Z))) :=
    hcore.congr' heq.symm
  have hsrc0 : lSourceDensity S T x ≠ 0 :=
    ne_of_gt (lSourceDensity_pos S T x)
  have hdiv := hprod.div_const (lSourceDensity S T x)
  have hfun :
      (fun s : Real ↦
        (lReducedJacobian S D T x Z (s ^ 2) * lSourceDensity S T x) /
          lSourceDensity S T x) =
      (fun s : Real ↦ lReducedJacobian S D T x Z (s ^ 2)) := by
    funext s
    exact mul_div_cancel_right₀ _ hsrc0
  have htarget :
      (lSourceDensity S T x *
          ((Real.pi : Real) ^
            ((Module.finrank Real E : Real) / 2))⁻¹ *
          Real.exp (-(S.metric T).inner x Z Z)) /
        lSourceDensity S T x =
      ((Real.pi : Real) ^
          ((Module.finrank Real E : Real) / 2))⁻¹ *
        Real.exp (-(S.metric T).inner x Z Z) := by
    field_simp [hsrc0]
  rw [hfun, htarget] at hdiv
  exact hdiv

theorem lRedJac_tau_lim_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (K T : ℝ) (x : M)
    (Z : TangentSpace I x) {sigma : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (hRm : ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
      normSq0S (I := I) (S.metric t) y 4
        (S.rm04 t y) ≤ K) :
    Tendsto (fun tau : ℝ ↦ lReducedJacobian S D T x Z tau)
      (𝓝[>] (0 : ℝ))
      (𝓝 (((Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
        Real.exp (-(S.metric T).inner x Z Z))) := by
  have hsqrt : Tendsto Real.sqrt
      (𝓝[>] (0 : Real)) (𝓝[>] (0 : Real)) :=
    tendsto_nhdsWithin_iff.mpr ⟨
      by
        simpa only [Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto (0 : Real)).mono_left nhdsWithin_le_nhds,
      by
        filter_upwards [self_mem_nhdsWithin] with tau htau
        exact Real.sqrt_pos.2 htau⟩
  have hlim := (lRedJac_zero_lim_of_rm S hS K T x Z hmin hRm).comp hsqrt
  have heq :
      (fun tau : Real ↦ lReducedJacobian S D T x Z tau) =ᶠ[𝓝[>] (0 : Real)]
        (fun tau : Real ↦ lReducedJacobian S D T x Z (Real.sqrt tau ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with tau htau
    rw [Real.sq_sqrt htau.le]
  exact hlim.congr' heq.symm

variable [NeZero (Module.finrank ℝ E)]

theorem lRedJac_le_gauss_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (K T : ℝ) (x : M)
    {Z : TangentSpace I x} {sigma tau : ℝ}
    (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (htau : 0 < tau) (hlt : tau < sigma)
    (hRm : ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
      normSq0S (I := I) (S.metric t) y 4
        (S.rm04 t y) ≤ K) :
    lReducedJacobian S D T x Z tau ≤
      ((Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
        Real.exp (-(S.metric T).inner x Z Z) := by
  have hclock : Tendsto (fun r : ℝ ↦ r)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < tau :=
    hclock.eventually (Iio_mem_nhds htau)
  have hanti := lRedJac_antitoneOn_of_rm S hS K T x hmin hRm
  have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      lReducedJacobian S D T x Z tau ≤ lReducedJacobian S D T x Z r := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with r hr hrt
    exact hanti ⟨hr, hrt.trans hlt⟩ ⟨htau, hlt⟩ hrt.le
  exact ge_of_tendsto
    (lRedJac_tau_lim_of_rm S hS K T x Z hmin hRm) hle

end DifferentialGeometry.RicciFlow

end
end

set_option autoImplicit false
noncomputable section

open Bundle Filter Set MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
theorem lSourceGaussian_tail_eq_spd
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (x : M) (R : ℝ) :
    (∫⁻ Z : E in {Z | R < Real.sqrt ((S.metric T).inner x Z Z)},
      ENNReal.ofReal (lSourceGaussian S T x Z) ∂modelHaar (E := E)) =
      ∫⁻ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) in
        {y | R < Real.sqrt (inner ℝ y
          (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ E))
            (𝕜 := ℝ) (lSourceGram S T x) y))},
        ENNReal.ofReal
          (((Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
            Real.sqrt (lSourceGram S T x).det *
            Real.exp (-inner ℝ y
              (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ E))
                (𝕜 := ℝ) (lSourceGram S T x) y))) ∂volume := by
  classical
  let A := lSourceGram S T x
  let e := toEuclidean (E := E)
  let sE : Set E := {Z | R < Real.sqrt ((S.metric T).inner x Z Z)}
  let sU : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    {y | R < Real.sqrt (inner ℝ y
      (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ E)) (𝕜 := ℝ) A y))}
  let G : E → ℝ≥0∞ := sE.indicator (fun Z ↦ ENNReal.ofReal (lSourceGaussian S T x Z))
  have hsE : MeasurableSet sE := by
    dsimp only [sE]
    apply measurableSet_lt measurable_const
    fun_prop
  have hsU : MeasurableSet sU := by
    dsimp only [sU]
    apply measurableSet_lt measurable_const
    fun_prop
  have hmem : ∀ y, e.symm y ∈ sE ↔ y ∈ sU := by
    intro y
    simp only [sE, sU, Set.mem_ofPred_eq]
    have hquad := lSourceGram_quadraticForm S T x (e.symm y)
    simp only [e, ContinuousLinearEquiv.apply_symm_apply] at hquad
    rw [← hquad]
  have hpoint : ∀ y,
      G (e.symm y) =
        sU.indicator
          (fun z ↦ ENNReal.ofReal
            (((Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
              Real.sqrt A.det * Real.exp (-inner ℝ z
                (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ E))
                  (𝕜 := ℝ) A z)))) y := by
    intro y
    by_cases hy : y ∈ sU
    · have hEy : e.symm y ∈ sE := (hmem y).mpr hy
      simp only [G, Set.indicator_of_mem hEy, Set.indicator_of_mem hy]
      rw [lSourceGaussian_eq_metric_norm]
      have hquad := lSourceGram_quadraticForm S T x (e.symm y)
      simp only [e, ContinuousLinearEquiv.apply_symm_apply] at hquad
      rw [← hquad]
      rfl
    · have hEy : e.symm y ∉ sE := fun h ↦ hy ((hmem y).mp h)
      simp only [G, Set.indicator_of_notMem hEy,
        Set.indicator_of_notMem hy]
  calc
    (∫⁻ Z : E in sE, ENNReal.ofReal (lSourceGaussian S T x Z)
        ∂modelHaar (E := E)) =
        ∫⁻ Z : E, G Z ∂modelHaar (E := E) := by
      rw [← lintegral_indicator hsE]
    _ = ∫⁻ y, G ((toEuclidean (E := E)).symm y)
        ∂Measure.map (toEuclidean (E := E)) (modelHaar (E := E)) := by
      symm
      calc
        (∫⁻ y, G ((toEuclidean (E := E)).symm y)
            ∂Measure.map (toEuclidean (E := E)) (modelHaar (E := E))) =
            ∫⁻ Z, G ((toEuclidean (E := E)).symm (toEuclidean Z))
              ∂modelHaar (E := E) :=
          (toEuclidean (E := E)).toHomeomorph.measurableEmbedding.lintegral_map _
        _ = ∫⁻ Z, G Z ∂modelHaar (E := E) := by
          refine lintegral_congr fun Z ↦ ?_
          rw [ContinuousLinearEquiv.symm_apply_apply]
    _ = ∫⁻ y, G ((toEuclidean (E := E)).symm y)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
      rw [map_toEuclidean_modelHaar_eq_volume (E := E)]
    _ = ∫⁻ y in sU, ENNReal.ofReal
        (((Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
          Real.sqrt A.det * Real.exp (-inner ℝ y
            (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ E))
              (𝕜 := ℝ) A y))) ∂volume := by
      rw [← lintegral_indicator hsU]
      exact lintegral_congr fun y ↦ by
        simpa only [e] using hpoint y

theorem lRedJac_src_le_of_rm
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (I := I) (S.metric t) y 4 (S.rm04 t y) ≤ K)
    (tau : ℝ) (htau : 0 < tau) {Z : E}
    (hZ : Z ∈ lInjDomain S D T x tau) :
    ENNReal.ofReal (lReducedJacobian S D T x Z tau * lSourceDensity S T x) ≤
      ENNReal.ofReal (lSourceGaussian S T x Z) := by
  obtain ⟨sigma, hsigma, hmin⟩ := hZ
  have hsigmapos : 0 < sigma := htau.trans hsigma
  have hdom : (Z, sigma) ∈ lExpPosDom S D T x :=
    ((mem_lMinDomain S T x Z sigma).mp hmin).1
  have hregSigma : Icc (T - sigma) T ⊆ D.regular := by
    intro t ht
    have hnonneg : 0 ≤ T - t := sub_nonneg.mpr ht.2
    have hback : T - t ≤ sigma := by linarith only [ht.1]
    have hsqrt : Real.sqrt (T - t) ∈ Icc (0 : ℝ) (Real.sqrt sigma) :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hback⟩
    have hclock := lExpPosDom_regularity S T x Z hdom hsqrt
    have heq : T - (Real.sqrt (T - t)) ^ 2 = t := by
      rw [Real.sq_sqrt hnonneg]
      ring
    simpa only [heq] using hclock
  obtain ⟨K, hK⟩ := hRm sigma hsigmapos hregSigma
  apply ENNReal.ofReal_le_ofReal
  rw [lSourceGaussian_eq_metric_norm]
  calc
    lReducedJacobian S D T x Z tau * lSourceDensity S T x ≤
        (((Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
          Real.exp (-(S.metric T).inner x Z Z)) * lSourceDensity S T x :=
      mul_le_mul_of_nonneg_right
        (lRedJac_le_gauss_of_rm S hS K T x hmin htau hsigma hK)
        (lSourceDensity_pos S T x).le
    _ = ((Real.pi : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ *
        lSourceDensity S T x * Real.exp (-(S.metric T).inner x Z Z) := by
      ring

theorem lRedJac_tail_le_of_rm
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (I := I) (S.metric t) y 4 (S.rm04 t y) ≤ K)
    (tau R : ℝ) (htau : 0 < tau) :
    (∫⁻ Z : E in lInjDomain S D T x tau ∩
        {Z | R < Real.sqrt ((S.metric T).inner x Z Z)},
      ENNReal.ofReal (lReducedJacobian S D T x Z tau * lSourceDensity S T x)
        ∂modelHaar (E := E)) ≤
      ∫⁻ Z : E in {Z | R < Real.sqrt ((S.metric T).inner x Z Z)},
        ENNReal.ofReal (lSourceGaussian S T x Z) ∂modelHaar (E := E) := by
  have hgauss : Measurable (fun Z : E ↦ ENNReal.ofReal (lSourceGaussian S T x Z)) := by
    unfold lSourceGaussian
    fun_prop
  calc
    (∫⁻ Z : E in lInjDomain S D T x tau ∩
        {Z | R < Real.sqrt ((S.metric T).inner x Z Z)},
      ENNReal.ofReal (lReducedJacobian S D T x Z tau * lSourceDensity S T x)
        ∂modelHaar (E := E)) ≤
        ∫⁻ Z : E in lInjDomain S D T x tau ∩
          {Z | R < Real.sqrt ((S.metric T).inner x Z Z)},
          ENNReal.ofReal (lSourceGaussian S T x Z) ∂modelHaar (E := E) :=
      setLIntegral_mono hgauss fun Z hZ ↦
        lRedJac_src_le_of_rm S hS T x hRm tau htau hZ.1
    _ ≤ ∫⁻ Z : E in {Z | R < Real.sqrt ((S.metric T).inner x Z Z)},
        ENNReal.ofReal (lSourceGaussian S T x Z) ∂modelHaar (E := E) :=
      lintegral_mono_set inter_subset_right

theorem lRedJac_tail_unif_of_rm (eps : ℝ≥0∞) (heps : 0 < eps) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)),
        IsSolutionOn (I := I) S D → ∀ (T : ℝ) (x : M),
        (∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
          ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
            normSq0S (I := I) (S.metric t) y 4 (S.rm04 t y) ≤ K) →
        ∀ tau : ℝ, 0 < tau →
        (∫⁻ Z : E in lInjDomain S D T x tau ∩
            {Z | R < Real.sqrt ((S.metric T).inner x Z Z)},
          ENNReal.ofReal (lReducedJacobian S D T x Z tau * lSourceDensity S T x)
            ∂modelHaar (E := E)) ≤ eps := by
  let : Nonempty (Fin (Module.finrank ℝ E)) :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))⟩⟩
  obtain ⟨R, hR, htail⟩ :=
    Analysis.Integration.Gaussian.gaussianPosDef_uniform_tail (n := Fin (Module.finrank ℝ E)) eps heps
  refine ⟨R, hR, ?_⟩
  intro D S hS T x hRm tau htau
  refine (lRedJac_tail_le_of_rm S hS T x hRm tau R htau).trans ?_
  rw [lSourceGaussian_tail_eq_spd S T x R]
  simpa only [Fintype.card_fin] using htail (lSourceGram S T x) (lSourceGram_posDef S T x)

variable [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

theorem redVolume_le_one_of_rm
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (hg : RiemannianMetricComplete (I := I) (S.metric T)) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (I := I) (S.metric t) y 4 (S.rm04 t y) ≤ K)
    (tau : ℝ) (htau : 0 < tau) (hslab : Icc (T - tau) T ⊆ D.regular) :
    DifferentialGeometry.RicciFlow.redVolume S T x tau ≤ 1 := by
  rw [redVolume_lint_of_rm S hS T hg x hRm tau htau hslab]
  calc
    (∫⁻ Z in lInjDomain S D T x tau,
        ENNReal.ofReal (lReducedJacobian S D T x Z tau * lSourceDensity S T x)
        ∂modelHaar (E := E)) ≤
        ∫⁻ Z in lInjDomain S D T x tau,
          ENNReal.ofReal (lSourceGaussian S T x Z) ∂modelHaar (E := E) := by
      refine setLIntegral_mono'
        (measurableSet_lInjDomain_of_rm S hS T x hRm tau) ?_
      intro Z hZ
      exact lRedJac_src_le_of_rm S hS T x hRm tau htau hZ
    _ ≤ ∫⁻ Z : E, ENNReal.ofReal (lSourceGaussian S T x Z)
        ∂modelHaar (E := E) := setLIntegral_le_lintegral _ _
    _ = 1 := lSourceGaussian_mass S T x

end DifferentialGeometry.RicciFlow

end
