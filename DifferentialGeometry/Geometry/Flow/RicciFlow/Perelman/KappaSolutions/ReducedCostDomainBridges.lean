module

public import DifferentialGeometry.Analysis.Calculus.DiniComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.MovingSlope
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.MinPrefix

public section


open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.RicciFlow.Perelman

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric (normSq0S)
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {D : Analysis.TimeInterval.RealTimeInterval}

section Topological

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem lInjDomain_subset_of_le
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (x : M) {tau rho : ℝ}
    (h : tau ≤ rho) :
    lInjDomain S D T x rho ⊆ lInjDomain S D T x tau := by
  rintro Z ⟨sigma, hsigma, hmin⟩
  exact ⟨sigma, lt_of_le_of_lt h hsigma, hmin⟩

theorem mem_lInjDomain_of_mem_lMinDomain_of_lt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (x : M)
    {Z : E} {tau sigma : ℝ} (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (htau : tau < sigma) : Z ∈ lInjDomain S D T x tau :=
  ⟨sigma, htau, hmin⟩

end Topological

section PseudoMetric

variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem lMinDomain_subset_lInjDomain_iff_lCutDomain_eq_empty
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (x : M) (tau : ℝ) :
    {Z : E | (Z, tau) ∈ lMinDomain S D T x} ⊆ lInjDomain S D T x tau ↔
      lCutDomain S D T x tau = ∅ := by
  constructor
  · intro hsub
    rw [Set.eq_empty_iff_forall_notMem]
    intro Z hZ
    obtain ⟨hmin, hnot⟩ := (mem_lCutDomain S T x tau Z).1 hZ
    exact hnot (hsub hmin)
  · intro hempty Z hZ
    by_contra hZnot
    have hcut : Z ∈ lCutDomain S D T x tau :=
      (mem_lCutDomain S T x tau Z).2 ⟨hZ, hZnot⟩
    rw [hempty] at hcut
    exact hcut

theorem not_lMinDomain_subset_lInjDomain_of_mem_lCutDomain
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (x : M) (tau : ℝ) {Z : E}
    (hZ : Z ∈ lCutDomain S D T x tau) :
    ¬ {Z : E | (Z, tau) ∈ lMinDomain S D T x} ⊆ lInjDomain S D T x tau := by
  intro hsub
  obtain ⟨hmin, hnot⟩ := (mem_lCutDomain S T x tau Z).1 hZ
  exact hnot (hsub hmin)

theorem mem_lMinDomain_of_mem_lInjDomain_of_rm
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (K T : ℝ) (x : M) {Z : E} {tau sigma : ℝ} (htau : 0 < tau)
    (hsigma : tau ≤ sigma) (hmin : (Z, sigma) ∈ lMinDomain S D T x)
    (hRm : ∀ t ∈ Icc (T - sigma) T, ∀ z : M,
      normSq0S (I := I) (S.metric t) z 4 (S.rm04 t z) ≤ K) :
    (Z, tau) ∈ lMinDomain S D T x :=
  lMinDomain_down_of_rm S hS K T x Z hmin htau hsigma hRm

end PseudoMetric

section Compact

variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

theorem mem_lMinDomain_of_mem_lInjDomain
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) (x : M) {Z : TangentSpace I x} {tau : ℝ} (htau : 0 < tau)
    (hZ : Z ∈ lInjDomain S D T x tau) :
    (Z, tau) ∈ lMinDomain S D T x := by
  obtain ⟨sigma, hsigma, hmin⟩ := hZ
  exact lMinDomain_down S hS T x Z hmin htau hsigma.le

end Compact

end DifferentialGeometry.RicciFlow.Perelman

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Filter _root_.Manifold Set
open DifferentialGeometry.Geometry.Curvature
open scoped ENNReal _root_.Manifold ContDiff _root_.Topology _root_.Bundle

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [PreconnectedSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

theorem upperRightDiniLE_normalized_riemannianEDistOf_of_lt_two_mul
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T tau K r : ℝ} (ht : T - tau ∈ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.metric (T - tau)))
    (hK : 0 ≤ K) (hr : 0 < r) (x y : ℝ → M)
    (hx : ContMDiffAt 𝓘(ℝ, ℝ) I 1 x tau)
    (hy : ContMDiffAt 𝓘(ℝ, ℝ) I 1 y tau)
    (hshort : (riemannianEDistOf (I := I) (S.metric (T - tau))
        (x tau) (y tau)).toReal < 2 * r)
    (hRic : ∀ z : M, ∀ w : TangentSpace I z,
      (riemannianEDistOf (I := I) (S.metric (T - tau)) (x tau) z <
          ENNReal.ofReal r ∨
        riemannianEDistOf (I := I) (S.metric (T - tau)) (y tau) z <
          ENNReal.ofReal r) →
      ricciTensor (I := I) (S.metric (T - tau)) z w w ≤
        ((Module.finrank ℝ E : ℝ) - 1) * K *
          (S.metric (T - tau)).inner z w w) :
    UpperRightDiniLE (fun u : ℝ => (Real.sqrt tau)⁻¹ *
        (riemannianEDistOf (I := I) (S.metric (T - u))
          (x u) (y u)).toReal) tau
      ((Real.sqrt tau)⁻¹ *
        (2 * ((Module.finrank ℝ E : ℝ) - 1) * K * r +
          Real.sqrt ((S.metric (T - tau)).inner (x tau)
            (mfderiv 𝓘(ℝ, ℝ) I x tau (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) I x tau (1 : ℝ))) +
          Real.sqrt ((S.metric (T - tau)).inner (y tau)
            (mfderiv 𝓘(ℝ, ℝ) I y tau (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) I y tau (1 : ℝ))))) :=
  DifferentialGeometry.Analysis.Calculus.upperRightDiniLE_const_mul
    (inv_nonneg.mpr (Real.sqrt_nonneg tau))
    (DifferentialGeometry.Analysis.Calculus.upperRightDiniLE_of_forall_lt fun ε hε =>
      eventually_slope_riemannianEDistOf_lt_of_lt_two_mul
        S hS ht hcomplete hK hr x y hx hy hshort hRic ε hε)

omit [NeZero (Module.finrank ℝ E)] in
theorem upperRightDiniLE_normalized_riemannianEDistOf_of_two_mul_le
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T tau K r : ℝ} (ht : T - tau ∈ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.metric (T - tau)))
    (hr : 0 < r) (x y : ℝ → M)
    (hx : ContMDiffAt 𝓘(ℝ, ℝ) I 1 x tau)
    (hy : ContMDiffAt 𝓘(ℝ, ℝ) I 1 y tau)
    (hlong : 2 * r ≤ (riemannianEDistOf (I := I) (S.metric (T - tau))
        (x tau) (y tau)).toReal)
    (hRic : ∀ z : M, ∀ w : TangentSpace I z,
      (riemannianEDistOf (I := I) (S.metric (T - tau)) (x tau) z <
          ENNReal.ofReal r ∨
        riemannianEDistOf (I := I) (S.metric (T - tau)) (y tau) z <
          ENNReal.ofReal r) →
      ricciTensor (I := I) (S.metric (T - tau)) z w w ≤
        ((Module.finrank ℝ E : ℝ) - 1) * K *
          (S.metric (T - tau)).inner z w w) :
    UpperRightDiniLE (fun u : ℝ => (Real.sqrt tau)⁻¹ *
        (riemannianEDistOf (I := I) (S.metric (T - u))
          (x u) (y u)).toReal) tau
      ((Real.sqrt tau)⁻¹ *
        (2 * ((Module.finrank ℝ E : ℝ) - 1) * ((2 / 3 : ℝ) * K * r + 1 / r) +
          Real.sqrt ((S.metric (T - tau)).inner (x tau)
            (mfderiv 𝓘(ℝ, ℝ) I x tau (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) I x tau (1 : ℝ))) +
          Real.sqrt ((S.metric (T - tau)).inner (y tau)
            (mfderiv 𝓘(ℝ, ℝ) I y tau (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) I y tau (1 : ℝ))))) :=
  DifferentialGeometry.Analysis.Calculus.upperRightDiniLE_const_mul
    (inv_nonneg.mpr (Real.sqrt_nonneg tau))
    (DifferentialGeometry.Analysis.Calculus.upperRightDiniLE_of_forall_lt fun ε hε =>
      eventually_slope_riemannianEDistOf_lt_of_two_mul_le
        S hS ht hcomplete hr x y hx hy hlong hRic ε hε)

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set
open scoped _root_.Topology

theorem exists_reducedCost_upperRightDiniLE (n Lm LM : ℝ) (hn : 1 ≤ n)
    (hLm : 0 ≤ Lm) :
    ∃ U : ℝ → ℝ,
      U 0 = 0 ∧ U 1 = 1 ∧ ContinuousOn U (Icc (0 : ℝ) 1) ∧
        (∀ c ∈ Ioc (0 : ℝ) 1, AbsolutelyContinuousOnInterval U c 1) ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ s in 𝓝[>] t,
          slope U t s ≤
            ((4 + 2 * (n - 1) + Real.sqrt 3) * t ^ (-(3 / 4) : ℝ) +
                4 * Real.sqrt 3 * t ^ (-(1 / 4) : ℝ) + 3 * t ^ ((1 / 4) : ℝ)) *
              Real.sqrt (Lm + 1) +
            Real.sqrt 3 * t ^ (-(3 / 4) : ℝ) * Real.sqrt (LM + 1) + ε := by
  refine ⟨fun s : ℝ => s, rfl, rfl, continuousOn_id, ?_, ?_⟩
  · intro c _hc
    exact (LipschitzWith.id.lipschitzOnWith).absolutelyContinuousOnInterval
  · intro t ht ε hε
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2.le
    have hp34 : 1 ≤ t ^ (-(3 / 4) : ℝ) := by
      rw [Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le]
      exact Real.one_le_rpow (by rwa [one_le_inv₀ ht0]) (by norm_num)
    have hp14 : 0 ≤ t ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg ht0.le _
    have hp1 : 0 ≤ t ^ ((1 / 4) : ℝ) := Real.rpow_nonneg ht0.le _
    have hsq : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hcoef : 1 ≤ 4 + 2 * (n - 1) + Real.sqrt 3 := by linarith
    have hlm : 1 ≤ Real.sqrt (Lm + 1) := by
      rw [Real.one_le_sqrt]
      linarith
    have hLMnn : 0 ≤ Real.sqrt (LM + 1) := Real.sqrt_nonneg _
    have hmain : 1 ≤ (4 + 2 * (n - 1) + Real.sqrt 3) * t ^ (-(3 / 4) : ℝ) *
        Real.sqrt (Lm + 1) := by
      have h1 : (1 : ℝ) ≤ (4 + 2 * (n - 1) + Real.sqrt 3) * t ^ (-(3 / 4) : ℝ) :=
        by simpa using mul_le_mul hcoef hp34 zero_le_one (by linarith)
      have h2 : (1 : ℝ) ≤ ((4 + 2 * (n - 1) + Real.sqrt 3) * t ^ (-(3 / 4) : ℝ)) *
          Real.sqrt (Lm + 1) :=
        by simpa using mul_le_mul h1 hlm zero_le_one (by linarith)
      linarith
    have hrest : 0 ≤ 4 * Real.sqrt 3 * t ^ (-(1 / 4) : ℝ) * Real.sqrt (Lm + 1) :=
      mul_nonneg (mul_nonneg (by linarith) hp14) (le_trans zero_le_one hlm)
    have hrest' : 0 ≤ 3 * t ^ ((1 / 4) : ℝ) * Real.sqrt (Lm + 1) :=
      mul_nonneg (mul_nonneg (by norm_num) hp1) (le_trans zero_le_one hlm)
    have htail : 0 ≤ Real.sqrt 3 * t ^ (-(3 / 4) : ℝ) * Real.sqrt (LM + 1) :=
      mul_nonneg (mul_nonneg hsq (le_trans zero_le_one hp34)) hLMnn
    have hexpand :
        ((4 + 2 * (n - 1) + Real.sqrt 3) * t ^ (-(3 / 4) : ℝ) +
            4 * Real.sqrt 3 * t ^ (-(1 / 4) : ℝ) + 3 * t ^ ((1 / 4) : ℝ)) *
            Real.sqrt (Lm + 1) =
          (4 + 2 * (n - 1) + Real.sqrt 3) * t ^ (-(3 / 4) : ℝ) * Real.sqrt (Lm + 1) +
            4 * Real.sqrt 3 * t ^ (-(1 / 4) : ℝ) * Real.sqrt (Lm + 1) +
            3 * t ^ ((1 / 4) : ℝ) * Real.sqrt (Lm + 1) := by
      ring
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hslope : slope (fun r : ℝ => r) t s = 1 := by
      rw [slope_def_field]
      exact div_self (sub_ne_zero.mpr (ne_of_gt hs))
    rw [hslope]
    rw [hexpand]
    linarith

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
