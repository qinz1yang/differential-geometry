module

public import DifferentialGeometry.Analysis.Calculus.Derivative.MaximumPrincipleLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedIntervalDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.MetricTrace
public import DifferentialGeometry.Analysis.Calculus.TerminalSlope
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessTimeRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.ClosedWindow
public import DifferentialGeometry.Geometry.Operator.Laplacian.MetricTraceComparison
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

private theorem hasDerivWithinAt_ricci_component_of_metric_jet
    {u r e0 e1 : ℝ → ℝ} {a b A B e2 : ℝ} (hab : a < b)
    (hu : ∀ s ∈ Icc a b, HasDerivWithinAt u (-2 * r s) (Icc a b) s)
    (hzero : ∀ s ∈ Icc a b, e0 s = u s - (A + s * B))
    (hfirst : ∀ s ∈ Icc a b, e1 s = derivWithin e0 (Icc a b) s)
    (hsecond : HasDerivWithinAt e1 e2 (Icc a b) b) :
    HasDerivWithinAt r (-(1 / 2 : ℝ) * e2) (Icc a b) b := by
  have heq (s : ℝ) (hs : s ∈ Icc a b) :
      r s = -(1 / 2 : ℝ) * (e1 s + B) := by
    have href : HasDerivWithinAt (fun z : ℝ => A + z * B) B (Icc a b) s := by
      have hh : HasDerivAt (fun z : ℝ => z * B) B s := by
        simpa only [one_mul, id_eq] using (hasDerivAt_id s).mul_const B
      exact (hh.const_add A).hasDerivWithinAt
    have hd := ((hu s hs).sub href).congr (fun z hz => hzero z hz) (hzero s hs)
    rw [hfirst s hs, hd.derivWithin ((uniqueDiffOn_Icc hab) s hs)]
    ring
  exact ((hsecond.add_const B).const_mul (-(1 / 2 : ℝ))).congr
    (fun s hs => heq s hs) (heq b ⟨hab.le,le_rfl⟩)

private def cylinderDomain (eps : ℝ) : TopologicalSpace.Opens Neck.Cylinder :=
  ⟨univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, isOpen_univ.prod isOpen_Ioo⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Neck

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {eps t : ℝ} {x : M}

private def StrongNeck.domainMap (nk : StrongNeck S D eps x t) : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.cylinderDomain eps → M :=
  fun z => nk.map z.val

omit [T2Space M] [SigmaCompactSpace M] in
private theorem StrongNeck.domainMap_isLocalDiffeomorph (nk : StrongNeck S D eps x t) :
    IsLocalDiffeomorph CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ nk.domainMap := by
  intro z
  exact (DifferentialGeometry.isLocalDiffeomorph_subtype_val (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.cylinderDomain eps) z).comp
    DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M (nk.map.isLocalDiffeomorphAt CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (nk.domain z.property))

omit [T2Space M] [SigmaCompactSpace M] in
private theorem StrongNeck.domainMap_mfderiv (nk : StrongNeck S D eps x t)
    (z : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.cylinderDomain eps) (v : TangentSpace CylinderModel z) :
    mfderiv CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.domainMap z v = mfderiv CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map z.val v := by
  change mfderiv CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (nk.map ∘ (Subtype.val : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.cylinderDomain eps → Cylinder)) z v = _
  have hd := (nk.map.contMDiffOn_toFun.contMDiffAt
    (nk.map.open_source.mem_nhds (nk.domain z.property))).mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  rw [mfderiv_comp z hd
    (DifferentialGeometry.hasMFDerivAt_subtype_val (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.cylinderDomain eps) z).mdifferentiableAt]
  simp only [ContinuousLinearMap.comp_apply, DifferentialGeometry.mfderiv_subtype_val_apply]

private theorem StrongNeck.scalar_derivWithin_normalized_ge
    (hS : IsSolutionOn S D) (nk : StrongNeck S D eps x t)
    (hreg : ∀ s ∈ Ioo (-1 : ℝ) 0, parabolicTime t (S.scalar t x) s ∈ D.regular) :
    ∃ P : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := CylinderModel) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.cylinderDomain eps),
      (∀ r (z : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.cylinderDomain eps), P.scalar r z =
        (S.scalar t x)⁻¹ * S.scalar (t + r / S.scalar t x) (nk.map z.val)) ∧
      ∀ (z : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.cylinderDomain eps),
        2 * P.scalar 0 z ^ 2 ≤ 3 *
          (derivWithin (fun r => P.scalar r z) (Iic 0) 0 + 2 * eps) := by
  let Q := S.scalar t x
  have hQ : 0 < Q := nk.Q_pos
  let T := parabolicSolution S t Q hQ
  have hcarrier : Icc (t - 1 / Q) t ⊆ D.carrier := by
    simpa only [one_div] using nk.time_domain
  have hregular : Ioo (t - 1 / Q) t ⊆ D.regular := by
    intro r hr
    have hs : Q * (r - t) ∈ Ioo (-1 : ℝ) 0 := by
      have hlo := (div_lt_iff₀ hQ).mp (show (-1 : ℝ) / Q < r - t by rw [neg_div]; linarith [hr.1])
      constructor <;> nlinarith [hr.2]
    have hh := hreg (Q * (r - t)) hs
    have heq : parabolicTime t Q (Q * (r - t)) = r := by
      unfold parabolicTime
      field_simp
      ring
    rwa [heq] at hh
  have hT : IsSolutionOn T _ := isSolutionOn_parabolicClosedWindow S hS hQ (by norm_num)
    hcarrier hregular
  generalize hPdef : T.localPullback nk.domainMap nk.domainMap_isLocalDiffeomorph = P
  have hP : IsSolutionOn P (Analysis.TimeInterval.RealTimeInterval.closed (-1) 0 (by norm_num)) := by
    rw [← hPdef]
    exact hT.localPullback nk.domainMap nk.domainMap_isLocalDiffeomorph
  have hscalar (r : ℝ) (z : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.cylinderDomain eps) : P.scalar r z =
      Q⁻¹ * S.scalar (t + r / Q) (nk.map z.val) := by
    rw [← hPdef, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.localPullback_scalar]
    change metricScalarAt (scaleMetric Q hQ (S.metric (t + r / Q))) (nk.map z.val) = _
    rw [metricScalarAt_scaleMetric]
    rfl
  refine ⟨P, hscalar, ?_⟩
  intro z
  have hinner (r : ℝ) (v : Fin 2 → TangentSpace CylinderModel z) :
      (P.metric r).inner z (v 0) (v 1) = nk.comparison.pullback r z.val v := by
    rw [nk.comparison.pullback_eq r z.val z.property v]
    rw [← hPdef]
    change (localPullMetric (T.metric r) nk.domainMap
      nk.domainMap_isLocalDiffeomorph).inner z (v 0) (v 1) = _
    rw [localPullMetric_inner, nk.domainMap_mfderiv, nk.domainMap_mfderiv]
    rfl
  have hmetric (r : ℝ) (hr : r ∈ Icc (-1 : ℝ) 0) (v w : TangentSpace CylinderModel z) :
      HasDerivWithinAt (fun s => (P.metric s).inner z v w)
        (-2 * P.ricciAt r z (vec2 v w)) (Icc (-1) 0) r :=
    metric_inner_hasDerivWithinAt_on_closed_interval P hP (by norm_num)
      Subset.rfl Subset.rfl hr z v w
  let B0 : Tensor0SSpace (I := CylinderModel) 2 z := nk.comparison.jet 2 0 z.val
  generalize hBdef : B0 = B
  have hRic (v : Fin 2 → TangentSpace CylinderModel z) :
      HasDerivWithinAt (fun r => P.ricciAt r z v) (- (1 / 2 : ℝ) * B v)
        (Icc (-1 : ℝ) 0) 0 := by
    let A := inner ℝ
      (show ThreeSpace from mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun w : Sphere 2 => (w : ThreeSpace)) z.val.1 (v 0).1)
      (show ThreeSpace from mfderiv SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun w : Sphere 2 => (w : ThreeSpace)) z.val.1 (v 1).1)
    have hvec : vec2 (v 0) (v 1) = v := by funext k; fin_cases k <;> rfl
    apply DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hasDerivWithinAt_ricci_component_of_metric_jet (A := 2 * A + (v 0).2 * (v 1).2)
      (B := -2 * A) (e0 := fun r => nk.comparison.jet 0 r z.val v)
      (e1 := fun r => nk.comparison.jet 1 r z.val v) (by norm_num)
    · intro r hr
      simpa only [hvec] using hmetric r hr (v 0) (v 1)
    · intro r hr
      erw [nk.comparison.jet_zero r z.val v, ← hinner r v, nk.cylinder.inner_eq r hr.2]
      dsimp only [A]
      ring
    · intro r hr
      exact nk.comparison.jet_succ 0 r hr z.val z.property v
    · rw [← hBdef]
      exact nk.hasDerivWithinAt_comparison_jet hS hreg 1 (by norm_num) z.val z.property v
  have htrace : |metricTracePair0SAt (x := z) (P.metric 0) B| ≤ 4 * eps := by
    generalize hCdef : ((nk.cylinder.metric 0).restrictOpen (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.cylinderDomain eps)) = C
    have hcmp := nk.comparison.equivalence 0 (by norm_num) z.val z.property
    have hlo (v : TangentSpace CylinderModel z) :
        (1 - eps) * C.inner z v v ≤
          (P.metric 0).inner z v v := by
      rw [← hCdef, SmoothRiemannianMetric.restrictOpen_inner, hinner 0 (fun _ => v)]
      exact (hcmp v).1
    have hb : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S C z 2 B) ≤ eps := by
      rw [← hCdef]
      erw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_restrictOpen_apply (I := CylinderModel) (nk.cylinder.metric 0)
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.cylinderDomain eps) 2 z B, ← hBdef]
      exact nk.comparison.close 0 2 (by
        have hh : (4 : ℝ) ≤ eps⁻¹ := by
          rw [inv_eq_one_div]
          apply (le_div_iff₀ nk.eps_pos).mpr
          linarith [nk.eps_small]
        exact_mod_cast hh.trans (Nat.le_ceil eps⁻¹)) 0 (by norm_num) z.val z.property
    have hden : 0 < 1 - eps := by linarith [nk.eps_small]
    have hn := abs_metricTracePair0SAt_le_of_metric_lower_bound (P.metric 0)
      C z hden hlo B
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
      simp [Module.finrank_prod]
    rw [hdim, Nat.cast_ofNat] at hn
    have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 3 / (1 - eps))
    have hsmall : 3 / (1 - eps) * eps ≤ 4 * eps := by
      have heps : 0 ≤ eps := nk.eps_pos.le
      have hratio : 3 / (1 - eps) ≤ (4 : ℝ) := by
        apply (div_le_iff₀ hden).mpr
        linarith [nk.eps_small]
      exact mul_le_mul_of_nonneg_right hratio heps
    exact hn.trans (hmul.trans hsmall)
  have hh := scalar_derivWithin_Iic_ge_of_ricci_deriv P (by norm_num : (-1 : ℝ) < 0) B
    (hmetric 0 (by norm_num)) hRic htrace
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  simpa only [hdim, Nat.cast_ofNat, show (4 : ℝ) * eps / 2 = 2 * eps by ring] using hh

theorem StrongNeck.scalar_sq_mul_third_lt_derivWithin
    (hS : IsSolutionOn S D) (nk : StrongNeck S D eps x t)
    (hreg : ∀ s ∈ Ioo (-1 : ℝ) 0, parabolicTime t (S.scalar t x) s ∈ D.regular) :
    (1 / 3 : ℝ) * S.scalar t x ^ 2 <
      derivWithin (fun r => S.scalar r x) (Iic t) t := by
  obtain ⟨P, hscalar, hbound⟩ := nk.scalar_derivWithin_normalized_ge hS hreg
  have hz : (nk.center, (0 : ℝ)) ∈ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.cylinderDomain eps := by
    refine ⟨mem_univ _, ?_⟩
    constructor <;> linarith [inv_pos.mpr nk.eps_pos]
  let z : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.cylinderDomain eps := ⟨(nk.center,0), hz⟩
  have hzero : P.scalar 0 z = 1 := by
    rw [hscalar, zero_div, add_zero]
    change (S.scalar t x)⁻¹ * S.scalar t (nk.map (nk.center,0)) = 1
    rw [nk.center_eq]
    exact inv_mul_cancel₀ nk.Q_pos.ne'
  have hnear : Icc (t - (S.scalar t x)⁻¹) t ∈ 𝓝[≤] t :=
    Icc_mem_nhdsLE (sub_lt_self t (inv_pos.mpr nk.Q_pos))
  have hdiff : DifferentiableWithinAt ℝ (fun r => S.scalar r x) (Iic t) t :=
    (hS.scalarTime (show t ∈ Icc (t - (S.scalar t x)⁻¹) t from
      ⟨sub_le_self t (inv_nonneg.mpr nk.Q_pos.le),le_rfl⟩) nk.time_domain x).mono_of_mem_nhdsWithin hnear
  have hfn : (fun r => P.scalar r z) =
      (fun r => (S.scalar t x)⁻¹ * S.scalar (t + r / S.scalar t x) x) := by
    funext r
    rw [hscalar]
    change (S.scalar t x)⁻¹ * S.scalar (t + r / S.scalar t x) (nk.map (nk.center,0)) = _
    rw [nk.center_eq]
  have hd := DifferentialGeometry.Analysis.Calculus.derivWithin_parabolic_scalar_Iic
    (fun r => S.scalar r x) t (S.scalar t x) nk.Q_pos hdiff
  have hh := hbound z
  rw [hzero, hfn, hd] at hh
  have hnorm : (1 / 3 : ℝ) < (S.scalar t x)⁻¹ ^ 2 *
      derivWithin (fun r => S.scalar r x) (Iic t) t := by
    nlinarith [nk.eps_small]
  have hmul := mul_lt_mul_of_pos_left hnorm (sq_pos_of_pos nk.Q_pos)
  have hcancel : (S.scalar t x) ^ 2 * ((S.scalar t x)⁻¹ ^ 2 *
      derivWithin (fun r => S.scalar r x) (Iic t) t) =
      derivWithin (fun r => S.scalar r x) (Iic t) t := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ nk.Q_pos.ne', one_pow, one_mul]
  rw [hcancel] at hmul
  nlinarith

theorem StrongNeck.scalar_derivWithin_pos
    (hS : IsSolutionOn S D) (nk : StrongNeck S D eps x t)
    (hreg : ∀ s ∈ Ioo (-1 : ℝ) 0, parabolicTime t (S.scalar t x) s ∈ D.regular) :
    0 < derivWithin (fun r => S.scalar r x) (Iic t) t :=
  (mul_pos (by norm_num : (0 : ℝ) < 1 / 3) (sq_pos_of_pos nk.Q_pos)).trans
    (nk.scalar_sq_mul_third_lt_derivWithin hS hreg)

theorem scalar_le_max_terminal_of_strongNeck_above
    (hS : IsSolutionOn S D) {a b q : ℝ} (x : M)
    (hslab : Icc a b ⊆ D.carrier)
    (hneck : ∀ t ∈ Ioo a b, q < S.scalar t x → ∃ eps : ℝ, Nonempty (StrongNeck S D eps x t))
    (hregular : ∀ t ∈ Ioo a b, q < S.scalar t x → ∀ s ∈ Ioo (-1 : ℝ) 0,
      parabolicTime t (S.scalar t x) s ∈ D.regular)
    {t : ℝ} (ht : t ∈ Icc a b) : S.scalar t x ≤ max q (S.scalar b x) := by
  apply DifferentialGeometry.Analysis.le_max_endpoint_of_deriv_nonneg_above
    (fun s hs => (hS.scalarTime hs hslab x).continuousWithinAt) ?_ ht
  intro s hs hhigh
  obtain ⟨eps, ⟨nk⟩⟩ := hneck s hs hhigh
  have hd := (hS.scalarTime hs (Ioo_subset_Icc_self.trans hslab) x).differentiableAt
    (Ioo_mem_nhds hs.1 hs.2)
  refine ⟨hd, ?_⟩
  have hleft := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic s)
  rw [← hleft]
  exact (nk.scalar_derivWithin_pos hS (hregular s hs hhigh)).le

theorem scalar_le_terminal_of_strongNeck_above
    (hS : IsSolutionOn S D) {a b q : ℝ} (x : M)
    (hslab : Icc a b ⊆ D.carrier)
    (hneck : ∀ t ∈ Ioo a b, q < S.scalar t x → ∃ eps : ℝ, Nonempty (StrongNeck S D eps x t))
    (hregular : ∀ t ∈ Ioo a b, q < S.scalar t x → ∀ s ∈ Ioo (-1 : ℝ) 0,
      parabolicTime t (S.scalar t x) s ∈ D.regular)
    (hterminal : q ≤ S.scalar b x) {t : ℝ} (ht : t ∈ Icc a b) :
    S.scalar t x ≤ S.scalar b x := by
  have h := DifferentialGeometry.Analysis.le_max_endpoint_of_deriv_nonneg_above
    (q := q) (fun s hs => (hS.scalarTime hs hslab x).continuousWithinAt) ?_ ht
  · rwa [max_eq_right hterminal] at h
  · intro s hs hhigh
    obtain ⟨eps, ⟨nk⟩⟩ := hneck s hs hhigh
    have hd := (hS.scalarTime hs (Ioo_subset_Icc_self.trans hslab) x).differentiableAt
      (Ioo_mem_nhds hs.1 hs.2)
    refine ⟨hd, ?_⟩
    have hleft := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic s)
    rw [← hleft]
    exact (nk.scalar_derivWithin_pos hS (hregular s hs hhigh)).le

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
