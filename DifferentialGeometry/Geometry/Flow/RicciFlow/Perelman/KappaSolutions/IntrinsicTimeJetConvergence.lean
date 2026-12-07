module

public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WithinTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniformTimeJetConvergence
public import DifferentialGeometry.Geometry.Metric.Convergence.TensorNorm
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.UniformJets
public import DifferentialGeometry.Geometry.Metric.CompactChartControl
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCrossConvergence
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessComparisonConstruction
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.Compact

public section

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open _root_.Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure

section InnerProductModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private theorem metric_time_jet_errors_uniform_on_compacts_of_inner_product_space
    {D : RealTimeInterval}
    (S : ℕ → SolutionOn (I := I) (M := M) D) (hS : ∀ n, IsSolutionOn (S n))
    (S₀ : SolutionOn (I := I) (M := M) D) (hS₀ : IsSolutionOn S₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hregular : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ K : Set M, IsCompact K → ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn K r ((S n).base.metric t) (S₀.base.metric t) R < epsilon)
    (B : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (C : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (hBzero : ∀ n s, B n 0 s = metricTensorField ((S n).base.metric s))
    (hCzero : ∀ s, C 0 s = metricTensorField (S₀.base.metric s))
    (hB : ∀ n q s, s ∈ Icc c b → ∀ x : M,
      HasDerivWithinAt (fun t => B n q t x) (B n (q + 1) s x) (Icc c b) s)
    (hC : ∀ q s, s ∈ Icc c b → ∀ x : M,
      HasDerivWithinAt (fun t => C q t x) (C (q + 1) s x) (Icc c b) s)
    {K : Set M} (hK : IsCompact K) (r q : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b, ∀ x ∈ K,
      tensor02CovDerivNormWith (I := I) r (B n q t - C q t)
        (S₀.base.metric t) (S₀.base.metric t) x ≤ ε := by
  let F : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2 :=
    fun n t => B n q t - C q t
  apply DifferentialGeometry.Geometry.Metric.uniform_on_compact_of_restricted_chart_bounds (I := I) (⊤ : TopologicalSpace.Opens M)
    hK (fun _ _ => mem_univ _)
    (fun n t x => tensor02CovDerivNormWith (I := I) r (F n t)
      (S₀.base.metric t) (S₀.base.metric t) x) (Icc c b)
  intro p Q hQ hQt
  have hU := isOpen_extChartAt_target (I := I) p
  have hUt := Geometry.Metric.Convergence.extChartAt_opens_target_subset (I := I) (⊤ : TopologicalSpace.Opens M) p
  have hBactual (n q : ℕ) (t : ℝ) (ht : t ∈ Icc c b) (x : M) :
      B n q t x = iteratedDerivWithin q (fun s => metricTensorField ((S n).base.metric s) x)
        (Icc c b) t := by
    apply (DifferentialGeometry.Analysis.iteratedDerivWithin_eq_of_hasDerivWithinAt
      (uniqueDiffOn_Icc hcb) _ (fun k s => B n k s x)
      (fun k s hs => hB n k s hs x) _ q ht).symm
    intro s _hs
    simp only [hBzero]
  have hCactual (q : ℕ) (t : ℝ) (ht : t ∈ Icc c b) (x : M) :
      C q t x = iteratedDerivWithin q (fun s => metricTensorField (S₀.base.metric s) x)
        (Icc c b) t := by
    apply (DifferentialGeometry.Analysis.iteratedDerivWithin_eq_of_hasDerivWithinAt
      (uniqueDiffOn_Icc hcb) _ (fun k s => C k s x)
      (fun k s hs => hC k s hs x) _ q ht).symm
    intro s _hs
    simp only [hCzero]
  have hcoord (slots : Fin 2 → Fin (Module.finrank ℝ E))
      (Q' : Set E) (hQ' : IsCompact Q') (hQ't : Q' ⊆ (extChartAt I p).target)
      (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b, ∀ y ∈ Q',
        ‖iteratedFDeriv ℝ m (fun z => F n t ((extChartAt I (p : M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : M) (slots j)
            ((extChartAt I (p : M)).symm z))) y‖ ≤ ε := by
    obtain ⟨N, hN⟩ := uniform_ordinary_metric_jets_of_metric_convergence_on_closed_interval
      S hS S₀ hS₀ hac hcb hcarrier hregular isCompact_Icc Subset.rfl
      (p : M) hU hUt R hconv hQ' hQ't m q slots ε hε
    refine ⟨N, fun n hn t ht y hy => ?_⟩
    have hBc := tensor_field_chart_components_contDiffOn (B n q t) (p : M) hUt slots
    have hCc := tensor_field_chart_components_contDiffOn (C q t) (p : M) hUt slots
    have hsub := iteratedFDeriv_sub_apply (i := m)
      ((hBc.contDiffAt (hU.mem_nhds (hQ't hy))).of_le (by exact_mod_cast le_top))
      ((hCc.contDiffAt (hU.mem_nhds (hQ't hy))).of_le (by exact_mod_cast le_top))
    have hh := hN n hn t ht y hy
    simp_rw [← hBactual n q t ht, ← hCactual q t ht] at hh
    rw [← hsub] at hh
    exact hh
  exact uniform_tensor02_covariant_norm_on_compact_time_of_closed_interval S₀ hS₀
    hac hcb (by rw [hcarrier]) hregular isCompact_Icc Subset.rfl
    F (p : M) hU hUt hcoord hQ hQt r

end InnerProductModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem metric_time_jet_errors_uniform_on_compacts_of_closed_interval {D : RealTimeInterval}
    (S : ℕ → SolutionOn (I := I) (M := M) D) (hS : ∀ n, IsSolutionOn (S n))
    (S₀ : SolutionOn (I := I) (M := M) D) (hS₀ : IsSolutionOn S₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hregular : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M)
    (hconv : ∀ K : Set M, IsCompact K → ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn K r ((S n).base.metric t) (S₀.base.metric t) R < epsilon)
    (B : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (C : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (hBzero : ∀ n s, B n 0 s = metricTensorField ((S n).base.metric s))
    (hCzero : ∀ s, C 0 s = metricTensorField (S₀.base.metric s))
    (hB : ∀ n q s, s ∈ Icc c b → ∀ x : M,
      HasDerivWithinAt (fun t => B n q t x) (B n (q + 1) s x) (Icc c b) s)
    (hC : ∀ q s, s ∈ Icc c b → ∀ x : M,
      HasDerivWithinAt (fun t => C q t x) (C (q + 1) s x) (Icc c b) s)
    {K : Set M} (hK : IsCompact K) (r q : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b, ∀ x ∈ K,
      tensor02CovDerivNormWith (I := I) r (B n q t - C q t)
        (S₀.base.metric t) (S₀.base.metric t) x ≤ ε := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm
  let J := I.transContinuousLinearEquiv e
  let Φ := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e
  let U : ℕ → SolutionOn (I := J) (M := M) D := fun n => (S n).pullback Φ.symm
  let U₀ : SolutionOn (I := J) (M := M) D := S₀.pullback Φ.symm
  have hU : ∀ n, IsSolutionOn (U n) := fun n => (hS n).pullback (S n) Φ.symm
  have hU₀ : IsSolutionOn U₀ := hS₀.pullback S₀ Φ.symm
  let R' : SmoothRiemannianMetric J M := Diffeomorph.pullbackMetricCross R Φ.symm
  have hconv' : ∀ L : Set M, IsCompact L → ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn L r ((U n).base.metric t) (U₀.base.metric t) R' < epsilon := by
    intro L hL r epsilon hepsilon
    obtain ⟨N, hN⟩ := hconv (Φ.symm '' L) (hL.image Φ.symm.continuous) r epsilon hepsilon
    refine ⟨N, fun n hn t ht => ?_⟩
    change metricDerivNormSupOn L r
      (Diffeomorph.pullbackMetricCross ((S n).base.metric t) Φ.symm)
      (Diffeomorph.pullbackMetricCross (S₀.base.metric t) Φ.symm)
      (Diffeomorph.pullbackMetricCross R Φ.symm) < epsilon
    rw [Geometry.Metric.Convergence.metricDerivNormSupOn_pullbackCross_image]
    exact hN n hn t ht
  let B' : ℕ → ℕ → ℝ → Tensor0SField (I := J) (M := M) (n := ∞) 2 :=
    fun n q t => Geometry.Metric.Convergence.pullbackTensor02FieldCross Φ.symm (B n q t)
  let C' : ℕ → ℝ → Tensor0SField (I := J) (M := M) (n := ∞) 2 :=
    fun q t => Geometry.Metric.Convergence.pullbackTensor02FieldCross Φ.symm (C q t)
  have hB'zero (n : ℕ) (s : ℝ) : B' n 0 s = metricTensorField ((U n).base.metric s) := by
    ext x v
    change Geometry.Metric.Convergence.pullbackTensor02FieldCross Φ.symm (B n 0 s) x v = _
    rw [hBzero, Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply, metricTensorField_apply]
    exact (Diffeomorph.pullbackMetricCross_inner ((S n).base.metric s) Φ.symm x (v 0) (v 1)).symm
  have hC'zero (s : ℝ) : C' 0 s = metricTensorField (U₀.base.metric s) := by
    ext x v
    change Geometry.Metric.Convergence.pullbackTensor02FieldCross Φ.symm (C 0 s) x v = _
    rw [hCzero, Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply, metricTensorField_apply]
    exact (Diffeomorph.pullbackMetricCross_inner (S₀.base.metric s) Φ.symm x (v 0) (v 1)).symm
  have hB' (n q : ℕ) (s : ℝ) (hs : s ∈ Icc c b) (x : M) :
      HasDerivWithinAt (fun t => B' n q t x) (B' n (q + 1) s x) (Icc c b) s :=
    Geometry.Metric.Convergence.hasDerivWithinAt_pullbackTensor02FieldCross Φ.symm (B n q) (B n (q + 1) s) x
      (hB n q s hs (Φ.symm x))
  have hC' (q : ℕ) (s : ℝ) (hs : s ∈ Icc c b) (x : M) :
      HasDerivWithinAt (fun t => C' q t x) (C' (q + 1) s x) (Icc c b) s :=
    Geometry.Metric.Convergence.hasDerivWithinAt_pullbackTensor02FieldCross Φ.symm (C q) (C (q + 1) s) x
      (hC q s hs (Φ.symm x))
  intro epsilon hepsilon
  obtain ⟨N, hN⟩ := metric_time_jet_errors_uniform_on_compacts_of_inner_product_space
    U hU U₀ hU₀ hac hcb hcarrier hregular R' hconv' B' C' hB'zero hC'zero hB' hC'
    (hK.image Φ.continuous) r q epsilon hepsilon
  refine ⟨N, fun n hn t ht x hx => ?_⟩
  have hnorm := Geometry.Metric.Convergence.tensor02CovDerivNormWith_pullbackCross
    (S₀.base.metric t) (S₀.base.metric t) Φ.symm (B' n q t - C' q t) (B n q t - C q t)
    (fun y v => by
      change Geometry.Metric.Convergence.pullbackTensor02FieldCross Φ.symm (B n q t) y v -
        Geometry.Metric.Convergence.pullbackTensor02FieldCross Φ.symm (C q t) y v = _
      rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply, Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply]
      rfl) r (Φ x)
  have hbound := hN n hn t ht (Φ x) (mem_image_of_mem _ hx)
  change tensor02CovDerivNormWith r (B' n q t - C' q t)
    (Diffeomorph.pullbackMetricCross (S₀.base.metric t) Φ.symm)
    (Diffeomorph.pullbackMetricCross (S₀.base.metric t) Φ.symm) (Φ x) ≤ epsilon at hbound
  rw [hnorm, Φ.symm_apply_apply] at hbound
  exact hbound

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section x_descaf_design_111_03

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
private theorem _root_.DifferentialGeometry.Geometry.Metric.Comparison.exists_identity_metricComparisonOn_of_timeJets
    (h g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M) (U : Set M) {c b : ℝ} (hcb : c < b)
    (order : ℕ) (eps : ℝ) (A B : ℕ → ℝ → Tensor0SField (I := Topology.Manifold.ThreeSpaceModel) (M := M) (n := ∞) 2)
    (hA₀ : ∀ s, A 0 s = metricTensorField (g s))
    (hB₀ : ∀ s, B 0 s = metricTensorField (h s))
    (hA : ∀ q s, s ∈ Icc c b → ∀ y,
      HasDerivWithinAt (fun r => A q r y) (A (q + 1) s y) (Icc c b) s)
    (hB : ∀ q s, s ∈ Icc c b → ∀ y,
      HasDerivWithinAt (fun r => B q r y) (B (q + 1) s y) (Icc c b) s)
    (hbound : ∀ i j, i + 2 * j ≤ order → ∀ s ∈ Icc c b, ∀ y ∈ U,
      tensor02CovDerivNormWith i (A j s - B j s) (h s) (h s) y ≤ eps) :
    ∃ cmp : Geometry.Metric.Comparison.MetricComparisonOn h g (PartialDiffeomorph.refl (I := Topology.Manifold.ThreeSpaceModel) M : M → M) U
        (Icc c b) order eps,
      ∀ j s, s ∈ Icc c b → ∀ y (v : Fin 2 → TangentSpace Topology.Manifold.ThreeSpaceModel y),
        HasDerivWithinAt (fun r => cmp.jet j r y v) (cmp.jet (j + 1) s y v) (Icc c b) s := by
  refine ⟨Geometry.Metric.Comparison.metricComparisonOnOfGenuineTimeTowers h g _ U (Icc c b) (uniqueDiffOn_Icc hcb)
    order eps A B ?_ ?_ (fun q s hs y _ => hA q s hs y) (fun q s hs y _ => hB q s hs y)
    hbound, ?_⟩
  · intro s y _ v
    rw [hA₀, metricTensorField_apply]
    change _ = (g s).inner y (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (id : M → M) y (v 0))
      (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (id : M → M) y (v 1))
    rw [mfderiv_id]
    rfl
  · intro s y v
    rw [hB₀, metricTensorField_apply]
  · intro j s hs y v
    exact ((tensor0SEvalCLM (I := Topology.Manifold.ThreeSpaceModel) (M := M) (x := y) v).hasFDerivAt.comp_hasDerivWithinAt
      s (hA j s hs y)).sub
      ((tensor0SEvalCLM (I := Topology.Manifold.ThreeSpaceModel) (M := M) (x := y) v).hasFDerivAt.comp_hasDerivWithinAt
        s (hB j s hs y))

theorem exists_metricComparisonOn_of_uniform_metricDerivNorm_lt
    {D : RealTimeInterval} (S₀ : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D) (hS₀ : IsSolutionOn S₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b) (hcarrier : D.carrier = Icc a b)
    (hregular : Ioo a b ⊆ D.regular) (R : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M) {K : Set M}
    (hK : IsCompact K) (order : ℕ) {eps : ℝ} (heps : 0 < eps) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ p : ℕ, ∀ S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D, IsSolutionOn S →
      (∀ t ∈ Icc c b, ∀ q ≤ p, ∀ x : M,
        metricDerivNorm q (S.base.metric t) (S₀.base.metric t) R x < δ) →
      ∃ cmp : Geometry.Metric.Comparison.MetricComparisonOn S₀.base.metric S.base.metric
          (PartialDiffeomorph.refl (I := Topology.Manifold.ThreeSpaceModel) M : M → M) K (Icc c b) order eps,
        ∀ j s, s ∈ Icc c b → ∀ y (v : Fin 2 → TangentSpace Topology.Manifold.ThreeSpaceModel y),
          HasDerivWithinAt (fun r => cmp.jet j r y v) (cmp.jet (j + 1) s y v) (Icc c b) s := by
  classical
  obtain ⟨C, hCzero, hC⟩ :=
    Perelman.KappaSolutions.exists_ordinary_metric_time_jets_on_closed_interval S₀ hS₀ hac hcb
      hcarrier hregular
  by_contra hcon
  have key : ∀ n : ℕ, ∃ S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D, IsSolutionOn S ∧
      (∀ t ∈ Icc c b, ∀ q ≤ n, ∀ x : M,
        metricDerivNorm q (S.base.metric t) (S₀.base.metric t) R x < 1 / ((n : ℝ) + 1)) ∧
      ¬ ∃ cmp : Geometry.Metric.Comparison.MetricComparisonOn S₀.base.metric S.base.metric
          (PartialDiffeomorph.refl (I := Topology.Manifold.ThreeSpaceModel) M : M → M) K (Icc c b) order eps,
        ∀ j s, s ∈ Icc c b → ∀ y (v : Fin 2 → TangentSpace Topology.Manifold.ThreeSpaceModel y),
          HasDerivWithinAt (fun r => cmp.jet j r y v) (cmp.jet (j + 1) s y v) (Icc c b) s := by
    intro n
    by_contra hn
    exact hcon ⟨1 / ((n : ℝ) + 1), by positivity, n, fun S hS hclose => by
      by_contra hS'
      exact hn ⟨S, hS, hclose, hS'⟩⟩
  choose S hS hclose hfail using key
  choose B hBzero hB using fun n =>
    Perelman.KappaSolutions.exists_ordinary_metric_time_jets_on_closed_interval (S n) (hS n)
      hac hcb hcarrier hregular
  have hconv : ∀ L : Set M, IsCompact L → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn L r ((S n).base.metric t) (S₀.base.metric t) R < ε := by
    intro L _ r ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    refine ⟨max r N₀, fun n hn t ht => ?_⟩
    have hle : metricDerivNormSupOn L r ((S n).base.metric t) (S₀.base.metric t) R ≤
        1 / ((n : ℝ) + 1) :=
      metricDerivNormSupOn_le_of_forall L r _ _ R _ (by positivity) fun q hq x _ =>
        (hclose n t ht q (hq.trans ((le_max_left r N₀).trans hn)) x).le
    have hn₀ : (N₀ : ℝ) ≤ n := by exact_mod_cast (le_max_right r N₀).trans hn
    have hmono : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) := by
      gcongr
    linarith
  have hbound (i j : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b, ∀ x ∈ K,
      tensor02CovDerivNormWith i (B n j t - C j t) (S₀.base.metric t) (S₀.base.metric t) x ≤
        eps :=
    Perelman.KappaSolutions.metric_time_jet_errors_uniform_on_compacts_of_closed_interval
      S hS S₀ hS₀ hac hcb hcarrier hregular R hconv B C hBzero hCzero
      (fun n q t ht x => (hB n q t ht x).2) (fun q t ht x => (hC q t ht x).2) hK i j eps heps
  choose N hN using hbound
  let n := (Finset.range (order + 1)).sup fun i => (Finset.range (order + 1)).sup (N i)
  refine hfail n (_root_.DifferentialGeometry.Geometry.Metric.Comparison.exists_identity_metricComparisonOn_of_timeJets S₀.base.metric
    (S n).base.metric K hcb order eps (B n) C (hBzero n) hCzero
    (fun q s hs y => (hB n q s hs y).2) (fun q s hs y => (hC q s hs y).2) ?_)
  intro i j hij s hs y hy
  apply hN i j n ?_ s hs y hy
  exact le_trans
    (Finset.le_sup (f := N i) (Finset.mem_range.mpr (by omega)))
    (Finset.le_sup (f := fun i => (Finset.range (order + 1)).sup (N i))
      (Finset.mem_range.mpr (by omega)))

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end x_descaf_design_111_03
