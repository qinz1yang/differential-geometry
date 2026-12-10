module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.HarmonicGradient
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Isometry
public import DifferentialGeometry.Geometry.Metric.CylinderAxial
public import DifferentialGeometry.Geometry.Operator.Laplacian.Isometry
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

public section

noncomputable section

open Bundle Set
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem laplacian_height_eq_zero_of_initial_cylinder
    {D : Analysis.TimeInterval.RealTimeInterval} (S : SolutionBasic.SolutionFamily (I := I.prod 𝓘(ℝ)) (M := M × ℝ))
    (hS : IsSolutionOn S D) {a₀ a b : ℝ} (hbuffer : a₀ < a) (hab : a < b)
    (hslab : Icc a₀ b ⊆ D.carrier) (hreg : Ioc a₀ b ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (S.metric a₀))
    (hcurv : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a₀ b, ∀ x,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ K)
    (hRic : ∀ x (v : TangentSpace (I.prod 𝓘(ℝ)) x),
      0 ≤ ricciTensor (S.metric a) x v v)
    (g : SmoothRiemannianMetric I M) (hinitial : S.metric a = cylinderMetric g) :
    ∀ t ∈ Icc a b, ∀ x,
      laplacian (leviCivitaConnection (S.metric t)) (S.metric t) Prod.snd x = 0 := by
  let _ : NeZero (Module.finrank ℝ (E × ℝ)) := ⟨by
    rw [Module.finrank_prod, Module.finrank_self]; omega⟩
  intro t ht x
  let Phi := cylinderAxialDiffeomorph (I := I) (M := M) (2 * x.2) (-1) (by norm_num)
  have hinit : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric a) Phi = S.metric a := by
    rw [hinitial, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
    exact pullback_cylinderMetric_cylinderAxialDiffeomorph g _ _ _
  have hpull := ricci_flow_pullback_eq_on_slab_of_initial_isometry S hS hbuffer hab
    hslab hreg hcomplete hcurv
    (fun y v => by simpa only [zero_mul] using hRic y v)
    Phi hinit t ht
  apply laplacian_eq_zero_of_isometry_antisymmetry (S.metric t) Phi hpull
    contMDiff_snd (c := 2 * x.2)
  · funext y
    simp only [Function.comp_apply, Phi, cylinderAxialDiffeomorph_apply, neg_mul, one_mul]
    rfl
  · apply Prod.ext
    · rfl
    · change 2 * x.2 + (-1) * x.2 = x.2
      ring

theorem normGradSqFun_height_eq_one_of_initial_cylinder
    {D : Analysis.TimeInterval.RealTimeInterval} (S : SolutionBasic.SolutionFamily (I := I.prod 𝓘(ℝ)) (M := M × ℝ))
    (hS : IsSolutionOn S D) {a₀ a b : ℝ} (hbuffer : a₀ < a) (hab : a < b)
    (hslab : Icc a₀ b ⊆ D.carrier) (hreg : Ioc a₀ b ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (S.metric a₀))
    (hcurv : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a₀ b, ∀ x,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ K)
    (hRic : ∀ t ∈ Icc a b, ∀ x (v : TangentSpace (I.prod 𝓘(ℝ)) x),
      0 ≤ ricciTensor (S.metric t) x v v)
    (g : SmoothRiemannianMetric I M) (hinitial : S.metric a = cylinderMetric g) :
    ∀ t ∈ Icc a b, ∀ x, normGradSqFun (S.metric t) Prod.snd x = 1 := by
  let _ : NeZero (Module.finrank ℝ (E × ℝ)) := ⟨by
    rw [Module.finrank_prod, Module.finrank_self]; omega⟩
  let _ : CompleteSpace (E × ℝ) := FiniteDimensional.completeSpace ℝ (E × ℝ)
  have hharmonic := laplacian_height_eq_zero_of_initial_cylinder S hS hbuffer hab hslab hreg hcomplete hcurv
    (hRic a ⟨le_rfl, hab.le⟩) g hinitial
  obtain ⟨K, hK, hcurv⟩ := hcurv
  have hsub : Icc a b ⊆ Icc a₀ b := fun t ht => ⟨hbuffer.le.trans ht.1, ht.2⟩
  have hcompleteA : RiemannianMetricComplete (S.metric a) :=
    complete_of_ricBound S hS hslab hreg
      (K := (Module.finrank ℝ (E × ℝ) : ℝ) ^ 2 * Real.sqrt K)
      (fun t ht x v => Family.ricci_quadratic_form_bound_of_solution_curvature_bound S x v (hcurv t ht x))
      hcomplete ⟨hbuffer.le, hab.le⟩
  apply normGradSqFun_eq_on_slab_of_harmonic_of_ricci_nonnegative S hS hab.le
    (fun t ht => hreg ⟨hbuffer.trans_le ht.1, ht.2⟩) hcompleteA
    ⟨K, hK, fun t ht => hcurv t (hsub ht)⟩
    (fun t ht x v => by simpa only [zero_mul] using hRic t ht x v)
    contMDiff_snd hharmonic
  intro x
  rw [hinitial, normGradSqFun_def, gradFun_height_eq_cylinderAxis, cylinderMetric_axis_unit]

theorem covariantDerivative_gradFun_height_eq_zero_of_initial_cylinder
    {D : Analysis.TimeInterval.RealTimeInterval} (S : SolutionBasic.SolutionFamily (I := I.prod 𝓘(ℝ)) (M := M × ℝ))
    (hS : IsSolutionOn S D) {a₀ a b : ℝ} (hbuffer : a₀ < a) (hab : a < b)
    (hslab : Icc a₀ b ⊆ D.carrier) (hreg : Ioc a₀ b ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (S.metric a₀))
    (hcurv : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a₀ b, ∀ x,
      normSq0S (S.metric t) x 4 (S.rm04 t x) ≤ K)
    (hRic : ∀ t ∈ Icc a b, ∀ x (v : TangentSpace (I.prod 𝓘(ℝ)) x),
      0 ≤ ricciTensor (S.metric t) x v v)
    (g : SmoothRiemannianMetric I M) (hinitial : S.metric a = cylinderMetric g) :
    ∀ t ∈ Icc a b, ∀ x,
      (leviCivitaConnection (S.metric t)).toFun
        (fun y => gradFun (S.metric t) Prod.snd y) x = 0 := by
  have hharmonic := laplacian_height_eq_zero_of_initial_cylinder S hS hbuffer hab hslab hreg
    hcomplete hcurv (hRic a ⟨le_rfl, hab.le⟩) g hinitial
  have hnorm := normGradSqFun_height_eq_one_of_initial_cylinder S hS hbuffer hab hslab hreg
    hcomplete hcurv hRic g hinitial
  intro t ht x
  apply covariantDerivative_gradFun_eq_zero_of_harmonic_of_locally_constant_norm
    (S.metric t) contMDiff_snd x (Filter.Eventually.of_forall (hnorm t ht))
  · apply Filter.Eventually.of_forall
    intro y
    rw [← laplacian_levi_eq]
    exact hharmonic t ht y
  · exact hRic t ht x _

end DifferentialGeometry.RicciFlow
