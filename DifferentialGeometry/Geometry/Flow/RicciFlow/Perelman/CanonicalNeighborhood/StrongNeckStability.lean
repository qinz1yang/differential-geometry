module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.IntrinsicTimeJetConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckModel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ShrinkingCylinder
public import Mathlib.Algebra.Module.Torsion.Prod
public import DifferentialGeometry.Geometry.Neck.SpatialNeck
public import DifferentialGeometry.Topology.Homotopy.LoopModel
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Module.Torsion.Prod
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Order.Group.Defs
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
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Nat
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.DedekindDomain.Basic
import all Mathlib.RingTheory.Etale.Weakly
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

open DifferentialGeometry.Geometry.Metric.Convergence.Time

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel

theorem isSolutionOn_strongNeckBackground (ε a : ℝ) (ha : a ≤ 0) :
    IsSolutionOn ({ metric := strongNeckBackgroundMetric ε } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε)) (Analysis.TimeInterval.RealTimeInterval.closed a 0 ha) := by
  have h1 := _root_.DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_isSolutionOn_interval
    (E := EuclideanSpace ℝ (Fin 3)) (show a < 1 by linarith) le_rfl
  have h2 := isSolutionOn_timeRestrict h1 (D' := Analysis.TimeInterval.RealTimeInterval.closed a 0 ha)
    (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
  have h3 := h2.localPullback (Subtype.val : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε → DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder)
    (DifferentialGeometry.isLocalDiffeomorph_subtype_val _)
  refine IsSolutionOn.congr_metric h3 ?_
  intro t ht
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hs : t ≤ 0 := ht.2
  have hs1 : t < 1 := by linarith
  rw [strongNeckBackgroundMetric_of_nonpos ε t hs, SmoothRiemannianMetric.restrictOpen_inner]
  change (localPullMetric (_root_.DifferentialGeometry.RicciFlow.shrinkingCylinderMetric
      (E := EuclideanSpace ℝ (Fin 3)) t) Subtype.val _).inner x v w = _
  rw [localPullMetric_inner, mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
  exact (_root_.DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_inner hs1 x.val v
    w).trans (Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner t hs1 x.val.1 x.val.2 v.1 w.1 v.2 w.2).symm

theorem exists_strongNeckJets_of_uniform_close {ε μ : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hμ : 0 < μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ p : ℕ, ∀ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
        (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε),
      IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-(1 + μ)) 0 (by linarith)) →
      (∀ s ∈ Icc (-1 : ℝ) 0, ∀ q ≤ p, ∀ x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε,
        metricDerivNorm q (S.metric s) (strongNeckBackgroundMetric ε s)
          (strongNeckBackgroundMetric ε 0) x < δ) →
      ∃ jet : ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
          (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε) (n := ∞) 2,
        (∀ s x (v : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x), jet 0 s x v =
          (S.metric s).inner x (v 0) (v 1) -
            (strongNeckBackgroundMetric ε s).inner x (v 0) (v 1)) ∧
        (∀ b s, s ∈ Icc (-1 : ℝ) 0 → ∀ x (v : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x),
          HasDerivWithinAt (fun r => jet b r x v) (jet (b + 1) s x v) (Icc (-1 : ℝ) 0) s) ∧
        StrongNeckJetControl ε jet := by
  classical
  have hle : -(1 + μ) ≤ (0 : ℝ) := by linarith
  let D := Analysis.TimeInterval.RealTimeInterval.closed (-(1 + μ)) 0 hle
  let U := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε
  let S₀ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel) (M := U) :=
    { metric := strongNeckBackgroundMetric ε }
  have hS₀ : IsSolutionOn S₀ D := isSolutionOn_strongNeckBackground ε (-(1 + μ)) hle
  have hac : -(1 + μ) < (-1 : ℝ) := by linarith
  have hcb : (-1 : ℝ) < 0 := by norm_num
  have hcarrier : D.carrier = Icc (-(1 + μ)) 0 := rfl
  have hregular : Ioo (-(1 + μ)) 0 ⊆ D.regular := Subset.rfl
  obtain ⟨C, hCzero, hC⟩ :=
    Evolution.Metric.exists_ordinary_metric_time_jets_on_closed_interval S₀ hS₀ hac hcb hcarrier hregular
  let K := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckClosedCore ε
  have hK : IsCompact K := DifferentialGeometry.Geometry.Neck.spatialNeckClosedCore_isCompact ε
  let R := strongNeckBackgroundMetric ε 0
  let order := ⌈ε⁻¹⌉₊
  by_contra hcon
  have key : ∀ n : ℕ, ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel) (M := U),
      IsSolutionOn S D ∧
      (∀ s ∈ Icc (-1 : ℝ) 0, ∀ q ≤ n, ∀ x : U,
        metricDerivNorm q (S.metric s) (strongNeckBackgroundMetric ε s) R x <
          1 / ((n : ℝ) + 1)) ∧
      ¬ ∃ jet : ℕ → ℝ → Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel) (M := U) (n := ∞) 2,
        (∀ s x (v : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x), jet 0 s x v =
          (S.metric s).inner x (v 0) (v 1) -
            (strongNeckBackgroundMetric ε s).inner x (v 0) (v 1)) ∧
        (∀ b s, s ∈ Icc (-1 : ℝ) 0 → ∀ x (v : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x),
          HasDerivWithinAt (fun r => jet b r x v) (jet (b + 1) s x v) (Icc (-1 : ℝ) 0) s) ∧
        StrongNeckJetControl ε jet := by
    intro n
    by_contra hn
    exact hcon ⟨1 / ((n : ℝ) + 1), by positivity, n, fun S hS hclose => by
      by_contra hS'
      exact hn ⟨S, hS, hclose, hS'⟩⟩
  choose S hS hclose hfail using key
  choose B hBzero hB using fun n =>
    Evolution.Metric.exists_ordinary_metric_time_jets_on_closed_interval (S n) (hS n) hac hcb hcarrier hregular
  have hconv : ∀ L : Set U, IsCompact L → ∀ r : ℕ, ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (-1 : ℝ) 0,
        metricDerivNormSupOn L r ((S n).metric t) (S₀.metric t) R < η := by
    intro L _ r η hη
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hη
    refine ⟨max r N₀, fun n hn t ht => ?_⟩
    have hle' : metricDerivNormSupOn L r ((S n).metric t) (S₀.metric t) R ≤
        1 / ((n : ℝ) + 1) :=
      metricDerivNormSupOn_le_of_forall L r _ _ R _ (by positivity) fun q hq x _ =>
        (hclose n t ht q (hq.trans ((le_max_left r N₀).trans hn)) x).le
    have hn₀ : (N₀ : ℝ) ≤ n := by exact_mod_cast (le_max_right r N₀).trans hn
    have hmono : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) := by
      gcongr
    linarith
  have hbound (i j : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (-1 : ℝ) 0, ∀ x ∈ K,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith i (B n j t - C j t) (S₀.metric t) (S₀.metric t) x ≤
        ε / 2 :=
    metric_time_jet_errors_uniform_on_compacts_of_closed_interval
      S hS S₀ hS₀ hac hcb hcarrier hregular R hconv B C hBzero hCzero
      (fun n q t ht x => (hB n q t ht x).2) (fun q t ht x => (hC q t ht x).2) hK i j (ε / 2)
      (by positivity)
  choose N hN using hbound
  let n := (Finset.range (order + 1)).sup fun i => (Finset.range (order + 1)).sup (N i)
  refine hfail n ⟨fun b s => B n b s - C b s, ?_, ?_, ?_⟩
  · intro s x v
    change B n 0 s x v - C 0 s x v = _
    rw [hBzero n s, hCzero s, DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField_apply, DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField_apply]
  · intro b s hs x v
    let ev := tensor0SEvalCLM (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel) (M := U) (x := x) v
    exact (ev.hasFDerivAt.comp_hasDerivWithinAt s (hB n b s hs x).2).sub
      (ev.hasFDerivAt.comp_hasDerivWithinAt s (hC b s hs x).2)
  · refine ⟨ε / 2, by positivity, by linarith, ?_⟩
    intro a b hab s hs x hx
    apply hN a b n ?_ s hs x hx
    exact le_trans
      (Finset.le_sup (f := N a) (Finset.mem_range.mpr (by omega)))
      (Finset.le_sup (f := fun i => (Finset.range (order + 1)).sup (N i))
        (Finset.mem_range.mpr (by omega)))

universe u

theorem exists_strongNeck_of_uniform_close {ε μ : ℝ} (hε : 0 < ε) (hε11 : ε < 1 / 11)
    (hμ : 0 < μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ p : ℕ, ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval}
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)), IsSolutionOn S D →
      ∀ (t : ℝ) (yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) (f : C(DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε, M))
        (hf : _root_.Manifold.IsSmoothEmbedding DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ f) (x₀ : M),
        f (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckCentralPoint ε hε yStar) = x₀ → ∀ hQ : 0 < S.scalar t x₀,
      Icc (t - (1 + μ) * (S.scalar t x₀)⁻¹) t ⊆ D.carrier →
      Ioo (t - (1 + μ) * (S.scalar t x₀)⁻¹) t ⊆ D.regular →
      (∀ s ∈ Icc (-1 : ℝ) 0, ∀ q ≤ p, ∀ x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε,
        metricDerivNorm q (strongNeckNormalizedMetric S x₀ t hQ hf s)
          (strongNeckBackgroundMetric ε s) (strongNeckBackgroundMetric ε 0) x < δ) →
      Nonempty (StrongNeck S D ε x₀ t) := by
  obtain ⟨δ, hδ, p, hcore⟩ := exists_strongNeckJets_of_uniform_close hε (by linarith) hμ
  refine ⟨δ, hδ, p, ?_⟩
  intro M _ _ _ _ _ D S hS t yStar f hf x₀ hx₀ hQ hwin hreg hclose
  have : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hle : -(1 + μ) ≤ (0 : ℝ) := by linarith
  have hRinv : 0 < (S.scalar t x₀)⁻¹ := inv_pos.mpr hQ
  have hpt (s : ℝ) :
      parabolicTime t (S.scalar t x₀) s = t + s * (S.scalar t x₀)⁻¹ := by
    simp only [parabolicTime, div_eq_mul_inv]
  have htD : t ∈ D.carrier := hwin ⟨by nlinarith, le_rfl⟩
  let D₀ := Analysis.TimeInterval.RealTimeInterval.closed (-(1 + μ)) 0 hle
  have hP := isSolutionOn_timeRestrict
    (parabolicSolution_isSolutionOn S hS t (S.scalar t x₀) hQ htD) (D' := D₀)
    (fun s hs => by
      change parabolicTime t (S.scalar t x₀) s ∈ D.carrier
      rw [hpt]
      exact hwin ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)
    (fun s hs => by
      change parabolicTime t (S.scalar t x₀) s ∈ D.regular
      rw [hpt]
      exact hreg ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)
  have hloc : IsLocalDiffeomorph DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ f :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv f
      hf.contMDiff (fun x => Geometry.Metric.immersionAt_mfderiv_injective (hf.isImmersion.isImmersionAt x))
      (by simp [Module.finrank_prod])
  have hP2 := hP.localPullback f hloc
  let S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε) :=
    { metric := fun s => strongNeckNormalizedMetric S x₀ t hQ hf s }
  have hS' : IsSolutionOn S' D₀ := by
    refine IsSolutionOn.congr_metric hP2 ?_
    intro s _
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [strongNeckNormalizedMetric_inner]
    change (localPullMetric (scaleMetric (S.scalar t x₀) hQ
      (S.metric (parabolicTime t (S.scalar t x₀) s))) f hloc).inner x v w = _
    rw [localPullMetric_inner, scaleMetric_inner]
    rfl
  obtain ⟨jet, hjet0, hjet1, hctrl⟩ := hcore S' hS' hclose
  let W : StrongNeckWitness S D yStar x₀ t ε :=
    { dimension_three := by simp
      isSolution := hS
      epsilon_pos := hε
      epsilon_lt_one := by linarith
      scalar_pos := hQ
      time_window := fun r hr => hwin ⟨le_trans (by nlinarith) hr.1, hr.2⟩
      embedding := f
      smooth_embedding := hf
      marked := hx₀
      jet := jet
      jet_zero := fun s _ x v => hjet0 s x v
      jet_succ := fun b s hs x v => hjet1 b s hs x v
      closeness := hctrl }
  obtain ⟨N, -⟩ := W.exists_strongNeck hε11
  exact ⟨N⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
