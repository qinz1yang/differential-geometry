module

public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lipschitz.Basic
public import DifferentialGeometry.Geometry.Comparison.Distance.SegmentSmoothness
public import DifferentialGeometry.Geometry.Comparison.Toponogov.CompleteTriangleEquality
public import DifferentialGeometry.Geometry.Metric.Distance.LocalCompletion
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.CompleteLattice.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Order.Real
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Distance

open DifferentialGeometry.Analysis.Integration.L2
open DifferentialGeometry.Geometry.Operator.DirectionalDerivative
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lipschitz
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [finiteE : FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M] [t2M : T2Space M]
  [sigmaM : SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local instance instMeasurableSpaceDistribution : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional Real E] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private theorem edist_real_tri [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (x y z : M) :
    (riemannianEDist I x z).toReal ≤
      (riemannianEDist I x y).toReal +
        (riemannianEDist I y z).toReal := by
  have hxy : riemannianEDist I x y ≠ ⊤ :=
    riemannianEDist_ne_top (I := I) x y
  have hyz : riemannianEDist I y z ≠ ⊤ :=
    riemannianEDist_ne_top (I := I) y z
  have htri : riemannianEDist I x z ≤
      riemannianEDist I x y + riemannianEDist I y z :=
    Manifold.riemannianEDist_triangle
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hxy, hyz⟩) htri
  rwa [ENNReal.toReal_add hxy hyz] at hreal

omit [FiniteDimensional Real E] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private theorem dist_pole_lip [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p x y : M) :
    |(riemannianEDist I p x).toReal -
        (riemannianEDist I p y).toReal| ≤
      (riemannianEDist I x y).toReal := by
  have hxy := edist_real_tri (I := I) p y x
  have hyx := edist_real_tri (I := I) p x y
  have hcomm : (riemannianEDist I y x).toReal =
      (riemannianEDist I x y).toReal :=
    congrArg ENNReal.toReal Manifold.riemannianEDist_comm
  rw [hcomm] at hxy
  rw [abs_le]
  constructor <;> linarith

include finiteE t2M in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem dist_real_cont [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) :
    Continuous (fun y : M => (riemannianEDist I p y).toReal) := by
  have hed : Continuous (fun y : M => riemannianEDist I p y) :=
    (continuous_riemannianEDist_to (I := I) p).congr
      (fun _ => Manifold.riemannianEDist_comm)
  apply continuousOn_univ.mp
  refine ENNReal.continuousOn_toReal.comp' hed.continuousOn ?_
  intro y _
  exact riemannianEDist_ne_top (I := I) p y

omit [I.Boundaryless] in
theorem locallyIntegrable_dist [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (p : M) :
    LocallyIntegrable (fun y : M => (riemannianEDist I p y).toReal)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let : IsLocallyFiniteMeasure
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure (I := I) (M := M) g
  exact (dist_real_cont (I := I) p).locallyIntegrable

omit [I.Boundaryless] in
theorem locallyIntegrableOn_inv_dist [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (p : M) (c : Real) :
    LocallyIntegrableOn
      (fun y : M => c / (riemannianEDist I p y).toReal) {p}ᶜ
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let : IsLocallyFiniteMeasure
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure (I := I) (M := M) g
  have hρ := dist_real_cont (I := I) p
  have hρ0 : ∀ y ∈ ({p}ᶜ : Set M),
      (riemannianEDist I p y).toReal ≠ 0 := by
    intro y hy
    apply ne_of_gt
    apply ENNReal.toReal_pos
    · intro hzero
      have hne : y ≠ p := by simpa only [mem_compl_iff, mem_singleton_iff] using hy
      exact hne (riemannianEDist_eq_zero_imp_eq (I := I) p y hzero).symm
    · exact riemannianEDist_ne_top (I := I) p y
  have hcont : ContinuousOn
      (fun y : M => c / (riemannianEDist I p y).toReal) {p}ᶜ :=
    continuousOn_const.div hρ.continuousOn hρ0
  exact hcont.locallyIntegrableOn isClosed_singleton.measurableSet.compl

theorem dist_green_identity
    [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (φ : C^∞⟮I, M; Real⟯)
    (hφ : φ ∈ compactlySupportedSmoothFunctions I M) :
    let ρ : M → Real := fun y => (riemannianEDist I p y).toReal
    let X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      gradG (I := I) g φ
    Integrable (tangentSectionAction (I := I) X ρ)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, ρ x * ΔG (I := I) g φ x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
        -∫ x, tangentSectionAction (I := I) X ρ x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  let ρ : M → Real := fun y => (riemannianEDist I p y).toReal
  let X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    gradG (I := I) g φ
  have hX : HasCompactSupport X :=
    hasCompactSupport_grad_g (I := I) g φ hφ
  have hρ : ∀ x y, edist (ρ x) (ρ y) ≤
      (1 : ENNReal) * riemannianEDistOf (I := I) g x y := by
    intro x y
    rw [one_mul, riemannianEDistOf_eq_riemannianEDist
      (I := I) g hEnorm, edist_dist, Real.dist_eq]
    rw [← ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := I) x y)]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [ρ] using dist_pole_lip (I := I) p x y)
  have hgreen :=
    integrable_tangentSectionAction_and_integral_eq_neg_integral_smul_divergence_of_lipschitz
      (I := I) g X hX hρ
  refine ⟨hgreen.1, ?_⟩
  change (∫ x, ρ x * ΔG (I := I) g φ x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
    -∫ x, tangentSectionAction (I := I) X ρ x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)
  have hdiv : ∀ x : M,
      Analysis.Integration.DivergenceTheorem.Local.Formula.divergenceG (I := I) g X x = ΔG (I := I) g φ x := by
    intro x
    change Analysis.Integration.DivergenceTheorem.Local.Formula.divergenceG (I := I) g (gradG (I := I) g φ) x = _
    rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x =>
    congrArg (fun z : Real => ρ x * z) (hdiv x))] at hgreen
  linarith [hgreen.2]

omit [I.Boundaryless] in
theorem exists_dist_bounds_on_tsupport
    [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (p : M) (φ : C^∞⟮I, M; Real⟯)
    (hφ : φ ∈ compactlySupportedSmoothFunctions I M)
    (hφp : tsupport (φ : M → Real) ⊆ {p}ᶜ) :
    ∃ a R : Real, 0 < a ∧ a ≤ R ∧
      ∀ y ∈ tsupport (φ : M → Real),
        a ≤ (riemannianEDist I p y).toReal ∧
          (riemannianEDist I p y).toReal ≤ R := by
  let ρ : M → Real := fun y => (riemannianEDist I p y).toReal
  have hρ_cont : Continuous ρ := by
    simpa only [ρ] using dist_real_cont (I := I) p
  have hK : IsCompact (tsupport (φ : M → Real)) := hφ
  by_cases hKne : (tsupport (φ : M → Real)).Nonempty
  · obtain ⟨ymin, hymin, hmin⟩ :=
      hK.exists_isMinOn hKne hρ_cont.continuousOn
    obtain ⟨ymax, hymax, hmax⟩ :=
      hK.exists_isMaxOn hKne hρ_cont.continuousOn
    have hymin_ne : ymin ≠ p := by
      simpa only [mem_compl_iff, mem_singleton_iff] using hφp hymin
    have hρmin : 0 < ρ ymin := by
      apply ENNReal.toReal_pos
      · intro hzero
        exact hymin_ne
          (riemannianEDist_eq_zero_imp_eq (I := I) p ymin hzero).symm
      · exact riemannianEDist_ne_top (I := I) p ymin
    refine ⟨ρ ymin, ρ ymax, hρmin, ?_, ?_⟩
    · exact (isMinOn_iff.mp hmin) ymax hymax
    · intro y hy
      exact ⟨(isMinOn_iff.mp hmin) y hy,
        (isMaxOn_iff.mp hmax) y hy⟩
  · refine ⟨1, 1, zero_lt_one, le_rfl, ?_⟩
    have hempty : tsupport (φ : M → Real) = ∅ :=
      not_nonempty_iff_eq_empty.mp hKne
    intro y hy
    rw [hempty] at hy
    have : False := (Set.mem_empty_iff_false y).mp hy
    exact this.elim

end DifferentialGeometry.Geometry.Comparison.Distance

section

noncomputable section
open Bundle Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem exists_contMDiffAt_dist_of_metric_segment
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (f : ℝ → M) {R : ℝ} (hR : 0 < R)
    (hdist : ∀ s ∈ Icc 0 R, ∀ v ∈ Icc 0 R, dist (f s) (f v) = |s - v|) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R ∧ ∀ s ∈ Ioo 0 δ,
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => dist x (f s)) (f 0) := by
  classical
  let d : M → M → ℝ := dist
  have hd_nonneg (x y : M) : 0 ≤ d x y := dist_nonneg
  let : PathConnectedSpace M := by
    refine ⟨⟨f 0⟩, fun x y => ?_⟩
    by_contra h
    have hp : IsEmpty (Path x y) := not_nonempty_iff.mp h
    have hinf : riemannianEDistOf g x y = ⊤ := by
      rw [edistOf_iInf]
      exact le_antisymm le_top (le_iInf fun γ => (hp.false γ).elim)
    rw [← hmetric] at hinf
    exact edist_ne_top x y hinf
  obtain ⟨g', r, U, hr, hcomplete, _, _, _, _, hlocal⟩ :=
    exists_riemannianMetricComplete_eqOn_ball g hmetric (f 0)
  let B : Set M := Metric.ball (f 0) r
  have hB : B ∈ 𝓝 (f 0) := Metric.ball_mem_nhds _ hr
  have hball (s : ℝ) (hs : s ∈ Icc 0 R) (hsr : s < r) : f s ∈ B := by
    change dist (f s) (f 0) < r
    rw [hdist s hs 0 ⟨le_rfl, hR.le⟩, sub_zero, abs_of_nonneg hs.1]
    exact hsr
  let : IsManifold I 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g'.inner, g'.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let em : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : MetricSpace M := @EMetricSpace.toMetricSpace M em
    (fun x y => (Manifold.riemannianEDist_lt_top (I := I) x y).ne)
  let : CompleteSpace M := hcomplete.complete
  let : IsRiemannianManifold I M := ⟨fun x y => rfl⟩
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) g' :=
    fun x v => DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm g' x v
  have hd (x y : M) (hx : x ∈ B) (hy : y ∈ B) : dist x y = d x y := by
    change (riemannianEDistOf g' x y).toReal = d x y
    rw [hlocal x hx y hy, ENNReal.toReal_ofReal (hd_nonneg x y)]
  let L := min (min R r) (expDiffeoRadius g' hEnorm (f 0)) / 2
  have hL : 0 < L := half_pos (lt_min (lt_min hR hr) (expDiffeoRadius_pos g' hEnorm (f 0)))
  have hLR : L < R := (half_lt_self
    (lt_min (lt_min hR hr) (expDiffeoRadius_pos g' hEnorm (f 0)))).trans_le
      ((min_le_left _ _).trans (min_le_left _ _))
  have hLr : L < r := (half_lt_self
    (lt_min (lt_min hR hr) (expDiffeoRadius_pos g' hEnorm (f 0)))).trans_le
      ((min_le_left _ _).trans (min_le_right _ _))
  have hLe : L < expDiffeoRadius g' hEnorm (f 0) := (half_lt_self
    (lt_min (lt_min hR hr) (expDiffeoRadius_pos g' hEnorm (f 0)))).trans_le (min_le_right _ _)
  have hparam (s : Icc (0 : ℝ) L) : (s : ℝ) ∈ Icc 0 R :=
    ⟨s.property.1, s.property.2.trans hLR.le⟩
  have hfb (s : Icc (0 : ℝ) L) : f s ∈ B :=
    hball s (hparam s) (s.property.2.trans_lt hLr)
  obtain ⟨v, hv, hsegment⟩ := DifferentialGeometry.Geometry.Comparison.Toponogov.exists_intrinsicGeodesic_eq_short_metric_segment g' hEnorm hL
    (fun s => f s) hLe (by
      intro s t
      rw [← IsRiemannianManifold.out (I := I), edist_dist, hd _ _ (hfb s) (hfb t)]
      rw [show d (f s) (f t) = |(s : ℝ) - t| from hdist s (hparam s) t (hparam t)])
  refine ⟨L / 2, half_pos hL, (half_lt_self hL).trans hLR, ?_⟩
  intro s hs
  have hsp : 0 < s := hs.1
  have hsL : s ≤ L := by linarith [hs.2]
  have h2sL : 2 * s ≤ L := by linarith [hs.2]
  have hsB := hfb ⟨s, hs.1.le, hsL⟩
  have hsEq := hsegment ⟨s, hs.1.le, hsL⟩
  have h2sEq := hsegment ⟨2 * s, by positivity, h2sL⟩
  obtain ⟨V, hV, hpV, hVsm⟩ := exists_open_smooth_dist_of_minimizing_intrinsic_segment
    g' hEnorm (f 0) v hv s hs.1 (by
      rw [← h2sEq, hd _ _ (hfb ⟨0, le_rfl, hL.le⟩) (hfb ⟨2 * s, by positivity, h2sL⟩)]
      change d (f 0) (f (2 * s)) = 2 * s
      rw [show d (f 0) (f (2 * s)) = |0 - 2 * s| from
        hdist 0 ⟨le_rfl, hR.le⟩ (2 * s) ⟨by positivity, h2sL.trans hLR.le⟩]
      simp only [zero_sub, abs_neg, abs_of_pos (by positivity : 0 < 2 * s)])
  have hat := hVsm.contMDiffAt (hV.mem_nhds hpV)
  rw [← hsEq] at hat
  apply hat.congr_of_eventuallyEq
  filter_upwards [hB] with x hx
  exact (hd x (f s) hx hsB).symm

end DifferentialGeometry.Geometry.Comparison.Distance

end
end
