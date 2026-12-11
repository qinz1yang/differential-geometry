module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ComparisonComposition
public import DifferentialGeometry.Geometry.Metric.Comparison.JetRegularity
public import DifferentialGeometry.Geometry.Metric.TensorInner.ClosedBallTensorNorm
public import DifferentialGeometry.Geometry.Neck.SpatialTransport
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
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
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Metric.Comparison

end DifferentialGeometry.Geometry.Metric.Comparison

open DifferentialGeometry.Geometry.Metric.Comparison

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Neck

universe u


section Discharge

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]
  {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

def _root_.DifferentialGeometry.Geometry.Metric.MetricTransportedErrorTower.ofPullbackCrossOfClose
    {k : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P} {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {F : P → M}
    {V : Set P} {times : Set ℝ} {order' : ℕ} {eps : ℝ}
    (c : MetricComparisonOn k g F V times order' eps)
    (h : ℝ → SmoothRiemannianMetric J N) (Phi : N ≃ₘ⟮J, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P) (G : N → P)
    (hG : ∀ y, G y = Phi y) {U : Set N} {order : ℕ} {alpha : ℝ}
    (c₁ : MetricComparisonOn h k G U times order alpha)
    (hU : IsOpen U) (hV : ∀ y ∈ U, Phi y ∈ V) (horder : order ≤ order') (heps : 0 ≤ eps)
    (halpha : 0 < alpha) (halpha' : alpha ≤ DifferentialGeometry.Geometry.Metric.backgroundJetSmallness E' order)
    (hdiff : ∀ b s, s ∈ times → UniqueDiffWithinAt ℝ times s → ∀ y ∈ U,
      ∀ v : Fin 2 → TangentSpace J y,
        DifferentiableWithinAt ℝ
          (fun a => c.jet b a (Phi y) (fun q => mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi y (v q))) times s) :
    DifferentialGeometry.Geometry.Metric.MetricTransportedErrorTower c h G U times order
      (DifferentialGeometry.Geometry.Metric.backgroundJetConstant E' order * ((order : ℝ) + 1)) := by
  have hGf : G = (Phi : N → P) := funext hG
  subst hGf
  exact
    { tower := fun b s => Geometry.Metric.Convergence.pullbackTensor02FieldCross Phi (c.jet b s)
      zero_eq := fun s y _ v => Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply Phi (c.jet 0 s) y v
      succ_eq := by
        intro b s hs y hy v
        have hfun : (fun a => Geometry.Metric.Convergence.pullbackTensor02FieldCross Phi (c.jet b a) y v)
            = fun a => c.jet b a (Phi y) (fun q => mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi y (v q)) := by
          funext a
          exact Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply Phi (c.jet b a) y v
        rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply Phi (c.jet (b + 1) s) y v, hfun]
        exact c.jet_succ b s hs (Phi y) (hV y hy) _
      differentiableWithinAt := by
        intro b s hs hu y hy v
        have hfun : (fun a => Geometry.Metric.Convergence.pullbackTensor02FieldCross Phi (c.jet b a) y v)
            = fun a => c.jet b a (Phi y) (fun q => mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi y (v q)) := by
          funext a
          exact Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply Phi (c.jet b a) y v
        rw [hfun]
        exact hdiff b s hs hu y hy v
      close := by
        intro a b hab s hs y hy
        have hale : a ≤ order := by omega
        have hequiv : ∀ x ∈ U, ∀ v : TangentSpace J x,
            (1 - alpha) * (h s).inner x v v ≤
                (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (k s) Phi).inner x v v ∧
              (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (k s) Phi).inner x v v ≤
                (1 + alpha) * (h s).inner x v v := by
          intro x hx v
          have hpull := c₁.pullback_eq s x hx (fun _ => v)
          have hcross :
              (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (k s) Phi).inner x v v
                = (k s).inner (Phi x) (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi x v) (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi x v) :=
            DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (k s) Phi x v v
          have heq : c₁.pullback s x (fun _ => v)
              = (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (k s) Phi).inner x v v := by
            rw [hpull, hcross]
          have hcmp := c₁.equivalence s hs x hx v
          rw [heq] at hcmp
          exact hcmp
        have hjets : ∀ j ≤ order, ∀ x ∈ U,
            tensor02CovDerivNormWith (I := J) j
              (metricTensorField (I := J)
                  (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (k s) Phi)
                - metricTensorField (I := J) (h s)) (h s) (h s) x ≤ alpha := by
          intro j hj x hx
          have hcongr := Geometry.Metric.tensor02CovDerivNormWith_eq_on_closure (I := J) (h s) (h s)
            (metricTensorField (I := J)
                (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (k s) Phi)
              - metricTensorField (I := J) (h s)) (c₁.jet 0 s) hU
            (jet_zero_eq_metric_difference Phi c₁ s) j (subset_closure hx)
          rw [hcongr]
          exact c₁.close j 0 (by omega) s hs x hx
        have hchange := DifferentialGeometry.Geometry.Metric.tensor02CovDerivNormWith_le_of_metric_close order halpha halpha'
          (h s) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (k s) Phi) hU hequiv hjets
          (Geometry.Metric.Convergence.pullbackTensor02FieldCross Phi (c.jet b s)) a hale hy
        refine le_trans hchange ?_
        have hterm : ∀ j ∈ Finset.range (a + 1),
            tensor02CovDerivNormWith (I := J) j (Geometry.Metric.Convergence.pullbackTensor02FieldCross Phi (c.jet b s))
                (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (k s) Phi)
                (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (k s) Phi) y ≤ eps := by
          intro j hj
          have hjle : j ≤ a := by have := Finset.mem_range.mp hj; omega
          rw [Geometry.Metric.Convergence.tensor02CovDerivNormWith_pullbackTensor02FieldCross (k s) (k s) Phi
            (c.jet b s) j y]
          exact c.close j b (by omega) s hs (Phi y) (hV y hy)
        have hsum : (∑ j ∈ Finset.range (a + 1),
            tensor02CovDerivNormWith (I := J) j (Geometry.Metric.Convergence.pullbackTensor02FieldCross Phi (c.jet b s))
              (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (k s) Phi)
              (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (k s) Phi) y)
              ≤ ((a : ℝ) + 1) * eps := by
          have h1 := Finset.sum_le_card_nsmul (Finset.range (a + 1)) _ eps hterm
          rw [Finset.card_range, nsmul_eq_mul] at h1
          calc _ ≤ ((a + 1 : ℕ) : ℝ) * eps := h1
            _ = ((a : ℝ) + 1) * eps := by push_cast; ring
        have hcast : ((a : ℝ) + 1) * eps ≤ ((order : ℝ) + 1) * eps := by
          have hle : (a : ℝ) ≤ (order : ℝ) := by exact_mod_cast hale
          nlinarith
        calc DifferentialGeometry.Geometry.Metric.backgroundJetConstant E' order *
              ∑ j ∈ Finset.range (a + 1),
                tensor02CovDerivNormWith (I := J) j (Geometry.Metric.Convergence.pullbackTensor02FieldCross Phi (c.jet b s))
                  (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (k s) Phi)
                  (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (k s) Phi) y
            ≤ DifferentialGeometry.Geometry.Metric.backgroundJetConstant E' order * (((a : ℝ) + 1) * eps) :=
              mul_le_mul_of_nonneg_left hsum (DifferentialGeometry.Geometry.Metric.backgroundJetConstant_pos E' order).le
          _ ≤ DifferentialGeometry.Geometry.Metric.backgroundJetConstant E' order * (((order : ℝ) + 1) * eps) :=
              mul_le_mul_of_nonneg_left hcast (DifferentialGeometry.Geometry.Metric.backgroundJetConstant_pos E' order).le
          _ = DifferentialGeometry.Geometry.Metric.backgroundJetConstant E' order * ((order : ℝ) + 1) * eps := by ring }

end Discharge

section NeckTransport

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]

def StrongNeck.transportOfComparisons {Dm : Analysis.TimeInterval.RealTimeInterval}
    {Sm : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P)} {p : P} {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {x : M} {t : ℝ} {alpha eps : ℝ} {V : Set P}
    {order' : ℕ}
    (nk : StrongNeck Sm Dm alpha p 0) (hQ : 0 < S.scalar t x)
    (Fmap : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P M ∞)
    (cmp : MetricComparisonOn (rescaledMetric Sm 0 (Sm.scalar 0 p) nk.Q_pos)
      (rescaledMetric S t (S.scalar t x) hQ) Fmap V (Set.Icc (-1) 0) order' eps)
    (Phi : Cylinder ≃ₘ⟮Geometry.Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P) (hPhi : ∀ y, Phi y = nk.map y)
    (hsmall : 2 * alpha < 1 / 11) (heps : 0 ≤ eps)
    (halpha' : alpha ≤
      DifferentialGeometry.Geometry.Metric.backgroundJetSmallness (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊)
    (hKeps : DifferentialGeometry.Geometry.Metric.backgroundJetConstant (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
      ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1) * eps ≤ alpha)
    (horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ order')
    (hbase : Fmap p = x)
    (hcore : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source)
    (htime : Set.Icc (t - (S.scalar t x)⁻¹) t ⊆ D.carrier)
    (hdiff : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 → UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) s →
      ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
          DifferentiableWithinAt ℝ
            (fun a => cmp.jet b a (Phi y) (fun q => mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Phi y (v q)))
            (Set.Icc (-1 : ℝ) 0) s)
    (hjet : ∀ b s, s ∈ Set.Icc (-1 : ℝ) 0 → UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 0) s →
      ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹,
        ∀ v : Fin 2 → TangentSpace Geometry.Neck.CylinderModel y,
          DifferentiableWithinAt ℝ (fun a => nk.comparison.jet b a y v)
            (Set.Icc (-1 : ℝ) 0) s) :
    StrongNeck S D (2 * alpha) x t := by
  have ha : (0 : ℝ) < alpha := nk.eps_pos
  have hsub := neck_window_subset_of_le (alpha := alpha) (beta := alpha) ha le_rfl
  have horder2 : ⌈(2 * alpha)⁻¹⌉₊ ≤ ⌈alpha⁻¹⌉₊ :=
    Nat.ceil_mono (inv_anti₀ ha (by linarith))
  have hUopen : IsOpen (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹ : Set Cylinder) :=
    isOpen_univ.prod isOpen_Ioo
  have hV : ∀ y ∈ (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹ : Set Cylinder),
      Phi y ∈ V := by
    intro y hy
    rw [hPhi y]
    exact hcore y hy
  exact StrongNeck.transport nk hQ Fmap cmp
    (DifferentialGeometry.Geometry.Metric.MetricTransportedErrorTower.ofPullbackCrossOfClose cmp nk.cylinder.metric Phi
      (nk.map : Cylinder → P) (fun y => (hPhi y).symm)
      (MetricComparisonOn.mono nk.comparison hsub horder2 le_rfl) hUopen hV horder heps ha halpha' hdiff)
    hsmall hKeps hbase hcore hVsource htime hjet

def _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.transportOfComparisons {gm : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P} {p : P}
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {x : M} {alpha eps : ℝ} {V : Set P} {order' : ℕ}
    (nk : SpatialNeck gm alpha p) (hQ : 0 < metricScalarAt g x)
    (Fmap : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P M ∞)
    (cmp : MetricComparisonOn (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt gm p) nk.Q_pos gm)
      (fun _ => DifferentialGeometry.scaleMetric (metricScalarAt g x) hQ g) Fmap V {0} order' eps)
    (Phi : Cylinder ≃ₘ⟮Geometry.Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P) (hPhi : ∀ y, Phi y = nk.map y)
    (hsmall : 2 * alpha < 1 / 11) (heps : 0 ≤ eps)
    (halpha' : alpha ≤
      DifferentialGeometry.Geometry.Metric.backgroundJetSmallness (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊)
    (hKeps : DifferentialGeometry.Geometry.Metric.backgroundJetConstant (EuclideanSpace ℝ (Fin 2) × ℝ) ⌈(2 * alpha)⁻¹⌉₊ *
      ((⌈(2 * alpha)⁻¹⌉₊ : ℝ) + 1) * eps ≤ alpha)
    (horder : ⌈(2 * alpha)⁻¹⌉₊ ≤ order')
    (hbase : Fmap p = x)
    (hcore : ∀ y ∈ Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹, nk.map y ∈ V)
    (hVsource : V ⊆ Fmap.source) :
    SpatialNeck g (2 * alpha) x := by
  have ha : (0 : ℝ) < alpha := nk.eps_pos
  have hsub := neck_window_subset_of_le (alpha := alpha) (beta := alpha) ha le_rfl
  have horder2 : ⌈(2 * alpha)⁻¹⌉₊ ≤ ⌈alpha⁻¹⌉₊ :=
    Nat.ceil_mono (inv_anti₀ ha (by linarith))
  have hUopen : IsOpen (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹ : Set Cylinder) :=
    isOpen_univ.prod isOpen_Ioo
  have hV : ∀ y ∈ (Set.univ ×ˢ Set.Ioo (-(2 * alpha)⁻¹) (2 * alpha)⁻¹ : Set Cylinder),
      Phi y ∈ V := by
    intro y hy
    rw [hPhi y]
    exact hcore y hy
  exact SpatialNeck.transport nk hQ Fmap cmp
    (DifferentialGeometry.Geometry.Metric.MetricTransportedErrorTower.ofPullbackCrossOfClose cmp (fun _ => nk.cylinder.metric 0) Phi
      (nk.map : Cylinder → P) (fun y => (hPhi y).symm)
      (MetricComparisonOn.mono nk.comparison hsub horder2 le_rfl) hUopen hV horder heps ha halpha'
      (fun _ _ _ _ _ _ _ => DifferentiableWithinAt.singleton))
    hsmall hKeps hbase hcore hVsource

end NeckTransport

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
