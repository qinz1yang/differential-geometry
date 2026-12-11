module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalStrictBounds
public import DifferentialGeometry.Geometry.Comparison.ScalarComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapCompletion
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Topology.ThreeManifold.CappingCover
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Components
public import DifferentialGeometry.Topology.VanKampen.SimplyConnectedUnion
public import DifferentialGeometry.Topology.Manifold.ImmersionImageNhds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapChildGeometry

public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {P : Type u} [TopologicalSpace P] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace P] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]
  {N : Type u} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]
  [T2Space N] [SigmaCompactSpace N]

theorem secDelta_pos {C2 Rlow : ℝ} (hC2 : 1 ≤ C2) (hRlow : 0 < Rlow) :
    0 < C2⁻¹ / (8 * (C2⁻¹ + 360 / Rlow + C2)) := by
  have : 0 < C2 := by linarith
  positivity

theorem secLower_constant_real {C2 C2' Rlow Q Q' δ : ℝ} (hC2 : 1 ≤ C2)
    (hC2' : 1000 * C2 ≤ C2') (hRlow : 0 < Rlow) (hQ : Rlow ≤ Q) (hQ' : Q' ≤ 2 * Q)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ C2⁻¹ / (8 * (C2⁻¹ + 360 / Rlow + C2))) :
    C2'⁻¹ * Q' ≤ C2⁻¹ * Q - 4 * δ * (C2⁻¹ * Q + 360 + C2 * Q) := by
  have hC2p : 0 < C2 := by linarith
  have hQp : 0 < Q := by linarith
  have hA : 0 < C2⁻¹ + 360 / Rlow + C2 := by positivity
  have h360 : 360 ≤ 360 / Rlow * Q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hRlow]
    nlinarith
  have hsum : C2⁻¹ * Q + 360 + C2 * Q ≤ (C2⁻¹ + 360 / Rlow + C2) * Q := by nlinarith
  have hδA : 4 * δ * (C2⁻¹ + 360 / Rlow + C2) ≤ C2⁻¹ / 2 := by
    have h1 : δ * (8 * (C2⁻¹ + 360 / Rlow + C2)) ≤ C2⁻¹ := by
      rwa [le_div_iff₀ (by positivity)] at hδ
    nlinarith
  have hloss : 4 * δ * (C2⁻¹ * Q + 360 + C2 * Q) ≤ C2⁻¹ * Q / 2 := by
    have h2 : 4 * δ * (C2⁻¹ * Q + 360 + C2 * Q) ≤ 4 * δ * ((C2⁻¹ + 360 / Rlow + C2) * Q) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have h3 : 4 * δ * ((C2⁻¹ + 360 / Rlow + C2) * Q) ≤ C2⁻¹ / 2 * Q := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hδA hQp.le
    linarith
  have hinv : C2'⁻¹ ≤ C2⁻¹ / 1000 := by
    rw [div_eq_mul_inv, ← mul_inv]
    exact inv_anti₀ (by positivity) (by linarith)
  have hQ'0 : 0 ≤ Q' ∨ Q' < 0 := le_or_gt 0 Q'
  have hC2'0 : 0 < C2' := by linarith
  have hlhs : C2'⁻¹ * Q' ≤ C2⁻¹ / 1000 * (2 * Q) := by
    rcases hQ'0 with h0 | h0
    · exact mul_le_mul hinv hQ' h0 (by positivity)
    · have : C2'⁻¹ * Q' < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr hC2'0) h0
      have : 0 ≤ C2⁻¹ / 1000 * (2 * Q) := by positivity
      linarith
  have hC2inv : 0 < C2⁻¹ := inv_pos.mpr hC2p
  nlinarith

omit [SigmaCompactSpace N] [SigmaCompactSpace P] in
theorem secLower_image_of_comparison {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P}
    {g' : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N} {F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P N ∞} {A : Set P}
    {order : ℕ} {δ C2 C2' Rlow Q Q' : ℝ}
    (C : Neck.MetricComparisonOn (fun _ => g) (fun _ => g') F A {0} order δ)
    (U : Opens P) (hU : (U : Set P) ⊆ F.source) (hUA : (U : Set P) ⊆ A) (horder : 2 ≤ order)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hδ : δ ≤ C2⁻¹ / (8 * (C2⁻¹ + 360 / Rlow + C2)))
    (hC2 : 1 ≤ C2) (hC2' : 1000 * C2 ≤ C2') (hRlow : 0 < Rlow) (hQ : Rlow ≤ Q)
    (hQ' : Q' ≤ 2 * Q) (hsec : SecLower g (C2⁻¹ * Q) U)
    (hrm : ∀ y ∈ (U : Set P), Real.sqrt (normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y 4 (metricRm04 g y)) ≤ C2 * Q) :
    SecLower g' (C2'⁻¹ * Q') (F '' (U : Set P)) := by
  have hQp : 0 < Q := hRlow.trans_le hQ
  have hK : 0 ≤ C2 * Q := by positivity
  have hrm' : ∀ y ∈ (U : Set P), normSq0S g y 4 (metricRm04At g y) ≤ (C2 * Q) ^ 2 := by
    intro y hy
    have h := hrm y hy
    rw [metricRm04_apply] at h
    have h0 := normSq0S_nonneg g y 4 (metricRm04At g y)
    have h1 := Real.sq_sqrt h0
    nlinarith [Real.sqrt_nonneg (normSq0S g y 4 (metricRm04At g y))]
  have hs := C.secLower_image U hU hUA (s := 0) rfl hδ1 horder (by positivity) hK hsec hrm'
  exact hs.mono (secLower_constant_real hC2 hC2' hRlow hQ hQ' hδ0 hδ)

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

theorem connectedComponent_subset_interior_old (E : MetricCutCapEvent P Q a s)
    {p : P.Carrier} {q : Q.Carrier} (hcross : E.RegularCrossing p q)
    (htube : ∀ i, Disjoint (connectedComponent p)
      (Set.range (E.transition.trace.tubes.tube i))) :
    connectedComponent p ⊆ interior (Subtype.val '' E.old) := by
  have : LocallyConnectedSpace P.Carrier := ChartedSpace.locallyConnectedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace P.Carrier
  set T := E.transition.trace.tubes with hT
  have hcore : connectedComponent p ⊆ T.core := by
    intro y hy hband
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hband
    obtain ⟨z, -, hz⟩ := hi
    exact Set.disjoint_left.mp (htube i) hy ⟨z, hz⟩
  let S : Set T.core := Subtype.val ⁻¹' connectedComponent p
  have hS : IsPreconnected S := by
    have himg : (Subtype.val : T.core → P.Carrier) '' S = connectedComponent p := by
      change Subtype.val '' (Subtype.val ⁻¹' connectedComponent p) = _
      rw [Subtype.image_preimage_coe, inter_eq_right.mpr hcore]
    exact _root_.Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      (himg ▸ isPreconnected_connectedComponent)
  obtain ⟨x, -, hxp, -⟩ := hcross
  have hpS : x.1 ∈ S := by
    change x.1.1 ∈ connectedComponent p
    rw [hxp]
    exact mem_connectedComponent
  have hret : S ⊆ E.transition.trace.retainedCore :=
    hS.subset_isClopen E.transition.trace.isClopen_retainedCore ⟨x.1, hpS, E.old_retained x.2⟩
  have hsub : connectedComponent p ⊆ Subtype.val '' E.old := by
    intro y hy
    refine ⟨⟨y, hcore hy⟩, E.old_contains_outside _ (hret hy) fun i hi => ?_, rfl⟩
    obtain ⟨z, -, hz⟩ := hi
    exact Set.disjoint_left.mp (htube i) hy ⟨z, hz⟩
  exact interior_maximal hsub isOpen_connectedComponent



end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
