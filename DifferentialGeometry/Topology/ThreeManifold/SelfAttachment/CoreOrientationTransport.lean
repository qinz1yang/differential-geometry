module

public import DifferentialGeometry.Topology.Manifold.Homeomorph.Transport
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.LocalMaps
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Transport
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.SelfAttachment

abbrev CoreOrientationTransport.LocalMapsTransport.E3 := EuclideanSpace ℝ (Fin 3)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace CoreOrientationTransport.LocalMapsTransport.E3 M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace CoreOrientationTransport.LocalMapsTransport.E3 N] [T2Space N]
  (c d : BallChart 3 (𝓡 3) M) (c' d' : BallChart 3 (𝓡 3) N)
  (F : Diffeomorph (𝓡 3) (𝓡 3) M N ∞)
  (hc : ∀ x ∈ Metric.closedBall (0 : CoreOrientationTransport.LocalMapsTransport.E3) 2, F (c.chart x) = c'.chart x)
  (hd : ∀ x ∈ Metric.closedBall (0 : CoreOrientationTransport.LocalMapsTransport.E3) 2, F (d.chart x) = d'.chart x)

omit [T2Space M] [T2Space N] in
private theorem chart_image_closedBall_one_eq
    (e : BallChart 3 (𝓡 3) M) (e' : BallChart 3 (𝓡 3) N)
    (he : ∀ x ∈ Metric.closedBall (0 : CoreOrientationTransport.LocalMapsTransport.E3) 2, F (e.chart x) = e'.chart x) :
    F '' (e.chart '' Metric.closedBall 0 1) = e'.chart '' Metric.closedBall 0 1 := by
  rw [Set.image_image]
  exact Set.image_congr (fun x hx => he x
    (_root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2) hx))

include hc hd in
theorem mem_coreInterior_iff : ∀ x : M,
    x ∈ coreInterior c d ↔ F x ∈ coreInterior c' d' := by
  intro x
  have himg : F '' (c.chart '' Metric.closedBall 0 1 ∪ d.chart '' Metric.closedBall 0 1) =
      c'.chart '' Metric.closedBall 0 1 ∪ d'.chart '' Metric.closedBall 0 1 := by
    rw [Set.image_union, chart_image_closedBall_one_eq F c c' hc,
      chart_image_closedBall_one_eq F d d' hd]
  change x ∉ c.chart '' Metric.closedBall 0 1 ∪ d.chart '' Metric.closedBall 0 1 ↔
    F x ∉ c'.chart '' Metric.closedBall 0 1 ∪ d'.chart '' Metric.closedBall 0 1
  rw [← himg]
  apply not_congr
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, he⟩
    exact F.injective he ▸ hy

def coreInteriorDiffeomorphOfChartTransport :
    Diffeomorph (𝓡 3) (𝓡 3) (coreInterior c d) (coreInterior c' d') ∞ where
  toEquiv := (F.toHomeomorph.subtype (mem_coreInterior_iff c d c' d' F hc hd)).toEquiv
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (coreInterior c' d') _).mp
    exact F.contMDiff.comp contMDiff_subtype_val
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (coreInterior c d) _).mp
    exact F.symm.contMDiff.comp contMDiff_subtype_val

@[simp] theorem coreInteriorDiffeomorphOfChartTransport_apply_val (x : coreInterior c d) :
    (coreInteriorDiffeomorphOfChartTransport c d c' d' F hc hd x).val = F x.val := rfl

@[simp] theorem coreInteriorDiffeomorphOfChartTransport_symm_apply_val (x : coreInterior c' d') :
    ((coreInteriorDiffeomorphOfChartTransport c d c' d' F hc hd).symm x).val =
      F.symm x.val := rfl

variable
  (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (hcd' : Disjoint (c'.chart '' Metric.closedBall 0 2) (d'.chart '' Metric.closedBall 0 2))
  (a : Defs.Sphere (n := 3) ≃ₜ Defs.Sphere (n := 3))

theorem homeomorphOfChartTransport_coreInterior
    (x : coreInterior c d) :
    homeomorphOfChartTransport c d c' d' hcd hcd' F.toHomeomorph hc hd a
        (coreInteriorInclusion c d hcd a x) =
      coreInteriorInclusion c' d' hcd' a
        (coreInteriorDiffeomorphOfChartTransport c d c' d' F hc hd x) := rfl

omit [T2Space M] [T2Space N] in
theorem homeomorphOfChartTransport_bandInterior
    (x : bandInterior) :
    homeomorphOfChartTransport c d c' d' hcd hcd' F.toHomeomorph hc hd a
        (bandInteriorInclusion c d hcd a x) =
      bandInteriorInclusion c' d' hcd' a x := rfl

variable [ChartedSpace CoreOrientationTransport.LocalMapsTransport.E3 (Defs.Quotient c' d' hcd' a)]
  [IsManifold (𝓡 3) ∞ (Defs.Quotient c' d' hcd' a)]

theorem local_maps_of_chart_transport
    (hcore : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (coreInteriorInclusion c' d' hcd' a))
    (hband : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (bandInteriorInclusion c' d' hcd' a))
    (hlower : ∀ z, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (lowerCollar c' d' hcd' a) (collarZero z))
    (hupper : ∀ z, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (upperCollar c' d' hcd' a) (collarZero z)) :
    let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := CoreOrientationTransport.LocalMapsTransport.E3)
      (homeomorphOfChartTransport c d c' d' hcd hcd' F.toHomeomorph hc hd a)
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (coreInteriorInclusion c d hcd a) ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (bandInteriorInclusion c d hcd a) ∧
      (∀ z, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (lowerCollar c d hcd a) (collarZero z)) ∧
      ∀ z, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (upperCollar c d hcd a) (collarZero z) := by
  let Hq := homeomorphOfChartTransport c d c' d' hcd hcd' F.toHomeomorph hc hd a
  let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := CoreOrientationTransport.LocalMapsTransport.E3) Hq
  let G := DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph
    (I := 𝓡 3) (n := ∞) Hq
  let C := coreInteriorDiffeomorphOfChartTransport c d c' d' F hc hd
  have heCore : coreInteriorInclusion c d hcd a =
      G.symm ∘ (coreInteriorInclusion c' d' hcd' a) ∘ C := by
    funext x
    apply G.injective
    change Hq (coreInteriorInclusion c d hcd a x) =
      Hq (Hq.symm (coreInteriorInclusion c' d' hcd' a (C x)))
    rw [Hq.apply_symm_apply]
    exact homeomorphOfChartTransport_coreInterior c d c' d' F hc hd hcd hcd' a x
  have heBand : bandInteriorInclusion c d hcd a =
      G.symm ∘ bandInteriorInclusion c' d' hcd' a := by
    funext x
    apply G.injective
    change Hq (bandInteriorInclusion c d hcd a x) =
      Hq (Hq.symm (bandInteriorInclusion c' d' hcd' a x))
    rw [Hq.apply_symm_apply]
    exact homeomorphOfChartTransport_bandInterior c d c' d' F hc hd hcd hcd' a x
  have heLower : lowerCollar c d hcd a = G.symm ∘ lowerCollar c' d' hcd' a := by
    funext x
    apply G.injective
    change Hq (lowerCollar c d hcd a x) = Hq (Hq.symm (lowerCollar c' d' hcd' a x))
    rw [Hq.apply_symm_apply]
    exact homeomorphOfChartTransport_lowerCollar c d c' d' hcd hcd'
      F.toHomeomorph hc hd a x
  have heUpper : upperCollar c d hcd a = G.symm ∘ upperCollar c' d' hcd' a := by
    funext x
    apply G.injective
    change Hq (upperCollar c d hcd a x) = Hq (Hq.symm (upperCollar c' d' hcd' a x))
    rw [Hq.apply_symm_apply]
    exact homeomorphOfChartTransport_upperCollar c d c' d' hcd hcd'
      F.toHomeomorph hc hd a x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heCore]
    exact DifferentialGeometry.isLocalDiffeomorph_comp G.symm.isLocalDiffeomorph
      (DifferentialGeometry.isLocalDiffeomorph_comp hcore C.isLocalDiffeomorph)
  · rw [heBand]
    exact DifferentialGeometry.isLocalDiffeomorph_comp G.symm.isLocalDiffeomorph hband
  · intro z
    rw [heLower]
    exact (hlower z).comp (𝓡 3) _ (G.symm.isLocalDiffeomorph _)
  · intro z
    rw [heUpper]
    exact (hupper z).comp (𝓡 3) _ (G.symm.isLocalDiffeomorph _)

end DifferentialGeometry.Topology.ThreeManifold.SelfAttachment

set_option autoImplicit false
noncomputable section
open Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.SelfAttachment

variable {n : ℕ} {M N P Q : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold (𝓡 n) ∞ P]
  [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Q] [IsManifold (𝓡 n) ∞ Q]

theorem localDiffeomorph_orientation_of_comp_eq
    (f : M → P) (g : N → Q)
    (hf : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f)
    (hg : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ g)
    (F : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (G : Diffeomorph (𝓡 n) (𝓡 n) P Q ∞)
    (heq : (G : P → Q) ∘ f = g ∘ (F : M → N))
    (oM : ManifoldOrientation (𝓡 n) M n) (oN : ManifoldOrientation (𝓡 n) N n)
    (oP : ManifoldOrientation (𝓡 n) P n) (oQ : ManifoldOrientation (𝓡 n) Q n)
    (hF : F.preservesOrientation oM oN) (hG : G.preservesOrientation oP oQ)
    (hgO : ∀ x, Orientation.map (Fin n)
      (hg.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
        (oN.orientation x) = oQ.orientation (g x)) :
    ∀ x, Orientation.map (Fin n)
      (hf.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
        (oM.orientation x) = oP.orientation (f x) := by
  intro x
  let A := (hf.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  let B := (G.mfderivToContinuousLinearEquiv (by simp) (f x)).toLinearEquiv
  let C := (F.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  let D := (hg.mfderivToContinuousLinearEquiv (by simp) (F x)).toLinearEquiv
  have hlin : A.trans B = C.trans D := by
    apply LinearEquiv.ext
    intro v
    change mfderiv (𝓡 n) (𝓡 n) G (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) =
      mfderiv (𝓡 n) (𝓡 n) g (F x) (mfderiv (𝓡 n) (𝓡 n) F x v)
    rw [← mfderiv_comp_apply x (G.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _) v,
      ← mfderiv_comp_apply x (hg.mdifferentiable (by simp) _) (F.mdifferentiable (by simp) _) v]
    exact congrArg (fun k : M → Q => mfderiv (𝓡 n) (𝓡 n) k x v) heq
  change Orientation.map (Fin n) A (oM.orientation x) = oP.orientation (f x)
  apply (Orientation.map (Fin n) B).injective
  erw [DifferentialGeometry.Topology.Orientation.VectorBundle.map_orientation_trans_between, hlin,
    ← DifferentialGeometry.Topology.Orientation.VectorBundle.map_orientation_trans_between]
  have hFx : Orientation.map (Fin n) C (oM.orientation x) = oN.orientation (F x) := hF x
  erw [hFx]
  have hgx : Orientation.map (Fin n) D (oN.orientation (F x)) = oQ.orientation (g (F x)) :=
    hgO (F x)
  erw [hgx]
  have hGx : Orientation.map (Fin n) B (oP.orientation (f x)) = oQ.orientation (G (f x)) :=
    hG (f x)
  erw [hGx]
  congr 1
  exact (congrFun heq x).symm

end DifferentialGeometry.Topology.ThreeManifold.SelfAttachment

namespace DifferentialGeometry.Topology.ThreeManifold.SelfAttachment

abbrev CoreOrientationTransport.E3 := EuclideanSpace ℝ (Fin 3)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace CoreOrientationTransport.E3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace CoreOrientationTransport.E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  (c d : BallChart 3 (𝓡 3) M) (c' d' : BallChart 3 (𝓡 3) N)
  (F : Diffeomorph (𝓡 3) (𝓡 3) M N ∞)
  (hc : ∀ x ∈ Metric.closedBall (0 : CoreOrientationTransport.E3) 2, F (c.chart x) = c'.chart x)
  (hd : ∀ x ∈ Metric.closedBall (0 : CoreOrientationTransport.E3) 2, F (d.chart x) = d'.chart x)

theorem coreInteriorDiffeomorphOfChartTransport_preservesOrientation
    (oM : ManifoldOrientation (𝓡 3) M 3) (oN : ManifoldOrientation (𝓡 3) N 3)
    (hF : F.preservesOrientation oM oN) :
    (coreInteriorDiffeomorphOfChartTransport c d c' d' F hc hd).preservesOrientation
      (oM.restrictOpen (coreInterior c d)) (oN.restrictOpen (coreInterior c' d')) := by
  intro x
  let C := coreInteriorDiffeomorphOfChartTransport c d c' d' F hc hd
  have hder : (C.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv =
      (F.mfderivToContinuousLinearEquiv (by simp) x.val).toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    change mfderiv (𝓡 3) (𝓡 3) C x v = mfderiv (𝓡 3) (𝓡 3) F x.val v
    rw [← DifferentialGeometry.mfderiv_subtypeVal_comp C x]
    exact congrArg (fun L => L v)
      (DifferentialGeometry.mfderiv_restrict_open (I := 𝓡 3) (J := 𝓡 3)
        (F : M → N) (coreInterior c d) x)
  change Orientation.map (Fin 3) (C.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    (oM.orientation x.val) = oN.orientation (F x.val)
  rw [hder]
  exact hF x.val

variable
  (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (hcd' : Disjoint (c'.chart '' Metric.closedBall 0 2) (d'.chart '' Metric.closedBall 0 2))
  (a : Defs.Sphere (n := 3) ≃ₜ Defs.Sphere (n := 3))
  [ChartedSpace CoreOrientationTransport.E3 (Defs.Quotient c' d' hcd' a)] [IsManifold (𝓡 3) ∞ (Defs.Quotient c' d' hcd' a)]

theorem core_orientation_of_chart_transport
    (oM : ManifoldOrientation (𝓡 3) M 3) (oN : ManifoldOrientation (𝓡 3) N 3)
    (hF : F.preservesOrientation oM oN)
    (O' : ManifoldOrientation (𝓡 3) (Defs.Quotient c' d' hcd' a) 3)
    (hcore' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (coreInteriorInclusion c' d' hcd' a))
    (hcoreO' : ∀ x, Orientation.map (Fin 3)
      (hcore'.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
        (oN.orientation x.val) = O'.orientation (coreInteriorInclusion c' d' hcd' a x)) :
    let Hq := homeomorphOfChartTransport c d c' d' hcd hcd' F.toHomeomorph hc hd a
    let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := CoreOrientationTransport.E3) Hq
    let _ := DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback (I := 𝓡 3) (n := ∞) Hq
    let G := DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph (I := 𝓡 3) (n := ∞) Hq
    ∀ (O : ManifoldOrientation (𝓡 3) (Defs.Quotient c d hcd a) 3),
      G.preservesOrientation O O' →
      ∀ (hcore : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (coreInteriorInclusion c d hcd a)),
      ∀ x, Orientation.map (Fin 3)
        (hcore.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
          (oM.orientation x.val) = O.orientation (coreInteriorInclusion c d hcd a x) := by
  intro Hq _ _ G O hG hcore
  exact SelfAttachment.localDiffeomorph_orientation_of_comp_eq
    (coreInteriorInclusion c d hcd a) (coreInteriorInclusion c' d' hcd' a)
    hcore hcore' (coreInteriorDiffeomorphOfChartTransport c d c' d' F hc hd) G
    (funext (homeomorphOfChartTransport_coreInterior c d c' d' F hc hd hcd hcd' a))
    (oM.restrictOpen (coreInterior c d)) (oN.restrictOpen (coreInterior c' d')) O O'
    (coreInteriorDiffeomorphOfChartTransport_preservesOrientation c d c' d' F hc hd oM oN hF)
    hG hcoreO'

end DifferentialGeometry.Topology.ThreeManifold.SelfAttachment
