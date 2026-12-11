module

public import DifferentialGeometry.Geometry.Comparison.InjectivityRadius.Intrinsic
public import DifferentialGeometry.Geometry.Comparison.Volume.Ball.Basic
public import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Ball
public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBound
public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.FrameBound
public import DifferentialGeometry.Analysis.Integration.Measure.ENNRealRatio
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Multiplicity
public import DifferentialGeometry.Geometry.Exponential.VolumeDensity
public import DifferentialGeometry.Topology.LocalHomeomorph.LocalHomeomorphism
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.Pullback.CompleteMetricExtension
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.GaussLemma
public import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.Convexity
public import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.Fiber
public import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.LoopTransport
public import DifferentialGeometry.Geometry.Exponential.PathLifting
public import DifferentialGeometry.Geometry.Exponential.RadialPath
public import DifferentialGeometry.Geometry.Metric.Path.Homotopy
public import DifferentialGeometry.Geometry.Metric.Path.Reparametrization
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Convex.Contractible
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Basic.Nontrivial.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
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
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Order.Real
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular
import all DifferentialGeometry.Geometry.Exponential.Inverse.Radius

@[expose] public section

section

section

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius




open DifferentialGeometry.Geometry.Exponential DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

def intrinsicFiber
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p q : M) (r : Real) : Set E :=
  {u | u ∈ Metric.ball (0 : E) r ∧
    intrinsicFramedExp (I := I) g hEnorm p u = q}

theorem exists_fiber_inj
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    {p q : M} {R r₀ s : Real}
    (hqs :
      riemannianEDist I p q < ENNReal.ofReal s)
    (hfit : r₀ + s < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R)) :
    ∃ f :
        intrinsicFiber (I := I) g hEnorm p p r₀ →
          intrinsicFiber (I := I) g hEnorm p q (r₀ + s),
      Function.Injective f := by
  have hagree : NormalCoordinates.framedExpMap (I := I) g p =
      intrinsicFramedExp (I := I) g hEnorm p := by
    funext z
    rw [NormalCoordinates.framedExpMap_apply, Intrinsic.Framed.intrinsicFrame_apply, Intrinsic.expMap_eq_expMapIntrinsic g hEnorm p]
  have hdom : ∀ z ∈ Metric.ball (0 : E) R,
      NormalCoordinates.normalFrame (I := I) g p z ∈ expDomain (I := I) g p := by
    intro z _
    rw [Intrinsic.expDomain_eq_univ_of_completeSpace g hEnorm p]
    exact mem_univ _
  have hloc' : IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
      (NormalCoordinates.framedExpMap (I := I) g p) (Metric.ball (0 : E) R) := by
    rw [hagree]
    exact hloc
  have hd : riemannianEDistOf g p q < ENNReal.ofReal s := by
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm]
    exact hqs
  obtain ⟨f⟩ := NormalCoordinates.nonempty_embedding_fiber_framedExpMap g hd hfit hdom hloc'
  unfold intrinsicFiber
  rw [← hagree]
  exact ⟨f, f.injective⟩

theorem fiber_encard_le
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    {p q : M} {R r₀ s : Real}
    (hqs :
      riemannianEDist I p q < ENNReal.ofReal s)
    (hfit : r₀ + s < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R)) :
    (intrinsicFiber (I := I) g hEnorm p p r₀).encard ≤
      (intrinsicFiber (I := I) g hEnorm p q (r₀ + s)).encard := by
  obtain ⟨f, hf⟩ :=
    exists_fiber_inj (I := I) g hEnorm hqs hfit hloc
  exact (Function.Embedding.mk f hf).encard_le




end DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
end

end

section

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius




open DifferentialGeometry.Geometry.Exponential DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

structure IntrinsicFrameLift
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (γ : Real → M) (a b : Real) where
  toFun : Real → E
  contDiff : ContDiffOn Real 1 toFun (Set.Icc a b)
  start : toFun a = 0
  lifts :
    Set.EqOn
      ((intrinsicFramedExp (I := I) g hEnorm p) ∘ toFun)
      γ (Set.Icc a b)

namespace IntrinsicFrameLift

variable {g : SmoothRiemannianMetric I M}
  {hEnorm : ∀ (x : M) (v : TangentSpace I x),
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v))}
  {p : M} {γ : Real → M} {a b R : Real}

theorem norm_le_length
    (L : IntrinsicFrameLift (I := I) g hEnorm p γ a b)
    (hfin : Manifold.pathELength I γ a b ≠ ⊤)
    {t : Real} (ht : t ∈ Set.Icc a b) :
    ‖L.toFun t‖ ≤ (Manifold.pathELength I γ a b).toReal := by
  have hsub : Set.Icc a t ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc le_rfl ht.2
  have hrad :
      ENNReal.ofReal ‖L.toFun t‖ ≤
        Manifold.pathELength I
          ((intrinsicFramedExp (I := I) g hEnorm p) ∘ L.toFun) a t :=
    Intrinsic.intrinsicLift_norm_le (J := I) g hEnorm p ht.1 L.start
      (L.contDiff.mono hsub)
  have hlift :
      Manifold.pathELength I
          ((intrinsicFramedExp (I := I) g hEnorm p) ∘ L.toFun) a t =
        Manifold.pathELength I γ a t := by
    apply Manifold.pathELength_congr
    intro s hs
    exact L.lifts ⟨hs.1, hs.2.trans ht.2⟩
  have hmono :
      Manifold.pathELength I γ a t ≤
        Manifold.pathELength I γ a b :=
    Manifold.pathELength_mono le_rfl ht.2
  have hchain :
      ENNReal.ofReal ‖L.toFun t‖ ≤
        Manifold.pathELength I γ a b := by
    calc
      ENNReal.ofReal ‖L.toFun t‖
          ≤ Manifold.pathELength I
              ((intrinsicFramedExp (I := I) g hEnorm p) ∘ L.toFun) a t := hrad
      _ = Manifold.pathELength I γ a t := hlift
      _ ≤ Manifold.pathELength I γ a b := hmono
  have hreal :=
    (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).mpr hchain
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hreal

theorem norm_lt
    (L : IntrinsicFrameLift (I := I) g hEnorm p γ a b)
    (hR : 0 < R)
    (hlen :
      Manifold.pathELength I γ a b < ENNReal.ofReal R)
    {t : Real} (ht : t ∈ Set.Icc a b) :
    ‖L.toFun t‖ < R := by
  have hsub : Set.Icc a t ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc le_rfl ht.2
  have hrad :
      ENNReal.ofReal ‖L.toFun t‖ ≤
        Manifold.pathELength I
          ((intrinsicFramedExp (I := I) g hEnorm p) ∘ L.toFun) a t :=
    Intrinsic.intrinsicLift_norm_le (J := I) g hEnorm p ht.1 L.start
      (L.contDiff.mono hsub)
  have hlift :
      Manifold.pathELength I
          ((intrinsicFramedExp (I := I) g hEnorm p) ∘ L.toFun) a t =
        Manifold.pathELength I γ a t := by
    apply Manifold.pathELength_congr
    intro s hs
    exact L.lifts ⟨hs.1, hs.2.trans ht.2⟩
  have hmono :
      Manifold.pathELength I γ a t ≤
        Manifold.pathELength I γ a b :=
    Manifold.pathELength_mono le_rfl ht.2
  have hlt :
      ENNReal.ofReal ‖L.toFun t‖ < ENNReal.ofReal R := by
    calc
      ENNReal.ofReal ‖L.toFun t‖
          ≤ Manifold.pathELength I
              ((intrinsicFramedExp (I := I) g hEnorm p) ∘ L.toFun) a t := hrad
      _ = Manifold.pathELength I γ a t := hlift
      _ ≤ Manifold.pathELength I γ a b := hmono
      _ < ENNReal.ofReal R := hlen
  exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hlt

theorem maps_ball
    (L : IntrinsicFrameLift (I := I) g hEnorm p γ a b)
    (hR : 0 < R)
    (hlen :
      Manifold.pathELength I γ a b < ENNReal.ofReal R) :
    Set.MapsTo L.toFun (Set.Icc a b) (Metric.ball (0 : E) R) := by
  intro t ht
  simpa only [Metric.mem_ball, dist_zero_right] using L.norm_lt hR hlen ht

theorem eqOn
    (L L' : IntrinsicFrameLift (I := I) g hEnorm p γ a b)
    (hab : a ≤ b) (hR : 0 < R)
    (hlen :
      Manifold.pathELength I γ a b < ENNReal.ofReal R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R)) :
    Set.EqOn L.toFun L'.toFun (Set.Icc a b) := by
  let hL :
      isLiftOn
        (intrinsicFramedExp (I := I) g hEnorm p)
        γ (Metric.ball (0 : E) R) 0 a b L.toFun :=
    ⟨L.contDiff.continuousOn, L.start,
      fun t ht ↦ ⟨L.maps_ball hR hlen ht, L.lifts ht⟩⟩
  let hL' :
      isLiftOn
        (intrinsicFramedExp (I := I) g hEnorm p)
        γ (Metric.ball (0 : E) R) 0 a b L'.toFun :=
    ⟨L'.contDiff.continuousOn, L'.start,
      fun t ht ↦ ⟨L'.maps_ball hR hlen ht, L'.lifts ht⟩⟩
  exact hL.eqOn hab Metric.isOpen_ball hloc hL'

end IntrinsicFrameLift

theorem exists_intr_lift
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {γ : Real → M} {a b R : Real}
    (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(Real, Real) I 1 γ (Set.Icc a b))
    (hγa : γ a = p)
    (hlen :
      Manifold.pathELength I γ a b < ENNReal.ofReal R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R)) :
    Nonempty (IntrinsicFrameLift (I := I) g hEnorm p γ a b) := by
  have hagree : NormalCoordinates.framedExpMap (I := I) g p = intrinsicFramedExp (I := I) g hEnorm p := by
    funext z
    rw [NormalCoordinates.framedExpMap_apply, Intrinsic.Framed.intrinsicFrame_apply, Intrinsic.expMap_eq_expMapIntrinsic g hEnorm p]
  have hdom : ∀ z ∈ Metric.ball (0 : E) R,
      NormalCoordinates.normalFrame (I := I) g p z ∈ expDomain (I := I) g p := by
    intro z _
    rw [Intrinsic.expDomain_eq_univ_of_completeSpace g hEnorm p]
    exact mem_univ _
  have hloc' : IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
      (NormalCoordinates.framedExpMap (I := I) g p) (Metric.ball (0 : E) R) := by
    rw [hagree]
    exact hloc
  obtain ⟨η, hη⟩ := exists_isLiftOn_framedExpMap g hEnorm p hab hγ hγa hlen hdom hloc'
  rw [hagree] at hη
  exact ⟨{
    toFun := η
    contDiff := hη.contDiffOn hloc hγ
    start := hη.2.1
    lifts := fun t ht ↦ (hη.2.2 t ht).2 }⟩




end DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
end

end

section

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius




open DifferentialGeometry.Geometry.Exponential DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

section

variable {g : SmoothRiemannianMetric I M}
  {hEnorm : ∀ (x : M) (v : TangentSpace I x),
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v))}
  {L : ENNReal} {R : Real} {x y : M} {p q : Path x y}

theorem _root_.Path.LengthBoundedHomotopy.exists_lift_family
    (F : Path.LengthBoundedHomotopy (I := I) L p q)
    (hLR : L < ENNReal.ofReal R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm x)
        (Metric.ball (0 : E) R)) :
    ∃ lift :
        (t : unitInterval) →
          IntrinsicFrameLift (I := I) g hEnorm x
            (F.hom.eval t).extend 0 1,
      ∀ t : unitInterval,
        (lift t).toFun 1 = (lift 0).toFun 1 := by
  classical
  have hRenn : 0 < ENNReal.ofReal R :=
    lt_of_le_of_lt bot_le hLR
  have hR : 0 < R := ENNReal.ofReal_pos.mp hRenn
  have hlen (t : unitInterval) :
      Manifold.pathELength I (F.hom.eval t).extend 0 1 <
        ENNReal.ofReal R := by
    calc
      Manifold.pathELength I (F.hom.eval t).extend 0 1
          = Path.riemannianELength (I := I) (F.hom.eval t) := rfl
      _ ≤ L := F.length_le t
      _ < ENNReal.ofReal R := hLR
  have hstart (t : unitInterval) :
      (F.hom.eval t).extend 0 = x := by
    simp
  have hcd (t : unitInterval) :
      ContMDiffOn 𝓘(Real, Real) I 1
        (F.hom.eval t).extend (Set.Icc 0 1) :=
    (F.isContMDiffWithSittingInstants t).contMDiff.contMDiffOn
  have hex (t : unitInterval) :
      Nonempty
        (IntrinsicFrameLift (I := I) g hEnorm x
          (F.hom.eval t).extend 0 1) :=
    exists_intr_lift (I := I) g hEnorm x zero_le_one
      (hcd t) (hstart t) (hlen t) hloc
  let lift :
      (t : unitInterval) →
        IntrinsicFrameLift (I := I) g hEnorm x
          (F.hom.eval t).extend 0 1 :=
    fun t => Classical.choice (hex t)
  let U : Opens E := ⟨Metric.ball (0 : E) R, Metric.isOpen_ball⟩
  let expU : U → M :=
    fun z => intrinsicFramedExp (I := I) g hEnorm x z
  have hlocU :
      IsLocalDiffeomorph 𝓘(Real, E) I ∞ expU :=
    isLocalDiffeomorph_restrict_open U hloc
  let expUC : C(U, M) :=
    ⟨expU, continuous_iff_continuousAt.mpr fun z =>
      (hlocU z).contMDiffAt.continuousAt⟩
  let liftPath (t : unitInterval) : C(unitInterval, U) :=
    { toFun := fun s =>
        ⟨(lift t).toFun s,
          (lift t).maps_ball hR (hlen t) s.property⟩
      continuous_toFun := by
        have hcont :
            Continuous (fun s : unitInterval => (lift t).toFun s) := by
          exact continuousOn_iff_continuous_domRestrict.mp
            (lift t).contDiff.continuousOn
        exact hcont.subtype_mk _ }
  have hlifts (t s : unitInterval) :
      expUC (liftPath t s) = F.hom (t, s) := by
    change
      intrinsicFramedExp (I := I) g hEnorm x ((lift t).toFun s) =
        F.hom (t, s)
    have hh := (lift t).lifts s.property
    change
      intrinsicFramedExp (I := I) g hEnorm x ((lift t).toFun s) =
        (F.hom.eval t).extend s at hh
    calc
      _ = (F.hom.eval t).extend s := hh
      _ = (F.hom.eval t) s := Path.extend_extends' _ _
      _ = F.hom (t, s) := rfl
  have hzero (t : unitInterval) :
      liftPath t 0 = liftPath 0 0 := by
    apply Subtype.ext
    change (lift t).toFun 0 = (lift 0).toFun 0
    rw [(lift t).start, (lift 0).start]
  have hsep : IsSeparatedMap expUC :=
    T2Space.isSeparatedMap expUC
  have hend (t : unitInterval) :
      liftPath t 1 = liftPath 0 1 :=
    hlocU.isLocalHomeomorph.monodromy_theorem
      hsep F.hom liftPath hlifts hzero t
  refine ⟨lift, fun t => ?_⟩
  exact congrArg Subtype.val (hend t)

theorem _root_.Path.LengthBoundedHomotopy.lift_end_eq
    (F : Path.LengthBoundedHomotopy (I := I) L p q)
    (hLR : L < ENNReal.ofReal R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm x)
        (Metric.ball (0 : E) R))
    (P :
      IntrinsicFrameLift (I := I) g hEnorm x
        (F.hom.eval 0).extend 0 1)
    (Q :
      IntrinsicFrameLift (I := I) g hEnorm x
        (F.hom.eval 1).extend 0 1) :
    P.toFun 1 = Q.toFun 1 := by
  obtain ⟨lift, hend⟩ := F.exists_lift_family hLR hloc
  have hR : 0 < R := by
    apply ENNReal.ofReal_pos.mp
    exact lt_of_le_of_lt bot_le hLR
  have hlen (t : unitInterval) :
      Manifold.pathELength I (F.hom.eval t).extend 0 1 <
        ENNReal.ofReal R := by
    calc
      Manifold.pathELength I (F.hom.eval t).extend 0 1
          = Path.riemannianELength (I := I) (F.hom.eval t) := rfl
      _ ≤ L := F.length_le t
      _ < ENNReal.ofReal R := hLR
  have hP :
      Set.EqOn P.toFun (lift 0).toFun (Set.Icc 0 1) :=
    P.eqOn (lift 0) zero_le_one hR (hlen 0) hloc
  have hQ :
      Set.EqOn Q.toFun (lift 1).toFun (Set.Icc 0 1) :=
    Q.eqOn (lift 1) zero_le_one hR (hlen 1) hloc
  calc
    P.toFun 1 = (lift 0).toFun 1 := hP ⟨zero_le_one, le_rfl⟩
    _ = (lift 1).toFun 1 := (hend 1).symm
    _ = Q.toFun 1 := (hQ ⟨zero_le_one, le_rfl⟩).symm

end

namespace IntrinsicFrameLift

variable {g : SmoothRiemannianMetric I M}
  {hEnorm : ∀ (x : M) (v : TangentSpace I x),
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v))}
  {R : Real} {x y z : M}
  {p q : Path x y} {c : Path y z}

theorem append_mid_eq
    (A :
      IntrinsicFrameLift (I := I) g hEnorm x p.extend 0 1)
    (P :
      IntrinsicFrameLift (I := I) g hEnorm x (p.trans c).extend 0 1)
    (hR : 0 < R)
    (hp : Path.riemannianELength (I := I) p < ENNReal.ofReal R)
    (hpc : Path.riemannianELength (I := I) (p.trans c) < ENNReal.ofReal R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm x)
        (Metric.ball (0 : E) R)) :
    P.toFun (1 / 2) = A.toFun 1 := by
  exact isLiftOn.append_mid_eq Metric.isOpen_ball hloc
    ⟨A.contDiff.continuousOn, A.start,
      fun t ht => ⟨A.maps_ball hR hp ht, A.lifts ht⟩⟩
    ⟨P.contDiff.continuousOn, P.start,
      fun t ht => ⟨P.maps_ball hR hpc ht, P.lifts ht⟩⟩

theorem cancel_right
    (P :
      IntrinsicFrameLift (I := I) g hEnorm x (p.trans c).extend 0 1)
    (Q :
      IntrinsicFrameLift (I := I) g hEnorm x (q.trans c).extend 0 1)
    (hR : 0 < R)
    (hpc : Path.riemannianELength (I := I) (p.trans c) < ENNReal.ofReal R)
    (hqc : Path.riemannianELength (I := I) (q.trans c) < ENNReal.ofReal R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm x)
        (Metric.ball (0 : E) R))
    (hend : P.toFun 1 = Q.toFun 1) :
    P.toFun (1 / 2) = Q.toFun (1 / 2) := by
  exact isLiftOn.cancel_right Metric.isOpen_ball hloc
    ⟨P.contDiff.continuousOn, P.start,
      fun t ht => ⟨P.maps_ball hR hpc ht, P.lifts ht⟩⟩
    ⟨Q.contDiff.continuousOn, Q.start,
      fun t ht => ⟨Q.maps_ball hR hqc ht, Q.lifts ht⟩⟩ hend

theorem end_eq_of_append
    (A :
      IntrinsicFrameLift (I := I) g hEnorm x p.extend 0 1)
    (B :
      IntrinsicFrameLift (I := I) g hEnorm x q.extend 0 1)
    (P :
      IntrinsicFrameLift (I := I) g hEnorm x (p.trans c).extend 0 1)
    (Q :
      IntrinsicFrameLift (I := I) g hEnorm x (q.trans c).extend 0 1)
    (hR : 0 < R)
    (hp : Path.riemannianELength (I := I) p < ENNReal.ofReal R)
    (hq : Path.riemannianELength (I := I) q < ENNReal.ofReal R)
    (hpc : Path.riemannianELength (I := I) (p.trans c) < ENNReal.ofReal R)
    (hqc : Path.riemannianELength (I := I) (q.trans c) < ENNReal.ofReal R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm x)
        (Metric.ball (0 : E) R))
    (hend : P.toFun 1 = Q.toFun 1) :
    A.toFun 1 = B.toFun 1 := by
  calc
    A.toFun 1 = P.toFun (1 / 2) :=
      (append_mid_eq A P hR hp hpc hloc).symm
    _ = Q.toFun (1 / 2) :=
      P.cancel_right Q hR hpc hqc hloc hend
    _ = B.toFun 1 :=
      append_mid_eq B Q hR hq hqc hloc

end IntrinsicFrameLift

section

variable {g : SmoothRiemannianMetric I M}
  {hEnorm : ∀ (x : M) (v : TangentSpace I x),
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v))}
  {L : ENNReal} {R : Real} {x y : M} {p q : Path x y}

theorem _root_.Path.LengthBoundedHomotopy.lift_end_cancel
    {z : M} {c : Path y z}
    (F : Path.LengthBoundedHomotopy (I := I) L (p.trans c) (q.trans c))
    (hLR : L < ENNReal.ofReal R)
    (hpR : Path.riemannianELength (I := I) p < ENNReal.ofReal R)
    (hqR : Path.riemannianELength (I := I) q < ENNReal.ofReal R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm x)
        (Metric.ball (0 : E) R))
    (P : IntrinsicFrameLift (I := I) g hEnorm x p.extend 0 1)
    (Q : IntrinsicFrameLift (I := I) g hEnorm x q.extend 0 1) :
    P.toFun 1 = Q.toFun 1 := by
  obtain ⟨lift, hend⟩ := F.exists_lift_family hLR hloc
  let T :
      IntrinsicFrameLift (I := I) g hEnorm x
        (p.trans c).extend 0 1 := {
    toFun := (lift (0 : unitInterval)).toFun
    contDiff := (lift (0 : unitInterval)).contDiff
    start := (lift (0 : unitInterval)).start
    lifts := by
      simpa using (lift (0 : unitInterval)).lifts }
  let U :
      IntrinsicFrameLift (I := I) g hEnorm x
        (q.trans c).extend 0 1 := {
    toFun := (lift (1 : unitInterval)).toFun
    contDiff := (lift (1 : unitInterval)).contDiff
    start := (lift (1 : unitInterval)).start
    lifts := by
      simpa using (lift (1 : unitInterval)).lifts }
  have hR : 0 < R := by
    exact ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hLR)
  have hpc :
      Path.riemannianELength (I := I) (p.trans c) < ENNReal.ofReal R := by
    have hle :
        Path.riemannianELength (I := I) (p.trans c) ≤ L := by
      simpa using F.length_le (0 : unitInterval)
    exact hle.trans_lt hLR
  have hqc :
      Path.riemannianELength (I := I) (q.trans c) < ENNReal.ofReal R := by
    have hle :
        Path.riemannianELength (I := I) (q.trans c) ≤ L := by
      simpa using F.length_le (1 : unitInterval)
    exact hle.trans_lt hLR
  have hTU : T.toFun 1 = U.toFun 1 := by
    exact (hend (1 : unitInterval)).symm
  exact
    IntrinsicFrameLift.end_eq_of_append P Q T U hR hpR hqR hpc hqc
      hloc hTU

end




end DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
end

end

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius




open DifferentialGeometry.Geometry.Exponential DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

noncomputable def flatTime (t : Real) : Real :=
  Real.smoothTransition (3 * t - 1)

private theorem flatTime_zero : flatTime 0 = 0 := by
  rw [flatTime, Real.smoothTransition.zero_of_nonpos (by norm_num)]

private theorem flatTime_one : flatTime 1 = 1 := by
  rw [flatTime, Real.smoothTransition.one_of_one_le (by norm_num)]

private theorem flatTime_cd : ContDiff Real ∞ flatTime := by
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.mul contDiff_id |>.sub contDiff_const)

noncomputable def radialFlat
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : E) :
    Path p (intrinsicFramedExp (I := I) g hEnorm p u) where
  toFun t :=
    intrinsicFramedExp (I := I) g hEnorm p (flatTime t • u)
  continuous_toFun :=
    (Intrinsic.Framed.intrinsicFrame_smooth (I := I) g hEnorm p).continuous.comp
      (by
        exact
          (flatTime_cd.continuous.comp continuous_subtype_val).smul
            continuous_const)
  source' := by
    change intrinsicFramedExp (I := I) g hEnorm p (flatTime (0 : Real) • u) = p
    rw [flatTime_zero, zero_smul, Intrinsic.Framed.intrinsicFrame_zero]
  target' := by
    change
      intrinsicFramedExp (I := I) g hEnorm p (flatTime (1 : Real) • u) =
        intrinsicFramedExp (I := I) g hEnorm p u
    rw [flatTime_one, one_smul]

private theorem radialFlat_extend_eq_radialPath
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : E) :
    (radialFlat g hEnorm p u).extend =
      (fun t : ℝ => (radialPath g p (NormalCoordinates.normalFrame g p u) (by
        rw [Intrinsic.expDomain_eq_univ_of_completeSpace g hEnorm p]
        trivial)).withSittingInstants.extend t) := by
  have hco : (radialFlat g hEnorm p u : unitInterval → M) =
      (radialPath g p (NormalCoordinates.normalFrame g p u) (by
        rw [Intrinsic.expDomain_eq_univ_of_completeSpace g hEnorm p]
        trivial)).withSittingInstants := by
    funext t
    change intrinsicFramedExp g hEnorm p (flatTime t • u) =
      (radialPath g p (NormalCoordinates.normalFrame g p u) (by
        rw [Intrinsic.expDomain_eq_univ_of_completeSpace g hEnorm p]
        trivial)).withSittingInstants t
    simp only [Path.withSittingInstants, Path.coe_reparam, Function.comp_apply,
      radialPath_apply, flatTime, Intrinsic.Framed.intrinsicFrame_apply, map_smul,
      Intrinsic.expMap_eq_expMapIntrinsic g hEnorm p]
  exact congrArg (IccExtend zero_le_one) hco

theorem radialFlat_extend
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : E) :
    (radialFlat (I := I) g hEnorm p u).extend =
      fun t : Real =>
        intrinsicFramedExp (I := I) g hEnorm p (flatTime t • u) := by
  rw [radialFlat_extend_eq_radialPath, extend_radialPath_withSittingInstants]
  funext t
  simp only [flatTime, Intrinsic.Framed.intrinsicFrame_apply, map_smul, Intrinsic.expMap_eq_expMapIntrinsic g hEnorm p]

theorem radialFlat_flat
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : E) :
    Path.IsContMDiffWithSittingInstants (I := I) 1 (radialFlat (I := I) g hEnorm p u) := by
  have hc := (radialPath g p (NormalCoordinates.normalFrame g p u) (by
        rw [Intrinsic.expDomain_eq_univ_of_completeSpace g hEnorm p]
        trivial)).isContMDiffWithSittingInstants_withSittingInstants
    (contMDiffOn_extend_radialPath _ _ _ _)
  refine ⟨?_, ?_, ?_⟩
  · rw [radialFlat_extend_eq_radialPath]
    exact hc.contMDiff.of_le (by norm_num)
  · rw [radialFlat_extend_eq_radialPath]
    exact hc.eventuallyEq_zero
  · rw [radialFlat_extend_eq_radialPath]
    simpa only [Intrinsic.Framed.intrinsicFrame_apply, ← Intrinsic.expMap_eq_expMapIntrinsic g hEnorm p] using hc.eventuallyEq_one

theorem radialFlat_len
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : E) :
    Path.riemannianELength (I := I) (radialFlat (I := I) g hEnorm p u) =
      ENNReal.ofReal ‖u‖ := by
  rw [Path.riemannianELength, radialFlat_extend_eq_radialPath]
  change (radialPath g p (NormalCoordinates.normalFrame g p u) (by
        rw [Intrinsic.expDomain_eq_univ_of_completeSpace g hEnorm p]
        trivial)).withSittingInstants.riemannianELength (I := I) = ENNReal.ofReal ‖u‖
  rw [Path.riemannianELength_withSittingInstants _
      ((contMDiffOn_extend_radialPath _ _ _ _).mdifferentiableOn (by norm_num)),
    riemannianELength_radialPath g hEnorm, NormalCoordinates.normalFrame_sqrt]

noncomputable def radialFlatLift
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : E) :
    IntrinsicFrameLift (I := I) g hEnorm p
      (radialFlat (I := I) g hEnorm p u).extend 0 1 where
  toFun t := flatTime t • u
  contDiff := by
    apply ContDiff.contDiffOn
    exact (flatTime_cd.of_le (by norm_num)).smul contDiff_const
  start := by rw [flatTime_zero, zero_smul]
  lifts := by
    intro t _
    rw [radialFlat_extend]
    rfl

@[simp] theorem radialLift_one
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : E) :
    (radialFlatLift (I := I) g hEnorm p u).toFun 1 = u := by
  change flatTime (1 : Real) • u = u
  rw [flatTime_one, one_smul]




end DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
end

end

section

section

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius




open DifferentialGeometry.Geometry.Exponential DifferentialGeometry.Geometry.Geodesic.Equation DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.Pullback.instSigmaCompactSpaceSubtypeMemOpensIntrinsicPullBall

theorem exists_short_scale
    {R a K : Real} (h4aR : 4 * a < R)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2) :
    ∃ L : Real,
      2 * a < L ∧
      a + L < 3 * R / 4 ∧
      K * L ^ 2 < (Real.pi / 2) ^ 2 := by
  let cap : Real := 3 * R / 4 - a
  have h2aCap : 2 * a < cap := by
    dsimp only [cap]
    linarith
  have hcont :
      Continuous (fun L : Real => K * L ^ 2) :=
    continuous_const.mul (continuous_id.pow 2)
  have hcurv :
      ∀ᶠ L in 𝓝 (2 * a), K * L ^ 2 < (Real.pi / 2) ^ 2 :=
    hcont.continuousAt (Iio_mem_nhds hsmall)
  have hcurvGT :
      ∀ᶠ L in 𝓝[>] (2 * a), K * L ^ 2 < (Real.pi / 2) ^ 2 :=
    hcurv.filter_mono inf_le_left
  have hwindow :
      ∀ᶠ L in 𝓝[>] (2 * a), L ∈ Set.Ioo (2 * a) cap :=
    Ioo_mem_nhdsGT h2aCap
  obtain ⟨L, hcurvL, hL, hLcap⟩ :=
    (hcurvGT.and hwindow).exists
  refine ⟨L, hL, ?_, hcurvL⟩
  dsimp only [cap] at hLcap
  linarith

theorem intrinsicCore_min_regular
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    {pt q : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R}
    (hpt : pt ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a)
    (hq : q ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    let gExt := CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc
    letI : RiemannianBundle
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.inner, gExt.contMDiff.continuous, by intro z v w; rfl⟩
    letI : EMetricSpace E :=
      EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
    letI : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
    letI : UniformSpace E := PseudoEMetricSpace.toUniformSpace
    letI : CompleteSpace E :=
      (CheegerGromovTaylor.Pullback.intrinsicExt_complete (I := I) g hEnorm p hR hloc).complete
    let hExt : ∀ (z : E) (v : TangentSpace 𝓘(Real, E) z),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z v v)) :=
      fun z v =>
        DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := 𝓘(Real, E)) gExt z v
    let u :=
      Comparison.Convexity.minimizingVec (I := 𝓘(Real, E)) gExt hExt (pt : E) (q : E)
    ¬ ConjugatePoint.IsConjVec (I := 𝓘(Real, E)) gExt hExt (pt : E) (u : E) := by
  let gExt := CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc
  let : RiemannianBundle
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro z v w; rfl⟩
  let : EMetricSpace E :=
    EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
  let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E :=
    (CheegerGromovTaylor.Pullback.intrinsicExt_complete (I := I) g hEnorm p hR hloc).complete
  let hExt : ∀ (z : E) (v : TangentSpace 𝓘(Real, E) z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z v v)) :=
    fun z v =>
      DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := 𝓘(Real, E)) gExt z v
  let u :=
    Comparison.Convexity.minimizingVec (I := 𝓘(Real, E)) gExt hExt (pt : E) (q : E)
  change
    ¬ ConjugatePoint.IsConjVec
      (I := 𝓘(Real, E)) gExt hExt (pt : E) (u : E)
  obtain ⟨L, h2aL, hbudget, hsmallL⟩ :=
    exists_short_scale h4aR hsmall
  have ha : 0 ≤ a := (norm_nonneg (pt : E)).trans hpt
  have htwoa : 0 ≤ 2 * a := mul_nonneg zero_le_two ha
  have haInner : a ≤ 3 * R / 4 :=
    (le_add_of_nonneg_right (htwoa.trans h2aL.le)).trans hbudget.le
  have hdist :
      riemannianEDistOf (I := 𝓘(Real, E)) gExt (pt : E) (q : E) ≤
        ENNReal.ofReal (2 * a) :=
    CheegerGromovTaylor.Pullback.intrinsicExt_edist_le (I := I) g hEnorm p hR hloc hpt hq haInner
  have huL : Real.sqrt (gExt.inner (pt : E) u u) ≤ L := calc
    Real.sqrt (gExt.inner (pt : E) u u) =
        (riemannianEDistOf
          (I := 𝓘(Real, E)) gExt (pt : E) (q : E)).toReal :=
      Comparison.Convexity.minimizingVec_len (I := 𝓘(Real, E)) gExt hExt (pt : E) (q : E)
    _ ≤ 2 * a := ENNReal.toReal_le_of_le_ofReal htwoa hdist
    _ ≤ L := h2aL.le
  have hfence :
      ∀ t ∈ Set.Icc (0 : Real) 1,
        ‖CheegerGromovTaylor.Pullback.intrinsicExtLaunch (I := I) g hEnorm p hR hloc
          (pt : E) u t‖ < 3 * R / 4 :=
    CheegerGromovTaylor.Pullback.intrinsicExt_shortLaunch_fenced
      (I := I) g hEnorm p hR hloc hpt u huL hbudget
  have hnot :=
    CheegerGromovTaylor.Pullback.intrinsicExt_not_conj_of_shortLaunch
      (I := I) g hEnorm p hR hloc u hfence huL hK hRm hsmallL
  change
    ¬ ConjugatePoint.IsConjVec
      (I := 𝓘(Real, E)) gExt hExt (pt : E) (u : E) at hnot
  exact hnot

theorem intrinsicExt_minVec_mem
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R : Real} (hR : 0 < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    {pt q u : E} :
    let gExt := CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc
    letI : RiemannianBundle
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.inner, gExt.contMDiff.continuous, by intro z v w; rfl⟩
    letI : EMetricSpace E :=
      EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
    letI : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
    letI : UniformSpace E := PseudoEMetricSpace.toUniformSpace
    letI : CompleteSpace E :=
      (CheegerGromovTaylor.Pullback.intrinsicExt_complete (I := I) g hEnorm p hR hloc).complete
    let hExt : ∀ (z : E) (v : TangentSpace 𝓘(Real, E) z),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z v v)) :=
      fun z v =>
        DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := 𝓘(Real, E)) gExt z v
    ∀ (B : Inverse.Branch.ExponentialInverseBranch (I := 𝓘(Real, E)) gExt hExt pt),
      u ∈ B.hom.source →
      (∀ v : E,
        Intrinsic.Geodesic.expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt pt v = q →
        Real.sqrt (gExt.inner pt v v) =
          (riemannianEDist 𝓘(Real, E) pt q).toReal →
        v = u) →
      ∀ᶠ z in 𝓝 q,
        (Comparison.Convexity.minimizingVec (I := 𝓘(Real, E)) gExt hExt pt z : E) ∈
          B.hom.source := by
  let gExt := CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc
  let : RiemannianBundle
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro z v w; rfl⟩
  let : EMetricSpace E :=
    EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
  let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E :=
    (CheegerGromovTaylor.Pullback.intrinsicExt_complete (I := I) g hEnorm p hR hloc).complete
  let hExt : ∀ (z : E) (v : TangentSpace 𝓘(Real, E) z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z v v)) :=
    fun z v =>
      DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := 𝓘(Real, E)) gExt z v
  dsimp only
  intro B hu huniq
  exact tendsto_minimizingVec_of_unique gExt hExt huniq (B.hom.open_source.mem_nhds hu)

theorem branchEnergy_min_germ
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    {pt q : M} (B : Inverse.Branch.ExponentialInverseBranch (I := I) g hEnorm pt)
    (hmem :
      ∀ᶠ z in 𝓝 q,
        (Comparison.Convexity.minimizingVec (I := I) g hEnorm pt z : E) ∈
          B.hom.source) :
    Inverse.branchEnergy (I := I) g B =ᶠ[𝓝 q]
      (fun z =>
        (1 / 2 : Real) *
          (riemannianEDist I pt z).toReal ^ 2) := by
  exact Exponential.branchEnergy_min_germ g hEnorm B hmem

private theorem intrinsicExtMetric_eq_framedExpMap_pullback
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R : ℝ} (hR : 0 < R)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (z : E) (hz : ‖z‖ ≤ 3 * R / 4) (v w : E) :
    (CheegerGromovTaylor.Pullback.intrinsicExtMetric g hEnorm p hR hloc).inner z v w =
      g.inner (NormalCoordinates.framedExpMap g p z)
        (mfderiv 𝓘(ℝ, E) I (NormalCoordinates.framedExpMap g p) z v)
        (mfderiv 𝓘(ℝ, E) I (NormalCoordinates.framedExpMap g p) z w) := by
  have hagree : NormalCoordinates.framedExpMap g p = intrinsicFramedExp g hEnorm p := by
    funext y
    rw [NormalCoordinates.framedExpMap_apply, Intrinsic.Framed.intrinsicFrame_apply, Intrinsic.expMap_eq_expMapIntrinsic g hEnorm p]
  have hz' : z ∈ Metric.closedBall (0 : E) (3 * R / 4) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  rw [CheegerGromovTaylor.Pullback.intrinsicExt_inner g hEnorm p hR hloc hz' v w]
  rw [hagree]
  have h := CheegerGromovTaylor.Pullback.intrinsicPullMetric_inner g hEnorm p hloc
    ⟨z, CheegerGromovTaylor.Pullback.intrinsicClosed_subset R hR hz'⟩ v w
  simpa only [tangentSpaceModelContinuousLinearEquiv_symm_apply,
    Intrinsic.Framed.intrinsicFrameMetric_apply] using h

theorem intrinsicExt_radial_eq
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R : Real} (hR : 0 < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    {z : E} (hz : ‖z‖ < 3 * R / 4)
    {t : Real} (ht : t ∈ Set.Icc (0 : Real) 1) :
    CheegerGromovTaylor.Pullback.intrinsicExtLaunch (I := I) g hEnorm p hR hloc (0 : E) z t =
      t • z := by
  exact NormalCoordinates.intrinsicGeodesic_zero_eq_smul_of_pullback_extension g p (CheegerGromovTaylor.Pullback.intrinsicExtMetric g hEnorm p hR hloc)
    (CheegerGromovTaylor.Pullback.intrinsicExt_complete g hEnorm p hR hloc) (B := 3 * R / 4)
    (fun z _ => by
      rw [Intrinsic.expDomain_eq_univ_of_completeSpace g hEnorm p]
      exact mem_univ _) (intrinsicExtMetric_eq_framedExpMap_pullback g hEnorm p hR hloc)
    (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz)

theorem intrinsicExt_exp_zero
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R : Real} (hR : 0 < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    {z : E} (hz : ‖z‖ < 3 * R / 4) :
    CheegerGromovTaylor.Pullback.intrinsicExtLaunch (I := I) g hEnorm p hR hloc (0 : E) z 1 = z := by
  simpa only [one_smul] using
    intrinsicExt_radial_eq (I := I) g hEnorm p hR hloc hz
      (t := (1 : Real)) ⟨zero_le_one, le_rfl⟩

private noncomputable def intrinsicOriginHom {R : Real} :
    PartialDiffeomorph 𝓘(Real, E) 𝓘(Real, E) E E ∞ where
  toPartialEquiv :=
    PartialEquiv.ofSet (Metric.ball (0 : E) (3 * R / 4))
  open_source := Metric.isOpen_ball
  open_target := Metric.isOpen_ball
  contMDiffOn_toFun := contMDiff_id.contMDiffOn
  contMDiffOn_invFun := contMDiff_id.contMDiffOn

section OriginEnergy

variable
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R : Real} (hR : 0 < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))

theorem intrinsicExt_inner_zero (v w : E) :
    (CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc).inner (0 : E) v w =
      Inner.inner Real v w := by
  have hzero :
      (0 : E) ∈ Metric.closedBall (0 : E) (3 * R / 4) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_zero]
    linarith
  rw [CheegerGromovTaylor.Pullback.intrinsicExt_inner (I := I) g hEnorm p hR hloc hzero]
  have hinner := CheegerGromovTaylor.Pullback.intrinsicPullMetric_inner (I := I) g hEnorm p hloc
    ⟨(0 : E), CheegerGromovTaylor.Pullback.intrinsicClosed_subset (E := E) R hR hzero⟩ v w
  have hinner' :
      (CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc).inner
          ⟨(0 : E), CheegerGromovTaylor.Pullback.intrinsicClosed_subset (E := E) R hR hzero⟩ v w =
        innerSL Real v w := by
    with_unfolding_all
      simpa only [Intrinsic.Framed.intrinsicFrameMetric_zero,
        tangentSpaceModelContinuousLinearEquiv_symm_apply] using hinner
  exact hinner'.trans (innerSL_apply_apply Real v w)

theorem intrinsicOrigin_energy (z : E) :
    (1 / 2 : Real) *
        (CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc).inner (0 : E) z z =
      (1 / 2 : Real) * ‖z‖ ^ 2 := by
  rw [intrinsicExt_inner_zero (I := I) g hEnorm p hR hloc,
    real_inner_self_eq_norm_sq]

theorem intrinsicOrigin_hess_zero
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R : Real} (hR : 0 < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (Y : E) :
    hessFun (I := 𝓘(Real, E))
        (CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc)
        (fun y : E => (1 / 2 : Real) * ‖y‖ ^ 2) 0 Y Y =
      ‖Y‖ ^ 2 := by
  let gExt := CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc
  let hcomplete := CheegerGromovTaylor.Pullback.intrinsicExt_complete (I := I) g hEnorm p hR hloc
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.toRiemannianMetric⟩
  let (x : E) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let (x : E) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let : ∀ x : E, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
  let : IsRiemannianManifold 𝓘(ℝ, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E := hcomplete.complete
  let hExt : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm gExt :=
    fun x v => DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm gExt x v
  let β : Inverse.Branch.ExponentialInverseBranch gExt hExt (0 : E) :=
    { hom := intrinsicOriginHom (E := E) (R := R)
      hom_eq := by
        intro z hz
        have hz' : ‖z‖ < 3 * R / 4 := by
          simpa only [intrinsicOriginHom, PartialEquiv.ofSet_source,
            Metric.mem_ball, dist_zero_right] using hz
        change Intrinsic.Geodesic.intrinsicGeodesic gExt hExt (0 : E) z 1 = z
        exact intrinsicExt_exp_zero g hEnorm p hR hloc hz' }
  have hzero : (0 : E) ∈ β.hom.source := by
    change (0 : E) ∈ Metric.ball (0 : E) (3 * R / 4)
    exact Metric.mem_ball_self (by positivity)
  have henergy : Inverse.branchEnergy gExt β = fun z : E => (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    funext z
    exact intrinsicOrigin_energy g hEnorm p hR hloc z
  have h := Variation.branchEnergy_hess_zero gExt hExt (0 : E) β hzero Y Y
  rw [henergy] at h
  exact h.trans (by
    rw [intrinsicExt_inner_zero g hEnorm p hR hloc, real_inner_self_eq_norm_sq])

theorem intrinsicOrigin_hess_pos
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R K L : Real} (hR : 0 < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (hsmall : K * L ^ 2 < (Real.pi / 2) ^ 2)
    {z Y : E} (hz : ‖z‖ < 3 * R / 4) (hzL : ‖z‖ ≤ L)
    (hz0 : z ≠ 0) (hY : Y ≠ 0) :
    0 <
      hessFun (I := 𝓘(Real, E))
        (CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc)
        (fun y : E => (1 / 2 : Real) * ‖y‖ ^ 2) z Y Y := by
  apply Comparison.Hessian.hess_half_norm_sq_pos_of_curvature_le g p (CheegerGromovTaylor.Pullback.intrinsicExtMetric g hEnorm p hR hloc)
    (CheegerGromovTaylor.Pullback.intrinsicExt_complete g hEnorm p hR hloc) (B := 3 * R / 4)
    (fun z _ => by
      rw [Intrinsic.expDomain_eq_univ_of_completeSpace g hEnorm p]
      exact mem_univ _) (intrinsicExtMetric_eq_framedExpMap_pullback g hEnorm p hR hloc)
    (fun z hz v w =>
      CheegerGromovTaylor.Pullback.intrinsicExtMetric_riemannOp_inner_le g hEnorm p hR hloc hz (hRm z hz) v w) hz ?_ Y hY
  exact (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_pos_iff.mpr hz0).le
      ((norm_nonneg z).trans hzL)).mpr hzL) hK).trans_lt hsmall

theorem intrinsicOrigin_hess_all
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R K L : Real} (hR : 0 < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (hsmall : K * L ^ 2 < (Real.pi / 2) ^ 2)
    {z Y : E} (hz : ‖z‖ < 3 * R / 4) (hzL : ‖z‖ ≤ L)
    (hY : Y ≠ 0) :
    0 <
      hessFun (I := 𝓘(Real, E))
        (CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc)
        (fun y : E => (1 / 2 : Real) * ‖y‖ ^ 2) z Y Y := by
  by_cases hz0 : z = 0
  · subst z
    rw [intrinsicOrigin_hess_zero (I := I) g hEnorm p hR hloc Y]
    exact sq_pos_of_pos (norm_pos_iff.mpr hY)
  · exact
      intrinsicOrigin_hess_pos (I := I) g hEnorm p hR hloc
        hK hRm hsmall hz hzL hz0 hY

theorem intrinsicOrigin_strict
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R K L : Real} (hR : 0 < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (hsmall : K * L ^ 2 < (Real.pi / 2) ^ 2)
    {γ : Real → E} (hγ : ContMDiff 𝓘(Real, Real) 𝓘(Real, E) ∞ γ)
    {D : Set Real}
    (hgeo :
      IsGeodesicOn (I := 𝓘(Real, E))
        (CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc) γ
        (interior D))
    (hD : Convex Real D)
    (hfence : ∀ t ∈ interior D, ‖γ t‖ < 3 * R / 4)
    (hbound : ∀ t ∈ interior D, ‖γ t‖ ≤ L)
    (hvel : ∀ t ∈ interior D,
      (mfderiv 𝓘(Real, Real) 𝓘(Real, E) γ t (1 : Real) : E) ≠ 0) :
    StrictConvexOn Real D
      ((fun y : E => (1 / 2 : Real) * ‖y‖ ^ 2) ∘ γ) := by
  apply Comparison.Hessian.strictConvexOn_half_norm_sq_of_curvature_le g p (CheegerGromovTaylor.Pullback.intrinsicExtMetric g hEnorm p hR hloc)
    (CheegerGromovTaylor.Pullback.intrinsicExt_complete g hEnorm p hR hloc) (B := 3 * R / 4)
    (fun z _ => by
      rw [Intrinsic.expDomain_eq_univ_of_completeSpace g hEnorm p]
      exact mem_univ _) (intrinsicExtMetric_eq_framedExpMap_pullback g hEnorm p hR hloc)
    (fun z hz v w =>
      CheegerGromovTaylor.Pullback.intrinsicExtMetric_riemannOp_inner_le g hEnorm p hR hloc hz (hRm z hz) v w) hγ hgeo hD hfence ?_ hvel
  intro t ht
  exact (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hbound t ht))).mpr
      (hbound t ht)) hK).trans_lt hsmall

theorem intrinsicExtendedGeodesic_stays_in_ball
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R a K L : Real} (hR : 0 < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (hsmall : K * L ^ 2 < (Real.pi / 2) ^ 2)
    (h2aL : 2 * a < L) (hbudget : a + L < 3 * R / 4)
    {x y : E} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a)
    (v : TangentSpace 𝓘(Real, E) x)
    (hv :
      Real.sqrt
          ((CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc).inner x v v) ≤
        L)
    (hend : CheegerGromovTaylor.Pullback.intrinsicExtLaunch (I := I) g hEnorm p hR hloc x v 1 = y) :
    ∀ t ∈ Set.Icc (0 : Real) 1,
      ‖CheegerGromovTaylor.Pullback.intrinsicExtLaunch (I := I) g hEnorm p hR hloc x v t‖ ≤ a := by
  have ha : 0 ≤ a := (norm_nonneg x).trans hx
  have hL : 0 ≤ L := (Real.sqrt_nonneg _).trans hv
  have hbound : a + L / 2 ≤ L := by linarith
  apply NormalCoordinates.norm_intrinsicGeodesic_le_of_pullback_extension g p (CheegerGromovTaylor.Pullback.intrinsicExtMetric g hEnorm p hR hloc)
    (CheegerGromovTaylor.Pullback.intrinsicExt_complete g hEnorm p hR hloc) (B := 3 * R / 4)
    (fun z _ => by
      rw [Intrinsic.expDomain_eq_univ_of_completeSpace g hEnorm p]
      exact mem_univ _) (intrinsicExtMetric_eq_framedExpMap_pullback g hEnorm p hR hloc)
    (fun z hz v w =>
      CheegerGromovTaylor.Pullback.intrinsicExtMetric_riemannOp_inner_le g hEnorm p hR hloc hz (hRm z hz) v w) hbudget ?_ hx hy v hv hend
  exact (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (by positivity) hL).mpr hbound) hK).trans_lt hsmall

theorem intrinsicOrigin_no_return
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R K L T : Real} (hR : 0 < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (hsmall : K * L ^ 2 < (Real.pi / 2) ^ 2)
    (hT : 0 < T)
    {γ : Real → E} (hγ : ContMDiff 𝓘(Real, Real) 𝓘(Real, E) ∞ γ)
    (hgeo :
      IsGeodesicOn (I := 𝓘(Real, E))
        (CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc) γ
        (Set.Ioo (0 : Real) (2 * T)))
    (hfence :
      ∀ t ∈ Set.Ioo (0 : Real) (2 * T), ‖γ t‖ < 3 * R / 4)
    (hbound : ∀ t ∈ Set.Ioo (0 : Real) (2 * T), ‖γ t‖ ≤ L)
    (hvel : ∀ t ∈ Set.Ioo (0 : Real) (2 * T),
      (mfderiv 𝓘(Real, Real) 𝓘(Real, E) γ t (1 : Real) : E) ≠ 0)
    (h0T : γ 0 = γ T) (hT2 : γ T = γ (2 * T)) :
    False := by
  have hstrict :=
    intrinsicOrigin_strict (I := I) g hEnorm p hR hloc hK hRm hsmall
      hγ (D := Set.Icc (0 : Real) (2 * T))
      (by simpa only [interior_Icc] using hgeo)
      (convex_Icc (0 : Real) (2 * T))
      (by simpa only [interior_Icc] using hfence)
      (by simpa only [interior_Icc] using hbound)
      (by simpa only [interior_Icc] using hvel)
  have h2T : 0 < 2 * T := mul_pos (by norm_num) hT
  have hlt :
      (((fun y : E => (1 / 2 : Real) * ‖y‖ ^ 2) ∘ γ)
          ((1 / 2 : Real) • (0 : Real) +
            (1 / 2 : Real) • (2 * T))) <
        (1 / 2 : Real) •
            (((fun y : E => (1 / 2 : Real) * ‖y‖ ^ 2) ∘ γ) 0) +
          (1 / 2 : Real) •
            (((fun y : E => (1 / 2 : Real) * ‖y‖ ^ 2) ∘ γ) (2 * T)) := by
    exact hstrict.2
      ⟨le_rfl, h2T.le⟩ ⟨h2T.le, le_rfl⟩
      (ne_of_lt h2T) (by norm_num) (by norm_num) (by norm_num)
  have hmid :
      (1 / 2 : Real) • (0 : Real) +
          (1 / 2 : Real) • (2 * T) = T := by
    simp only [smul_eq_mul]
    ring
  rw [hmid] at hlt
  simp only [Function.comp_apply, smul_eq_mul] at hlt
  rw [h0T, ← hT2] at hlt
  linarith

theorem intrinsicCore_short_inj
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R a K L : Real} (hR : 0 < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (hsmall : K * L ^ 2 < (Real.pi / 2) ^ 2)
    (h2aL : 2 * a < L) (hbudget : a + L < 3 * R / 4)
    {x y u v : E} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a)
    (huL :
      Real.sqrt
          ((CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc).inner x u u) <
        L)
    (hvL :
      Real.sqrt
          ((CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc).inner x v v) <
        L)
    (huEnd : CheegerGromovTaylor.Pullback.intrinsicExtLaunch (I := I) g hEnorm p hR hloc x u 1 = y)
    (hvEnd : CheegerGromovTaylor.Pullback.intrinsicExtLaunch (I := I) g hEnorm p hR hloc x v 1 = y) :
    u = v := by
  exact NormalCoordinates.intrinsicGeodesic_initial_velocity_eq_of_pullback_extension g p (CheegerGromovTaylor.Pullback.intrinsicExtMetric g hEnorm p hR hloc)
    (CheegerGromovTaylor.Pullback.intrinsicExt_complete g hEnorm p hR hloc) (B := 3 * R / 4)
    (fun z _ => by
      rw [Intrinsic.expDomain_eq_univ_of_completeSpace g hEnorm p]
      exact mem_univ _) (intrinsicExtMetric_eq_framedExpMap_pullback g hEnorm p hR hloc)
    (fun z hz v w =>
      CheegerGromovTaylor.Pullback.intrinsicExtMetric_riemannOp_inner_le g hEnorm p hR hloc hz (hRm z hz) v w) hbudget h2aL hsmall x y u v hx hy huL hvL huEnd hvEnd

end OriginEnergy




end DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius

end

end

set_option autoImplicit false

noncomputable section

open Bundle Manifold Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius




open DifferentialGeometry.Geometry.Exponential DifferentialGeometry.Geometry.Geodesic.Equation DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.Pullback.instSigmaCompactSpaceSubtypeMemOpensIntrinsicPullBall

theorem intrinsicCore_minimizingVec_regular_unique
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    {pt q : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R}
    (hpt : pt ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a)
    (hq : q ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    let gExt := CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc
    letI : RiemannianBundle
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.inner, gExt.contMDiff.continuous, by intro z v w; rfl⟩
    letI : EMetricSpace E :=
      EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
    letI : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
    letI : UniformSpace E := PseudoEMetricSpace.toUniformSpace
    letI : CompleteSpace E :=
      (CheegerGromovTaylor.Pullback.intrinsicExt_complete (I := I) g hEnorm p hR hloc).complete
    let hExt : ∀ (z : E) (v : TangentSpace 𝓘(Real, E) z),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z v v)) :=
      fun z v =>
        DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := 𝓘(Real, E)) gExt z v
    let u :=
      Comparison.Convexity.minimizingVec (I := 𝓘(Real, E)) gExt hExt (pt : E) (q : E)
    (¬ ConjugatePoint.IsConjVec (I := 𝓘(Real, E)) gExt hExt (pt : E) (u : E)) ∧
      ∀ v : E,
        Intrinsic.Geodesic.expMapIntrinsic
            (I := 𝓘(Real, E)) gExt hExt (pt : E) v = (q : E) →
        Real.sqrt (gExt.inner (pt : E) v v) =
          (riemannianEDistOf
            (I := 𝓘(Real, E)) gExt (pt : E) (q : E)).toReal →
        v = u := by
  let gExt := CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc
  let : RiemannianBundle
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.toRiemannianMetric⟩
  let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro z v w; rfl⟩
  let : EMetricSpace E :=
    EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
  let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E :=
    (CheegerGromovTaylor.Pullback.intrinsicExt_complete (I := I) g hEnorm p hR hloc).complete
  let hExt : ∀ (z : E) (v : TangentSpace 𝓘(Real, E) z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z v v)) :=
    fun z v =>
      DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := 𝓘(Real, E)) gExt z v
  let u :=
    Comparison.Convexity.minimizingVec (I := 𝓘(Real, E)) gExt hExt (pt : E) (q : E)
  dsimp only
  constructor
  · simpa only [gExt, hExt, u] using
      intrinsicCore_min_regular
        (I := I) g hEnorm p hR h4aR hloc hK hsmall hRm hpt hq
  · intro v hvEnd hvMin
    obtain ⟨L, h2aL, hbudget, hsmallL⟩ :=
      exists_short_scale h4aR hsmall
    have ha : 0 ≤ a := (norm_nonneg (pt : E)).trans hpt
    have haInner : a ≤ 3 * R / 4 := by linarith
    have hdist :
        riemannianEDistOf
            (I := 𝓘(Real, E)) gExt (pt : E) (q : E) ≤
          ENNReal.ofReal (2 * a) :=
      CheegerGromovTaylor.Pullback.intrinsicExt_edist_le (I := I) g hEnorm p hR hloc hpt hq haInner
    have hdistReal :
        (riemannianEDistOf
          (I := 𝓘(Real, E)) gExt (pt : E) (q : E)).toReal ≤
            2 * a :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num) ha) hdist
    have huMin :
        Real.sqrt (gExt.inner (pt : E) u u) =
          (riemannianEDistOf
            (I := 𝓘(Real, E)) gExt (pt : E) (q : E)).toReal := by
      simpa only [riemannianEDistOf] using
        Comparison.Convexity.minimizingVec_len
          (I := 𝓘(Real, E)) gExt hExt (pt : E) (q : E)
    have huL : Real.sqrt (gExt.inner (pt : E) u u) < L := by
      rw [huMin]
      exact hdistReal.trans_lt h2aL
    have hvL : Real.sqrt (gExt.inner (pt : E) v v) < L := by
      rw [hvMin]
      exact hdistReal.trans_lt h2aL
    have huEnd :
        CheegerGromovTaylor.Pullback.intrinsicExtLaunch (I := I) g hEnorm p hR hloc
            (pt : E) u 1 = (q : E) := by
      with_unfolding_all
        exact (Intrinsic.Geodesic.expMapIntrinsic_def
          (I := 𝓘(Real, E)) gExt hExt (pt : E) u).symm.trans
            (Comparison.Convexity.minimizingVec_exp
              (I := 𝓘(Real, E)) gExt hExt (pt : E) (q : E))
    have hvEnd' :
        CheegerGromovTaylor.Pullback.intrinsicExtLaunch (I := I) g hEnorm p hR hloc
            (pt : E) v 1 = (q : E) := by
      with_unfolding_all
        exact (Intrinsic.Geodesic.expMapIntrinsic_def
          (I := 𝓘(Real, E)) gExt hExt (pt : E) v).symm.trans hvEnd
    exact (intrinsicCore_short_inj
      (I := I) g hEnorm p hR hloc hRm hsmallL h2aL hbudget
        (x := (pt : E)) (y := (q : E)) (u := u) (v := v)
        hpt hq huL hvL huEnd hvEnd').symm

theorem intrinsicCore_dist_germ
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    {pt q : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R}
    (hpt : pt ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a)
    (hq : q ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    let gExt := CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc
    letI : RiemannianBundle
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
      ⟨gExt.inner, gExt.contMDiff.continuous, by intro z v w; rfl⟩
    letI : EMetricSpace E :=
      EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
    letI : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
    letI : UniformSpace E := PseudoEMetricSpace.toUniformSpace
    letI : CompleteSpace E :=
      (CheegerGromovTaylor.Pullback.intrinsicExt_complete (I := I) g hEnorm p hR hloc).complete
    let hExt : ∀ (z : E) (v : TangentSpace 𝓘(Real, E) z),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z v v)) :=
      fun z v =>
        DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := 𝓘(Real, E)) gExt z v
    let u :=
      Comparison.Convexity.minimizingVec (I := 𝓘(Real, E)) gExt hExt (pt : E) (q : E)
    ∃ B : Inverse.Branch.ExponentialInverseBranch (I := 𝓘(Real, E)) gExt hExt (pt : E),
      (u : E) ∈ B.hom.source ∧
      Inverse.branchEnergy (I := 𝓘(Real, E)) gExt B =ᶠ[𝓝 (q : E)]
        (fun z =>
          (1 / 2 : Real) *
            (riemannianEDistOf
              (I := 𝓘(Real, E)) gExt (pt : E) z).toReal ^ 2) := by
  let gExt := CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc
  let : RiemannianBundle
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.toRiemannianMetric⟩
  let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro z v w; rfl⟩
  let : EMetricSpace E :=
    EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
  let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E :=
    (CheegerGromovTaylor.Pullback.intrinsicExt_complete (I := I) g hEnorm p hR hloc).complete
  let hExt : ∀ (z : E) (v : TangentSpace 𝓘(Real, E) z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z v v)) :=
    fun z v =>
      DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := 𝓘(Real, E)) gExt z v
  let u :=
    Comparison.Convexity.minimizingVec (I := 𝓘(Real, E)) gExt hExt (pt : E) (q : E)
  change ∃ B : Inverse.Branch.ExponentialInverseBranch (I := 𝓘(Real, E)) gExt hExt (pt : E),
      (u : E) ∈ B.hom.source ∧
      Inverse.branchEnergy (I := 𝓘(Real, E)) gExt B =ᶠ[𝓝 (q : E)]
        (fun z =>
          (1 / 2 : Real) *
            (riemannianEDistOf
              (I := 𝓘(Real, E)) gExt (pt : E) z).toReal ^ 2)
  have hru :=
    intrinsicCore_minimizingVec_regular_unique
      (I := I) g hEnorm p hR h4aR hloc hK hsmall hRm hpt hq
  change
    (¬ ConjugatePoint.IsConjVec
      (I := 𝓘(Real, E)) gExt hExt (pt : E) (u : E)) ∧
      ∀ v : E,
        Intrinsic.Geodesic.expMapIntrinsic
            (I := 𝓘(Real, E)) gExt hExt (pt : E) v = (q : E) →
        Real.sqrt (gExt.inner (pt : E) v v) =
          (riemannianEDistOf
            (I := 𝓘(Real, E)) gExt (pt : E) (q : E)).toReal →
        v = u at hru
  obtain ⟨B, huB⟩ :=
    Inverse.branch_of_not_conj
      (I := 𝓘(Real, E)) gExt hExt hru.1
  have huniq :
      ∀ v : E,
        Intrinsic.Geodesic.expMapIntrinsic
            (I := 𝓘(Real, E)) gExt hExt (pt : E) v = (q : E) →
        Real.sqrt (gExt.inner (pt : E) v v) =
          (riemannianEDist 𝓘(Real, E) (pt : E) (q : E)).toReal →
        v = u := by
    intro v hv hlen
    apply hru.2 v hv
    simpa only [riemannianEDistOf] using hlen
  have hmem :=
    intrinsicExt_minVec_mem
      (I := I) g hEnorm p hR hloc
        (pt := (pt : E)) (q := (q : E)) (u := u) B huB huniq
  refine ⟨B, huB, ?_⟩
  have hgerm :=
    branchEnergy_min_germ
      (I := 𝓘(Real, E)) gExt hExt B hmem
  simpa only [riemannianEDistOf] using hgerm




end DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius

end

end

set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius




open DifferentialGeometry.Geometry.Exponential DifferentialGeometry.Geometry.Geodesic.Equation DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.Pullback.instSigmaCompactSpaceSubtypeMemOpensIntrinsicPullBall

private theorem branchEnergy_inf
    {g : SmoothRiemannianMetric I M}
    {hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w))}
    {p : M} (B : Inverse.Branch.ExponentialInverseBranch (I := I) g hEnorm p) :
    ContMDiffOn I 𝓘(Real, Real) ∞
      (Inverse.branchEnergy (I := I) g B) B.dom := by
  let gp : E →L[Real] E →L[Real] Real := g.inner p
  have hgp : ContMDiffOn I
      𝓘(Real, E →L[Real] E →L[Real] Real) ∞
      (fun _ : M => gp) B.dom :=
    contMDiffOn_const
  have hinv : ContMDiffOn I 𝓘(Real, E) ∞ B.inv B.dom :=
    B.inv_contMDiffOn
  have hinner : ContMDiffOn I 𝓘(Real, Real) ∞
      (fun z : M => g.inner p (B.inv z) (B.inv z)) B.dom := by
    with_unfolding_all exact (hgp.clm_apply hinv).clm_apply hinv
  with_unfolding_all exact contMDiffOn_const.mul hinner

def intrinsicCoreJensenMinProp
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R a : Real} (hR : 0 < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R)) : Prop :=
    let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
    letI : RiemannianBundle
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
    letI : ConnectedSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
      Subtype.connectedSpace (isConnected_ball hR)
    letI : MetricSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
      HopfRinow.riemMetricSpace
        (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    ∃ join :
        CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R →
        CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R →
        Real → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R,
      (∀ x ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a,
      ∀ y ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a,
        ContMDiff 𝓘(Real, Real) 𝓘(Real, E) ∞ (join x y) ∧
        IsGeodesicOn (I := 𝓘(Real, E))
          (CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc)
          (join x y) (Set.Icc (0 : Real) 1) ∧
        join x y 0 = x ∧ join x y 1 = y ∧
        (∀ t ∈ Set.Icc (0 : Real) 1,
          ‖((join x y t : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) : E)‖ <
            3 * R / 4) ∧
        Set.EqOn
          (fun t => ((join x y t : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) : E))
          (CheegerGromovTaylor.Pullback.intrinsicExtJoin (I := I) g hEnorm p hR hloc (x : E) (y : E))
          (Set.Icc (0 : Real) 1) ∧
        ∀ t ∈ Set.Icc (0 : Real) 1,
          join x y t ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) ∧
        ∀ pt ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a,
          CenterOfMass.StrictMidJensenOn join
            (CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) (CenterOfMass.halfSqDist pt)

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem intrinsicCore_jensen_min
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K) :
    intrinsicCoreJensenMinProp (I := I) g hEnorm p (a := a) hR hloc := by
  classical
  let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
  let : ConnectedSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
    Subtype.connectedSpace (isConnected_ball hR)
  let : MetricSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
    HopfRinow.riemMetricSpace
      (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
  dsimp only [intrinsicCoreJensenMinProp]
  obtain ⟨L, h2aL, hbudget, hsmallL⟩ :=
    exists_short_scale h4aR hsmall
  obtain ⟨join, hjoin⟩ :=
    CheegerGromovTaylor.Pullback.exists_fenced_min (I := I) g hEnorm p hR h4aR hloc
  let gExt := CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc
  let : RiemannianBundle
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.toRiemannianMetric⟩
  let (z : E) : NormedAddCommGroup (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let (z : E) : NormedSpace Real (TangentSpace 𝓘(Real, E) z) :=
    inferInstance
  let : ∀ z : E, ENormSMulClass Real (TangentSpace 𝓘(Real, E) z) :=
    fun _ => inferInstance
  let : IsContinuousRiemannianBundle E
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro z v w; rfl⟩
  let : EMetricSpace E :=
    EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
  let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E :=
    (CheegerGromovTaylor.Pullback.intrinsicExt_complete (I := I) g hEnorm p hR hloc).complete
  let hExt : ∀ (z : E) (v : TangentSpace 𝓘(Real, E) z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z v v)) :=
    fun z v =>
      DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := 𝓘(Real, E)) gExt z v
  have haR : a < R := by linarith
  have hcoreJoin :
      ∀ x ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a,
      ∀ y ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a,
      ∀ t ∈ Set.Icc (0 : Real) 1,
        join x y t ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a := by
    intro x hx y hy t ht
    let v : E :=
      Comparison.Convexity.minimizingVec (I := 𝓘(Real, E)) gExt hExt (x : E) (y : E)
    have ha : 0 ≤ a := (norm_nonneg (x : E)).trans hx
    have haInner : a ≤ 3 * R / 4 := by linarith
    have hdist :
        riemannianEDistOf
            (I := 𝓘(Real, E)) gExt (x : E) (y : E) ≤
          ENNReal.ofReal (2 * a) :=
      CheegerGromovTaylor.Pullback.intrinsicExt_edist_le (I := I) g hEnorm p hR hloc hx hy haInner
    have hdistReal :
        (riemannianEDistOf
          (I := 𝓘(Real, E)) gExt (x : E) (y : E)).toReal ≤
            2 * a :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num) ha) hdist
    have hvL : Real.sqrt (gExt.inner (x : E) v v) ≤ L := by
      rw [show
        Real.sqrt (gExt.inner (x : E) v v) =
          (riemannianEDistOf
            (I := 𝓘(Real, E)) gExt (x : E) (y : E)).toReal by
        simpa only [v, riemannianEDistOf] using
          Comparison.Convexity.minimizingVec_len
            (I := 𝓘(Real, E)) gExt hExt (x : E) (y : E)]
      exact hdistReal.trans h2aL.le
    have hvEnd :
        CheegerGromovTaylor.Pullback.intrinsicExtLaunch (I := I) g hEnorm p hR hloc
            (x : E) v 1 = (y : E) := by
      with_unfolding_all
        change Intrinsic.Geodesic.expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt
          (x : E) v = (y : E)
        exact Comparison.Convexity.minimizingVec_exp
          (I := 𝓘(Real, E)) gExt hExt (x : E) (y : E)
    have hcoreExt :=
      intrinsicExtendedGeodesic_stays_in_ball
        (I := I) g hEnorm p hR hloc hK hRm hsmallL h2aL hbudget
          hx hy v hvL hvEnd t ht
    have hEq := (hjoin x hx y hy).2.2.2.2.2 ht
    have hEq' :
        ((join x y t : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) : E) =
          CheegerGromovTaylor.Pullback.intrinsicExtJoin (I := I) g hEnorm p hR hloc (x : E) (y : E) t := by
      simpa only using hEq
    change ‖((join x y t : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) : E)‖ ≤ a
    rw [hEq']
    simpa only [gExt, hExt, v, CheegerGromovTaylor.Pullback.intrinsicExtJoin, Comparison.Convexity.minJoin, CheegerGromovTaylor.Pullback.intrinsicExtLaunch] using
      hcoreExt
  refine ⟨join, ?_, ?_⟩
  · intro x hx y hy
    refine ⟨(hjoin x hx y hy).1, (hjoin x hx y hy).2.1,
      (hjoin x hx y hy).2.2.1, (hjoin x hx y hy).2.2.2.1,
      (hjoin x hx y hy).2.2.2.2.1,
      (hjoin x hx y hy).2.2.2.2.2, ?_⟩
    exact hcoreJoin x hx y hy
  intro pt hpt
  apply CenterOfMass.jensen_of_strict
  · intro x hx y hy hxy
    exact hcoreJoin x hx y hy (1 / 2 : Real) (by constructor <;> norm_num)
  · intro x hx y hy
    exact (hjoin x hx y hy).2.2.1
  · intro x hx y hy
    exact (hjoin x hx y hy).2.2.2.1
  · intro x hx y hy hxy
    let γ : Real → E :=
      CheegerGromovTaylor.Pullback.intrinsicExtJoin (I := I) g hEnorm p hR hloc (x : E) (y : E)
    let uxy : E :=
      Comparison.Convexity.minimizingVec (I := 𝓘(Real, E)) gExt hExt (x : E) (y : E)
    have huxy : uxy ≠ 0 := by
      intro hu0
      apply hxy
      apply Subtype.ext
      have hzero :=
        expMapIntrinsic_zero
          (I := 𝓘(Real, E)) gExt hExt (x : E)
      have hend :=
        Comparison.Convexity.minimizingVec_exp
          (I := 𝓘(Real, E)) gExt hExt (x : E) (y : E)
      calc
        (x : E) =
            Intrinsic.Geodesic.expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt (x : E) 0 :=
          hzero.symm
        _ =
            Intrinsic.Geodesic.expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt (x : E) uxy := by
          rw [hu0]
          rfl
        _ = (y : E) := by simpa only [uxy] using hend
    have hγsmooth :
        ContMDiff 𝓘(Real, Real) 𝓘(Real, E) ∞ γ := by
      simpa only [γ] using
        CheegerGromovTaylor.Pullback.intrinsicExtJoin_smooth (I := I) g hEnorm p hR hloc (x : E) (y : E)
    have hγgeo :
        IsGeodesic (I := 𝓘(Real, E)) gExt γ := by
      simpa only [γ, gExt] using
        CheegerGromovTaylor.Pullback.intrinsicExtJoin_geo (I := I) g hEnorm p hR hloc (x : E) (y : E)
    have hvel (t : Real) :
        mfderiv 𝓘(Real, Real) 𝓘(Real, E) γ t (1 : Real) ≠ 0 := by
      with_unfolding_all
        exact intrinsicGeo_velocity_ne
          (I := 𝓘(Real, E)) gExt hExt (x : E) uxy huxy t
    let f : E → Real := fun z =>
      (1 / 2 : Real) *
        (riemannianEDistOf
          (I := 𝓘(Real, E)) gExt (pt : E) z).toReal ^ 2
    have hfinite :
        {z : E |
          riemannianEDist 𝓘(Real, E) (pt : E) z ≠ (⊤ : ENNReal)} =
          Set.univ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact riemannianEDist_ne_top (I := 𝓘(Real, E)) (pt : E) z
    have hdistCont :
        Continuous fun z : E =>
          (riemannianEDistOf
            (I := 𝓘(Real, E)) gExt (pt : E) z).toReal := by
      have hOn :=
        Distance.continuousOn_riemannianEDist_toReal_on_finite gExt (pt : E)
      rw [hfinite] at hOn
      simpa only [riemannianEDistOf] using continuousOn_univ.mp hOn
    have hfcont : Continuous f := by
      exact continuous_const.mul (hdistCont.pow 2)
    have hstrictExt :
        StrictConvexOn Real (Set.Icc (0 : Real) 1) (f ∘ γ) := by
      apply strictConvexOn_of_deriv2_pos
        (convex_Icc (0 : Real) 1)
        (hfcont.comp hγsmooth.continuous).continuousOn
      intro t ht
      rw [interior_Icc] at ht
      have htIcc : t ∈ Set.Icc (0 : Real) 1 := ⟨ht.1.le, ht.2.le⟩
      have hqtJoin :=
        hcoreJoin x hx y hy t htIcc
      have hEq := (hjoin x hx y hy).2.2.2.2.2 htIcc
      have hEq' :
          ((join x y t : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) : E) = γ t := by
        simpa only [γ] using hEq
      have hqtNorm : ‖γ t‖ ≤ a := by
        change ‖((join x y t : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) : E)‖ ≤ a at hqtJoin
        rw [hEq'] at hqtJoin
        simpa only [γ] using hqtJoin
      let qU : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R :=
        ⟨γ t, by
          change γ t ∈ Metric.ball (0 : E) R
          rw [Metric.mem_ball, dist_zero_right]
          exact hqtNorm.trans_lt haR⟩
      have hqU : qU ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a := by
        exact hqtNorm
      let v : E :=
        Comparison.Convexity.minimizingVec
          (I := 𝓘(Real, E)) gExt hExt (pt : E) (qU : E)
      obtain ⟨B, hvB, hgerm⟩ :=
        intrinsicCore_dist_germ
          (I := I) g hEnorm p hR h4aR hloc hK hsmall hRm hpt hqU
      have hgermF :
          Inverse.branchEnergy (I := 𝓘(Real, E)) gExt B =ᶠ[𝓝 (γ t)] f := by
        simpa only [gExt, hExt, v, qU, f] using hgerm
      have ha : 0 ≤ a := (norm_nonneg (pt : E)).trans hpt
      have haInner : a ≤ 3 * R / 4 := by linarith
      have hdist :
          riemannianEDistOf
              (I := 𝓘(Real, E)) gExt (pt : E) (qU : E) ≤
            ENNReal.ofReal (2 * a) :=
        CheegerGromovTaylor.Pullback.intrinsicExt_edist_le (I := I) g hEnorm p hR hloc hpt hqU haInner
      have hdistReal :
          (riemannianEDistOf
            (I := 𝓘(Real, E)) gExt (pt : E) (qU : E)).toReal ≤
              2 * a :=
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num) ha) hdist
      have hvL : Real.sqrt (gExt.inner (pt : E) v v) ≤ L := by
        rw [show
          Real.sqrt (gExt.inner (pt : E) v v) =
            (riemannianEDistOf
              (I := 𝓘(Real, E)) gExt (pt : E) (qU : E)).toReal by
          simpa only [v, riemannianEDistOf] using
            Comparison.Convexity.minimizingVec_len
              (I := 𝓘(Real, E)) gExt hExt (pt : E) (qU : E)]
        exact hdistReal.trans h2aL.le
      have hvEnd :
          Intrinsic.Geodesic.expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt (pt : E) v =
            (qU : E) := by
        simpa only [v] using
          Comparison.Convexity.minimizingVec_exp
            (I := 𝓘(Real, E)) gExt hExt (pt : E) (qU : E)
      have hvFence :
          ∀ s ∈ Set.Icc (0 : Real) 1,
            ‖CheegerGromovTaylor.Pullback.intrinsicExtLaunch (I := I) g hEnorm p hR hloc
              (pt : E) v s‖ < 3 * R / 4 := by
        simpa only [gExt, hExt, v, CheegerGromovTaylor.Pullback.intrinsicExtJoin, Comparison.Convexity.minJoin, CheegerGromovTaylor.Pullback.intrinsicExtLaunch] using
          CheegerGromovTaylor.Pullback.intrinsicExtJoin_fenced
            (I := I) g hEnorm p hR h4aR hloc hpt hqU
      let Y : E :=
        tangentSpaceModelContinuousLinearEquiv (I := 𝓘(Real, E)) (γ t)
          (mfderiv 𝓘(Real, Real) 𝓘(Real, E) γ t (1 : Real))
      have hY : Y ≠ 0 := by
        intro hYzero
        apply hvel t
        apply (tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(Real, E)) (γ t)).injective
        simpa only [map_zero, Y] using hYzero
      have hposRaw :=
        CheegerGromovTaylor.Pullback.intrinsicBranch_hess_pos
          (I := I) g hEnorm p hR hloc hK hRm hsmallL
            (x := (pt : E)) v hvFence hvL B hvB (Y := Y) hY
      have hvEndγ :
          Intrinsic.Geodesic.expMapIntrinsic (I := 𝓘(Real, E)) gExt hExt (pt : E) v =
            γ t := by
        simpa only [qU] using hvEnd
      rw [hvEndγ] at hposRaw
      have hpos :
          0 < hessFun (I := 𝓘(Real, E)) gExt
            (Inverse.branchEnergy (I := 𝓘(Real, E)) gExt B)
            (γ t) Y Y := by
        simpa only [gExt, hExt, Y] using hposRaw
      have hBmap : B.hom (v : E) = (qU : E) :=
        (B.hom_eq hvB).symm.trans hvEnd
      have hqDom : (γ t) ∈ B.dom := by
        change (qU : E) ∈ B.dom
        rw [← hBmap]
        exact B.hom.map_source hvB
      have hbranch :
          ContMDiffOn 𝓘(Real, E) 𝓘(Real, Real) ∞
            (Inverse.branchEnergy (I := 𝓘(Real, E)) gExt B) B.dom :=
        branchEnergy_inf (I := 𝓘(Real, E)) B
      have hd2Branch :=
        Hessian.deriv2_geo_on_at
          (I := 𝓘(Real, E)) gExt B.hom.open_target hbranch hγsmooth
            (hγgeo t) hqDom
      have hcomp :
          (Inverse.branchEnergy (I := 𝓘(Real, E)) gExt B) ∘ γ =ᶠ[𝓝 t]
            f ∘ γ :=
        hγsmooth.continuous.continuousAt.eventually hgermF
      have hd2Eq :
          (deriv^[2] (f ∘ γ)) t =
            (deriv^[2]
              ((Inverse.branchEnergy (I := 𝓘(Real, E)) gExt B) ∘ γ)) t :=
        Filter.EventuallyEq.deriv_eq hcomp.symm.deriv
      rw [hd2Eq, hd2Branch]
      exact hpos
    apply hstrictExt.congr
    intro t ht
    have hqt := hcoreJoin x hx y hy t ht
    have hEq := (hjoin x hx y hy).2.2.2.2.2 ht
    have hEq' :
        ((join x y t : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) : E) = γ t := by
      simpa only [γ] using hEq
    have hdistPull :
        dist (join x y t) pt =
          (riemannianEDistOf
            (I := 𝓘(Real, E)) gExt (pt : E) (γ t)).toReal := by
      calc
        dist (join x y t) pt = dist pt (join x y t) := dist_comm _ _
        _ = (riemannianEDist 𝓘(Real, E) pt (join x y t)).toReal :=
          HopfRinow.riemMetric_dist_eq
            (I := 𝓘(Real, E))
            (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) pt (join x y t)
        _ = (riemannianEDistOf
              (I := 𝓘(Real, E)) gPull pt (join x y t)).toReal := by
          rfl
        _ = (riemannianEDistOf
              (I := 𝓘(Real, E)) gExt (pt : E)
                ((join x y t : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) : E)).toReal := by
          rw [CheegerGromovTaylor.Pullback.intrinsicCore_edist_eq
            (I := I) g hEnorm p hR h4aR hloc hpt hqt]
        _ = (riemannianEDistOf
              (I := 𝓘(Real, E)) gExt (pt : E) (γ t)).toReal := by
          rw [hEq']
    simp only [Function.comp_apply, f, CenterOfMass.halfSqDist]
    rw [hdistPull]

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem coreJoin_len
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R a : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    {join :
      CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R →
      CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R →
      Real → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R}
    {x y : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R}
    (hx : x ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a)
    (hy : y ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a)
    (hsm : ContMDiff 𝓘(Real, Real) 𝓘(Real, E) ∞ (join x y))
    (hfence : ∀ t ∈ Set.Icc (0 : Real) 1,
      ‖((join x y t : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) : E)‖ < 3 * R / 4)
    (heq : Set.EqOn
      (fun t => ((join x y t : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) : E))
      (CheegerGromovTaylor.Pullback.intrinsicExtJoin (I := I) g hEnorm p hR hloc (x : E) (y : E))
      (Set.Icc (0 : Real) 1)) :
    let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
    letI : RiemannianBundle
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.toRiemannianMetric⟩
    Manifold.pathELength 𝓘(Real, E) (join x y) 0 1 =
      riemannianEDistOf (I := 𝓘(Real, E)) gPull x y := by
  let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  let γU : Real → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R := join x y
  let γE : Real → E := fun t => (γU t : E)
  have hγU :
      ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) 1 γU
        (Set.Icc (0 : Real) 1) :=
    (hsm.of_le (by decide)).contMDiffOn
  have hγE :
      ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) 1 γE
        (Set.Icc (0 : Real) 1) := by
    exact
      ((contMDiff_subtype_val (n := (⊤ : WithTop ℕ∞))
        (I := 𝓘(Real, E))
        (U := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)).of_le
          (show (1 : WithTop ℕ∞) ≤ (⊤ : WithTop ℕ∞) from le_top)
        ).comp_contMDiffOn hγU
  let gExt := CheegerGromovTaylor.Pullback.intrinsicExtMetric (I := I) g hEnorm p hR hloc
  let : RiemannianBundle
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : E ↦ TangentSpace 𝓘(Real, E) z) :=
    ⟨gExt.inner, gExt.contMDiff.continuous, by intro z v w; rfl⟩
  let : EMetricSpace E :=
    EMetricSpace.ofRiemannianMetric 𝓘(Real, E) E
  let : IsRiemannianManifold 𝓘(Real, E) E := ⟨fun _ _ => rfl⟩
  let : UniformSpace E := PseudoEMetricSpace.toUniformSpace
  let : CompleteSpace E :=
    (CheegerGromovTaylor.Pullback.intrinsicExt_complete (I := I) g hEnorm p hR hloc).complete
  let hExt : ∀ (z : E) (v : TangentSpace 𝓘(Real, E) z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gExt.inner z v v)) :=
    fun z v =>
      DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := 𝓘(Real, E)) gExt z v
  have hpull :
      Manifold.pathELength 𝓘(Real, E) γU 0 1 =
        Manifold.pathELength I
          ((intrinsicFramedExp (I := I) g hEnorm p) ∘ γE) 0 1 := by
    have hraw := (CheegerGromovTaylor.Pullback.intrinsicPull_pathLen (I := I) g hEnorm p hloc hγU).symm
    have hcurve :
        (CheegerGromovTaylor.Pullback.intrinsicExpOn (I := I) g hEnorm p R ∘ γU) =
          (intrinsicFramedExp (I := I) g hEnorm p) ∘ γE := by
      funext t
      with_unfolding_all rfl
    exact hraw.trans
      (congrArg (fun c : Real → M => Manifold.pathELength I c 0 1) hcurve)
  have hext :
      Manifold.pathELength 𝓘(Real, E) γE 0 1 =
        Manifold.pathELength I
          ((intrinsicFramedExp (I := I) g hEnorm p) ∘ γE) 0 1 := by
    simpa only [gExt] using
      (CheegerGromovTaylor.Pullback.intrinsicExt_pathLen (I := I) g hEnorm p hR hloc hγE
        (fun t ht => by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hfence t ht).le))
  have hjoinLen :
      Manifold.pathELength 𝓘(Real, E)
          (CheegerGromovTaylor.Pullback.intrinsicExtJoin (I := I) g hEnorm p hR hloc (x : E) (y : E))
          0 1 =
        riemannianEDistOf
          (I := 𝓘(Real, E)) gExt (x : E) (y : E) := by
    calc
      Manifold.pathELength 𝓘(Real, E)
            (CheegerGromovTaylor.Pullback.intrinsicExtJoin (I := I) g hEnorm p hR hloc (x : E) (y : E))
            0 1 =
          ENNReal.ofReal
            ((riemannianEDistOf
              (I := 𝓘(Real, E)) gExt (x : E) (y : E)).toReal) := by
        simpa only [CheegerGromovTaylor.Pullback.intrinsicExtJoin, gExt, riemannianEDistOf] using
          (Comparison.Convexity.minJoin_pathLen
            (I := 𝓘(Real, E)) gExt hExt (x : E) (y : E))
      _ = riemannianEDistOf
            (I := 𝓘(Real, E)) gExt (x : E) (y : E) := by
        apply ENNReal.ofReal_toReal
        exact riemannianEDist_ne_top (I := 𝓘(Real, E)) (x : E) (y : E)
  calc
    Manifold.pathELength 𝓘(Real, E) (join x y) 0 1 =
        Manifold.pathELength 𝓘(Real, E) γE 0 1 := by
      change Manifold.pathELength 𝓘(Real, E) γU 0 1 = _
      exact hpull.trans hext.symm
    _ = Manifold.pathELength 𝓘(Real, E)
          (CheegerGromovTaylor.Pullback.intrinsicExtJoin (I := I) g hEnorm p hR hloc
            (x : E) (y : E)) 0 1 :=
      Manifold.pathELength_congr heq
    _ = riemannianEDistOf
          (I := 𝓘(Real, E)) gExt (x : E) (y : E) := hjoinLen
    _ = riemannianEDistOf
          (I := 𝓘(Real, E)) gPull x y := by
      symm
      exact CheegerGromovTaylor.Pullback.intrinsicCore_edist_eq
        (I := I) g hEnorm p hR h4aR hloc hx hy

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem intrinsicCore_jensen
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K) :
    let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
    letI : RiemannianBundle
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
    letI : ConnectedSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
      Subtype.connectedSpace (isConnected_ball hR)
    letI : MetricSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
      HopfRinow.riemMetricSpace
        (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    ∃ join :
        CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R →
        CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R →
        Real → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R,
      ∀ pt ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a,
        CenterOfMass.StrictMidJensenOn join
          (CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) (CenterOfMass.halfSqDist pt) := by
  obtain ⟨join, _, hjensen⟩ :=
    intrinsicCore_jensen_min (I := I) g hEnorm p hR h4aR hloc
      hK hsmall hRm
  exact ⟨join, hjensen⟩




end DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius

end

end

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius




open DifferentialGeometry.Geometry.Exponential DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.Pullback.instSigmaCompactSpaceSubtypeMemOpensIntrinsicPullBall

noncomputable def loopRadial
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (c : Path p p) (z : E) :
    Path p (intrinsicFramedExp (I := I) g hEnorm p z) :=
  c.trans (radialFlat (I := I) g hEnorm p z)

theorem loopRadial_flat
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c) (z : E) :
    Path.IsContMDiffWithSittingInstants (I := I) 1 (loopRadial (I := I) g hEnorm p c z) :=
  hc.trans (radialFlat_flat (I := I) g hEnorm p z)

theorem loopRadial_len
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c) (z : E) :
    Path.riemannianELength (I := I) (loopRadial (I := I) g hEnorm p c z) =
      Path.riemannianELength (I := I) c + ENNReal.ofReal ‖z‖ := by
  rw [loopRadial, Path.riemannianELength_trans
    (hc.contMDiff.contMDiffOn.mdifferentiableOn one_ne_zero)
    ((radialFlat_flat (I := I) g hEnorm p z).contMDiff.contMDiffOn.mdifferentiableOn one_ne_zero),
    radialFlat_len (I := I) g hEnorm p z]

theorem loopRadial_len_lt
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    {z : E} (hz : ‖z‖ ≤ a) :
    Path.riemannianELength (I := I) (loopRadial (I := I) g hEnorm p c z) <
      ENNReal.ofReal (L + a) := by
  rw [loopRadial_len (I := I) g hEnorm p c hc z]
  calc
    Path.riemannianELength (I := I) c + ENNReal.ofReal ‖z‖ <
        ENNReal.ofReal L + ENNReal.ofReal a :=
      ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top
        hcLen (ENNReal.ofReal_le_ofReal hz)
    _ = ENNReal.ofReal (L + a) := (ENNReal.ofReal_add hL ha).symm

theorem exists_loopLift
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    (hz : z ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    Nonempty
      (IntrinsicFrameLift (I := I) g hEnorm p
        (loopRadial (I := I) g hEnorm p c (z : E)).extend 0 1) := by
  have hR : 0 < R := (add_nonneg hL ha).trans_lt hfit
  have hlenLa :=
    loopRadial_len_lt (I := I) g hEnorm p hL ha c hc hcLen hz
  have hlenR :
      Path.riemannianELength (I := I) (loopRadial (I := I) g hEnorm p c (z : E)) <
        ENNReal.ofReal R :=
    hlenLa.trans ((ENNReal.ofReal_lt_ofReal_iff hR).2 hfit)
  exact exists_intr_lift (I := I) g hEnorm p zero_le_one
    (loopRadial_flat (I := I) g hEnorm p c hc (z : E)).contMDiff.contMDiffOn
    (by simp only [Path.extend_zero, loopRadial])
    hlenR hloc

noncomputable def loopTransportLift
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    (hz : z ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    IntrinsicFrameLift (I := I) g hEnorm p
      (loopRadial (I := I) g hEnorm p c (z : E)).extend 0 1 :=
  Classical.choice
    (exists_loopLift (I := I) g hEnorm p hL ha hfit hloc c hc hcLen z hz)

noncomputable def loopTransport
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    (hz : z ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R := by
  let P :=
    loopTransportLift (I := I) g hEnorm p hL ha hfit hloc c hc hcLen z hz
  refine ⟨P.toFun 1, ?_⟩
  change P.toFun 1 ∈ Metric.ball (0 : E) R
  have hR : 0 < R := (add_nonneg hL ha).trans_lt hfit
  have hlenLa :=
    loopRadial_len_lt (I := I) g hEnorm p hL ha c hc hcLen hz
  have hlenR :
      Path.riemannianELength (I := I) (loopRadial (I := I) g hEnorm p c (z : E)) <
        ENNReal.ofReal R :=
    hlenLa.trans ((ENNReal.ofReal_lt_ofReal_iff hR).2 hfit)
  simpa only [Metric.mem_ball, dist_zero_right] using
    P.norm_lt hR hlenR ⟨zero_le_one, le_rfl⟩

noncomputable def loopTransportExt
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :
    CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R := by
  classical
  exact
    if hz : z ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a then
      loopTransport (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen z hz
    else z

theorem loopTransportExt_eq
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    (hz : z ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen z =
      loopTransport (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen z hz := by
  simp only [loopTransportExt, dite_eq_left hz]

theorem loopTransport_exp
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    (hz : z ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    intrinsicFramedExp (I := I) g hEnorm p
        (loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen z hz : E) =
      intrinsicFramedExp (I := I) g hEnorm p (z : E) := by
  let P :=
    loopTransportLift (I := I) g hEnorm p hL ha hfit hloc c hc hcLen z hz
  have hP := P.lifts (show (1 : Real) ∈ Set.Icc 0 1 by exact ⟨zero_le_one, le_rfl⟩)
  simpa only [loopTransport, P, Function.comp_apply, Path.extend_one,
    loopRadial] using hP

theorem loopTransportExt_exp
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :
    intrinsicFramedExp (I := I) g hEnorm p
        (loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen z : E) =
      intrinsicFramedExp (I := I) g hEnorm p (z : E) := by
  classical
  by_cases hz : z ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a
  · rw [loopTransportExt_eq (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen z hz]
    exact loopTransport_exp (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen z hz
  · simp only [loopTransportExt, dite_eq_right hz]

theorem loopIter_exp
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (n : Nat) (z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :
    intrinsicFramedExp (I := I) g hEnorm p
        (((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[n]) z : E) =
      intrinsicFramedExp (I := I) g hEnorm p (z : E) := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact
        (loopTransportExt_exp (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen
          (((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen)^[n]) z)).trans ih

theorem intrinsicIter_exp
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hR : 0 < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (n : Nat) :
    intrinsicFramedExp (I := I) g hEnorm p
        (((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[n]) (CheegerGromovTaylor.Pullback.intrinsicZero (E := E) hR) : E) =
      p := by
  calc
    intrinsicFramedExp (I := I) g hEnorm p
        (((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[n]) (CheegerGromovTaylor.Pullback.intrinsicZero (E := E) hR) : E) =
        intrinsicFramedExp (I := I) g hEnorm p
          (CheegerGromovTaylor.Pullback.intrinsicZero (E := E) hR : E) :=
      loopIter_exp (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen n (CheegerGromovTaylor.Pullback.intrinsicZero (E := E) hR)
    _ = p := by
      rw [Intrinsic.Framed.intrinsicFrame_apply, CheegerGromovTaylor.Pullback.intrinsicZero, map_zero,
        expMapIntrinsic_zero (I := I) g hEnorm p]

theorem loopTransport_norm
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    (hz : z ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    ‖(loopTransport (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen z hz : E)‖ < L + ‖(z : E)‖ := by
  let P :=
    loopTransportLift (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen z hz
  have hLpos : 0 < L := by
    exact ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hcLen)
  have hsumPos : 0 < L + ‖(z : E)‖ :=
    lt_of_lt_of_le hLpos (le_add_of_nonneg_right (norm_nonneg _))
  have hlen :
      Path.riemannianELength (I := I) (loopRadial (I := I) g hEnorm p c (z : E)) <
        ENNReal.ofReal (L + ‖(z : E)‖) := by
    rw [loopRadial_len (I := I) g hEnorm p c hc (z : E)]
    calc
      Path.riemannianELength (I := I) c + ENNReal.ofReal ‖(z : E)‖ <
          ENNReal.ofReal L + ENNReal.ofReal ‖(z : E)‖ :=
        ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hcLen
      _ = ENNReal.ofReal (L + ‖(z : E)‖) :=
        (ENNReal.ofReal_add hL (norm_nonneg _)).symm
  simpa only [loopTransport, P] using
    P.norm_lt hsumPos hlen
      (show (1 : Real) ∈ Set.Icc 0 1 by exact ⟨zero_le_one, le_rfl⟩)

theorem loopTransport_bound
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    (hz : z ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    ‖(loopTransport (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen z hz : E)‖ < L + a := by
  let P :=
    loopTransportLift (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen z hz
  have hLpos : 0 < L := by
    exact ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hcLen)
  have hLa : 0 < L + a := lt_of_lt_of_le hLpos (le_add_of_nonneg_right ha)
  have hlen :=
    loopRadial_len_lt (I := I) g hEnorm p hL ha c hc hcLen hz
  simpa only [loopTransport, P] using
    P.norm_lt hLa hlen
      (show (1 : Real) ∈ Set.Icc 0 1 by exact ⟨zero_le_one, le_rfl⟩)

theorem intrinsicIter_norm
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hR : 0 < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (n : Nat) (hna : (n : Real) * L < a) :
    ‖(((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen)^[n]) (CheegerGromovTaylor.Pullback.intrinsicZero (E := E) hR) : E)‖ ≤
      (n : Real) * L := by
  let T : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R :=
    loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen
  let z₀ := CheegerGromovTaylor.Pullback.intrinsicZero (E := E) hR
  change ‖((T^[n]) z₀ : E)‖ ≤ (n : Real) * L
  induction n with
  | zero =>
      simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul,
        z₀, CheegerGromovTaylor.Pullback.intrinsicZero, norm_zero, le_rfl]
  | succ n ih =>
      have hnCast : (n : Real) ≤ (n.succ : Nat) := by
        exact_mod_cast Nat.le_succ n
      have hnMul : (n : Real) * L ≤ (n.succ : Real) * L :=
        mul_le_mul_of_nonneg_right hnCast hL
      have hna' : (n : Real) * L < a :=
        lt_of_le_of_lt hnMul hna
      have hnNorm : ‖((T^[n]) z₀ : E)‖ ≤ (n : Real) * L :=
        ih hna'
      let z := (T^[n]) z₀
      have hz : z ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a := by
        rw [CheegerGromovTaylor.Pullback.mem_intrCore]
        exact hnNorm.trans (le_of_lt hna')
      rw [Function.iterate_succ_apply']
      calc
        ‖(T z : E)‖ =
            ‖(loopTransport (I := I) g hEnorm p hL ha hfit hloc
              c hc hcLen z hz : E)‖ := by
          change
            ‖(loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
              c hc hcLen z : E)‖ =
              ‖(loopTransport (I := I) g hEnorm p hL ha hfit hloc
                c hc hcLen z hz : E)‖
          rw [loopTransportExt_eq (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen z hz]
        _ ≤ L + ‖(z : E)‖ :=
          (loopTransport_norm (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen z hz).le
        _ ≤ L + (n : Real) * L := by
          linarith
        _ = (n.succ : Real) * L := by
          push_cast
          ring

theorem loopTransport_maps
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L) :
    MapsTo
      (fun z : {z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R //
          z ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a} =>
        loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen z.1 z.2)
      Set.univ (CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R (L + a)) := by
  intro z _
  rw [CheegerGromovTaylor.Pullback.mem_intrCore]
  exact (loopTransport_bound (I := I) g hEnorm p hL ha hfit hloc
    c hc hcLen z.1 z.2).le

private theorem framed_exp_eq
    (g : SmoothRiemannianMetric I M) (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v))) (p : M) :
    NormalCoordinates.framedExpMap g p = intrinsicFramedExp g hEnorm p := by
  funext z
  rw [NormalCoordinates.framedExpMap_apply, Intrinsic.Framed.intrinsicFrame_apply, Intrinsic.expMap_eq_expMapIntrinsic g hEnorm p]

omit [NeZero (Module.finrank Real E)] in
private theorem complete_domain
    (g : SmoothRiemannianMetric I M) (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v))) (p : M) (R : ℝ) :
    MapsTo (NormalCoordinates.normalFrame g p) (Metric.ball (0 : E) R) (expDomain g p) := by
  rw [Intrinsic.expDomain_eq_univ_of_completeSpace g hEnorm p]
  exact mapsTo_univ _ _

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M]
    [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem length_eq_metric
    (g : SmoothRiemannianMetric I M) (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v))) (p : M)
    (c : Path p p) (hc : c.IsContMDiffWithSittingInstants (I := I) 1) :
    c.riemannianELength (I := I) =
      (let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
        c.riemannianELength (I := I)) := by
  have hint := Variation.Curve.integrableOn_sqrt_gInner_velocity_on_Icc_of_contMDiffOn g zero_le_one hc.contMDiff.contMDiffOn
  have hOld := Variation.Curve.pathELength_eq_arcLength_of_enorm_eq g zero_le_one
    (hint.mono_set Ioo_subset_Icc_self) (fun t _ => hEnorm (c.extend t) _)
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hn : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g := by
    intro x v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  have hNew := Variation.Curve.pathELength_eq_arcLength_of_enorm_eq g zero_le_one
    (hint.mono_set Ioo_subset_Icc_self) (fun t _ => hn (c.extend t) _)
  exact hOld.trans hNew.symm

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M]
    [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem transport_budget
    (g : SmoothRiemannianMetric I M) (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v))) (p : M)
    {R L a : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (c : Path p p) (hc : c.IsContMDiffWithSittingInstants (I := I) 1)
    (hcLen : c.riemannianELength (I := I) < ENNReal.ofReal L)
    (z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) (hz : z ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    c.riemannianELength (I := I) + ENNReal.ofReal ‖(z : E)‖ < ENNReal.ofReal R := by
  change (let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
    c.riemannianELength (I := I)) + ENNReal.ofReal ‖(z : E)‖ < ENNReal.ofReal R
  rw [← length_eq_metric g hEnorm p c hc]
  calc
    c.riemannianELength (I := I) + ENNReal.ofReal ‖(z : E)‖ <
        ENNReal.ofReal L + ENNReal.ofReal a :=
      ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top hcLen
        (ENNReal.ofReal_le_ofReal hz)
    _ = ENNReal.ofReal (L + a) := (ENNReal.ofReal_add hL ha).symm
    _ < ENNReal.ofReal R :=
      (ENNReal.ofReal_lt_ofReal_iff ((add_nonneg hL ha).trans_lt hfit)).mpr hfit

private theorem transport_eq
    (g : SmoothRiemannianMetric I M) (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (c : Path p p) (hc : c.IsContMDiffWithSittingInstants (I := I) 1)
    (hcLen : c.riemannianELength (I := I) < ENNReal.ofReal L)
    (z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) (hz : z ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    InjectivityRadius.loopTransport g hEnorm p hL ha hfit hloc c hc hcLen z hz =
      NormalCoordinates.loopTransport g p (complete_domain g hEnorm p R)
        (by rw [framed_exp_eq g hEnorm p]; exact hloc) c hc z
        (transport_budget g hEnorm p hL ha hfit c hc hcLen z hz) := by
  let P := loopTransportLift g hEnorm p hL ha hfit hloc c hc hcLen z hz
  have hR : 0 < R := (add_nonneg hL ha).trans_lt hfit
  have hlen : (loopRadial g hEnorm p c (z : E)).riemannianELength (I := I) <
      ENNReal.ofReal R :=
    (loopRadial_len_lt g hEnorm p hL ha c hc hcLen hz).trans
      ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hfit)
  apply Subtype.ext
  unfold NormalCoordinates.loopTransport
  dsimp only
  generalize_proofs _ _ hLift
  have hNew := Classical.choose_spec hLift
  have hOld : isLiftOn (NormalCoordinates.framedExpMap g p)
      (loopRadial g hEnorm p c (z : E)).extend (Metric.ball (0 : E) R) 0 0 1 P.toFun := by
    rw [framed_exp_eq g hEnorm p]
    exact ⟨P.contDiff.continuousOn, P.start,
      fun t ht => ⟨P.maps_ball hR hlen ht, P.lifts ht⟩⟩
  have hpath : (loopRadial g hEnorm p c (z : E)).extend =
      (c.trans (radialPath g p (NormalCoordinates.normalFrame g p (z : E))
        ((complete_domain g hEnorm p R) z.property)).withSittingInstants).extend := by
    ext t
    change (c.trans (radialFlat g hEnorm p (z : E))).extend t = _
    by_cases ht : t ≤ 1 / 2
    · rw [Path.extend_trans_of_le_half _ _ ht, Path.extend_trans_of_le_half _ _ ht]
    · rw [Path.extend_trans_of_half_le _ _ (not_le.mp ht).le,
        Path.extend_trans_of_half_le _ _ (not_le.mp ht).le, radialFlat_extend,
        extend_radialPath_withSittingInstants]
      simp only [Intrinsic.Framed.intrinsicFrame_apply, map_smul, Intrinsic.expMap_eq_expMapIntrinsic g hEnorm p]
      rfl
  have hOld' : isLiftOn (NormalCoordinates.framedExpMap g p)
      (c.trans (radialPath g p (NormalCoordinates.normalFrame g p (z : E))
        ((complete_domain g hEnorm p R) z.property)).withSittingInstants).extend
      (Metric.ball (0 : E) R) 0 0 1 P.toFun :=
    ⟨hOld.continuousOn, hOld.2.1, fun t ht =>
      ⟨hOld.mapsTo ht, (hOld.2.2 t ht).2.trans (DFunLike.congr_fun hpath t)⟩⟩
  exact hOld'.eqOn zero_le_one Metric.isOpen_ball
    (by rw [framed_exp_eq g hEnorm p]; exact hloc) hNew ⟨zero_le_one, le_rfl⟩

private theorem pull_metric_eq
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R : ℝ}
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R)) :
    CheegerGromovTaylor.Pullback.intrinsicPullMetric g hEnorm p hloc =
      localPullMetric g (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R => NormalCoordinates.framedExpMap g p z)
        (isLocalDiffeomorph_restrict_open (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
          (by rw [framed_exp_eq g hEnorm p]; exact hloc)) := by
  have hf : CheegerGromovTaylor.Pullback.intrinsicExpOn g hEnorm p R =
      fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R => NormalCoordinates.framedExpMap g p z := by
    funext z
    exact (congrFun (framed_exp_eq g hEnorm p) (z : E)).symm
  change localPullMetric g (CheegerGromovTaylor.Pullback.intrinsicExpOn g hEnorm p R)
    (CheegerGromovTaylor.Pullback.intrinsicExpOn_local g hEnorm p hloc) = _
  simp only [hf]

theorem loopTransport_cont
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L) :
    Continuous
      (fun z : {z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R //
          z ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a} =>
        loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen z.1 z.2) := by
  have hn := NormalCoordinates.continuous_loopTransport g p (complete_domain g hEnorm p R)
    (by rw [framed_exp_eq g hEnorm p]; exact hloc) c hc (CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a)
    (fun z hz => transport_budget g hEnorm p hL ha hfit c hc hcLen z hz)
  apply hn.congr
  intro z
  exact (transport_eq g hEnorm p hL ha hfit hloc c hc hcLen z.1 z.2).symm

theorem loopTransport_curve
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    {γ : Real → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R} {s t : Real}
    (hγ :
      ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) 1 γ (Set.Icc s t))
    (hγcore : ∀ u : Real, γ u ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    letI : RiemannianBundle
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨(CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc).toRiemannianMetric⟩
    let η : Real → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R :=
      fun u =>
        loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen (γ u) (hγcore u)
    ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) 1 η (Set.Icc s t) ∧
      Manifold.pathELength 𝓘(Real, E) η s t =
        Manifold.pathELength 𝓘(Real, E) γ s t := by
  have hcont := NormalCoordinates.contMDiffOn_loopTransport_comp g p
    (complete_domain g hEnorm p R) (by rw [framed_exp_eq g hEnorm p]; exact hloc) c hc hγ
    (fun u => transport_budget g hEnorm p hL ha hfit c hc hcLen (γ u) (hγcore u))
  have hlen := NormalCoordinates.pathELength_loopTransport_comp g p
    (complete_domain g hEnorm p R) (by rw [framed_exp_eq g hEnorm p]; exact hloc) c hc hγ
    (fun u => transport_budget g hEnorm p hL ha hfit c hc hcLen (γ u) (hγcore u))
  rw [pull_metric_eq g hEnorm p hloc]
  dsimp only at hcont hlen ⊢
  have heq : (fun u => InjectivityRadius.loopTransport g hEnorm p hL ha hfit hloc
      c hc hcLen (γ u) (hγcore u)) =
      fun u => NormalCoordinates.loopTransport g p (complete_domain g hEnorm p R)
        (by rw [framed_exp_eq g hEnorm p]; exact hloc) c hc (γ u)
        (transport_budget g hEnorm p hL ha hfit c hc hcLen (γ u) (hγcore u)) := by
    funext u
    exact transport_eq g hEnorm p hL ha hfit hloc c hc hcLen (γ u) (hγcore u)
  rw [heq]
  exact ⟨hcont, hlen⟩

theorem loopTransport_len
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    {γ : Real → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R} {s t : Real}
    (hγ :
      ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) 1 γ (Set.Icc s t))
    (hγcore : ∀ u : Real, γ u ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    letI : RiemannianBundle
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨(CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc).toRiemannianMetric⟩
    Manifold.pathELength 𝓘(Real, E)
        (fun u =>
          loopTransport (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen (γ u) (hγcore u)) s t =
      Manifold.pathELength 𝓘(Real, E) γ s t :=
  (loopTransport_curve (I := I) g hEnorm p hL ha hfit hloc
    c hc hcLen hγ hγcore).2

private theorem transport_edist_le
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    {x y : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R}
    (hx : x ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a)
    (hy : y ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    riemannianEDistOf (CheegerGromovTaylor.Pullback.intrinsicPullMetric g hEnorm p hloc)
      (loopTransport g hEnorm p hL ha hfit hloc c hc hcLen x hx)
      (loopTransport g hEnorm p hL ha hfit hloc c hc hcLen y hy) ≤
      riemannianEDistOf (CheegerGromovTaylor.Pullback.intrinsicPullMetric g hEnorm p hloc) x y := by
  classical
  let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  obtain ⟨join, hjoin, _⟩ :=
    intrinsicCore_jensen_min (I := I) g hEnorm p hR h4aR hloc
      hK hsmall hRm
  have hspec := hjoin x hx y hy
  let γp : Path x y := {
    toFun := fun t => join x y t
    continuous_toFun := hspec.1.continuous.comp continuous_subtype_val
    source' := hspec.2.2.1
    target' := hspec.2.2.2.1 }
  let γ : Real → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R := γp.extend
  have hγC1 :
      ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) 1 γ
        (Set.Icc (0 : Real) 1) := by
    refine (hspec.1.of_le (by decide)).contMDiffOn.congr ?_
    intro t ht
    with_unfolding_all exact γp.extend_apply ht
  have hγcore :
      ∀ t : Real, γ t ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a := by
    intro t
    have htRange : γp.extend t ∈ Set.range γp.extend := ⟨t, rfl⟩
    rw [γp.extend_range] at htRange
    obtain ⟨u, hu⟩ := htRange
    change γp.extend t ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a
    rw [← hu]
    exact hspec.2.2.2.2.2.2 u u.property
  have hjlen : γp.riemannianELength (I := 𝓘(Real, E)) =
      riemannianEDistOf gPull x y := by
    calc
      γp.riemannianELength (I := 𝓘(Real, E)) =
          Manifold.pathELength 𝓘(Real, E) (join x y) 0 1 := by
        apply Manifold.pathELength_congr
        intro t ht
        exact γp.extend_apply ht
      _ = riemannianEDistOf gPull x y :=
        coreJoin_len g hEnorm p hR h4aR hloc hx hy
          hspec.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2.1
  change riemannianEDistOf (CheegerGromovTaylor.Pullback.intrinsicPullMetric g hEnorm p hloc)
    (loopTransport g hEnorm p hL ha hfit hloc c hc hcLen x hx)
    (loopTransport g hEnorm p hL ha hfit hloc c hc hcLen y hy) ≤
    riemannianEDistOf (CheegerGromovTaylor.Pullback.intrinsicPullMetric g hEnorm p hloc) x y
  rw [transport_eq g hEnorm p hL ha hfit hloc c hc hcLen x hx,
    transport_eq g hEnorm p hL ha hfit hloc c hc hcLen y hy,
    pull_metric_eq g hEnorm p hloc]
  refine NormalCoordinates.riemannianEDistOf_loopTransport_le_of_path g p
    (complete_domain g hEnorm p R) (by rw [framed_exp_eq g hEnorm p]; exact hloc) c hc
    γp ?_ (fun t => transport_budget g hEnorm p hL ha hfit c hc hcLen (γ t) (hγcore t)) ?_
  · exact hγC1
  · have h := congrArg (fun gm : SmoothRiemannianMetric 𝓘(Real, E)
        (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) =>
        let : RiemannianBundle (TangentSpace 𝓘(Real, E) :
            CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R → Type _) := ⟨gm.toRiemannianMetric⟩
        γp.riemannianELength (I := 𝓘(Real, E)) = riemannianEDistOf gm x y)
      (pull_metric_eq g hEnorm p hloc)
    exact h.mp hjlen

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem loopTransport_nonexp
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    {x y : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R}
    (hx : x ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a)
    (hy : y ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
    letI : RiemannianBundle
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
    letI : ConnectedSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
      Subtype.connectedSpace (isConnected_ball hR)
    letI : MetricSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
      HopfRinow.riemMetricSpace
        (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    dist
        (loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen x hx)
        (loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen y hy) ≤
      dist x y := by
  classical
  let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
  let : ConnectedSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
    Subtype.connectedSpace (isConnected_ball hR)
  let : MetricSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
    HopfRinow.riemMetricSpace
      (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
  have hed := transport_edist_le g hEnorm p hR h4aR hL ha hfit hloc
    hK hsmall hRm c hc hcLen hx hy
  have hedReal :
      (riemannianEDist 𝓘(Real, E)
        (loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen x hx)
        (loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen y hy)).toReal ≤
      (riemannianEDist 𝓘(Real, E) x y).toReal :=
    ENNReal.toReal_mono
      (riemannianEDist_ne_top (I := 𝓘(Real, E)) x y) hed
  calc
    dist
          (loopTransport (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen x hx)
          (loopTransport (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen y hy) =
        (riemannianEDist 𝓘(Real, E)
          (loopTransport (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen x hx)
          (loopTransport (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen y hy)).toReal :=
      HopfRinow.riemMetric_dist_eq
        (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) _ _
    _ ≤ (riemannianEDist 𝓘(Real, E) x y).toReal := hedReal
    _ = dist x y :=
      (HopfRinow.riemMetric_dist_eq
        (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) x y).symm

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem loopIter_nonexp
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (n : Nat) {x y : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R}
    (hx :
      ∀ k < n,
        ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[k]) x ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a)
    (hy :
      ∀ k < n,
        ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[k]) y ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
    letI : RiemannianBundle
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
    letI : ConnectedSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
      Subtype.connectedSpace (isConnected_ball hR)
    letI : MetricSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
      HopfRinow.riemMetricSpace
        (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    dist
        (((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[n]) x)
        (((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[n]) y) ≤
      dist x y := by
  let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
  let : ConnectedSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
    Subtype.connectedSpace (isConnected_ball hR)
  let : MetricSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
    HopfRinow.riemMetricSpace
      (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
  let T : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R :=
    loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen
  change dist ((T^[n]) x) ((T^[n]) y) ≤ dist x y
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hxn : (T^[n]) x ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a :=
        hx n (Nat.lt_succ_self n)
      have hyn : (T^[n]) y ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a :=
        hy n (Nat.lt_succ_self n)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc
        dist (T ((T^[n]) x)) (T ((T^[n]) y)) =
            dist
              (loopTransport (I := I) g hEnorm p hL ha hfit hloc
                c hc hcLen ((T^[n]) x) hxn)
              (loopTransport (I := I) g hEnorm p hL ha hfit hloc
                c hc hcLen ((T^[n]) y) hyn) := by
                  exact congrArg₂ dist
                    (loopTransportExt_eq (I := I) g hEnorm p
                      hL ha hfit hloc c hc hcLen ((T^[n]) x) hxn)
                    (loopTransportExt_eq (I := I) g hEnorm p
                      hL ha hfit hloc c hc hcLen ((T^[n]) y) hyn)
        _ ≤ dist ((T^[n]) x) ((T^[n]) y) :=
          loopTransport_nonexp (I := I) g hEnorm p hR h4aR
            hL ha hfit hloc hK hsmall hRm c hc hcLen hxn hyn
        _ ≤ dist x y :=
          ih (fun k hk => hx k (hk.trans (Nat.lt_succ_self n)))
            (fun k hk => hy k (hk.trans (Nat.lt_succ_self n)))

theorem loopTransport_ne
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a : Real} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    (z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    (hz : z ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    loopTransport (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen z hz ≠ z := by
  rw [transport_eq g hEnorm p hL ha hfit hloc c hc hcLen z hz]
  have hR : 0 < R := (add_nonneg hL ha).trans_lt hfit
  have hcR : c.riemannianELength (I := I) < ENNReal.ofReal R :=
    hcLen.trans ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith))
  apply NormalCoordinates.loopTransport_ne_of_lift_end_ne
  · rw [framed_exp_eq g hEnorm p]
    exact ⟨A.contDiff.continuousOn, A.start,
      fun t ht => ⟨A.maps_ball hR hcR ht, A.lifts ht⟩⟩
  · exact hA

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem intrinsicCore_center
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R a r K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (points : ι → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    (hr : 0 < r) (h2ra : 2 * r < a)
    (hpts : ∀ i : ι, ‖(points i : E)‖ < r) :
    let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
    letI : RiemannianBundle
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
    letI : ConnectedSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
      Subtype.connectedSpace (isConnected_ball hR)
    letI : MetricSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
      HopfRinow.riemMetricSpace
        (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    ∃ c ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a,
      (∀ z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R,
        CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points c ≤
          CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points z) ∧
      ∀ y : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R,
        (∀ z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R,
          CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points y ≤
            CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points z) →
        y = c := by
  classical
  let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
  let : ConnectedSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
    Subtype.connectedSpace (isConnected_ball hR)
  let : MetricSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
    HopfRinow.riemMetricSpace
      (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
  let z₀ := CheegerGromovTaylor.Pullback.intrinsicZero (E := E) hR
  have ha : 0 < a := by linarith
  have haR : a < R := by linarith
  have hra : r < a := by linarith
  have hzeroDist :
      ∀ q : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R, dist z₀ q = ‖(q : E)‖ := by
    intro q
    calc
      dist z₀ q =
          (riemannianEDist 𝓘(Real, E) z₀ q).toReal :=
        HopfRinow.riemMetric_dist_eq
          (I := 𝓘(Real, E))
          (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) z₀ q
      _ = (riemannianEDistOf
          (I := 𝓘(Real, E)) gPull z₀ q).toReal := rfl
      _ = (ENNReal.ofReal ‖(q : E)‖).toReal := by
        rw [CheegerGromovTaylor.Pullback.intrinsicPull_dist_zero (I := I) g hEnorm p hR hloc q]
      _ = ‖(q : E)‖ := ENNReal.toReal_ofReal (norm_nonneg _)
  have hptsCore : ∀ i : ι, points i ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a := by
    intro i
    exact (hpts i).le.trans hra.le
  obtain ⟨join, hjensen⟩ :=
    intrinsicCore_jensen (I := I) g hEnorm p hR h4aR hloc hK hsmall hRm
  have hfar :
      ∀ q : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R,
        q ∉ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a → 2 * r ≤ dist z₀ q := by
    intro q hq
    have haq : a < ‖(q : E)‖ := by
      rw [CheegerGromovTaylor.Pullback.mem_intrCore] at hq
      exact lt_of_not_ge hq
    rw [hzeroDist q]
    linarith
  let i₀ : ι := Classical.choice inferInstance
  exact CenterOfMass.exists_unique_global
    (fun _ : ι => (1 : Real)) points
    (CheegerGromovTaylor.Pullback.intrinsicCore_compact (E := E) haR)
    (CheegerGromovTaylor.Pullback.intrinsicZero_mem (E := E) hR ha.le) hr
    (fun i => by
      rw [hzeroDist (points i)]
      exact hpts i)
    hfar (fun _ => by norm_num) ⟨i₀, by norm_num⟩
    (fun i => hjensen (points i) (hptsCore i))

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem intrinsicCycle_center
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 < L)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    {n : Nat} [NeZero n]
    (points : Fin n → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    (hptsCore : ∀ i, points i ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
    letI : RiemannianBundle
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
    letI : ConnectedSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
      Subtype.connectedSpace (isConnected_ball hR)
    letI : MetricSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
      HopfRinow.riemMetricSpace
        (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    ∀ (_ :
        ∀ i, dist (points 0) (points i) ≤ (i.val : Real) * L)
      (_ :
        ∀ q : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R,
          q ∉ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a →
            (n : Real) * L < dist (points 0) q),
      ∃ c ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a,
      (∀ z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R,
        CenterOfMass.metricEnergy (fun _ : Fin n => (1 : Real)) points c ≤
          CenterOfMass.metricEnergy (fun _ : Fin n => (1 : Real)) points z) ∧
      ∀ y : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R,
        (∀ z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R,
          CenterOfMass.metricEnergy (fun _ : Fin n => (1 : Real)) points y ≤
            CenterOfMass.metricEnergy (fun _ : Fin n => (1 : Real)) points z) →
        y = c := by
  classical
  let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
  let : ConnectedSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
    Subtype.connectedSpace (isConnected_ball hR)
  let : MetricSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
    HopfRinow.riemMetricSpace
      (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
  dsimp only
  intro hgraded hfar
  have haR : a < R := by
    linarith
  obtain ⟨join, hjensen⟩ :=
    intrinsicCore_jensen (I := I) g hEnorm p hR h4aR hloc hK hsmall hRm
  have henergy :
      ∀ q : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R,
        q ∉ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a →
          CenterOfMass.metricEnergy
              (fun _ : Fin n => (1 : Real)) points (points 0) <
            CenterOfMass.metricEnergy
              (fun _ : Fin n => (1 : Real)) points q := by
    intro q hq
    have hterm :
        ∀ i : Fin n,
          dist (points 0) (points i) ^ 2 <
            dist q (points i.rev) ^ 2 := by
      intro i
      have hval :
          i.val + i.rev.val + 1 = n := by
        simp only [Fin.rev, Fin.val_mk]
        omega
      have hpair :
          (i.val : Real) * L + (i.rev.val : Real) * L <
            (n : Real) * L := by
        have hvalReal :
            (i.val : Real) + (i.rev.val : Real) + 1 = (n : Real) := by
          exact_mod_cast hval
        nlinarith
      have htri :
          dist (points 0) q ≤
            dist (points 0) (points i.rev) + dist (points i.rev) q :=
        dist_triangle _ _ _
      have hdist :
          dist (points 0) (points i) < dist q (points i.rev) := by
        have hqfar := hfar q hq
        have hi := hgraded i
        have hirev := hgraded i.rev
        rw [dist_comm (points i.rev) q] at htri
        have hsum :
            (i.val : Real) * L + (i.rev.val : Real) * L <
              dist (points 0) (points i.rev) + dist q (points i.rev) :=
          (hpair.trans hqfar).trans_le htri
        have hiright :
            (i.val : Real) * L < dist q (points i.rev) := by
          linarith
        exact hi.trans_lt hiright
      exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hdist
    have hsum :
        (∑ i : Fin n, dist (points 0) (points i) ^ 2) <
          ∑ i : Fin n, dist q (points i.rev) ^ 2 := by
      apply Finset.sum_lt_sum
      · intro i _
        exact (hterm i).le
      · exact ⟨0, Finset.mem_univ _, hterm 0⟩
    have hrev :
        (∑ i : Fin n, dist q (points i.rev) ^ 2) =
          ∑ i : Fin n, dist q (points i) ^ 2 := by
      simpa only [Fin.revPerm_apply] using
        (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n))
          (fun i : Fin n => dist q (points i) ^ 2))
    unfold CenterOfMass.metricEnergy
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    simpa only [one_mul] using hsum.trans_eq hrev
  exact CenterOfMass.exists_global_of_lt
    (fun _ : Fin n => (1 : Real)) points
    (CheegerGromovTaylor.Pullback.intrinsicCore_compact (E := E) haR) (hptsCore 0)
    henergy (fun _ => by norm_num) ⟨0, by norm_num⟩
    (fun i => hjensen (points i) (hptsCore i))

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem intrinsicCycle_not_fin
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (hLpos : 0 < L) (ha : 0 ≤ a)
    (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    {n : Nat} [NeZero n]
    (points : Fin n → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    (hptsCore : ∀ i, points i ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a) :
    let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
    letI : RiemannianBundle
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
    letI : ConnectedSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
      Subtype.connectedSpace (isConnected_ball hR)
    letI : MetricSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
      HopfRinow.riemMetricSpace
        (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    ∀ (_ :
        ∀ i, dist (points 0) (points i) ≤ (i.val : Real) * L)
      (_ :
        ∀ q : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R,
          q ∉ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a →
            (n : Real) * L < dist (points 0) q)
      (e : Equiv.Perm (Fin n)),
      ¬ ∀ i : Fin n,
        loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen (points i) (hptsCore i) = points (e i) := by
  classical
  let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
  let : ConnectedSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
    Subtype.connectedSpace (isConnected_ball hR)
  let : MetricSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
    HopfRinow.riemMetricSpace
      (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
  dsimp only
  intro hgraded hfar e hperm
  obtain ⟨z, hz, hzmin, hzuniq⟩ :=
    intrinsicCycle_center (I := I) g hEnorm p hR h4aR hLpos
      hloc hK hsmall hRm points hptsCore hgraded hfar
  let T : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R :=
    fun q =>
      if hq : q ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a then
        loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen q hq
      else q
  have hTpts : ∀ i : Fin n, T (points i) = points (e i) := by
    intro i
    simp only [T, dite_eq_left (hptsCore i)]
    exact hperm i
  have hTdist :
      ∀ i : Fin n, dist (T z) (T (points i)) ≤ dist z (points i) := by
    intro i
    simp only [T, dite_eq_left hz, dite_eq_left (hptsCore i)]
    exact
      loopTransport_nonexp (I := I) g hEnorm p hR h4aR
        hL ha hfit hloc hK hsmall hRm c hc hcLen hz (hptsCore i)
  have hfixT : T z = z :=
    CenterOfMass.fixed_of_nonexp
      (fun _ : Fin n => (1 : Real)) points T e z hzmin hzuniq
      (fun _ => by norm_num) (fun _ => rfl) hTpts hTdist
  have hfix :
      loopTransport (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen z hz = z := by
    simpa only [T, dite_eq_left hz] using hfixT
  exact
    (loopTransport_ne (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen A hA z hz) hfix

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem intrinsicOrbit_not_finite
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a r K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    {ι : Type*} [Finite ι] [Nonempty ι]
    (points : ι → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    (hr : 0 < r) (h2ra : 2 * r < a)
    (hpts : ∀ i : ι, ‖(points i : E)‖ < r)
    (e : ι ≃ ι) :
    let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
    letI : RiemannianBundle
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
    letI : ConnectedSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
      Subtype.connectedSpace (isConnected_ball hR)
    letI : MetricSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
      HopfRinow.riemMetricSpace
        (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    ¬ ∀ i : ι, ∀ hi : points i ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a,
      loopTransport (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen (points i) hi = points (e i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
  let : ConnectedSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
    Subtype.connectedSpace (isConnected_ball hR)
  let : MetricSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
    HopfRinow.riemMetricSpace
      (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
  change
    ¬ ∀ i : ι, ∀ hi : points i ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a,
      loopTransport (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen (points i) hi = points (e i)
  intro hperm
  have hra : r < a := by linarith
  have hptsCore :
      ∀ i : ι, points i ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a := by
    intro i
    exact (hpts i).le.trans hra.le
  obtain ⟨z, hz, hzmin, hzuniq⟩ :=
    intrinsicCore_center (I := I) g hEnorm p hR h4aR hloc
      hK hsmall hRm points hr h2ra hpts
  let T : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R :=
    fun q =>
      if hq : q ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a then
        loopTransport (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen q hq
      else q
  have hTpts :
      ∀ i : ι, T (points i) = points (e i) := by
    intro i
    simp only [T, dite_eq_left (hptsCore i)]
    exact hperm i (hptsCore i)
  have hTdist :
      ∀ i : ι, dist (T z) (T (points i)) ≤ dist z (points i) := by
    intro i
    simp only [T, dite_eq_left hz, dite_eq_left (hptsCore i)]
    exact
      loopTransport_nonexp (I := I) g hEnorm p hR h4aR
        hL ha hfit hloc hK hsmall hRm c hc hcLen hz (hptsCore i)
  have hfixT : T z = z :=
    CenterOfMass.fixed_of_nonexp
      (fun _ : ι => (1 : Real)) points T e z hzmin hzuniq
      (fun _ => by norm_num) (fun _ => rfl) hTpts hTdist
  have hfix :
      loopTransport (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen z hz = z := by
    simpa only [T, dite_eq_left hz] using hfixT
  exact
    (loopTransport_ne (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen A hA z hz) hfix

theorem intrinsicIter_ne
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a r K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    {n : Nat} [NeZero n]
    (hr : 0 < r) (h2ra : 2 * r < a)
    (q : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    (hiter :
      ∀ j < n,
        ‖(((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[j]) q : E)‖ < r) :
    ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen)^[n]) q ≠ q := by
  classical
  let T : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R :=
    loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen
  change (T^[n]) q ≠ q
  intro hperiod
  let points : ZMod n → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R :=
    fun i => (T^[i.val]) q
  have hpts :
      ∀ i : ZMod n, ‖(points i : E)‖ < r := by
    intro i
    exact hiter i.val (ZMod.val_lt i)
  have hnot :
      ¬ ∀ i : ZMod n,
        ∀ hi : points i ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a,
          loopTransport (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen (points i) hi =
              points ((Equiv.addRight (1 : ZMod n)) i) := by
    simpa only using
      (intrinsicOrbit_not_finite (I := I) g hEnorm p hR h4aR
        hL ha hfit hloc hK hsmall hRm c hc hcLen A hA
        points hr h2ra hpts (Equiv.addRight (1 : ZMod n)))
  apply hnot
  intro i hi
  rw [← loopTransportExt_eq (I := I) g hEnorm p hL ha hfit hloc
    c hc hcLen (points i) hi]
  change T ((T^[i.val]) q) =
    (T^[((Equiv.addRight (1 : ZMod n)) i).val]) q
  rw [← Function.iterate_succ_apply' T i.val q]
  have hval :
      ((Equiv.addRight (1 : ZMod n)) i).val =
        (i.val + 1) % n := by
    change (i + 1).val = (i.val + 1) % n
    rw [ZMod.val_add]
    have hone : ZMod.val (1 : ZMod n) = 1 % n := by
      simpa using ZMod.val_natCast n 1
    rw [hone]
    by_cases hn1 : n = 1
    · subst n
      norm_num
    · have h1n : 1 < n := by
        have hnPos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
        omega
      rw [Nat.mod_eq_of_lt h1n]
  rw [hval]
  by_cases hiNext : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hiNext]
  · have hiEq : i.val + 1 = n := by
      have hiLt := ZMod.val_lt i
      omega
    have hmod : (i.val + 1) % n = 0 := by
      rw [hiEq, Nat.mod_self]
    rw [hmod, Function.iterate_zero_apply]
    have hiSucc : i.val.succ = n := by
      omega
    rw [hiSucc, hperiod]

private theorem intrinsicIter_ne_of_lt
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a r K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    {i j : Nat} (hij : i < j)
    (hr : 0 < r) (h2ra : 2 * r < a)
    (q : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    (hiter :
      ∀ k < j,
        ‖(((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[k]) q : E)‖ < r) :
    ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen)^[i]) q ≠
      ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen)^[j]) q := by
  let T : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R :=
    loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen
  change (T^[i]) q ≠ (T^[j]) q
  intro heq
  have hnPos : 0 < j - i := Nat.sub_pos_of_lt hij
  let : NeZero (j - i) := ⟨Nat.ne_of_gt hnPos⟩
  have hsub :
      ∀ m < j - i,
        ‖((T^[m]) ((T^[i]) q) : E)‖ < r := by
    intro m hm
    rw [← Function.iterate_add_apply]
    have hmj : m + i < j := by
      omega
    exact hiter (m + i) hmj
  have hcycle :
      (T^[j - i]) ((T^[i]) q) = (T^[i]) q := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact heq.symm
  exact
    (intrinsicIter_ne (I := I) g hEnorm p hR h4aR hL ha hfit hloc
      hK hsmall hRm c hc hcLen A hA (n := j - i)
      hr h2ra ((T^[i]) q) hsub) hcycle

theorem intrinsicIter_injective
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a r K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    (N : Nat) (hr : 0 < r) (h2ra : 2 * r < a)
    (hNL : (N : Real) * L < r) :
    Function.Injective
      (fun i : Fin (N + 1) =>
        ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[i.val]) (CheegerGromovTaylor.Pullback.intrinsicZero (E := E) hR)) := by
  have hra : r < a := by
    linarith
  have hbound :
      ∀ k ≤ N,
        ‖(((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[k]) (CheegerGromovTaylor.Pullback.intrinsicZero (E := E) hR) : E)‖ < r := by
    intro k hk
    have hkCast : (k : Real) ≤ (N : Real) := by
      exact_mod_cast hk
    have hkMul : (k : Real) * L ≤ (N : Real) * L :=
      mul_le_mul_of_nonneg_right hkCast hL
    have hka : (k : Real) * L < a :=
      (hkMul.trans_lt hNL).trans hra
    exact
      (intrinsicIter_norm (I := I) g hEnorm p hR hL ha hfit hloc
        c hc hcLen k hka).trans_lt (hkMul.trans_lt hNL)
  intro i j heq
  apply Fin.ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · exact
      (intrinsicIter_ne_of_lt (I := I) g hEnorm p hR h4aR
        hL ha hfit hloc hK hsmall hRm c hc hcLen A hA
        hij hr h2ra (CheegerGromovTaylor.Pullback.intrinsicZero (E := E) hR)
        (fun k hk =>
          hbound k
            (hk.le.trans (Nat.lt_succ_iff.mp j.isLt)))) heq
  · exact
      (intrinsicIter_ne_of_lt (I := I) g hEnorm p hR h4aR
        hL ha hfit hloc hK hsmall hRm c hc hcLen A hA
        hji hr h2ra (CheegerGromovTaylor.Pullback.intrinsicZero (E := E) hR)
        (fun k hk =>
          hbound k
            (hk.le.trans (Nat.lt_succ_iff.mp i.isLt)))) heq.symm

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem intrinsicIter_injective_of_nonzero_frameLift
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    (N : Nat) (hNLa : (N : Real) * L < a) :
    Function.Injective
      (fun i : Fin (N + 1) =>
        ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[i.val]) (CheegerGromovTaylor.Pullback.intrinsicZero (E := E) hR)) := by
  classical
  let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
  let : ConnectedSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
    Subtype.connectedSpace (isConnected_ball hR)
  let : MetricSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
    HopfRinow.riemMetricSpace
      (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
  let z₀ := CheegerGromovTaylor.Pullback.intrinsicZero (E := E) hR
  let T : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R :=
    loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen
  have hLpos : 0 < L := by
    exact ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hcLen)
  have hzeroDist :
      ∀ q : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R, dist z₀ q = ‖(q : E)‖ := by
    intro q
    calc
      dist z₀ q =
          (riemannianEDist 𝓘(Real, E) z₀ q).toReal :=
        HopfRinow.riemMetric_dist_eq
          (I := 𝓘(Real, E))
          (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) z₀ q
      _ = (riemannianEDistOf
          (I := 𝓘(Real, E)) gPull z₀ q).toReal := rfl
      _ = (ENNReal.ofReal ‖(q : E)‖).toReal := by
        rw [CheegerGromovTaylor.Pullback.intrinsicPull_dist_zero (I := I) g hEnorm p hR hloc q]
      _ = ‖(q : E)‖ := ENNReal.toReal_ofReal (norm_nonneg _)
  have hbound :
      ∀ k ≤ N, ‖((T^[k]) z₀ : E)‖ ≤ (k : Real) * L := by
    intro k hk
    have hkCast : (k : Real) ≤ (N : Real) := by
      exact_mod_cast hk
    have hkMul : (k : Real) * L ≤ (N : Real) * L :=
      mul_le_mul_of_nonneg_right hkCast hL
    exact
      intrinsicIter_norm (I := I) g hEnorm p hR hL ha hfit hloc
        c hc hcLen k (hkMul.trans_lt hNLa)
  have hcore :
      ∀ k ≤ N, (T^[k]) z₀ ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a := by
    intro k hk
    rw [CheegerGromovTaylor.Pullback.mem_intrCore]
    exact (hbound k hk).trans (by
      have hkCast : (k : Real) ≤ (N : Real) := by
        exact_mod_cast hk
      exact
        (mul_le_mul_of_nonneg_right hkCast hL).trans
          (hNLa.le))
  have hdistinct :
      ∀ {i j : Nat}, i < j → j ≤ N → (T^[i]) z₀ ≠ (T^[j]) z₀ := by
    intro i j hij hjN heq
    let n : Nat := j - i
    have hnPos : 0 < n := by
      dsimp only [n]
      exact Nat.sub_pos_of_lt hij
    let : NeZero n := ⟨Nat.ne_of_gt hnPos⟩
    let points : Fin n → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R :=
      fun k => (T^[i + k.val]) z₀
    have hptsCore :
        ∀ k : Fin n, points k ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a := by
      intro k
      have hikj : i + k.val < j := by
        dsimp only [n] at k
        omega
      exact hcore (i + k.val) (hikj.le.trans hjN)
    have hgraded :
        ∀ k : Fin n,
          dist (points 0) (points k) ≤ (k.val : Real) * L := by
      intro k
      have hiN : i ≤ N := hij.le.trans hjN
      have hkN : k.val ≤ N := by
        have hikj : i + k.val < j := by
          dsimp only [n] at k
          omega
        omega
      have hxCore :
          ∀ m < i, (T^[m]) z₀ ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a := by
        intro m hm
        exact hcore m (hm.le.trans hiN)
      have hyCore :
          ∀ m < i,
            (T^[m]) ((T^[k.val]) z₀) ∈
              CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a := by
        intro m hm
        rw [← Function.iterate_add_apply]
        have hmkj : m + k.val < j := by
          have hklt : k.val < n := k.isLt
          dsimp only [n] at hklt
          omega
        exact hcore (m + k.val) (hmkj.le.trans hjN)
      have hnonexp :
          dist ((T^[i]) z₀) ((T^[i]) ((T^[k.val]) z₀)) ≤
            dist z₀ ((T^[k.val]) z₀) := by
        exact loopIter_nonexp (I := I) g hEnorm p hR h4aR
          hL ha hfit hloc hK hsmall hRm c hc hcLen i
          hxCore hyCore
      change
        dist ((T^[i + 0]) z₀) ((T^[i + k.val]) z₀) ≤
          (k.val : Real) * L
      rw [Nat.add_zero, Function.iterate_add_apply]
      exact hnonexp.trans ((hzeroDist _).trans_le (hbound k.val hkN))
    have hfar :
        ∀ q : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R,
          q ∉ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a →
            (n : Real) * L < dist (points 0) q := by
      intro q hq
      have haq : a < ‖(q : E)‖ := by
        rw [CheegerGromovTaylor.Pullback.mem_intrCore] at hq
        exact lt_of_not_ge hq
      have hiN : i ≤ N := hij.le.trans hjN
      have hiDist :
          dist z₀ (points 0) ≤ (i : Real) * L := by
        change dist z₀ ((T^[i + 0]) z₀) ≤ (i : Real) * L
        rw [Nat.add_zero, hzeroDist]
        exact hbound i hiN
      have hjCast : (j : Real) ≤ (N : Real) := by
        exact_mod_cast hjN
      have hjMul : (j : Real) * L ≤ (N : Real) * L :=
        mul_le_mul_of_nonneg_right hjCast hL
      have hnAdd : n + i = j := by
        dsimp only [n]
        omega
      have hnAddReal : (n : Real) + (i : Real) = (j : Real) := by
        exact_mod_cast hnAdd
      have hnMul :
          (n : Real) * L + (i : Real) * L = (j : Real) * L := by
        rw [← add_mul, hnAddReal]
      have htri :
          dist z₀ q ≤ dist z₀ (points 0) + dist (points 0) q :=
        dist_triangle _ _ _
      rw [hzeroDist q] at htri
      apply (add_lt_add_iff_left (dist z₀ (points 0))).mp
      calc
        dist z₀ (points 0) + (n : Real) * L ≤
            (i : Real) * L + (n : Real) * L :=
          add_le_add hiDist le_rfl
        _ = (j : Real) * L := (add_comm _ _).trans hnMul
        _ < ‖(q : E)‖ := (hjMul.trans_lt hNLa).trans haq
        _ ≤ dist z₀ (points 0) + dist (points 0) q := htri
    let e : Equiv.Perm (Fin n) := Equiv.addRight (1 : Fin n)
    have hnot :
        ¬ ∀ k : Fin n,
          loopTransport (I := I) g hEnorm p hL ha hfit hloc
            c hc hcLen (points k) (hptsCore k) = points (e k) := by
      exact intrinsicCycle_not_fin (I := I) g hEnorm p hR h4aR
        hL hLpos ha hfit hloc hK hsmall hRm c hc hcLen A hA
        points hptsCore hgraded hfar e
    apply hnot
    intro k
    rw [← loopTransportExt_eq (I := I) g hEnorm p hL ha hfit hloc
      c hc hcLen (points k) (hptsCore k)]
    change T ((T^[i + k.val]) z₀) =
      (T^[i + (e k).val]) z₀
    rw [← Function.iterate_succ_apply' T (i + k.val) z₀]
    have hval : (e k).val = (k.val + 1) % n := by
      change ((k + 1 : Fin n).val) = (k.val + 1) % n
      simp only [Fin.val_add, Fin.val_one']
      calc
        (k.val + 1 % n) % n =
            (k.val % n + 1 % n) % n := by
              rw [Nat.mod_eq_of_lt k.isLt]
        _ = (k.val + 1) % n := (Nat.add_mod k.val 1 n).symm
    rw [hval]
    by_cases hkNext : k.val + 1 < n
    · rw [Nat.mod_eq_of_lt hkNext]
      congr 1
    · have hkEq : k.val + 1 = n := by
        omega
      have hmod : (k.val + 1) % n = 0 := by
        rw [hkEq, Nat.mod_self]
      rw [hmod, Nat.add_zero]
      have hlast : (i + k.val).succ = j := by
        omega
      rw [hlast]
      exact heq.symm
  intro i j heq
  apply Fin.ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · exact
      (hdistinct hij (Nat.lt_succ_iff.mp j.isLt)) heq
  · exact
      (hdistinct hji (Nat.lt_succ_iff.mp i.isLt)) heq.symm

theorem intrinsicIter_family
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a r K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    (N : Nat) (hr : 0 < r) (h2ra : 2 * r < a)
    (hNL : (N : Real) * L < r) :
    let points : Fin (N + 1) → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R :=
      fun i =>
        ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[i.val]) (CheegerGromovTaylor.Pullback.intrinsicZero (E := E) hR)
    Function.Injective points ∧
      (∀ i, intrinsicFramedExp (I := I) g hEnorm p (points i : E) = p) ∧
      ∀ i, ‖(points i : E)‖ ≤ (i.val : Real) * L := by
  dsimp only
  refine ⟨intrinsicIter_injective (I := I) g hEnorm p hR h4aR
    hL ha hfit hloc hK hsmall hRm c hc hcLen A hA N hr h2ra hNL,
    ?_, ?_⟩
  · intro i
    exact intrinsicIter_exp (I := I) g hEnorm p hR hL ha hfit hloc
      c hc hcLen i.val
  · intro i
    have hiN : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
    have hiCast : (i.val : Real) ≤ (N : Real) := by
      exact_mod_cast hiN
    have hiMul : (i.val : Real) * L ≤ (N : Real) * L :=
      mul_le_mul_of_nonneg_right hiCast hL
    have hra : r < a := by
      linarith
    have hia : (i.val : Real) * L < a :=
      (hiMul.trans_lt hNL).trans hra
    exact intrinsicIter_norm (I := I) g hEnorm p hR hL ha hfit hloc
      c hc hcLen i.val hia

theorem intrinsicIter_family_of_nonzero_frameLift
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    (N : Nat) (hNLa : (N : Real) * L < a) :
    let points : Fin (N + 1) → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R :=
      fun i =>
        ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
          c hc hcLen)^[i.val]) (CheegerGromovTaylor.Pullback.intrinsicZero (E := E) hR)
    Function.Injective points ∧
      (∀ i, intrinsicFramedExp (I := I) g hEnorm p (points i : E) = p) ∧
      ∀ i, ‖(points i : E)‖ ≤ (i.val : Real) * L := by
  dsimp only
  refine ⟨intrinsicIter_injective_of_nonzero_frameLift (I := I) g hEnorm p hR h4aR
    hL ha hfit hloc hK hsmall hRm c hc hcLen A hA N hNLa,
    ?_, ?_⟩
  · intro i
    exact intrinsicIter_exp (I := I) g hEnorm p hR hL ha hfit hloc
      c hc hcLen i.val
  · intro i
    have hiN : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
    have hiCast : (i.val : Real) ≤ (N : Real) := by
      exact_mod_cast hiN
    have hiMul : (i.val : Real) * L ≤ (N : Real) * L :=
      mul_le_mul_of_nonneg_right hiCast hL
    exact intrinsicIter_norm (I := I) g hEnorm p hR hL ha hfit hloc
      c hc hcLen i.val (hiMul.trans_lt hNLa)

private theorem intrinsicFiber_encard_ge_of_nonzero_frameLift
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    (N : Nat) (hNLa : (N : Real) * L < a) :
    (N + 1 : ENat) ≤
      (intrinsicFiber (I := I) g hEnorm p p a).encard := by
  let points : Fin (N + 1) → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R :=
    fun i =>
      ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen)^[i.val]) (CheegerGromovTaylor.Pullback.intrinsicZero (E := E) hR)
  have hfamily :
      Function.Injective points ∧
        (∀ i, intrinsicFramedExp (I := I) g hEnorm p (points i : E) = p) ∧
        ∀ i, ‖(points i : E)‖ ≤ (i.val : Real) * L := by
    simpa only [points] using
      (intrinsicIter_family_of_nonzero_frameLift (I := I) g hEnorm p hR h4aR
        hL ha hfit hloc hK hsmall hRm c hc hcLen A hA
        N hNLa)
  let pointsE : Fin (N + 1) → E := fun i => (points i : E)
  have hinjE : Function.Injective pointsE := by
    intro i j hij
    apply hfamily.1
    apply Subtype.ext
    exact hij
  have hrange :
      Set.range pointsE ⊆ intrinsicFiber (I := I) g hEnorm p p a := by
    rintro z ⟨i, rfl⟩
    constructor
    · rw [Metric.mem_ball, dist_zero_right]
      have hiN : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
      have hiCast : (i.val : Real) ≤ (N : Real) := by
        exact_mod_cast hiN
      have hiMul : (i.val : Real) * L ≤ (N : Real) * L :=
        mul_le_mul_of_nonneg_right hiCast hL
      exact hfamily.2.2 i |>.trans_lt (hiMul.trans_lt hNLa)
    · exact hfamily.2.1 i
  calc
    (N + 1 : ENat) = ENat.card (Fin (N + 1)) := by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      norm_num
    _ ≤ (Set.range pointsE).encard := le_of_eq hinjE.encard_range.symm
    _ ≤ (intrinsicFiber (I := I) g hEnorm p p a).encard :=
      Set.encard_le_encard hrange

theorem intrinsicFiber_encard_ge_of_riemannianEDist_lt
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    (N : Nat) (hNLa : (N : Real) * L < a)
    {q : M} {s : Real}
    (has : a + s < R)
    (hqs : riemannianEDist I p q < ENNReal.ofReal s) :
    (N + 1 : ENat) ≤
      (intrinsicFiber (I := I) g hEnorm p q (a + s)).encard := by
  exact
    (intrinsicFiber_encard_ge_of_nonzero_frameLift (I := I) g hEnorm p hR h4aR
      hL ha hfit hloc hK hsmall hRm c hc hcLen A hA
      N hNLa).trans
      (fiber_encard_le (I := I) g hEnorm hqs has hloc)

theorem intrinsicFiber_encard_ge
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a r K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    (N : Nat) (hr : 0 < r) (h2ra : 2 * r < a)
    (hNL : (N : Real) * L < r) :
    (N + 1 : ENat) ≤
      (intrinsicFiber (I := I) g hEnorm p p r).encard := by
  let points : Fin (N + 1) → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R :=
    fun i =>
      ((loopTransportExt (I := I) g hEnorm p hL ha hfit hloc
        c hc hcLen)^[i.val]) (CheegerGromovTaylor.Pullback.intrinsicZero (E := E) hR)
  have hfamily :
      Function.Injective points ∧
        (∀ i, intrinsicFramedExp (I := I) g hEnorm p (points i : E) = p) ∧
        ∀ i, ‖(points i : E)‖ ≤ (i.val : Real) * L := by
    simpa only [points] using
      (intrinsicIter_family (I := I) g hEnorm p hR h4aR
        hL ha hfit hloc hK hsmall hRm c hc hcLen A hA
        N hr h2ra hNL)
  let pointsE : Fin (N + 1) → E := fun i => (points i : E)
  have hinjE : Function.Injective pointsE := by
    intro i j hij
    apply hfamily.1
    apply Subtype.ext
    exact hij
  have hrange :
      Set.range pointsE ⊆ intrinsicFiber (I := I) g hEnorm p p r := by
    rintro z ⟨i, rfl⟩
    constructor
    · rw [Metric.mem_ball, dist_zero_right]
      have hiN : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
      have hiCast : (i.val : Real) ≤ (N : Real) := by
        exact_mod_cast hiN
      have hiMul : (i.val : Real) * L ≤ (N : Real) * L :=
        mul_le_mul_of_nonneg_right hiCast hL
      exact hfamily.2.2 i |>.trans_lt (hiMul.trans_lt hNL)
    · exact hfamily.2.1 i
  calc
    (N + 1 : ENat) = ENat.card (Fin (N + 1)) := by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      norm_num
    _ ≤ (Set.range pointsE).encard := le_of_eq hinjE.encard_range.symm
    _ ≤ (intrinsicFiber (I := I) g hEnorm p p r).encard :=
      Set.encard_le_encard hrange

theorem intrinsicFiber_count_ge
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R L a r K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hfit : L + a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hcLen : Path.riemannianELength (I := I) c < ENNReal.ofReal L)
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0)
    (N : Nat) (hr : 0 < r) (h2ra : 2 * r < a)
    (hNL : (N : Real) * L < r)
    {q : M} {s : Real}
    (hrs : r + s < R)
    (hqs : riemannianEDist I p q < ENNReal.ofReal s) :
    (N + 1 : ENat) ≤
      (intrinsicFiber (I := I) g hEnorm p q (r + s)).encard :=
  (intrinsicFiber_encard_ge (I := I) g hEnorm p hR h4aR
    hL ha hfit hloc hK hsmall hRm c hc hcLen A hA
    N hr h2ra hNL).trans
    (fiber_encard_le (I := I) g hEnorm hqs hrs hloc)

attribute [-instance] Subtype.metricSpace Subtype.pseudoMetricSpace in
theorem intrinsicCore_center_fix
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (p : M) {R a K : Real} (hR : 0 < R) (h4aR : 4 * a < R)
    (hloc :
      IsLocalDiffeomorphOn 𝓘(Real, E) I ∞
        (intrinsicFramedExp (I := I) g hEnorm p)
        (Metric.ball (0 : E) R))
    (hK : 0 ≤ K)
    (hsmall : K * (2 * a) ^ 2 < (Real.pi / 2) ^ 2)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (points : ι → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    (hptsS : ∀ i : ι, points i ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a)
    (T : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R → CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    (e : ι ≃ ι)
    (hmap : MapsTo T (CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a)
      (CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a))
    (hperm : ∀ i : ι, T (points i) = points (e i)) :
    let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
    letI : RiemannianBundle
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
          TangentSpace 𝓘(Real, E) z) :=
      ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
    letI : ConnectedSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
      Subtype.connectedSpace (isConnected_ball hR)
    letI : MetricSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
      HopfRinow.riemMetricSpace
        (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
    (∀ x ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a,
      ∀ y ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a,
        dist (T x) (T y) = dist x y) →
      ∃! c : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R,
        c ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a ∧
          (∀ z ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a,
            CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points c ≤
              CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points z) ∧
          T c = c := by
  classical
  let gPull := CheegerGromovTaylor.Pullback.intrinsicPullMetric (I := I) g hEnorm p hloc
  let : RiemannianBundle
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun z : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R ↦
        TangentSpace 𝓘(Real, E) z) :=
    ⟨gPull.inner, gPull.contMDiff.continuous, by intro z v w; rfl⟩
  let : ConnectedSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
    Subtype.connectedSpace (isConnected_ball hR)
  let i₀ : ι := Classical.choice inferInstance
  have ha : 0 ≤ a :=
    (norm_nonneg (points i₀ : E)).trans (hptsS i₀)
  have haR : a < R := by linarith
  let : MetricSpace (CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R) :=
    HopfRinow.riemMetricSpace
      (I := 𝓘(Real, E)) (M := CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R)
  change
    (∀ x ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a,
      ∀ y ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a,
        dist (T x) (T y) = dist x y) →
      ∃! c : CheegerGromovTaylor.Pullback.intrinsicPullBall (E := E) R,
        c ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a ∧
          (∀ z ∈ CheegerGromovTaylor.Pullback.intrinsicCore (E := E) R a,
            CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points c ≤
              CenterOfMass.metricEnergy (fun _ : ι => (1 : Real)) points z) ∧
          T c = c
  intro hdist
  obtain ⟨join, hjensen⟩ :=
    intrinsicCore_jensen (I := I) g hEnorm p hR h4aR hloc hK hsmall hRm
  exact CenterOfMass.exists_fixed_center
    (fun _ : ι => (1 : Real)) points
    (CheegerGromovTaylor.Pullback.intrinsicCore_compact (E := E) haR)
    ⟨points i₀, hptsS i₀⟩
    (fun _ => by norm_num) ⟨i₀, by norm_num⟩
    (fun i => hjensen (points i) (hptsS i))
    T e hmap (fun _ => rfl) hperm hptsS hdist




end DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
end

end

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold MeasureTheory Metric Set
open scoped ENNReal Manifold

namespace DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius

open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
open DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [CompleteSpace E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance Basic.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
local instance Basic.instBorelSpace_differentialGeometry_1 : BorelSpace M := ⟨rfl⟩

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

noncomputable def intrinsicPullVol
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (R : Real) : ENNReal :=
  ∫⁻ z in ball (0 : E) R,
    ENNReal.ofReal
      (curveDensity (I := I) g
        (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p
          (NormalCoordinates.normalFrame (I := I) g p z))
        (fun i t =>
          Variation.intrinsicJacobi (I := I) g hEnorm p
            (NormalCoordinates.normalFrame (I := I) g p z)
            ((NormalCoordinates.normalBasis (I := I) g p) i) t)
        1)
    ∂(volume : Measure E)

omit [CompleteSpace E] [ConnectedSpace M] in
theorem intrinsicPullVol_le_hyperbolic
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) {q R : Real} (hq : 0 ≤ q) (hR : 0 < R)
    (hno : ∀ z, z ∈ ball (0 : E) R → z ≠ 0 →
      ∀ t, t ∈ Ioo (0 : Real) 1 →
        ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
          ((t • NormalCoordinates.normalFrame (I := I) g p z :
            TangentSpace I p) : E))
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2))) :
    intrinsicPullVol (I := I) g hEnorm p R ≤
      (volume : Measure E).toSphere Set.univ *
        ENNReal.ofReal
          (Volume.Bishop.hyperbolicRadialVolume q (Module.finrank Real E - 1) R) := by
  classical
  let : Nontrivial E :=
    Module.nontrivial_of_finrank_pos
      (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E)))
  let L : E ≃L[Real] E := NormalCoordinates.normalFrame (I := I) (E := E) g p
  let Dn : E → Real := fun z =>
    curveDensity (I := I) g
      (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (L z))
      (fun i t =>
        Variation.intrinsicJacobi (I := I) g hEnorm p (L z)
          ((NormalCoordinates.normalBasis (I := I) g p) i) t)
      1
  let Dh : E → ENNReal := fun z =>
    ENNReal.ofReal
      (Volume.HyperbolicModel.hyperbolicDensity (q * ‖z‖) (Module.finrank Real E - 1) 1)
  have hpoint :
      ∀ᵐ z ∂(volume : Measure E), z ∈ ball (0 : E) R →
        ENNReal.ofReal (Dn z) ≤ Dh z := by
    filter_upwards [Measure.ae_ne (volume : Measure E) (0 : E)] with z hz0 hz
    have hu0 : L z ≠ 0 := by
      intro hLz
      apply hz0
      exact L.injective (by simpa only [map_zero] using hLz)
    have hdens :=
      Volume.Segment.Polar.expDens_le_hyperbolic (I := I) g hEnorm p (L z)
        (NormalCoordinates.normalBasis (I := I) g p)
        (NormalCoordinates.normalBasis_inner (I := I) g p)
        q hq hu0 (hno z hz hz0) hRic
    have hsqrt :
        Real.sqrt (g.inner p (L z) (L z)) = ‖z‖ := by
      with_unfolding_all
        exact NormalCoordinates.normalFrame_sqrt (I := I) g p z
    apply ENNReal.ofReal_le_ofReal
    simpa only [Dn, Dh, hsqrt] using hdens
  have hmono :
      (∫⁻ z in ball (0 : E) R,
          ENNReal.ofReal (Dn z) ∂(volume : Measure E)) ≤
        ∫⁻ z in ball (0 : E) R, Dh z ∂(volume : Measure E) :=
    setLIntegral_mono_ae' measurableSet_ball hpoint
  calc
    intrinsicPullVol (I := I) g hEnorm p R =
        ∫⁻ z in ball (0 : E) R,
          ENNReal.ofReal (Dn z) ∂(volume : Measure E) := rfl
    _ ≤ ∫⁻ z in ball (0 : E) R, Dh z ∂(volume : Measure E) := hmono
    _ = (volume : Measure E).toSphere Set.univ *
        ENNReal.ofReal
          (Volume.Bishop.hyperbolicRadialVolume q (Module.finrank Real E - 1) R) := by
      simpa only [Dh] using Volume.Bishop.hyperbolicBall_lintegral (E := E) q hq hR

open DifferentialGeometry.Geometry.Curvature in
omit [CompleteSpace E] [ConnectedSpace M] [T2Space (TangentBundle I M)] in
theorem intrinsicPullVol_le_hyperbolic_of_ricciBoundedBelowOn
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) {q R : Real} (hq : 0 ≤ q) (hR : 0 < R)
    (hno : ∀ z, z ∈ ball (0 : E) R → z ≠ 0 →
      ∀ t, t ∈ Ioo (0 : Real) 1 →
        ¬ ConjugatePoint.IsConjVec (I := I) g hEnorm p
          ((t • NormalCoordinates.normalFrame (I := I) g p z :
            TangentSpace I p) : E))
    (hRic : ricciBoundedBelowOn (I := I) g
      {y : M | riemannianEDist I p y < ENNReal.ofReal R}
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2))) :
    intrinsicPullVol (I := I) g hEnorm p R ≤
      (volume : Measure E).toSphere Set.univ *
        ENNReal.ofReal
          (Volume.Bishop.hyperbolicRadialVolume q (Module.finrank Real E - 1) R) := by
  classical
  let : Nontrivial E :=
    Module.nontrivial_of_finrank_pos
      (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E)))
  let L : E ≃L[Real] E := NormalCoordinates.normalFrame (I := I) (E := E) g p
  let Dn : E → Real := fun z =>
    curveDensity (I := I) g
      (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (L z))
      (fun i t =>
        Variation.intrinsicJacobi (I := I) g hEnorm p (L z)
          ((NormalCoordinates.normalBasis (I := I) g p) i) t)
      1
  let Dh : E → ENNReal := fun z =>
    ENNReal.ofReal
      (Volume.HyperbolicModel.hyperbolicDensity (q * ‖z‖) (Module.finrank Real E - 1) 1)
  have hpoint :
      ∀ᵐ z ∂(volume : Measure E), z ∈ ball (0 : E) R →
        ENNReal.ofReal (Dn z) ≤ Dh z := by
    filter_upwards [Measure.ae_ne (volume : Measure E) (0 : E)] with z hz0 hz
    have hu0 : L z ≠ 0 := by
      intro hLz
      apply hz0
      exact L.injective (by simpa only [map_zero] using hLz)
    have hLsqrt :
        Real.sqrt (g.inner p (L z) (L z)) = ‖z‖ := by
      with_unfolding_all
        exact NormalCoordinates.normalFrame_sqrt (I := I) g p z
    have hnorm : ‖z‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hz
    have hric : ∀ t ∈ Ioo (0 : Real) 1,
        -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2) *
            g.inner (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (L z) t)
              (Connection.ParallelTransport.curveVelocity (I := I)
                (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (L z)) t)
              (Connection.ParallelTransport.curveVelocity (I := I)
                (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (L z)) t) ≤
          ricciTensor (I := I) g
            (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (L z) t)
            (Connection.ParallelTransport.curveVelocity (I := I)
              (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (L z)) t)
            (Connection.ParallelTransport.curveVelocity (I := I)
              (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p (L z)) t) := by
      intro t ht
      have hdist :=
        intrinsicGeodesic_riemannianEDist_le (I := I) g hEnorm p (L z)
          (s := 0) (t := t) ht.1.le
      rw [Intrinsic.Geodesic.intrinsicGeodesic_zero (I := I) g hEnorm p (L z)] at hdist
      have hlt : Real.sqrt (g.inner p (L z) (L z)) * (t - 0) < R := by
        rw [hLsqrt, tsub_zero]
        exact lt_of_le_of_lt
          (mul_le_of_le_one_right (norm_nonneg z) ht.2.le) hnorm
      exact ricciBoundedBelowOn_apply hRic
        (hdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).2 hlt)) _
    have hdens :=
      Volume.Segment.Polar.expDens_le_hyperbolic_on (I := I) g hEnorm p (L z)
        (NormalCoordinates.normalBasis (I := I) g p)
        (NormalCoordinates.normalBasis_inner (I := I) g p)
        q hq hu0 (hno z hz hz0) hric
    apply ENNReal.ofReal_le_ofReal
    simpa only [Dn, Dh, hLsqrt] using hdens
  have hmono :
      (∫⁻ z in ball (0 : E) R,
          ENNReal.ofReal (Dn z) ∂(volume : Measure E)) ≤
        ∫⁻ z in ball (0 : E) R, Dh z ∂(volume : Measure E) :=
    setLIntegral_mono_ae' measurableSet_ball hpoint
  calc
    intrinsicPullVol (I := I) g hEnorm p R =
        ∫⁻ z in ball (0 : E) R,
          ENNReal.ofReal (Dn z) ∂(volume : Measure E) := rfl
    _ ≤ ∫⁻ z in ball (0 : E) R, Dh z ∂(volume : Measure E) := hmono
    _ = (volume : Measure E).toSphere Set.univ *
        ENNReal.ofReal
          (Volume.Bishop.hyperbolicRadialVolume q (Module.finrank Real E - 1) R) := by
      simpa only [Dh] using Volume.Bishop.hyperbolicBall_lintegral (E := E) q hq hR

private theorem isLocallyInjective_domRestrict_of_isLocalHomeomorphOn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {U : Set X}
    (h : IsLocalHomeomorphOn f U) :
    IsLocallyInjective (U.domRestrict f) := by
  intro x
  obtain ⟨e, hx, heq⟩ := h x x.2
  refine ⟨{y : U | y.1 ∈ e.source}, ?_, hx, ?_⟩
  · exact e.open_source.preimage continuous_subtype_val
  · intro y hy z hz hyz
    apply Subtype.ext
    apply e.injOn hy hz
    simpa only [Set.domRestrict, heq] using hyz

omit [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M] in
private theorem curveDensity_radial_eq_intrinsic
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (w : E) :
    curveDensity (I := I) g
      (radialCurve (I := I) g p (NormalCoordinates.normalFrame (I := I) g p w))
      (fun i => Variation.radialJacobiField (I := I) g p
        (NormalCoordinates.normalFrame (I := I) g p w)
        (NormalCoordinates.normalBasis (I := I) g p i)) 1 =
    curveDensity (I := I) g
      (Intrinsic.Geodesic.intrinsicGeodesic (I := I) g hEnorm p
        (NormalCoordinates.normalFrame (I := I) g p w))
      (fun i t => Variation.intrinsicJacobi (I := I) g hEnorm p
        (NormalCoordinates.normalFrame (I := I) g p w)
        ((NormalCoordinates.normalBasis (I := I) g p) i) t) 1 := by
  rw [Intrinsic.radialCurve_eq_intrinsicGeodesic (I := I) g hEnorm p]
  congr 1
  funext i t
  exact (congrArg (fun z : TangentBundle I M => (z.snd : E))
    (congrFun (Variation.intrinsicJacobi_eq_radialJacobiField (I := I) g hEnorm p
      (NormalCoordinates.normalFrame (I := I) g p w)
      (NormalCoordinates.normalBasis (I := I) g p i)) t)).symm

omit [T2Space (TangentBundle I M)] in
omit [ConnectedSpace M] in
private theorem flatLoop_ge_cheeger_gromov_taylor_on
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) {K R r₀ s ell : Real}
    (hK : 0 < K) (hR : 0 < R)
    (hRpi : R ≤ Real.pi / Real.sqrt K)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (hloc :
      IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I
        (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (intrinsicFramedExp (I := I) g hEnorm p)
        (ball (0 : E) R))
    (hr₀ : 0 < r₀)
    (hfit : r₀ + 2 * s < R) (hquarter : r₀ < R / 4)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hell : 0 < ell)
    (hcLen : Path.riemannianELength (I := I) c = ENNReal.ofReal (2 * ell))
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0) :
    ENNReal.ofReal (r₀ / 2) *
          riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} /
        (riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} +
          intrinsicPullVol (I := I) g hEnorm p (r₀ + s))
      ≤ ENNReal.ofReal ell := by
  classical
  let V : ENNReal :=
    riemannianVolumeMeasure (I := I) (M := M) g
      {y : M | riemannianEDist I p y < ENNReal.ofReal s}
  let P : ENNReal := intrinsicPullVol (I := I) g hEnorm p (r₀ + s)
  let A₀ : ENNReal := ENNReal.ofReal (r₀ / 2) * V / (V + P)
  change A₀ ≤ ENNReal.ofReal ell
  have h4rR : 4 * r₀ < R := by
    linarith
  have h2rR : 2 * r₀ < R := by
    linarith
  have has : r₀ + s < R := by
    linarith
  have hsqrtK : 0 < Real.sqrt K := Real.sqrt_pos.2 hK
  have hRroot : R * Real.sqrt K ≤ Real.pi :=
    (le_div_iff₀ hsqrtK).mp hRpi
  have h4root :
      4 * r₀ * Real.sqrt K < R * Real.sqrt K :=
    mul_lt_mul_of_pos_right h4rR hsqrtK
  have h2root : 2 * r₀ * Real.sqrt K < Real.pi / 2 := by
    nlinarith
  have hsmall : K * (2 * r₀) ^ 2 < (Real.pi / 2) ^ 2 := by
    have hsq :
        (2 * r₀ * Real.sqrt K) ^ 2 < (Real.pi / 2) ^ 2 :=
      (sq_lt_sq₀ (by positivity) (by positivity)).2 h2root
    calc
      K * (2 * r₀) ^ 2 =
          (Real.sqrt K) ^ 2 * (2 * r₀) ^ 2 := by
        rw [Real.sq_sqrt hK.le]
      _ = (2 * r₀ * Real.sqrt K) ^ 2 := by
        ring
      _ < (Real.pi / 2) ^ 2 := hsq
  have harea_of_L :
      ∀ L : Real, 2 * ell < L → L < r₀ →
        ((⌊r₀ / L⌋₊ : Nat) : ENNReal) * V ≤ P := by
    intro L h2ellL hLr
    have hL : 0 < L := by
      linarith
    let N : Nat := ⌊r₀ / L⌋₊
    have hratio : 0 ≤ r₀ / L := div_nonneg hr₀.le hL.le
    have hNoneRatio : 1 ≤ r₀ / L := by
      apply (le_div_iff₀ hL).2
      simpa only [one_mul] using hLr.le
    have hNpos : 0 < N := by
      simpa only [N] using (Nat.floor_pos.mpr hNoneRatio)
    have hNge : 1 ≤ N := hNpos
    have hNfloor : (N : Real) ≤ r₀ / L := by
      simpa only [N] using Nat.floor_le hratio
    have hNmul : (N : Real) * L ≤ r₀ :=
      (le_div_iff₀ hL).mp hNfloor
    have hpredCast : ((N - 1 : Nat) : Real) < (N : Real) := by
      exact_mod_cast Nat.sub_one_lt (Nat.ne_of_gt hNpos)
    have hpredMul : ((N - 1 : Nat) : Real) * L < r₀ := by
      exact (mul_lt_mul_of_pos_right hpredCast hL).trans_le hNmul
    have hfitL : L + r₀ < R := by
      linarith
    have hcLenL : Path.riemannianELength (I := I) c < ENNReal.ofReal L := by
      rw [hcLen]
      exact
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h2ellL
    let U : Set E := ball (0 : E) (r₀ + s)
    let S : Set M :=
      {y : M | riemannianEDist I p y < ENNReal.ofReal s}
    have hU : MeasurableSet U := measurableSet_ball
    have hS : MeasurableSet S := by
      have hcont :
          Continuous (fun y : M => riemannianEDist I p y) := by
        simpa only [riemannianEDist_comm] using
          (continuous_riemannianEDist_to (I := I) p)
      simpa only [S] using
        (isOpen_lt hcont
          (continuous_const :
            Continuous (fun _ : M => ENNReal.ofReal s))).measurableSet
    have hlocU :
        IsLocalHomeomorphOn
          (intrinsicFramedExp (I := I) g hEnorm p) U :=
      hloc.isLocalHomeomorphOn.mono
        (Metric.ball_subset_ball has.le)
    have hcount :
        ∀ y ∈ S, (N : ENat) ≤
          {w : E | w ∈ U ∧
            intrinsicFramedExp (I := I) g hEnorm p w = y}.encard := by
      intro y hy
      have hcount' :=
        InjectivityRadius.intrinsicFiber_encard_ge_of_riemannianEDist_lt (I := I) g hEnorm p
          hR h4rR hL.le hr₀.le hfitL hloc hK.le hsmall hRm
          c hc hcLenL A hA (N - 1) hpredMul has
          (q := y) (by simpa only [S, Set.mem_ofPred_eq] using hy)
      have hENat :
          ((N - 1 : Nat) : ENat) + 1 = (N : ENat) := by
        exact_mod_cast Nat.sub_add_cancel hNge
      simpa only [U, InjectivityRadius.intrinsicFiber, Set.mem_ofPred_eq,
        hENat] using hcount'
    have hfun : NormalCoordinates.framedExpMap (I := I) g p =
        intrinsicFramedExp (I := I) g hEnorm p := by
      funext w
      rw [NormalCoordinates.framedExpMap_apply, Intrinsic.Framed.intrinsicFrame_apply,
        Intrinsic.expMap_eq_expMapIntrinsic g hEnorm p]
    have hlocF : IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I
        (↑(⊤ : ℕ∞) : WithTop ℕ∞) (NormalCoordinates.framedExpMap (I := I) g p)
        (ball (0 : E) R) := by
      simpa only [hfun] using hloc
    have hlocFU : IsLocallyInjective
        (U.domRestrict (NormalCoordinates.framedExpMap (I := I) g p)) :=
      isLocallyInjective_domRestrict_of_isLocalHomeomorphOn
        (hlocF.isLocalHomeomorphOn.mono (Metric.ball_subset_ball has.le))
    have hcountF : ∀ y ∈ S, (N : ENat) ≤
        {w : E | w ∈ U ∧ NormalCoordinates.framedExpMap (I := I) g p w = y}.encard := by
      intro y hy
      simpa only [hfun] using hcount y hy
    let L : E ≃L[Real] E := NormalCoordinates.normalFrame (I := I) (E := E) g p
    let K : Set E := L '' U
    let F : E → M := fun v =>
      expMap (I := I) g p (show TangentSpace I p from v)
    have hK : MeasurableSet K :=
      L.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hU
    have hKdom : K ⊆ expDomain (I := I) g p := by
      rintro v ⟨w, hw, rfl⟩
      rw [Intrinsic.expDomain_eq_univ_of_completeSpace g hEnorm p]
      exact mem_univ _
    let e : U ≃ₜ K := L.toHomeomorph.image U
    have hFloc : IsLocallyInjective (K.domRestrict F) := by
      have hc := hlocFU.comp_right e.symm.continuous e.symm.injective
      have heq : (U.domRestrict (NormalCoordinates.framedExpMap (I := I) g p)) ∘ e.symm =
          K.domRestrict F := by
        funext v
        change F (L (e.symm v)) = F v
        exact congrArg F (congrArg Subtype.val (e.apply_symm_apply v))
      rw [heq] at hc
      exact hc
    have hcountRaw : ∀ y ∈ S, (N : ENat) ≤
        {v : E | v ∈ K ∧ F v = y}.encard := by
      intro y hy
      let A : Set E := {w : E | w ∈ U ∧
        NormalCoordinates.framedExpMap (I := I) g p w = y}
      let B : Set E := {v : E | v ∈ K ∧ F v = y}
      let emb : A ↪ B :=
        { toFun := fun w =>
            ⟨L w.1, ⟨⟨w.1, w.2.1, rfl⟩, (w.2.2 : F (L w.1) = y)⟩⟩
          inj' := by
            intro w z hwz
            apply Subtype.ext
            apply L.injective
            exact congrArg Subtype.val hwz }
      exact (hcountF y hy).trans (by
        simpa only [A, B] using emb.encard_le)
    have hareaParam :=
      Analysis.Integration.Measure.Parametric.mul_riemannianVolumeMeasure_le_lintegral_paramDensity
        (I := I) (M := M) (f := F) g
        (Smoothness.isOpen_expDomain (I := I) g p) hK hKdom
        ((Smoothness.contMDiffOn_expMap (I := I) g p).of_le (by norm_num))
        hFloc hS (m := (N : ENat)) hcountRaw
    have hcurve :=
      lintegral_paramDensity_expMap_eq_lintegral_curveDensity
        (I := I) g p hK hKdom
    have hpre : (NormalCoordinates.normalFrame (I := I) (E := E) g p) ⁻¹' K = U := by
      change L ⁻¹' K = U
      exact Set.preimage_image_eq U L.injective
    have hcurveU :
        (∫⁻ v in K, ENNReal.ofReal (Analysis.Integration.Measure.Parametric.paramDensity (I := I) g F v)
          ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E))) =
        (∫⁻ w in U, ENNReal.ofReal
          (curveDensity (I := I) g
            (radialCurve (I := I) g p
              (NormalCoordinates.normalFrame (I := I) (E := E) g p w))
            (fun i => Variation.radialJacobiField (I := I) g p
              (NormalCoordinates.normalFrame (I := I) (E := E) g p w)
              (NormalCoordinates.normalBasis (I := I) g p i)) 1)
          ∂(volume : Measure E)) := by
      simpa only [hpre] using hcurve
    have hRHS :
        (∫⁻ w in U, ENNReal.ofReal
          (curveDensity (I := I) g
            (radialCurve (I := I) g p
              (NormalCoordinates.normalFrame (I := I) (E := E) g p w))
            (fun i => Variation.radialJacobiField (I := I) g p
              (NormalCoordinates.normalFrame (I := I) (E := E) g p w)
              (NormalCoordinates.normalBasis (I := I) g p i)) 1)
          ∂(volume : Measure E)) =
        intrinsicPullVol (I := I) g hEnorm p (r₀ + s) := by
      unfold intrinsicPullVol
      exact setLIntegral_congr_fun hU
        (fun w _ => congrArg ENNReal.ofReal
          (curveDensity_radial_eq_intrinsic (I := I) g hEnorm p w))
    have harea : (N : ENNReal) *
        riemannianVolumeMeasure (I := I) (M := M) g S ≤
        intrinsicPullVol (I := I) g hEnorm p (r₀ + s) := by
      calc
        (N : ENNReal) * riemannianVolumeMeasure (I := I) (M := M) g S ≤
            ∫⁻ v in K, ENNReal.ofReal
              (Analysis.Integration.Measure.Parametric.paramDensity (I := I) g F v)
              ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E)) := hareaParam
        _ = (∫⁻ w in U, ENNReal.ofReal
              (curveDensity (I := I) g
                (radialCurve (I := I) g p
                  (NormalCoordinates.normalFrame (I := I) (E := E) g p w))
                (fun i => Variation.radialJacobiField (I := I) g p
                  (NormalCoordinates.normalFrame (I := I) (E := E) g p w)
                  (NormalCoordinates.normalBasis (I := I) g p i)) 1)
              ∂(volume : Measure E)) := hcurveU
        _ = intrinsicPullVol (I := I) g hEnorm p (r₀ + s) := hRHS
    simpa only [N, V, P, U, S, ENat.toENNReal_coe] using harea
  have hratio_bound :
      ∀ L : Real, 2 * ell < L → L < r₀ →
        A₀ ≤ ENNReal.ofReal (L / 2) := by
    intro L h2ellL hLr
    have hL : 0 < L := by
      linarith
    simpa only [A₀] using
      DifferentialGeometry.Analysis.ofReal_mul_div_add_le_half hL
        (harea_of_L L h2ellL hLr)
  have hA₀r : A₀ ≤ ENNReal.ofReal (r₀ / 2) := by
    have hVD : V ≤ V + P := le_add_right le_rfl
    have hVratio : V / (V + P) ≤ 1 := by
      exact ENNReal.div_le_of_le_mul' (by simpa only [mul_one] using hVD)
    calc
      A₀ = ENNReal.ofReal (r₀ / 2) * (V / (V + P)) := by
        dsimp only [A₀]
        rw [mul_div_assoc]
      _ ≤ ENNReal.ofReal (r₀ / 2) * 1 :=
        by gcongr
      _ = ENNReal.ofReal (r₀ / 2) := mul_one _
  have hA₀top : A₀ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA₀r
  by_contra hbound
  have hellA₀ : ENNReal.ofReal ell < A₀ :=
    lt_of_not_ge hbound
  have hellReal : ell < A₀.toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal hell.le hA₀top).mp hellA₀
  have hA₀real : A₀.toReal ≤ r₀ / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hA₀r
  let L : Real := ell + A₀.toReal
  have h2ellL : 2 * ell < L := by
    dsimp only [L]
    linarith
  have hLr : L < r₀ := by
    dsimp only [L]
    linarith
  have hAL : A₀ ≤ ENNReal.ofReal (L / 2) :=
    hratio_bound L h2ellL hLr
  have hArealL : A₀.toReal ≤ L / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hAL
  dsimp only [L] at hArealL
  linarith

omit [T2Space (TangentBundle I M)] in
omit [ConnectedSpace M] in
theorem flatLoop_ge_cheeger_gromov_taylor
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) {K R r₀ s ell : Real}
    (hK : 0 < K) (hR : 0 < R)
    (hRpi : R ≤ Real.pi / Real.sqrt K)
    (hRm : Volume.Ball.Rm04GlobalBound (I := I) (M := M) g K)
    (hloc :
      IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I
        (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (intrinsicFramedExp (I := I) g hEnorm p)
        (ball (0 : E) R))
    (hr₀ : 0 < r₀)
    (hfit : r₀ + 2 * s < R) (hquarter : r₀ < R / 4)
    (c : Path p p) (hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c)
    (hell : 0 < ell)
    (hcLen : Path.riemannianELength (I := I) c = ENNReal.ofReal (2 * ell))
    (A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1)
    (hA : A.toFun 1 ≠ 0) :
    ENNReal.ofReal (r₀ / 2) *
          riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} /
        (riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} +
          intrinsicPullVol (I := I) g hEnorm p (r₀ + s))
      ≤ ENNReal.ofReal ell := by
  exact
    flatLoop_ge_cheeger_gromov_taylor_on (I := I) g hEnorm p hK hR hRpi
      (fun z _ ↦ hRm (intrinsicFramedExp (I := I) g hEnorm p z))
      hloc hr₀ hfit hquarter c hc hell hcLen A hA

omit [T2Space (TangentBundle I M)] in
omit [ConnectedSpace M] in
private theorem collision_ge_cheeger_gromov_taylor_on
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) {K R r₀ s ell : Real}
    (hK : 0 < K) (hR : 0 < R)
    (hRpi : R ≤ Real.pi / Real.sqrt K)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (hloc :
      IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I
        (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (intrinsicFramedExp (I := I) g hEnorm p)
        (ball (0 : E) R))
    (hr₀ : 0 < r₀)
    (hfit : r₀ + 2 * s < R) (hquarter : r₀ < R / 4)
    {u v : E} (huv : u ≠ v)
    (hcollision :
      intrinsicFramedExp (I := I) g hEnorm p u =
        intrinsicFramedExp (I := I) g hEnorm p v)
    (hell : 0 < ell) (hlen : ‖u‖ + ‖v‖ = 2 * ell)
    (hshort : ‖u‖ + ‖v‖ < R) :
    ENNReal.ofReal (r₀ / 2) *
          riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} /
        (riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} +
          intrinsicPullVol (I := I) g hEnorm p (r₀ + s))
      ≤ ENNReal.ofReal ell := by
  let pu :
      Path p (intrinsicFramedExp (I := I) g hEnorm p u) :=
    radialFlat (I := I) g hEnorm p u
  let pv :
      Path p (intrinsicFramedExp (I := I) g hEnorm p u) :=
    (radialFlat (I := I) g hEnorm p v).cast rfl hcollision
  let c : Path p p := pu.trans pv.symm
  have hpu : Path.IsContMDiffWithSittingInstants (I := I) 1 pu := by
    simpa only [pu] using radialFlat_flat (I := I) g hEnorm p u
  have hpv : Path.IsContMDiffWithSittingInstants (I := I) 1 pv := by
    have hflat := radialFlat_flat (I := I) g hEnorm p v
    refine {
      contMDiff := ?_
      eventuallyEq_zero := ?_
      eventuallyEq_one := ?_ }
    · simpa only [pv, Path.extend_cast] using hflat.contMDiff
    · simpa only [pv, Path.extend_cast] using hflat.eventuallyEq_zero
    · simpa only [pv, Path.extend_cast, hcollision] using hflat.eventuallyEq_one
  have hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c := by
    exact hpu.trans hpv.symm
  have hpuLen :
      Path.riemannianELength (I := I) pu = ENNReal.ofReal ‖u‖ := by
    simpa only [pu] using radialFlat_len (I := I) g hEnorm p u
  have hpvLen :
      Path.riemannianELength (I := I) pv = ENNReal.ofReal ‖v‖ := by
    simpa only [Path.riemannianELength, pv, Path.extend_cast] using
      radialFlat_len (I := I) g hEnorm p v
  have hcLen :
      Path.riemannianELength (I := I) c = ENNReal.ofReal (2 * ell) := by
    change Path.riemannianELength (I := I) (pu.trans pv.symm) = _
    rw [Path.riemannianELength_trans
      (hpu.contMDiff.contMDiffOn.mdifferentiableOn one_ne_zero)
      (hpv.symm.contMDiff.contMDiffOn.mdifferentiableOn one_ne_zero),
      Path.riemannianELength_symm (hpv.contMDiff.contMDiffOn.mdifferentiableOn one_ne_zero),
      hpuLen, hpvLen, ← ENNReal.ofReal_add (norm_nonneg u) (norm_nonneg v),
      hlen]
  have hcR :
      Path.riemannianELength (I := I) c < ENNReal.ofReal R := by
    rw [hcLen]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2 (by linarith)
  have hex :
      Nonempty (IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1) :=
    exists_intr_lift (I := I) g hEnorm p zero_le_one
      hc.contMDiff.contMDiffOn (by simp only [c, Path.extend_zero])
      hcR hloc
  let A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1 :=
    Classical.choice hex
  have hpuR :
      Path.riemannianELength (I := I) pu < ENNReal.ofReal R := by
    rw [hpuLen]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2
      (lt_of_le_of_lt (by linarith [norm_nonneg v]) hshort)
  have hpvR :
      Path.riemannianELength (I := I)
          (radialFlat (I := I) g hEnorm p v) <
        ENNReal.ofReal R := by
    rw [radialFlat_len]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2
      (lt_of_le_of_lt (by linarith [norm_nonneg u]) hshort)
  have hmid :
      A.toFun (1 / 2) = u := by
    let Au :
        IntrinsicFrameLift (I := I) g hEnorm p pu.extend 0 1 :=
      radialFlatLift (I := I) g hEnorm p u
    have hAu :
        Au.toFun 1 = u := by
      simpa only [Au] using radialLift_one (I := I) g hEnorm p u
    have happ :
        A.toFun (1 / 2) = Au.toFun 1 := by
      exact Au.append_mid_eq A hR hpuR hcR hloc
    exact happ.trans hAu
  have hA : A.toFun 1 ≠ 0 := by
    intro hA0
    let B :
        IntrinsicFrameLift (I := I) g hEnorm p
          (radialFlat (I := I) g hEnorm p v).extend 0 1 := {
      toFun := fun t => A.toFun (1 - t / 2)
      contDiff := by
        apply A.contDiff.comp
        · fun_prop
        · intro t ht
          constructor <;> linarith [ht.1, ht.2]
      start := by
        simpa only [zero_div, sub_zero] using hA0
      lifts := by
        intro t ht
        have harg : 1 - t / 2 ∈ Set.Icc (0 : Real) 1 := by
          constructor <;> linarith [ht.1, ht.2]
        have hhalf : 1 / 2 ≤ 1 - t / 2 := by
          linarith [ht.2]
        calc
          intrinsicFramedExp (I := I) g hEnorm p
                (A.toFun (1 - t / 2)) =
              c.extend (1 - t / 2) := by
            simpa only [Function.comp_apply] using A.lifts harg
          _ = pv.symm.extend (2 * (1 - t / 2) - 1) := by
            exact Path.extend_trans_of_half_le pu pv.symm hhalf
          _ = pv.extend (1 - (2 * (1 - t / 2) - 1)) := by
            rw [Path.extend_symm]
          _ = pv.extend t := by congr 1; ring
          _ = (radialFlat (I := I) g hEnorm p v).extend t := by
            simp only [pv, Path.extend_cast] }
    have hB :=
      B.eqOn (radialFlatLift (I := I) g hEnorm p v)
        zero_le_one hR hpvR hloc
        (show (1 : Real) ∈ Set.Icc 0 1 by exact ⟨zero_le_one, le_rfl⟩)
    have hBv : B.toFun 1 = v := by
      exact hB.trans (radialLift_one (I := I) g hEnorm p v)
    apply huv
    calc
      u = A.toFun (1 / 2) := hmid.symm
      _ = B.toFun 1 := by
        change A.toFun (1 / 2) = A.toFun (1 - 1 / 2)
        norm_num
      _ = v := hBv
  exact
    flatLoop_ge_cheeger_gromov_taylor_on (I := I) g hEnorm p hK hR hRpi hRm hloc
      hr₀ hfit hquarter c hc hell hcLen A hA

omit [T2Space (TangentBundle I M)] in
omit [ConnectedSpace M] in
theorem collision_ge_cheeger_gromov_taylor
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) {K R r₀ s ell : Real}
    (hK : 0 < K) (hR : 0 < R)
    (hRpi : R ≤ Real.pi / Real.sqrt K)
    (hRm : Volume.Ball.Rm04GlobalBound (I := I) (M := M) g K)
    (hloc :
      IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I
        (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (intrinsicFramedExp (I := I) g hEnorm p)
        (ball (0 : E) R))
    (hr₀ : 0 < r₀)
    (hfit : r₀ + 2 * s < R) (hquarter : r₀ < R / 4)
    {u v : E} (huv : u ≠ v)
    (hcollision :
      intrinsicFramedExp (I := I) g hEnorm p u =
        intrinsicFramedExp (I := I) g hEnorm p v)
    (hell : 0 < ell) (hlen : ‖u‖ + ‖v‖ = 2 * ell)
    (hshort : ‖u‖ + ‖v‖ < R) :
    ENNReal.ofReal (r₀ / 2) *
          riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} /
        (riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} +
          intrinsicPullVol (I := I) g hEnorm p (r₀ + s))
      ≤ ENNReal.ofReal ell := by
  exact
    collision_ge_cheeger_gromov_taylor_on (I := I) g hEnorm p hK hR hRpi
      (fun z _ ↦ hRm (intrinsicFramedExp (I := I) g hEnorm p z))
      hloc hr₀ hfit hquarter huv hcollision hell hlen hshort

omit [T2Space (TangentBundle I M)] in
omit [ConnectedSpace M] in
theorem intrinsicLoop_ge_cheeger_gromov_taylor
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) {K R r₀ s ell : Real}
    (hK : 0 < K) (hR : 0 < R)
    (hRpi : R ≤ Real.pi / Real.sqrt K)
    (hRm : Volume.Ball.Rm04GlobalBound (I := I) (M := M) g K)
    (hloc :
      IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I
        (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (intrinsicFramedExp (I := I) g hEnorm p)
        (ball (0 : E) R))
    (hr₀ : 0 < r₀)
    (hfit : r₀ + 2 * s < R) (hquarter : r₀ < R / 4)
    {u : E} (hell : 0 < ell) (hlen : ‖u‖ = 2 * ell)
    (hloop : intrinsicFramedExp (I := I) g hEnorm p u = p) :
    ENNReal.ofReal (r₀ / 2) *
          riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} /
        (riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} +
          intrinsicPullVol (I := I) g hEnorm p (r₀ + s))
      ≤ ENNReal.ofReal ell := by
  let c : Path p p :=
    (radialFlat (I := I) g hEnorm p u).cast rfl hloop.symm
  have hc : Path.IsContMDiffWithSittingInstants (I := I) 1 c := by
    have hflat := radialFlat_flat (I := I) g hEnorm p u
    refine {
      contMDiff := ?_
      eventuallyEq_zero := ?_
      eventuallyEq_one := ?_ }
    · simpa only [c, Path.extend_cast] using hflat.contMDiff
    · simpa only [c, Path.extend_cast] using hflat.eventuallyEq_zero
    · simpa only [c, Path.extend_cast, hloop] using hflat.eventuallyEq_one
  have hcLen :
      Path.riemannianELength (I := I) c = ENNReal.ofReal (2 * ell) := by
    simpa only [Path.riemannianELength, c, Path.extend_cast, hlen] using
      radialFlat_len (I := I) g hEnorm p u
  let A : IntrinsicFrameLift (I := I) g hEnorm p c.extend 0 1 := {
    toFun := (radialFlatLift (I := I) g hEnorm p u).toFun
    contDiff := (radialFlatLift (I := I) g hEnorm p u).contDiff
    start := (radialFlatLift (I := I) g hEnorm p u).start
    lifts := by
      simpa only [c, Path.extend_cast] using
        (radialFlatLift (I := I) g hEnorm p u).lifts }
  have hu0 : u ≠ 0 := by
    intro hu
    rw [hu, norm_zero] at hlen
    nlinarith
  have hA : A.toFun 1 ≠ 0 := by
    have hAone : A.toFun 1 = u := by
      simpa only [A] using radialLift_one (I := I) g hEnorm p u
    exact hAone.symm ▸ hu0
  exact
    flatLoop_ge_cheeger_gromov_taylor (I := I) g hEnorm p hK hR hRpi hRm hloc
      hr₀ hfit hquarter c hc hell hcLen A hA

omit [T2Space (TangentBundle I M)] in
omit [ConnectedSpace M] in
theorem intrinsicInjRadius_ge_cheeger_gromov_taylor_on
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) {K R r₀ s : Real}
    (hK : 0 < K) (hR : 0 < R)
    (hRpi : R ≤ Real.pi / Real.sqrt K)
    (hRm :
      ∀ z : E, ‖z‖ < 3 * R / 4 →
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g
          (intrinsicFramedExp (I := I) g hEnorm p z) 4
          (DifferentialGeometry.Geometry.Curvature.metricRm04At
            (I := I) (M := M) g
            (intrinsicFramedExp (I := I) g hEnorm p z))) ≤ K)
    (hloc :
      IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I
        (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (intrinsicFramedExp (I := I) g hEnorm p)
        (ball (0 : E) R))
    (hr₀ : 0 < r₀)
    (hfit : r₀ + 2 * s < R) (hquarter : r₀ < R / 4) :
    ENNReal.ofReal (r₀ / 2) *
          riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} /
        (riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} +
          intrinsicPullVol (I := I) g hEnorm p (r₀ + s))
      ≤ InjectivityRadius.intrinsicInjRadius (I := I) g hEnorm p := by
  classical
  let V : ENNReal :=
    riemannianVolumeMeasure (I := I) (M := M) g
      {y : M | riemannianEDist I p y < ENNReal.ofReal s}
  let P : ENNReal := intrinsicPullVol (I := I) g hEnorm p (r₀ + s)
  let A₀ : ENNReal := ENNReal.ofReal (r₀ / 2) * V / (V + P)
  change A₀ ≤ InjectivityRadius.intrinsicInjRadius (I := I) g hEnorm p
  apply InjectivityRadius.le_intrInjRadius (I := I) g hEnorm p
  change InjOn (intrinsicFramedExp (I := I) g hEnorm p)
    (Metric.eball (0 : E) A₀)
  have hA₀r : A₀ ≤ ENNReal.ofReal (r₀ / 2) := by
    have hVD : V ≤ V + P := le_add_right le_rfl
    have hVratio : V / (V + P) ≤ 1 := by
      exact ENNReal.div_le_of_le_mul' (by simpa only [mul_one] using hVD)
    calc
      A₀ = ENNReal.ofReal (r₀ / 2) * (V / (V + P)) := by
        dsimp only [A₀]
        rw [mul_div_assoc]
      _ ≤ ENNReal.ofReal (r₀ / 2) * 1 := by gcongr
      _ = ENNReal.ofReal (r₀ / 2) := mul_one _
  have hA₀top : A₀ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA₀r
  have hA₀real : A₀.toReal ≤ r₀ / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hA₀r
  intro u hu v hv hcollision
  by_contra huv
  have huE : ENNReal.ofReal ‖u‖ < A₀ := by
    simpa only [Metric.mem_eball, edist_dist, dist_zero_right] using hu
  have hvE : ENNReal.ofReal ‖v‖ < A₀ := by
    simpa only [Metric.mem_eball, edist_dist, dist_zero_right] using hv
  have huReal : ‖u‖ < A₀.toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg u) hA₀top).mp huE
  have hvReal : ‖v‖ < A₀.toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg v) hA₀top).mp hvE
  have hsumPos : 0 < ‖u‖ + ‖v‖ := by
    have hone : u ≠ 0 ∨ v ≠ 0 := by
      by_cases hu0 : u = 0
      · right
        intro hv0
        exact huv (hu0.trans hv0.symm)
      · exact Or.inl hu0
    rcases hone with hu0 | hv0
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hu0) (norm_nonneg v)
    · exact add_pos_of_nonneg_of_pos (norm_nonneg u) (norm_pos_iff.mpr hv0)
  let ell : Real := (‖u‖ + ‖v‖) / 2
  have hell : 0 < ell := by
    dsimp only [ell]
    linarith
  have hlen : ‖u‖ + ‖v‖ = 2 * ell := by
    dsimp only [ell]
    ring
  have h4rR : 4 * r₀ < R := by
    linarith
  have hshort : ‖u‖ + ‖v‖ < R := by
    linarith
  have hcg :
      A₀ ≤ ENNReal.ofReal ell := by
    simpa only [A₀, V, P] using
      collision_ge_cheeger_gromov_taylor_on (I := I) g hEnorm p hK hR hRpi hRm hloc
        hr₀ hfit hquarter huv hcollision hell hlen hshort
  have hellReal : ell < A₀.toReal := by
    dsimp only [ell]
    linarith
  have hellA₀ : ENNReal.ofReal ell < A₀ :=
    (ENNReal.ofReal_lt_iff_lt_toReal hell.le hA₀top).2 hellReal
  exact (not_le_of_gt hellA₀) hcg

omit [T2Space (TangentBundle I M)] in
omit [ConnectedSpace M] in
theorem intrinsicInjRadius_ge_cheeger_gromov_taylor
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) {K R r₀ s : Real}
    (hK : 0 < K) (hR : 0 < R)
    (hRpi : R ≤ Real.pi / Real.sqrt K)
    (hRm : Volume.Ball.Rm04GlobalBound (I := I) (M := M) g K)
    (hloc :
      IsLocalDiffeomorphOn (modelWithCornersSelf Real E) I
        (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (intrinsicFramedExp (I := I) g hEnorm p)
        (ball (0 : E) R))
    (hr₀ : 0 < r₀)
    (hfit : r₀ + 2 * s < R) (hquarter : r₀ < R / 4) :
    ENNReal.ofReal (r₀ / 2) *
          riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} /
        (riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal s} +
          intrinsicPullVol (I := I) g hEnorm p (r₀ + s))
      ≤ InjectivityRadius.intrinsicInjRadius (I := I) g hEnorm p := by
  exact
    intrinsicInjRadius_ge_cheeger_gromov_taylor_on (I := I) g hEnorm p hK hR hRpi
      (fun z _ ↦ hRm (intrinsicFramedExp (I := I) g hEnorm p z))
      hloc hr₀ hfit hquarter

end DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
