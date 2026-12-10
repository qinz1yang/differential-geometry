module

public import DifferentialGeometry.Topology.Manifold.Diffeomorph.Sigma
public import DifferentialGeometry.Topology.ThreeManifold.PairedBallLoop
public import DifferentialGeometry.Topology.ThreeManifold.PairedBallLoopRadial
public import DifferentialGeometry.Topology.ThreeManifold.PairedBallMergeDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.PairedBallSeam
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Interior
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Locality
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.DirectSmooth
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.Finite.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section
section

set_option autoImplicit false
noncomputable section
open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  (c d : BallChart 3 (𝓡 3) M)
  (hcd : Disjoint (c.chart '' closedBall 0 2) (d.chart '' closedBall 0 2))
  (a : SelfAttachment.Defs.Sphere (n := 3) ≃ₜ SelfAttachment.Defs.Sphere (n := 3))

theorem bandInteriorInclusion_not_mem_range_coreInclusion (p : SelfAttachment.bandInterior) :
    SelfAttachment.bandInteriorInclusion c d hcd a p ∉ range (SelfAttachment.Defs.coreInclusion c d hcd a) := by
  rintro ⟨x, hx⟩
  obtain ⟨⟨b, z⟩, hb, _⟩ := (SelfAttachment.Defs.bandInclusion_eq_coreInclusion_iff c d hcd a _ x).mp hx.symm
  have ht := congrArg (fun q : SelfAttachment.Defs.Band (n := 3) => q.2.val) hb
  cases b
  · change 0 = p.val.2 at ht
    exact (ne_of_gt p.property.2.1) ht.symm
  · change 1 = p.val.2 at ht
    exact (ne_of_lt p.property.2.2) ht.symm

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.SmoothSelfAttachment

universe u v
abbrev ComplementSmooth.E3 := EuclideanSpace ℝ (Fin 3)
variable {M : ConnectedClosedOrientedManifold.{u} 3}
  {c d : OrientedBallChart M.toClosedOrientedManifold}
  {hcd : Disjoint (c.chart '' closedBall 0 2) (d.chart '' closedBall 0 2)}
  {a : BoundaryAttachment} (S : SmoothSelfAttachment c d hcd a)
  {Z : ClosedOrientedManifold.{v} 3}
  (F : ClosedOrientedManifold.OrientedDiffeomorph S.toConnectedClosedOrientedManifold.toClosedOrientedManifold Z)
  {ι : Type*} (b : ι → OrientedBallChart Z)
  (hb : ∀ i, (b i).chart '' closedBall (0 : ComplementSmooth.E3) 1 ⊆
    range (F.val ∘ ThreeManifold.SelfAttachment.Defs.coreInclusion c.toBallChart d.toBallChart hcd a.val.toHomeomorph))

include hb in
theorem bandInteriorInclusion_not_mem_closedBall_union (p : ThreeManifold.SelfAttachment.bandInterior) :
    F.val (ThreeManifold.SelfAttachment.bandInteriorInclusion c.toBallChart d.toBallChart hcd a.val.toHomeomorph p) ∉
      ⋃ i, (b i).chart '' closedBall (0 : ComplementSmooth.E3) 1 := by
  intro hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  obtain ⟨x, hx⟩ := hb i hi
  exact ThreeManifold.bandInteriorInclusion_not_mem_range_coreInclusion
    c.toBallChart d.toBallChart hcd a.val.toHomeomorph p ⟨x, F.val.injective hx⟩

def bandInteriorComplement (p : ThreeManifold.SelfAttachment.bandInterior) :
    {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : ComplementSmooth.E3) 1} :=
  ⟨F.val (ThreeManifold.SelfAttachment.bandInteriorInclusion c.toBallChart d.toBallChart hcd a.val.toHomeomorph p),
    fun h => S.bandInteriorInclusion_not_mem_closedBall_union F b hb p
      (iUnion_mono (fun _ => image_mono ball_subset_closedBall) h)⟩

variable [Finite ι]
  (C : SmoothBoundaryAtlas (𝓡 3) 3 {y : Z.Carrier | y ∉ ⋃ i, (b i).chart '' ball (0 : ComplementSmooth.E3) 1})

theorem bandInteriorComplement_isLocalDiffeomorph :
    let _ : ChartedSpace (EuclideanHalfSpace 3) {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : ComplementSmooth.E3) 1} := C.toChartedSpace
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (S.bandInteriorComplement F b hb) := by
  let _ := S.charts
  let _ : ChartedSpace (EuclideanHalfSpace 3) {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : ComplementSmooth.E3) 1} := C.toChartedSpace
  dsimp only
  intro p
  have hclosed : IsClosed (⋃ i, (b i).chart '' closedBall (0 : ComplementSmooth.E3) 1) :=
    isClosed_iUnion_of_finite fun i => (b i).toBallChart.isCompact_closedBall_image.isClosed
  have hopen := hclosed.isOpen_compl
  have hsub : (⋃ i, (b i).chart '' closedBall (0 : ComplementSmooth.E3) 1)ᶜ ⊆
      {y : Z.Carrier | y ∉ ⋃ i, (b i).chart '' ball (0 : ComplementSmooth.E3) 1} :=
    compl_subset_compl.mpr (iUnion_mono fun _ => image_mono ball_subset_closedBall)
  apply C.isLocalDiffeomorphAt_of_subtype_val (f := S.bandInteriorComplement F b hb) (x := p)
    (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (hopen.mem_nhds (S.bandInteriorInclusion_not_mem_closedBall_union F b hb p)) hsub))
  exact (S.band_localDiffeomorph p).comp (𝓡 3) _ (F.val.isLocalDiffeomorph _)

def seamBandParameter (p : ThreeManifold.SelfAttachment.directSeamDomain) : ThreeManifold.SelfAttachment.bandInterior :=
  ⟨(p.val.1, 1 / 2 - p.val.2), mem_univ _,
    by constructor <;> linarith [p.property.2.1, p.property.2.2]⟩

def directSeamComplement (p : ThreeManifold.SelfAttachment.directSeamDomain) :
    {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : ComplementSmooth.E3) 1} :=
  S.bandInteriorComplement F b hb (seamBandParameter p)

theorem directSeamComplement_isLocalDiffeomorph :
    let _ : ChartedSpace (EuclideanHalfSpace 3) {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : ComplementSmooth.E3) 1} := C.toChartedSpace
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (S.directSeamComplement F b hb) := by
  let _ := S.charts
  let _ : ChartedSpace (EuclideanHalfSpace 3) {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : ComplementSmooth.E3) 1} := C.toChartedSpace
  dsimp only
  intro p
  have hclosed : IsClosed (⋃ i, (b i).chart '' closedBall (0 : ComplementSmooth.E3) 1) :=
    isClosed_iUnion_of_finite fun i => (b i).toBallChart.isCompact_closedBall_image.isClosed
  have hsub : (⋃ i, (b i).chart '' closedBall (0 : ComplementSmooth.E3) 1)ᶜ ⊆
      {y : Z.Carrier | y ∉ ⋃ i, (b i).chart '' ball (0 : ComplementSmooth.E3) 1} :=
    compl_subset_compl.mpr (iUnion_mono fun _ => image_mono ball_subset_closedBall)
  apply C.isLocalDiffeomorphAt_of_subtype_val (f := S.directSeamComplement F b hb) (x := p)
    (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (hclosed.isOpen_compl.mem_nhds
        (S.bandInteriorInclusion_not_mem_closedBall_union F b hb (seamBandParameter p))) hsub))
  have h := (S.directToBand_comp_directSeam_isLocalDiffeomorph p).comp (𝓡 3) _ (F.val.isLocalDiffeomorph _)
  have heq : (Subtype.val ∘ S.directSeamComplement F b hb) =
      F.val ∘ (ThreeManifold.SelfAttachment.directToBand c.toBallChart d.toBallChart hcd a.val.toHomeomorph ∘
        ThreeManifold.SelfAttachment.directSeam c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := by
    funext q
    exact congrArg F.val (ThreeManifold.SelfAttachment.directToBand_directSeam c.toBallChart d.toBallChart hcd a.val.toHomeomorph q).symm
  exact heq.symm ▸ h

end DifferentialGeometry.Topology.SmoothSelfAttachment

namespace DifferentialGeometry.Topology.SmoothSelfAttachment

universe u v
variable {M : ConnectedClosedOrientedManifold.{u} 3}
  {c d : OrientedBallChart M.toClosedOrientedManifold}
  {hcd : Disjoint (c.chart '' closedBall 0 2) (d.chart '' closedBall 0 2)}
  {a : BoundaryAttachment} (S : SmoothSelfAttachment c d hcd a)
  {Z : ClosedOrientedManifold.{v} 3}
  (F : ClosedOrientedManifold.OrientedDiffeomorph S.toConnectedClosedOrientedManifold.toClosedOrientedManifold Z)
  {ι : Type*} (e : ι → OrientedBallChart M.toClosedOrientedManifold)
  (b : ι → OrientedBallChart Z)
  (hec : ∀ i x, x ∈ closedBall (0 : ComplementSmooth.E3) 2 → (e i).chart x ∉ c.chart '' closedBall 0 2)
  (hed : ∀ i x, x ∈ closedBall (0 : ComplementSmooth.E3) 2 → (e i).chart x ∉ d.chart '' closedBall 0 2)
  (hb : ∀ i x, x ∈ closedBall (0 : ComplementSmooth.E3) 2 →
    ∃ hx : (e i).chart x ∈ (c.chart '' ball 0 1 ∪ d.chart '' ball 0 1)ᶜ,
      (b i).chart x = F.val (ThreeManifold.SelfAttachment.Defs.coreInclusion c.toBallChart d.toBallChart hcd a.val.toHomeomorph
        ⟨(e i).chart x, hx⟩))

include hec hed hb in
theorem coreToBand_mem_ball_union_iff (x : c.toBallChart.DoublePunctured d.toBallChart) :
    F.val (ThreeManifold.SelfAttachment.coreToBand c.toBallChart d.toBallChart hcd a.val.toHomeomorph x) ∈
      ⋃ i, (b i).chart '' ball (0 : ComplementSmooth.E3) 1 ↔ x.val ∈ ⋃ i, (e i).chart '' ball (0 : ComplementSmooth.E3) 1 := by
  let U : Set (c.toBallChart.DoublePunctured d.toBallChart) :=
    {y | y.val ∈ ⋃ i, (e i).chart '' ball (0 : ComplementSmooth.E3) 1}
  have hball : ball (0 : ComplementSmooth.E3) 1 ⊆ closedBall (0 : ComplementSmooth.E3) 2 :=
    ball_subset_closedBall.trans (_root_.Metric.closedBall_subset_closedBall (by norm_num))
  have hU (y : c.toBallChart.DoublePunctured d.toBallChart) (hy : y ∈ U) :
      y.val ∉ c.chart '' closedBall 0 2 ∧ y.val ∉ d.chart '' closedBall 0 2 := by
    obtain ⟨i, z, hz, hzy⟩ := mem_iUnion.mp hy
    exact ⟨hzy ▸ hec i z (hball hz), hzy ▸ hed i z (hball hz)⟩
  have heq : F.val (ThreeManifold.SelfAttachment.coreToBand c.toBallChart d.toBallChart hcd a.val.toHomeomorph x) ∈
      ⋃ i, (b i).chart '' ball (0 : ComplementSmooth.E3) 1 ↔
      ThreeManifold.SelfAttachment.coreToBand c.toBallChart d.toBallChart hcd a.val.toHomeomorph x ∈
        ThreeManifold.SelfAttachment.Defs.coreInclusion c.toBallChart d.toBallChart hcd a.val.toHomeomorph '' U := by
    constructor
    · intro h
      obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.mp h
      obtain ⟨hz', hbz⟩ := hb i z (hball hz)
      exact ⟨⟨(e i).chart z, hz'⟩, mem_iUnion.mpr ⟨i, z, hz, rfl⟩,
        F.val.injective (hbz.symm.trans hzx)⟩
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨i, z, hz, hzy⟩ := mem_iUnion.mp hy
      obtain ⟨hz', hbz⟩ := hb i z (hball hz)
      refine mem_iUnion.mpr ⟨i, z, hz, hbz.trans ?_⟩
      exact congrArg F.val ((congrArg (ThreeManifold.SelfAttachment.Defs.coreInclusion c.toBallChart d.toBallChart hcd a.val.toHomeomorph)
        (Subtype.ext hzy)).trans hyx)
  exact heq.trans (ThreeManifold.SelfAttachment.coreToBand_mem_core_image_iff c.toBallChart d.toBallChart hcd a.val.toHomeomorph
    U (fun y hy => (hU y hy).1) (fun y hy => (hU y hy).2) x)

variable {K : Set M.Carrier}
  (hK : ∀ x, x ∈ K ↔ x ∉ (c.chart '' ball 0 1 ∪ d.chart '' ball 0 1) ∪
    ⋃ i, (e i).chart '' ball (0 : ComplementSmooth.E3) 1)
  (C : SmoothBoundaryAtlas (𝓡 3) 3 K)
  (D : SmoothBoundaryAtlas (𝓡 3) 3 {y : Z.Carrier | y ∉ ⋃ i, (b i).chart '' ball (0 : ComplementSmooth.E3) 1})
  (f : K → {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : ComplementSmooth.E3) 1})
  (hf : ∀ x : K, ∃ hx,
    (f x).val = F.val (ThreeManifold.SelfAttachment.coreToBand c.toBallChart d.toBallChart hcd a.val.toHomeomorph ⟨x.val, hx⟩))

include hK hec hed hb hf in
theorem coreToBand_complement_isLocalDiffeomorphAt (x : K)
    (hx : x.val ∈ ThreeManifold.SelfAttachment.coreInterior c.toBallChart d.toBallChart) :
    let _ : ChartedSpace (EuclideanHalfSpace 3) K := C.toChartedSpace
    let _ : ChartedSpace (EuclideanHalfSpace 3) {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : ComplementSmooth.E3) 1} := D.toChartedSpace
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ f x := by
  let _ := S.charts
  let _ : ChartedSpace (EuclideanHalfSpace 3) K := C.toChartedSpace
  let _ : ChartedSpace (EuclideanHalfSpace 3) {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : ComplementSmooth.E3) 1} := D.toChartedSpace
  dsimp only
  let g : ThreeManifold.SelfAttachment.coreInterior c.toBallChart d.toBallChart → Z.Carrier :=
    F.val ∘ (ThreeManifold.SelfAttachment.coreToBand c.toBallChart d.toBallChart hcd a.val.toHomeomorph ∘
      ThreeManifold.SelfAttachment.coreInteriorToCore c.toBallChart d.toBallChart)
  have hg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g :=
    DifferentialGeometry.isLocalDiffeomorph_comp F.val.isLocalDiffeomorph S.coreToBand_isLocalDiffeomorph
  apply C.isLocalDiffeomorphAt_of_open_ambient_map D (ThreeManifold.SelfAttachment.coreInterior c.toBallChart d.toBallChart) g hg
  · intro y
    rw [hK]
    have he := S.coreToBand_mem_ball_union_iff F e b hec hed hb
      (ThreeManifold.SelfAttachment.coreInteriorToCore c.toBallChart d.toBallChart y)
    have hy : y.val ∉ c.chart '' ball 0 1 ∪ d.chart '' ball 0 1 :=
      (ThreeManifold.SelfAttachment.coreInteriorToCore c.toBallChart d.toBallChart y).property
    change ¬(y.val ∈ c.chart '' ball 0 1 ∪ d.chart '' ball 0 1 ∨
      y.val ∈ ⋃ i, (e i).chart '' ball (0 : ComplementSmooth.E3) 1) ↔ _
    simp only [hy, false_or]
    exact not_congr he.symm
  · intro y hy
    obtain ⟨hy', hfy⟩ := hf y
    exact hfy
  · exact hx

end DifferentialGeometry.Topology.SmoothSelfAttachment
end
end

set_option autoImplicit false
noncomputable section
open Set Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w
abbrev PairedBallLoopSmooth.E3 := EuclideanSpace ℝ (Fin 3)
variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (s : E) (hloop : endpoint s true = endpoint s false)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallLoopSmooth.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallLoopSmooth.E3) 2))

include hloop in
private theorem selected_mem_coreInterior (x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false))
    (hx : (⟨endpoint s false, x⟩ : Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v) ∈ seamCore N endpoint chart hdisj s) :
    x.val ∈ SelfAttachment.coreInterior (chart s false).toBallChart
      (loopSecondChart N endpoint chart s hloop).toBallChart := by
  have h := (mem_seamCore_iff N endpoint chart hdisj s _).mp hx
  rintro (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
  · exact h (Or.inl ⟨y, hy, congrArg (Sigma.mk (endpoint s false)) hyx⟩)
  · refine h (Or.inr ⟨y, hy, ?_⟩)
    exact (incidenceChart_sigma_apply N endpoint chart (endpoint s false) ⟨(s, true), hloop⟩ y).symm.trans
      (congrArg (Sigma.mk (endpoint s false)) hyx)

variable (a : BoundaryAttachment)
  (S : SmoothSelfAttachment (chart s false) (loopSecondChart N endpoint chart s hloop)
    (disjoint_loop_charts N endpoint chart s hloop hdisj) a)
  {Z : ClosedOrientedManifold.{u} 3}
  (F : ClosedOrientedManifold.OrientedDiffeomorph S.toConnectedClosedOrientedManifold.toClosedOrientedManifold Z)
  (b : {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = endpoint s false} → OrientedBallChart Z)
  (hb : ∀ i x, x ∈ closedBall (0 : PairedBallLoopSmooth.E3) 2 →
    ∃ hx : (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) i).chart x ∈
      ((chart s false).chart '' ball 0 1 ∪ (loopSecondChart N endpoint chart s hloop).chart '' ball 0 1)ᶜ,
      (b i).chart x = F.val (SelfAttachment.Defs.coreInclusion (chart s false).toBallChart
        (loopSecondChart N endpoint chart s hloop).toBallChart
        (disjoint_loop_charts N endpoint chart s hloop hdisj) a.val.toHomeomorph
        ⟨(PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) i).chart x, hx⟩))
  (C : ∀ v, SmoothBoundaryAtlas (𝓡 3) 3
    {x : (N v).Carrier | (⟨v, x⟩ : Σ v, (N v).Carrier) ∉ ⋃ p, PairedBallGluing.flagMap N endpoint chart p '' ball (0 : PairedBallLoopSmooth.E3) 1})
  (D : SmoothBoundaryAtlas (𝓡 3) 3 {y : Z.Carrier | y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1})
  (H : Quot (seamRel N endpoint chart hdisj s a) →
    {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} ⊕
      (Σ v : {v // v ≠ endpoint s false}, PairedBallGluing.PuncturedFactor N endpoint chart v.val))
  (hH : ∀ x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false),
    ∃ y, H (Quot.mk _ ⟨endpoint s false, x⟩) = Sum.inl y ∧
      y.val = F.val (SelfAttachment.coreToBand (chart s false).toBallChart
        (loopSecondChart N endpoint chart s hloop).toBallChart
        (disjoint_loop_charts N endpoint chart s hloop hdisj) a.val.toHomeomorph
        (loopPuncturedFactorHomeomorph N endpoint chart s hloop x).val))
  (hR : ∀ (v : {v // v ≠ endpoint s false}) (x : PairedBallGluing.PuncturedFactor N endpoint chart v.val),
    H (Quot.mk _ ⟨v.val, x⟩) = Sum.inr ⟨v, x⟩)

include hb hH hR in
theorem loop_seamCore_isLocalDiffeomorph :
    let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).toChartedSpace
    let _ : ChartedSpace (EuclideanHalfSpace 3) {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} := D.toChartedSpace
    IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (H ∘ seamCoreInclusion N endpoint chart hdisj s a) := by
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).toChartedSpace
  let _ : ∀ v, IsManifold (𝓡∂ 3) ∞ (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).isManifold
  let _ : ChartedSpace (EuclideanHalfSpace 3) {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} := D.toChartedSpace
  let _ : IsManifold (𝓡∂ 3) ∞ {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} := D.isManifold
  dsimp only
  let f := H ∘ Quot.mk (seamRel N endpoint chart hdisj s a)
  have hf : IsLocalDiffeomorphOn (𝓡∂ 3) (𝓡∂ 3) ∞ f (seamCore N endpoint chart hdisj s) := by
    rintro ⟨⟨v, x⟩, hx⟩
    by_cases hv : v = endpoint s false
    · subst v
      let _ := (C (endpoint s false)).toChartedSpace
      let _ := (C (endpoint s false)).isManifold
      let _ := D.toChartedSpace
      let _ := D.isManifold
      let L : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false) →
          {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} := fun y => Classical.choose (hH y)
      have hLval (y) : ∃ hy, (L y).val = F.val (SelfAttachment.coreToBand (chart s false).toBallChart
          (loopSecondChart N endpoint chart s hloop).toBallChart
          (disjoint_loop_charts N endpoint chart s hloop hdisj) a.val.toHomeomorph ⟨y.val, hy⟩) :=
        ⟨(loopPuncturedFactorHomeomorph N endpoint chart s hloop y).val.property,
          (Classical.choose_spec (hH y)).2⟩
      have hK (y : (N (endpoint s false)).Carrier) :
          (⟨endpoint s false, y⟩ : Σ v, (N v).Carrier) ∉ ⋃ p, PairedBallGluing.flagMap N endpoint chart p '' ball (0 : PairedBallLoopSmooth.E3) 1 ↔
          y ∉ ((chart s false).chart '' ball 0 1 ∪ (loopSecondChart N endpoint chart s hloop).chart '' ball 0 1) ∪
            ⋃ i, (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1 :=
        not_congr (loop_holes_iff N endpoint chart s hloop y)
      have hL := S.coreToBand_complement_isLocalDiffeomorphAt F
        (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false)) b
        (fun i y hy => remainingIncidenceChart_avoids_incidence N endpoint chart s hdisj (endpoint s false) i false rfl y hy)
        (fun i y hy => remainingIncidenceChart_avoids_incidence N endpoint chart s hdisj (endpoint s false) i true hloop y hy)
        hb hK (C (endpoint s false)) D L hLval x
        (selected_mem_coreInterior N endpoint chart s hloop hdisj x hx)
      have heq : f ∘ Sigma.mk (endpoint s false) = Sum.inl ∘ L := by
        funext y
        exact (Classical.choose_spec (hH y)).1
      have hL' : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ L x := hL
      have hcomp := hL'.comp (𝓡∂ 3) _ (isLocalDiffeomorph_sum_inl (I := 𝓡∂ 3)
        (N := Σ v : {v // v ≠ endpoint s false}, PairedBallGluing.PuncturedFactor N endpoint chart v.val) (L x))
      exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp (f := Sigma.mk (endpoint s false)) (x := x)
        (heq.symm ▸ hcomp) (isLocalDiffeomorph_sigmaMk (I := 𝓡∂ 3) (endpoint s false) x)
    · have heq : f ∘ Sigma.mk v = Sum.inr ∘ (fun y => (⟨⟨v, hv⟩, y⟩ :
          Σ w : {w // w ≠ endpoint s false}, PairedBallGluing.PuncturedFactor N endpoint chart w.val)) := by
        funext y
        exact hR ⟨v, hv⟩ y
      have hcomp := (isLocalDiffeomorph_sigmaMk (I := 𝓡∂ 3)
        (M := fun w : {w // w ≠ endpoint s false} => PairedBallGluing.PuncturedFactor N endpoint chart w.val) ⟨v, hv⟩ x).comp
        (𝓡∂ 3) _ (isLocalDiffeomorph_sum_inr (I := 𝓡∂ 3)
          (M := Σ w : {w // w ≠ endpoint s false}, PairedBallGluing.PuncturedFactor N endpoint chart w.val)
          (N := {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1}) ⟨⟨v, hv⟩, x⟩)
      exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp (f := Sigma.mk v) (x := x)
        (heq.symm ▸ hcomp) (isLocalDiffeomorph_sigmaMk (I := 𝓡∂ 3) v x)
  exact DifferentialGeometry.isLocalDiffeomorph_restrict_open (seamCore N endpoint chart hdisj s) hf

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w
variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (s : E) (hloop : endpoint s true = endpoint s false)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallLoopSmooth.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallLoopSmooth.E3) 2))

private theorem radialPoint_cast_val (e : E) (b : Bool) (v : V) (hv : endpoint e b = v)
    (z : sphere (0 : PairedBallLoopSmooth.E3) 1) (r : ℝ) (hr : r ∈ Icc 1 2) :
    (hv ▸ radialPoint N endpoint chart hdisj e b z r hr).val =
      (PairedBallGluing.incidenceChart N endpoint chart v ⟨(e, b), hv⟩).chart (r • z.val) := by
  subst v
  rfl

private theorem radialPoint_cast_sigma (e : E) (b : Bool) (v : V) (hv : endpoint e b = v)
    (z : sphere (0 : PairedBallLoopSmooth.E3) 1) (r : ℝ) (hr : r ∈ Icc 1 2) :
    (⟨v, hv ▸ radialPoint N endpoint chart hdisj e b z r hr⟩ :
      Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v) =
      ⟨endpoint e b, radialPoint N endpoint chart hdisj e b z r hr⟩ := by
  subst v
  rfl

variable (a : BoundaryAttachment)
  (S : SmoothSelfAttachment (chart s false) (loopSecondChart N endpoint chart s hloop)
    (disjoint_loop_charts N endpoint chart s hloop hdisj) a)
  {Z : ClosedOrientedManifold.{u} 3}
  (F : ClosedOrientedManifold.OrientedDiffeomorph S.toConnectedClosedOrientedManifold.toClosedOrientedManifold Z)
  {ι : Type*} (b : ι → OrientedBallChart Z)
  {Y : Type*}
  (H : Quot (seamRel N endpoint chart hdisj s a) →
    {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} ⊕ Y)
  (hH : ∀ x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false),
    ∃ y, H (Quot.mk _ ⟨endpoint s false, x⟩) = Sum.inl y ∧
      y.val = F.val (SelfAttachment.coreToBand (chart s false).toBallChart
        (loopSecondChart N endpoint chart s hloop).toBallChart
        (disjoint_loop_charts N endpoint chart s hloop hdisj) a.val.toHomeomorph
        (loopPuncturedFactorHomeomorph N endpoint chart s hloop x).val))

include hH in
theorem loop_seamChart_image (p : SelfAttachment.directSeamDomain) :
    ∃ y, H (seamChart N endpoint chart hdisj s a p) = Sum.inl y ∧
      y.val = F.val (SelfAttachment.bandInteriorInclusion (chart s false).toBallChart
        (loopSecondChart N endpoint chart s hloop).toBallChart
        (disjoint_loop_charts N endpoint chart s hloop hdisj) a.val.toHomeomorph
        ⟨(p.val.1, 1 / 2 - p.val.2), mem_univ _,
          by constructor <;> linarith [p.property.2.1, p.property.2.2]⟩) := by
  have hseam := SelfAttachment.directToBand_directSeam (chart s false).toBallChart
    (loopSecondChart N endpoint chart s hloop).toBallChart
    (disjoint_loop_charts N endpoint chart s hloop hdisj) a.val.toHomeomorph p
  by_cases ht : 0 ≤ p.val.2
  · let hr : 1 + p.val.2 ∈ Icc 1 2 := ⟨by linarith, by linarith [p.property.2.2]⟩
    obtain ⟨y, hy, hyval⟩ := hH (radialPoint N endpoint chart hdisj s false p.val.1 (1 + p.val.2) hr)
    refine ⟨y, ?_, hyval.trans ?_⟩
    · simpa only [seamChart, dite_eq_left ht] using hy
    · apply congrArg F.val
      rw [SelfAttachment.directSeam, dite_eq_left ht] at hseam
      exact hseam
  · let hr : 1 - p.val.2 ∈ Icc 1 2 := ⟨by linarith, by linarith [p.property.2.1]⟩
    let x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false) :=
      hloop ▸ radialPoint N endpoint chart hdisj s true (a.val p.val.1) (1 - p.val.2) hr
    obtain ⟨y, hy, hyval⟩ := hH x
    have hx : (⟨endpoint s false, x⟩ : Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v) =
        ⟨endpoint s true, radialPoint N endpoint chart hdisj s true (a.val p.val.1) (1 - p.val.2) hr⟩ :=
      radialPoint_cast_sigma N endpoint chart hdisj s true (endpoint s false) hloop _ _ _
    refine ⟨y, ?_, hyval.trans ?_⟩
    · rw [seamChart, dite_eq_right ht]
      exact (congrArg (fun q => H (Quot.mk _ q)) hx).symm.trans hy
    · apply congrArg F.val
      rw [SelfAttachment.directSeam, dite_eq_right ht] at hseam
      have hxval : (loopPuncturedFactorHomeomorph N endpoint chart s hloop x).val =
          (chart s false).toBallChart.secondRadialMap
            (loopSecondChart N endpoint chart s hloop).toBallChart
            (disjoint_loop_charts N endpoint chart s hloop hdisj)
            (a.val p.val.1) (1 - p.val.2) hr := by
        apply Subtype.ext
        exact radialPoint_cast_val N endpoint chart hdisj s true (endpoint s false) hloop _ _ _
      rw [hxval]
      exact hseam

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w
variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (s : E) (hloop : endpoint s true = endpoint s false)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallLoopSmooth.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallLoopSmooth.E3) 2))
  (a : BoundaryAttachment)
  (S : SmoothSelfAttachment (chart s false) (loopSecondChart N endpoint chart s hloop)
    (disjoint_loop_charts N endpoint chart s hloop hdisj) a)
  {Z : ClosedOrientedManifold.{u} 3}
  (F : ClosedOrientedManifold.OrientedDiffeomorph S.toConnectedClosedOrientedManifold.toClosedOrientedManifold Z)
  {ι : Type*} [Finite ι] (b : ι → OrientedBallChart Z)
  (hb : ∀ i, (b i).chart '' closedBall (0 : PairedBallLoopSmooth.E3) 1 ⊆
    range (F.val ∘ SelfAttachment.Defs.coreInclusion (chart s false).toBallChart
      (loopSecondChart N endpoint chart s hloop).toBallChart
      (disjoint_loop_charts N endpoint chart s hloop hdisj) a.val.toHomeomorph))
  (C : SmoothBoundaryAtlas (𝓡 3) 3 {y : Z.Carrier | y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1})
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
  (H : Quot (seamRel N endpoint chart hdisj s a) →
    {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} ⊕ Y)
  (hH : ∀ x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false),
    ∃ y, H (Quot.mk _ ⟨endpoint s false, x⟩) = Sum.inl y ∧
      y.val = F.val (SelfAttachment.coreToBand (chart s false).toBallChart
        (loopSecondChart N endpoint chart s hloop).toBallChart
        (disjoint_loop_charts N endpoint chart s hloop hdisj) a.val.toHomeomorph
        (loopPuncturedFactorHomeomorph N endpoint chart s hloop x).val))

include hH hb in
theorem loop_seamChart_isLocalDiffeomorph :
    let _ : ChartedSpace (EuclideanHalfSpace 3) {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} := C.toChartedSpace
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (H ∘ seamChart N endpoint chart hdisj s a) := by
  let _ : ChartedSpace (EuclideanHalfSpace 3) {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} := C.toChartedSpace
  let _ : IsManifold (𝓡∂ 3) ∞ {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} := C.isManifold
  dsimp only
  have heq : (H ∘ seamChart N endpoint chart hdisj s a) = Sum.inl ∘ S.directSeamComplement F b hb := by
    funext p
    obtain ⟨y, hy, hval⟩ := loop_seamChart_image N endpoint chart s hloop hdisj a S F b H hH p
    exact hy.trans (congrArg Sum.inl (Subtype.ext hval))
  exact heq.symm ▸ DifferentialGeometry.isLocalDiffeomorph_comp
    (isLocalDiffeomorph_sum_inl (I := 𝓡∂ 3) (N := Y))
    (S.directSeamComplement_isLocalDiffeomorph F b hb C)

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w
variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (s : E) (hloop : endpoint s true = endpoint s false)
  (b : {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = endpoint s false} →
    OrientedBallChart (loopFactor N endpoint s none).toClosedOrientedManifold)
  (C : ∀ v, SmoothBoundaryAtlas (𝓡 3) 3
    {x : (N v).Carrier | (⟨v, x⟩ : Σ v, (N v).Carrier) ∉ ⋃ p, PairedBallGluing.flagMap N endpoint chart p '' ball (0 : PairedBallLoopSmooth.E3) 1})
  (D : SmoothBoundaryAtlas (𝓡 3) 3
    {y : (loopFactor N endpoint s none).Carrier | y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1})
  (C' : ∀ v, SmoothBoundaryAtlas (𝓡 3) 3
    {x : (loopFactor N endpoint s v).Carrier |
      (⟨v, x⟩ : Σ v, (loopFactor N endpoint s v).Carrier) ∉
        ⋃ p, PairedBallGluing.flagMap (loopFactor N endpoint s)
          (fun e t => (loopFlag N endpoint chart s b e t).fst)
          (fun e t => (loopFlag N endpoint chart s b e t).snd) p '' ball (0 : PairedBallLoopSmooth.E3) 1})

theorem loopPuncturedFactorHomeomorphSplit_isLocalDiffeomorph :
    let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).toChartedSpace
    let _ : ChartedSpace (EuclideanHalfSpace 3) {y : (loopFactor N endpoint s none).Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} := D.toChartedSpace
    let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
      (PairedBallGluing.PuncturedFactor (loopFactor N endpoint s)
        (fun e t => (loopFlag N endpoint chart s b e t).fst)
        (fun e t => (loopFlag N endpoint chart s b e t).snd) v) := fun v => (C' v).toChartedSpace
    IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (loopPuncturedFactorHomeomorphSplit N endpoint chart s b hloop) := by
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).toChartedSpace
  let _ : ∀ v, IsManifold (𝓡∂ 3) ∞ (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).isManifold
  let _ : ChartedSpace (EuclideanHalfSpace 3) {y : (loopFactor N endpoint s none).Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} := D.toChartedSpace
  let _ : IsManifold (𝓡∂ 3) ∞ {y : (loopFactor N endpoint s none).Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} := D.isManifold
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
    (PairedBallGluing.PuncturedFactor (loopFactor N endpoint s)
      (fun e t => (loopFlag N endpoint chart s b e t).fst)
      (fun e t => (loopFlag N endpoint chart s b e t).snd) v) := fun v => (C' v).toChartedSpace
  let _ : ∀ v, IsManifold (𝓡∂ 3) ∞
    (PairedBallGluing.PuncturedFactor (loopFactor N endpoint s)
      (fun e t => (loopFlag N endpoint chart s b e t).fst)
      (fun e t => (loopFlag N endpoint chart s b e t).snd) v) := fun v => (C' v).isManifold
  dsimp only
  apply (isLocalDiffeomorph_sigma_iff _).mpr
  intro v
  cases v with
  | none =>
    let _ := (C' none).toChartedSpace
    let _ := (C' none).isManifold
    let _ := D.toChartedSpace
    let _ := D.isManifold
    let T := (C' none).diffeomorphOfAmbient D (Diffeomorph.refl (𝓡 3) _ ∞)
      (fun x => not_congr (Set.ext_iff.mp (loopFlag_holes_none N endpoint chart s b (ball 0 1)) x))
    have heq : loopPuncturedFactorHomeomorphSplit N endpoint chart s b hloop ∘ Sigma.mk none =
        Sum.inl ∘ T := by funext x; rfl
    rw [heq]
    exact DifferentialGeometry.isLocalDiffeomorph_comp isLocalDiffeomorph_sum_inl T.isLocalDiffeomorph
  | some v =>
    let _ := (C' (some v)).toChartedSpace
    let _ := (C' (some v)).isManifold
    let _ := (C v.val).toChartedSpace
    let _ := (C v.val).isManifold
    let T := (C' (some v)).diffeomorphOfAmbient (C v.val) (Diffeomorph.refl (𝓡 3) _ ∞)
      (fun x => not_congr (Set.ext_iff.mp (loopFlag_holes_some N endpoint chart s b hloop v (ball 0 1)) x))
    have heq : loopPuncturedFactorHomeomorphSplit N endpoint chart s b hloop ∘ Sigma.mk (some v) =
        Sum.inr ∘ (Sigma.mk v ∘ T) := by funext x; rfl
    rw [heq]
    exact DifferentialGeometry.isLocalDiffeomorph_comp isLocalDiffeomorph_sum_inr
      (DifferentialGeometry.isLocalDiffeomorph_comp (isLocalDiffeomorph_sigmaMk v) T.isLocalDiffeomorph)

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w
variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (s : E) (hloop : endpoint s true = endpoint s false)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallLoopSmooth.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallLoopSmooth.E3) 2))

variable (a : BoundaryAttachment)
  (S : SmoothSelfAttachment (chart s false) (loopSecondChart N endpoint chart s hloop)
    (disjoint_loop_charts N endpoint chart s hloop hdisj) a)
  {Z : ClosedOrientedManifold.{u} 3}
  (F : ClosedOrientedManifold.OrientedDiffeomorph S.toConnectedClosedOrientedManifold.toClosedOrientedManifold Z)
  (b : {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = endpoint s false} → OrientedBallChart Z)
  (hb : ∀ i x, x ∈ closedBall (0 : PairedBallLoopSmooth.E3) 2 →
    ∃ hx : (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) i).chart x ∈
      ((chart s false).chart '' ball 0 1 ∪ (loopSecondChart N endpoint chart s hloop).chart '' ball 0 1)ᶜ,
      (b i).chart x = F.val (SelfAttachment.Defs.coreInclusion (chart s false).toBallChart
        (loopSecondChart N endpoint chart s hloop).toBallChart
        (disjoint_loop_charts N endpoint chart s hloop hdisj) a.val.toHomeomorph
        ⟨(PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) i).chart x, hx⟩))
  (C : ∀ v, SmoothBoundaryAtlas (𝓡 3) 3
    {x : (N v).Carrier | (⟨v, x⟩ : Σ v, (N v).Carrier) ∉ ⋃ p, PairedBallGluing.flagMap N endpoint chart p '' ball (0 : PairedBallLoopSmooth.E3) 1})
  (D : SmoothBoundaryAtlas (𝓡 3) 3 {y : Z.Carrier | y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1})
  (H : Quot (seamRel N endpoint chart hdisj s a) →
    {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} ⊕
      (Σ v : {v // v ≠ endpoint s false}, PairedBallGluing.PuncturedFactor N endpoint chart v.val))
  (hH : ∀ x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false),
    ∃ y, H (Quot.mk _ ⟨endpoint s false, x⟩) = Sum.inl y ∧
      y.val = F.val (SelfAttachment.coreToBand (chart s false).toBallChart
        (loopSecondChart N endpoint chart s hloop).toBallChart
        (disjoint_loop_charts N endpoint chart s hloop hdisj) a.val.toHomeomorph
        (loopPuncturedFactorHomeomorph N endpoint chart s hloop x).val))
  (hR : ∀ (v : {v // v ≠ endpoint s false}) (x : PairedBallGluing.PuncturedFactor N endpoint chart v.val),
    H (Quot.mk _ ⟨v.val, x⟩) = Sum.inr ⟨v, x⟩)

variable [Finite E]

include hb hH hR in
theorem exists_loop_split_smooth_atlas :
    let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).toChartedSpace
    let _ : ChartedSpace (EuclideanHalfSpace 3) {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} := D.toChartedSpace
    ∀ h : Quot (seamRel N endpoint chart hdisj s a) ≃ₜ
      {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} ⊕
        (Σ v : {v // v ≠ endpoint s false}, PairedBallGluing.PuncturedFactor N endpoint chart v.val),
    (∀ x, h x = H x) →
    ∃ A : ChartedSpace (EuclideanHalfSpace 3) (Quot (seamRel N endpoint chart hdisj s a)),
      let _ := A
      IsManifold (𝓡∂ 3) ∞ (Quot (seamRel N endpoint chart hdisj s a)) ∧
        IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (seamCoreInclusion N endpoint chart hdisj s a) ∧
        IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (seamChart N endpoint chart hdisj s a) ∧
        ∃ G : Diffeomorph (𝓡∂ 3) (𝓡∂ 3) (Quot (seamRel N endpoint chart hdisj s a))
          ({y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} ⊕
            (Σ v : {v // v ≠ endpoint s false}, PairedBallGluing.PuncturedFactor N endpoint chart v.val)) ∞,
          ∀ x, G x = H x := by
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).toChartedSpace
  let _ : ∀ v, IsManifold (𝓡∂ 3) ∞ (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).isManifold
  let _ : ChartedSpace (EuclideanHalfSpace 3) {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} := D.toChartedSpace
  let _ : IsManifold (𝓡∂ 3) ∞ {y : Z.Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} := D.isManifold
  dsimp only
  intro h heq
  have hbcore : ∀ i, (b i).chart '' closedBall (0 : PairedBallLoopSmooth.E3) 1 ⊆
      range (F.val ∘ SelfAttachment.Defs.coreInclusion (chart s false).toBallChart
        (loopSecondChart N endpoint chart s hloop).toBallChart
        (disjoint_loop_charts N endpoint chart s hloop hdisj) a.val.toHomeomorph) := by
    rintro i _ ⟨x, hx, rfl⟩
    obtain ⟨hx', hb'⟩ := hb i x (_root_.Metric.closedBall_subset_closedBall (by norm_num) hx)
    exact ⟨⟨_, hx'⟩, hb'.symm⟩
  have hcore := loop_seamCore_isLocalDiffeomorph N endpoint chart s hloop hdisj a S F b hb C D H hH hR
  have hseam := loop_seamChart_isLocalDiffeomorph N endpoint chart s hloop hdisj a S F b hbcore D H hH
  have heq' : (h : _ → _) = H := funext heq
  obtain ⟨A, hA, hc, hs, G, hG⟩ := exists_smooth_seam_atlas_of_comp_local_maps
    N endpoint chart hdisj s a h (heq'.symm ▸ hcore) (heq'.symm ▸ hseam)
  exact ⟨A, hA, hc, hs, G, fun x => (hG x).trans (heq x)⟩

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w
variable {V : Type v} {E : Type w} [Finite E]
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (s : E) (hloop : endpoint s true = endpoint s false)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallLoopSmooth.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallLoopSmooth.E3) 2))
  (S : SmoothSelfAttachment (chart s false) (loopSecondChart N endpoint chart s hloop)
    (disjoint_loop_charts N endpoint chart s hloop hdisj) boundaryAttachment)
  (F : ClosedOrientedManifold.OrientedDiffeomorph S.toConnectedClosedOrientedManifold.toClosedOrientedManifold
    (loopFactor N endpoint s none).toClosedOrientedManifold)
  (b : {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = endpoint s false} →
    OrientedBallChart (loopFactor N endpoint s none).toClosedOrientedManifold)
  (hb : ∀ i x, x ∈ closedBall (0 : PairedBallLoopSmooth.E3) 2 →
    ∃ hx : (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) i).chart x ∈
      ((chart s false).chart '' ball 0 1 ∪ (loopSecondChart N endpoint chart s hloop).chart '' ball 0 1)ᶜ,
      (b i).chart x = F.val (SelfAttachment.Defs.coreInclusion (chart s false).toBallChart
        (loopSecondChart N endpoint chart s hloop).toBallChart
        (disjoint_loop_charts N endpoint chart s hloop hdisj) boundaryAttachment.val.toHomeomorph
        ⟨(PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) i).chart x, hx⟩))
  (C : ∀ v, SmoothBoundaryAtlas (𝓡 3) 3
    {x : (N v).Carrier | (⟨v, x⟩ : Σ v, (N v).Carrier) ∉ ⋃ p, PairedBallGluing.flagMap N endpoint chart p '' ball (0 : PairedBallLoopSmooth.E3) 1})
  (D : SmoothBoundaryAtlas (𝓡 3) 3
    {y : (loopFactor N endpoint s none).Carrier | y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1})
  (C' : ∀ v, SmoothBoundaryAtlas (𝓡 3) 3
    {x : (loopFactor N endpoint s v).Carrier |
      (⟨v, x⟩ : Σ v, (loopFactor N endpoint s v).Carrier) ∉
        ⋃ p, PairedBallGluing.flagMap (loopFactor N endpoint s)
          (fun e t => (loopFlag N endpoint chart s b e t).fst)
          (fun e t => (loopFlag N endpoint chart s b e t).snd) p '' ball (0 : PairedBallLoopSmooth.E3) 1})
  (H : Quot (seamRel N endpoint chart hdisj s boundaryAttachment) ≃ₜ
    (Σ v, PairedBallGluing.PuncturedFactor (loopFactor N endpoint s)
      (fun e t => (loopFlag N endpoint chart s b e t).fst)
      (fun e t => (loopFlag N endpoint chart s b e t).snd) v))
  (hH : ∀ x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false),
    ∃ y, loopPuncturedFactorHomeomorphSplit N endpoint chart s b hloop (H (Quot.mk _ ⟨endpoint s false, x⟩)) = Sum.inl y ∧
      y.val = F.val (SelfAttachment.coreToBand (chart s false).toBallChart
        (loopSecondChart N endpoint chart s hloop).toBallChart
        (disjoint_loop_charts N endpoint chart s hloop hdisj) boundaryAttachment.val.toHomeomorph
        (loopPuncturedFactorHomeomorph N endpoint chart s hloop x).val))
  (hR : ∀ (v : {v // v ≠ endpoint s false}) (x : PairedBallGluing.PuncturedFactor N endpoint chart v.val),
    loopPuncturedFactorHomeomorphSplit N endpoint chart s b hloop (H (Quot.mk _ ⟨v.val, x⟩)) = Sum.inr ⟨v, x⟩)

include hb hH hR D in
theorem exists_loop_smooth_atlas_of_representatives :
    let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).toChartedSpace
    let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
      (PairedBallGluing.PuncturedFactor (loopFactor N endpoint s)
        (fun e t => (loopFlag N endpoint chart s b e t).fst)
        (fun e t => (loopFlag N endpoint chart s b e t).snd) v) := fun v => (C' v).toChartedSpace
    ∃ A : ChartedSpace (EuclideanHalfSpace 3) (Quot (seamRel N endpoint chart hdisj s boundaryAttachment)),
      let _ := A
      IsManifold (𝓡∂ 3) ∞ (Quot (seamRel N endpoint chart hdisj s boundaryAttachment)) ∧
        IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (seamCoreInclusion N endpoint chart hdisj s boundaryAttachment) ∧
        IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (seamChart N endpoint chart hdisj s boundaryAttachment) ∧
        ∃ G : Diffeomorph (𝓡∂ 3) (𝓡∂ 3) (Quot (seamRel N endpoint chart hdisj s boundaryAttachment))
          (Σ v, PairedBallGluing.PuncturedFactor (loopFactor N endpoint s)
            (fun e t => (loopFlag N endpoint chart s b e t).fst)
            (fun e t => (loopFlag N endpoint chart s b e t).snd) v) ∞,
          ∀ x, G x = H x := by
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).toChartedSpace
  let _ : ∀ v, IsManifold (𝓡∂ 3) ∞ (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).isManifold
  let _ : ChartedSpace (EuclideanHalfSpace 3) {y : (loopFactor N endpoint s none).Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} := D.toChartedSpace
  let _ : IsManifold (𝓡∂ 3) ∞ {y : (loopFactor N endpoint s none).Carrier // y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} := D.isManifold
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
    (PairedBallGluing.PuncturedFactor (loopFactor N endpoint s)
      (fun e t => (loopFlag N endpoint chart s b e t).fst)
      (fun e t => (loopFlag N endpoint chart s b e t).snd) v) := fun v => (C' v).toChartedSpace
  let _ : ∀ v, IsManifold (𝓡∂ 3) ∞
    (PairedBallGluing.PuncturedFactor (loopFactor N endpoint s)
      (fun e t => (loopFlag N endpoint chart s b e t).fst)
      (fun e t => (loopFlag N endpoint chart s b e t).snd) v) := fun v => (C' v).isManifold
  dsimp only
  let J := loopPuncturedFactorHomeomorphSplit N endpoint chart s b hloop
  have hJ := loopPuncturedFactorHomeomorphSplit_isLocalDiffeomorph N endpoint chart s hloop b C D C'
  let E := hJ.diffeomorphOfBijective J.bijective
  let L := H.trans J
  obtain ⟨A, hA, hc, hs, G, hG⟩ := exists_loop_split_smooth_atlas
    N endpoint chart s hloop hdisj boundaryAttachment S F b hb C D L hH hR L (fun _ => rfl)
  let _ := A
  refine ⟨A, hA, hc, hs, G.trans E.symm, ?_⟩
  intro x
  change E.symm (G x) = H x
  apply E.injective
  exact (E.apply_symm_apply (G x)).trans (hG x)

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w
variable {V : Type v} {E : Type w} [Finite E]
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (s : E) (hloop : endpoint s true = endpoint s false)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallLoopSmooth.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallLoopSmooth.E3) 2))
  (S : SmoothSelfAttachment (chart s false) (loopSecondChart N endpoint chart s hloop)
    (disjoint_loop_charts N endpoint chart s hloop hdisj) boundaryAttachment)
  (F : ClosedOrientedManifold.OrientedDiffeomorph S.toConnectedClosedOrientedManifold.toClosedOrientedManifold
    (loopFactor N endpoint s none).toClosedOrientedManifold)
  (b : {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = endpoint s false} →
    OrientedBallChart (loopFactor N endpoint s none).toClosedOrientedManifold)
  (hb : ∀ i x, x ∈ closedBall (0 : PairedBallLoopSmooth.E3) 2 →
    ∃ hx : (PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) i).chart x ∈
      ((chart s false).chart '' ball 0 1 ∪ (loopSecondChart N endpoint chart s hloop).chart '' ball 0 1)ᶜ,
      (b i).chart x = F.val (SelfAttachment.Defs.coreInclusion (chart s false).toBallChart
        (loopSecondChart N endpoint chart s hloop).toBallChart
        (disjoint_loop_charts N endpoint chart s hloop hdisj) boundaryAttachment.val.toHomeomorph
        ⟨(PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false) i).chart x, hx⟩))
  (C : ∀ v, SmoothBoundaryAtlas (𝓡 3) 3
    {x : (N v).Carrier | (⟨v, x⟩ : Σ v, (N v).Carrier) ∉ ⋃ p, PairedBallGluing.flagMap N endpoint chart p '' ball (0 : PairedBallLoopSmooth.E3) 1})
  (C' : ∀ v, SmoothBoundaryAtlas (𝓡 3) 3
    {x : (loopFactor N endpoint s v).Carrier |
      (⟨v, x⟩ : Σ v, (loopFactor N endpoint s v).Carrier) ∉
        ⋃ p, PairedBallGluing.flagMap (loopFactor N endpoint s)
          (fun e t => (loopFlag N endpoint chart s b e t).fst)
          (fun e t => (loopFlag N endpoint chart s b e t).snd) p '' ball (0 : PairedBallLoopSmooth.E3) 1})
  (H : Quot (seamRel N endpoint chart hdisj s boundaryAttachment) ≃ₜ
    (Σ v, PairedBallGluing.PuncturedFactor (loopFactor N endpoint s)
      (fun e t => (loopFlag N endpoint chart s b e t).fst)
      (fun e t => (loopFlag N endpoint chart s b e t).snd) v))
  (hH : ∀ x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false),
    ∃ y, loopPuncturedFactorHomeomorphSplit N endpoint chart s b hloop (H (Quot.mk _ ⟨endpoint s false, x⟩)) = Sum.inl y ∧
      y.val = F.val (SelfAttachment.coreToBand (chart s false).toBallChart
        (loopSecondChart N endpoint chart s hloop).toBallChart
        (disjoint_loop_charts N endpoint chart s hloop hdisj) boundaryAttachment.val.toHomeomorph
        (loopPuncturedFactorHomeomorph N endpoint chart s hloop x).val))
  (hR : ∀ (v : {v // v ≠ endpoint s false}) (x : PairedBallGluing.PuncturedFactor N endpoint chart v.val),
    loopPuncturedFactorHomeomorphSplit N endpoint chart s b hloop (H (Quot.mk _ ⟨v.val, x⟩)) = Sum.inr ⟨v, x⟩)

include hb hH hR in
theorem exists_loop_smooth_atlas_of_factor_representatives :
    let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).toChartedSpace
    let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
      (PairedBallGluing.PuncturedFactor (loopFactor N endpoint s)
        (fun e t => (loopFlag N endpoint chart s b e t).fst)
        (fun e t => (loopFlag N endpoint chart s b e t).snd) v) := fun v => (C' v).toChartedSpace
    ∃ A : ChartedSpace (EuclideanHalfSpace 3) (Quot (seamRel N endpoint chart hdisj s boundaryAttachment)),
      let _ := A
      IsManifold (𝓡∂ 3) ∞ (Quot (seamRel N endpoint chart hdisj s boundaryAttachment)) ∧
        IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (seamCoreInclusion N endpoint chart hdisj s boundaryAttachment) ∧
        IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (seamChart N endpoint chart hdisj s boundaryAttachment) ∧
        ∃ G : Diffeomorph (𝓡∂ 3) (𝓡∂ 3) (Quot (seamRel N endpoint chart hdisj s boundaryAttachment))
          (Σ v, PairedBallGluing.PuncturedFactor (loopFactor N endpoint s)
            (fun e t => (loopFlag N endpoint chart s b e t).fst)
            (fun e t => (loopFlag N endpoint chart s b e t).snd) v) ∞,
          ∀ x, G x = H x := by
  have hK : {x : (loopFactor N endpoint s none).Carrier |
      (⟨none, x⟩ : Σ v, (loopFactor N endpoint s v).Carrier) ∉
        ⋃ p, PairedBallGluing.flagMap (loopFactor N endpoint s)
          (fun e t => (loopFlag N endpoint chart s b e t).fst)
          (fun e t => (loopFlag N endpoint chart s b e t).snd) p '' ball (0 : PairedBallLoopSmooth.E3) 1} =
      {y : (loopFactor N endpoint s none).Carrier | y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} := by
    ext x
    exact not_congr (Set.ext_iff.mp (loopFlag_holes_none N endpoint chart s b (ball 0 1)) x)
  let D : SmoothBoundaryAtlas (𝓡 3) 3 {y : (loopFactor N endpoint s none).Carrier |
      y ∉ ⋃ i, (b i).chart '' ball (0 : PairedBallLoopSmooth.E3) 1} := hK ▸ C' none
  exact exists_loop_smooth_atlas_of_representatives N endpoint chart s hloop hdisj S F b hb C D C' H hH hR

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w
variable {V : Type v} {E : Type w} [Finite E]
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (s : E) (hloop : endpoint s true = endpoint s false)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallLoopSmooth.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallLoopSmooth.E3) 2))
  (C : ∀ v, SmoothBoundaryAtlas (𝓡 3) 3
    {x : (N v).Carrier | (⟨v, x⟩ : Σ v, (N v).Carrier) ∉ ⋃ p, PairedBallGluing.flagMap N endpoint chart p '' ball (0 : PairedBallLoopSmooth.E3) 1})

theorem exists_smooth_loop_homeomorph :
    let p := chart s false
    let q := loopSecondChart N endpoint chart s hloop
    let hd := disjoint_loop_charts N endpoint chart s hloop hdisj
    let e := PairedBallGluing.remainingIncidenceChart N endpoint chart s (endpoint s false)
    ∃ S : SmoothSelfAttachment p q hd boundaryAttachment,
    ∃ F : ClosedOrientedManifold.OrientedDiffeomorph
      S.toConnectedClosedOrientedManifold.toClosedOrientedManifold
      (connectedSum (N (endpoint s false)) sphereTwoTimesCircleLift).toClosedOrientedManifold,
    ∃ b : {p : E × Bool // p.1 ≠ s ∧ endpoint p.1 p.2 = endpoint s false} →
      OrientedBallChart
        (connectedSum (N (endpoint s false)) sphereTwoTimesCircleLift).toClosedOrientedManifold,
      (∀ i x, x ∈ closedBall (0 : PairedBallLoopSmooth.E3) 2 →
        ∃ hx : (e i).chart x ∈ (p.chart '' ball 0 1 ∪ q.chart '' ball 0 1)ᶜ,
          (b i).chart x = F.val (SelfAttachment.Defs.coreInclusion p.toBallChart q.toBallChart hd
            boundaryAttachment.val.toHomeomorph ⟨(e i).chart x, hx⟩)) ∧
      ∃ hb : Pairwise fun p q =>
        Disjoint (PairedBallGluing.flagMap (loopFactor N endpoint s)
          (fun e t => (loopFlag N endpoint chart s b e t).fst)
          (fun e t => (loopFlag N endpoint chart s b e t).snd) p '' closedBall (0 : PairedBallLoopSmooth.E3) 2)
        (PairedBallGluing.flagMap (loopFactor N endpoint s)
          (fun e t => (loopFlag N endpoint chart s b e t).fst)
          (fun e t => (loopFlag N endpoint chart s b e t).snd) q '' closedBall (0 : PairedBallLoopSmooth.E3) 2),
        ∃ H : Quot (seamRel N endpoint chart hdisj s boundaryAttachment) ≃ₜ
          (Σ v, PairedBallGluing.PuncturedFactor (loopFactor N endpoint s)
            (fun e t => (loopFlag N endpoint chart s b e t).fst)
            (fun e t => (loopFlag N endpoint chart s b e t).snd) v),
          (∀ C' : ∀ v, SmoothBoundaryAtlas (𝓡 3) 3
            {x : (loopFactor N endpoint s v).Carrier |
              (⟨v, x⟩ : Σ v, (loopFactor N endpoint s v).Carrier) ∉
                ⋃ p, PairedBallGluing.flagMap (loopFactor N endpoint s)
                  (fun e t => (loopFlag N endpoint chart s b e t).fst)
                  (fun e t => (loopFlag N endpoint chart s b e t).snd) p '' ball (0 : PairedBallLoopSmooth.E3) 1},
            let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart v) := fun v => (C v).toChartedSpace
            let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
              (PairedBallGluing.PuncturedFactor (loopFactor N endpoint s)
                (fun e t => (loopFlag N endpoint chart s b e t).fst)
                (fun e t => (loopFlag N endpoint chart s b e t).snd) v) := fun v => (C' v).toChartedSpace
            ∃ A : ChartedSpace (EuclideanHalfSpace 3) (Quot (seamRel N endpoint chart hdisj s boundaryAttachment)),
              let _ := A
              IsManifold (𝓡∂ 3) ∞ (Quot (seamRel N endpoint chart hdisj s boundaryAttachment)) ∧
                IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (seamCoreInclusion N endpoint chart hdisj s boundaryAttachment) ∧
                IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (seamChart N endpoint chart hdisj s boundaryAttachment) ∧
                ∃ G : Diffeomorph (𝓡∂ 3) (𝓡∂ 3) (Quot (seamRel N endpoint chart hdisj s boundaryAttachment))
                  (Σ v, PairedBallGluing.PuncturedFactor (loopFactor N endpoint s)
                    (fun e t => (loopFlag N endpoint chart s b e t).fst)
                    (fun e t => (loopFlag N endpoint chart s b e t).snd) v) ∞,
                  ∀ x, G x = H x) ∧
          (∀ x : PairedBallGluing.PuncturedFactor N endpoint chart (endpoint s false),
            ∃ y, loopPuncturedFactorHomeomorphSplit N endpoint chart s b hloop
                (H (Quot.mk _ ⟨endpoint s false, x⟩)) = Sum.inl y ∧
              y.val = F.val (SelfAttachment.coreToBand p.toBallChart q.toBallChart hd
                boundaryAttachment.val.toHomeomorph
                (loopPuncturedFactorHomeomorph N endpoint chart s hloop x).val)) ∧
          (∀ (v : {v // v ≠ endpoint s false}) (x : PairedBallGluing.PuncturedFactor N endpoint chart v.val),
            loopPuncturedFactorHomeomorphSplit N endpoint chart s b hloop
              (H (Quot.mk _ ⟨v.val, x⟩)) = Sum.inr ⟨v, x⟩) ∧
          ∀ (e : {e // e ≠ s}) (t : Bool) (z : sphere (0 : PairedBallLoopSmooth.E3) 1),
            H (Quot.mk _ ⟨endpoint e.val t, boundaryPoint N endpoint chart hdisj e.val t z⟩) =
              ⟨(loopFlag N endpoint chart s b e t).fst,
                boundaryPoint (loopFactor N endpoint s)
                  (fun e t => (loopFlag N endpoint chart s b e t).fst)
                  (fun e t => (loopFlag N endpoint chart s b e t).snd) hb e t z⟩ := by
  dsimp only
  obtain ⟨S, F, b, hb, hb', H, hH, hR, hboundary⟩ :=
    exists_loop_homeomorph N endpoint chart s hloop hdisj
  refine ⟨S, F, b, hb, hb', H, ?_, hH, hR, hboundary⟩
  intro C'
  exact exists_loop_smooth_atlas_of_factor_representatives
    N endpoint chart s hloop hdisj S F b hb C C' H hH hR

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_loopDiffeomorph_core {M : ConnectedClosedOrientedManifold.{u} 3}
    {Q : ClosedOrientedManifold.{u} 3}
    (E : SphericalCutCapTransition M.toClosedOrientedManifold Q) (a : E.tubes.Index)
    [Subsingleton E.tubes.Index] (hloop : E.cutCapVertex a false = E.cutCapVertex a true) :
    ∃ (S : SmoothSelfAttachment (E.capComponentBallChart (a, false))
        (ThreeManifold.loopSecondChart E.capped.component E.cutCapVertex
          (fun a t => E.capComponentBallChart (a, t)) a hloop.symm)
        (ThreeManifold.disjoint_loop_charts E.capped.component E.cutCapVertex
          (fun a t => E.capComponentBallChart (a, t)) a hloop.symm
          E.pairwise_disjoint_capComponentBallChart_image) boundaryAttachment)
      (F : ClosedOrientedManifold.OrientedDiffeomorph
        S.toConnectedClosedOrientedManifold.toClosedOrientedManifold
        (connectedSum (E.capped.component (E.cutCapVertex a false))
          sphereTwoTimesCircleLift).toClosedOrientedManifold)
      (K : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (connectedSum (E.capped.component (E.cutCapVertex a false))
          sphereTwoTimesCircleLift).Carrier),
      ∀ (y : E.tubes.core) (x : ThreeManifold.SelfAttachment.coreInterior
          (E.capComponentBallChart (a, false)).toBallChart
          (ThreeManifold.loopSecondChart E.capped.component E.cutCapVertex
            (fun a t => E.capComponentBallChart (a, t)) a hloop.symm).toBallChart),
        (x : (E.capped.component (E.cutCapVertex a false)).Carrier).val =
            E.capping.coreInclusion y →
          K y.val = F.val (ThreeManifold.SelfAttachment.coreToBand (E.capComponentBallChart (a,
              false)).toBallChart
            (ThreeManifold.loopSecondChart E.capped.component E.cutCapVertex
              (fun a t => E.capComponentBallChart (a, t)) a hloop.symm).toBallChart
            (ThreeManifold.disjoint_loop_charts E.capped.component E.cutCapVertex
              (fun a t => E.capComponentBallChart (a, t)) a hloop.symm
              E.pairwise_disjoint_capComponentBallChart_image)
            boundaryAttachment.val.toHomeomorph
            (ThreeManifold.SelfAttachment.coreInteriorToCore (E.capComponentBallChart (a, false)).toBallChart
              (ThreeManifold.loopSecondChart E.capped.component E.cutCapVertex
                (fun a t => E.capComponentBallChart (a, t)) a hloop.symm).toBallChart x)) := by
  classical
  let N := E.capped.component
  let ep := E.cutCapVertex
  let ch := fun a t => E.capComponentBallChart (a, t)
  let hd := E.pairwise_disjoint_capComponentBallChart_image
  let C := fun K =>
    (ThreeManifold.exists_smoothBoundaryAtlas_puncturedFactor N ep ch hd K).choose
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
    (ThreeManifold.PairedBallGluing.PuncturedFactor N ep ch v) := fun v => (C v).toChartedSpace
  obtain ⟨S, F, b, hb, hd', H, hfirst, hu, -, J, hJ⟩ :=
    ThreeManifold.exists_quotient_homeomorph_loop N ep ch a hloop.symm hd
      (fun _ => boundaryAttachment) rfl
  let N' := ThreeManifold.loopFactor N ep a
  let ep' := fun e t => (ThreeManifold.loopFlag N ep ch a b e t).fst
  let ch' := fun e t => (ThreeManifold.loopFlag N ep ch a b e t).snd
  let C' := fun v =>
    (ThreeManifold.exists_smoothBoundaryAtlas_puncturedFactor N' ep' ch' hd' v).choose
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
    (ThreeManifold.PairedBallGluing.PuncturedFactor N' ep' ch' v) := fun v => (C' v).toChartedSpace
  have : IsEmpty {e : E.tubes.Index // e ≠ a} :=
    ⟨fun e => e.property (Subsingleton.elim _ _)⟩
  obtain ⟨Qcharts', _hm', hc', hs', D', hD'⟩ :=
    ThreeManifold.exists_smooth_quotient_atlas_of_isEmpty N' ep' ch' hd'
      (fun _ => boundaryAttachment) C'
  let _ := Qcharts'
  obtain ⟨A, -, hcH, hsH, G, hG⟩ :=
    ThreeManifold.exists_loop_smooth_atlas_of_factor_representatives N ep ch a hloop.symm
      hd S F b hb C C' H hfirst hu
  let _ := A
  have hGc : (fun q => G q) = H := funext hG
  have hcoreH : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞
      (H ∘ ThreeManifold.seamCoreInclusion N ep ch hd a boundaryAttachment) := by
    have hh := DifferentialGeometry.isLocalDiffeomorph_comp G.isLocalDiffeomorph hcH
    simpa only [hGc] using hh
  have hseamH : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞
      (H ∘ ThreeManifold.seamChart N ep ch hd a boundaryAttachment) := by
    have hh := DifferentialGeometry.isLocalDiffeomorph_comp G.isLocalDiffeomorph hsH
    simpa only [hGc] using hh
  have hrad := ThreeManifold.loop_homeomorph_radialPoint N ep ch a hloop.symm hd
    S F b hb H hfirst hu hd'
  obtain ⟨Qcharts, -, hc, hs, D, hD⟩ :=
    ThreeManifold.exists_smooth_quotient_step_atlas N ep ch hd (fun _ => boundaryAttachment) a
      N' ep' ch' hd' H J hJ (𝓡 3) hcoreH hseamH hrad hc' hs'
  let _ := Qcharts
  obtain ⟨U, hU⟩ := SphericalCutCapTransition.exists_pairedBallQuotient_diffeomorph_core E C Qcharts hc
    (fun e z => hs e ⟨(z, 0), Set.mem_univ _, by
      norm_num [ThreeManifold.SelfAttachment.directSeamDomain]⟩)
  obtain ⟨w₀, hall, K, hK⟩ := ThreeManifold.sigma_fiber_formula N' ((U.symm.trans D).trans D')
  obtain rfl := hall none
  refine ⟨S, F, K, fun y x hxy => ?_⟩
  let xc : (N (ep a false)).Carrier := x
  have hcoreA : ConnectedComponents.mk (E.capping.coreInclusion y) = ep a false := by
    rw [← hxy]
    exact xc.property
  have hxc : xc = ⟨E.capping.coreInclusion y, hcoreA⟩ := Subtype.ext hxy
  have hpf : (⟨ep a false, xc⟩ : Σ v, (N v).Carrier) ∉
      ⋃ p, ThreeManifold.PairedBallGluing.flagMap N ep ch p '' ball (0 : E3) 1 := by
    intro h
    obtain ⟨p, z, hz, hzx⟩ := mem_iUnion.mp h
    refine ThreeManifold.flagMap_ne_core E y hcoreA p (_root_.Metric.closedBall_subset_closedBall (by norm_num)
      (ball_subset_closedBall hz)) ?_
    rw [hzx, hxc]
  let xp : ThreeManifold.PairedBallGluing.PuncturedFactor N ep ch (ep a false) := ⟨xc, hpf⟩
  have hac : (⟨ep a false, xp⟩ : Σ v, ThreeManifold.PairedBallGluing.PuncturedFactor N ep ch v) ∈
      ThreeManifold.Surgery.FiniteCap.allCore N ep ch hd := by
    intro h
    obtain ⟨e, h⟩ := mem_iUnion.mp h
    obtain ⟨t, h⟩ := mem_iUnion.mp h
    obtain ⟨z, hz⟩ := h
    have hflag : ThreeManifold.PairedBallGluing.flagMap N ep ch (e, t) z.val = ⟨ep a false, xc⟩ := by
      have h1 := congrArg (fun q : Σ v, ThreeManifold.PairedBallGluing.PuncturedFactor N ep ch v =>
        (⟨q.1, q.2.val⟩ : Σ v, (N v).Carrier)) hz
      exact h1
    refine ThreeManifold.flagMap_ne_core E y hcoreA (e, t) (?_ : z.val ∈ closedBall (0 : E3) 2) ?_
    · rw [mem_closedBall, dist_zero_right, norm_eq_of_mem_sphere z]
      norm_num
    · rw [hflag, hxc]
  let pc : ThreeManifold.Surgery.FiniteCap.allCore N ep ch hd := ⟨⟨ep a false, xp⟩, hac⟩
  have hU1 := hU pc y hxy
  have hUs : U.symm y.val =
      ThreeManifold.Surgery.FiniteCap.allCoreInclusion N ep ch hd (fun _ => boundaryAttachment) pc := by
    rw [← hU1, Diffeomorph.symm_apply_apply]
  have hDq : D (U.symm y.val) = Quot.mk _ (H (Quot.mk _ ⟨ep a false, xp⟩)) := by
    rw [hUs, hD]
    exact hJ _
  obtain ⟨y', hy'1, hy'2⟩ := hfirst xp
  rcases hH : H (Quot.mk _ ⟨ep a false, xp⟩) with ⟨w, z⟩
  cases w with
  | some v =>
    exfalso
    have hx : (⟨v.val, z.val⟩ : Σ v, (N v).Carrier) ∉
        ⋃ p, ThreeManifold.PairedBallGluing.flagMap N ep ch p '' ball (0 : E3) 1 := fun h =>
      z.property ((Set.ext_iff.mp (ThreeManifold.loopFlag_holes_some N ep ch a b hloop.symm v
        (ball (0 : E3) 1)) z.val).mpr h)
    have hsplit : ThreeManifold.loopPuncturedFactorHomeomorphSplit N ep ch a b hloop.symm
        ⟨some v, z⟩ = Sum.inr ⟨v, ⟨z.val, hx⟩⟩ := rfl
    rw [hH, hsplit] at hy'1
    exact Sum.inr_ne_inl hy'1
  | none =>
    have hz' : z.val ∉ ⋃ p, (b p).chart '' ball (0 : E3) 1 := fun h =>
      z.property ((Set.ext_iff.mp (ThreeManifold.loopFlag_holes_none N ep ch a b
        (ball (0 : E3) 1)) z.val).mpr h)
    have hsplit : ThreeManifold.loopPuncturedFactorHomeomorphSplit N ep ch a b hloop.symm
        ⟨none, z⟩ = Sum.inl ⟨z.val, hz'⟩ := rfl
    rw [hH, hsplit] at hy'1
    have hzv : z.val = y'.val := congrArg Subtype.val (Sum.inl_injective hy'1)
    have h2 : D' (D (U.symm y.val)) = ⟨none, z.val⟩ := by
      rw [hDq, hH, hD']
      exact ThreeManifold.quotientHomeomorphOfIsEmpty_mk N' ep' ch' hd'
        (fun _ => boundaryAttachment) none z
    have h3 := (hK y.val).trans h2
    have h4 : K y.val = z.val := eq_of_heq (Sigma.mk.inj h3).2
    exact (h4.trans hzv).trans (hy'2.trans rfl)

end DifferentialGeometry.Topology.SphericalCutCapTransition
