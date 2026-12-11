module

public import DifferentialGeometry.Topology.Quotient.Relation
public import DifferentialGeometry.Topology.ThreeManifold.PairedBallSeam
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.PairedCuttingSphere

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w

abbrev PairedBallQuotientSmooth.PairedBallSeamFibers.E3 := EuclideanSpace ℝ (Fin 3)

variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallQuotientSmooth.PairedBallSeamFibers.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallQuotientSmooth.PairedBallSeamFibers.E3) 2))

theorem radialPoint_sigma_ne_boundaryPoint
    {s e : E} (b c : Bool) (hflags : (s, b) ≠ (e, c))
    (z y : sphere (0 : PairedBallQuotientSmooth.PairedBallSeamFibers.E3) 1) (r : ℝ) (hr : r ∈ Icc 1 2) :
    (⟨endpoint s b, radialPoint N endpoint chart hdisj s b z r hr⟩ :
      Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v) ≠
      ⟨endpoint e c, boundaryPoint N endpoint chart hdisj e c y⟩ := by
  intro heq
  have hflag : PairedBallGluing.flagMap N endpoint chart (s, b) (r • z.val) =
      PairedBallGluing.flagMap N endpoint chart (e, c) y.val :=
    congrArg (fun x : Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v =>
      (⟨x.fst, x.snd.val⟩ : Σ v, (N v).Carrier)) heq
  have hrad : r • z.val ∈ closedBall (0 : PairedBallQuotientSmooth.PairedBallSeamFibers.E3) 2 := by
    rw [mem_closedBall, dist_zero_right, BallChart.norm_radial z (by linarith [hr.1])]
    exact hr.2
  have hy : y.val ∈ closedBall (0 : PairedBallQuotientSmooth.PairedBallSeamFibers.E3) 2 :=
    (_root_.Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2))
      (sphere_subset_closedBall y.property)
  exact disjoint_left.mp (hdisj hflags)
    ⟨r • z.val, hrad, hflag⟩ ⟨y.val, hy, rfl⟩

theorem boundaryPoint_mem_seamCore_of_ne
    {s e : E} (hse : s ≠ e) (b : Bool) (z : sphere (0 : PairedBallQuotientSmooth.PairedBallSeamFibers.E3) 1) :
    (⟨endpoint e b, boundaryPoint N endpoint chart hdisj e b z⟩ :
      Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v) ∈ seamCore N endpoint chart hdisj s := by
  rintro (⟨y, hy⟩ | ⟨y, hy⟩)
  · have hne := radialPoint_sigma_ne_boundaryPoint N endpoint chart hdisj
      false b (fun h => hse (congrArg Prod.fst h)) y z 1 (by norm_num)
    rw [radialPoint_one] at hne
    exact hne hy
  · have hne := radialPoint_sigma_ne_boundaryPoint N endpoint chart hdisj
      true b (fun h => hse (congrArg Prod.fst h)) y z 1 (by norm_num)
    rw [radialPoint_one] at hne
    exact hne hy

theorem quot_mk_eq_iff_of_mem_seamCore
    (s : E) (a : BoundaryAttachment)
    (x y : Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v)
    (hy : y ∈ seamCore N endpoint chart hdisj s) :
    Quot.mk (seamRel N endpoint chart hdisj s a) x = Quot.mk _ y ↔ x = y := by
  have hyb (b : Bool) (z : sphere (0 : PairedBallQuotientSmooth.PairedBallSeamFibers.E3) 1) :
      y ≠ ⟨endpoint s b, boundaryPoint N endpoint chart hdisj s b z⟩ := by
    intro heq
    cases b with
    | false => exact hy (Or.inl ⟨z, heq.symm⟩)
    | true => exact hy (Or.inr ⟨z, heq.symm⟩)
  have hl (z : Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v) :
      ¬ seamRel N endpoint chart hdisj s a y z := by
    rintro ⟨p, h | h⟩
    · exact hyb false p h.1
    · exact hyb true (a.val p) h.2
  have hr (z : Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v) :
      ¬ seamRel N endpoint chart hdisj s a z y := by
    rintro ⟨p, h | h⟩
    · exact hyb true (a.val p) h.2
    · exact hyb false p h.1
  constructor
  · intro h
    exact (eq_of_eqvGen_of_no_relation hl hr (Quot.eqvGen_exact h.symm)).symm
  · rintro rfl
    rfl

theorem quot_mk_eq_boundaryPoint_iff_of_ne
    (s : E) (a : BoundaryAttachment) {e : E} (hse : s ≠ e)
    (b : Bool) (z : sphere (0 : PairedBallQuotientSmooth.PairedBallSeamFibers.E3) 1)
    (x : Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v) :
    Quot.mk (seamRel N endpoint chart hdisj s a) x =
        Quot.mk _ ⟨endpoint e b, boundaryPoint N endpoint chart hdisj e b z⟩ ↔
      x = ⟨endpoint e b, boundaryPoint N endpoint chart hdisj e b z⟩ :=
  quot_mk_eq_iff_of_mem_seamCore N endpoint chart hdisj s a x _
    (boundaryPoint_mem_seamCore_of_ne N endpoint chart hdisj hse b z)

theorem quot_mk_radialPoint_ne_boundaryPoint
    (s : E) (a : BoundaryAttachment) {e : E} (hse : s ≠ e)
    (b c : Bool) (z y : sphere (0 : PairedBallQuotientSmooth.PairedBallSeamFibers.E3) 1) (r : ℝ) (hr : r ∈ Icc 1 2) :
    Quot.mk (seamRel N endpoint chart hdisj s a)
        ⟨endpoint s b, radialPoint N endpoint chart hdisj s b z r hr⟩ ≠
      Quot.mk _ ⟨endpoint e c, boundaryPoint N endpoint chart hdisj e c y⟩ := by
  intro h
  exact radialPoint_sigma_ne_boundaryPoint N endpoint chart hdisj b c
    (fun h => hse (congrArg Prod.fst h)) z y r hr
    ((quot_mk_eq_boundaryPoint_iff_of_ne N endpoint chart hdisj s a hse c y _).mp h)

theorem seamChart_ne_quot_mk_boundaryPoint
    (s : E) (a : BoundaryAttachment) {e : E} (hse : s ≠ e)
    (p : SelfAttachment.directSeamDomain) (b : Bool) (z : sphere (0 : PairedBallQuotientSmooth.PairedBallSeamFibers.E3) 1) :
    seamChart N endpoint chart hdisj s a p ≠
      Quot.mk _ ⟨endpoint e b, boundaryPoint N endpoint chart hdisj e b z⟩ := by
  unfold seamChart
  split_ifs with hp
  · exact quot_mk_radialPoint_ne_boundaryPoint N endpoint chart hdisj s a hse
      false b p.val.1 z (1 + p.val.2) _
  · exact quot_mk_radialPoint_ne_boundaryPoint N endpoint chart hdisj s a hse
      true b (a.val p.val.1) z (1 - p.val.2) _

end DifferentialGeometry.Topology.ThreeManifold

end

set_option autoImplicit false
noncomputable section
open Set Function Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold

universe u v w u' v'
abbrev PairedBallQuotientSmooth.E3 := EuclideanSpace ℝ (Fin 3)
abbrev PairedBallQuotientSmooth.CollarModel := (𝓡 2).prod 𝓘(ℝ, ℝ)
variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (hdisj : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N endpoint chart p '' closedBall (0 : PairedBallQuotientSmooth.E3) 2)
      (PairedBallGluing.flagMap N endpoint chart q '' closedBall (0 : PairedBallQuotientSmooth.E3) 2))
  (a : E → BoundaryAttachment) (s : E)
  {V' : Type v'} (N' : V' → ConnectedClosedOrientedManifold.{u'} 3)
  (endpoint' : {e // e ≠ s} → Bool → V')
  (chart' : (e : {e // e ≠ s}) → (b : Bool) →
    OrientedBallChart (N' (endpoint' e b)).toClosedOrientedManifold)
  (hdisj' : Pairwise fun p q =>
    Disjoint (PairedBallGluing.flagMap N' endpoint' chart' p '' closedBall (0 : PairedBallQuotientSmooth.E3) 2)
      (PairedBallGluing.flagMap N' endpoint' chart' q '' closedBall (0 : PairedBallQuotientSmooth.E3) 2))
  (H : Quot (seamRel N endpoint chart hdisj s (a s)) ≃ₜ
    (Σ v, PairedBallGluing.PuncturedFactor N' endpoint' chart' v))
  (J : Quot (fun x y => ∃ e, seamRel N endpoint chart hdisj e (a e) x y) ≃ₜ
    Quot (fun x y => ∃ e : {e // e ≠ s},
      seamRel N' endpoint' chart' hdisj' e (a e.val) x y))
  (hJ : ∀ x, J (Quot.mk _ x) = Quot.mk _ (H (Quot.mk _ x)))

include hJ in
theorem quotient_step_selected_seam (p : SelfAttachment.directSeamDomain) :
    J (Surgery.FiniteCap.allSeamChart N endpoint chart hdisj a s p) =
      Quot.mk _ (H (seamChart N endpoint chart hdisj s (a s) p)) := by
  by_cases ht : 0 ≤ p.val.2
  · rw [Surgery.FiniteCap.allSeamChart_nonneg N endpoint chart hdisj a s p ht, hJ]
    rw [seamChart, dite_eq_left ht]
  · rw [Surgery.FiniteCap.allSeamChart_neg N endpoint chart hdisj a s p (lt_of_not_ge ht), hJ]
    rw [seamChart, dite_eq_right ht]

include hJ in
theorem quotient_step_surviving_seam
    (hrad : ∀ (e : {e // e ≠ s}) (b : Bool) (z : sphere (0 : PairedBallQuotientSmooth.E3) 1)
      (r : ℝ) (hr : r ∈ Icc 1 2),
      H (Quot.mk _ ⟨endpoint e.val b,
        radialPoint N endpoint chart hdisj e.val b z r hr⟩) =
      ⟨endpoint' e b, radialPoint N' endpoint' chart' hdisj' e b z r hr⟩)
    (e : {e // e ≠ s}) (p : SelfAttachment.directSeamDomain) :
    J (Surgery.FiniteCap.allSeamChart N endpoint chart hdisj a e.val p) =
      Surgery.FiniteCap.allSeamChart N' endpoint' chart' hdisj' (fun e => a e.val) e p := by
  by_cases ht : 0 ≤ p.val.2
  · rw [Surgery.FiniteCap.allSeamChart_nonneg N endpoint chart hdisj a e.val p ht, hJ,
      Surgery.FiniteCap.allSeamChart_nonneg N' endpoint' chart' hdisj' (fun e => a e.val) e p ht]
    exact congrArg (Quot.mk _) (hrad e false p.val.1 (1 + p.val.2) _)
  · rw [Surgery.FiniteCap.allSeamChart_neg N endpoint chart hdisj a e.val p (lt_of_not_ge ht), hJ,
      Surgery.FiniteCap.allSeamChart_neg N' endpoint' chart' hdisj' (fun e => a e.val) e p (lt_of_not_ge ht)]
    exact congrArg (Quot.mk _) (hrad e true ((a e.val).val p.val.1) (1 - p.val.2) _)

variable [Finite E]

theorem allCore_subset_seamCore :
    (Surgery.FiniteCap.allCore N endpoint chart hdisj : Set (Σ v, PairedBallGluing.PuncturedFactor N endpoint chart v)) ⊆
      seamCore N endpoint chart hdisj s := by
  intro x hx hx'
  rcases hx' with hx' | hx'
  · exact hx (mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨false, hx'⟩⟩)
  · exact hx (mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨true, hx'⟩⟩)

omit [Finite E] in
theorem quotient_step_boundary_point
    (hrad : ∀ (e : {e // e ≠ s}) (b : Bool) (z : sphere (0 : PairedBallQuotientSmooth.E3) 1)
      (r : ℝ) (hr : r ∈ Icc 1 2),
      H (Quot.mk _ ⟨endpoint e.val b,
        radialPoint N endpoint chart hdisj e.val b z r hr⟩) =
      ⟨endpoint' e b, radialPoint N' endpoint' chart' hdisj' e b z r hr⟩)
    (e : {e // e ≠ s}) (b : Bool) (z : sphere (0 : PairedBallQuotientSmooth.E3) 1) :
    H (Quot.mk _ ⟨endpoint e.val b, boundaryPoint N endpoint chart hdisj e.val b z⟩) =
      ⟨endpoint' e b, boundaryPoint N' endpoint' chart' hdisj' e b z⟩ := by
  simpa only [radialPoint_one] using hrad e b z 1 (by norm_num)

theorem quotient_step_core_mem
    (hboundary : ∀ (e : {e // e ≠ s}) (b : Bool) (z : sphere (0 : PairedBallQuotientSmooth.E3) 1),
      H (Quot.mk _ ⟨endpoint e.val b, boundaryPoint N endpoint chart hdisj e.val b z⟩) =
        ⟨endpoint' e b, boundaryPoint N' endpoint' chart' hdisj' e b z⟩)
    (x : Surgery.FiniteCap.allCore N endpoint chart hdisj) :
    H (Quot.mk _ x.val) ∈ Surgery.FiniteCap.allCore N' endpoint' chart' hdisj' := by
  intro hx
  obtain ⟨e, hx⟩ := mem_iUnion.mp hx
  obtain ⟨b, z, hz⟩ := mem_iUnion.mp hx
  have heq : Quot.mk (seamRel N endpoint chart hdisj s (a s)) x.val =
      Quot.mk _ ⟨endpoint e.val b, boundaryPoint N endpoint chart hdisj e.val b z⟩ :=
    H.injective (hz.symm.trans (hboundary e b z).symm)
  have hxval := (quot_mk_eq_boundaryPoint_iff_of_ne N endpoint chart hdisj s (a s)
    (Ne.symm e.property) b z x.val).mp heq
  exact x.property (mem_iUnion.mpr ⟨e.val, mem_iUnion.mpr ⟨b, z, hxval.symm⟩⟩)

theorem quotient_step_seam_mem
    (hboundary : ∀ (e : {e // e ≠ s}) (b : Bool) (z : sphere (0 : PairedBallQuotientSmooth.E3) 1),
      H (Quot.mk _ ⟨endpoint e.val b, boundaryPoint N endpoint chart hdisj e.val b z⟩) =
        ⟨endpoint' e b, boundaryPoint N' endpoint' chart' hdisj' e b z⟩)
    (p : SelfAttachment.directSeamDomain) :
    H (seamChart N endpoint chart hdisj s (a s) p) ∈
      Surgery.FiniteCap.allCore N' endpoint' chart' hdisj' := by
  intro hx
  obtain ⟨e, hx⟩ := mem_iUnion.mp hx
  obtain ⟨b, z, hz⟩ := mem_iUnion.mp hx
  exact seamChart_ne_quot_mk_boundaryPoint N endpoint chart hdisj s (a s)
    (Ne.symm e.property) p b z (H.injective (hz.symm.trans (hboundary e b z).symm))

variable {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] (I : ModelWithCorners ℝ F K)
  [∀ v, ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N endpoint chart v)]
  [∀ v, ChartedSpace (EuclideanHalfSpace 3) (PairedBallGluing.PuncturedFactor N' endpoint' chart' v)]
  [ChartedSpace K
    (Quot (fun x y => ∃ e : {e // e ≠ s},
      seamRel N' endpoint' chart' hdisj' e (a e.val) x y))]
  [IsManifold I ∞
    (Quot (fun x y => ∃ e : {e // e ≠ s},
      seamRel N' endpoint' chart' hdisj' e (a e.val) x y))]

include hJ in
theorem exists_smooth_quotient_step_atlas
    (hhcore : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞
      (H ∘ seamCoreInclusion N endpoint chart hdisj s (a s)))
    (hhseam : IsLocalDiffeomorph PairedBallQuotientSmooth.CollarModel (𝓡∂ 3) ∞
      (H ∘ seamChart N endpoint chart hdisj s (a s)))
    (hrad : ∀ (e : {e // e ≠ s}) (b : Bool) (z : sphere (0 : PairedBallQuotientSmooth.E3) 1)
      (r : ℝ) (hr : r ∈ Icc 1 2),
      H (Quot.mk _ ⟨endpoint e.val b,
        radialPoint N endpoint chart hdisj e.val b z r hr⟩) =
      ⟨endpoint' e b, radialPoint N' endpoint' chart' hdisj' e b z r hr⟩)
    (htargetcore : IsLocalDiffeomorph (𝓡∂ 3) I ∞
      (Surgery.FiniteCap.allCoreInclusion N' endpoint' chart' hdisj' (fun e => a e.val)))
    (htargetseam : ∀ e, IsLocalDiffeomorph PairedBallQuotientSmooth.CollarModel I ∞
      (Surgery.FiniteCap.allSeamChart N' endpoint' chart' hdisj' (fun e => a e.val) e)) :
    ∃ C : ChartedSpace K
      (Quot (fun x y => ∃ e, seamRel N endpoint chart hdisj e (a e) x y)),
      let _ := C
      IsManifold I ∞
        (Quot (fun x y => ∃ e, seamRel N endpoint chart hdisj e (a e) x y)) ∧
      IsLocalDiffeomorph (𝓡∂ 3) I ∞ (Surgery.FiniteCap.allCoreInclusion N endpoint chart hdisj a) ∧
      (∀ e, IsLocalDiffeomorph PairedBallQuotientSmooth.CollarModel I ∞ (Surgery.FiniteCap.allSeamChart N endpoint chart hdisj a e)) ∧
      ∃ D : Diffeomorph I I
        (Quot (fun x y => ∃ e, seamRel N endpoint chart hdisj e (a e) x y))
        (Quot (fun x y => ∃ e : {e // e ≠ s},
          seamRel N' endpoint' chart' hdisj' e (a e.val) x y)) ∞,
        ∀ q, D q = J q := by
  have hboundary := quotient_step_boundary_point N endpoint chart hdisj a s
    N' endpoint' chart' hdisj' H hrad
  have hcoremem := quotient_step_core_mem N endpoint chart hdisj a s
    N' endpoint' chart' hdisj' H hboundary
  have hseammem := quotient_step_seam_mem N endpoint chart hdisj a s
    N' endpoint' chart' hdisj' H hboundary
  have hcore : IsLocalDiffeomorph (𝓡∂ 3) I ∞
      (J ∘ Surgery.FiniteCap.allCoreInclusion N endpoint chart hdisj a) := by
    let i : Surgery.FiniteCap.allCore N endpoint chart hdisj → seamCore N endpoint chart hdisj s :=
      fun x => ⟨x.val, allCore_subset_seamCore N endpoint chart hdisj s x.property⟩
    have hi : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ i := fun x =>
      DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict
        (fun y => allCore_subset_seamCore N endpoint chart hdisj s y.property)
        (DifferentialGeometry.isLocalDiffeomorph_subtype_val
          (I := 𝓡∂ 3) (Surgery.FiniteCap.allCore N endpoint chart hdisj) x)
    have hcomp : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞
        (fun x : Surgery.FiniteCap.allCore N endpoint chart hdisj => H (Quot.mk _ x.val)) :=
      DifferentialGeometry.isLocalDiffeomorph_comp (f := i)
        (g := H ∘ seamCoreInclusion N endpoint chart hdisj s (a s)) hhcore hi
    let g : Surgery.FiniteCap.allCore N endpoint chart hdisj → Surgery.FiniteCap.allCore N' endpoint' chart' hdisj' :=
      fun x => ⟨H (Quot.mk _ x.val), hcoremem x⟩
    have hg : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ g := fun x =>
      DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict hcoremem (hcomp x)
    have h := DifferentialGeometry.isLocalDiffeomorph_comp htargetcore hg
    have heq : Surgery.FiniteCap.allCoreInclusion N' endpoint' chart' hdisj' (fun e => a e.val) ∘ g =
        J ∘ Surgery.FiniteCap.allCoreInclusion N endpoint chart hdisj a := by
      funext x
      exact (hJ x.val).symm
    rwa [heq] at h
  have hseam : ∀ e, IsLocalDiffeomorph PairedBallQuotientSmooth.CollarModel I ∞
      (J ∘ Surgery.FiniteCap.allSeamChart N endpoint chart hdisj a e) := by
    intro e
    by_cases he : e = s
    · subst e
      let g : SelfAttachment.directSeamDomain → Surgery.FiniteCap.allCore N' endpoint' chart' hdisj' :=
        fun p => ⟨H (seamChart N endpoint chart hdisj s (a s) p), hseammem p⟩
      have hg : IsLocalDiffeomorph PairedBallQuotientSmooth.CollarModel (𝓡∂ 3) ∞ g := fun p =>
        DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict hseammem (hhseam p)
      have h := DifferentialGeometry.isLocalDiffeomorph_comp htargetcore hg
      have heq : Surgery.FiniteCap.allCoreInclusion N' endpoint' chart' hdisj' (fun e => a e.val) ∘ g =
          J ∘ Surgery.FiniteCap.allSeamChart N endpoint chart hdisj a s := by
        funext p
        exact (quotient_step_selected_seam N endpoint chart hdisj a s
          N' endpoint' chart' hdisj' H J hJ p).symm
      rwa [heq] at h
    · have heq : J ∘ Surgery.FiniteCap.allSeamChart N endpoint chart hdisj a e =
          Surgery.FiniteCap.allSeamChart N' endpoint' chart' hdisj' (fun e => a e.val) ⟨e, he⟩ := by
        funext p
        exact quotient_step_surviving_seam N endpoint chart hdisj a s
          N' endpoint' chart' hdisj' H J hJ hrad ⟨e, he⟩ p
      rw [heq]
      exact htargetseam ⟨e, he⟩
  let C := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
    (H := K) J
  let _ := C
  let _ := DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback
    (I := I) (n := ∞) J
  refine ⟨C, inferInstance, ?_, ?_,
    DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph (I := I) (n := ∞) J,
    fun _ => rfl⟩
  · exact isLocalDiffeomorph_pullback_of_comp J _ hcore
  · intro e
    exact isLocalDiffeomorph_pullback_of_comp J _ (hseam e)

end DifferentialGeometry.Topology.ThreeManifold
