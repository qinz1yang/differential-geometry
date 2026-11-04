module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import DifferentialGeometry.Topology.Manifold.ClosedBall
public import DifferentialGeometry.Topology.Manifold.ClosedBall.Extension
public import DifferentialGeometry.Topology.Manifold.HalfCollarExtension
public import DifferentialGeometry.Topology.Manifold.InjectiveLocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas
public import DifferentialGeometry.Topology.Manifold.OpenTarget
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

section InjectiveMFDeriv

variable {m : ℕ}

private local instance closedCellChartsInj (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  Handle.closedCellChartedSpaceSucc m

private local instance closedCellSmoothInj (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
  Handle.closedCellIsManifold m

private local instance sphereDimInj (m : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨by simp⟩

private local instance halfChartsInj :
    ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (1 / 2)) :=
  halfClosedIntervalChartedSpace (by norm_num : (0 : ℝ) < 1 / 2)

private local instance halfSmoothInj :
    IsManifold (𝓡∂ 1) ∞ (Ico (0 : ℝ) (1 / 2)) :=
  halfClosedInterval_isManifold (by norm_num : (0 : ℝ) < 1 / 2)

private def cellInsertion (x : EuclideanSpace ℝ (Fin (m + 1))) : ClosedCell (m + 1) :=
  if hx : ‖x‖ ≤ 1 then ⟨x, hx⟩ else ⟨0, by simp⟩

private theorem cellInsertion_val {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : ‖x‖ < 1) :
    (cellInsertion x).val = x := by
  rw [cellInsertion, dite_eq_left hx.le]

private theorem cellInsertion_eventually {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : ‖x‖ < 1) :
    (Subtype.val : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) ∘ cellInsertion =ᶠ[𝓝 x] id := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
  exact cellInsertion_val hy

private theorem cellInsertion_contMDiffAt {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : ‖x‖ < 1) :
    ContMDiffAt (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ cellInsertion x := by
  have hi := cellInsertion_eventually hx
  apply (ContMDiffAt.iff_comp_isImmersionAt
    ((isSmoothEmbedding_closedCell_inclusion m).isImmersion.isImmersionAt
      (cellInsertion x))).mpr
  refine ⟨?_, hi.contMDiffAt_iff.mpr contMDiffAt_id⟩
  exact _root_.Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (continuousAt_id.congr hi.symm)

private theorem cellInsertion_injective_mfderiv {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : ‖x‖ < 1) :
    Injective (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) cellInsertion x) := by
  have hc := mfderiv_comp x
    ((isSmoothEmbedding_closedCell_inclusion m).contMDiff.mdifferentiableAt (by simp))
    ((cellInsertion_contMDiffAt hx).mdifferentiableAt (by simp))
  rw [(cellInsertion_eventually hx).mfderiv_eq, mfderiv_id] at hc
  intro v w hvw
  have h := congrArg (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1))
    (Subtype.val : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) (cellInsertion x)) hvw
  have heq (u : TangentSpace (𝓡 (m + 1)) x) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) => L u) hc
  exact (heq v).trans (h.trans (heq w).symm)

private def radialHalf (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × Ico (0 : ℝ) (1 / 2)) :
    ClosedCell (m + 1) :=
  ⟨(1 - p.2.val) • p.1.val, norm_radial_le p.1 p.2.property.1 (by linarith [p.2.property.2])⟩

private theorem contMDiff_radialHalf : ContMDiff ((𝓡 m).prod (𝓡∂ 1)) (𝓡∂ (m + 1)) ∞ (radialHalf (m := m)) := by
  have hi : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Ico (0 : ℝ) (1 / 2) → ℝ) :=
    (isSmoothEmbedding_halfClosedInterval_inclusion (by norm_num : (0 : ℝ) < 1 / 2)).contMDiff
  have hrad : ContMDiff ((𝓡 m).prod (𝓡∂ 1)) (𝓡 (m + 1)) ∞
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × Ico (0 : ℝ) (1 / 2) =>
        (1 - p.2.val) • p.1.val) :=
    (contMDiff_const.sub (hi.comp contMDiff_snd)).smul
      (contMDiff_coe_sphere.comp contMDiff_fst)
  apply (ContMDiff.iff_comp_isImmersion (isSmoothEmbedding_closedCell_inclusion m).isImmersion).mpr
  exact ⟨hrad.continuous.subtype_mk _, hrad⟩

private def reverseLine : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ where
  toFun t := 1 - t
  invFun t := 1 - t
  left_inv t := by dsimp; ring
  right_inv t := by dsimp; ring
  contMDiff_toFun := contMDiff_const.sub contMDiff_id
  contMDiff_invFun := contMDiff_const.sub contMDiff_id

private theorem mfderiv_radialHalf_bijective
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × Ico (0 : ℝ) (1 / 2)) :
    Bijective (mfderiv ((𝓡 m).prod (𝓡∂ 1)) (𝓡∂ (m + 1)) (radialHalf (m := m)) p) := by
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × Ico (0 : ℝ) (1 / 2) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ := Prod.map id Subtype.val
  have hs : IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Ico (0 : ℝ) (1 / 2) → ℝ) :=
    isSmoothEmbedding_halfClosedInterval_inclusion (by norm_num : (0 : ℝ) < 1 / 2)
  have he : ContMDiff ((𝓡 m).prod (𝓡∂ 1)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) ∞ e :=
    contMDiff_id.prodMap hs.contMDiff
  have hBe : Bijective (mfderiv ((𝓡 m).prod (𝓡∂ 1)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) e p) := by
    have hBs : Bijective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Ico (0 : ℝ) (1 / 2) → ℝ) p.2) :=
      bijective_mfderiv_of_isImmersionAt (𝓡∂ 1) 𝓘(ℝ, ℝ) Subtype.val p.2
        (hs.isImmersion.isImmersionAt p.2) (by simp)
    rw [mfderiv_prodMap mdifferentiableAt_id (hs.contMDiff.mdifferentiable (by simp) _), mfderiv_id]
    exact Function.bijective_id.prodMap hBs
  let R : Diffeomorph ((𝓡 m).prod 𝓘(ℝ, ℝ)) ((𝓡 m).prod 𝓘(ℝ, ℝ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ) ∞ :=
    (Diffeomorph.refl (𝓡 m) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) ∞).prodCongr
      reverseLine
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun q => (R q).2 • ((R q).1 : EuclideanSpace ℝ (Fin (m + 1)))
  have hpos : 0 < (R (e p)).2 := by
    change 0 < 1 - p.2.val
    linarith [p.2.property.2]
  have hg : IsLocalDiffeomorphAt ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 (m + 1)) ∞ g (e p) :=
    (R.isLocalDiffeomorph (e p)).comp (𝓡 (m + 1)) (EuclideanSpace ℝ (Fin (m + 1)))
      (isLocalDiffeomorphAt_sphere_smul (R (e p)) hpos)
  have hBg : Bijective (mfderiv ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 (m + 1)) g (e p)) :=
    (hg.mfderivToContinuousLinearEquiv (by simp)).bijective
  have hcomp : mfderiv ((𝓡 m).prod (𝓡∂ 1)) (𝓡 (m + 1))
      ((Subtype.val : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) ∘ radialHalf) p =
      (mfderiv ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 (m + 1)) g (e p)).comp
        (mfderiv ((𝓡 m).prod (𝓡∂ 1)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) e p) :=
    mfderiv_comp p (hg.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))
  have hB : Bijective (mfderiv ((𝓡 m).prod (𝓡∂ 1)) (𝓡 (m + 1))
      ((Subtype.val : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) ∘ radialHalf) p) := by
    rw [hcomp]
    exact hBg.comp hBe
  have hchain := mfderiv_comp p
    ((isSmoothEmbedding_closedCell_inclusion m).contMDiff.mdifferentiableAt (by simp))
    (contMDiff_radialHalf.mdifferentiableAt (by simp))
  rw [hchain] at hB
  change Bijective
    ((mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1))
      (Subtype.val : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) ((radialHalf (m := m)) p)) ∘
      (mfderiv ((𝓡 m).prod (𝓡∂ 1)) (𝓡∂ (m + 1)) (radialHalf (m := m)) p)) at hB
  exact Bijective.of_comp_left hB
    (((isSmoothEmbedding_closedCell_inclusion m).isImmersion.isImmersionAt _).mfderiv_injective
      (by simp))

section Boundaryless

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]
  [IsManifold (𝓡 (m + 1)) ∞ N] [T2Space N]

omit [T2Space N] in
private theorem exists_partialDiffeomorph_of_closedCell_of_bijective_mfderiv (f : ClosedCell (m + 1) → N)
    (hf : ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f) (hinj : Injective f)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) f x)) :
    ∃ φ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) (EuclideanSpace ℝ (Fin (m + 1))) N ∞,
      φ.source = Metric.ball 0 1 ∧ ∀ (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : ‖x‖ < 1),
        φ x = f ⟨x, hx.le⟩ := by
  let g : EuclideanSpace ℝ (Fin (m + 1)) → N := f ∘ cellInsertion
  have hs : ContMDiffOn (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ g (Metric.ball 0 1) := by
    intro x hx
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    exact (hf.contMDiffAt.comp x (cellInsertion_contMDiffAt hx')).contMDiffWithinAt
  have hlocal : IsLocalDiffeomorphOn (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ g (Metric.ball 0 1) := by
    intro x
    have hx : ‖x.val‖ < 1 := mem_ball_zero_iff.mp x.property
    have hder : Injective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) g x.val) := by
      rw [show g = f ∘ cellInsertion from rfl,
        mfderiv_comp x.val (hf.mdifferentiableAt (by simp))
          ((cellInsertion_contMDiffAt hx).mdifferentiableAt (by simp))]
      exact (hbij _).1.comp (cellInsertion_injective_mfderiv hx)
    let D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) g x.val
    have hD : Injective D := hder
    let A : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      (D.toLinearMap.linearEquivOfInjective hD rfl).toContinuousLinearEquiv
    exact isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv g hs Metric.isOpen_ball
      x.val x.property A
      ((hs.contMDiffAt (Metric.isOpen_ball.mem_nhds x.property)).mdifferentiableAt
        (by simp)).hasMFDerivAt
  have hinjOn : InjOn g (Metric.ball 0 1) := by
    intro x hx y hy h
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hy' : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    have h' := congrArg Subtype.val (hinj h)
    simpa only [cellInsertion_val hx', cellInsertion_val hy'] using h'
  have hne : Nonempty (EuclideanSpace ℝ (Fin (m + 1))) := ⟨0⟩
  obtain ⟨φ, hsource, -, hφ⟩ :=
    exists_partialDiffeomorph_of_injOn Metric.isOpen_ball hlocal hinjOn
  refine ⟨φ, hsource, fun x hx => ?_⟩
  rw [hφ]
  change f (cellInsertion x) = f ⟨x, hx.le⟩
  congr 1
  exact Subtype.ext (cellInsertion_val hx)

private theorem exists_collar_of_closedCell_of_bijective_mfderiv (f : ClosedCell (m + 1) → N)
    (hf : ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f) (hinj : Injective f)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) f x)) :
    ∃ d : SmoothTwoSidedCollar (𝓡 m) (𝓡 (m + 1))
        (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =>
          f ⟨z.val, (norm_eq_of_mem_sphere z).le⟩),
      ∃ _hwidth : d.radius ≤ 1 / 2,
      ∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × symmetricOpenInterval d.radius)
        (hp : 0 ≤ p.2.val),
        d.toFun p = f ⟨(1 - p.2.val) • p.1.val, by
          apply norm_radial_le p.1 hp
          linarith [p.2.property.2]⟩ := by
  let c := f ∘ radialHalf
  have hc : ContMDiff ((𝓡 m).prod (𝓡∂ 1)) (𝓡 (m + 1)) ∞ c := hf.comp contMDiff_radialHalf
  have hinj0 : Injective (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =>
      c (z, (⟨0, by constructor <;> norm_num⟩ : Ico (0 : ℝ) (1 / 2)))) := by
    intro z w h
    have h' := congrArg Subtype.val (hinj h)
    apply Subtype.ext
    simpa only [radialHalf, sub_zero, one_smul] using h'
  have hderiv : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      Bijective (mfderiv ((𝓡 m).prod (𝓡∂ 1)) (𝓡 (m + 1)) c
        (z, (⟨0, by constructor <;> norm_num⟩ : Ico (0 : ℝ) (1 / 2)))) := by
    intro z
    rw [show c = f ∘ radialHalf from rfl, mfderiv_comp _ (hf.mdifferentiableAt (by simp))
      (contMDiff_radialHalf.mdifferentiableAt (by simp))]
    exact (hbij _).comp (mfderiv_radialHalf_bijective _)
  have hzero : (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =>
      c (z, (⟨0, by constructor <;> norm_num⟩ : Ico (0 : ℝ) (1 / 2)))) =
      fun z => f ⟨z.val, (norm_eq_of_mem_sphere z).le⟩ := by
    funext z
    change f ⟨(1 - 0) • z.val, _⟩ = _
    congr 1
    exact Subtype.ext (by simp)
  obtain ⟨d, hwidth, hd⟩ := exists_smoothTwoSidedCollar_of_halfClosedInterval
    (J := 𝓡 m) (I := 𝓡 (m + 1)) (by norm_num : (0 : ℝ) < 1 / 2) c hc hinj0 hderiv
  let d' : SmoothTwoSidedCollar (𝓡 m) (𝓡 (m + 1))
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =>
        f ⟨z.val, (norm_eq_of_mem_sphere z).le⟩) :=
    { radius := d.radius
      radius_pos := d.radius_pos
      neighborhood := d.neighborhood
      toDiffeomorph := d.toDiffeomorph
      zero_eq := fun z => (d.zero_eq z).trans (congrFun hzero z) }
  exact ⟨d', hwidth, hd⟩

private theorem exists_ballChart_of_closedCell_of_bijective_mfderiv (f : ClosedCell (m + 1) → N)
    (hf : ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ f) (hinj : Injective f)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) f x)) :
    ∃ φ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) (EuclideanSpace ℝ (Fin (m + 1))) N ∞,
      Metric.closedBall 0 1 ⊆ φ.source ∧ ∀ x : ClosedCell (m + 1), φ x.val = f x := by
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨φ₀, h₀source, h₀eq⟩ := exists_partialDiffeomorph_of_closedCell_of_bijective_mfderiv f hf hinj hbij
  obtain ⟨d, _hw, hd⟩ := exists_collar_of_closedCell_of_bijective_mfderiv f hf hinj hbij
  let φ₁ := d.radialPartialDiffeomorph v
  have h₁eq (x : ClosedCell (m + 1)) (hx : x.val ∈ φ₁.source) : φ₁ x.val = f x := by
    obtain ⟨hne, ht⟩ := (d.mem_radialPartialDiffeomorph_source_iff v x.val).mp hx
    let z := sphereDirection v x.val
    have heq := d.radialPartialDiffeomorph_apply v z ‖x.val‖ (norm_pos_iff.mpr hne) ht
    rw [norm_smul_sphereDirection v hne] at heq
    change φ₁ x.val = d.toFun (z, ⟨1 - ‖x.val‖, ht⟩) at heq
    refine heq.trans ((hd (z, ⟨1 - ‖x.val‖, ht⟩) (sub_nonneg.mpr x.property)).trans ?_)
    apply congrArg f
    apply Subtype.ext
    dsimp only
    rw [sub_sub_cancel, norm_smul_sphereDirection v hne]
  let φ : Bool → PartialDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) (EuclideanSpace ℝ (Fin (m + 1))) N ∞ :=
    fun b => if b then φ₁ else φ₀
  have heq (i : Bool) (x : ClosedCell (m + 1)) (hx : x.val ∈ (φ i).source) : φ i x.val = f x := by
    cases i with
    | false =>
      have hnorm : ‖x.val‖ < 1 := mem_ball_zero_iff.mp (h₀source ▸ hx)
      exact h₀eq x.val hnorm
    | true => exact h₁eq x hx
  have hcover : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ⊆ ⋃ i, (φ i).source := by
    intro x hx
    have hnorm := mem_closedBall_zero_iff.mp hx
    by_cases hlt : ‖x‖ < 1
    · exact mem_iUnion.mpr ⟨false, h₀source ▸ mem_ball_zero_iff.mpr hlt⟩
    · have hsphere : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
        mem_sphere_zero_iff_norm.mpr (le_antisymm hnorm (le_of_not_gt hlt))
      exact mem_iUnion.mpr ⟨true, d.sphere_subset_radialPartialDiffeomorph_source v hsphere⟩
  have hover (i j : Bool) : EqOn (φ i) (φ j) ((φ i).source ∩ (φ j).source) := by
    intro x hx
    by_cases hij : i = j
    · rw [hij]
    have hlt : ‖x‖ < 1 := by
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact mem_ball_zero_iff.mp (h₀source ▸ hx.1)
      · exact mem_ball_zero_iff.mp (h₀source ▸ hx.2)
      · exact (hij rfl).elim
    exact (heq i ⟨x, hlt.le⟩ hx.1).trans (heq j ⟨x, hlt.le⟩ hx.2).symm
  have himage (i j : Bool) :
      φ i '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ (φ i).source) ∩
        φ j '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ (φ j).source) ⊆
        φ i '' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ (φ i).source ∩
          (φ j).source) := by
    rintro y ⟨⟨x, hx, rfl⟩, ⟨z, hz, hzx⟩⟩
    have hfx : f ⟨x, mem_closedBall_zero_iff.mp hx.1⟩ =
        f ⟨z, mem_closedBall_zero_iff.mp hz.1⟩ :=
      (heq i ⟨x, mem_closedBall_zero_iff.mp hx.1⟩ hx.2).symm.trans
        (hzx.symm.trans (heq j ⟨z, mem_closedBall_zero_iff.mp hz.1⟩ hz.2))
    have hxz : x = z := congrArg Subtype.val (hinj hfx)
    exact ⟨x, ⟨hx, hxz ▸ hz.2⟩, rfl⟩
  obtain ⟨ψ, hs, hψ⟩ := PartialDiffeomorph.exists_gluing_of_isCompact φ
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (fun i => (φ i).open_source) (fun _ => subset_rfl) hcover hover himage
  refine ⟨ψ, hs, ?_⟩
  intro x
  have hx : x.val ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    mem_closedBall_zero_iff.mpr x.property
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
  exact (hψ i ⟨hs hx, hi⟩).trans (heq i x hi)

end Boundaryless

end InjectiveMFDeriv

section GeneralBallChart

variable {m : ℕ}

local instance InteriorChart.closedCellCharts (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  Handle.closedCellChartedSpaceSucc m

private local instance closedCellSmoothGeneral (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) ∞ (ClosedCell (m + 1)) :=
  Handle.closedCellIsManifold m

theorem exists_ballChart_of_closedCell_interior {H M : Type*}
    [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (m + 1))) H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (c : ClosedCell (m + 1) → M)
    (hc : ContMDiff (𝓡∂ (m + 1)) I ∞ c) (hinj : Injective c)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ (m + 1)) I c x))
    (hcI : ∀ x, I.IsInteriorPoint (c x)) :
    ∃ φ : PartialDiffeomorph (𝓡 (m + 1)) I
        (EuclideanSpace ℝ (Fin (m + 1))) M ∞,
      Metric.closedBall 0 1 ⊆ φ.source ∧
        (∀ y ∈ φ.target, I.IsInteriorPoint y) ∧
        ∀ x : ClosedCell (m + 1), φ x.val = c x := by
  let U : TopologicalSpace.Opens M :=
    DifferentialGeometry.Manifold.intrinsicInterior I ∞ (by simp)
  let c' : ClosedCell (m + 1) → U := fun x => ⟨c x, hcI x⟩
  have hc' : ContMDiff (𝓡∂ (m + 1)) I ∞ (fun x => (c' x : M)) := hc
  have hc'U : ContMDiff (𝓡∂ (m + 1)) I ∞ c' :=
    (ContMDiff.subtypeVal_comp_iff U c').mp hc'
  have hbij' : ∀ x, Bijective (mfderiv (𝓡∂ (m + 1)) I c' x) := by
    intro x
    rw [← DifferentialGeometry.Topology.mfderiv_subtypeVal_comp U c' x]
    exact hbij x
  let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  have _ := DifferentialGeometry.Manifold.interiorIsManifold I ∞ (M := U)
  let D := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph I ∞ (M := U)
  have hDb : ∀ y : U, Bijective (mfderiv I (𝓡 (m + 1)) D y) := fun y =>
    (D.mfderivToContinuousLinearEquiv (by simp) y).bijective
  have hA : ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ (D ∘ c') :=
    D.contMDiff.comp hc'U
  have hAb : ∀ x, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) (D ∘ c') x) := by
    intro x
    rw [mfderiv_comp x (D.contMDiff.mdifferentiableAt (by simp))
      (hc'U.mdifferentiableAt (by simp))]
    exact (hDb (c' x)).comp (hbij' x)
  have hAi : Injective (D ∘ c') := fun x y h =>
    hinj (congrArg Subtype.val (D.injective h))
  obtain ⟨φ, hsrc, hφ⟩ :=
    exists_ballChart_of_closedCell_of_bijective_mfderiv (m := m) (D ∘ c') hA hAi hAb
  have hne : Nonempty U := ⟨c' ⟨0, by simp⟩⟩
  let Φ := (φ.trans D.symm.toPartialDiffeomorph).trans
    (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph I U hne)
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨hsrc hx, trivial⟩, trivial⟩
  · intro y hy
    have hy' : y ∈
        (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph I U hne).target :=
      hy.1
    rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_target] at hy'
    exact hy'
  · intro x
    change ((φ x.val : U) : M) = c x
    rw [hφ x]
    rfl

end GeneralBallChart

end DifferentialGeometry.Topology.Manifold
