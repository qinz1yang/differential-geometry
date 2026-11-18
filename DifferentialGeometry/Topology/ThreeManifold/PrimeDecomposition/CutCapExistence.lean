module

public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import DifferentialGeometry.Topology.Manifold.Interval.Interior
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.BufferedSmoothCutCapTransition
public import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.SphereTube
public import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Irreducible
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import DifferentialGeometry.Topology.ThreeManifold.CapCoverClassification
public import DifferentialGeometry.Topology.Connected.BoundaryCollarComponent
public import DifferentialGeometry.Topology.ThreeManifold.SphericalCappingBridge
public import DifferentialGeometry.Topology.ThreeManifold.NestedBallRecapping
public import DifferentialGeometry.Topology.ThreeManifold.SphereBallAvoidingPoint
public import DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.Pointwise
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Topology Metric Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.ThreeManifold.Surgery
open scoped Manifold ContDiff Pointwise

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "E³" => EuclideanSpace ℝ (Fin 3)

private def stretchBump (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t - 5) - Real.smoothTransition (-4 * t - 5)

private def stretch (t : ℝ) : ℝ := t + stretchBump t

private theorem contDiff_stretchBump : ContDiff ℝ ∞ stretchBump := by
  unfold stretchBump
  fun_prop

private theorem contDiff_stretch : ContDiff ℝ ∞ stretch := by
  unfold stretch
  exact contDiff_id.add contDiff_stretchBump

private theorem monotone_stretchBump : Monotone stretchBump := by
  intro s t hst
  unfold stretchBump
  have h₁ := Real.smoothTransition.monotone (show 4 * s - 5 ≤ 4 * t - 5 by linarith)
  have h₂ := Real.smoothTransition.monotone (show -4 * t - 5 ≤ -4 * s - 5 by linarith)
  linarith

private theorem stretchBump_eq_zero {t : ℝ} (h₁ : -(5 / 4) ≤ t) (h₂ : t ≤ 5 / 4) :
    stretchBump t = 0 := by
  unfold stretchBump
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private theorem abs_stretchBump_le (t : ℝ) : |stretchBump t| ≤ 1 := by
  unfold stretchBump
  have := Real.smoothTransition.nonneg (4 * t - 5)
  have := Real.smoothTransition.le_one (4 * t - 5)
  have := Real.smoothTransition.nonneg (-4 * t - 5)
  have := Real.smoothTransition.le_one (-4 * t - 5)
  rw [abs_le]
  constructor <;> linarith

private theorem stretch_two : stretch 2 = 3 := by
  unfold stretch stretchBump
  rw [Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num)]
  norm_num

private theorem stretch_neg_two : stretch (-2) = -3 := by
  unfold stretch stretchBump
  rw [Real.smoothTransition.zero_of_nonpos (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num)]
  norm_num

private theorem strictMono_stretch : StrictMono stretch :=
  strictMono_id.add_monotone monotone_stretchBump

private theorem hasDerivAt_stretch (t : ℝ) :
    HasDerivAt stretch (1 + deriv stretchBump t) t :=
  (hasDerivAt_id t).add
    ((contDiff_stretchBump.differentiable (by simp)) t).hasDerivAt

private theorem surjective_stretch : Function.Surjective stretch := by
  refine contDiff_stretch.continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    have := (abs_le.mp (abs_stretchBump_le t)).1
    unfold stretch
    simp only [id]
    linarith
  · refine tendsto_atBot_mono (fun t => ?_) (tendsto_atBot_add_const_right _ 1 tendsto_id)
    have := (abs_le.mp (abs_stretchBump_le t)).2
    unfold stretch
    simp only [id]
    linarith

private def stretchHomeomorph : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective stretch strictMono_stretch surjective_stretch).toHomeomorph

private def squeeze (t : ℝ) : ℝ := stretchHomeomorph.symm t

private theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze :=
  stretchHomeomorph.contDiff_symm_deriv (f' := fun t => 1 + deriv stretchBump t)
    (fun t => by have := monotone_stretchBump.deriv_nonneg (x := t); positivity)
    hasDerivAt_stretch contDiff_stretch

private theorem stretch_squeeze (t : ℝ) : stretch (squeeze t) = t :=
  stretchHomeomorph.apply_symm_apply t

private theorem squeeze_stretch (t : ℝ) : squeeze (stretch t) = t :=
  stretchHomeomorph.symm_apply_apply t

private theorem squeeze_eq_self {t : ℝ} (h₁ : -(5 / 4) ≤ t) (h₂ : t ≤ 5 / 4) :
    squeeze t = t := by
  conv_lhs => rw [← add_zero t, ← stretchBump_eq_zero h₁ h₂]
  exact squeeze_stretch t

private theorem squeeze_mem {t : ℝ} (h₁ : -3 < t) (h₂ : t < 3) :
    -2 < squeeze t ∧ squeeze t < 2 := by
  constructor
  · rw [← strictMono_stretch.lt_iff_lt, stretch_squeeze, stretch_neg_two]; exact h₁
  · rw [← strictMono_stretch.lt_iff_lt, stretch_squeeze, stretch_two]; exact h₂

private theorem stretch_mem {t : ℝ} (h₁ : -2 < t) (h₂ : t < 2) :
    -3 < stretch t ∧ stretch t < 3 := by
  constructor
  · rw [← stretch_neg_two]; exact strictMono_stretch h₁
  · rw [← stretch_two]; exact strictMono_stretch h₂

private def tubeStrip : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
  ⟨{q | -2 < q.2 ∧ q.2 < 2},
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)⟩

private def squeezeDiffeomorph :
    bufferedCylinder (1 / 2) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯
      tubeStrip where
  toFun q := ⟨(q.1.1, squeeze q.1.2),
    squeeze_mem (bufferedCylinder_half_coord_bounds q).1 (bufferedCylinder_half_coord_bounds q).2⟩
  invFun y := ⟨(y.1.1, stretch y.1.2), by
    have h := stretch_mem y.2.1 y.2.2
    change -(1 / 2 : ℝ)⁻¹ - 1 < stretch y.1.2 ∧ stretch y.1.2 < (1 / 2 : ℝ)⁻¹ + 1
    norm_num
    exact h⟩
  left_inv q := Subtype.ext (Prod.ext rfl (stretch_squeeze q.1.2))
  right_inv y := Subtype.ext (Prod.ext rfl (squeeze_stretch y.1.2))
  contMDiff_toFun := by
    refine (ContMDiff.subtypeVal_comp_iff tubeStrip _).mp ?_
    exact (contMDiff_fst.comp contMDiff_subtype_val).prodMk
      (contDiff_squeeze.contMDiff.comp (contMDiff_snd.comp contMDiff_subtype_val))
  contMDiff_invFun := by
    refine (ContMDiff.subtypeVal_comp_iff (bufferedCylinder (1 / 2)) _).mp ?_
    exact (contMDiff_fst.comp contMDiff_subtype_val).prodMk
      (contDiff_stretch.contMDiff.comp (contMDiff_snd.comp contMDiff_subtype_val))

theorem exists_bufferedChart_eqOn_tube {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    (τ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (-2 : ℝ) 2 → X)
    (hτ : Manifold.IsSmoothEmbedding ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) ∞ τ) :
    ∃ f : bufferedCylinder (1 / 2) → X, Topology.IsOpenEmbedding f ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ f ∧ range f ⊆ range τ ∧
      ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (-2 : ℝ) 2,
        -(5 / 4) ≤ p.2.1 → p.2.1 ≤ 5 / 4 →
          originalTubularMap (by norm_num) (by norm_num) f p = τ p := by
  obtain ⟨d, -, hd⟩ :=
    DifferentialGeometry.Manifold.Interval.exists_iccInteriorStrip_diffeomorph
      (B := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (𝓡 2) ∞ (a := -2) (b := 2)
  let κ := Subtype.val ∘ d.symm ∘ squeezeDiffeomorph
  have hκ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡∂ 1)) ∞ κ :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val _)
      (isLocalDiffeomorph_comp d.symm.isLocalDiffeomorph squeezeDiffeomorph.isLocalDiffeomorph)
  have hfs : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (τ ∘ κ) :=
    hτ.contMDiff.comp hκ.contMDiff
  have hinj : Function.Injective (τ ∘ κ) :=
    hτ.isEmbedding.injective.comp (Subtype.val_injective.comp
      (d.symm.injective.comp squeezeDiffeomorph.injective))
  have himm :
      ∀ x, Function.Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (τ ∘ κ) x) := by
    intro x
    rw [mfderiv_comp x (hτ.contMDiff.mdifferentiableAt (by simp))
      (hκ.contMDiff.mdifferentiableAt (by simp))]
    have h₁ :
        Function.Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡∂ 1)) κ x) :=
      fun a b hab => ((hκ x).mfderivToContinuousLinearEquiv (by simp)).injective hab
    exact ((hτ.isImmersion.isImmersionAt (κ x)).mfderiv_injective (by simp)).comp h₁
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  refine ⟨τ ∘ κ, Manifold.isOpenEmbedding_of_injective_immersion _ hfs hinj himm hdim,
    Manifold.isLocalDiffeomorph_of_injective_mfderiv _ hfs himm hdim,
    range_comp_subset_range _ _, fun p h₁ h₂ => ?_⟩
  have hp : (p.1, p.2.1) ∈ bufferedCylinder (1 / 2) := by
    change -(1 / 2 : ℝ)⁻¹ - 1 < p.2.1 ∧ p.2.1 < (1 / 2 : ℝ)⁻¹ + 1
    norm_num
    constructor <;> linarith [p.2.2.1, p.2.2.2]
  change τ (d.symm (squeezeDiffeomorph ⟨(p.1, p.2.1), hp⟩)).1 = τ p
  refine congrArg τ ?_
  have h := hd (squeezeDiffeomorph ⟨(p.1, p.2.1), hp⟩)
  change _ = (p.1, squeeze p.2.1) at h
  rw [squeeze_eq_self h₁ h₂] at h
  have h₃ := congrArg Prod.fst h
  have h₄ := congrArg Prod.snd h
  exact Prod.ext h₃ (Subtype.ext h₄)

private local instance : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2
private local instance : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  Handle.closedCellIsManifold 2

private def sphereIntoCore {M : ClosedOrientedManifold.{u} 3} {ι : Type} {C : Set M.Carrier}
    (bs : ι × Bool → C(S², M.Carrier)) (hmem : ∀ b z, bs b z ∈ C) (b : ι × Bool) :
    C(S², C) :=
  ⟨fun z => ⟨bs b z, hmem b z⟩, (bs b).continuous.subtype_mk _⟩

private structure CapData (M N : ClosedOrientedManifold.{u} 3) (ι : Type) (C : Set M.Carrier)
    (bs : ι × Bool → C(S², M.Carrier)) (hmem : ∀ b z, bs b z ∈ C)
    (ov : ι × Bool → S² → EuclideanSpace ℝ (Fin 3)) where
  [coreCharts : ChartedSpace (EuclideanHalfSpace 3) C]
  [coreSmooth : IsManifold (𝓡∂ 3) ∞ C]
  core_induced : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : C → M.Carrier)
  core_compact : IsCompact C
  core_boundary : (𝓡∂ 3).boundary C = ⋃ b, range (sphereIntoCore bs hmem b)
  coreInclusion : C(C, N.Carrier)
  core_embedding : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ coreInclusion
  cap : ι × Bool → C(ClosedCell 3, N.Carrier)
  cap_embedding : ∀ b, IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ (cap b)
  attaching : ι × Bool → (S² ≃ₘ⟮𝓡 2, 𝓡 2⟯ S²)
  boundary_eq : ∀ b z,
    cap b (sphereToClosedCell z) = coreInclusion (sphereIntoCore bs hmem b (attaching b z))
  exhaustive : range coreInclusion ∪ (⋃ b, range (cap b)) = univ
  core_cap_intersection : ∀ b,
    range coreInclusion ∩ range (cap b) =
      range (coreInclusion.comp (sphereIntoCore bs hmem b))
  cap_disjoint : Pairwise fun b b' => Disjoint (range (cap b)) (range (cap b'))
  core_positive : ∀ x : C, (𝓡∂ 3).IsInteriorPoint x →
    ∃ hi : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3)
      (Subtype.val : C → M.Carrier) x),
    ∃ hj : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) coreInclusion x),
      Orientation.map (Fin 3)
        ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3)
          (Subtype.val : C → M.Carrier) x).toLinearMap hi).symm.trans
          (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3) coreInclusion x).toLinearMap hj))
        (M.orientation.orientation x.1) = N.orientation.orientation (coreInclusion x)
  cap_positive : ∀ b, ∀ x : ClosedCell 3, (𝓡∂ 3).IsInteriorPoint x →
    ∃ hi : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3)
      (Subtype.val : ClosedCell 3 → EuclideanSpace ℝ (Fin 3)) x),
    ∃ hj : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (cap b) x),
      Orientation.map (Fin 3)
        ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3)
          (Subtype.val : ClosedCell 3 → EuclideanSpace ℝ (Fin 3)) x).toLinearMap hi).symm.trans
          (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3) (cap b) x).toLinearMap hj))
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
          (if b.2 then (1 : ℝˣ) else -1) • N.orientation.orientation (cap b x)
  boundary_orientation_reversing : ∀ b z (v w : TangentSpace (𝓡 2) z),
    let f : S² → M.Carrier := bs b ∘ attaching b
    let _ : FiniteDimensional ℝ (TangentSpace (𝓡 3) (f z)) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    let d := mfderiv (𝓡 2) (𝓡 3) f z
    let e := mfderiv (𝓡 2) (𝓡 3) (Subtype.val : S² → EuclideanSpace ℝ (Fin 3)) z
    (0 < ((M.orientation.orientation (f z)).someBasis (by
      change Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
      simp)).det
      (Fin.cons (ov b (attaching b z)) (Fin.cons (d v) (Fin.cons (d w) ![])))) ↔
      (if b.2 then (1 : ℝ) else -1) *
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          (Fin.cons z.1 (Fin.cons (e v) (Fin.cons (e w) ![]))) < 0

private structure CutCapData (M Q : ClosedOrientedManifold.{u} 3) (ι : Type)
    (C : Set M.Carrier) (bs : ι × Bool → C(S², M.Carrier)) (hmem : ∀ b z, bs b z ∈ C)
    (ov : ι × Bool → S² → EuclideanSpace ℝ (Fin 3)) where
  source_nonempty : Nonempty M.Carrier
  capped : ClosedOrientedManifold.{u} 3
  capping : CapData M capped ι C bs hmem ov
  discarded : ClosedOrientedManifold.{u} 3
  presentation : capped.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (Q.Carrier ⊕ discarded.Carrier)
  presentation_positive : ∀ x : capped.Carrier,
    Orientation.map (Fin 3)
      (presentation.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
      (capped.orientation.orientation x) =
        match presentation x with
        | Sum.inl q => Q.orientation.orientation q
        | Sum.inr d => discarded.orientation.orientation d
  every_component_meets_core : ∀ c : ConnectedComponents Q.Carrier,
    ∃ x : C, ∃ q : Q.Carrier,
      presentation (capping.coreInclusion x) = Sum.inl q ∧ ConnectedComponents.mk q = c
  retained_complement :
    (interior {q : Q.Carrier | ∃ x : C,
      presentation (capping.coreInclusion x) = Sum.inl q})ᶜ =
      {q : Q.Carrier | ∃ b, ∃ z : ClosedCell 3, presentation (capping.cap b z) = Sum.inl q}
  nontrivial : Nonempty ι ∨ Nonempty discarded.Carrier

private def toCutCapData {M Q : ClosedOrientedManifold.{u} 3}
    (E : SphericalCutCapTransition M Q) :
    CutCapData M Q E.tubes.Index E.tubes.core E.tubes.boundarySphere
      E.tubes.boundarySphere_mem_core
      (fun b z => (E.tubes.outwardVector b z : EuclideanSpace ℝ (Fin 3))) where
  source_nonempty := E.source_nonempty
  capped := E.capped
  capping :=
    { coreCharts := E.capping.coreCharts
      coreSmooth := E.capping.coreSmooth
      core_induced := E.capping.core_induced
      core_compact := E.capping.core_compact
      core_boundary := E.capping.core_boundary
      coreInclusion := E.capping.coreInclusion
      core_embedding := E.capping.core_embedding
      cap := E.capping.cap
      cap_embedding := E.capping.cap_embedding
      attaching := E.capping.attaching
      boundary_eq := E.capping.boundary_eq
      exhaustive := E.capping.exhaustive
      core_cap_intersection := E.capping.core_cap_intersection
      cap_disjoint := E.capping.cap_disjoint
      core_positive := E.capping.core_positive
      cap_positive := E.capping.cap_positive
      boundary_orientation_reversing := E.capping.boundary_orientation_reversing }
  discarded := E.discarded
  presentation := E.presentation
  presentation_positive := E.presentation_positive
  every_component_meets_core := E.every_component_meets_core
  retained_complement := E.retained_complement
  nontrivial := E.nontrivial

private def ofCutCapData {M Q : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M)
    (D : CutCapData M Q T.Index T.core T.boundarySphere T.boundarySphere_mem_core
      (fun b z => (T.outwardVector b z : EuclideanSpace ℝ (Fin 3)))) :
    SphericalCutCapTransition M Q where
  source_nonempty := D.source_nonempty
  tubes := T
  capped := D.capped
  capping :=
    { coreCharts := D.capping.coreCharts
      coreSmooth := D.capping.coreSmooth
      core_induced := D.capping.core_induced
      core_compact := D.capping.core_compact
      core_boundary := D.capping.core_boundary
      coreInclusion := D.capping.coreInclusion
      core_embedding := D.capping.core_embedding
      cap := D.capping.cap
      cap_embedding := D.capping.cap_embedding
      attaching := D.capping.attaching
      boundary_eq := D.capping.boundary_eq
      exhaustive := D.capping.exhaustive
      core_cap_intersection := D.capping.core_cap_intersection
      cap_disjoint := D.capping.cap_disjoint
      core_positive := D.capping.core_positive
      cap_positive := D.capping.cap_positive
      boundary_orientation_reversing := D.capping.boundary_orientation_reversing }
  discarded := D.discarded
  presentation := D.presentation
  presentation_positive := D.presentation_positive
  every_component_meets_core := D.every_component_meets_core
  retained_complement := D.retained_complement
  nontrivial := D.nontrivial

private def CutCapData.transport {M Q : ClosedOrientedManifold.{u} 3} {ι : Type}
    {C C' : Set M.Carrier} {bs bs' : ι × Bool → C(S², M.Carrier)}
    {hmem : ∀ b z, bs b z ∈ C} {hmem' : ∀ b z, bs' b z ∈ C'}
    {ov ov' : ι × Bool → S² → EuclideanSpace ℝ (Fin 3)}
    (hC : C = C') (hbs : bs = bs') (hov : ov = ov') (D : CutCapData M Q ι C bs hmem ov) :
    CutCapData M Q ι C' bs' hmem' ov' := by
  subst hC hbs hov
  exact D

open DifferentialGeometry.RicciFlow.Surgery.Topology in
private theorem exists_transition_ofSmoothOrientation {X : Type u} [TopologicalSpace X]
    [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    [CompactSpace X] (o : Topology.Manifold.SmoothOrientation (𝓡 3) X)
    (T : SphericalTubeSystem (ClosedOrientedManifold.ofSmoothOrientation X o))
    (hT : Nonempty T.Index) :
    ∃ (Q : ClosedOrientedManifold.{u} 3)
      (E : SphericalCutCapTransition (ClosedOrientedManifold.ofSmoothOrientation X o) Q),
      E.tubes = T := by
  classical
  choose f hf hs hrange heq using fun a => exists_bufferedChart_eqOn_tube (T.tube a) (T.smooth a)
  have hdisj : Pairwise fun a b => Disjoint (range (f a)) (range (f b)) :=
    fun a b hab => (T.disjoint hab).mono (hrange a) (hrange b)
  obtain ⟨a₀⟩ := hT
  have : Nonempty (ClosedOrientedManifold.ofSmoothOrientation X o).Carrier :=
    ⟨T.tube a₀ (⟨EuclideanSpace.single 0 1, by simp⟩, ⟨0, by norm_num, by norm_num⟩)⟩
  obtain ⟨oQ, oRet, oDisc, A, B, att, hboundary, -, -, Y, hY, hrev⟩ :=
    exists_smoothCutCapTransition_boundaryFrameReversing_of_buffered_finite_caps
      (δ := fun _ => (1 / 2 : ℝ)) (L := 1) one_pos (fun _ => by norm_num) (fun _ => by norm_num)
      f hf hdisj hs Set.univ o (Or.inl ⟨a₀⟩)
  cases Y
  dsimp only at hY
  subst hY
  let E' := SphericalCutCapTransition.ofSmoothCutCapTransition _
    (SmoothCutCapTransition.toSmoothCutCapCompletion _ hrev)
  have htube : ∀ a p, -(5 / 4) ≤ (p : S² × Icc (-2 : ℝ) 2).2.1 → p.2.1 ≤ 5 / 4 →
      E'.tubes.tube a p = T.tube a p := heq
  have hband : ∀ a, E'.tubes.removedBand a = T.removedBand a := fun a =>
    Set.EqOn.image_eq fun p hp => htube a p (by linarith [hp.1]) (by linarith [hp.2])
  have hC : E'.tubes.core = T.core := congrArg compl (iUnion_congr hband)
  have hlevel : ∀ side : Bool, -(5 / 4 : ℝ) ≤ (SphericalTubeSystem.boundaryLevel side).1 ∧
      (SphericalTubeSystem.boundaryLevel side).1 ≤ 5 / 4 := by
    intro side
    cases side <;> norm_num [SphericalTubeSystem.boundaryLevel]
  have hbs : E'.tubes.boundarySphere = T.boundarySphere := funext fun b =>
    ContinuousMap.ext fun z => htube b.1 _ (hlevel b.2).1 (hlevel b.2).2
  have hW : IsOpen {p : S² × Icc (-2 : ℝ) 2 | -(5 / 4) < p.2.1 ∧ p.2.1 < 5 / 4} :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hov : (fun b z => (E'.tubes.outwardVector b z : EuclideanSpace ℝ (Fin 3))) =
      fun b z => (T.outwardVector b z : EuclideanSpace ℝ (Fin 3)) := by
    funext b z
    have hmem : (z, SphericalTubeSystem.boundaryLevel b.2) ∈
        {p : S² × Icc (-2 : ℝ) 2 | -(5 / 4) < p.2.1 ∧ p.2.1 < 5 / 4} := by
      rcases b with ⟨a, _ | _⟩ <;> norm_num [SphericalTubeSystem.boundaryLevel]
    have hev : (E'.tubes.tube b.1 : S² × Icc (-2 : ℝ) 2 → _) =ᶠ[𝓝 (z, _)] T.tube b.1 :=
      Filter.eventuallyEq_of_mem (hW.mem_nhds hmem) fun p hp => htube b.1 p hp.1.le hp.2.le
    change mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) (E'.tubes.tube b.1) (z, _) _ =
      mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) (T.tube b.1) (z, _) _
    rw [hev.mfderiv_eq]
    rfl
  exact ⟨_, ofCutCapData T ((toCutCapData E').transport hC hbs hov), rfl⟩

theorem exists_sphericalCutCapTransition_tubes_eq (P : ClosedOrientedManifold.{u} 3)
    (T : SphericalTubeSystem P) (hT : Nonempty T.Index) :
    ∃ (Q : ClosedOrientedManifold.{u} 3) (E : SphericalCutCapTransition P Q), E.tubes = T := by
  revert T
  rw [← P.ofSmoothOrientation_smoothOrientation]
  exact fun T hT => exists_transition_ofSmoothOrientation _ T hT

theorem sphereSystemCapping : SphereSystemCapping.{u} := fun M T hT =>
  exists_sphericalCutCapTransition_tubes_eq M.toClosedOrientedManifold T hT

private def homothetyTwo : PartialDiffeomorph (𝓡 3) (𝓡 3) E³ E³ ∞ :=
  Diffeomorph.toPartialDiffeomorph
    { toFun x := (2 : ℝ) • x
      invFun x := (1 / 2 : ℝ) • x
      left_inv x := by simp [smul_smul]
      right_inv x := by simp [smul_smul]
      contMDiff_toFun := (contDiff_const_smul (2 : ℝ)).contMDiff
      contMDiff_invFun := (contDiff_const_smul (1 / 2 : ℝ)).contMDiff }

private theorem homothetyTwo_apply (x : E³) : homothetyTwo x = (2 : ℝ) • x := rfl

theorem sphereBoundsBall_of_collar_of_ballChart {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace E³ X] {e : S² → X} (c : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) e)
    (hc : 1 < c.radius) (G : PartialDiffeomorph (𝓡 3) (𝓡 3) E³ X ∞)
    (hG : closedBall (0 : E³) 1 ⊆ G.source)
    (hGs : G '' sphere (0 : E³) 1 =
      range fun z => c.toFun (z, ⟨-1, by linarith [c.radius_pos], by linarith⟩))
    (hout : ∀ z (s : ℝ) (hs : -1 < s ∧ s ≤ 0),
      c.toFun (z, ⟨s, by linarith [hs.1], by linarith [hs.2, c.radius_pos]⟩) ∉
        G '' closedBall (0 : E³) 1) :
    SphereBoundsBall e := by
  let v : S² := ⟨EuclideanSpace.single 0 1, by simp⟩
  let F := c.radialPartialDiffeomorph v
  let C : PartialDiffeomorph (𝓡 3) (𝓡 3) E³ E³ ∞ :=
    (Diffeomorph.refl (𝓡 3) E³ ∞).toPartialDiffeomorph
  have hCimg : ∀ s : Set E³, C '' s = s := fun s => image_id s
  have hFr : ∀ (z : S²) (r : ℝ) (h₁ : 1 ≤ r) (h₂ : r ≤ 2),
      F (r • (z : E³)) = c.toFun (z, ⟨1 - r, by linarith [c.radius_pos], by linarith⟩) :=
    fun z r h₁ h₂ => c.radialPartialDiffeomorph_apply v z r (by linarith) _
  have hpolar : ∀ y : E³, y ≠ 0 → ∃ z : S², y = ‖y‖ • (z : E³) := by
    intro y hy
    have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    refine ⟨⟨‖y‖⁻¹ • y, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · change y = ‖y‖ • ‖y‖⁻¹ • y
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hFs : F '' (homothetyTwo '' sphere (0 : E³) 1) = G '' sphere (0 : E³) 1 := by
    rw [hGs]
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨⟨y, hy⟩, ?_⟩
      rw [homothetyTwo_apply, hFr ⟨y, hy⟩ 2 (by norm_num) le_rfl]
      exact congrArg (fun t => c.toFun (⟨y, hy⟩, t)) (Subtype.ext (by norm_num))
    · rintro ⟨z, rfl⟩
      refine ⟨homothetyTwo z, ⟨z, z.2, rfl⟩, ?_⟩
      rw [homothetyTwo_apply, hFr z 2 (by norm_num) le_rfl]
      exact congrArg (fun t => c.toFun (z, t)) (Subtype.ext (by norm_num))
  have hnested : C '' closedBall (0 : E³) 1 ⊆ homothetyTwo '' ball (0 : E³) 1 := by
    rw [hCimg]
    intro x hx
    refine ⟨(1 / 2 : ℝ) • x, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul]
      have := mem_closedBall_zero_iff.mp hx
      norm_num
      linarith
    · rw [homothetyTwo_apply, smul_smul]
      norm_num
  have hF : homothetyTwo '' closedBall (0 : E³) 1 \ C '' ball (0 : E³) 1 ⊆ F.source := by
    rw [hCimg]
    rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
    rw [homothetyTwo_apply] at hy ⊢
    have hx' := mem_closedBall_zero_iff.mp hx
    have hy' : 1 ≤ ‖(2 : ℝ) • x‖ := by
      simpa only [mem_ball_zero_iff, not_lt] using hy
    rw [norm_smul] at hy'
    rw [c.mem_radialPartialDiffeomorph_source_iff, norm_smul]
    refine ⟨smul_ne_zero two_ne_zero (fun h => absurd hy' (by simp [h])), ?_, ?_⟩ <;>
      norm_num at hy' ⊢ <;> linarith [c.radius_pos]
  have hinter : F '' (homothetyTwo '' closedBall (0 : E³) 1 \ C '' ball (0 : E³) 1) ∩
      G '' closedBall (0 : E³) 1 ⊆ G '' sphere (0 : E³) 1 := by
    rintro _ ⟨⟨_, ⟨⟨x, hx, rfl⟩, hy⟩, rfl⟩, hG'⟩
    rw [hCimg] at hy
    rw [homothetyTwo_apply] at hy hG' ⊢
    have hx' := mem_closedBall_zero_iff.mp hx
    have hy' : 1 ≤ ‖(2 : ℝ) • x‖ := by
      simpa only [mem_ball_zero_iff, not_lt] using hy
    have hne : (2 : ℝ) • x ≠ 0 := fun h => absurd hy' (by simp [h])
    obtain ⟨z, hz⟩ := hpolar _ hne
    have hle : ‖(2 : ℝ) • x‖ ≤ 2 := by rw [norm_smul]; norm_num; linarith
    set r := ‖(2 : ℝ) • x‖ with hr
    rw [hz, hFr z r hy' hle] at hG' ⊢
    rcases hle.lt_or_eq with hlt | heq
    · exact absurd hG' (hout z _ ⟨by linarith, by linarith⟩)
    · rw [hGs]
      exact ⟨z, congrArg (fun t => c.toFun (z, t))
        (Subtype.ext (show (-1 : ℝ) = 1 - r by linarith))⟩
  obtain ⟨A, hA, -, hAs, -⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.exists_ball_chart_of_recapped_nested_ball_shell
      C homothetyTwo F G (fun _ _ => trivial) (fun _ _ => trivial) hG hnested hF hFs hinter
  refine ⟨A, hA, ?_⟩
  rw [hAs, hCimg]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, (c.radialPartialDiffeomorph_sphere v ⟨y, hy⟩).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, z.2, c.radialPartialDiffeomorph_sphere v z⟩

theorem exists_ballChart_capSide_of_sphere {M Q : ClosedOrientedManifold.{u} 3}
    (E : SphericalCutCapTransition M Q) (a : E.tubes.Index) (side : Bool)
    [Subsingleton E.tubes.Index] (hsep : E.cutCapVertex a false ≠ E.cutCapVertex a true)
    (hS : Nonempty ((E.capped.component (E.cutCapVertex a side)).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      standardThreeSphereLift.{u}.Carrier)) :
    ∃ G : PartialDiffeomorph (𝓡 3) (𝓡 3) E³ M.Carrier ∞,
      closedBall (0 : E³) 1 ⊆ G.source ∧
      G '' sphere (0 : E³) 1 = range (E.tubes.boundarySphere (a, side)) ∧
      G '' closedBall (0 : E³) 1 ⊆ E.tubes.core := by
  classical
  obtain ⟨D⟩ := hS
  let b : E.tubes.Boundary := (a, side)
  let v : S² := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨F₀, hF₀s, hF₀t, hF₀, hF₀symm⟩ :=
    E.capping.exists_core_neighborhood_partialDiffeomorph (E.tubes.coreBoundarySphere b v)
  let σM : S² → M.Carrier := E.tubes.boundarySphere b
  have hσM : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ σM :=
    DifferentialGeometry.Topology.ThreeManifold.TubeSystem.isSmoothEmbedding_boundarySphere E.tubes.toTopological b (E.tubes.smooth b.1)
  let σN : S² → E.capped.Carrier := fun z =>
    E.capping.coreInclusion (E.tubes.coreBoundarySphere b z)
  have hσNeq : σN = F₀ ∘ σM := funext fun z => (hF₀ (E.tubes.coreBoundarySphere b z)).symm
  have hσN : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ σN := by
    rw [hσNeq]
    exact isSmoothEmbedding_comp_partialDiffeomorph F₀ hσM
      (by rintro _ ⟨z, rfl⟩; exact hF₀s (E.tubes.boundarySphere_mem_core b z))
  have hσNcap : ∀ z,
      σN z = E.capping.cap b (sphereToClosedCell ((E.capping.attaching b).symm z)) := by
    intro z
    rw [E.capping.boundary_eq b, Diffeomorph.apply_symm_apply]
  let Kset := ClosedOrientedManifold.componentOpen E.capped (E.cutCapVertex a side)
  have hcapK : ∀ y, E.capping.cap b y ∈ Kset := fun y =>
    E.capRange_subset_componentSet a side ⟨y, rfl⟩
  let σK : S² → Kset := fun z => ⟨σN z, (hσNcap z) ▸ hcapK _⟩
  have hσK : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ σK :=
    Topology.Manifold.isSmoothEmbedding_intoOpen (𝓡 2) (𝓡 3) Kset σK hσN
  let D₀ : Kset ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    D.trans standardThreeSphereLiftDiffeomorph.symm
  let e₃ := D₀ ∘ σK
  have he₃ : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₃ :=
    Topology.Manifold.isSmoothEmbedding_diffeomorph_comp (𝓡 2) (𝓡 3) σK hσK D₀
  let c₀ : ClosedCell 3 := ⟨0, by simp⟩
  let pK : Kset := ⟨E.capping.cap b c₀, hcapK c₀⟩
  have hcapinj := (E.capping.cap_embedding b).isEmbedding.injective
  have hnorm : ∀ z, ‖((sphereToClosedCell z : ClosedCell 3) : E³)‖ = 1 := fun z => by
    simp [sphereToClosedCell]
  have hp : D₀ pK ∉ range e₃ := by
    rintro ⟨z, hz⟩
    have h1 : σK z = pK := D₀.injective hz
    have h2 : σN z = E.capping.cap b c₀ := congrArg Subtype.val h1
    rw [hσNcap z] at h2
    have h3 := congrArg (fun y : ClosedCell 3 => ‖(y : E³)‖) (hcapinj h2)
    simp only [hnorm, c₀, norm_zero] at h3
    exact one_ne_zero h3
  obtain ⟨B₃, hB₃, hB₃s, hpB⟩ :=
    ThreeManifold.exists_ball_chart_of_sphere_embedding_avoiding_point e₃ he₃ (D₀ pK) hp
  let hKne : Nonempty Kset := ⟨pK⟩
  let GN := (B₃.trans D₀.symm.toPartialDiffeomorph).trans
    (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph (𝓡 3) Kset hKne)
  have hGNs : closedBall (0 : E³) 1 ⊆ GN.source := fun x hx =>
    ⟨⟨hB₃ hx, trivial⟩, trivial⟩
  have hGNapp : ∀ x, GN x = (D₀.symm (B₃ x) : E.capped.Carrier) := fun x => rfl
  have hGNsph : GN '' sphere (0 : E³) 1 = range σN := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz⟩ : B₃ x ∈ range e₃ := hB₃s ▸ ⟨x, hx, rfl⟩
      refine ⟨z, ?_⟩
      rw [hGNapp, ← hz]
      change σN z = (D₀.symm (D₀ (σK z)) : E.capped.Carrier)
      rw [Diffeomorph.symm_apply_apply]
    · rintro ⟨z, rfl⟩
      obtain ⟨x, hx, hxz⟩ : e₃ z ∈ B₃ '' sphere (0 : E³) 1 := hB₃s ▸ ⟨z, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [hGNapp, hxz]
      change (D₀.symm (D₀ (σK z)) : E.capped.Carrier) = σN z
      rw [Diffeomorph.symm_apply_apply]
  have hpN : E.capping.cap b c₀ ∉ GN '' closedBall (0 : E³) 1 := by
    rintro ⟨x, hx, hxp⟩
    rw [hGNapp] at hxp
    have h1 : D₀.symm (B₃ x) = pK := Subtype.ext hxp
    exact hpB ⟨x, hx, by rw [← h1, Diffeomorph.apply_symm_apply]⟩
  have hGNK : GN '' closedBall (0 : E³) 1 ⊆
      ClosedOrientedManifold.componentSet E.capped (E.cutCapVertex a side) := by
    rintro _ ⟨x, -, rfl⟩
    exact (D₀.symm (B₃ x)).2
  let Y : Set E.capped.Carrier := range fun x : ball (0 : E³) 1 =>
    E.capping.cap b ⟨x.1, le_of_lt (mem_ball_zero_iff.mp x.2)⟩
  have hYc : IsPreconnected Y := by
    have : PreconnectedSpace (ball (0 : E³) 1) :=
      Subtype.preconnectedSpace (convex_ball (0 : E³) 1).isPreconnected
    exact isPreconnected_range ((E.capping.cap b).continuous.comp
      (continuous_subtype_val.subtype_mk _))
  have hpY : E.capping.cap b c₀ ∈ Y := ⟨⟨0, mem_ball_self one_pos⟩, rfl⟩
  have hYσ : ∀ y ∈ Y, y ∉ range σN := by
    rintro _ ⟨x, rfl⟩ ⟨z, hz⟩
    rw [hσNcap] at hz
    have h3 := congrArg (fun y : ClosedCell 3 => ‖(y : E³)‖) (hcapinj hz)
    simp only [hnorm] at h3
    have := mem_ball_zero_iff.mp x.2
    change 1 = ‖(x : E³)‖ at h3
    linarith
  have hU₁ : IsOpen (GN '' ball (0 : E³) 1) :=
    GN.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans hGNs)
  have hK₂ : IsCompact (GN '' closedBall (0 : E³) 1) :=
    (isCompact_closedBall (0 : E³) 1).image_of_continuousOn
      (GN.contMDiffOn_toFun.continuousOn.mono hGNs)
  have hYsub : Y ⊆ GN '' ball (0 : E³) 1 ∪ (GN '' closedBall (0 : E³) 1)ᶜ := by
    intro y hy
    by_cases h : y ∈ GN '' closedBall (0 : E³) 1
    · left
      obtain ⟨x, hx, rfl⟩ := h
      rcases (mem_closedBall_zero_iff.mp hx).lt_or_eq with hlt | heq
      · exact ⟨x, mem_ball_zero_iff.mpr hlt, rfl⟩
      · exact absurd (hGNsph ▸ ⟨x, mem_sphere_zero_iff_norm.mpr heq, rfl⟩) (hYσ _ hy)
    · exact Or.inr h
  have hY₂ : Y ⊆ (GN '' closedBall (0 : E³) 1)ᶜ := by
    rcases hYc.subset_or_subset hU₁ hK₂.isClosed.isOpen_compl
      (Set.disjoint_compl_right_iff_subset.mpr (image_mono ball_subset_closedBall)) hYsub with
      h | h
    · exact absurd (image_mono ball_subset_closedBall (h hpY)) hpN
    · exact h
  have hcore : GN '' closedBall (0 : E³) 1 ⊆ range E.capping.coreInclusion := by
    intro y hy
    have hmem : y ∈ range E.capping.coreInclusion ∪ ⋃ b', range (E.capping.cap b') :=
      E.capping.exhaustive ▸ mem_univ y
    rcases hmem with h | h
    · exact h
    · obtain ⟨⟨a', s'⟩, w, rfl⟩ := mem_iUnion.mp h
      obtain rfl : a = a' := Subsingleton.elim _ _
      by_cases hs : s' = side
      · subst hs
        rcases (w.2).lt_or_eq with hlt | heq
        · exact absurd hy (hY₂ ⟨⟨w.1, mem_ball_zero_iff.mpr hlt⟩, rfl⟩)
        · let z : S² := ⟨w.1, mem_sphere_zero_iff_norm.mpr heq⟩
          have hw : w = sphereToClosedCell z := Subtype.ext rfl
          rw [hw, E.capping.boundary_eq]
          exact ⟨_, rfl⟩
      · exfalso
        have h1 := (ClosedOrientedManifold.mem_componentSet _ _ _).mp
          (E.capRange_subset_componentSet a s' ⟨w, rfl⟩)
        have h2 := (ClosedOrientedManifold.mem_componentSet _ _ _).mp (hGNK hy)
        have h3 := h1.symm.trans h2
        cases s' <;> cases side
        · exact hs rfl
        · exact hsep h3
        · exact hsep h3.symm
        · exact hs rfl
  let G := GN.trans F₀.symm
  have hGs : closedBall (0 : E³) 1 ⊆ G.source := fun x hx =>
    ⟨hGNs hx, hF₀t (hcore ⟨x, hx, rfl⟩)⟩
  refine ⟨G, hGs, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz⟩ : GN x ∈ range σN := hGNsph ▸ ⟨x, hx, rfl⟩
      refine ⟨z, ?_⟩
      change σM z = F₀.symm (GN x)
      rw [← hz]
      exact (hF₀symm (E.tubes.coreBoundarySphere b z)).symm
    · rintro ⟨z, rfl⟩
      obtain ⟨x, hx, hxz⟩ : σN z ∈ GN '' sphere (0 : E³) 1 := hGNsph ▸ ⟨z, rfl⟩
      refine ⟨x, hx, ?_⟩
      change F₀.symm (GN x) = σM z
      rw [hxz]
      exact hF₀symm (E.tubes.coreBoundarySphere b z)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc⟩ := hcore ⟨x, hx, rfl⟩
    change F₀.symm (GN x) ∈ E.tubes.core
    rw [← hc, hF₀symm]
    exact c.2

private def bufferedEquivCollar :
    bufferedCylinder (1 / 2) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯
      (S² × symmetricOpenInterval 3) where
  toFun q := (q.1.1, ⟨q.1.2, by
    have h : -(1 / 2 : ℝ)⁻¹ - 1 < q.1.2 ∧ q.1.2 < (1 / 2 : ℝ)⁻¹ + 1 := q.2
    norm_num at h
    exact h⟩)
  invFun p := ⟨(p.1, p.2.1), by
    have h : -3 < p.2.1 ∧ p.2.1 < 3 := p.2.2
    change -(1 / 2 : ℝ)⁻¹ - 1 < p.2.1 ∧ p.2.1 < (1 / 2 : ℝ)⁻¹ + 1
    norm_num
    exact h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    refine (contMDiff_fst.comp contMDiff_subtype_val).prodMk ?_
    exact (ContMDiff.subtypeVal_comp_iff (symmetricOpenInterval 3) _).mp
      (contMDiff_snd.comp contMDiff_subtype_val)
  contMDiff_invFun := by
    refine (ContMDiff.subtypeVal_comp_iff (bufferedCylinder (1 / 2)) _).mp ?_
    exact contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)

theorem exists_collar_tubeMiddleSphere {M : ClosedOrientedManifold.{u} 3}
    (T : SphericalTubeSystem M) (a : T.Index) :
    ∃ c : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) (tubeMiddleSphere T a), 1 < c.radius ∧
      ∀ z (s : ℝ) (hs : s ∈ symmetricOpenInterval c.radius), |s| ≤ 5 / 4 →
        ∃ h : s ∈ Icc (-2 : ℝ) 2, c.toFun (z, ⟨s, hs⟩) = T.tube a (z, ⟨s, h⟩) := by
  obtain ⟨f, hf, hs, -, heq⟩ := exists_bufferedChart_eqOn_tube (T.tube a) (T.smooth a)
  let c : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) (tubeMiddleSphere T a) :=
    { radius := 3
      radius_pos := by norm_num
      neighborhood := hs.image
      toDiffeomorph := bufferedEquivCollar.symm.trans
        (Topology.Manifold.diffeomorphOntoImage f hs hf.injective)
      zero_eq := fun z => heq (z, ⟨0, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) }
  refine ⟨c, by norm_num [c], fun z s hs habs => ?_⟩
  have h₁ := (abs_le.mp habs).1
  have h₂ := (abs_le.mp habs).2
  exact ⟨⟨by linarith, by linarith⟩, heq (z, ⟨s, by linarith, by linarith⟩) h₁ h₂⟩

theorem capSideBallRecognition : CapSideBallRecognition.{u} := by
  intro M Q E a side hsub hsep hS
  obtain ⟨G, hG, hGs, hGc⟩ := exists_ballChart_capSide_of_sphere E a side hsep hS
  obtain ⟨c, hc, hct⟩ := exists_collar_tubeMiddleSphere E.tubes a
  have hband : ∀ z (t : ℝ) (h : t ∈ Icc (-2 : ℝ) 2), -1 < t → t < 1 →
      E.tubes.tube a (z, ⟨t, h⟩) ∉ G '' closedBall (0 : E³) 1 := fun z t h h₁ h₂ hmem =>
    hGc hmem (mem_iUnion.mpr ⟨a, ⟨(z, ⟨t, h⟩), ⟨h₁, h₂⟩, rfl⟩⟩)
  cases side
  · refine sphereBoundsBall_of_collar_of_ballChart c hc G hG ?_ ?_
    · rw [hGs]
      congr 1
      funext z
      obtain ⟨h, hh⟩ := hct z (-1) ⟨by linarith, by linarith⟩ (by norm_num)
      rw [hh]
      rfl
    · intro z s hs
      obtain ⟨h, hh⟩ := hct z s ⟨by linarith [hs.1], by linarith [hs.2]⟩
        (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      rw [hh]
      exact hband z s h hs.1 (by linarith [hs.2])
  · let c' := c.reverse
    have hc' : 1 < c'.radius := hc
    have hct' : ∀ z (s : ℝ) (hs : s ∈ symmetricOpenInterval c'.radius), |s| ≤ 5 / 4 →
        ∃ h : -s ∈ Icc (-2 : ℝ) 2,
          c'.toFun (z, ⟨s, hs⟩) = E.tubes.tube a (z, ⟨-s, h⟩) := by
      intro z s hs habs
      have hs' : -c.radius < s ∧ s < c.radius := hs
      exact hct z (-s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩ (by rwa [abs_neg])
    refine sphereBoundsBall_of_collar_of_ballChart c' hc' G hG ?_ ?_
    · rw [hGs]
      congr 1
      funext z
      obtain ⟨h, hh⟩ := hct' z (-1) ⟨by linarith, by linarith⟩ (by norm_num)
      rw [hh]
      exact congrArg (fun t => E.tubes.tube a (z, t))
        (Subtype.ext (by norm_num [SphericalTubeSystem.boundaryLevel]))
    · intro z s hs
      obtain ⟨h, hh⟩ := hct' z s ⟨by linarith [hs.1], by linarith [hs.2]⟩
        (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      rw [hh]
      exact hband z (-s) h (by linarith [hs.2]) (by linarith [hs.1])

end DifferentialGeometry.Topology.ThreeManifold
