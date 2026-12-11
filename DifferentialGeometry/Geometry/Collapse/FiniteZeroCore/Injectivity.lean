module

public import DifferentialGeometry.Topology.VectorBundle.DiscCoreExhaustion

public import DifferentialGeometry.Geometry.Operator.Gradient.RegularSublevel
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Thurston.FlatPrime
public import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedral
public import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CompactnessData
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusRefibration
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreTransport
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.SublevelTypesCore
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusBlockPresentation
public import DifferentialGeometry.Geometry.Comparison.Soul.PointOutwardNormalFlow
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalBundleRiemannian
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalFlowOpenCore
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.MixedBoundary
public import DifferentialGeometry.Topology.Manifold.RegularLevel.SublevelEmbedding
public import DifferentialGeometry.Geometry.Manifold.Diffeomorphism
public import DifferentialGeometry.Geometry.Manifold.Immersion
public import DifferentialGeometry.Topology.Manifold.Immersion
public import DifferentialGeometry.Topology.Manifold.SmoothEmbedding
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric Function Manifold Topology
open scoped Manifold ContDiff ENNReal Topology NNReal
attribute [local instance 1001] EuclideanSpace.instFactEqNatFinrankFin

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.VectorBundle
open DifferentialGeometry.Topology.Morse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

section DiscCore

variable {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V IB]
  [IsContMDiffRiemannianBundle IB ∞ F V]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

end DiscCore

section Ball

theorem sphereTwo_val_mfderiv_injective (v : Metric.sphere (0 : E3) 1) :
    Injective (mfderiv (𝓡 2) I3 ((↑) : Metric.sphere (0 : E3) 1 → E3) v) := by
  have h := injective_mvfderiv_subtypeVal_sphere (E := E3) (n := 2) v
  unfold mvfderiv at h
  rw [ContinuousLinearMap.coe_comp] at h
  exact h.of_comp

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M] [T2Space M]
  {Nc : Type} [TopologicalSpace Nc] [ChartedSpace E3 Nc]
  {A : Set M}

theorem PointSoulCoreSublevel.frontier_standard_param (hA : IsClosed A)
    (h : PointSoulCoreSublevel Nc A) :
    ∃ e : Metric.sphere (0 : E3) 1 → M, IsSmoothEmbedding (𝓡 2) I3 ∞ e ∧ range e = frontier A := by
  obtain ⟨F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, hd, T₀, hT₀, Ψ, hAs, hΨA, Φ, -,
    hΦ⟩ := h
  let := discCoreChartedSpace D hd T₀ hT₀
  let := DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2
  let := DifferentialGeometry.Topology.Handle.closedCellIsManifold 2
  have hu : Continuous fun y : Nc => ‖(D.symm y).2‖ :=
    continuous_discCoreRadius D
  have hcl : IsClosed (Ψ '' A) := by
    rw [hΨA]
    exact isClosed_le hu continuous_const
  have hfr : frontier (Ψ '' A) = {y : Nc | ‖(D.symm y).2‖ = T₀} := by
    rw [hΨA]
    exact Operator.frontier_discCore_eq D.toHomeomorph hu hT₀
  let s : Metric.sphere (0 : E3) 1 → ClosedCell 3 := fun x =>
    ⟨x.val, le_of_eq (mem_sphere_zero_iff_norm.mp x.2)⟩
  have hemb := DifferentialGeometry.Topology.Handle.closedCellInclusion_isSmoothEmbedding 2
  have hvs : (Subtype.val : ClosedCell 3 → E3) ∘ s = ((↑) : Metric.sphere (0 : E3) 1 → E3) := rfl
  have hs : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ s := by
    refine (ContMDiff.iff_comp_isImmersion hemb.isImmersion).mpr ⟨?_, ?_⟩
    · exact continuous_induced_rng.2 continuous_subtype_val
    · rw [hvs]
      exact contMDiff_coe_sphere
  have hsinj : Injective s := fun x y hxy => by
    have h := congrArg Subtype.val hxy
    exact Subtype.ext h
  have hds : ∀ x, Injective (mfderiv (𝓡 2) (𝓡∂ 3) s x) := fun x =>
    DifferentialGeometry.Topology.Manifold.mfderiv_injective_of_comp_eq_of_injective
      (hs.mdifferentiableAt (by simp)) (hemb.contMDiff.mdifferentiableAt (by simp))
      Filter.EventuallyEq.rfl (by rw [hvs]; exact sphereTwo_val_mfderiv_injective x)
  let j : Metric.sphere (0 : E3) 1 → Nc := fun x => (Φ.symm (s x)).val
  have hval := discCore_inclusion_contMDiff D hd T₀ hT₀
  have hj : ContMDiff (𝓡 2) I3 ∞ j := hval.comp (Φ.symm.contMDiff.comp hs)
  have hjinj : Injective j := Subtype.val_injective.comp (Φ.symm.injective.comp hsinj)
  have hdj : ∀ x, Injective (mfderiv (𝓡 2) I3 j x) := fun x =>
    DifferentialGeometry.Geometry.Manifold.mfderiv_comp_injective
      (f := fun x => Φ.symm (s x)) (g := Subtype.val)
      ((Φ.symm.contMDiff.comp hs).mdifferentiableAt (by simp))
      (hval.mdifferentiableAt (by simp))
      (DifferentialGeometry.Geometry.Manifold.mfderiv_comp_injective
        (hs.mdifferentiableAt (by simp))
        (Φ.symm.contMDiff.mdifferentiableAt (by simp)) (hds x)
        (Φ.symm.mfderiv_injective _))
      (discCore_val_mfderiv_injective D hd T₀ hT₀ _)
  have hrange : range j = {y : Nc | ‖(D.symm y).2‖ = T₀} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine (hΦ (Φ.symm (s x))).mpr ?_
      rw [Φ.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.mp x.2
    · intro hy
      have hy' : ‖(D.symm y).2‖ ≤ T₀ := le_of_eq hy
      have hw := (hΦ ⟨y, hy'⟩).mp hy
      refine ⟨⟨(Φ ⟨y, hy'⟩).val, mem_sphere_zero_iff_norm.mpr hw⟩, ?_⟩
      change (Φ.symm (s _)).val = y
      have : s ⟨(Φ ⟨y, hy'⟩).val, mem_sphere_zero_iff_norm.mpr hw⟩ = Φ ⟨y, hy'⟩ := rfl
      rw [this, Φ.symm_apply_apply]
  exact DifferentialGeometry.Topology.Manifold.exists_isSmoothEmbedding_frontier_of_level Ψ hA hAs
    hcl j hj hjinj hdj (hrange.trans hfr.symm)

end Ball

section Collar

open DifferentialGeometry.Topology.ThreeManifold

theorem collar_boundary_param {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X]
    (κ : PartialDiffeomorph halfCollarModel (𝓡∂ 3) (Torus × EuclideanHalfSpace 1) X ∞)
    (hsrc : κ.source = halfCollarSource) :
    ContMDiff torusModel (𝓡∂ 3) ∞ (fun t : Torus => κ (t, halfZero)) ∧
    Injective (fun t : Torus => κ (t, halfZero)) ∧
    ∀ t, Injective (mfderiv torusModel (𝓡∂ 3) (fun t : Torus => κ (t, halfZero)) t) := by
  have hmem : ∀ t : Torus, (t, halfZero) ∈ κ.source := fun t => by
    rw [hsrc]
    exact DifferentialGeometry.Topology.ThreeManifold.GraphManifold.zero_mem_halfCollarSource t
  have hι : ContMDiff torusModel halfCollarModel ∞ (fun t : Torus => (t, halfZero)) :=
    contMDiff_id.prodMk contMDiff_const
  refine ⟨κ.contMDiffOn.comp_contMDiff hι hmem, fun t t' h => congrArg Prod.fst
    (κ.toOpenPartialHomeomorph.injOn (hmem t) (hmem t') h), fun t => ?_⟩
  have hιi : Injective (mfderiv torusModel halfCollarModel (fun t : Torus => (t, halfZero)) t) := by
    refine DifferentialGeometry.Topology.Manifold.mfderiv_injective_of_comp_eq_of_injective
      (g := Prod.fst) (hι.mdifferentiableAt (by simp)) mdifferentiableAt_fst
      Filter.EventuallyEq.rfl ?_
    have hid : (Prod.fst ∘ fun t : Torus => (t, (halfZero : EuclideanHalfSpace 1))) = id := rfl
    rw [hid, mfderiv_id]
    exact fun v w h => h
  exact DifferentialGeometry.Geometry.Manifold.mfderiv_comp_injective
    (f := fun t : Torus => (t, halfZero)) (g := κ)
    (hι.mdifferentiableAt (by simp))
    ((κ.contMDiffOn_toFun.contMDiffAt (κ.open_source.mem_nhds (hmem t))).mdifferentiableAt
      (by simp)) hιi (DifferentialGeometry.Topology.PartialDiffeomorph.partialDiffeomorph_mfderiv_injective κ (hmem t))

end Collar

section Tori

open DifferentialGeometry.Topology.ThreeManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M] [T2Space M]
  {Nc : Type} [TopologicalSpace Nc] [ChartedSpace E3 Nc]
  {A : Set M}

theorem CircleSoulCoreSublevel.frontier_standard_param (hA : IsClosed A)
    (h : CircleSoulCoreSublevel Nc A) :
    ∃ e : Torus → M, IsSmoothEmbedding torusModel I3 ∞ e ∧ range e = frontier A := by
  obtain ⟨F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, hd, T₀, hT₀, Ψ, hAs, hΨA, Φ, hΦ⟩ := h
  let := discCoreChartedSpace D hd T₀ hT₀
  have hu : Continuous fun y : Nc => ‖(D.symm y).2‖ :=
    continuous_discCoreRadius D
  have hcl : IsClosed (Ψ '' A) := by
    rw [hΨA]
    exact isClosed_le hu continuous_const
  have hfr : frontier (Ψ '' A) = {y : Nc | ‖(D.symm y).2‖ = T₀} := by
    rw [hΨA]
    exact Operator.frontier_discCore_eq D.toHomeomorph hu hT₀
  obtain ⟨hs, hsinj, hds⟩ := collar_boundary_param DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCollar.{0}
    DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCollar_source.{0}
  let j : Torus → Nc := fun t => (Φ (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCollar.{0} (t, halfZero))).val
  have hval := discCore_inclusion_contMDiff D hd T₀ hT₀
  have hj : ContMDiff torusModel I3 ∞ j := hval.comp (Φ.contMDiff.comp hs)
  have hjinj : Injective j := Subtype.val_injective.comp (Φ.injective.comp hsinj)
  have hdj : ∀ t, Injective (mfderiv torusModel I3 j t) := fun t =>
    DifferentialGeometry.Geometry.Manifold.mfderiv_comp_injective
      (f := fun t => Φ (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCollar.{0} (t, halfZero)))
      (g := Subtype.val) ((Φ.contMDiff.comp hs).mdifferentiableAt (by simp))
      (hval.mdifferentiableAt (by simp))
      (DifferentialGeometry.Geometry.Manifold.mfderiv_comp_injective
        (hs.mdifferentiableAt (by simp))
        (Φ.contMDiff.mdifferentiableAt (by simp)) (hds t)
        (Φ.mfderiv_injective _))
      (discCore_val_mfderiv_injective D hd T₀ hT₀ _)
  have hrange : range j = {y : Nc | ‖(D.symm y).2‖ = T₀} := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact (hΦ (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCollar.{0} (t, halfZero))).mp
        (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.cliffordHeight_cliffordTorusPoint t)
    · intro hy
      have hy' : ‖(D.symm y).2‖ ≤ T₀ := le_of_eq hy
      have hz := (hΦ (Φ.symm ⟨y, hy'⟩)).mpr (by rw [Φ.apply_symm_apply]; exact hy)
      obtain ⟨t, ht⟩ := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.exists_cliffordTorusPoint_eq hz
      refine ⟨t, ?_⟩
      change (Φ (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.cliffordTorusPoint t)).val = y
      rw [ht, Φ.apply_symm_apply]
  exact DifferentialGeometry.Topology.Manifold.exists_isSmoothEmbedding_frontier_of_level Ψ hA hAs
    hcl j hj hjinj hdj (hrange.trans hfr.symm)

theorem KleinSoulCoreSublevel.frontier_standard_param (hA : IsClosed A)
    (h : KleinSoulCoreSublevel Nc A) :
    ∃ e : Torus → M, IsSmoothEmbedding torusModel I3 ∞ e ∧ range e = frontier A := by
  obtain ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, hd, T₀, hT₀,
    Ψ, hAs, hΨA, Φ, hΦ⟩ := h
  let := discCoreChartedSpace D hd T₀ hT₀
  have hu : Continuous fun y : Nc => ‖(D.symm y).2‖ :=
    continuous_discCoreRadius D
  have hcl : IsClosed (Ψ '' A) := by
    rw [hΨA]
    exact isClosed_le hu continuous_const
  have hfr : frontier (Ψ '' A) = {y : Nc | ‖(D.symm y).2‖ = T₀} := by
    rw [hΨA]
    exact Operator.frontier_discCore_eq D.toHomeomorph hu hT₀
  obtain ⟨hs, hsinj, hds⟩ := collar_boundary_param DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusExternalCollar.{0}
    DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusExternalCollar_source.{0}
  let j : Torus → Nc := fun t => (Φ.symm (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusExternalCollar.{0} (t, halfZero))).val
  have hval := discCore_inclusion_contMDiff D hd T₀ hT₀
  have hj : ContMDiff torusModel I3 ∞ j := hval.comp (Φ.symm.contMDiff.comp hs)
  have hjinj : Injective j := Subtype.val_injective.comp (Φ.symm.injective.comp hsinj)
  have hdj : ∀ t, Injective (mfderiv torusModel I3 j t) := fun t =>
    DifferentialGeometry.Geometry.Manifold.mfderiv_comp_injective
      (f := fun t => Φ.symm (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusExternalCollar.{0} (t, halfZero)))
      (g := Subtype.val) ((Φ.symm.contMDiff.comp hs).mdifferentiableAt (by simp))
      (hval.mdifferentiableAt (by simp))
      (DifferentialGeometry.Geometry.Manifold.mfderiv_comp_injective
        (hs.mdifferentiableAt (by simp))
        (Φ.symm.contMDiff.mdifferentiableAt (by simp)) (hds t)
        (Φ.symm.mfderiv_injective _))
      (discCore_val_mfderiv_injective D hd T₀ hT₀ _)
  have hbd : ∀ w : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleSet.{0},
      DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleFunction w.val = 0 ↔
        ∃ t, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusExternalCollar.{0} (t, halfZero) = w := fun w => by
    rw [← DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.isBoundaryPoint_iff_external, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleSet_isBoundaryPoint_iff]
  have hrange : range j = {y : Nc | ‖(D.symm y).2‖ = T₀} := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      refine (hΦ (Φ.symm (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusExternalCollar.{0} (t, halfZero)))).mpr ?_
      rw [Φ.apply_symm_apply]
      exact (hbd _).mpr ⟨t, rfl⟩
    · intro hy
      have hy' : ‖(D.symm y).2‖ ≤ T₀ := le_of_eq hy
      obtain ⟨t, ht⟩ := (hbd (Φ ⟨y, hy'⟩)).mp ((hΦ ⟨y, hy'⟩).mp hy)
      refine ⟨t, ?_⟩
      change (Φ.symm (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusExternalCollar.{0} (t, halfZero))).val = y
      rw [ht, Φ.symm_apply_apply]
  exact DifferentialGeometry.Topology.Manifold.exists_isSmoothEmbedding_frontier_of_level Ψ hA hAs
    hcl j hj hjinj hdj (hrange.trans hfr.symm)

end Tori

section Projective

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M] [T2Space M]
  {Nc : Type} [TopologicalSpace Nc] [ChartedSpace E3 Nc]
  {A : Set M}

private theorem embedding_lift_properties_ZSP35 {S X Y : Type*}
    [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) {c : S → Y} (hc : Continuous c)
    (hcr : ∀ x, c x ∈ range f) :
    let g : S → X := fun x => hf.toHomeomorph.symm ⟨c x, hcr x⟩
    f ∘ g = c ∧ Continuous g := by
  refine ⟨?_, hf.toHomeomorph.symm.continuous.comp (hc.subtype_mk hcr)⟩
  funext x
  exact congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨c x, hcr x⟩)

theorem ProjectiveSoulCoreSublevel.frontier_standard_param (hA : IsClosed A)
    (h : ProjectiveSoulCoreSublevel Nc A) :
    ∃ e : Metric.sphere (0 : E3) 1 → M, IsSmoothEmbedding (𝓡 2) I3 ∞ e ∧ range e = frontier A := by
  obtain ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, hd, T₀, hT₀,
    Ψ, hAs, hΨA, cb, f, hf, hrange, hiff⟩ := h
  let := discCoreChartedSpace D hd T₀ hT₀
  have hu : Continuous fun y : Nc => ‖(D.symm y).2‖ :=
    continuous_discCoreRadius D
  have hcl : IsClosed (Ψ '' A) := by
    rw [hΨA]
    exact isClosed_le hu continuous_const
  have hfr : frontier (Ψ '' A) = {y : Nc | ‖(D.symm y).2‖ = T₀} := by
    rw [hΨA]
    exact Operator.frontier_discCore_eq D.toHomeomorph hu hT₀
  have hsph : Metric.sphere (0 : E3) 1 ⊆ cb.chart.source := fun x hx =>
    cb.closedBall_subset_source (by
      rw [mem_closedBall, dist_zero_right]
      rw [mem_sphere_zero_iff_norm] at hx
      linarith)
  let c : Metric.sphere (0 : E3) 1 → projectiveThreeSpaceLift.{0}.Carrier := fun x => cb.chart x.val
  have hc : ContMDiff (𝓡 2) (𝓡 3) ∞ c :=
    cb.chart.contMDiffOn.comp_contMDiff contMDiff_coe_sphere (fun x => hsph x.2)
  have hdc : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) c x) := fun x =>
    DifferentialGeometry.Geometry.Manifold.mfderiv_comp_injective
      (f := ((↑) : Metric.sphere (0 : E3) 1 → E3)) (g := cb.chart)
      ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp))
      ((cb.chart.contMDiffOn_toFun.contMDiffAt
        (cb.chart.open_source.mem_nhds (hsph x.2))).mdifferentiableAt (by simp))
      (sphereTwo_val_mfderiv_injective x)
      (DifferentialGeometry.Topology.PartialDiffeomorph.partialDiffeomorph_mfderiv_injective cb.chart (hsph x.2))
  have hcr : ∀ x, c x ∈ range f := fun x => by
    rw [hrange]
    rintro ⟨y, hy, hyx⟩
    have hyx' := cb.chart.toOpenPartialHomeomorph.injOn (cb.ball_subset_source hy) (hsph x.2) hyx
    rw [mem_ball_zero_iff] at hy
    have hx := mem_sphere_zero_iff_norm.mp x.2
    rw [hyx'] at hy
    linarith
  let g : Metric.sphere (0 : E3) 1 → {y : Nc // ‖(D.symm y).2‖ ≤ T₀} := fun x =>
    hf.isEmbedding.toHomeomorph.symm ⟨c x, hcr x⟩
  obtain ⟨hfg, hgc⟩ : f ∘ g = c ∧ Continuous g :=
    embedding_lift_properties_ZSP35 hf.isEmbedding hc.continuous hcr
  have hg : ContMDiff (𝓡 2) (morseModelWithCornersHalfSpace 2) ∞ g :=
    (ContMDiff.iff_comp_isImmersion hf.isImmersion).mpr ⟨hgc, hfg ▸ hc⟩
  have hginj : Injective g := fun x y hxy => by
    have h1 := congrArg f hxy
    change (f ∘ g) x = (f ∘ g) y at h1
    rw [hfg] at h1
    exact Subtype.ext (cb.chart.toOpenPartialHomeomorph.injOn (hsph x.2) (hsph y.2) h1)
  have hdg : ∀ x, Injective (mfderiv (𝓡 2) (morseModelWithCornersHalfSpace 2) g x) := fun x =>
    DifferentialGeometry.Topology.Manifold.mfderiv_injective_of_comp_eq_of_injective
      (f := g) (g := f) (x := x) (hg.mdifferentiableAt (by simp))
      (hf.contMDiff.mdifferentiableAt (by simp)) Filter.EventuallyEq.rfl
      (by rw [hfg]; exact hdc x)
  let j : Metric.sphere (0 : E3) 1 → Nc := fun x => (g x).val
  have hval := discCore_inclusion_contMDiff D hd T₀ hT₀
  have hj : ContMDiff (𝓡 2) I3 ∞ j := hval.comp hg
  have hjinj : Injective j := Subtype.val_injective.comp hginj
  have hdj : ∀ x, Injective (mfderiv (𝓡 2) I3 j x) := fun x =>
    DifferentialGeometry.Geometry.Manifold.mfderiv_comp_injective
      (f := g) (g := Subtype.val) (hg.mdifferentiableAt (by simp))
      (hval.mdifferentiableAt (by simp)) (hdg x)
      (discCore_val_mfderiv_injective D hd T₀ hT₀ _)
  have hrange' : range j = {y : Nc | ‖(D.symm y).2‖ = T₀} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine (hiff (g x)).mp ?_
      change (f ∘ g) x ∈ _
      rw [hfg]
      exact ⟨x.val, x.2, rfl⟩
    · intro hy
      have hy' : ‖(D.symm y).2‖ ≤ T₀ := le_of_eq hy
      obtain ⟨x, hx, hxy⟩ := (hiff ⟨y, hy'⟩).mpr hy
      refine ⟨⟨x, hx⟩, ?_⟩
      have h1 : f (g ⟨x, hx⟩) = f ⟨y, hy'⟩ := by
        change (f ∘ g) ⟨x, hx⟩ = _
        rw [hfg]
        exact hxy
      exact congrArg Subtype.val (hf.isEmbedding.injective h1)
  exact DifferentialGeometry.Topology.Manifold.exists_isSmoothEmbedding_frontier_of_level Ψ hA hAs
    hcl j hj hjinj hdj (hrange'.trans hfr.symm)

end Projective

section Summary

open DifferentialGeometry.Topology.ThreeManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M] [T2Space M]
  {Nc : Type} [TopologicalSpace Nc] [ChartedSpace E3 Nc] {A : Set M}

omit [IsManifold I3 ∞ M] [T2Space M] in
theorem closureSphere_param_of_sphere {e : Metric.sphere (0 : E3) 1 → M}
    (he : IsSmoothEmbedding (𝓡 2) I3 ∞ e) :
    IsSmoothEmbedding (𝓡 2) I3 ∞
        (e ∘ (DifferentialGeometry.Topology.uliftDiffeomorph.{0, 0} (𝓡 2)
          (Metric.sphere (0 : E3) 1)).symm) ∧
      range (e ∘ (DifferentialGeometry.Topology.uliftDiffeomorph.{0, 0} (𝓡 2)
          (Metric.sphere (0 : E3) 1)).symm) = range e :=
  ⟨DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_precomp e he _,
    (DifferentialGeometry.Topology.uliftDiffeomorph.{0, 0} (𝓡 2)
      (Metric.sphere (0 : E3) 1)).symm.surjective.range_comp e⟩

theorem zero_sublevel_frontier_standard_param {oM : ManifoldOrientation I3 M 3}
    (hA : IsClosed A)
    (h : CompactModelSublevel oM Nc A ∨ PointSoulCoreSublevel Nc A ∨ CircleSoulCoreSublevel Nc A ∨
      ProjectiveSoulCoreSublevel Nc A ∨ KleinSoulCoreSublevel Nc A) :
    (A = univ ∧ frontier A = ∅) ∨
    (∃ e : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0} → M,
      IsSmoothEmbedding (𝓡 2) I3 ∞ e ∧ range e = frontier A) ∨
    (∃ e : Torus → M, IsSmoothEmbedding torusModel I3 ∞ e ∧ range e = frontier A) := by
  rcases h with h | h | h | h | h
  · exact Or.inl ⟨h.1, h.frontier_eq_empty⟩
  · obtain ⟨e, he, hr⟩ := h.frontier_standard_param hA
    obtain ⟨he', hr'⟩ := closureSphere_param_of_sphere he
    exact Or.inr (Or.inl ⟨_, he', hr'.trans hr⟩)
  · exact Or.inr (Or.inr (h.frontier_standard_param hA))
  · obtain ⟨e, he, hr⟩ := h.frontier_standard_param hA
    obtain ⟨he', hr'⟩ := closureSphere_param_of_sphere he
    exact Or.inr (Or.inl ⟨_, he', hr'.trans hr⟩)
  · exact Or.inr (Or.inr (h.frontier_standard_param hA))

end Summary

end DifferentialGeometry.Geometry.Collapse
