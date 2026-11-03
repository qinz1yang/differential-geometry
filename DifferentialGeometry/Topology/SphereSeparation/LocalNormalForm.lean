module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Topology.SphereSeparation.StandardSphere
public import DifferentialGeometry.Topology.Manifold.EmbeddedHypersurface.NormalHalves

@[expose] public section

set_option autoImplicit false

open Function Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.SphereSeparation

variable {N : Type*} [TopologicalSpace N]

theorem isCompact_range_sphereTwo_of_continuous
    {e : SphereTwo → N} (he : Continuous e) :
    IsCompact (Set.range e) :=
  isCompact_range he

theorem isCompact_range_sphereTwo_of_isSmoothEmbedding
    [ChartedSpace EuclideanThree N] {e : SphereTwo → N}
    (he : Manifold.IsSmoothEmbedding (𝓡 2)
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e) :
    IsCompact (Set.range e) :=
  isCompact_range_sphereTwo_of_continuous he.contMDiff.continuous

theorem isClosed_range_sphereTwo_of_isSmoothEmbedding
    [ChartedSpace EuclideanThree N] [T2Space N] {e : SphereTwo → N}
    (he : Manifold.IsSmoothEmbedding (𝓡 2)
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e) :
    IsClosed (Set.range e) :=
  (isCompact_range_sphereTwo_of_isSmoothEmbedding he).isClosed

theorem isImmersionAtOfComplement_real_of_isSmoothEmbedding
    [ChartedSpace EuclideanThree N] {e : SphereTwo → N}
    (he : Manifold.IsSmoothEmbedding (𝓡 2)
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (x : SphereTwo) :
    Manifold.IsImmersionAtOfComplement ℝ (𝓡 2)
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e x := by
  let h := he.isImmersion.isImmersionAt x
  let hc := h.isImmersionAtOfComplement_complement
  let inclusion : h.complement →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) × h.complement :=
    LinearMap.inr ℝ _ _
  let linearInclusion : h.complement →ₗ[ℝ] EuclideanThree :=
    hc.equiv.toLinearEquiv.toLinearMap.comp inclusion
  let _ : FiniteDimensional ℝ h.complement :=
    FiniteDimensional.of_injective linearInclusion
      (hc.equiv.injective.comp LinearMap.inr_injective)
  have heq := hc.equiv.toLinearEquiv.finrank_eq
  simp only [Module.finrank_prod, finrank_euclideanSpace_fin] at heq
  have hdim : Module.finrank ℝ h.complement = 1 := by omega
  exact hc.trans_F
    (ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim))

theorem writtenInCharts_sphereTwo
    {e : SphereTwo → N} {x : SphereTwo}
    [ChartedSpace EuclideanThree N]
    (h : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2)
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e x) :
    Set.EqOn
      ((h.codChart : N → EuclideanThree) ∘ e ∘
        (h.domChart.symm : EuclideanSpace ℝ (Fin 2) → SphereTwo))
      (h.equiv ∘ fun z ↦ (z, 0)) h.domChart.target := by
  simpa [OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm] using h.writtenInCharts

structure EmbeddedSphereNormalChart
    [ChartedSpace EuclideanThree N] (e : SphereTwo → N) (x : SphereTwo) where
  normalForm : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2)
    (modelWithCornersSelf ℝ EuclideanThree) ∞ e x
  neighborhood : Set N
  isOpen_neighborhood : IsOpen neighborhood
  image_mem_neighborhood : e x ∈ neighborhood
  neighborhood_subset_codChart_source :
    neighborhood ⊆ normalForm.codChart.source
  tangent_mem_domChart_target : ∀ y ∈ neighborhood,
    (normalForm.equiv.symm (normalForm.codChart y)).1 ∈
      normalForm.domChart.target
  neighborhood_inter_range_subset_image :
    neighborhood ∩ Set.range e ⊆ e '' normalForm.domChart.source

noncomputable def toEmbeddedSphereNormalChart
    [ChartedSpace EuclideanThree N] {e : SphereTwo → N} {x : SphereTwo}
    (c : DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart
      (m := 2) e x) :
    EmbeddedSphereNormalChart e x where
  normalForm := c.normalForm
  neighborhood := c.neighborhood
  isOpen_neighborhood := c.isOpen_neighborhood
  image_mem_neighborhood := c.image_mem_neighborhood
  neighborhood_subset_codChart_source := c.neighborhood_subset_codChart_source
  tangent_mem_domChart_target := c.tangent_mem_domChart_target
  neighborhood_inter_range_subset_image := c.neighborhood_inter_range_subset_image

private noncomputable def toGeneralChart
    [ChartedSpace EuclideanThree N] {e : SphereTwo → N} {x : SphereTwo}
    (c : EmbeddedSphereNormalChart e x) :
    DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart
      (m := 2) e x where
  normalForm := c.normalForm
  neighborhood := c.neighborhood
  isOpen_neighborhood := c.isOpen_neighborhood
  image_mem_neighborhood := c.image_mem_neighborhood
  neighborhood_subset_codChart_source := c.neighborhood_subset_codChart_source
  tangent_mem_domChart_target := c.tangent_mem_domChart_target
  neighborhood_inter_range_subset_image := c.neighborhood_inter_range_subset_image

theorem embeddedSphereNormalChart_nonempty_of_isImmersionAtOfComplement
    [ChartedSpace EuclideanThree N] {e : SphereTwo → N} {x : SphereTwo}
    (he : _root_.Topology.IsEmbedding e)
    (h : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡 3) ∞ e x) :
    Nonempty (EmbeddedSphereNormalChart e x) := by
  obtain ⟨c⟩ :=
    DifferentialGeometry.Manifold.EmbeddedHypersurface.exists_normalChart_of_isImmersionAtOfComplement
      (m := 2) (x := x) he h
  exact ⟨toEmbeddedSphereNormalChart c⟩

theorem embeddedSphereNormalChart_nonempty
    [ChartedSpace EuclideanThree N] {e : SphereTwo → N}
    (he : Manifold.IsSmoothEmbedding (𝓡 2)
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (x : SphereTwo) : Nonempty (EmbeddedSphereNormalChart e x) :=
  embeddedSphereNormalChart_nonempty_of_isImmersionAtOfComplement he.isEmbedding
    (isImmersionAtOfComplement_real_of_isSmoothEmbedding he x)

namespace EmbeddedSphereNormalChart

variable [ChartedSpace EuclideanThree N] {e : SphereTwo → N}
  {x : SphereTwo}

noncomputable def normalCoordinate
    (c : EmbeddedSphereNormalChart e x) (y : N) : ℝ :=
  (c.normalForm.equiv.symm (c.normalForm.codChart y)).2

noncomputable def positiveHalf (c : EmbeddedSphereNormalChart e x) : Set N :=
  c.neighborhood ∩ {y | 0 < c.normalCoordinate y}

noncomputable def negativeHalf (c : EmbeddedSphereNormalChart e x) : Set N :=
  c.neighborhood ∩ {y | c.normalCoordinate y < 0}

theorem normalCoordinate_eq_zero_iff
    (c : EmbeddedSphereNormalChart e x) {y : N}
    (hy : y ∈ c.neighborhood) :
    c.normalCoordinate y = 0 ↔ y ∈ Set.range e := by
  constructor
  · intro hyZero
    let z : EuclideanSpace ℝ (Fin 2) :=
      (c.normalForm.equiv.symm (c.normalForm.codChart y)).1
    let m : SphereTwo := c.normalForm.domChart.symm z
    have hzTarget : z ∈ c.normalForm.domChart.target :=
      c.tangent_mem_domChart_target y hy
    have hmSource : m ∈ c.normalForm.domChart.source :=
      c.normalForm.domChart.map_target hzTarget
    have hnormal := writtenInCharts_sphereTwo c.normalForm hzTarget
    have hnormal' : c.normalForm.codChart (e m) =
        c.normalForm.equiv (z, 0) := by
      simpa [m, Function.comp_apply] using hnormal
    have hcoord : c.normalForm.codChart (e m) = c.normalForm.codChart y := by
      rw [hnormal']
      rw [← hyZero]
      exact c.normalForm.equiv.apply_symm_apply _
    have hemSource : e m ∈ c.normalForm.codChart.source :=
      c.normalForm.source_subset_preimage_source hmSource
    have hySource : y ∈ c.normalForm.codChart.source :=
      c.neighborhood_subset_codChart_source hy
    exact ⟨m, c.normalForm.codChart.injOn hemSource hySource hcoord⟩
  · intro hyRange
    have hyLocal : y ∈ e '' c.normalForm.domChart.source := by
      exact c.neighborhood_inter_range_subset_image ⟨hy, hyRange⟩
    rcases hyLocal with ⟨m, hmSource, rfl⟩
    have hzTarget := c.normalForm.domChart.map_source hmSource
    have hnormal := writtenInCharts_sphereTwo c.normalForm hzTarget
    have hnormal' : c.normalForm.codChart (e m) =
        c.normalForm.equiv (c.normalForm.domChart m, 0) := by
      simpa [Function.comp_apply,
        c.normalForm.domChart.left_inv hmSource] using hnormal
    change (c.normalForm.equiv.symm
      (c.normalForm.codChart (e m))).2 = 0
    rw [hnormal', c.normalForm.equiv.symm_apply_apply]

theorem isOpen_positiveHalf (c : EmbeddedSphereNormalChart e x) :
    IsOpen c.positiveHalf := by
  let P : Set EuclideanThree :=
    {z | 0 < (c.normalForm.equiv.symm z).2}
  have hP : IsOpen P :=
    isOpen_lt continuous_const c.normalForm.equiv.symm.continuous.snd
  have hopen : IsOpen
      (c.normalForm.codChart.source ∩
        c.normalForm.codChart ⁻¹' P) :=
    c.normalForm.codChart.isOpen_inter_preimage hP
  have heq : c.positiveHalf = c.neighborhood ∩
      (c.normalForm.codChart.source ∩
        c.normalForm.codChart ⁻¹' P) := by
    ext y
    simp only [positiveHalf, normalCoordinate, mem_inter_iff,
      mem_ofPred_eq, mem_preimage, P]
    constructor
    · rintro ⟨hy, hpos⟩
      exact ⟨hy, c.neighborhood_subset_codChart_source hy, hpos⟩
    · rintro ⟨hy, _, hpos⟩
      exact ⟨hy, hpos⟩
  rw [heq]
  exact c.isOpen_neighborhood.inter hopen

theorem isOpen_negativeHalf (c : EmbeddedSphereNormalChart e x) :
    IsOpen c.negativeHalf := by
  let P : Set EuclideanThree :=
    {z | (c.normalForm.equiv.symm z).2 < 0}
  have hP : IsOpen P :=
    isOpen_lt c.normalForm.equiv.symm.continuous.snd continuous_const
  have hopen : IsOpen
      (c.normalForm.codChart.source ∩
        c.normalForm.codChart ⁻¹' P) :=
    c.normalForm.codChart.isOpen_inter_preimage hP
  have heq : c.negativeHalf = c.neighborhood ∩
      (c.normalForm.codChart.source ∩
        c.normalForm.codChart ⁻¹' P) := by
    ext y
    simp only [negativeHalf, normalCoordinate, mem_inter_iff,
      mem_ofPred_eq, mem_preimage, P]
    constructor
    · rintro ⟨hy, hneg⟩
      exact ⟨hy, c.neighborhood_subset_codChart_source hy, hneg⟩
    · rintro ⟨hy, _, hneg⟩
      exact ⟨hy, hneg⟩
  rw [heq]
  exact c.isOpen_neighborhood.inter hopen

theorem disjoint_positiveHalf_negativeHalf
    (c : EmbeddedSphereNormalChart e x) :
    Disjoint c.positiveHalf c.negativeHalf := by
  rw [Set.disjoint_left]
  rintro y ⟨_, hyPos⟩ ⟨_, hyNeg⟩
  change 0 < c.normalCoordinate y at hyPos
  change c.normalCoordinate y < 0 at hyNeg
  exact (not_lt_of_ge hyPos.le) hyNeg

theorem positiveHalf_subset_compl_range
    (c : EmbeddedSphereNormalChart e x) :
    c.positiveHalf ⊆ (Set.range e)ᶜ := by
  rintro y ⟨hy, hyPos⟩ hyRange
  change 0 < c.normalCoordinate y at hyPos
  rw [(c.normalCoordinate_eq_zero_iff hy).2 hyRange] at hyPos
  exact lt_irrefl 0 hyPos

theorem negativeHalf_subset_compl_range
    (c : EmbeddedSphereNormalChart e x) :
    c.negativeHalf ⊆ (Set.range e)ᶜ := by
  rintro y ⟨hy, hyNeg⟩ hyRange
  change c.normalCoordinate y < 0 at hyNeg
  rw [(c.normalCoordinate_eq_zero_iff hy).2 hyRange] at hyNeg
  exact lt_irrefl 0 hyNeg

theorem neighborhood_eq_halves_union_sphere
    (c : EmbeddedSphereNormalChart e x) :
    c.neighborhood =
      c.positiveHalf ∪ (c.neighborhood ∩ Set.range e) ∪ c.negativeHalf := by
  ext y
  constructor
  · intro hy
    rcases lt_trichotomy (c.normalCoordinate y) 0 with hneg | hzero | hpos
    · exact Or.inr ⟨hy, hneg⟩
    · exact Or.inl (Or.inr ⟨hy, (c.normalCoordinate_eq_zero_iff hy).1 hzero⟩)
    · exact Or.inl (Or.inl ⟨hy, hpos⟩)
  · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy

theorem neighborhood_diff_range_eq_halves
    (c : EmbeddedSphereNormalChart e x) :
    c.neighborhood \ Set.range e = c.positiveHalf ∪ c.negativeHalf := by
  ext y
  constructor
  · rintro ⟨hy, hyRange⟩
    rcases lt_trichotomy (c.normalCoordinate y) 0 with hneg | hzero | hpos
    · exact Or.inr ⟨hy, hneg⟩
    · exact False.elim
        (hyRange ((c.normalCoordinate_eq_zero_iff hy).1 hzero))
    · exact Or.inl ⟨hy, hpos⟩
  · rintro (⟨hy, hpos⟩ | ⟨hy, hneg⟩)
    · exact ⟨hy, fun hyRange ↦
        (c.positiveHalf_subset_compl_range ⟨hy, hpos⟩) hyRange⟩
    · exact ⟨hy, fun hyRange ↦
        (c.negativeHalf_subset_compl_range ⟨hy, hneg⟩) hyRange⟩

theorem subset_positiveHalf_or_subset_negativeHalf
    (c : EmbeddedSphereNormalChart e x) {C : Set N}
    (hC : IsPreconnected C)
    (hCsub : C ⊆ c.neighborhood \ Set.range e) :
    C ⊆ c.positiveHalf ∨ C ⊆ c.negativeHalf := by
  apply hC.subset_or_subset c.isOpen_positiveHalf c.isOpen_negativeHalf
    c.disjoint_positiveHalf_negativeHalf
  rw [← c.neighborhood_diff_range_eq_halves]
  exact hCsub

theorem isConnected_positiveHalf_of_neighborhood_eq_chart_symm_ball
    (c : EmbeddedSphereNormalChart e x) (ε : ℝ) (hε : 0 < ε)
    (hballTarget : Metric.ball (c.normalForm.codChart (e x)) ε ⊆
      c.normalForm.codChart.target)
    (hneigh : c.neighborhood = c.normalForm.codChart.symm ''
      Metric.ball (c.normalForm.codChart (e x)) ε) :
    IsConnected c.positiveHalf := by
  have h :=
    DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart.isConnected_positiveHalf_of_neighborhood_eq_chart_symm_ball
      (toGeneralChart c) ε hε (by simpa [toGeneralChart] using hballTarget)
      (by simpa [toGeneralChart] using hneigh)
  simpa [toGeneralChart, positiveHalf, normalCoordinate,
    DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart.positiveHalf,
    DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart.normalCoordinate]
    using h

theorem isConnected_negativeHalf_of_neighborhood_eq_chart_symm_ball
    (c : EmbeddedSphereNormalChart e x) (ε : ℝ) (hε : 0 < ε)
    (hballTarget : Metric.ball (c.normalForm.codChart (e x)) ε ⊆
      c.normalForm.codChart.target)
    (hneigh : c.neighborhood = c.normalForm.codChart.symm ''
      Metric.ball (c.normalForm.codChart (e x)) ε) :
    IsConnected c.negativeHalf := by
  have h :=
    DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart.isConnected_negativeHalf_of_neighborhood_eq_chart_symm_ball
      (toGeneralChart c) ε hε (by simpa [toGeneralChart] using hballTarget)
      (by simpa [toGeneralChart] using hneigh)
  simpa [toGeneralChart, negativeHalf, normalCoordinate,
    DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart.negativeHalf,
    DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart.normalCoordinate]
    using h

end EmbeddedSphereNormalChart

theorem exists_embeddedSphereNormalChart_connected_halves
    [ChartedSpace EuclideanThree N] {e : SphereTwo → N}
    (he : Manifold.IsSmoothEmbedding (𝓡 2)
      (modelWithCornersSelf ℝ EuclideanThree) ∞ e)
    (x : SphereTwo) :
    ∃ c : EmbeddedSphereNormalChart e x,
      IsConnected c.positiveHalf ∧ IsConnected c.negativeHalf := by
  obtain ⟨c₀⟩ :=
    DifferentialGeometry.Manifold.EmbeddedHypersurface.nonempty_normalChart_of_isSmoothEmbedding
      (m := 2) (x := x) he
  obtain ⟨c, hpos, hneg, _⟩ :=
    c₀.exists_connectedHalves_subset (x := x) (O := Set.univ) isOpen_univ (mem_univ _)
  refine ⟨toEmbeddedSphereNormalChart c, ?_, ?_⟩
  · simpa [toEmbeddedSphereNormalChart, EmbeddedSphereNormalChart.positiveHalf,
      EmbeddedSphereNormalChart.normalCoordinate,
      DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart.positiveHalf,
      DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart.normalCoordinate]
    using hpos
  · simpa [toEmbeddedSphereNormalChart, EmbeddedSphereNormalChart.negativeHalf,
      EmbeddedSphereNormalChart.normalCoordinate,
      DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart.negativeHalf,
      DifferentialGeometry.Manifold.EmbeddedHypersurface.EmbeddedHypersurfaceNormalChart.normalCoordinate]
    using hneg

end DifferentialGeometry.Topology.SphereSeparation
