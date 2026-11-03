module

public import DifferentialGeometry.Topology.Manifold.CodimensionOneImmersion

@[expose] public section

set_option autoImplicit false

open Function Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace DifferentialGeometry.Manifold.EmbeddedHypersurface

variable {m : ℕ} {N M : Type*}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
  {e : N → M}

structure EmbeddedHypersurfaceNormalChart (e : N → M) (x : N) where
  normalForm : Manifold.IsImmersionAtOfComplement ℝ (𝓡 m) (𝓡 (m + 1)) ∞ e x
  neighborhood : Set M
  isOpen_neighborhood : IsOpen neighborhood
  image_mem_neighborhood : e x ∈ neighborhood
  neighborhood_subset_codChart_source : neighborhood ⊆ normalForm.codChart.source
  tangent_mem_domChart_target : ∀ y ∈ neighborhood,
    (normalForm.equiv.symm (normalForm.codChart y)).1 ∈ normalForm.domChart.target
  neighborhood_inter_range_subset_image :
    neighborhood ∩ Set.range e ⊆ e '' normalForm.domChart.source



private theorem mfderiv_continuousLinearMap
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (z : E) :
    mfderiv (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F)
      (fun z => L z) z = L := by
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  ext v
  rfl

theorem writtenInCharts_eq
    {x : N} (h : Manifold.IsImmersionAtOfComplement ℝ (𝓡 m) (𝓡 (m + 1)) ∞ e x) :
    Set.EqOn
      ((h.codChart : M → EuclideanSpace ℝ (Fin (m + 1))) ∘ e ∘
        (h.domChart.symm : EuclideanSpace ℝ (Fin m) → N))
      (h.equiv ∘ fun z => (z, 0)) h.domChart.target := by
  simpa [OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm] using h.writtenInCharts

theorem exists_normalChart_of_isImmersionAtOfComplement
    {x : N} (he : _root_.Topology.IsEmbedding e)
    (h : Manifold.IsImmersionAtOfComplement ℝ (𝓡 m) (𝓡 (m + 1)) ∞ e x) :
    Nonempty (EmbeddedHypersurfaceNormalChart (m := m) e x) := by
  classical
  obtain ⟨W, hWopen, himage⟩ :=
    he.isInducing.image_eq_isOpen_inter_range
      h.domChart.open_source
  let strip : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    h.equiv '' (h.domChart.target ×ˢ (Set.univ : Set ℝ))
  have hstripOpen : IsOpen strip := by
    exact h.equiv.toHomeomorph.isOpen_image.2
      (h.domChart.open_target.prod isOpen_univ)
  let O : Set M := W ∩
    (h.codChart.source ∩ h.codChart ⁻¹' strip)
  have hOopen : IsOpen O := by
    exact hWopen.inter (h.codChart.isOpen_inter_preimage hstripOpen)
  have hxImage : e x ∈ W ∩ Set.range e := by
    rw [← himage]
    exact ⟨x, h.mem_domChart_source, rfl⟩
  have hxTarget := h.domChart.map_source h.mem_domChart_source
  have hxNormal := writtenInCharts_eq h hxTarget
  have hxNormal' : h.codChart (e x) =
      h.equiv (h.domChart x, 0) := by
    simpa [Function.comp_apply,
      h.domChart.left_inv h.mem_domChart_source] using hxNormal
  have hxStrip : h.codChart (e x) ∈ strip := by
    refine ⟨(h.domChart x, 0), ⟨hxTarget, Set.mem_univ 0⟩, ?_⟩
    exact hxNormal'.symm
  have hxO : e x ∈ O :=
    ⟨hxImage.1, h.mem_codChart_source, hxStrip⟩
  have hOsource : O ⊆ h.codChart.source := by
    intro y hy
    exact hy.2.1
  have hOtangent : ∀ y ∈ O,
      (h.equiv.symm (h.codChart y)).1 ∈ h.domChart.target := by
    intro y hy
    rcases hy.2.2 with ⟨zr, hzr, hzrEq⟩
    rcases zr with ⟨z, r⟩
    have hz : z ∈ h.domChart.target := hzr.1
    rw [← hzrEq, h.equiv.symm_apply_apply]
    exact hz
  have hOrange : O ∩ Set.range e = e '' h.domChart.source := by
    apply Set.Subset.antisymm
    · intro y hy
      rw [himage]
      exact ⟨hy.1.1, hy.2⟩
    · rintro y ⟨n, hn, rfl⟩
      have hem : e n ∈ W ∩ Set.range e := by
        rw [← himage]
        exact ⟨n, hn, rfl⟩
      have hnTarget := h.domChart.map_source hn
      have hnNormal := writtenInCharts_eq h hnTarget
      have hnNormal' : h.codChart (e n) =
          h.equiv (h.domChart n, 0) := by
        simpa [Function.comp_apply,
          h.domChart.left_inv hn] using hnNormal
      have hnStrip : h.codChart (e n) ∈ strip := by
        refine ⟨(h.domChart n, 0), ⟨hnTarget, Set.mem_univ 0⟩, ?_⟩
        exact hnNormal'.symm
      exact ⟨⟨hem.1, h.source_subset_preimage_source hn, hnStrip⟩, hem.2⟩
  exact ⟨{
    normalForm := h
    neighborhood := O
    isOpen_neighborhood := hOopen
    image_mem_neighborhood := hxO
    neighborhood_subset_codChart_source := hOsource
    tangent_mem_domChart_target := hOtangent
    neighborhood_inter_range_subset_image := hOrange.subset
  }⟩

theorem nonempty_normalChart_of_isSmoothEmbedding
    {x : N} (he : Manifold.IsSmoothEmbedding (𝓡 m) (𝓡 (m + 1)) ∞ e) :
    Nonempty (EmbeddedHypersurfaceNormalChart (m := m) e x) := by
  let _ : Nonempty N := ⟨x⟩
  have hx : Manifold.IsImmersionAtOfComplement ℝ (𝓡 m) (𝓡 (m + 1)) ∞ e x :=
    (DifferentialGeometry.Topology.isImmersionOfComplement_real_of_finrank_succ
      (by simp) he.isImmersion).isImmersionAt x
  exact exists_normalChart_of_isImmersionAtOfComplement (m := m) (x := x) he.isEmbedding hx


namespace EmbeddedHypersurfaceNormalChart

variable {x : N}

noncomputable def normalCoordinate
    (c : EmbeddedHypersurfaceNormalChart (m := m) e x) (y : M) : ℝ :=
  (c.normalForm.equiv.symm (c.normalForm.codChart y)).2

noncomputable def positiveHalf
    (c : EmbeddedHypersurfaceNormalChart (m := m) e x) : Set M :=
  c.neighborhood ∩ {y | 0 < c.normalCoordinate y}

noncomputable def negativeHalf
    (c : EmbeddedHypersurfaceNormalChart (m := m) e x) : Set M :=
  c.neighborhood ∩ {y | c.normalCoordinate y < 0}

theorem normalCoordinate_eq_zero_iff
    (c : EmbeddedHypersurfaceNormalChart (m := m) e x) {y : M}
    (hy : y ∈ c.neighborhood) :
    c.normalCoordinate y = 0 ↔ y ∈ Set.range e := by
  constructor
  · intro hyZero
    let z : EuclideanSpace ℝ (Fin m) :=
      (c.normalForm.equiv.symm (c.normalForm.codChart y)).1
    let n : N := c.normalForm.domChart.symm z
    have hzTarget : z ∈ c.normalForm.domChart.target :=
      c.tangent_mem_domChart_target y hy
    have hnSource : n ∈ c.normalForm.domChart.source :=
      c.normalForm.domChart.map_target hzTarget
    have hnormal := writtenInCharts_eq c.normalForm hzTarget
    have hnormal' : c.normalForm.codChart (e n) =
        c.normalForm.equiv (z, 0) := by
      simpa [n, Function.comp_apply] using hnormal
    have hcoord : c.normalForm.codChart (e n) = c.normalForm.codChart y := by
      rw [hnormal']
      rw [← hyZero]
      exact c.normalForm.equiv.apply_symm_apply _
    have hemSource : e n ∈ c.normalForm.codChart.source :=
      c.normalForm.source_subset_preimage_source hnSource
    have hySource : y ∈ c.normalForm.codChart.source :=
      c.neighborhood_subset_codChart_source hy
    exact ⟨n, c.normalForm.codChart.injOn hemSource hySource hcoord⟩
  · intro hyRange
    have hyLocal : y ∈ e '' c.normalForm.domChart.source :=
      c.neighborhood_inter_range_subset_image ⟨hy, hyRange⟩
    rcases hyLocal with ⟨n, hnSource, rfl⟩
    have hzTarget := c.normalForm.domChart.map_source hnSource
    have hnormal := writtenInCharts_eq c.normalForm hzTarget
    have hnormal' : c.normalForm.codChart (e n) =
        c.normalForm.equiv (c.normalForm.domChart n, 0) := by
      simpa [Function.comp_apply,
        c.normalForm.domChart.left_inv hnSource] using hnormal
    change (c.normalForm.equiv.symm
      (c.normalForm.codChart (e n))).2 = 0
    rw [hnormal', c.normalForm.equiv.symm_apply_apply]

theorem isOpen_positiveHalf
    (c : EmbeddedHypersurfaceNormalChart (m := m) e x) :
    IsOpen c.positiveHalf := by
  let P : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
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

theorem isOpen_negativeHalf
    (c : EmbeddedHypersurfaceNormalChart (m := m) e x) :
    IsOpen c.negativeHalf := by
  let P : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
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
    (c : EmbeddedHypersurfaceNormalChart (m := m) e x) :
    Disjoint c.positiveHalf c.negativeHalf := by
  rw [Set.disjoint_left]
  rintro y ⟨_, hyPos⟩ ⟨_, hyNeg⟩
  change 0 < c.normalCoordinate y at hyPos
  change c.normalCoordinate y < 0 at hyNeg
  exact (not_lt_of_ge hyPos.le) hyNeg

theorem positiveHalf_subset_compl_range
    (c : EmbeddedHypersurfaceNormalChart (m := m) e x) :
    c.positiveHalf ⊆ (Set.range e)ᶜ := by
  rintro y ⟨hy, hyPos⟩ hyRange
  change 0 < c.normalCoordinate y at hyPos
  rw [(c.normalCoordinate_eq_zero_iff hy).2 hyRange] at hyPos
  exact lt_irrefl 0 hyPos

theorem negativeHalf_subset_compl_range
    (c : EmbeddedHypersurfaceNormalChart (m := m) e x) :
    c.negativeHalf ⊆ (Set.range e)ᶜ := by
  rintro y ⟨hy, hyNeg⟩ hyRange
  change c.normalCoordinate y < 0 at hyNeg
  rw [(c.normalCoordinate_eq_zero_iff hy).2 hyRange] at hyNeg
  exact lt_irrefl 0 hyNeg

theorem neighborhood_eq_halves_union_sphere
    (c : EmbeddedHypersurfaceNormalChart (m := m) e x) :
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
    (c : EmbeddedHypersurfaceNormalChart (m := m) e x) :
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
    (c : EmbeddedHypersurfaceNormalChart (m := m) e x) {C : Set M}
    (hC : IsPreconnected C)
    (hCsub : C ⊆ c.neighborhood \ Set.range e) :
    C ⊆ c.positiveHalf ∨ C ⊆ c.negativeHalf := by
  apply hC.subset_or_subset c.isOpen_positiveHalf c.isOpen_negativeHalf
    c.disjoint_positiveHalf_negativeHalf
  rw [← c.neighborhood_diff_range_eq_halves]
  exact hCsub

end EmbeddedHypersurfaceNormalChart

namespace EmbeddedHypersurfaceNormalChart

variable {x : N}

theorem isConnected_positiveHalf_of_neighborhood_eq_chart_symm_ball
    (c : EmbeddedHypersurfaceNormalChart (m := m) e x) (ε : ℝ) (hε : 0 < ε)
    (hballTarget : Metric.ball (c.normalForm.codChart (e x)) ε ⊆
      c.normalForm.codChart.target)
    (hneigh : c.neighborhood = c.normalForm.codChart.symm ''
      Metric.ball (c.normalForm.codChart (e x)) ε) :
    IsConnected c.positiveHalf := by
  let h := c.normalForm
  let z₀ : EuclideanSpace ℝ (Fin (m + 1)) := h.codChart (e x)
  let ball : Set (EuclideanSpace ℝ (Fin (m + 1))) := Metric.ball z₀ ε
  let P : Set (EuclideanSpace ℝ (Fin (m + 1))) := {z | 0 < (h.equiv.symm z).2}
  have hconvP : Convex ℝ P := by
    let normalMap : (EuclideanSpace ℝ (Fin (m + 1))) →ₗ[ℝ] ℝ :=
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
        h.equiv.symm.toLinearEquiv.toLinearMap
    simpa [P, normalMap] using
      convex_halfSpace_gt normalMap.isLinear 0
  have hnonempty : (ball ∩ P).Nonempty := by
    let v : EuclideanSpace ℝ (Fin (m + 1)) := h.equiv (0, (1 : ℝ))
    have hvne : v ≠ 0 := by
      intro hv
      have hv' : ((0 : EuclideanSpace ℝ (Fin m)), (1 : ℝ)) = 0 :=
        h.equiv.map_eq_zero_iff.mp hv
      have hone := congrArg Prod.snd hv'
      norm_num at hone
    have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hvne
    let δ : ℝ := ε / (2 * ‖v‖)
    have hδ : 0 < δ :=
      div_pos hε (mul_pos (by norm_num) hvnorm)
    let zplus : EuclideanSpace ℝ (Fin (m + 1)) := z₀ + δ • v
    have hzball : zplus ∈ ball := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : zplus - z₀ = δ • v := by simp [zplus]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      change δ * ‖v‖ < ε
      rw [show δ * ‖v‖ = ε / 2 by
        dsimp [δ]
        field_simp]
      linarith
    have hz₀normal : (h.equiv.symm z₀).2 = 0 := by
      exact (c.normalCoordinate_eq_zero_iff
        c.image_mem_neighborhood).2 ⟨x, rfl⟩
    have hzpos : 0 < (h.equiv.symm zplus).2 := by
      simp only [zplus, map_add, map_smul, v,
        h.equiv.symm_apply_apply, Prod.smul_mk, smul_eq_mul,
        mul_one, Prod.snd_add]
      rw [hz₀normal, zero_add]
      exact hδ
    exact ⟨zplus, hzball, hzpos⟩
  have hcoordConnected : IsConnected (ball ∩ P) :=
    ((convex_ball z₀ ε).inter hconvP).isConnected hnonempty
  have himage : c.positiveHalf =
      h.codChart.symm '' (ball ∩ P) := by
    ext y
    constructor
    · rintro ⟨hyO, hyPos⟩
      rw [hneigh] at hyO
      rcases hyO with ⟨z, hz, rfl⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      change 0 <
        (h.equiv.symm (h.codChart (h.codChart.symm z))).2 at hyPos
      rw [h.codChart.right_inv (hballTarget hz)] at hyPos
      exact hyPos
    · rintro ⟨z, ⟨hz, hzPos⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hneigh]
        exact ⟨z, hz, rfl⟩
      · change 0 <
          (h.equiv.symm (h.codChart (h.codChart.symm z))).2
        rw [h.codChart.right_inv (hballTarget hz)]
        exact hzPos
  rw [himage]
  exact hcoordConnected.image _
    (h.codChart.continuousOn_symm.mono
      (inter_subset_left.trans hballTarget))

theorem isConnected_negativeHalf_of_neighborhood_eq_chart_symm_ball
    (c : EmbeddedHypersurfaceNormalChart (m := m) e x) (ε : ℝ) (hε : 0 < ε)
    (hballTarget : Metric.ball (c.normalForm.codChart (e x)) ε ⊆
      c.normalForm.codChart.target)
    (hneigh : c.neighborhood = c.normalForm.codChart.symm ''
      Metric.ball (c.normalForm.codChart (e x)) ε) :
    IsConnected c.negativeHalf := by
  let h := c.normalForm
  let z₀ : EuclideanSpace ℝ (Fin (m + 1)) := h.codChart (e x)
  let ball : Set (EuclideanSpace ℝ (Fin (m + 1))) := Metric.ball z₀ ε
  let P : Set (EuclideanSpace ℝ (Fin (m + 1))) := {z | (h.equiv.symm z).2 < 0}
  have hconvP : Convex ℝ P := by
    let normalMap : (EuclideanSpace ℝ (Fin (m + 1))) →ₗ[ℝ] ℝ :=
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
        h.equiv.symm.toLinearEquiv.toLinearMap
    simpa [P, normalMap] using
      convex_halfSpace_lt normalMap.isLinear 0
  have hnonempty : (ball ∩ P).Nonempty := by
    let v : EuclideanSpace ℝ (Fin (m + 1)) := h.equiv (0, (1 : ℝ))
    have hvne : v ≠ 0 := by
      intro hv
      have hv' : ((0 : EuclideanSpace ℝ (Fin m)), (1 : ℝ)) = 0 :=
        h.equiv.map_eq_zero_iff.mp hv
      have hone := congrArg Prod.snd hv'
      norm_num at hone
    have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hvne
    let δ : ℝ := ε / (2 * ‖v‖)
    have hδ : 0 < δ :=
      div_pos hε (mul_pos (by norm_num) hvnorm)
    let zminus : EuclideanSpace ℝ (Fin (m + 1)) := z₀ - δ • v
    have hzball : zminus ∈ ball := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : zminus - z₀ = -(δ • v) := by simp [zminus]
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      change δ * ‖v‖ < ε
      rw [show δ * ‖v‖ = ε / 2 by
        dsimp [δ]
        field_simp]
      linarith
    have hz₀normal : (h.equiv.symm z₀).2 = 0 := by
      exact (c.normalCoordinate_eq_zero_iff
        c.image_mem_neighborhood).2 ⟨x, rfl⟩
    have hzneg : (h.equiv.symm zminus).2 < 0 := by
      simp only [zminus, map_sub, map_smul, v,
        h.equiv.symm_apply_apply, Prod.smul_mk, smul_eq_mul,
        mul_one, Prod.snd_sub]
      rw [hz₀normal, zero_sub]
      exact neg_neg_of_pos hδ
    exact ⟨zminus, hzball, hzneg⟩
  have hcoordConnected : IsConnected (ball ∩ P) :=
    ((convex_ball z₀ ε).inter hconvP).isConnected hnonempty
  have himage : c.negativeHalf =
      h.codChart.symm '' (ball ∩ P) := by
    ext y
    constructor
    · rintro ⟨hyO, hyNeg⟩
      rw [hneigh] at hyO
      rcases hyO with ⟨z, hz, rfl⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      change
        (h.equiv.symm (h.codChart (h.codChart.symm z))).2 < 0 at hyNeg
      rw [h.codChart.right_inv (hballTarget hz)] at hyNeg
      exact hyNeg
    · rintro ⟨z, ⟨hz, hzNeg⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hneigh]
        exact ⟨z, hz, rfl⟩
      · change
          (h.equiv.symm (h.codChart (h.codChart.symm z))).2 < 0
        rw [h.codChart.right_inv (hballTarget hz)]
        exact hzNeg
  rw [himage]
  exact hcoordConnected.image _
    (h.codChart.continuousOn_symm.mono
      (inter_subset_left.trans hballTarget))


theorem central_subset_closure_half
    (c : EmbeddedHypersurfaceNormalChart (m := m) e x) (sign : ℝ)
    (hsign : sign = 1 ∨ sign = -1) :
    c.neighborhood ∩ Set.range e ⊆
      closure (c.neighborhood ∩
        {y | 0 < sign * c.normalCoordinate y}) := by
  intro y hy
  rw [mem_closure_iff]
  intro U hU hyU
  let h := c.normalForm
  let W : Set M := U ∩ c.neighborhood
  have hWopen : IsOpen W := hU.inter c.isOpen_neighborhood
  have hWsource : W ⊆ h.codChart.source := by
    intro q hq
    exact c.neighborhood_subset_codChart_source hq.2
  let D : Set (EuclideanSpace ℝ (Fin (m + 1))) := h.codChart '' W
  have hDopen : IsOpen D :=
    h.codChart.isOpen_image_of_subset_source hWopen hWsource
  have hyW : y ∈ W := ⟨hyU, hy.1⟩
  have hyD : h.codChart y ∈ D := ⟨y, hyW, rfl⟩
  obtain ⟨ε, hε, hballD⟩ := (Metric.isOpen_iff.1 hDopen) _ hyD
  let v : EuclideanSpace ℝ (Fin (m + 1)) := h.equiv (0, (sign : ℝ))
  have hvne : v ≠ 0 := by
    intro hv
    have hv' : ((0 : EuclideanSpace ℝ (Fin m)), sign) = 0 :=
      h.equiv.map_eq_zero_iff.mp hv
    have hs0 : sign = 0 := congrArg Prod.snd hv'
    rcases hsign with rfl | rfl <;> norm_num at hs0
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  let δ : ℝ := ε / (2 * ‖v‖)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hvnorm)
  let z : EuclideanSpace ℝ (Fin (m + 1)) := h.codChart y + δ • v
  have hzball : z ∈ Metric.ball (h.codChart y) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - h.codChart y = δ • v := by simp [z]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    change δ * ‖v‖ < ε
    rw [show δ * ‖v‖ = ε / 2 by
      dsimp [δ]
      field_simp]
    linarith
  obtain ⟨q, hqW, hqz⟩ := hballD hzball
  have hyzero : (h.equiv.symm (h.codChart y)).2 = 0 := by
    exact (c.normalCoordinate_eq_zero_iff hy.1).2 hy.2
  have hqsign : 0 < sign * c.normalCoordinate q := by
    change 0 < sign * (h.equiv.symm (h.codChart q)).2
    rw [hqz]
    simp only [z, map_add, map_smul, v, h.equiv.symm_apply_apply,
      Prod.smul_mk, smul_eq_mul, Prod.snd_add]
    rw [hyzero]
    rcases hsign with rfl | rfl
    · simpa using hδ
    · simpa using hδ
  exact ⟨q, hqW.1, hqW.2, hqsign⟩

theorem central_subset_closure_positiveHalf
    (c : EmbeddedHypersurfaceNormalChart (m := m) e x) :
    c.neighborhood ∩ Set.range e ⊆ closure c.positiveHalf := by
  simpa only [positiveHalf, one_mul] using
    c.central_subset_closure_half 1 (Or.inl rfl)

theorem central_subset_closure_negativeHalf
    (c : EmbeddedHypersurfaceNormalChart (m := m) e x) :
    c.neighborhood ∩ Set.range e ⊆ closure c.negativeHalf := by
  have h := c.central_subset_closure_half (-1) (Or.inr rfl)
  simpa only [negativeHalf, neg_mul, one_mul, neg_pos] using h

end EmbeddedHypersurfaceNormalChart

theorem EmbeddedHypersurfaceNormalChart.exists_connectedHalves_subset
    {x : N} (c₀ : EmbeddedHypersurfaceNormalChart (m := m) e x)
    {O : Set M} (hO : IsOpen O) (hxO : e x ∈ O) :
    ∃ c : EmbeddedHypersurfaceNormalChart (m := m) e x, IsConnected c.positiveHalf ∧
      IsConnected c.negativeHalf ∧ c.neighborhood ⊆ O := by
  let h := c₀.normalForm
  let z₀ : EuclideanSpace ℝ (Fin (m + 1)) := h.codChart (e x)
  have hO' : IsOpen (O ∩ c₀.neighborhood) := hO.inter c₀.isOpen_neighborhood
  have hsub' : O ∩ c₀.neighborhood ⊆ h.codChart.source := fun y hy =>
    c₀.neighborhood_subset_codChart_source hy.2
  have himg : IsOpen (h.codChart '' (O ∩ c₀.neighborhood)) :=
    h.codChart.isOpen_image_of_subset_source hO' hsub'
  have hz₀ : z₀ ∈ h.codChart '' (O ∩ c₀.neighborhood) :=
    ⟨e x, ⟨hxO, c₀.image_mem_neighborhood⟩, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 himg z₀ hz₀
  have hballTarget : Metric.ball z₀ ε ⊆ h.codChart.target := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hball hz
    rw [← hyz]
    exact h.codChart.map_source (c₀.neighborhood_subset_codChart_source hy.2)
  let O' : Set M := h.codChart.symm '' Metric.ball z₀ ε
  have hO'open : IsOpen O' :=
    h.codChart.isOpen_image_symm_of_subset_target Metric.isOpen_ball hballTarget
  have hO'sub : O' ⊆ c₀.neighborhood := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨y', hy', hy'z⟩ := hball hz
    rw [← hy'z, h.codChart.left_inv (c₀.neighborhood_subset_codChart_source hy'.2)]
    exact hy'.2
  have hO'O : O' ⊆ O := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨y', hy', hy'z⟩ := hball hz
    rw [← hy'z, h.codChart.left_inv (c₀.neighborhood_subset_codChart_source hy'.2)]
    exact hy'.1
  let c : EmbeddedHypersurfaceNormalChart (m := m) e x := {
    normalForm := h
    neighborhood := O'
    isOpen_neighborhood := hO'open
    image_mem_neighborhood :=
      ⟨z₀, Metric.mem_ball_self hε, h.codChart.left_inv h.mem_codChart_source⟩
    neighborhood_subset_codChart_source := fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hy
      exact h.codChart.map_target (hballTarget hz)
    tangent_mem_domChart_target := fun y hy => c₀.tangent_mem_domChart_target y (hO'sub hy)
    neighborhood_inter_range_subset_image := fun _ hy =>
      c₀.neighborhood_inter_range_subset_image ⟨hO'sub hy.1, hy.2⟩ }
  refine ⟨c, ?_, ?_, fun y hy => hO'O hy⟩
  · apply EmbeddedHypersurfaceNormalChart.isConnected_positiveHalf_of_neighborhood_eq_chart_symm_ball
      c ε hε
    · simpa [c, h, z₀] using hballTarget
    · rfl
  · apply EmbeddedHypersurfaceNormalChart.isConnected_negativeHalf_of_neighborhood_eq_chart_symm_ball
      c ε hε
    · simpa [c, h, z₀] using hballTarget
    · rfl



theorem exists_normalCoordinate_connected_halves
    {m : ℕ} {N M : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
    {e : N → M}
    (he : Manifold.IsSmoothEmbedding (𝓡 m) (𝓡 (m + 1)) ∞ e) (x : N) :
    ∃ (U : Set M) (ρ : M → ℝ), IsOpen U ∧ e x ∈ U ∧
      ContMDiffOn (𝓡 (m + 1)) (modelWithCornersSelf ℝ ℝ) ∞ ρ U ∧
      (∀ y ∈ U, ρ y = 0 ↔ y ∈ Set.range e) ∧
      (∀ y ∈ U, mfderiv (𝓡 (m + 1)) (modelWithCornersSelf ℝ ℝ) ρ y ≠ 0) ∧
      IsConnected (U ∩ {y | 0 < ρ y}) ∧
      IsConnected (U ∩ {y | ρ y < 0}) ∧
      U ∩ Set.range e ⊆ closure (U ∩ {y | 0 < ρ y}) ∧
      U ∩ Set.range e ⊆ closure (U ∩ {y | ρ y < 0}) := by
  classical
  let c₀ := Classical.choice
    (nonempty_normalChart_of_isSmoothEmbedding (m := m) (x := x) he)
  obtain ⟨c, hpos, hneg, _⟩ :=
    c₀.exists_connectedHalves_subset (x := x) (O := Set.univ) isOpen_univ (mem_univ _)
  let L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
      c.normalForm.equiv.symm.toContinuousLinearMap
  refine ⟨c.neighborhood, c.normalCoordinate, c.isOpen_neighborhood,
    c.image_mem_neighborhood, ?_, ?_, ?_, hpos, hneg, ?_, ?_⟩
  · have hL : ContMDiff (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (m + 1)))) (modelWithCornersSelf ℝ ℝ) ∞
        (fun z => L z) :=
      L.contDiff.contMDiff
    have hcod : ContMDiffOn (𝓡 (m + 1))
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (m + 1)))) ∞ c.normalForm.codChart
        c.normalForm.codChart.source :=
      contMDiffOn_of_mem_maximalAtlas c.normalForm.codChart_mem_maximalAtlas
    have hcomp := hL.comp_contMDiffOn hcod
    change ContMDiffOn (𝓡 (m + 1)) (modelWithCornersSelf ℝ ℝ) ∞
      c.normalCoordinate c.neighborhood
    exact hcomp.mono c.neighborhood_subset_codChart_source
  · intro y hy
    exact c.normalCoordinate_eq_zero_iff hy
  · intro y hy
    let L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
        c.normalForm.equiv.symm.toContinuousLinearMap
    have hρ : c.normalCoordinate = fun y => L (c.normalForm.codChart y) := by
      funext y
      rfl
    rw [hρ]
    have hLdiff : MDifferentiableAt
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (m + 1))))
        (modelWithCornersSelf ℝ ℝ) (fun z => L z)
        (c.normalForm.codChart y) := by
      rw [mdifferentiableAt_iff_differentiableAt]
      exact L.differentiableAt
    have hcod : MDifferentiableAt (𝓡 (m + 1))
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (m + 1))))
        c.normalForm.codChart y :=
      (contMDiffAt_of_mem_maximalAtlas c.normalForm.codChart_mem_maximalAtlas
        (c.neighborhood_subset_codChart_source hy)).mdifferentiableAt (by simp)
    change mfderiv (𝓡 (m + 1)) (modelWithCornersSelf ℝ ℝ)
      ((fun z => L z) ∘ c.normalForm.codChart) y ≠ 0
    rw [mfderiv_comp (x := y) (f := c.normalForm.codChart)
      (g := fun z => L z) hLdiff hcod, mfderiv_continuousLinearMap]
    let T : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 1)) :=
      mfderiv (𝓡 (m + 1))
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (m + 1))))
        c.normalForm.codChart y
    have hT : T.IsInvertible :=
      isInvertible_mfderiv_extend
        (IsManifold.maximalAtlas_subset_of_le (by simp)
          c.normalForm.codChart_mem_maximalAtlas)
        (c.neighborhood_subset_codChart_source hy)
    intro hzero
    have hLne : L ≠ 0 := by
      intro hL0
      have hv : L (c.normalForm.equiv ((0 : EuclideanSpace ℝ (Fin m)), (1 : ℝ))) = 1 := by
        simp [L]
      rw [hL0] at hv
      norm_num at hv
    apply hLne
    ext v
    have hsurj : Function.Surjective T := by
      rcases hT with ⟨A, hA⟩
      rw [← hA]
      exact A.surjective
    obtain ⟨w, hw⟩ := hsurj v
    have hw0 : (L.comp T) w = 0 := by
      have hzero' : L.comp T = (0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) := hzero
      change (L.comp T) w = (0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) w
      rw [hzero']
    have hLv : L v = 0 := by
      rw [← hw]
      simpa [ContinuousLinearMap.comp_apply] using hw0
    exact hLv
  · exact c.central_subset_closure_positiveHalf
  · exact c.central_subset_closure_negativeHalf

end DifferentialGeometry.Manifold.EmbeddedHypersurface

