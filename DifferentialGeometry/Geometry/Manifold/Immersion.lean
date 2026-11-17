module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenPartialHomeomorph
public import DifferentialGeometry.Topology.Manifold.ModelWithCorners

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Manifold

universe u

variable {E F G H H' H'' M P N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace P] [ChartedSpace H' P]
  [TopologicalSpace N] [ChartedSpace H'' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {Z : ModelWithCorners ℝ G H''} [IsManifold J ∞ P]

theorem is_immersion_at_of_comp_partial_diffeomorph_of_continuousAt
    (e : PartialDiffeomorph I J M P ∞) (f : P → N) {p : M}
    (hf : ContinuousAt f (e p)) (θ : H ≃ₘ⟮I, J⟯ H') (L : E ≃L[ℝ] F)
    (hθ : ∀ y, J (θ y) = L (I y)) (hp : p ∈ e.source)
    (h : IsImmersionAtOfComplement PUnit.{1} I Z ∞ (f ∘ e) p) :
    IsImmersionAtOfComplement PUnit.{1} J Z ∞ f (e p) := by
  let α := (e.symm.toOpenPartialHomeomorph.trans h.domChart).trans
    θ.toHomeomorph.toOpenPartialHomeomorph
  have hαsource : α.source = e.target ∩ e.symm ⁻¹' h.domChart.source := by
    simp [α]
  have hαmax : α ∈ IsManifold.maximalAtlas J ∞ P := by
    apply α.mem_maximalAtlas_of_contMDiffOn
    · change ContMDiffOn J J ∞ (θ ∘ h.domChart ∘ e.symm) α.source
      rw [hαsource]
      exact θ.contMDiff.comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
          (e.symm.contMDiffOn.mono inter_subset_left) inter_subset_right)
    · change ContMDiffOn J J ∞ (e ∘ h.domChart.symm ∘ θ.symm) α.target
      have ht : α.target = θ.symm ⁻¹'
          (h.domChart.target ∩ h.domChart.symm ⁻¹' e.source) := by simp [α]
      rw [ht]
      exact (e.contMDiffOn.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mono
          inter_subset_left) inter_subset_right).comp θ.symm.contMDiff.contMDiffOn
            (fun y hy => hy)
  have hleft : e.symm.toPartialEquiv (e.toPartialEquiv p) = p := e.left_inv hp
  have hxα : e p ∈ α.source := by
    rw [hαsource]
    refine ⟨e.map_source hp, ?_⟩
    change e.symm (e p) ∈ h.domChart.source
    rw [hleft]
    exact h.mem_domChart_source
  refine IsImmersionAtOfComplement.mk_of_continuousAt hf
    (((L.symm).prodCongr (ContinuousLinearEquiv.refl ℝ PUnit.{1})).trans h.equiv)
    α h.codChart hxα h.mem_codChart_source hαmax h.codChart_mem_maximalAtlas ?_
  intro v hv
  have hy := (α.extend J).map_target hv
  rw [OpenPartialHomeomorph.extend_source, hαsource] at hy
  let y := (α.extend J).symm v
  have hye : y ∈ e.target := hy.1
  have hym : e.symm y ∈ h.domChart.source := hy.2
  have hvα : (α.extend J) y = v := (α.extend J).right_inv hv
  have hvL : (h.domChart.extend I) (e.symm y) = L.symm v := by
    apply L.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (hθ (h.domChart (e.symm y))).symm.trans hvα
  have hvt : L.symm v ∈ (h.domChart.extend I).target := by
    rw [← hvL]
    exact (h.domChart.extend I).map_source
      (by rwa [OpenPartialHomeomorph.extend_source])
  have hinv : (h.domChart.extend I).symm (L.symm v) = e.symm y := by
    rw [← hvL]
    exact (h.domChart.extend I).left_inv
      (by rwa [OpenPartialHomeomorph.extend_source])
  have hright : e.toPartialEquiv (e.symm.toPartialEquiv y) = y := e.right_inv hye
  have hw := h.writtenInCharts hvt
  change (h.codChart.extend Z) (f (e ((h.domChart.extend I).symm (L.symm v)))) =
    h.equiv (L.symm v, 0) at hw
  rw [hinv, hright] at hw
  exact hw

theorem is_immersion_at_of_comp_partial_diffeomorph
    (e : PartialDiffeomorph I J M P ∞) (f : P → N)
    (hf : ContMDiff J Z ∞ f) (θ : H ≃ₘ⟮I, J⟯ H') (L : E ≃L[ℝ] F)
    (hθ : ∀ y, J (θ y) = L (I y)) {p : M} (hp : p ∈ e.source)
    (h : IsImmersionAtOfComplement PUnit.{1} I Z ∞ (f ∘ e) p) :
    IsImmersionAtOfComplement PUnit.{1} J Z ∞ f (e p) :=
  is_immersion_at_of_comp_partial_diffeomorph_of_continuousAt
    e f (p := p) (hf (e p)).continuousAt θ L hθ hp h

section LocalDiffeo

variable {EX HX X EY H Y Z : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X]
  [ChartedSpace HX X] [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace H]
  {I : ModelWithCorners ℝ EY H} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]

def localDiffeoHomeomorph (G : Y → Z) {U : Set Y} (hU : IsOpen U) {V : Set Z} (hV : IsOpen V)
    (hGc : ContinuousOn G U) (hGU : MapsTo G U V) (ψ : Z → Y) (hψc : ContinuousOn ψ V)
    (hψV : MapsTo ψ V U) (hψG : ∀ y ∈ U, ψ (G y) = y) (hGψ : ∀ z ∈ V, G (ψ z) = z) :
    OpenPartialHomeomorph Z Y where
  toFun := ψ
  invFun := G
  source := V
  target := U
  map_source' := hψV
  map_target' := hGU
  left_inv' := hGψ
  right_inv' := hψG
  open_source := hV
  open_target := hU
  continuousOn_toFun := hψc
  continuousOn_invFun := hGc

end LocalDiffeo

section Translate

variable {E₀ H₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  (I₀ : ModelWithCorners ℝ E₀ H₀) (v : E₀)

def translateModel (hv : ∀ u, u ∈ range I₀ ↔ u + v ∈ range I₀) :
    OpenPartialHomeomorph H₀ H₀ where
  toFun y := I₀.symm (I₀ y + v)
  invFun y := I₀.symm (I₀ y - v)
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' y _ := by
    rw [I₀.right_inv ((hv _).mp (mem_range_self y)), add_sub_cancel_right, I₀.left_inv]
  right_inv' y _ := by
    have h : I₀ y - v ∈ range I₀ := (hv _).mpr (by rw [sub_add_cancel]; exact mem_range_self y)
    rw [I₀.right_inv h, sub_add_cancel, I₀.left_inv]
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := (I₀.continuous_symm.comp (I₀.continuous.add continuous_const)).continuousOn
  continuousOn_invFun := (I₀.continuous_symm.comp (I₀.continuous.sub continuous_const)).continuousOn

variable (hv : ∀ u, u ∈ range I₀ ↔ u + v ∈ range I₀)

include hv in
theorem contMDiff_translateModel : ContMDiff I₀ I₀ ∞ (translateModel I₀ v hv) :=
  (I₀.contMDiffOn_symm (n := ∞)).comp_contMDiff
    ((contDiff_id.add contDiff_const).contMDiff.comp I₀.contMDiff)
    (fun y => (hv _).mp (mem_range_self y))

include hv in
theorem contMDiff_translateModel_symm :
    ContMDiff I₀ I₀ ∞ (translateModel I₀ v hv).symm :=
  (I₀.contMDiffOn_symm (n := ∞)).comp_contMDiff
    ((contDiff_id.sub contDiff_const).contMDiff.comp I₀.contMDiff)
    (fun y => (hv _).mpr (by rw [sub_add_cancel]; exact mem_range_self y))

include hv in
theorem translateModel_apply (y : H₀) : I₀ (translateModel I₀ v hv y) = I₀ y + v :=
  I₀.right_inv ((hv _).mp (mem_range_self y))

variable {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]

include hv in
theorem trans_translateModel_mem_maximalAtlas {φ : OpenPartialHomeomorph M₀ H₀}
    (hφ : φ ∈ IsManifold.maximalAtlas I₀ ∞ M₀) :
    φ.trans (translateModel I₀ v hv) ∈ IsManifold.maximalAtlas I₀ ∞ M₀ := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · change ContMDiffOn I₀ I₀ ∞ (translateModel I₀ v hv ∘ φ) _
    refine (contMDiff_translateModel I₀ v hv).comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hφ).mono ?_)
    rw [OpenPartialHomeomorph.trans_source]
    exact inter_subset_left
  · change ContMDiffOn I₀ I₀ ∞ (φ.symm ∘ (translateModel I₀ v hv).symm) _
    refine (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp
      (contMDiff_translateModel_symm I₀ v hv).contMDiffOn ?_
    intro y hy
    rw [OpenPartialHomeomorph.trans_target] at hy
    exact hy.2

omit [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀] in
include hv in
theorem trans_translateModel_source (φ : OpenPartialHomeomorph M₀ H₀) :
    (φ.trans (translateModel I₀ v hv)).source = φ.source := by
  rw [OpenPartialHomeomorph.trans_source]
  change φ.source ∩ φ ⁻¹' univ = φ.source
  simp

omit [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀] in
include hv in
theorem trans_translateModel_extend (φ : OpenPartialHomeomorph M₀ H₀) (y : M₀) :
    (φ.trans (translateModel I₀ v hv)).extend I₀ y = φ.extend I₀ y + v :=
  translateModel_apply I₀ v hv (φ y)

end Translate

section TransferHelpers

variable {E' G₀ N₀ : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace G₀] {J₀ : ModelWithCorners ℝ E' G₀}
  [TopologicalSpace N₀] [ChartedSpace G₀ N₀]

def interiorModelInverse (J₀ : ModelWithCorners ℝ E' G₀) :
    PartialDiffeomorph 𝓘(ℝ, E') J₀ E' G₀ ∞ where
  toFun := J₀.symm
  invFun := J₀
  source := interior (range J₀)
  target := J₀ ⁻¹' interior (range J₀)
  map_source' v hv := by
    change J₀ (J₀.symm v) ∈ interior (range J₀)
    rwa [J₀.right_inv (interior_subset hv)]
  map_target' _ hy := hy
  left_inv' _ hv := J₀.right_inv (interior_subset hv)
  right_inv' y _ := J₀.left_inv y
  open_source := isOpen_interior
  open_target := isOpen_interior.preimage J₀.continuous
  contMDiffOn_toFun := (J₀.contMDiffOn_symm (n := ∞)).mono interior_subset
  contMDiffOn_invFun := J₀.contMDiff.contMDiffOn

def translationDiffeomorph (c : E') :
    PartialDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E') E' E' ∞ where
  toFun z := z + c
  invFun z := z - c
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' z _ := add_sub_cancel_right z c
  right_inv' z _ := sub_add_cancel z c
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
  contMDiffOn_invFun := (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn

def partialDiffeomorphOfMemMaximalAtlas {β : OpenPartialHomeomorph N₀ G₀}
    (hβ : β ∈ IsManifold.maximalAtlas J₀ ∞ N₀) : PartialDiffeomorph J₀ J₀ N₀ G₀ ∞ where
  toPartialEquiv := β.toPartialEquiv
  open_source := β.open_source
  open_target := β.open_target
  contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hβ
  contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hβ

end TransferHelpers

end DifferentialGeometry.Geometry.Manifold

namespace Manifold.IsImmersionAtOfComplement

open DifferentialGeometry.Geometry.Manifold

section LocalInverse

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  [IsManifold (𝓡∂ 2) ∞ Y]
  {F E' H' Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Z]
  [ChartedSpace H' Z]

omit [IsManifold (𝓡∂ 2) ∞ Y] in
theorem comp_of_local_inverse (φ : X → Y) (hφ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ φ)
    (hinj : Injective φ) (x : X) {U : Set Y} (hU : IsOpen U) (hxU : φ x ∈ U) {ψ : Y → X}
    (hψ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ U) (hφψ : ∀ y ∈ U, φ (ψ y) = y) (g : Y → Z)
    (hg : IsImmersionAtOfComplement F (𝓡∂ 2) J ∞ g (φ x)) :
    IsImmersionAtOfComplement F (𝓡∂ 2) J ∞ (g ∘ φ) x := by
  let R := OpenPartialHomeomorph.localInverse φ hφ.continuous hinj hU hψ.continuousOn hφψ
  let A := hg.domChart
  have hA := hg.domChart_mem_maximalAtlas
  let φA := R.trans A
  have hφA : φA ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X := by
    refine φA.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact OpenPartialHomeomorph.contMDiffOn_trans (e := R) (e' := A) hφ.contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas hA)
    · exact OpenPartialHomeomorph.contMDiffOn_trans_symm (e := R) (e' := A) hψ
        (contMDiffOn_symm_of_mem_maximalAtlas hA)
  refine IsImmersionAtOfComplement.mk_of_charts hg.equiv φA hg.codChart
    ⟨hxU, hg.mem_domChart_source⟩ hg.mem_codChart_source hφA hg.codChart_mem_maximalAtlas
    (fun y hy => hg.source_subset_preimage_source hy.2) ?_
  intro u hu
  rw [OpenPartialHomeomorph.extend_target] at hu
  obtain ⟨hut, hrange⟩ := hu
  have hAt : (𝓡∂ 2).symm u ∈ A.target := hut.1
  have hU' : A.symm ((𝓡∂ 2).symm u) ∈ U := hut.2
  have hmem : u ∈ (A.extend (𝓡∂ 2)).target := by
    rw [OpenPartialHomeomorph.extend_target]
    exact ⟨hAt, hrange⟩
  have h := hg.writtenInCharts hmem
  change (hg.codChart.extend J) (g (φ (ψ (A.symm ((𝓡∂ 2).symm u))))) = _
  rw [hφψ _ hU']
  exact h

end LocalInverse

section LocalDiffeo

variable {EX HX X EY H Y Z : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X]
  [ChartedSpace HX X] [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace H]
  {I : ModelWithCorners ℝ EY H} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [IsManifold I ∞ Y] in
theorem comp_local_diffeomorph (f : X → Y) (x : X)
    (hf : IsImmersionAtOfComplement F IX I ∞ f x) (hfc : ContinuousAt f x)
    (G : Y → Z) {U : Set Y} (hU : IsOpen U) (hfxU : f x ∈ U) {V : Set Z} (hV : IsOpen V)
    (hGs : ContMDiffOn I I ∞ G U) (hGU : MapsTo G U V) (ψ : Z → Y)
    (hψs : ContMDiffOn I I ∞ ψ V) (hψV : MapsTo ψ V U) (hψG : ∀ y ∈ U, ψ (G y) = y)
    (hGψ : ∀ z ∈ V, G (ψ z) = z) :
    IsImmersionAtOfComplement F IX I ∞ (G ∘ f) x := by
  let L := localDiffeoHomeomorph G hU hV hGs.continuousOn hGU ψ hψs.continuousOn hψV hψG hGψ
  let Bc := hf.codChart
  have hB := hf.codChart_mem_maximalAtlas
  let Bc' := L.trans Bc
  have hB' : Bc' ∈ IsManifold.maximalAtlas I ∞ Z := by
    refine Bc'.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact OpenPartialHomeomorph.contMDiffOn_trans (e := L) (e' := Bc) hψs
        (contMDiffOn_of_mem_maximalAtlas hB)
    · exact OpenPartialHomeomorph.contMDiffOn_trans_symm (e := L) (e' := Bc) hGs
        (contMDiffOn_symm_of_mem_maximalAtlas hB)
  let A := hf.domChart
  have hA := hf.domChart_mem_maximalAtlas
  have hfU : f ⁻¹' U ∈ 𝓝 x := hfc.preimage_mem_nhds (hU.mem_nhds hfxU)
  obtain ⟨O, hOsub, hO, hxO⟩ := mem_nhds_iff.mp hfU
  let A' := A.restr O
  have hA'src : A'.source = A.source ∩ O := by
    rw [OpenPartialHomeomorph.restr_source, hO.interior_eq]
  have hA' : A' ∈ IsManifold.maximalAtlas IX ∞ X :=
    restr_mem_maximalAtlas (contDiffGroupoid ∞ IX) hA hO
  refine IsImmersionAtOfComplement.mk_of_charts hf.equiv A' Bc'
    (by rw [hA'src]; exact ⟨hf.mem_domChart_source, hxO⟩) ?_ hA' hB' ?_ ?_
  · refine ⟨hGU hfxU, ?_⟩
    change ψ (G (f x)) ∈ Bc.source
    rw [hψG _ hfxU]
    exact hf.mem_codChart_source
  · intro y hy
    rw [hA'src] at hy
    refine ⟨hGU (hOsub hy.2), ?_⟩
    change ψ (G (f y)) ∈ Bc.source
    rw [hψG _ (hOsub hy.2)]
    exact hf.source_subset_preimage_source hy.1
  · intro u hu
    have hu' : u ∈ (A.extend IX).target := by
      rw [OpenPartialHomeomorph.extend_target] at hu ⊢
      exact ⟨hu.1.1, hu.2⟩
    have hy : (A'.extend IX).symm u ∈ A'.source := by
      simpa only [OpenPartialHomeomorph.extend_source] using (A'.extend IX).map_target hu
    rw [hA'src] at hy
    have he : (A'.extend IX).symm u = (A.extend IX).symm u := rfl
    have h := hf.writtenInCharts hu'
    change (Bc.extend I) (ψ (G (f ((A'.extend IX).symm u)))) = _
    rw [hψG _ (hOsub hy.2), he]
    exact h

end LocalDiffeo

section AmbientChartTransfer

variable {E E' F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [Nontrivial E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

omit [IsManifold I ∞ M] in
theorem of_ambient_chart_of_charts {f : M → N} {x : M}
    (hf : Continuous f) (A : PartialDiffeomorph J 𝓘(ℝ, E') N E' ∞) (hxA : f x ∈ A.source)
    {φ : OpenPartialHomeomorph M H}
    (hφ : φ ∈ IsManifold.maximalAtlas I ∞ M) (hxφ : x ∈ φ.source)
    (β : PartialDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E') E' E' ∞) (hxβ : A (f x) ∈ β.source)
    (equiv : (E × F) ≃L[ℝ] E') (hnf : ∀ y ∈ φ.source, β (A (f y)) = equiv (φ.extend I y, 0))
    (hne : φ.extend I x ≠ 0) : IsImmersionAtOfComplement F I J ∞ f x := by
  obtain ⟨w₀, hw₀, hw₀0⟩ := J.exists_mem_interior_range_ne_zero
  have hz : equiv (φ.extend I x, 0) ≠ 0 := by
    intro h
    apply hne
    have h' : (φ.extend I x, (0 : F)) = 0 := equiv.injective (h.trans (map_zero equiv).symm)
    exact (Prod.ext_iff.mp h').1
  obtain ⟨T, hT⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) hz hw₀0
  let TP : PartialDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E') E' E' ∞ :=
    { toFun := T
      invFun := T.symm
      source := univ
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun z _ => T.symm_apply_apply z
      right_inv' := fun z _ => T.apply_symm_apply z
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := T.contDiff.contMDiff.contMDiffOn
      contMDiffOn_invFun := T.symm.contDiff.contMDiff.contMDiffOn }
  let b := ((A.trans β).trans TP).trans (interiorModelInverse J)
  have hbint : ∀ y, f y ∈ b.source → T (β (A (f y))) ∈ interior (range J) := fun y hy => hy.2
  have hbx : f x ∈ b.source := by
    refine ⟨⟨⟨hxA, hxβ⟩, mem_univ _⟩, ?_⟩
    change T (β (A (f x))) ∈ interior (range J)
    rw [hnf x hxφ, hT]
    exact hw₀
  have hbmax : b.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas J ∞ N :=
    b.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn b.contMDiffOn_toFun
      b.contMDiffOn_invFun
  let s : Set M := φ.source ∩ f ⁻¹' b.source
  have hs : IsOpen s := φ.open_source.inter (b.open_source.preimage hf)
  let d := φ.restr s
  have hdsource : d.source = φ.source ∩ s := by
    rw [OpenPartialHomeomorph.restr_source, hs.interior_eq]
  have hdmax : d ∈ IsManifold.maximalAtlas I ∞ M :=
    restr_mem_maximalAtlas (contDiffGroupoid ∞ I) hφ hs
  have hformula (y : M) (hy : y ∈ φ.source) (hyb : f y ∈ b.source) :
      b.toOpenPartialHomeomorph.extend J (f y) = T (equiv (φ.extend I y, 0)) := by
    change J (J.symm (T (β (A (f y))))) = _
    rw [J.right_inv (interior_subset (hbint y hyb)), hnf y hy]
  refine IsImmersionAtOfComplement.mk_of_charts (equiv.trans T) d b.toOpenPartialHomeomorph
    (by rw [hdsource]; exact ⟨hxφ, hxφ, hbx⟩) hbx hdmax hbmax
    (fun y hy => by rw [hdsource] at hy; exact hy.2.2) ?_
  intro u hu
  let y := (d.extend I).symm u
  have hy : y ∈ d.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using (d.extend I).map_target hu
  rw [hdsource] at hy
  change b.toOpenPartialHomeomorph.extend J (f y) = T (equiv (u, 0))
  rw [hformula y hy.1 hy.2.2]
  exact congrArg (fun z => T (equiv (z, 0))) ((d.extend I).right_inv hu)

theorem of_ambient_chart {f : M → N} {x : M} (hf : Continuous f)
    (A : PartialDiffeomorph J 𝓘(ℝ, E') N E' ∞) (hxA : f x ∈ A.source)
    (h : IsImmersionAtOfComplement F I 𝓘(ℝ, E') ∞ (fun y => A (f y)) x)
    (hv : ∃ v : E, v ≠ 0 ∧ ∀ u, u ∈ range I ↔ u + v ∈ range I) :
    IsImmersionAtOfComplement F I J ∞ f x := by
  set φ := h.domChart with hφdef
  have hφ : φ ∈ IsManifold.maximalAtlas I ∞ M := h.domChart_mem_maximalAtlas
  have hxφ : x ∈ φ.source := h.mem_domChart_source
  let β := partialDiffeomorphOfMemMaximalAtlas h.codChart_mem_maximalAtlas
  have hxβ : A (f x) ∈ β.source := h.mem_codChart_source
  have hnf : ∀ y ∈ φ.source, β (A (f y)) = h.equiv (φ.extend I y, 0) := by
    intro y hy
    have hy' : y ∈ (φ.extend I).source := by rwa [OpenPartialHomeomorph.extend_source]
    have hw := h.writtenInCharts ((φ.extend I).map_source hy')
    rw [← hφdef] at hw
    simp only [Function.comp_apply, (φ.extend I).left_inv hy'] at hw
    exact hw
  by_cases h0 : φ.extend I x = 0
  · obtain ⟨v, hv0, hv⟩ := hv
    have hnf' : ∀ y ∈ (φ.trans (translateModel I v hv)).source,
        (β.trans (translationDiffeomorph (h.equiv (v, 0)))) (A (f y)) =
          h.equiv ((φ.trans (translateModel I v hv)).extend I y, 0) := by
      intro y hy
      rw [trans_translateModel_source] at hy
      rw [trans_translateModel_extend]
      change β (A (f y)) + h.equiv (v, 0) = _
      rw [hnf y hy, ← map_add, Prod.mk_add_mk, add_zero]
    refine of_ambient_chart_of_charts hf A hxA
      (trans_translateModel_mem_maximalAtlas I v hv hφ)
      (by rw [trans_translateModel_source]; exact hxφ)
      (β.trans (translationDiffeomorph (h.equiv (v, 0)))) ⟨hxβ, mem_univ _⟩ h.equiv hnf' ?_
    rw [trans_translateModel_extend, h0, zero_add]
    exact hv0
  · exact of_ambient_chart_of_charts hf A hxA hφ hxφ β hxβ h.equiv hnf h0

end AmbientChartTransfer

end Manifold.IsImmersionAtOfComplement

end
