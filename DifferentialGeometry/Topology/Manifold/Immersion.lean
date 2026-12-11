module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Shift
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Maps

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Manifold Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E E' E'' H H' H'' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace P] [ChartedSpace H'' P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {K : ModelWithCorners ℝ E'' H''}

theorem mfderiv_injective_of_comp_eq_of_injective {f : M → N} {g : N → P} {h : M → P} {x : M}
    (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt J K g (f x))
    (hgh : g ∘ f =ᶠ[𝓝 x] h)
    (hhi : Function.Injective (mfderiv I K h x)) :
    Function.Injective (mfderiv I J f x) := by
  have hcomp_inj : Function.Injective (mfderiv I K (g ∘ f) x) := by
    rw [hgh.mfderiv_eq]
    exact (tangentSpaceCast K (h x) ((g ∘ f) x)).injective.comp hhi
  intro v w hvw
  apply hcomp_inj
  rw [mfderiv_comp x hg hf]
  exact congrArg (fun z => mfderiv J K g (f x) z) hvw

theorem mfderiv_injective_of_leftInverse {f : M → N} {g : N → M} {x : M}
    (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt J I g (f x))
    (hgf : g ∘ f =ᶠ[𝓝 x] id) :
    Function.Injective (mfderiv I J f x) := by
  intro v w h
  have h1 := mfderiv_comp x hg hf
  rw [hgf.mfderiv_eq, mfderiv_id] at h1
  have hv := DFunLike.congr_fun h1 v
  have hw := DFunLike.congr_fun h1 w
  change v = mfderiv J I g (f x) (mfderiv I J f x v) at hv
  change w = mfderiv J I g (f x) (mfderiv I J f x w) at hw
  rw [hv, hw, h]

section PartialDiffeomorphComp

variable {E₁ E₂ F₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {H₁ G₁ : Type*} [TopologicalSpace H₁] [TopologicalSpace G₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {J₁ : ModelWithCorners ℝ E₂ G₁}
  {W₁ W₂ M₁ N₁ : Type*} [TopologicalSpace W₁] [ChartedSpace H₁ W₁]
  [TopologicalSpace W₂] [ChartedSpace H₁ W₂]
  [TopologicalSpace M₁] [ChartedSpace G₁ M₁]
  [TopologicalSpace N₁] [ChartedSpace G₁ N₁]

theorem isImmersionAtOfComplement_partialDiffeomorph_comp [IsManifold J₁ ∞ N₁]
    (Φ : PartialDiffeomorph J₁ J₁ M₁ N₁ ∞) {f : W₁ → M₁} {x : W₁}
    (hf : IsImmersionAtOfComplement F₁ I₁ J₁ ∞ f x) (hfc : ContinuousAt f x)
    (hx : f x ∈ Φ.source) :
    IsImmersionAtOfComplement F₁ I₁ J₁ ∞ (Φ ∘ f) x := by
  classical
  let U : Set W₁ := interior (f ⁻¹' Φ.source)
  have hU : IsOpen U := isOpen_interior
  have hxU : x ∈ U :=
    mem_interior_iff_mem_nhds.mpr (hfc.preimage_mem_nhds (Φ.open_source.mem_nhds hx))
  let φ := hf.domChart.restr U
  let ψ := Φ.symm.toOpenPartialHomeomorph.trans hf.codChart
  have hψ : ψ ∈ IsManifold.maximalAtlas J₁ ∞ N₁ := by
    apply ψ.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas hf.codChart_mem_maximalAtlas).comp
        (Φ.symm.contMDiffOn_toFun.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
    · exact Φ.symm.contMDiffOn_invFun.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hf.codChart_mem_maximalAtlas).mono
          (fun _ hz => hz.1)) (fun _ hz => hz.2)
  have hφ : φ ∈ IsManifold.maximalAtlas I₁ ∞ W₁ :=
    restr_mem_maximalAtlas _ hf.domChart_mem_maximalAtlas hU
  have hfx : (Φ ∘ f) x ∈ ψ.source := by
    refine ⟨Φ.map_source hx, ?_⟩
    have hl : Φ.symm.toPartialEquiv (Φ.toPartialEquiv (f x)) = f x := Φ.toPartialEquiv.left_inv hx
    change Φ.symm.toPartialEquiv (Φ.toPartialEquiv (f x)) ∈ hf.codChart.source
    rw [hl]
    exact hf.mem_codChart_source
  have hcont : ContinuousAt (Φ ∘ f) x :=
    (Φ.contMDiffOn_toFun.continuousOn.continuousAt (Φ.open_source.mem_nhds hx)).comp hfc
  apply IsImmersionAtOfComplement.mk_of_continuousAt hcont hf.equiv φ ψ
    (by change x ∈ hf.domChart.source ∩ interior U
        rw [hU.interior_eq]
        exact ⟨hf.mem_domChart_source, hxU⟩) hfx hφ hψ
  intro z hz
  have hm : (hf.domChart.extend I₁).symm z ∈ hf.domChart.source ∩ U := by
    simpa only [OpenPartialHomeomorph.extend_source, φ,
      OpenPartialHomeomorph.restr_source, hU.interior_eq,
      OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply,
      OpenPartialHomeomorph.restr_symm_apply] using (φ.extend I₁).map_target hz
  have hz' : z ∈ (hf.domChart.extend I₁).target := by
    have hz₁ := hz
    simp only [φ, OpenPartialHomeomorph.extend_target,
      OpenPartialHomeomorph.restr_target, hU.interior_eq] at hz₁ ⊢
    exact ⟨hz₁.1.1, hz₁.2⟩
  have hleft : Φ.symm.toPartialEquiv (Φ.toPartialEquiv
      (f ((hf.domChart.extend I₁).symm z))) =
      f ((hf.domChart.extend I₁).symm z) :=
    Φ.toPartialEquiv.left_inv (interior_subset (s := f ⁻¹' Φ.source) hm.2)
  change J₁ (hf.codChart (Φ.symm.toPartialEquiv
    (Φ.toPartialEquiv (f ((hf.domChart.extend I₁).symm z))))) = _
  rw [hleft]
  exact hf.writtenInCharts hz'

theorem isImmersionAtOfComplement_comp_partialDiffeomorph [IsManifold I₁ ∞ W₂]
    (Φ : PartialDiffeomorph I₁ I₁ W₂ W₁ ∞) {f : W₁ → M₁} {x : W₂} (hx : x ∈ Φ.source)
    (hf : IsImmersionAtOfComplement F₁ I₁ J₁ ∞ f (Φ x)) :
    IsImmersionAtOfComplement F₁ I₁ J₁ ∞ (f ∘ Φ) x := by
  classical
  let ψ := Φ.toOpenPartialHomeomorph.trans hf.domChart
  have hψ : ψ ∈ IsManifold.maximalAtlas I₁ ∞ W₂ := by
    apply ψ.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas hf.domChart_mem_maximalAtlas).comp
        (Φ.contMDiffOn_toFun.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
    · exact Φ.contMDiffOn_invFun.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hf.domChart_mem_maximalAtlas).mono
          (fun _ hz => hz.1)) (fun _ hz => hz.2)
  apply IsImmersionAtOfComplement.mk_of_charts hf.equiv ψ hf.codChart
    ⟨hx, hf.mem_domChart_source⟩ hf.mem_codChart_source hψ hf.codChart_mem_maximalAtlas
  · intro y hy
    exact hf.source_subset_preimage_source hy.2
  · intro z hz
    have hz₁ := hz
    simp only [ψ, OpenPartialHomeomorph.extend_target, OpenPartialHomeomorph.trans_target,
      mem_inter_iff, mem_preimage] at hz₁
    have hz' : z ∈ (hf.domChart.extend I₁).target := by
      rw [OpenPartialHomeomorph.extend_target]
      exact ⟨hz₁.1.1, hz₁.2⟩
    have hright : Φ.toPartialEquiv (Φ.symm.toPartialEquiv (hf.domChart.symm (I₁.symm z))) =
        hf.domChart.symm (I₁.symm z) :=
      Φ.toPartialEquiv.right_inv hz₁.1.2
    change J₁ (hf.codChart (f (Φ.toPartialEquiv (Φ.symm.toPartialEquiv
      (hf.domChart.symm (I₁.symm z)))))) = _
    rw [hright]
    exact hf.writtenInCharts hz'

end PartialDiffeomorphComp

end DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Topology.Manifold


variable {E₁ E₂ H₁ H₂ M₁ M₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂]
  {X : Set M₁} {Y : Set M₂}

private noncomputable def halfInteriorInverse :
    PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
      (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 2) ∞ where
  toFun := (𝓡∂ 2).symm
  invFun := 𝓡∂ 2
  source := interior (range (𝓡∂ 2))
  target := (𝓡∂ 2) ⁻¹' interior (range (𝓡∂ 2))
  map_source' v hv := by
    change (𝓡∂ 2) ((𝓡∂ 2).symm v) ∈ interior (range (𝓡∂ 2))
    rwa [(𝓡∂ 2).right_inv (interior_subset hv)]
  map_target' _ hy := hy
  left_inv' _ hv := (𝓡∂ 2).right_inv (interior_subset hv)
  right_inv' y _ := (𝓡∂ 2).left_inv y
  open_source := isOpen_interior
  open_target := isOpen_interior.preimage (𝓡∂ 2).continuous
  contMDiffOn_toFun := ((𝓡∂ 2).contMDiffOn_symm (n := ∞)).mono interior_subset
  contMDiffOn_invFun := (𝓡∂ 2).contMDiff.contMDiffOn

private theorem exists_interior_halfSpace_ne_zero :
    ∃ w ∈ interior (range (𝓡∂ 2)), w ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by
  classical
  obtain ⟨p, hp⟩ := (𝓡∂ 2).nonempty_interior
  by_cases hp0 : p = 0
  · have h1 : ∀ᶠ y in 𝓝[≠] p, y ∈ interior (range (𝓡∂ 2)) :=
      nhdsWithin_le_nhds (isOpen_interior.mem_nhds hp)
    have h2 : ∀ᶠ y in 𝓝[≠] p, y ≠ p := self_mem_nhdsWithin
    obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
    exact ⟨y, hy1, hp0 ▸ hy2⟩
  · exact ⟨p, hp, hp0⟩

open Classical in
private def ambientYChart (C' : SmoothBoundaryAtlas I₂ 2 Y) (P : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞)
    (hPY : P.target ⊆ Y)
    (A : PartialDiffeomorph I₁ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) M₁ (EuclideanSpace ℝ (Fin 2)) ∞)
    (y₀ : Y) :
    letI := C'.toChartedSpace
    PartialDiffeomorph (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Y (EuclideanSpace ℝ (Fin 2)) ∞ :=
  letI := C'.toChartedSpace
  letI := C'.isManifold
  have hmem : ∀ v ∈ A.target ∩ A.symm ⁻¹' P.source, P (A.symm v) ∈ Y := fun v hv =>
    hPY (P.map_source hv.2)
  have hval : ∀ v ∈ A.target ∩ A.symm ⁻¹' P.source,
      (if h : P (A.symm v) ∈ Y then (⟨P (A.symm v), h⟩ : Y) else y₀).val = P (A.symm v) :=
    fun v hv => by rw [dite_eq_left (hmem v hv)]
  { toFun := fun y => A (P.symm y.val)
    invFun := fun v => if h : P (A.symm v) ∈ Y then ⟨P (A.symm v), h⟩ else y₀
    source := {y | y.val ∈ P.target ∧ P.symm y.val ∈ A.source}
    target := A.target ∩ A.symm ⁻¹' P.source
    map_source' := fun y hy => by
      refine ⟨A.map_source hy.2, ?_⟩
      change A.symm (A (P.symm y.val)) ∈ P.source
      erw [A.left_inv hy.2]
      exact P.map_target hy.1
    map_target' := fun v hv => by
      refine ⟨?_, ?_⟩
      · change (if h : P (A.symm v) ∈ Y then (⟨P (A.symm v), h⟩ : Y) else y₀).val ∈ P.target
        rw [hval v hv]
        exact P.map_source hv.2
      · change P.symm (if h : P (A.symm v) ∈ Y then (⟨P (A.symm v), h⟩ : Y) else y₀).val ∈
          A.source
        rw [hval v hv]
        erw [P.left_inv hv.2]
        exact A.map_target hv.1
    left_inv' := fun y hy => by
      have hv : A (P.symm y.val) ∈ A.target ∩ A.symm ⁻¹' P.source := by
        refine ⟨A.map_source hy.2, ?_⟩
        change A.symm (A (P.symm y.val)) ∈ P.source
        erw [A.left_inv hy.2]
        exact P.map_target hy.1
      apply Subtype.ext
      change (if h : P (A.symm (A (P.symm y.val))) ∈ Y then
        (⟨P (A.symm (A (P.symm y.val))), h⟩ : Y) else y₀).val = y.val
      rw [hval _ hv]
      erw [A.left_inv hy.2, P.right_inv hy.1]
    right_inv' := fun v hv => by
      change A (P.symm (if h : P (A.symm v) ∈ Y then
        (⟨P (A.symm v), h⟩ : Y) else y₀).val) = v
      rw [hval v hv]
      erw [P.left_inv hv.2, A.right_inv hv.1]
    open_source := by
      have h := P.toOpenPartialHomeomorph.isOpen_inter_preimage_symm A.open_source
      exact h.preimage continuous_subtype_val
    open_target := A.toOpenPartialHomeomorph.isOpen_inter_preimage_symm P.open_source
    contMDiffOn_toFun := by
      refine A.contMDiffOn.comp (P.symm.contMDiffOn.comp C'.contMDiff_subtype_val.contMDiffOn
        fun y hy => hy.1) fun y hy => hy.2
    contMDiffOn_invFun := by
      refine (C'.contMDiffOn_iff_subtype_val _ _).mpr ?_
      refine (P.contMDiffOn.comp (A.symm.contMDiffOn.mono fun v hv => by exact hv.1)
        fun v hv => by exact hv.2).congr fun v hv => ?_
      exact hval v hv }

omit [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂] in
theorem is_immersion_at_of_ambient (C : SmoothBoundaryAtlas I₁ 2 X)
    (C' : SmoothBoundaryAtlas I₂ 2 Y) (ι : X → Y) (hιc : Continuous ι)
    (P : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞) (hPY : P.target ⊆ Y)
    (hι : ∀ y : X, y.val ∈ P.source → (ι y).val = P y.val) (x : X) (hx : x.val ∈ P.source) :
    letI := (_root_.DifferentialGeometry.Topology.SmoothBoundaryAtlas.shiftAtlas' C).toChartedSpace
    letI := C'.toChartedSpace
    Manifold.IsImmersionAtOfComplement PUnit.{1} (𝓡∂ 2) (𝓡∂ 2) ∞ ι x := by
  let Cs := _root_.DifferentialGeometry.Topology.SmoothBoundaryAtlas.shiftAtlas' C
  let inst : ChartedSpace (EuclideanHalfSpace 2) X := Cs.toChartedSpace
  have instM : IsManifold (𝓡∂ 2) ∞ X := Cs.isManifold
  let instY : ChartedSpace (EuclideanHalfSpace 2) Y := C'.toChartedSpace
  have instMY : IsManifold (𝓡∂ 2) ∞ Y := C'.isManifold
  let A := Cs.ambientChart x
  have hAx : A x.val ≠ 0 := by
    intro h
    have h1 : A x.val 1 = 1 := by
      change Cs.ambientChart x x.val 1 = 1
      rw [show Cs.ambientChart x =
        (C.ambientChart x).trans (_root_.DifferentialGeometry.Topology.SmoothBoundaryAtlas.affineDiffeomorph
          (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
          ((1 - C.ambientChart x x.val 1) • EuclideanSpace.single 1 1)).toPartialDiffeomorph from rfl]
      rw [PartialDiffeomorph.trans_apply]
      change (C.ambientChart x x.val + (1 - C.ambientChart x x.val 1) •
        EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) 1 = 1
      simp
    rw [h] at h1
    exact zero_ne_one h1
  obtain ⟨w, hw, hw0⟩ := exists_interior_halfSpace_ne_zero
  obtain ⟨L, hL⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) hAx hw0
  let Lpd : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞ := {
    toFun := L
    invFun := L.symm
    source := univ
    target := univ
    map_source' := fun z _ => mem_univ (L z)
    map_target' := fun z _ => mem_univ (L.symm z)
    left_inv' := fun z _ => L.symm_apply_apply z
    right_inv' := fun z _ => L.apply_symm_apply z
    open_source := isOpen_univ
    open_target := isOpen_univ
    contMDiffOn_toFun := ContinuousLinearMap.contMDiffOn
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    contMDiffOn_invFun := ContinuousLinearMap.contMDiffOn
      (L.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) }
  let bb := ((ambientYChart C' P hPY A (ι x)).trans Lpd).trans
    halfInteriorInverse
  have hιx : (ι x).val = P x.val := hι x hx
  have hPx : P.symm (ι x).val = x.val := by
    rw [hιx]
    exact P.left_inv hx
  have hbx : ι x ∈ bb.source := by
    refine ⟨⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩
    · rw [hιx]
      exact P.map_source hx
    · rw [hPx]
      exact Cs.mem_source x
    · change L (A (P.symm (ι x).val)) ∈ interior (range (𝓡∂ 2))
      rw [hPx, hL]
      exact hw
  have hbmax : bb.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ Y :=
    bb.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      bb.contMDiffOn_toFun bb.contMDiffOn_invFun
  let s : Set X := ι ⁻¹' bb.source ∩ {y | y.val ∈ P.source}
  have hs : IsOpen s :=
    (bb.open_source.preimage hιc).inter (P.open_source.preimage continuous_subtype_val)
  let d := (Cs.chart x).restr s
  have hdsource : d.source = (Cs.chart x).source ∩ s := by
    rw [OpenPartialHomeomorph.restr_source, hs.interior_eq]
  have hdmax : d ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X :=
    restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ 2)) (IsManifold.chart_mem_maximalAtlas x) hs
  have hformula (y : X) (hy : y ∈ (Cs.chart x).source) (hyb : y ∈ s) :
      bb.toOpenPartialHomeomorph.extend (𝓡∂ 2) (ι y) = L ((Cs.chart x).extend (𝓡∂ 2) y) := by
    have hyP : P.symm (ι y).val = y.val := by
      rw [hι y hyb.2]
      exact P.left_inv hyb.2
    have hyb' : L (A (P.symm (ι y).val)) ∈ interior (range (𝓡∂ 2)) := hyb.1.2
    change (𝓡∂ 2) ((𝓡∂ 2).symm (L (A (P.symm (ι y).val)))) = L ((Cs.chart x y).val)
    rw [(𝓡∂ 2).right_inv (interior_subset hyb'), hyP]
    exact congrArg L (OpenPartialHomeomorph.restrictSubtypes_apply
      (Cs.ambientChart x).toOpenPartialHomeomorph X
      {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} x (0 : EuclideanHalfSpace 2)
      (Cs.mem_iff x) y hy).symm
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts
    ((ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin 2)) PUnit.{1}).trans L)
    d bb.toOpenPartialHomeomorph (by rw [hdsource]; exact ⟨Cs.mem_source x, hbx, hx⟩) hbx hdmax
    hbmax (fun y hy => by rw [hdsource] at hy; exact hy.2.1) ?_
  intro u hu
  let y := (d.extend (𝓡∂ 2)).symm u
  have hy : y ∈ d.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using (d.extend (𝓡∂ 2)).map_target hu
  rw [hdsource] at hy
  change bb.toOpenPartialHomeomorph.extend (𝓡∂ 2) (ι y) = L u
  rw [hformula y hy.1 hy.2]
  exact congrArg L ((d.extend (𝓡∂ 2)).right_inv hu)


end DifferentialGeometry.Topology.Manifold
