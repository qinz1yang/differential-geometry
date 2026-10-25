import DifferentialGeometry.Topology.Handle.Attachment.Basic
import DifferentialGeometry.Topology.Handle.Manifold
import DifferentialGeometry.Topology.Attachment.Gluing

namespace DifferentialGeometry.Topology.Handle

open scoped Manifold

noncomputable section

universe u v w u'

variable {k l : ℕ}

def adjunctionMap {X : Type u} {Y : Type v} (φ : AttachingRegion k l → X)
    (φ' : AttachingRegion k l → Y) (h : X → Y) (hφ : ∀ a, h (φ a) = φ' a) :
    AdjunctionSpace k l φ → AdjunctionSpace k l φ' :=
  DifferentialGeometry.Topology.adjunctionMap (attachingInclusion k l) φ φ' h hφ

theorem adjunctionMap_lower {X : Type u} {Y : Type v} (φ : AttachingRegion k l → X)
    (φ' : AttachingRegion k l → Y) (h : X → Y) (hφ : ∀ a, h (φ a) = φ' a) (x : X) :
    adjunctionMap φ φ' h hφ (lower φ x) = lower φ' (h x) := by
  exact DifferentialGeometry.Topology.adjunctionMap_lower
    (attachingInclusion k l) φ φ' h hφ x

theorem adjunctionMap_cell {X : Type u} {Y : Type v} (φ : AttachingRegion k l → X)
    (φ' : AttachingRegion k l → Y) (h : X → Y) (hφ : ∀ a, h (φ a) = φ' a)
    (d : StandardHandle k l) :
    adjunctionMap φ φ' h hφ (cell φ d) = cell φ' d := by
  exact DifferentialGeometry.Topology.adjunctionMap_cell
    (attachingInclusion k l) φ φ' h hφ d

theorem adjunctionMap_id {X : Type u} (φ : AttachingRegion k l → X) :
    adjunctionMap φ φ id (fun _ => rfl) = id := by
  exact DifferentialGeometry.Topology.adjunctionMap_id (attachingInclusion k l) φ

theorem adjunctionMap_comp {X : Type u} {Y : Type v} {Z : Type w} (φ : AttachingRegion k l → X)
    (φ' : AttachingRegion k l → Y) (φ'' : AttachingRegion k l → Z) (h : X → Y) (g : Y → Z)
    (hφ : ∀ a, h (φ a) = φ' a) (hφ' : ∀ a, g (φ' a) = φ'' a) :
    adjunctionMap φ' φ'' g hφ' ∘ adjunctionMap φ φ' h hφ =
    adjunctionMap φ φ'' (g ∘ h) (fun a => by
        change g (h (φ a)) = φ'' a
        rw [hφ a]
        exact hφ' a) := by
  exact DifferentialGeometry.Topology.adjunctionMap_comp
    (attachingInclusion k l) φ φ' φ'' h g hφ hφ'

theorem continuous_adjunctionMap {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (φ : AttachingRegion k l → X) (φ' : AttachingRegion k l → Y)
    (h : X → Y) (hφ : ∀ a, h (φ a) = φ' a) (hh : Continuous h) :
    Continuous (adjunctionMap φ φ' h hφ) := by
  exact DifferentialGeometry.Topology.continuous_adjunctionMap
    (attachingInclusion k l) φ φ' h hφ hh

noncomputable def adjunctionCongr {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (φ : AttachingRegion k l → X) (φ' : AttachingRegion k l → Y)
    (h : X ≃ₜ Y) (hφ : ∀ a, h.toFun (φ a) = φ' a) :
    AdjunctionSpace k l φ ≃ₜ AdjunctionSpace k l φ' :=
  DifferentialGeometry.Topology.adjunctionCongr
    (attachingInclusion k l) φ φ' h hφ

theorem adjunctionCongr_lower {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : AttachingRegion k l → X) (φ' : AttachingRegion k l → Y) (h : X ≃ₜ Y)
    (hφ : ∀ a, h.toFun (φ a) = φ' a) (x : X) :
    adjunctionCongr φ φ' h hφ (lower φ x) = lower φ' (h.toFun x) := by
  exact DifferentialGeometry.Topology.adjunctionCongr_lower
    (attachingInclusion k l) φ φ' h hφ x

theorem adjunctionCongr_cell {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : AttachingRegion k l → X) (φ' : AttachingRegion k l → Y) (h : X ≃ₜ Y)
    (hφ : ∀ a, h.toFun (φ a) = φ' a) (d : StandardHandle k l) :
    adjunctionCongr φ φ' h hφ (cell φ d) = cell φ' d := by
  exact DifferentialGeometry.Topology.adjunctionCongr_cell
    (attachingInclusion k l) φ φ' h hφ d

@[reducible]
noncomputable def adjunctionChartedSpace {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (φ : AttachingRegion k l → X) (h : AdjunctionSpace k l φ ≃ₜ Y)
    {H : Type w} [TopologicalSpace H] [ChartedSpace H Y] : ChartedSpace H (AdjunctionSpace k l φ) :=
  chartedSpaceOfHomeomorph h

theorem adjunctionIsManifold {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace H Y] (φ : AttachingRegion k l → X)
    (h : AdjunctionSpace k l φ ≃ₜ Y) {n : WithTop ℕ∞} [IsManifold I n Y] :
    @IsManifold 𝕜 _ E _ _ H _ I n (AdjunctionSpace k l φ) _
      (adjunctionChartedSpace φ h) :=
  isManifoldOfHomeomorph I h

theorem contMDiff_adjunctionHomeomorph {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace H Y] (φ : AttachingRegion k l → X)
    (h : AdjunctionSpace k l φ ≃ₜ Y) {n : WithTop ℕ∞} [IsManifold I n Y] :
    @ContMDiff 𝕜 _ E _ _ H _ I (AdjunctionSpace k l φ) _ (adjunctionChartedSpace φ h)
      E _ _ H _ I Y _ _ n h :=
  contMDiff_homeomorph_of_chartedSpaceOfHomeomorph h I n

theorem contMDiff_adjunctionHomeomorph_symm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace H Y] (φ : AttachingRegion k l → X)
    (h : AdjunctionSpace k l φ ≃ₜ Y) {n : WithTop ℕ∞} [IsManifold I n Y] :
    @ContMDiff 𝕜 _ E _ _ H _ I Y _ _ E _ _ H _ I (AdjunctionSpace k l φ) _
      (adjunctionChartedSpace φ h) n h.symm :=
  contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph h I n

theorem contMDiff_lower_of_contMDiff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace H X] [ChartedSpace H Y] (φ : AttachingRegion k l → X)
    (h : AdjunctionSpace k l φ ≃ₜ Y) {n : WithTop ℕ∞} [IsManifold I n Y]
    (hf : @ContMDiff 𝕜 _ E _ _ H _ I X _ _ E _ _ H _ I Y _ _ n
      (fun x : X => h.toFun (lower φ x))) :
    @ContMDiff 𝕜 _ E _ _ H _ I X _ _ E _ _ H _ I (AdjunctionSpace k l φ) _
      (adjunctionChartedSpace φ h) n (lower φ) := by
  let : ChartedSpace H (AdjunctionSpace k l φ) := adjunctionChartedSpace φ h
  let : IsManifold I n (AdjunctionSpace k l φ) := adjunctionIsManifold I φ h
  have hsymm : @ContMDiff 𝕜 _ E _ _ H _ I Y _ _ E _ _ H _ I (AdjunctionSpace k l φ) _
      (adjunctionChartedSpace φ h) n h.symm :=
    contMDiff_adjunctionHomeomorph_symm I φ h
  have hcomp : @ContMDiff 𝕜 _ E _ _ H _ I X _ _ E _ _ H _ I (AdjunctionSpace k l φ) _
      (adjunctionChartedSpace φ h) n (fun x : X => h.symm.toFun (h.toFun (lower φ x))) :=
    hsymm.comp hf
  refine hcomp.congr ?_
  intro x
  exact (h.left_inv (lower φ x)).symm

theorem contMDiff_cell_of_contMDiff {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H Y] (φ : AttachingRegion k l → X)
    (h : AdjunctionSpace k l φ ≃ₜ Y) {n : WithTop ℕ∞}
    [Fact (k = (k - 1) + 1)] [Fact (l = (l - 1) + 1)] [IsManifold I n Y]
    (hf : @ContMDiff ℝ _ (EuclideanSpace ℝ (Fin ((k - 1) + 1)) ×
        EuclideanSpace ℝ (Fin ((l - 1) + 1))) _ _
      (ModelProd (EuclideanHalfSpace ((k - 1) + 1)) (EuclideanHalfSpace ((l - 1) + 1))) _
      ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((l - 1) + 1)))
      (StandardHandle k l) _ (standardHandleChartedSpace k l)
      E _ _ H _ I Y _ _ n
      (fun d : StandardHandle k l => h.toFun (cell φ d))) :
    @ContMDiff ℝ _ (EuclideanSpace ℝ (Fin ((k - 1) + 1)) ×
        EuclideanSpace ℝ (Fin ((l - 1) + 1))) _ _
      (ModelProd (EuclideanHalfSpace ((k - 1) + 1)) (EuclideanHalfSpace ((l - 1) + 1))) _
      ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((l - 1) + 1)))
      (StandardHandle k l) _ (standardHandleChartedSpace k l)
      E _ _ H _ I (AdjunctionSpace k l φ) _ (adjunctionChartedSpace φ h)
      n (cell φ) := by
  let : ChartedSpace (ModelProd (EuclideanHalfSpace ((k - 1) + 1))
      (EuclideanHalfSpace ((l - 1) + 1))) (StandardHandle k l) :=
    standardHandleChartedSpace k l
  let : ChartedSpace H (AdjunctionSpace k l φ) := adjunctionChartedSpace φ h
  let : IsManifold I n (AdjunctionSpace k l φ) := adjunctionIsManifold I φ h
  have hsymm : @ContMDiff ℝ _ E _ _ H _ I Y _ _ E _ _ H _ I (AdjunctionSpace k l φ) _
      (adjunctionChartedSpace φ h) n h.symm :=
    contMDiff_adjunctionHomeomorph_symm I φ h
  have hcomp : @ContMDiff ℝ _ (EuclideanSpace ℝ (Fin ((k - 1) + 1)) ×
        EuclideanSpace ℝ (Fin ((l - 1) + 1))) _ _
      (ModelProd (EuclideanHalfSpace ((k - 1) + 1)) (EuclideanHalfSpace ((l - 1) + 1))) _
      ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((l - 1) + 1)))
      (StandardHandle k l) _ (standardHandleChartedSpace k l)
      E _ _ H _ I (AdjunctionSpace k l φ) _ (adjunctionChartedSpace φ h)
      n (fun d : StandardHandle k l => h.symm.toFun (h.toFun (cell φ d))) :=
    hsymm.comp hf
  refine hcomp.congr ?_
  intro d
  exact (h.left_inv (cell φ d)).symm

noncomputable def handleAdjunctionDiffeomorph {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) {X : Type u} {X' : Type u'} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace Y] [ChartedSpace H Y] (φ : AttachingRegion k l → X)
    (φ' : AttachingRegion k l → X') (h₁ : AdjunctionSpace k l φ ≃ₜ Y)
    (h₂ : AdjunctionSpace k l φ' ≃ₜ Y) {n : WithTop ℕ∞} [IsManifold I n Y]
    (h : X ≃ₜ X') (hφ : ∀ a, h.toFun (φ a) = φ' a)
    (hcomm : ∀ z : AdjunctionSpace k l φ,
      h₂.toFun (adjunctionCongr φ φ' h hφ z) = h₁.toFun z) :
    @Diffeomorph 𝕜 _ E _ _ E _ _ H _ H _ I I (AdjunctionSpace k l φ) _
      (adjunctionChartedSpace φ h₁) (AdjunctionSpace k l φ') _ (adjunctionChartedSpace φ' h₂) n
      := by
  letI : ChartedSpace H (AdjunctionSpace k l φ) := adjunctionChartedSpace φ h₁
  letI : ChartedSpace H (AdjunctionSpace k l φ') := adjunctionChartedSpace φ' h₂
  letI : IsManifold I n (AdjunctionSpace k l φ) := adjunctionIsManifold I φ h₁
  letI : IsManifold I n (AdjunctionSpace k l φ') := adjunctionIsManifold I φ' h₂
  have hto : @ContMDiff 𝕜 _ E _ _ H _ I (AdjunctionSpace k l φ) _
      (adjunctionChartedSpace φ h₁) E _ _ H _ I (AdjunctionSpace k l φ') _
      (adjunctionChartedSpace φ' h₂) n (adjunctionCongr φ φ' h hφ) := by
    have hf₁ : @ContMDiff 𝕜 _ E _ _ H _ I (AdjunctionSpace k l φ) _
        (adjunctionChartedSpace φ h₁) E _ _ H _ I Y _ _ n h₁ :=
      contMDiff_adjunctionHomeomorph I φ h₁
    have hf₂ : @ContMDiff 𝕜 _ E _ _ H _ I Y _ _ E _ _ H _ I (AdjunctionSpace k l φ') _
        (adjunctionChartedSpace φ' h₂) n h₂.symm :=
      contMDiff_adjunctionHomeomorph_symm I φ' h₂
    have hcomp : @ContMDiff 𝕜 _ E _ _ H _ I (AdjunctionSpace k l φ) _
        (adjunctionChartedSpace φ h₁) E _ _ H _ I (AdjunctionSpace k l φ') _
        (adjunctionChartedSpace φ' h₂) n
        (fun z : AdjunctionSpace k l φ => h₂.symm.toFun (h₁.toFun z)) :=
      hf₂.comp hf₁
    refine hcomp.congr ?_
    intro z
    exact (h₂.left_inv (adjunctionCongr φ φ' h hφ z)).symm.trans
      (congrArg h₂.symm.toFun (hcomm z))
  have hinv : @ContMDiff 𝕜 _ E _ _ H _ I (AdjunctionSpace k l φ') _
      (adjunctionChartedSpace φ' h₂) E _ _ H _ I (AdjunctionSpace k l φ) _
      (adjunctionChartedSpace φ h₁) n (adjunctionCongr φ φ' h hφ).symm := by
    have hf₁ : @ContMDiff 𝕜 _ E _ _ H _ I Y _ _ E _ _ H _ I (AdjunctionSpace k l φ) _
        (adjunctionChartedSpace φ h₁) n h₁.symm :=
      contMDiff_adjunctionHomeomorph_symm I φ h₁
    have hf₂ : @ContMDiff 𝕜 _ E _ _ H _ I (AdjunctionSpace k l φ') _
        (adjunctionChartedSpace φ' h₂) E _ _ H _ I Y _ _ n h₂ :=
      contMDiff_adjunctionHomeomorph I φ' h₂
    have hcomp : @ContMDiff 𝕜 _ E _ _ H _ I (AdjunctionSpace k l φ') _
        (adjunctionChartedSpace φ' h₂) E _ _ H _ I (AdjunctionSpace k l φ) _
        (adjunctionChartedSpace φ h₁) n
        (fun z : AdjunctionSpace k l φ' => h₁.symm.toFun (h₂.toFun z)) :=
      hf₁.comp hf₂
    refine hcomp.congr ?_
    intro z
    have hz : h₂.toFun (adjunctionCongr φ φ' h hφ ((adjunctionCongr φ φ' h hφ).symm z)) =
        h₁.toFun ((adjunctionCongr φ φ' h hφ).symm z) := by
      exact hcomm ((adjunctionCongr φ φ' h hφ).symm z)
    have hmain : h₂.toFun z = h₁.toFun ((adjunctionCongr φ φ' h hφ).symm z) := by
      rw [← hz]
      exact congrArg h₂.toFun ((adjunctionCongr φ φ' h hφ).apply_symm_apply z).symm
    calc
      (adjunctionCongr φ φ' h hφ).symm z =
          h₁.symm.toFun (h₁.toFun ((adjunctionCongr φ φ' h hφ).symm z)) :=
        (h₁.left_inv ((adjunctionCongr φ φ' h hφ).symm z)).symm
      _ = h₁.symm.toFun (h₂.toFun z) := congrArg h₁.symm.toFun hmain.symm
  exact
    { toEquiv := adjunctionCongr φ φ' h hφ
      contMDiff_toFun := hto
      contMDiff_invFun := hinv }

end

end DifferentialGeometry.Topology.Handle
