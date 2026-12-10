module

public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Thurston.FlatPrime
public import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedral
public import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover
public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CompactnessData
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusRefibration
public import DifferentialGeometry.Topology.VectorBundle.DiscCoreTransport
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen
public import DifferentialGeometry.Geometry.Operator.Gradient.RegularSublevel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MobiusBlockPresentation
public import DifferentialGeometry.Geometry.Comparison.Soul.PointOutwardNormalFlow
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalBundleRiemannian
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalFlowOpenCore

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveSublevelTypes

open Set Filter Bundle Metric Function Manifold
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.VectorBundle
open DifferentialGeometry.Topology.Manifold

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
local notation "E2" => EuclideanSpace ℝ (Fin 2)

def CompactModelSublevel {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    (oM : ManifoldOrientation I3 M 3) (Nc : Type) [TopologicalSpace Nc] [ChartedSpace E3 Nc]
    (A : Set M) : Prop :=
  A = univ ∧ CompactSpace Nc ∧ Nonempty (Diffeomorph I3 I3 M Nc ∞) ∧
    ∃ P : ConnectedClosedOrientedManifold.{0} 3, IsCompactNonnegativeType P ∧
      ∃ Φ : Diffeomorph I3 I3 M P.Carrier ∞, Φ.preservesOrientation oM P.orientation

def PointSoulCoreSublevel {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] (Nc : Type) [TopologicalSpace Nc]
    [ChartedSpace E3 Nc] (A : Set M) : Prop :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (V : (Fin 0 → ℝ) → Type)
    (_ : ∀ s, NormedAddCommGroup (V s)) (_ : ∀ s, InnerProductSpace ℝ (V s))
    (_ : TopologicalSpace (TotalSpace F V)) (_ : FiberBundle F V)
    (_ : VectorBundle ℝ F V) (_ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, Fin 0 → ℝ))
    (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin 0 → ℝ) ∞ F V)
    (D : Diffeomorph (𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, F)) I3 (TotalSpace F V) Nc ∞)
    (hd : Module.finrank ℝ ((Fin 0 → ℝ) × F) = 2 + 1) (T₀ : ℝ) (hT₀ : 0 < T₀)
    (Ψ : PartialDiffeomorph I3 I3 M Nc ∞),
    A ⊆ Ψ.source ∧ Ψ '' A = {y | ‖(D.symm y).2‖ ≤ T₀} ∧
    letI := discCoreChartedSpace D hd T₀ hT₀
    letI := DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2
    ∃ Φ : Diffeomorph (morseModelWithCornersHalfSpace 2) (𝓡∂ 3)
        {y : Nc // ‖(D.symm y).2‖ ≤ T₀} (ClosedCell 3) ∞,
      (∀ y, T₀ * ‖(Φ y).val‖ = ‖(D.symm y.val).2‖) ∧
      ∀ y, ‖(D.symm y.val).2‖ = T₀ ↔ ‖(Φ y).val‖ = 1

def CircleSoulCoreSublevel {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] (Nc : Type) [TopologicalSpace Nc]
    [ChartedSpace E3 Nc] (A : Set M) : Prop :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (V : AddCircle (1 : ℝ) → Type)
    (_ : ∀ s, NormedAddCommGroup (V s)) (_ : ∀ s, InnerProductSpace ℝ (V s))
    (_ : TopologicalSpace (TotalSpace F V)) (_ : FiberBundle F V)
    (_ : VectorBundle ℝ F V) (_ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℝ))
    (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ F V)
    (D : Diffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) I3 (TotalSpace F V) Nc ∞)
    (hd : Module.finrank ℝ (ℝ × F) = 2 + 1) (T₀ : ℝ) (hT₀ : 0 < T₀)
    (Ψ : PartialDiffeomorph I3 I3 M Nc ∞),
    A ⊆ Ψ.source ∧ Ψ '' A = {y | ‖(D.symm y).2‖ ≤ T₀} ∧
    letI := discCoreChartedSpace D hd T₀ hT₀
    ∃ Φ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{0}.model
        (morseModelWithCornersHalfSpace 2) DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{0}.Carrier
        {y : Nc // ‖(D.symm y).2‖ ≤ T₀} ∞,
      ∀ y : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{0}.Carrier,
        ThreeManifold.cliffordHeight (y : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusSet.{0}).val = 0 ↔
          ‖(D.symm (Φ y).val).2‖ = T₀

def ProjectiveSoulCoreSublevel {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] (Nc : Type) [TopologicalSpace Nc]
    [ChartedSpace E3 Nc] (A : Set M) : Prop :=
  ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace E2 B) (_ : IsManifold (𝓡 2) ∞ B)
    (_ : CompactSpace B) (_ : T2Space B) (_ : ConnectedSpace B),
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (V : B → Type)
      (_ : ∀ s, NormedAddCommGroup (V s)) (_ : ∀ s, InnerProductSpace ℝ (V s))
      (_ : TopologicalSpace (TotalSpace F V)) (_ : FiberBundle F V)
      (_ : VectorBundle ℝ F V) (_ : ContMDiffVectorBundle ∞ F V (𝓡 2))
      (_ : IsContMDiffRiemannianBundle (𝓡 2) ∞ F V)
      (D : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, F)) I3 (TotalSpace F V) Nc ∞)
      (hd : Module.finrank ℝ (E2 × F) = 2 + 1) (T₀ : ℝ) (hT₀ : 0 < T₀)
      (Ψ : PartialDiffeomorph I3 I3 M Nc ∞),
      A ⊆ Ψ.source ∧ Ψ '' A = {y | ‖(D.symm y).2‖ ≤ T₀} ∧
      letI := discCoreChartedSpace D hd T₀ hT₀
      ∃ (cb : OrientedBallChart projectiveThreeSpaceLift.{0}.toClosedOrientedManifold)
        (f : {y : Nc // ‖(D.symm y).2‖ ≤ T₀} → projectiveThreeSpaceLift.{0}.Carrier),
        IsSmoothEmbedding (morseModelWithCornersHalfSpace 2) (𝓡 3) ∞ f ∧
        range f = {w | w ∉ cb.chart '' Metric.ball (0 : E3) 1} ∧
        ∀ y, f y ∈ cb.chart '' Metric.sphere (0 : E3) 1 ↔ ‖(D.symm y.val).2‖ = T₀

def KleinSoulCoreSublevel {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] (Nc : Type) [TopologicalSpace Nc]
    [ChartedSpace E3 Nc] (A : Set M) : Prop :=
  ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace E2 B) (_ : IsManifold (𝓡 2) ∞ B)
    (_ : CompactSpace B) (_ : T2Space B) (_ : ConnectedSpace B),
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (V : B → Type)
      (_ : ∀ s, NormedAddCommGroup (V s)) (_ : ∀ s, InnerProductSpace ℝ (V s))
      (_ : TopologicalSpace (TotalSpace F V)) (_ : FiberBundle F V)
      (_ : VectorBundle ℝ F V) (_ : ContMDiffVectorBundle ∞ F V (𝓡 2))
      (_ : IsContMDiffRiemannianBundle (𝓡 2) ∞ F V)
      (D : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, F)) I3 (TotalSpace F V) Nc ∞)
      (hd : Module.finrank ℝ (E2 × F) = 2 + 1) (T₀ : ℝ) (hT₀ : 0 < T₀)
      (Ψ : PartialDiffeomorph I3 I3 M Nc ∞),
      A ⊆ Ψ.source ∧ Ψ '' A = {y | ‖(D.symm y).2‖ ≤ T₀} ∧
      letI := discCoreChartedSpace D hd T₀ hT₀
      ∃ Φ : Diffeomorph (morseModelWithCornersHalfSpace 2) (𝓡∂ 3)
          {y : Nc // ‖(D.symm y).2‖ ≤ T₀} DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleSet.{0} ∞,
        ∀ y, ‖(D.symm y.val).2‖ = T₀ ↔ DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleFunction (Φ y).val = 0

end DifferentialGeometry.Geometry.Collapse

end MoveSublevelTypes

section MoveSublevelFaceTypes

open Set Filter Bundle Metric Function Manifold Topology
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.VectorBundle

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

section Level

variable {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [IsContMDiffRiemannianBundle IB ∞ F V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
  {Nc : Type*} [TopologicalSpace Nc] [ChartedSpace E3 Nc]

def frontierHomeomorphDiscLevel
    (D : Diffeomorph (IB.prod 𝓘(ℝ, F)) I3 (TotalSpace F V) Nc ∞) {T₀ : ℝ} (hT₀ : 0 < T₀)
    (Ψ : PartialDiffeomorph I3 I3 M Nc ∞) {A : Set M} (hA : IsClosed A) (hAs : A ⊆ Ψ.source)
    (hΨA : Ψ '' A = {y | ‖(D.symm y).2‖ ≤ T₀}) :
    frontier A ≃ₜ {y : Nc | ‖(D.symm y).2‖ = T₀} := by
  have hu : Continuous fun y : Nc => ‖(D.symm y).2‖ :=
    continuous_discCoreRadius D
  have hcl : IsClosed (Ψ '' A) := by
    rw [hΨA]
    exact isClosed_le hu continuous_const
  have hfr := Operator.partialDiffeomorph_image_frontier_of_subset_source Ψ hA hAs hcl
  have hfd : frontier {y : Nc | ‖(D.symm y).2‖ ≤ T₀} = {y : Nc | ‖(D.symm y).2‖ = T₀} :=
    Operator.frontier_discCore_eq D.toHomeomorph hu hT₀
  rw [hΨA, hfd] at hfr
  exact Ψ.toOpenPartialHomeomorph.homeomorphOfImageSubsetSource
    (hA.frontier_subset.trans hAs) hfr

def homeomorphSetOfIff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    {P : X → Prop} {Q : Y → Prop} (hPQ : ∀ x, P x ↔ Q (h x)) : {x | P x} ≃ₜ {y | Q y} :=
  (h.image {x | P x}).trans (Homeomorph.setCongr (by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hPQ x).mp hx
    · intro hy
      refine ⟨h.symm y, (hPQ _).mpr ?_, h.apply_symm_apply y⟩
      rw [h.apply_symm_apply]
      exact hy))

def levelHomeomorphSubtype {Y : Type*} [TopologicalSpace Y] {q P : Y → Prop}
    (hPq : ∀ y, P y → q y) : {y : Y | P y} ≃ₜ {z : {y : Y // q y} | P z.val} :=
  ((Topology.IsEmbedding.subtypeVal (p := q)).homeomorphImage {z : {y : Y // q y} | P z.val}).trans
    (Homeomorph.setCongr (by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hy
        exact ⟨⟨y, hPq y hy⟩, hy, rfl⟩)) |>.symm
end Level

section Cases

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
  {Nc : Type} [TopologicalSpace Nc] [ChartedSpace E3 Nc] {A : Set M}

def closedCellLevelHomeomorph :
    {w : ClosedCell 3 | ‖w.val‖ = 1} ≃ₜ Metric.sphere (0 : E3) 1 :=
  ((Topology.IsEmbedding.subtypeVal (p := fun x : E3 => ‖x‖ ≤ 1)).homeomorphImage
    {w : ClosedCell 3 | ‖w.val‖ = 1}).trans (Homeomorph.setCongr (by
      ext x
      rw [mem_sphere_zero_iff_norm]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hx
        exact ⟨⟨x, le_of_eq hx⟩, hx, rfl⟩))

protected theorem PointSoulCoreSublevel.frontier_sphere (hA : IsClosed A)
    (h : PointSoulCoreSublevel Nc A) : Nonempty (frontier A ≃ₜ Metric.sphere (0 : E3) 1) := by
  obtain ⟨F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, hd, T₀, hT₀, Ψ, hAs, hΨA, Φ, -,
    hΦ⟩ := h
  have e1 := frontierHomeomorphDiscLevel D hT₀ Ψ hA hAs hΨA
  have e2 := levelHomeomorphSubtype (Y := Nc) (q := fun y => ‖(D.symm y).2‖ ≤ T₀)
    (P := fun y => ‖(D.symm y).2‖ = T₀) (fun y hy => le_of_eq hy)
  let := discCoreChartedSpace D hd T₀ hT₀
  let := DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2
  have e3 := homeomorphSetOfIff Φ.toHomeomorph
    (P := fun z : {y : Nc // ‖(D.symm y).2‖ ≤ T₀} => ‖(D.symm z.val).2‖ = T₀)
    (Q := fun w : ClosedCell 3 => ‖w.val‖ = 1) (fun z => hΦ z)
  exact ⟨e1.trans (e2.trans (e3.trans closedCellLevelHomeomorph))⟩

def solidTorusLevelHomeomorph :
    {y : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusSet.{0} | ThreeManifold.cliffordHeight y.val = 0} ≃ₜ
      (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := by
  have hemb : Topology.IsEmbedding DifferentialGeometry.Topology.ThreeManifold.GraphManifold.cliffordTorusPoint.{0} :=
    (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.continuous_cliffordTorusPoint.isClosedEmbedding
      DifferentialGeometry.Topology.ThreeManifold.GraphManifold.cliffordTorusPoint_injective).isEmbedding
  have hr : range DifferentialGeometry.Topology.ThreeManifold.GraphManifold.cliffordTorusPoint.{0} =
      {y : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusSet.{0} | ThreeManifold.cliffordHeight y.val = 0} := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact DifferentialGeometry.Topology.ThreeManifold.GraphManifold.cliffordHeight_cliffordTorusPoint t
    · intro hy
      exact DifferentialGeometry.Topology.ThreeManifold.GraphManifold.exists_cliffordTorusPoint_eq hy
  exact ((hemb.toHomeomorph.trans (Homeomorph.setCongr hr)).symm).trans
    (Homeomorph.prodCongr (AddCircle.homeomorphCircle one_ne_zero).symm
      (AddCircle.homeomorphCircle one_ne_zero).symm)

theorem CircleSoulCoreSublevel.frontier_torus (hA : IsClosed A)
    (h : CircleSoulCoreSublevel Nc A) :
    Nonempty (frontier A ≃ₜ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) := by
  obtain ⟨F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, hd, T₀, hT₀, Ψ, hAs, hΨA, Φ, hΦ⟩ := h
  have e1 := frontierHomeomorphDiscLevel D hT₀ Ψ hA hAs hΨA
  have e2 := levelHomeomorphSubtype (Y := Nc) (q := fun y => ‖(D.symm y).2‖ ≤ T₀)
    (P := fun y => ‖(D.symm y).2‖ = T₀) (fun y hy => le_of_eq hy)
  let := discCoreChartedSpace D hd T₀ hT₀
  have e3 := homeomorphSetOfIff Φ.toHomeomorph
    (P := fun y : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusCarrier.{0}.Carrier =>
      ThreeManifold.cliffordHeight (y : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.solidTorusSet.{0}).val = 0)
    (Q := fun z : {y : Nc // ‖(D.symm y).2‖ ≤ T₀} => ‖(D.symm z.val).2‖ = T₀) (fun y => hΦ y)
  exact ⟨e1.trans (e2.trans (e3.symm.trans solidTorusLevelHomeomorph))⟩

protected theorem ProjectiveSoulCoreSublevel.frontier_sphere (hA : IsClosed A)
    (h : ProjectiveSoulCoreSublevel Nc A) :
    Nonempty (frontier A ≃ₜ Metric.sphere (0 : E3) 1) := by
  obtain ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, hd, T₀, hT₀,
    Ψ, hAs, hΨA, cb, f, hf, hrange, hiff⟩ := h
  have e1 := frontierHomeomorphDiscLevel D hT₀ Ψ hA hAs hΨA
  have e2 := levelHomeomorphSubtype (Y := Nc) (q := fun y => ‖(D.symm y).2‖ ≤ T₀)
    (P := fun y => ‖(D.symm y).2‖ = T₀) (fun y hy => le_of_eq hy)
  let := discCoreChartedSpace D hd T₀ hT₀
  have hsph : Metric.sphere (0 : E3) 1 ⊆ cb.chart.source := fun x hx =>
    cb.closedBall_subset_source (by
      rw [mem_closedBall, dist_zero_right]
      rw [mem_sphere_zero_iff_norm] at hx
      exact hx.le.trans (by norm_num))
  have himg : f '' {z : {y : Nc // ‖(D.symm y).2‖ ≤ T₀} | ‖(D.symm z.val).2‖ = T₀} =
      cb.chart '' Metric.sphere (0 : E3) 1 := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hiff z).mpr hz
    · rintro ⟨x, hx, rfl⟩
      have hnot : cb.chart x ∈ {w | w ∉ cb.chart '' Metric.ball (0 : E3) 1} := by
        rintro ⟨y, hy, hyx⟩
        have hyx' := cb.chart.toOpenPartialHomeomorph.injOn (cb.ball_subset_source hy)
          (hsph hx) hyx
        rw [mem_ball_zero_iff] at hy
        rw [mem_sphere_zero_iff_norm] at hx
        rw [hyx'] at hy
        exact (ne_of_lt hy) hx
      rw [← hrange] at hnot
      obtain ⟨z, hz⟩ := hnot
      exact ⟨z, (hiff z).mp (hz ▸ ⟨x, hx, rfl⟩), hz⟩
  have e3 := (hf.isEmbedding.homeomorphImage
    {z : {y : Nc // ‖(D.symm y).2‖ ≤ T₀} | ‖(D.symm z.val).2‖ = T₀}).trans
      (Homeomorph.setCongr himg)
  have e4 := (cb.chart.toOpenPartialHomeomorph.homeomorphOfImageSubsetSource hsph rfl).symm
  exact ⟨e1.trans (e2.trans (e3.trans e4))⟩

def mobiusBundleLevelHomeomorph :
    {w : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleSet.{0} | DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleFunction w.val = 0} ≃ₜ
      (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := by
  let τ : DifferentialGeometry.Topology.Torus → DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleSet.{0} := fun t =>
    DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusExternalCollar.{0} (t, DifferentialGeometry.Topology.ThreeManifold.halfZero)
  have hsrc : ∀ t, (t, DifferentialGeometry.Topology.ThreeManifold.halfZero) ∈ DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusExternalCollar.{0}.source :=
    fun t => by
      rw [DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusExternalCollar_source]
      exact DifferentialGeometry.Topology.ThreeManifold.GraphManifold.zero_mem_halfCollarSource t
  have hcont : Continuous τ :=
    (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusExternalCollar.{0}.contMDiffOn.comp_contMDiff
      (contMDiff_id.prodMk contMDiff_const) hsrc).continuous
  have hinj : Injective τ := fun t t' h => congrArg Prod.fst
    (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusExternalCollar.{0}.toOpenPartialHomeomorph.injOn (hsrc t) (hsrc t') h)
  have hr : range τ =
      {w : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleSet.{0} | DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleFunction w.val = 0} := by
    ext w
    exact (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.isBoundaryPoint_iff_external w).symm.trans
      (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleSet_isBoundaryPoint_iff w)
  exact (((hcont.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hr)).symm).trans
    (Homeomorph.prodCongr (AddCircle.homeomorphCircle one_ne_zero).symm
      (AddCircle.homeomorphCircle one_ne_zero).symm)

theorem KleinSoulCoreSublevel.frontier_torus (hA : IsClosed A)
    (h : KleinSoulCoreSublevel Nc A) :
    Nonempty (frontier A ≃ₜ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) := by
  obtain ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, hd, T₀, hT₀,
    Ψ, hAs, hΨA, Φ, hΦ⟩ := h
  have e1 := frontierHomeomorphDiscLevel D hT₀ Ψ hA hAs hΨA
  have e2 := levelHomeomorphSubtype (Y := Nc) (q := fun y => ‖(D.symm y).2‖ ≤ T₀)
    (P := fun y => ‖(D.symm y).2‖ = T₀) (fun y hy => le_of_eq hy)
  let := discCoreChartedSpace D hd T₀ hT₀
  have e3 := homeomorphSetOfIff Φ.toHomeomorph
    (P := fun z : {y : Nc // ‖(D.symm y).2‖ ≤ T₀} => ‖(D.symm z.val).2‖ = T₀)
    (Q := fun w : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleSet.{0} => DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.mobiusBundleFunction w.val = 0)
    (fun z => hΦ z)
  exact ⟨e1.trans (e2.trans (e3.trans mobiusBundleLevelHomeomorph))⟩

theorem CompactModelSublevel.frontier_eq_empty [IsManifold I3 ∞ M]
    {oM : ManifoldOrientation I3 M 3}
    (h : CompactModelSublevel oM Nc A) : frontier A = ∅ := by
  rw [h.1, frontier_univ]
theorem zero_sublevel_frontier_type [IsManifold I3 ∞ M] {oM : ManifoldOrientation I3 M 3}
    (hA : IsClosed A)
    (h : CompactModelSublevel oM Nc A ∨ PointSoulCoreSublevel Nc A ∨ CircleSoulCoreSublevel Nc A ∨
      ProjectiveSoulCoreSublevel Nc A ∨ KleinSoulCoreSublevel Nc A) :
    (A = univ ∧ frontier A = ∅) ∨ Nonempty (frontier A ≃ₜ Metric.sphere (0 : E3) 1) ∨
      Nonempty (frontier A ≃ₜ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) := by
  rcases h with h | h | h | h | h
  · exact Or.inl ⟨h.1, h.frontier_eq_empty⟩
  · exact Or.inr (Or.inl (h.frontier_sphere hA))
  · exact Or.inr (Or.inr (h.frontier_torus hA))
  · exact Or.inr (Or.inl (h.frontier_sphere hA))
  · exact Or.inr (Or.inr (h.frontier_torus hA))

end Cases
end DifferentialGeometry.Geometry.Collapse

end MoveSublevelFaceTypes

end
