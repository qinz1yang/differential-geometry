module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.BlockGeometryEuclideanUnfilled
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryMap
public import DifferentialGeometry.Geometry.Metric.Pullback.Local
public import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
public import DifferentialGeometry.Geometry.Hyperbolic.IdealTriangle
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set UpperHalfPlane
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ComplexConjugate

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData}

theorem planarFunction_neg_of_mem_planarOpen (hk : d.k = 3) {u : ℂ} (hu : u ∈ BlockCharts.planarOpen d.k) :
    planarFunction 3 u < 0 := by
  rw [hk] at hu
  exact (ConeFilling.chartPlanarOpen_three_iff u).1 hu

theorem mem_planarOpen_of_planarFunction_neg (hk : d.k = 3) {u : ℂ}
    (hu : planarFunction 3 u < 0) : u ∈ BlockCharts.planarOpen d.k := by
  rw [hk]
  exact (ConeFilling.chartPlanarOpen_three_iff u).2 hu

namespace BlockCharts.SeifertBlockCharts

theorem throughProduct_eq_chartProductMap (C : SeifertBlockCharts W d) {X : Type*}
    (G : X → ℂ × Circle) (hG : ∀ x, (G x).1 ∈ planarOpen d.k) {x : X}
    {y : planarOpen d.k × Circle} (h : G x = ((y.1 : ℂ), y.2)) :
    C.throughProduct G hG x = C.chartProductMap y := by
  have h1 : (⟨(G x).1, hG x⟩ : planarOpen d.k) = y.1 := Subtype.ext (congrArg Prod.fst h)
  unfold throughProduct
  rw [h1, show (G x).2 = y.2 from congrArg Prod.snd h]

theorem exists_mem_productRegion (C : SeifertBlockCharts W d) (h0 : d.fillingCount = 0)
    (x : W.pieceInterior ⊤) : (x : W.Carrier) ∈ C.productRegion := by
  rcases C.covers x x.2.2 with hx | ⟨m, -⟩
  · exact hx
  · have := m.2
    omega

end BlockCharts.SeifertBlockCharts

section Core

variable {F : ℂ → ℂ}

theorem coreFoldMap_mem_planarOpen (hk : d.k = 3)
    (hreal : ∀ i : Fin 3, ∀ z ∈ Hyperbolic.wall i, conj (F z) = F z)
    (hbij : Set.BijOn (fun z : ℍ => F z) Hyperbolic.idealTriangle
      {u : ℂ | planarFunction 3 u < 0 ∧ 0 ≤ u.im}) (p : ModelCoordinates) :
    (coreFoldMap F p).1 ∈ BlockCharts.planarOpen d.k := by
  have h : coreFold F (Hyperbolic.logPoint p) ∈ Set.range (coreFold F) := ⟨_, rfl⟩
  rw [range_coreFold hreal hbij] at h
  exact mem_planarOpen_of_planarFunction_neg hk h

theorem coreQuotientMap_mem_planarOpen (hk : d.k = 3)
    (hreal : ∀ i : Fin 3, ∀ z ∈ Hyperbolic.wall i, conj (F z) = F z)
    (hbij : Set.BijOn (fun z : ℍ => F z) Hyperbolic.idealTriangle
      {u : ℂ | planarFunction 3 u < 0 ∧ 0 ≤ u.im}) (q : PantsQuotient) :
    (coreQuotientMap hreal q).1 ∈ BlockCharts.planarOpen d.k := by
  obtain ⟨p, rfl⟩ := Quotient.mk''_surjective q
  exact coreFoldMap_mem_planarOpen hk hreal hbij p

theorem exists_coreQuotientMap_eq (hk : d.k = 3)
    (hreal : ∀ i : Fin 3, ∀ z ∈ Hyperbolic.wall i, conj (F z) = F z)
    (hbij : Set.BijOn (fun z : ℍ => F z) Hyperbolic.idealTriangle
      {u : ℂ | planarFunction 3 u < 0 ∧ 0 ≤ u.im}) (y : BlockCharts.planarOpen d.k × Circle) :
    ∃ q : PantsQuotient, coreQuotientMap hreal q = ((y.1 : ℂ), y.2) := by
  have hy : ((y.1 : ℂ), y.2) ∈ (pantsImage : Set (ℂ × Circle)) :=
    planarFunction_neg_of_mem_planarOpen hk y.1.2
  rw [← range_coreQuotientMap hreal hbij] at hy
  exact hy

end Core

section Regression

variable (C : BlockCharts.SeifertBlockCharts W d) (h0 : d.fillingCount = 0) (hk : d.k = 3)
  {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
  (hΔU : ∀ z : ℍ, z ∈ Hyperbolic.idealTriangle → (z : ℂ) ∈ U) (hF : ContDiffOn ℝ ∞ F U)
  (hwall : ∀ i : Fin 3, ∃ V : Set ℍ, IsOpen V ∧ Hyperbolic.wall i ⊆ V ∧
    ∀ z ∈ V, F ((Hyperbolic.wallReflection i • z : ℍ) : ℂ) = conj (F z))
  (hdet : ∀ z : ℍ, z ∈ Hyperbolic.idealTriangle → (fderiv ℝ F z).det ≠ 0)
  (hbij : Set.BijOn (fun z : ℍ => F z) Hyperbolic.idealTriangle
    {u : ℂ | planarFunction 3 u < 0 ∧ 0 ≤ u.im})

def coreChartFold : (⊤ : TopologicalSpace.Opens ModelCoordinates) → W.pieceInterior ⊤ :=
  C.foldThroughProduct ⊤ (coreFoldMap F)
    (fun p _ => coreFoldMap_mem_planarOpen hk (Geometry.Hyperbolic.conj_eq_of_mem_wall hwall) hbij p)

def coreChartQuotientMap : PantsQuotient → W.pieceInterior ⊤ :=
  C.throughProduct (coreQuotientMap (Geometry.Hyperbolic.conj_eq_of_mem_wall hwall))
    (coreQuotientMap_mem_planarOpen hk (Geometry.Hyperbolic.conj_eq_of_mem_wall hwall) hbij)

theorem coreChartFold_eq (p : (⊤ : TopologicalSpace.Opens ModelCoordinates)) :
    coreChartFold C hk hwall hbij p =
      coreChartQuotientMap C hk hwall hbij (Quotient.mk'' (p : ModelCoordinates)) :=
  rfl

include hU hΔU hF hdet in
theorem injective_coreChartQuotientMap :
    Function.Injective (coreChartQuotientMap C hk hwall hbij) := by
  have hreal := Geometry.Hyperbolic.conj_eq_of_mem_wall hwall
  have him : ∀ z : ℍ, z ∈ Hyperbolic.idealTriangle → 0 ≤ (F z).im := fun z hz => (hbij.mapsTo hz).2
  have hwim : ∀ z : ℍ, z ∈ Hyperbolic.idealTriangle → (F z).im = 0 → ∃ i, z ∈ Hyperbolic.wall i := fun z hz h =>
    Geometry.Hyperbolic.exists_mem_wall_of_im_eq_zero_mem_idealTriangle hU hΔU hF hdet him hz h
  intro q q' h
  exact injective_coreQuotientMap hreal hbij.injOn him hwim
    ((C.throughProduct_eq_iff _ _).1 h)

include h0 in
theorem surjective_coreChartQuotientMap :
    Function.Surjective (coreChartQuotientMap C hk hwall hbij) := by
  intro x
  obtain ⟨y, rfl⟩ := C.exists_chartProductMap_eq (C.exists_mem_productRegion h0 x)
  obtain ⟨q, hq⟩ := exists_coreQuotientMap_eq hk (Geometry.Hyperbolic.conj_eq_of_mem_wall hwall) hbij y
  exact ⟨q, C.throughProduct_eq_chartProductMap _ _ hq⟩

include h0 in
theorem surjective_coreChartFold : Function.Surjective (coreChartFold C hk hwall hbij) := by
  intro x
  obtain ⟨q, rfl⟩ := surjective_coreChartQuotientMap C h0 hk hwall hbij x
  obtain ⟨p, rfl⟩ := Quotient.mk''_surjective q
  exact ⟨⟨p, trivial⟩, rfl⟩

include hU hΔU hF hdet in
theorem isLocalDiffeomorph_coreChartQuotientMap :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (coreChartQuotientMap C hk hwall hbij) := by
  let _ := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
  exact C.isLocalDiffeomorph_throughProduct _ _
    (isLocalDiffeomorph_coreQuotientMap hU hΔU hF hwall hdet)

include hU hΔU hF hdet in
theorem isLocalDiffeomorph_coreChartFold :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (coreChartFold C hk hwall hbij) := by
  let _ := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
  have h := isLocalDiffeomorph_comp
    (isLocalDiffeomorph_comp (isLocalDiffeomorph_coreChartQuotientMap C hk hU hΔU hF hwall hdet
      hbij) (MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul (G := pantsGroup × Multiplicative ℤ) (M := ModelCoordinates) (n := ∞) (𝓡 3)))
    (isLocalDiffeomorph_subtype_val (⊤ : TopologicalSpace.Opens ModelCoordinates))
  exact h

include hU hΔU hF hwall hdet hbij in
theorem coreChartFold_pair (y y' : (⊤ : TopologicalSpace.Opens ModelCoordinates))
    (h : coreFoldMap F y = coreFoldMap F y') :
    ∃ γ : ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates,
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (coordinateModelMetric .hyperbolicProduct) γ =
        coordinateModelMetric .hyperbolicProduct ∧ γ (y : ModelCoordinates) = y' ∧
        ∃ V : TopologicalSpace.Opens ModelCoordinates, (y : ModelCoordinates) ∈ V ∧
          (V : Set ModelCoordinates) ⊆ (⊤ : TopologicalSpace.Opens ModelCoordinates) ∧
          Set.MapsTo γ (V : Set ModelCoordinates) (⊤ : TopologicalSpace.Opens ModelCoordinates) ∧
          ∀ z ∈ V, coreFoldMap F (γ z) = coreFoldMap F z := by
  have hreal := Geometry.Hyperbolic.conj_eq_of_mem_wall hwall
  have him : ∀ z : ℍ, z ∈ Hyperbolic.idealTriangle → 0 ≤ (F z).im := fun z hz => (hbij.mapsTo hz).2
  have hwim : ∀ z : ℍ, z ∈ Hyperbolic.idealTriangle → (F z).im = 0 → ∃ i, z ∈ Hyperbolic.wall i := fun z hz h =>
    Geometry.Hyperbolic.exists_mem_wall_of_im_eq_zero_mem_idealTriangle hU hΔU hF hdet him hz h
  have hq : (Quotient.mk'' (y : ModelCoordinates) : PantsQuotient) =
      Quotient.mk'' (y' : ModelCoordinates) :=
    injective_coreQuotientMap hreal hbij.injOn him hwim h
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.eq''.1 hq))
  refine ⟨MulAction.smulDiffeomorph (n := ∞) (𝓡 3) γ⁻¹, pullbackMetric_pants_smul γ⁻¹, ?_, ⊤,
    trivial, fun _ _ => trivial, fun _ _ => trivial, fun z _ => coreFoldMap_smul hreal γ⁻¹ z⟩
  change γ⁻¹ • (y : ModelCoordinates) = y'
  rw [inv_smul_eq_iff, hγ]

def unfilledCoreInteriorGeometryOfCharts : W.InteriorGeometry ⊤ := by
  letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
  letI := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior ⊤)
  have hFl := isLocalDiffeomorph_coreChartFold C hk hU hΔU hF hwall hdet hbij
  have hsurj := surjective_coreChartFold C h0 hk hwall hbij
  have hcompat := C.metricFiberCompatible_foldThroughProduct
    (coordinateModelMetric .hyperbolicProduct) ⊤ (coreFoldMap F) _ hFl
    (coreChartFold_pair hU hΔU hF hwall hdet hbij)
  have hQ := isLocalDiffeomorph_coreChartQuotientMap C hk hU hΔU hF hwall hdet hbij
  let Φ := hQ.diffeomorphOfBijective
    ⟨injective_coreChartQuotientMap C hk hU hΔU hF hwall hdet hbij,
      surjective_coreChartQuotientMap C h0 hk hwall hbij⟩
  have hmetric : foldMetric ((coordinateModelMetric .hyperbolicProduct).restrictOpen ⊤)
      (coreChartFold C hk hwall hbij) hFl hsurj hcompat =
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross pantsQuotientGeometry.metric Φ.symm := by
    apply localPullMetric_injective_of_surjective _ hFl hsurj
    refine (foldMetric_pullback _ _ hFl hsurj hcompat).trans ?_
    symm
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_localPullMetric,
      localPullMetric_comp _ _ _ _ _ (isLocalDiffeomorph_comp Φ.symm.isLocalDiffeomorph hFl)]
    have hmk := MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul (G := pantsGroup × Multiplicative ℤ) (M := ModelCoordinates) (n := ∞) (𝓡 3)
    have hval := isLocalDiffeomorph_subtype_val (I := 𝓡 3)
      (⊤ : TopologicalSpace.Opens ModelCoordinates)
    rw [localPullMetric_congr_fun _ _ (isLocalDiffeomorph_comp hmk hval) (funext fun p => by
      change Φ.symm (Φ (Quotient.mk'' (p : ModelCoordinates))) = _
      rw [Φ.symm_apply_apply]
      rfl), ← localPullMetric_comp _ _ _ hmk hval]
    erw [localPullMetric_quotientMetric (coordinateModelMetric .hyperbolicProduct)
      pullbackMetric_pants_smul]
    exact localPullMetric_subtype_val _ _
  exact GeometricStructure.ofFold ((coordinateModelMetric .hyperbolicProduct).restrictOpen ⊤)
    ((coordinateModelMetric_hasThurstonAtlas .hyperbolicProduct).restrictOpen ⊤) (by decide)
    (coreChartFold C hk hwall hbij) hFl hsurj hcompat
    (by
      rw [hmetric]
      exact DifferentialGeometry.Geometry.Metric.riemannianMetricComplete_pullbackMetricCross
        pantsQuotientGeometry.complete Φ.symm)

theorem unfilledCoreInteriorGeometryOfCharts_model :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
    letI := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior ⊤)
    (unfilledCoreInteriorGeometryOfCharts C h0 hk hU hΔU hF hwall hdet hbij).model =
      ThurstonModel.hyperbolicProduct :=
  rfl

end Regression

theorem SeifertBlock.exists_unfilledCoreInteriorGeometry (B : SeifertBlock W d)
    (h0 : d.fillingCount = 0) (hk : d.k = 3) :
    ∃ G : W.InteriorGeometry ⊤,
      letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
      letI := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior ⊤)
      G.model = ThurstonModel.hyperbolicProduct := by
  obtain ⟨F, hF1, hF2, hF3, hF4, hF5, hF6⟩ := exists_foldCore
  have hwall := fold_hwall hF1
  have hbij : Set.BijOn (fun z : ℍ => F z) Hyperbolic.idealTriangle
      {u : ℂ | planarFunction 3 u < 0 ∧ 0 ≤ u.im} := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      exact hF5 ((coe_mem_triangleSet_iff z).2 hz)
    · intro z hz z' hz' h
      exact UpperHalfPlane.ext (hF4 ((coe_mem_triangleSet_iff z).2 hz)
        ((coe_mem_triangleSet_iff z').2 hz') h)
    · intro u hu
      obtain ⟨z, hz, rfl⟩ := fold_surjOn hF1 hF2 hF3 hF6 hwall u hu
      exact ⟨⟨z, hz.1⟩, (coe_mem_triangleSet_iff _).1 hz, rfl⟩
  exact ⟨unfilledCoreInteriorGeometryOfCharts (B.unfilledCharts h0) h0 hk
      (U := {z : ℂ | 0 < z.im}) (isOpen_lt continuous_const Complex.continuous_im)
      (fun z _ => z.im_pos) (fun z hz => (hF2 z hz).contDiffWithinAt) hwall
      (fun z _ => hF3 z z.im_pos) hbij,
    unfilledCoreInteriorGeometryOfCharts_model _ h0 hk _ _ _ hwall _ hbij⟩

theorem unfilledCoreInteriorGeometry_model_eq_routeQ (C : BlockCharts.SeifertBlockCharts W d)
    (h0 : d.fillingCount = 0) (hk : d.k = 3) {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hΔU : ∀ z : ℍ, z ∈ Hyperbolic.idealTriangle → (z : ℂ) ∈ U) (hF : ContDiffOn ℝ ∞ F U)
    (hwall : ∀ i : Fin 3, ∃ V : Set ℍ, IsOpen V ∧ Hyperbolic.wall i ⊆ V ∧
      ∀ z ∈ V, F ((Hyperbolic.wallReflection i • z : ℍ) : ℂ) = conj (F z))
    (hdet : ∀ z : ℍ, z ∈ Hyperbolic.idealTriangle → (fderiv ℝ F z).det ≠ 0)
    (hbij : Set.BijOn (fun z : ℍ => F z) Hyperbolic.idealTriangle
      {u : ℂ | planarFunction 3 u < 0 ∧ 0 ≤ u.im}) :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior ⊤)
    letI := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior ⊤)
    (unfilledCoreInteriorGeometryOfCharts C h0 hk hU hΔU hF hwall hdet hbij).model =
      (unfilledPantsBlockGeometry C h0 hk).model :=
  rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
