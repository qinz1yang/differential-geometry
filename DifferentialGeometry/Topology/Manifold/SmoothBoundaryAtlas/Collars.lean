module

public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
public import DifferentialGeometry.Topology.Manifold.EuclideanBoundaryCoordinates
public import DifferentialGeometry.Topology.Manifold.InteriorChart
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.FiniteCollarFrontier
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas

section CollarAtlas

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def collarChart
    (e : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) I (Circle × ℝ) M ∞) (q : Circle)
    (positive : Bool) : PartialDiffeomorph I (𝓡 2) M (EuclideanSpace ℝ (Fin 2)) ∞ :=
  (e.symm.trans (PartialDiffeomorph.prod (PartialDiffeomorph.extendedChart (I := 𝓡 1) q)
    (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).toPartialDiffeomorph)).trans
      (signedNormalFirstDiffeomorph 1 positive).toPartialDiffeomorph

omit [IsManifold I ∞ M] in
private theorem collarChart_zero
    (e : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) I (Circle × ℝ) M ∞) (q : Circle)
    (positive : Bool) (y : M) :
    collarChart e q positive y 0 = if positive then (e.symm y).2 else -(e.symm y).2 := by
  change signedNormalFirstEquiv 1 positive (_, (e.symm y).2) 0 = _
  exact signedNormalFirstEquiv_zero 1 positive _

omit [IsManifold I ∞ M] in
private theorem collarChart_mem_source
    (e : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) I (Circle × ℝ) M ∞) (q : Circle)
    (positive : Bool) (hq : (q, (0 : ℝ)) ∈ e.source) :
    e (q, 0) ∈ (collarChart e q positive).source := by
  change ((e (q, 0) ∈ e.target ∧
    (e.symm (e (q, 0))).1 ∈ (extChartAt (𝓡 1) q).source ∧ True) ∧ True)
  refine ⟨⟨e.map_source hq, ?_, trivial⟩, trivial⟩
  exact (congrArg Prod.fst (e.left_inv hq)).symm ▸ mem_extChartAt_source q

omit [IsManifold I ∞ M] in
private theorem exists_collarChart_side
    (e : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) I (Circle × ℝ) M ∞)
    {r : ℝ} (hr : 0 < r) (hsource : univ ×ˢ Ioo (-r) r ⊆ e.source)
    {K : Set M} (positive : Bool)
    (hside : ∀ q t, t ∈ Ioo (-r) r → (e (q, t) ∈ K ↔ 0 ≤ if positive then t else -t))
    (q : Circle) :
    ∃ φ : PartialDiffeomorph I (𝓡 2) M (EuclideanSpace ℝ (Fin 2)) ∞,
      e (q, 0) ∈ φ.source ∧ ∀ y ∈ φ.source, y ∈ K ↔ 0 ≤ φ y 0 := by
  let V := e '' (univ ×ˢ Ioo (-r) r)
  have hVo : IsOpen V := e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (isOpen_univ.prod isOpen_Ioo) hsource
  let φ := PartialDiffeomorph.restrict (collarChart e q positive) V hVo
  have hqsource : (q, (0 : ℝ)) ∈ e.source := hsource ⟨mem_univ _, neg_lt_zero.mpr hr, hr⟩
  refine ⟨φ, ⟨collarChart_mem_source e q positive hqsource,
    (q, 0), ⟨mem_univ _, neg_lt_zero.mpr hr, hr⟩, rfl⟩, ?_⟩
  intro y hy
  obtain ⟨⟨z, t⟩, ⟨_, ht⟩, hzt⟩ := hy.2
  have hinv : e.symm y = (z, t) := hzt ▸ e.left_inv (hsource ⟨mem_univ _, ht⟩)
  have hcoord : φ y 0 = if positive then t else -t := by
    change collarChart e q positive y 0 = _
    rw [collarChart_zero]
    exact congrArg (fun p : Circle × ℝ => if positive then p.2 else -p.2) hinv
  rw [hcoord, ← hzt]
  exact hside z t ht

private theorem exists_positiveChart_of_isInteriorPoint {V : Set M} (hV : IsOpen V) {x : M}
    (hx : x ∈ V) (hxi : I.IsInteriorPoint x) :
    ∃ φ : PartialDiffeomorph I (𝓡 2) M (EuclideanSpace ℝ (Fin 2)) ∞,
      x ∈ φ.source ∧ φ.source ⊆ V ∧ ∀ y ∈ φ.source, 0 < φ y 0 := by
  let c := DifferentialGeometry.Manifold.interiorChart I ∞ x
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1) - c x
  let d := c.trans (translateDiffeomorph v).toPartialDiffeomorph
  have hxc : x ∈ c.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I ∞ x).mpr hxi
  have hxsource : x ∈ d.source := ⟨hxc, mem_univ _⟩
  have hxpos : 0 < d x 0 := by
    change 0 < (c x + v) 0
    simp [v]
  let W := (d.source ∩ d ⁻¹' {z | 0 < z 0}) ∩ V
  have hW : IsOpen W :=
    (d.toOpenPartialHomeomorph.isOpen_inter_preimage
      (isOpen_lt continuous_const (by fun_prop))).inter hV
  refine ⟨PartialDiffeomorph.restrict d W hW, ⟨hxsource, ⟨hxsource, hxpos⟩, hx⟩, ?_, ?_⟩
  · exact fun _ hy ↦ hy.2.2
  · exact fun _ hy ↦ hy.2.1.2

theorem exists_smoothBoundaryAtlas_of_collars [T2Space M] {ι : Type*} [Finite ι]
    (e : ι → PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) I (Circle × ℝ) M ∞)
    (hzero : ∀ i q, (q, (0 : ℝ)) ∈ (e i).source)
    (hdisjoint : Pairwise (fun i j => Disjoint
      (range (fun q : Circle => e i (q, 0))) (range (fun q : Circle => e j (q, 0)))))
    {K : Set M} (hregular : closure (interior K) = K)
    (hfrontier : frontier K ⊆ ⋃ i, range (fun q : Circle => e i (q, 0)))
    (hint : ∀ x ∈ interior K, I.IsInteriorPoint x) :
    Nonempty (SmoothBoundaryAtlas I 2 K) := by
  classical
  have hcharts : ∀ x : K, ∃ φ : PartialDiffeomorph I (𝓡 2) M (EuclideanSpace ℝ (Fin 2)) ∞,
      x.val ∈ φ.source ∧ ∀ y ∈ φ.source, y ∈ K ↔ 0 ≤ φ y 0 := by
    intro x
    by_cases hx : x.val ∈ interior K
    · obtain ⟨φ, hxφ, hφK, hpos⟩ :=
        exists_positiveChart_of_isInteriorPoint isOpen_interior hx (hint _ hx)
      exact ⟨φ, hxφ, fun y hy => iff_of_true (interior_subset (hφK hy)) (hpos y hy).le⟩
    · have hxf : x.val ∈ frontier K := ⟨subset_closure x.property, hx⟩
      obtain ⟨i, q, hq⟩ := mem_iUnion.mp (hfrontier hxf)
      obtain ⟨r, σ, hr, hσ, hsource, hside, _⟩ :=
        (frontier_eq_iUnion_of_finite_disjoint_collars
          (fun i => (e i).toOpenPartialHomeomorph) hzero hdisjoint hregular hfrontier).2
          i ⟨x.val, ⟨q, hq⟩, hxf⟩
      have hex : ∃ φ : PartialDiffeomorph I (𝓡 2) M (EuclideanSpace ℝ (Fin 2)) ∞,
          e i (q, 0) ∈ φ.source ∧ ∀ y ∈ φ.source, y ∈ K ↔ 0 ≤ φ y 0 := by
        rcases hσ with rfl | rfl
        · refine exists_collarChart_side (e i) hr hsource false ?_ q
          intro z t ht
          have h := hside z t ht
          change e i (z, t) ∈ K ↔ 1 * t ≤ 0 at h
          simpa only [one_mul, Bool.false_eq_true, ↓reduceIte, neg_nonneg] using h
        · refine exists_collarChart_side (e i) hr hsource true ?_ q
          intro z t ht
          have h := hside z t ht
          change e i (z, t) ∈ K ↔ -1 * t ≤ 0 at h
          simpa only [neg_one_mul, ↓reduceIte, neg_nonpos] using h
      obtain ⟨φ, hxφ, hφ⟩ := hex
      exact ⟨φ, hq ▸ hxφ, hφ⟩
  choose φ hmem hiff using hcharts
  exact ⟨⟨φ, hmem, hiff⟩⟩

end CollarAtlas

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
