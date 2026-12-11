module

public import DifferentialGeometry.Topology.Diffeomorph.Product
public import DifferentialGeometry.Topology.Manifold.FiniteCollarBoundaryAtlas
public import DifferentialGeometry.Topology.Manifold.HalfLine
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Maps
public import DifferentialGeometry.Topology.Manifold.SmoothModelTransport
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Inclusion
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Orientation
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Foundations
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Order.OrderClosed

public section

noncomputable section

open Set DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

private theorem exists_smoothBoundaryAtlas_of_torus_collars
    {M ι : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [Finite ι]
    (P : ι → PartialDiffeomorph signedCollarModel (𝓡 3) (Torus × ℝ) M ∞)
    (hzero : ∀ i q, (q, (0 : ℝ)) ∈ (P i).source)
    (hdisjoint : Pairwise (fun i j => Disjoint
      (range (fun q : Torus => P i (q, 0))) (range (fun q : Torus => P j (q, 0)))))
    {K : Set M} (hregular : closure (interior K) = K)
    (hfrontier : frontier K ⊆ ⋃ i, range (fun q : Torus => P i (q, 0))) :
    ∃ C : SmoothBoundaryAtlas (𝓡 3) 3 K,
      ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K := by
  let L : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 2) :=
    ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))).prodCongr
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ))).trans (normalFirstEquiv 1)
  let e := torusModel.toHomeomorph.trans L.toHomeomorph
  have hc : ∀ y, (𝓡 2) (e y) = L (torusModel y) := fun _ => rfl
  let CT := DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph (M := Torus) e
  let DT : let _ := CT; Diffeomorph (𝓡 2) torusModel Torus Torus ∞ := by
    let _ := CT
    refine ⟨Equiv.refl Torus, ?_, ?_⟩
    · exact (DifferentialGeometry.Manifold.contMDiff_chartedSpaceTransHomeomorph_iff
        torusModel (𝓡 2) e L hc (𝓡 2) (f := id)).mp contMDiff_id
    · exact (DifferentialGeometry.Manifold.contMDiff_chartedSpaceTransHomeomorph_iff
        torusModel (𝓡 2) e L hc torusModel (f := id)).mpr contMDiff_id
  let _ := CT
  let _ : IsManifold (𝓡 2) ∞ Torus :=
    DifferentialGeometry.Manifold.isManifold_transHomeomorph
      torusModel (𝓡 2) e L hc
  let Q (i : ι) : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (Torus × ℝ) M ∞ :=
    (DT.prodCongrCross (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).toPartialDiffeomorph.trans (P i)
  apply exists_smoothBoundaryAtlas_of_finite_disjoint_collars Q
  · intro i q
    exact ⟨mem_univ _, hzero i q⟩
  · exact hdisjoint
  · exact hregular
  · exact hfrontier

private theorem exists_halfCollar_of_signedChart
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {K : Set M} (A : SmoothBoundaryAtlas (𝓡 3) 3 K)
    (φ : PartialDiffeomorph signedCollarModel (𝓡 3) (Torus × ℝ) M ∞)
    (hsource : φ.source = {z | z.2 < 1})
    (hside : ∀ z ∈ φ.source, φ z ∈ K ↔ 0 ≤ z.2) :
    let _ := A.toChartedSpace
    ∃ ψ : PartialDiffeomorph halfCollarModel (𝓡∂ 3)
        (Torus × EuclideanHalfSpace 1) K ∞,
      ψ.source = halfCollarSource ∧ ψ.target = Subtype.val ⁻¹' φ.target ∧
      (∀ p ∈ halfCollarSource, (ψ p).val = φ (p.1, p.2.val 0)) ∧
      ∀ y ∈ ψ.target,
        ((ψ.symm y).1, (ψ.symm y).2.val 0) = φ.symm y.val := by
  classical
  let _ := A.toChartedSpace
  have hs (p : Torus × EuclideanHalfSpace 1) (hp : p ∈ halfCollarSource) :
      (p.1, p.2.val 0) ∈ φ.source := by
    rw [hsource]
    exact hp
  have h0 : (((1, 1) : Torus), (0 : ℝ)) ∈ φ.source := by
    rw [hsource]
    change (0 : ℝ) < 1
    exact zero_lt_one
  let x₀ : K := ⟨φ (((1, 1) : Torus), (0 : ℝ)), (hside _ h0).mpr le_rfl⟩
  let f : Torus × EuclideanHalfSpace 1 → K := fun p =>
    if hp : φ (p.1, p.2.val 0) ∈ K then ⟨φ (p.1, p.2.val 0), hp⟩ else x₀
  let g : K → Torus × EuclideanHalfSpace 1 := fun y =>
    ((φ.symm y.val).1, Manifold.halfSpaceOneLift (φ.symm y.val).2)
  have hf (p : Torus × EuclideanHalfSpace 1) (hp : p ∈ halfCollarSource) :
      (f p).val = φ (p.1, p.2.val 0) := by
    dsimp only [f]
    rw [dite_eq_left ((hside _ (hs p hp)).mpr p.2.property)]
  have ht (y : K) (hy : y.val ∈ φ.target) : 0 ≤ (φ.symm y.val).2 :=
    (hside _ (φ.map_target hy)).mp (by rw [φ.right_inv hy]; exact y.property)
  have hg (y : K) (hy : y.val ∈ φ.target) :
      ((g y).1, (g y).2.val 0) = φ.symm y.val := by
    apply Prod.ext
    · rfl
    · change max (φ.symm y.val).2 0 = (φ.symm y.val).2
      exact max_eq_left (ht y hy)
  have hgs (y : K) (hy : y.val ∈ φ.target) : g y ∈ halfCollarSource := by
    change (g y).2.val 0 < 1
    rw [show (g y).2.val 0 = (φ.symm y.val).2 from congrArg Prod.snd (hg y hy)]
    have hh := φ.map_target hy
    rw [hsource] at hh
    exact hh
  have hlift (t : EuclideanHalfSpace 1) : Manifold.halfSpaceOneLift (t.val 0) = t := by
    apply Subtype.ext
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    change max (t.val 0) 0 = t.val 0
    exact max_eq_left t.property
  let ψ : PartialDiffeomorph halfCollarModel (𝓡∂ 3)
      (Torus × EuclideanHalfSpace 1) K ∞ :=
    { toFun := f
      invFun := g
      source := halfCollarSource
      target := Subtype.val ⁻¹' φ.target
      map_source' := fun p hp => by
        change (f p).val ∈ φ.target
        rw [hf p hp]
        exact φ.map_source (hs p hp)
      map_target' := hgs
      left_inv' := fun p hp => by
        dsimp only [g]
        rw [hf p hp]
        have hi := congrArg (fun z : Torus × ℝ => (z.1, Manifold.halfSpaceOneLift z.2))
          (φ.left_inv (hs p hp))
        exact hi.trans (Prod.ext rfl (hlift p.2))
      right_inv' := fun y hy => by
        apply Subtype.ext
        rw [hf (g y) (hgs y hy), hg y hy]
        exact φ.right_inv hy
      open_source := isOpen_lt
        ((EuclideanSpace.proj 0).continuous.comp (continuous_subtype_val.comp continuous_snd))
        continuous_const
      open_target := φ.open_target.preimage continuous_subtype_val
      contMDiffOn_toFun := by
        apply (A.contMDiffOn_iff_subtype_val f halfCollarSource).mpr
        have hc : ContMDiff halfCollarModel signedCollarModel ∞
            (fun p : Torus × EuclideanHalfSpace 1 => (p.1, p.2.val 0)) :=
          contMDiff_fst.prodMk (Manifold.contMDiff_halfSpaceOneCoordinate.comp contMDiff_snd)
        exact (φ.contMDiffOn_toFun.comp hc.contMDiffOn hs).congr hf
      contMDiffOn_invFun := by
        have hc : ContMDiffOn (𝓡∂ 3) signedCollarModel ∞
            (φ.symm ∘ Subtype.val) (Subtype.val ⁻¹' φ.target) :=
          φ.contMDiffOn_invFun.comp A.contMDiff_subtype_val.contMDiffOn (fun _ hy => hy)
        have hc₁ : ContMDiffOn (𝓡∂ 3) torusModel ∞
            (fun y : K => (φ.symm y.val).1) (Subtype.val ⁻¹' φ.target) :=
          fun y hy => (hc y hy).fst
        have hc₂ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ) ∞
            (fun y : K => (φ.symm y.val).2) (Subtype.val ⁻¹' φ.target) :=
          fun y hy => (hc y hy).snd
        exact hc₁.prodMk (Manifold.contMDiffOn_halfSpaceOneLift.comp hc₂ ht) }
  exact ⟨ψ, rfl, rfl, hf, hg⟩

private theorem exists_halfCollar_of_retained_side
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {K : Set M} (A : SmoothBoundaryAtlas (𝓡 3) 3 K)
    (P : PartialDiffeomorph signedCollarModel (𝓡 3) (Torus × ℝ) M ∞)
    (R : ℝ) (hR : 0 < R)
    (hsource : P.source = {z | 0 < R + z.2})
    (hside : ∀ z ∈ P.source, P z ∈ K ↔ z.2 ≤ 0) :
    let _ := A.toChartedSpace
    ∃ ψ : PartialDiffeomorph halfCollarModel (𝓡∂ 3)
        (Torus × EuclideanHalfSpace 1) K ∞,
      ψ.source = halfCollarSource ∧
      (∀ p ∈ halfCollarSource, (ψ p).val = P (p.1, -(R / 2) * p.2.val 0)) ∧
      ∀ y ∈ ψ.target, y.val ∈ P.target := by
  let _ := A.toChartedSpace
  have hhalf : R / 2 ≠ 0 := ne_of_gt (half_pos hR)
  let T : Diffeomorph signedCollarModel signedCollarModel (Torus × ℝ) (Torus × ℝ) ∞ :=
    { toFun := fun z => (z.1, -(R / 2) * z.2)
      invFun := fun z => (z.1, -(z.2 / (R / 2)))
      left_inv := fun z => Prod.ext rfl (by field_simp [hhalf])
      right_inv := fun z => Prod.ext rfl (by field_simp [hhalf])
      contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_const.mul contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk ((contMDiff_snd.div_const _).neg) }
  let Q := T.toPartialDiffeomorph.trans P
  let φ := PartialDiffeomorph.restrict Q {z | z.2 < 1}
    (isOpen_lt continuous_snd continuous_const)
  have hφ : φ.source = {z | z.2 < 1} := by
    ext z
    change ((True ∧ (z.1, -(R / 2) * z.2) ∈ P.source) ∧ z.2 < 1) ↔ z.2 < 1
    rw [hsource]
    change ((True ∧ 0 < R + -(R / 2) * z.2) ∧ z.2 < 1) ↔ z.2 < 1
    constructor
    · exact fun h => h.2
    · intro hz
      refine ⟨⟨trivial, ?_⟩, hz⟩
      nlinarith
  have heq (z : Torus × ℝ) : φ z = P (z.1, -(R / 2) * z.2) := rfl
  have hsideφ (z : Torus × ℝ) (hz : z ∈ φ.source) : φ z ∈ K ↔ 0 ≤ z.2 := by
    have hp : (z.1, -(R / 2) * z.2) ∈ P.source := hz.1.2
    rw [heq, hside _ hp]
    constructor <;> intro h <;> nlinarith
  obtain ⟨ψ, hψs, hψt, hψ, _⟩ := exists_halfCollar_of_signedChart A φ hφ hsideφ
  refine ⟨ψ, hψs, ?_, ?_⟩
  · intro p hp
    exact (hψ p hp).trans (heq _)
  · intro y hy
    rw [hψt] at hy
    exact hy.1.1

theorem exists_boundaryTori_of_finite_disjoint_torus_collars
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M]
    (O : ManifoldOrientation (𝓡 3) M 3)
    {K : Set M} (hK : IsCompact K) (hregular : closure (interior K) = K)
    {n : ℕ}
    (P : Fin n → PartialDiffeomorph signedCollarModel (𝓡 3) (Torus × ℝ) M ∞)
    (R : Fin n → ℝ) (hR : ∀ i, 0 < R i)
    (hsource : ∀ i, (P i).source = {z | 0 < R i + z.2})
    (hside : ∀ i, ∀ z ∈ (P i).source, P i z ∈ K ↔ z.2 ≤ 0)
    (hdisjoint : Pairwise (fun i j => Disjoint (P i).target (P j).target))
    (hfrontier : frontier K = ⋃ i, range (fun q : Torus => P i (q, 0))) :
    ∃ A : SmoothBoundaryAtlas (𝓡 3) 3 K,
      (∀ x : K, A.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K) ∧
      let C := CompactCarrier.ofBoundaryAtlas A O hK
      let _ := C.charts
      ∃ T : Geometrization.GraphPresentation.BoundaryTori C n,
        C.model.boundary C.Carrier = T.image ∧
        (∀ i q, (T.torusMap i q).val = P i (q, 0)) ∧
        ∀ i p, p ∈ halfCollarSource →
          (T.collar i p).val = P i (p.1, -(R i / 2) * p.2.val 0) := by
  classical
  have hzero (i : Fin n) (q : Torus) : (q, (0 : ℝ)) ∈ (P i).source := by
    rw [hsource]
    simpa only [mem_ofPred_eq, add_zero] using hR i
  have hd : Pairwise (fun i j => Disjoint
      (range (fun q : Torus => P i (q, 0))) (range (fun q : Torus => P j (q, 0)))) := by
    intro i j hij
    apply (hdisjoint hij).mono
    · rintro y ⟨q, rfl⟩
      exact (P i).map_source (hzero i q)
    · rintro y ⟨q, rfl⟩
      exact (P j).map_source (hzero j q)
  obtain ⟨A, hA⟩ := exists_smoothBoundaryAtlas_of_torus_collars
    P hzero hd hregular hfrontier.subset
  let _ := A.toChartedSpace
  choose ψ hψs hψ hψt using fun i =>
    exists_halfCollar_of_retained_side A (P i) (R i) (hR i) (hsource i) (hside i)
  have hz (i : Fin n) (q : Torus) : (ψ i (q, halfZero)).val = P i (q, 0) := by
    have h := hψ i (q, halfZero) (by change (0 : ℝ) < 1; exact zero_lt_one)
    change (ψ i (q, halfZero)).val = P i (q, -(R i / 2) * 0) at h
    simpa only [mul_zero] using h
  have hψdisjoint : Pairwise (fun i j => Disjoint (ψ i).target (ψ j).target) := by
    intro i j hij
    rw [disjoint_left]
    intro y hyi hyj
    exact disjoint_left.mp (hdisjoint hij) (hψt i y hyi) (hψt j y hyj)
  let C := CompactCarrier.ofBoundaryAtlas A O hK
  let _ := C.charts
  let T : Geometrization.GraphPresentation.BoundaryTori C n :=
    { collar := ψ
      source_eq := hψs
      boundary_zero := fun i q => by
        apply (A.isBoundaryPoint_iff_mem_frontier hA _).mpr
        rw [hz, hfrontier]
        exact mem_iUnion.mpr ⟨i, mem_range_self q⟩
      disjoint := hψdisjoint }
  refine ⟨A, hA, T, ?_, hz, hψ⟩
  ext x
  constructor
  · intro hx
    have hxf := (A.isBoundaryPoint_iff_mem_frontier hA x).mp hx
    rw [hfrontier] at hxf
    obtain ⟨i, q, hq⟩ := mem_iUnion.mp hxf
    exact mem_iUnion.mpr ⟨i, q, Subtype.ext ((hz i q).trans hq)⟩
  · intro hx
    obtain ⟨i, q, rfl⟩ := mem_iUnion.mp hx
    exact T.boundary_zero i q

end DifferentialGeometry.Topology
