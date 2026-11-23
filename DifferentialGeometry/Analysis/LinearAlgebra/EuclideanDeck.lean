module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import DifferentialGeometry.Geometry.Exponential.Flat.AffineTranslations
public import DifferentialGeometry.Geometry.Exponential.Flat.PlaneIsometry
public import DifferentialGeometry.Geometry.Exponential.Flat.AffinePrimitiveCharacter
public import DifferentialGeometry.Geometry.Exponential.Flat.Bieberbach
public import DifferentialGeometry.Topology.Covering.LatticeCovector

@[expose] public section

set_option autoImplicit false

noncomputable section

open Module Function Submodule
open scoped BigOperators

namespace DifferentialGeometry.Geometry.FlatEuclidean

open DifferentialGeometry.Geometry.FlatSurface

section InnerProduct

variable {V : Type*} [instV : NormedAddCommGroup V]
  [instInner : InnerProductSpace ℝ V] [instFD : FiniteDimensional ℝ V]

theorem affine_translation_of_zero_coordinate (hdim : finrank ℝ V = 3)
    (ell : V →L[ℝ] ℝ) (hel : Surjective ell) (γ : V ≃ᵃⁱ[ℝ] V)
    (hlin : ∀ v, ell (γ.linearIsometryEquiv v) = ell v) (hzero : ell (γ 0) = 0)
    (hdet : 0 < LinearMap.det γ.linearIsometryEquiv.toLinearEquiv.toLinearMap)
    (hfree : ∀ x, γ x ≠ x) (x : V) : γ x = x + γ 0 := by
  classical
  let K := ell.toLinearMap.ker
  let A := γ.linearIsometryEquiv
  have hker : ∀ v ∈ K, A v ∈ K := by
    intro v hv
    change ell (A v) = 0
    rw [hlin]
    exact hv
  have hinv (v : V) : ell (A⁻¹ v) = ell v := by
    have h := hlin (A⁻¹ v)
    change ell (A (A⁻¹ v)) = ell (A⁻¹ v) at h
    have hc : A (A⁻¹ v) = v := by
      change (A * A⁻¹) v = v
      rw [mul_inv_cancel]
      rfl
    rw [hc] at h
    exact h.symm
  let L : K →ₗᵢ[ℝ] K :=
    { A.toLinearEquiv.toLinearMap.restrict hker with norm_map' := fun v => A.norm_map v }
  have hs : Surjective L := by
    intro v
    have hv : A⁻¹ (v : V) ∈ K := by
      change ell (A⁻¹ (v : V)) = 0
      rw [hinv]
      exact v.property
    exact ⟨⟨A⁻¹ v, hv⟩, by apply Subtype.ext; exact A.apply_symm_apply v⟩
  let B : K ≃ₗᵢ[ℝ] K := LinearIsometryEquiv.ofSurjective L hs
  let f : K → K := fun v => ⟨γ v, by
    change ell (γ (v : V)) = 0
    rw [affineIsometry_apply, map_add, hlin, hzero, add_zero]
    exact v.property⟩
  let D : K ≃ᵃⁱ[ℝ] K := AffineIsometryEquiv.mk' f B 0 (by
    intro v
    apply Subtype.ext
    change γ (v : V) = A ((v : V) - 0) + γ 0
    simpa using affineIsometry_apply γ v)
  have hkdim : finrank ℝ K = 2 := by
    have hn : ell.toLinearMap ≠ 0 := LinearMap.surjective_iff_ne_zero.mp hel
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hn
    change finrank ℝ K + 1 = finrank ℝ V at h
    omega
  have hq : K.mapQ K A.toLinearEquiv.toLinearMap hker = LinearMap.id := by
    apply LinearMap.ext
    intro v
    refine Submodule.Quotient.induction_on K v ?_
    intro w
    change Submodule.Quotient.mk (A w) = Submodule.Quotient.mk w
    apply (Submodule.Quotient.eq K).mpr
    change ell (A w - w) = 0
    rw [map_sub, hlin, sub_self]
  have hBdet : 0 < LinearMap.det B.toLinearEquiv.toLinearMap := by
    have he := LinearMap.det_eq_det_mul_det K A.toLinearEquiv.toLinearMap hker
    rw [hq, LinearMap.det_id, mul_one] at he
    change 0 < LinearMap.det (A.toLinearEquiv.toLinearMap.restrict hker)
    rw [← he]
    exact hdet
  have hDdet : 0 < LinearMap.det D.linearIsometryEquiv.toLinearEquiv.toLinearMap := by
    simpa only [D, AffineIsometryEquiv.linearIsometryEquiv_mk'] using hBdet
  have hDfree (v : K) : D v ≠ v := by
    intro he
    exact hfree v (congrArg Subtype.val he)
  have hfix (v : V) (hv : v ∈ K) : A v = v := by
    have h := linearIsometryEquiv_apply_eq_of_fixedPoint_free hkdim D hDdet hDfree ⟨v, hv⟩
    exact congrArg Subtype.val h
  have hAx : A x = x := by
    let w := A x - x
    have hw : w ∈ K := by change ell (A x - x) = 0; rw [map_sub, hlin, sub_self]
    have hwfix := hfix w hw
    have hi := A.inner_map_map x w
    rw [hwfix] at hi
    have hz : inner ℝ w w = 0 := by
      change inner ℝ (A x - x) w = 0
      rw [inner_sub_left, hi, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  rw [affineIsometry_apply, hAx]
end InnerProduct

section Normed

variable {V : Type*} [instV : NormedAddCommGroup V] [instSpace : NormedSpace ℝ V]
  {ι : Type*} [instIndex : Finite ι]

theorem integerHyperplane_isZLattice (b : Basis ι ℝ V) (ell : V →L[ℝ] ℝ)
    (hel : Surjective ell) (hint : ∀ i, ∃ m : ℤ, ell (b i) = m) :
    let L := ZLattice.comap ℝ (span ℤ (Set.range b)) ell.toLinearMap.ker.subtype
    ∃ hD : DiscreteTopology L, let _instDiscrete : DiscreteTopology L := hD
      IsZLattice ℝ L := by
  classical
  let instFintype : Fintype ι := Fintype.ofFinite ι
  let K := ell.toLinearMap.ker
  let L := ZLattice.comap ℝ (span ℤ (Set.range b)) K.subtype
  let instDiscrete : DiscreteTopology L :=
    ZLattice.comap_discreteTopology ℝ (span ℤ (Set.range b))
      K.subtypeL.continuous K.subtype_injective
  refine ⟨instDiscrete, ⟨?_⟩⟩
  choose m hm using hint
  obtain ⟨i, hi⟩ : ∃ i, (m i : ℝ) ≠ 0 := by
    by_contra! hz
    have he : ell.toLinearMap = 0 := b.ext (by intro i; simp [hm, hz])
    obtain ⟨v, hv⟩ := hel 1
    have h0 : ell v = 0 := LinearMap.congr_fun he v
    linarith
  let w : ι → K := fun j => ⟨m i • b j - m j • b i, by
    change ell (m i • b j - m j • b i) = 0
    simp only [map_sub, map_zsmul, zsmul_eq_mul, hm]
    ring⟩
  have hw (j : ι) : w j ∈ L := by
    change m i • b j - m j • b i ∈ span ℤ (Set.range b)
    have hj : b j ∈ span ℤ (Set.range b) := subset_span ⟨j, rfl⟩
    have hi : b i ∈ span ℤ (Set.range b) := subset_span ⟨i, rfl⟩
    exact (span ℤ (Set.range b)).sub_mem
      ((span ℤ (Set.range b)).smul_mem (m i) hj)
      ((span ℤ (Set.range b)).smul_mem (m j) hi)
  apply top_unique
  intro v hv
  have he : (∑ j, (b.repr (v : V) j / (m i : ℝ)) • w j) = v := by
    apply Subtype.ext
    change K.subtype (∑ j, (b.repr (v : V) j / (m i : ℝ)) • w j) = K.subtype v
    rw [map_sum]
    simp only [map_smul]
    change (∑ j, (b.repr (v : V) j / (m i : ℝ)) •
      (m i • b j - m j • b i)) = (v : V)
    simp_rw [smul_sub, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
    rw [Finset.sum_sub_distrib]
    have hfirst : (∑ j, (b.repr (v : V) j / (m i : ℝ) * (m i : ℝ)) • b j) = v := by
      simp_rw [div_mul_cancel₀ _ hi]
      exact b.sum_repr v
    rw [hfirst, ← Finset.sum_smul]
    have hs : ∑ j, b.repr (v : V) j * (m j : ℝ) = 0 := by
      have h := congrArg ell (b.sum_repr (v : V))
      rw [map_sum] at h
      simp only [map_smul, hm, smul_eq_mul] at h
      exact h.trans v.property
    have hs' : ∑ j, b.repr (v : V) j / (m i : ℝ) * (m j : ℝ) = 0 := by
      simp_rw [div_mul_eq_mul_div]
      rw [← Finset.sum_div, hs, zero_div]
    rw [hs', zero_smul, sub_zero]
  rw [← he]
  exact (span ℝ (L : Set K)).sum_mem (fun j _hj =>
    (span ℝ (L : Set K)).smul_mem _ (subset_span (hw j)))

theorem exists_integerHyperplane_basis [instFD : FiniteDimensional ℝ V]
    (hdim : finrank ℝ V = 3) (b : Basis ι ℝ V) (ell : V →L[ℝ] ℝ)
    (hel : Surjective ell) (hint : ∀ i, ∃ m : ℤ, ell (b i) = m) :
    ∃ c : Basis (Fin 2) ℝ ell.toLinearMap.ker,
      span ℤ (Set.range c) =
        ZLattice.comap ℝ (span ℤ (Set.range b)) ell.toLinearMap.ker.subtype := by
  let K := ell.toLinearMap.ker
  let L := ZLattice.comap ℝ (span ℤ (Set.range b)) K.subtype
  obtain ⟨hD, hL⟩ := integerHyperplane_isZLattice b ell hel hint
  let instDiscrete : DiscreteTopology L := hD
  let instLattice : IsZLattice ℝ L := hL
  let instFinite : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let instFree : Module.Free ℤ L := ZLattice.module_free ℝ L
  have hK : finrank ℝ K = 2 := by
    have hn : ell.toLinearMap ≠ 0 := LinearMap.surjective_iff_ne_zero.mp hel
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hn
    change finrank ℝ K + 1 = finrank ℝ V at h
    omega
  have hLrank : finrank ℤ L = 2 := (ZLattice.rank ℝ L).trans hK
  let b0 := Module.finBasis ℤ L
  let c := b0.ofZLatticeBasis ℝ L
  let e : Fin (finrank ℤ L) ≃ Fin 2 := Equiv.cast (congrArg Fin hLrank)
  refine ⟨c.reindex e, ?_⟩
  rw [c.range_reindex]
  exact b0.ofZLatticeBasis_span ℝ

end Normed

section CyclicCoordinate

variable {V : Type*} [instV : NormedAddCommGroup V]
  [instInner : InnerProductSpace ℝ V] [instFD : FiniteDimensional ℝ V]

theorem exists_cyclicAffine_planeCoordinate {ι : Type*} [instIndex : Finite ι]
    (hdim : finrank ℝ V = 3) (G : Subgroup (V ≃ᵃⁱ[ℝ] V)) (b : Basis ι ℝ V)
    (hb : Submodule.span ℤ (Set.range b) = affineTranslationModule G)
    (g : G) (hg : g ≠ 1) (hfree : ∀ γ : G, γ ≠ 1 → ∀ x, γ.val x ≠ x)
    (hdet : ∀ γ : G, 0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearEquiv.toLinearMap)
    (p : ℕ) (hp : 0 < p) (horder : g.val.linearIsometryEquiv ^ p = 1)
    (hcyclic : ∀ γ : G, ∃ k : ℤ,
      γ.val.linearIsometryEquiv = g.val.linearIsometryEquiv ^ k) :
    ∃ ell : V →L[ℝ] ℝ, Surjective ell ∧
      (∀ γ : G, ∀ v, ell (γ.val.linearIsometryEquiv v) = ell v) ∧
      (∀ γ : G, ∃ m : ℤ, ell (γ.val 0) = m) ∧
      ∀ γ : G, ell (γ.val 0) = 0 → ∀ x, γ.val x = x + γ.val 0 := by
  obtain ⟨ell, hel, hlin, hint, _hlat⟩ :=
    DifferentialGeometry.Topology.Covering.exists_invariant_integer_covector G b hb g (hfree g hg) p hp horder hcyclic
  have hspan : Submodule.span ℝ (affineTranslationModule G : Set V) = ⊤ := by
    rw [← hb, Submodule.span_span_of_tower, b.span_eq]
  obtain ⟨a, ha, hasurj, _hker, haint, _hprim⟩ :=
    DifferentialGeometry.Geometry.Exponential.exists_primitive_affine_covector G ell hel hlin hint hspan
  let ell' : V →L[ℝ] ℝ := a • ell
  have hlin' (γ : G) (v : V) : ell' (γ.val.linearIsometryEquiv v) = ell' v := by
    change a * ell (γ.val.linearIsometryEquiv v) = a * ell v
    rw [hlin]
  refine ⟨ell', hasurj, hlin', haint, ?_⟩
  intro γ hzero x
  by_cases he : γ = 1
  · subst γ
    simp
  · exact affine_translation_of_zero_coordinate hdim ell' hasurj γ.val
      (hlin' γ) hzero (hdet γ) (hfree γ he) x

theorem exists_cyclicFreeAction_planeCoordinate (hdim : finrank ℝ V = 3)
    (G : Subgroup (V ≃ᵃⁱ[ℝ] V)) {R : ℝ}
    (hdisc : ∀ B : ℝ, Set.Finite {a : G | ‖(a : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ B})
    (hcov : ∀ x : V, ∃ k : G, ‖x - (k : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ R)
    (hfree : ∀ γ : G, γ ≠ 1 → ∀ x : V, γ.val x ≠ x)
    (hdet : ∀ γ : G, 0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearEquiv.toLinearMap)
    (g : G) (hg : g ≠ 1)
    (hcyclic : ∀ γ : G, ∃ k : ℤ,
      γ.val.linearIsometryEquiv = g.val.linearIsometryEquiv ^ k) :
    ∃ ell : V →L[ℝ] ℝ, Surjective ell ∧
      (∀ γ : G, ∀ v, ell (γ.val.linearIsometryEquiv v) = ell v) ∧
      (∀ γ : G, ∃ m : ℤ, ell (γ.val 0) = m) ∧
      ∀ γ : G, ell (γ.val 0) = 0 → ∀ x, γ.val x = x + γ.val 0 := by
  obtain ⟨b, hb, hfinite⟩ := exists_bieberbach_lattice G hdisc hcov hfree
  let φ := affineLinearHom.comp G.subtype
  let instQuotient : Finite (G ⧸ φ.ker) := hfinite
  let instRange : Finite φ.range :=
    Finite.of_equiv (G ⧸ φ.ker) (QuotientGroup.quotientKerEquivRange φ).toEquiv
  let a : φ.range := ⟨φ g, ⟨g, rfl⟩⟩
  obtain ⟨p, hp, hporder⟩ := (isOfFinOrder_of_finite a).exists_pow_eq_one
  have horder : g.val.linearIsometryEquiv ^ p = 1 := congrArg Subtype.val hporder
  exact exists_cyclicAffine_planeCoordinate hdim G b hb g hg hfree hdet p hp horder hcyclic

theorem exists_cyclicDeck_planeCoordinate (hdim : finrank ℝ V = 3)
    (G : Subgroup (V ≃ᵃⁱ[ℝ] V)) {R : ℝ}
    (hdisc : ∀ B : ℝ, Set.Finite {a : G | ‖(a : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ B})
    (hcov : ∀ x : V, ∃ k : G, ‖x - (k : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ R)
    (hfree : ∀ γ : G, γ ≠ 1 → ∀ x : V, γ.val x ≠ x)
    (hdet : ∀ γ : G, 0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearEquiv.toLinearMap)
    (hcyclic : IsCyclic (affineLinearHom.comp G.subtype).range) :
    ∃ ell : V →L[ℝ] ℝ, Surjective ell ∧
      (∀ γ : G, ∀ v, ell (γ.val.linearIsometryEquiv v) = ell v) ∧
      (∀ γ : G, ∃ m : ℤ, ell (γ.val 0) = m) ∧
      ∀ γ : G, ell (γ.val 0) = 0 → ∀ x, γ.val x = x + γ.val 0 := by
  classical
  let φ := affineLinearHom.comp G.subtype
  let instCyclic : IsCyclic φ.range := hcyclic
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := φ.range)
  obtain ⟨g, hg⟩ := a.property
  have hgen (γ : G) : ∃ k : ℤ,
      γ.val.linearIsometryEquiv = g.val.linearIsometryEquiv ^ k := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (ha ⟨φ γ, ⟨γ, rfl⟩⟩)
    refine ⟨k, ?_⟩
    have hv := congrArg Subtype.val hk
    change a.val ^ k = φ γ at hv
    rw [← hg] at hv
    exact hv.symm
  by_cases hgone : g = 1
  · have htrivial (γ : G) : γ.val.linearIsometryEquiv = 1 := by
      obtain ⟨k, hk⟩ := hgen γ
      rw [hk, hgone]
      change (1 : V ≃ₗᵢ[ℝ] V) ^ k = 1
      simp
    obtain ⟨b, hb, _hf⟩ := exists_bieberbach_lattice G hdisc hcov hfree
    let i : Fin (finrank ℝ V) := ⟨0, by omega⟩
    have hbi : b i ∈ affineTranslationModule G := by
      rw [← hb]
      exact Submodule.subset_span ⟨i, rfl⟩
    let g' : G := ⟨AffineIsometryEquiv.constVAdd ℝ V (b i), hbi⟩
    have hg' : g' ≠ 1 := by
      intro he
      have hz := congrArg (fun a : G => a.val 0) he
      have hb0 : b i = 0 := by simpa [g'] using hz
      exact b.ne_zero i hb0
    have hgen' (γ : G) : ∃ k : ℤ,
        γ.val.linearIsometryEquiv = g'.val.linearIsometryEquiv ^ k := by
      exact ⟨0, by simpa using htrivial γ⟩
    exact exists_cyclicFreeAction_planeCoordinate hdim G hdisc hcov hfree hdet g' hg' hgen'
  · exact exists_cyclicFreeAction_planeCoordinate hdim G hdisc hcov hfree hdet g hgone hgen

end CyclicCoordinate

end DifferentialGeometry.Geometry.FlatEuclidean
