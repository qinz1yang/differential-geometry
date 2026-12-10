module

public import DifferentialGeometry.Topology.PiecewiseLinear.FillingLongitudes
public import Mathlib.Algebra.Group.Int.TypeTags

@[expose] public section

open Set DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def IsPLSphere.fundamentalGroupEquivInt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set E} (hJ : IsPLSphere 1 J) (x : J) :
    FundamentalGroup J x ≃* Multiplicative ℤ := by
  let e := (Classical.choice (nonempty_homeomorph_loopCircle_of_isPLSphere_one hJ)).symm.trans
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero)
  let q : Path (e x) (1 : Circle) := PathConnectedSpace.somePath _ _
  exact (fundamentalGroupMulEquivOfHomotopyEquiv e.toHomotopyEquiv x (e x) rfl).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).trans fundamentalGroupCircleEquivInt)

private theorem exists_cyclic_generator {G : Type*} [Group G] (e : G ≃* Multiplicative ℤ) :
    ∃ g : G, (∀ n : ℤ, g ^ n = 1 → n = 0) ∧ ∀ a : G, ∃ n : ℤ, g ^ n = a := by
  let g := e.symm (Multiplicative.ofAdd (1 : ℤ))
  refine ⟨g, ?_, fun a => ⟨(e a).toAdd, e.injective ?_⟩⟩
  · intro n hn
    have h := congrArg (fun a => (e a).toAdd) hn
    rw [map_zpow, map_one, Int.toAdd_zpow] at h
    simpa [g] using h
  · rw [map_zpow]
    apply Multiplicative.toAdd.injective
    simp [g]

private theorem fundamentalGroup_map_first_factor
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (a : FundamentalGroup X x) :
    FundamentalGroup.map
      (⟨fun z => (z, y), continuous_id.prodMk continuous_const⟩ : C(X, X × Y)) x a =
      (fundamentalGroupProdEquiv x y).symm (a, 1) := by
  rw [fundamentalGroupProdEquiv_symm_apply]
  obtain ⟨a⟩ := a
  induction (a : Path.Homotopic.Quotient x x) using Path.Homotopic.Quotient.ind with
  | mk p =>
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.mk (p.map (continuous_id.prodMk continuous_const)) =
      Path.Homotopic.prod (Path.Homotopic.Quotient.mk p)
        (Path.Homotopic.Quotient.mk (Path.refl y))
    rw [Path.Homotopic.prod_lift]
    rfl

theorem exists_meridian_class_of_surjective_longitude
    {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace X]
    {J : Set E} {Q : Set F} (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    (f : C(J × Q, X)) (x : J) (y : Q)
    (hsurj : Function.Surjective (FundamentalGroup.map
      (f.comp (⟨fun z => (z, y), continuous_id.prodMk continuous_const⟩ : C(J, J × Q))) x)) :
    ∃ (l : FundamentalGroup J x) (m : FundamentalGroup Q y) (k : ℤ),
      (∀ a : FundamentalGroup J x, ∃ n : ℤ, l ^ n = a) ∧
      (∀ b : FundamentalGroup Q y, ∃ n : ℤ, m ^ n = b) ∧
      let long := (fundamentalGroupProdEquiv x y).symm (l, 1)
      let transverse := (fundamentalGroupProdEquiv x y).symm (1, m)
      (∀ a : FundamentalGroup X (f (x, y)),
        ∃ n : ℤ, (FundamentalGroup.map f (x, y) long) ^ n = a) ∧
      FundamentalGroup.map f (x, y) (transverse * long ^ k) = 1 ∧ transverse * long ^ k ≠ 1 := by
  obtain ⟨l, -, hl⟩ := exists_cyclic_generator (hJ.fundamentalGroupEquivInt x)
  obtain ⟨m, hm_infinite, hmgen⟩ := exists_cyclic_generator (hQ.fundamentalGroupEquivInt y)
  let long := (fundamentalGroupProdEquiv x y).symm (l, 1)
  let transverse := (fundamentalGroupProdEquiv x y).symm (1, m)
  let φ : FundamentalGroup J x × FundamentalGroup Q y →*
      FundamentalGroup X (f (x, y)) :=
    (FundamentalGroup.map f (x, y)).comp (fundamentalGroupProdEquiv x y).symm.toMonoidHom
  have hsurj' : Function.Surjective (φ.comp (MonoidHom.inl _ _)) := by
    intro a
    obtain ⟨b, hb⟩ := hsurj a
    refine ⟨b, ?_⟩
    dsimp [φ]
    change FundamentalGroup.map f (x, y)
      ((fundamentalGroupProdEquiv x y).symm (b, 1)) = a
    rw [← fundamentalGroup_map_first_factor x y b]
    exact (DFunLike.congr_fun (fundamentalGroup_map_comp
      (⟨fun z => (z, y), continuous_id.prodMk continuous_const⟩ : C(J, J × Q)) f x) b).symm.trans hb
  obtain ⟨hgen, k, hk, hne⟩ :=
    exists_nontrivial_relation_of_surjective_first_factor φ l m hl hm_infinite hsurj'
  have hcomp : (fundamentalGroupProdEquiv x y) (transverse * long ^ k) = (l ^ k, m) := by
    rw [map_mul, map_zpow]
    simp only [transverse, long, MulEquiv.apply_symm_apply]
    apply Prod.ext
    · simp only [Prod.fst_mul]
      change (1 : FundamentalGroup J x) * l ^ k = l ^ k
      rw [one_mul]
    · simp only [Prod.snd_mul]
      change m * (1 : FundamentalGroup Q y) ^ k = m
      rw [one_zpow, mul_one]
  refine ⟨l, m, k, hl, hmgen, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨n, hn⟩ := hgen a
    exact ⟨n, by simpa [φ, long] using hn⟩
  · change FundamentalGroup.map f (x, y)
      ((fundamentalGroupProdEquiv x y).symm (l ^ k, m)) = 1 at hk
    rw [← hcomp, MulEquiv.symm_apply_apply] at hk
    exact hk
  · intro h
    apply hne
    have h' := congrArg (fundamentalGroupProdEquiv x y) h
    rw [hcomp, map_one] at h'
    exact h'

theorem IsPLHomeomorphInto.exists_meridian_class_of_marked_boundary_product
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P C J Q : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hC : IsCombinatorialSolidTorus C) (hCP : C ⊆ P)
    (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    {f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsPLHomeomorphOn f (J ×ˢ Q) (frontier C)) (x : J) (y : Q)
    {S : Set M} (hS : IsTopologicalSolidTorus S) (hCS : u '' C ⊆ S)
    (hgen : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto ((u ∘ f) '' (J ×ˢ {(y : EuclideanSpace ℝ (Fin 3))})) S) :
    ∃ F : C(J × Q, u '' C), (∀ z, (F z : M) = u (f (z.1, z.2))) ∧
      ∃ (l : FundamentalGroup J x) (m : FundamentalGroup Q y) (k : ℤ),
        (∀ a : FundamentalGroup J x, ∃ n : ℤ, l ^ n = a) ∧
        (∀ b : FundamentalGroup Q y, ∃ n : ℤ, m ^ n = b) ∧
        let long := (fundamentalGroupProdEquiv x y).symm (l, 1)
        let transverse := (fundamentalGroupProdEquiv x y).symm (1, m)
        (∀ a : FundamentalGroup (u '' C) (F (x, y)),
          ∃ n : ℤ, (FundamentalGroup.map F (x, y) long) ^ n = a) ∧
        FundamentalGroup.map F (x, y) (transverse * long ^ k) = 1 ∧ transverse * long ^ k ≠ 1 := by
  have hfront : frontier C ⊆ C := hC.isPolyhedron.isClosed.frontier_subset
  have hmap (z : J × Q) : f (z.1, z.2) ∈ C :=
    hfront (hf.bijOn.mapsTo ⟨z.1.2, z.2.2⟩)
  have hcont : Continuous (fun z : J × Q => u (f (z.1, z.2))) :=
    hu.continuousOn.comp_continuous
      (hf.isPiecewiseAffineOn.continuousOn.comp_continuous
        (continuous_subtype_val.prodMap continuous_subtype_val) fun z => ⟨z.1.2, z.2.2⟩)
      fun z => hCP (hmap z)
  let F : C(J × Q, u '' C) :=
    ⟨fun z => ⟨u (f (z.1, z.2)), ⟨f (z.1, z.2), hmap z, rfl⟩⟩, hcont.subtype_mk _⟩
  let L := (u ∘ f) '' (J ×ˢ {(y : EuclideanSpace ℝ (Fin 3))})
  have hLC : L ⊆ u '' C := by
    rintro _ ⟨⟨j, q⟩, ⟨hj, hq⟩, rfl⟩
    have hqy : q = y := hq
    subst q
    exact (F (⟨j, hj⟩, y)).2
  have hsolid := hC.1.image_of_continuousOn_injOn
    (hu.continuousOn.mono hCP) (hu.injOn.mono hCP)
  have hcarry := hgen.of_intermediate_solid_torus hsolid hS hLC hCS
  let g : J → L := fun j => ⟨u (f (j, y)), ⟨(j, y), ⟨j.2, rfl⟩, rfl⟩⟩
  have hgc : Continuous g :=
    (hcont.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have hgb : Function.Bijective g := by
    constructor
    · intro a b hab
      have heq := hu.injOn (hCP (hmap (a, y))) (hCP (hmap (b, y)))
        (congrArg Subtype.val hab)
      have hp := hf.bijOn.injOn ⟨a.2, y.2⟩ ⟨b.2, y.2⟩ heq
      exact Subtype.ext (congrArg Prod.fst hp)
    · rintro ⟨z, ⟨⟨j, q⟩, ⟨hj, hq⟩, rfl⟩⟩
      have hqy : q = y := hq
      subst q
      exact ⟨⟨j, hj⟩, rfl⟩
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp hJ.isPolyhedron.isCompact
  let e₀ : J ≃ L := Equiv.ofBijective g hgb
  have he₀ : Continuous e₀ := hgc
  let e : J ≃ₜ L := he₀.homeoOfEquivCompactToT2
  let gc : C(J, L) := ⟨g, hgc⟩
  let iLC : C(L, u '' C) := ⟨inclusion hLC, continuous_inclusion hLC⟩
  have hgs : Function.Surjective (FundamentalGroup.map gc x) :=
    (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse e.symm.toHomotopyEquiv gc
      (fun a => e.symm_apply_apply a) x).2
  have hs : Function.Surjective (FundamentalGroup.map
      (F.comp (⟨fun z => (z, y), continuous_id.prodMk continuous_const⟩ : C(J, J × Q))) x) := by
    change Function.Surjective (FundamentalGroup.map (iLC.comp gc) x)
    rw [fundamentalGroup_map_comp]
    exact (hcarry.2 hLC (gc x)).comp hgs
  exact ⟨F, fun _ => rfl, exists_meridian_class_of_surjective_longitude hJ hQ F x y hs⟩

end DifferentialGeometry.Topology.PiecewiseLinear
