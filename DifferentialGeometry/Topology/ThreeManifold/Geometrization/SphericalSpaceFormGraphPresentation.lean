module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.OrthogonalCyclicPlane
public import DifferentialGeometry.Topology.ThreeManifold.LensCover
public import DifferentialGeometry.Topology.ThreeManifold.LensSpace
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.LensLift
public import DifferentialGeometry.Topology.ThreeManifold.SphericalSpaceFormOrientationClosure
public import DifferentialGeometry.Topology.ThreeManifold.SphericalSpaceFormProjective
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardDiscardedModels
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawGraphPresentationLiftAlong

@[expose] public section

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff
open scoped InnerProductSpace
open scoped EuclideanSpace

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Geometrization

private def rotationCircle (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : Circle :=
  ⟨⟨c, s⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    have hn : ‖(⟨c, s⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [hcs]
    nlinarith [norm_nonneg (⟨c, s⟩ : ℂ)]⟩

theorem rotation_basis_lens_conjugacy
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (c s d t : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hdt : d ^ 2 + t ^ 2 = 1)
    (ha0 : A (b 0) = c • b 0 + s • b 1)
    (ha1 : A (b 1) = (-s) • b 0 + c • b 1)
    (ha2 : A (b 2) = d • b 2 + t • b 3)
    (ha3 : A (b 3) = (-t) • b 2 + d • b 3) :
    ∃ u v : Circle, b.repr * A * b.repr.symm = ThreeManifold.lensPairRotation u v := by
  refine ⟨rotationCircle c s hcs, rotationCircle d t hdt, ?_⟩
  apply (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext_linearIsometryEquiv
  intro i
  change (b.repr * A * b.repr.symm) (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, b.repr_symm_single]
  apply ThreeManifold.lensCoordinates.injective
  rw [ThreeManifold.lensCoordinates_lensPairRotation]
  rw [WithLp.ext_iff]
  apply Prod.ext
  · change (ThreeManifold.lensCoordinates (b.repr (A (b i)))).fst =
      (rotationCircle c s hcs : ℂ) * (ThreeManifold.lensCoordinates (EuclideanSpace.single i 1)).fst
    rw [lensCoordinates_fst, lensCoordinates_fst]
    fin_cases i <;> apply Complex.ext <;>
      simp [ha0, ha1, ha2, ha3, map_add, map_smul, b.repr_self,
        ThreeManifold.pairCoordinates_apply, rotationCircle]
  · change (ThreeManifold.lensCoordinates (b.repr (A (b i)))).snd =
      (rotationCircle d t hdt : ℂ) * (ThreeManifold.lensCoordinates (EuclideanSpace.single i 1)).snd
    rw [lensCoordinates_snd, lensCoordinates_snd]
    fin_cases i <;> apply Complex.ext <;>
      simp [ha0, ha1, ha2, ha3, map_add, map_smul, b.repr_self,
        ThreeManifold.pairCoordinates_apply, rotationCircle]

theorem lens_conjugacy_primitive_roots (G : SphericalSpaceFormGroup) (γ : G.group)
    (u v : Circle)
    (φ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hconj : φ * γ.val * φ.symm = ThreeManifold.lensPairRotation u v) :
    IsPrimitiveRoot u (orderOf γ) ∧ IsPrimitiveRoot v (orderOf γ) := by
  have hpair (n : ℕ) :
      (ThreeManifold.lensPairRotation u v) ^ n = ThreeManifold.lensPairRotation (u ^ n) (v ^ n) := by
    induction n with
    | zero => simpa using ThreeManifold.lensPairRotation_one.symm
    | succ n hn => rw [pow_succ, hn, pow_succ, pow_succ, ThreeManifold.lensPairRotation_mul]
  have hp (n : ℕ) : φ * (γ ^ n).val * φ.symm = ThreeManifold.lensPairRotation (u ^ n) (v ^ n) := by
    have hc : MulAut.conj φ γ.val = ThreeManifold.lensPairRotation u v := hconj
    have hh := map_pow (MulAut.conj φ) γ.val n
    rw [hc, hpair] at hh
    exact hh
  have hfixed (n : ℕ) (i : Fin 4)
      (hi : ThreeManifold.lensPairRotation (u ^ n) (v ^ n) (EuclideanSpace.single i 1) =
        EuclideanSpace.single i 1) : γ ^ n = 1 := by
    let x := φ.symm (EuclideanSpace.single i 1)
    have hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      apply mem_sphere_zero_iff_norm.mpr
      dsimp [x]
      rw [φ.symm.norm_map]
      simpa only [EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one i
    apply G.free (γ ^ n) ⟨x, hx⟩
    apply Subtype.ext
    change (γ ^ n).val x = x
    apply φ.injective
    have hh := congrArg (fun f => f (EuclideanSpace.single i 1)) (hp n)
    simpa only [LinearIsometryEquiv.coe_mul, Function.comp_apply, hi,
      x, φ.apply_symm_apply] using hh
  have hleft (n : ℕ) : u ^ n = 1 ↔ γ ^ n = 1 := by
    constructor
    · intro hu
      apply hfixed n 0
      apply ThreeManifold.lensCoordinates.injective
      rw [ThreeManifold.lensCoordinates_lensPairRotation]
      rw [WithLp.ext_iff]
      apply Prod.ext <;> simp [hu, lensCoordinates_fst, lensCoordinates_snd,
        ThreeManifold.pairCoordinates_apply, Complex.ext_iff]
    · intro hγ
      have hh := hp n
      simp only [hγ, Subgroup.coe_one, mul_one] at hh
      change φ * φ⁻¹ = ThreeManifold.lensPairRotation (u ^ n) (v ^ n) at hh
      rw [mul_inv_cancel] at hh
      apply ThreeManifold.lensPairRotation_left_eq_one (x := EuclideanSpace.single (0 : Fin 4) 1)
      · norm_num [lensCoordinates_fst, ThreeManifold.pairCoordinates_apply, Complex.ext_iff]
      · rw [← hh]
        rfl
  have hright (n : ℕ) : v ^ n = 1 ↔ γ ^ n = 1 := by
    constructor
    · intro hv
      apply hfixed n 2
      apply ThreeManifold.lensCoordinates.injective
      rw [ThreeManifold.lensCoordinates_lensPairRotation]
      rw [WithLp.ext_iff]
      apply Prod.ext <;> simp [hv, lensCoordinates_fst, lensCoordinates_snd,
        ThreeManifold.pairCoordinates_apply, Complex.ext_iff]
    · intro hγ
      have hh := hp n
      simp only [hγ, Subgroup.coe_one, mul_one] at hh
      change φ * φ⁻¹ = ThreeManifold.lensPairRotation (u ^ n) (v ^ n) at hh
      rw [mul_inv_cancel] at hh
      apply ThreeManifold.lensPairRotation_right_eq_one (x := EuclideanSpace.single (2 : Fin 4) 1)
      · norm_num [lensCoordinates_snd, ThreeManifold.pairCoordinates_apply, Complex.ext_iff]
      · rw [← hh]
        rfl
  constructor
  · exact ⟨(hleft (orderOf γ)).mpr (pow_orderOf_eq_one γ),
      fun n hn => orderOf_dvd_of_pow_eq_one ((hleft n).mp hn)⟩
  · exact ⟨(hright (orderOf γ)).mpr (pow_orderOf_eq_one γ),
      fun n hn => orderOf_dvd_of_pow_eq_one ((hright n).mp hn)⟩

theorem exists_free_lens_rotation (G : SphericalSpaceFormGroup) (γ : G.group)
    (horder : 2 < orderOf γ) : ∃ u v : Circle,
    ∃ φ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      φ * γ.val * φ.symm = ThreeManifold.lensPairRotation u v ∧
      IsPrimitiveRoot u (orderOf γ) ∧ IsPrimitiveRoot v (orderOf γ) := by
  obtain ⟨b, c, s, d, t, hs, ht, hcs, hdt, ha0, ha1, ha2, ha3⟩ :=
    DifferentialGeometry.Geometry.Metric.Sphere.Quotient.exists_free_rotation_basis G γ horder
  obtain ⟨u, v, hconj⟩ := rotation_basis_lens_conjugacy
    γ.val b c s d t hcs hdt ha0 ha1 ha2 ha3
  exact ⟨u, v, b.repr, hconj, lens_conjugacy_primitive_roots G γ u v b.repr hconj⟩

private theorem lensPairRotation_neg :
    ThreeManifold.lensPairRotation (-1) (-1) = LinearIsometryEquiv.neg ℝ := by
  ext1 x
  apply ThreeManifold.lensCoordinates.injective
  rw [ThreeManifold.lensCoordinates_lensPairRotation]
  simp [Circle.coe_neg, map_neg, WithLp.ext_iff, Prod.ext_iff]

theorem exists_free_lens_rotation_all_orders (G : SphericalSpaceFormGroup) (γ : G.group) :
    ∃ u v : Circle, ∃ φ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      φ * γ.val * φ.symm = ThreeManifold.lensPairRotation u v ∧
      IsPrimitiveRoot u (orderOf γ) ∧ IsPrimitiveRoot v (orderOf γ) := by
  by_cases hlarge : 2 < orderOf γ
  · exact exists_free_lens_rotation G γ hlarge
  have hpos := orderOf_pos γ
  have hcases : orderOf γ = 1 ∨ orderOf γ = 2 := by omega
  rcases hcases with hone | htwo
  · have hγ : γ = 1 := orderOf_eq_one_iff.mp hone
    have hc : (LinearIsometryEquiv.refl ℝ _) * γ.val *
        (LinearIsometryEquiv.refl ℝ _).symm = ThreeManifold.lensPairRotation 1 1 := by
      change 1 * γ.val * 1 = ThreeManifold.lensPairRotation 1 1
      simpa only [hγ, Subgroup.coe_one, one_mul, mul_one] using ThreeManifold.lensPairRotation_one.symm
    exact ⟨1, 1, LinearIsometryEquiv.refl ℝ _, hc,
      lens_conjugacy_primitive_roots G γ 1 1 (LinearIsometryEquiv.refl ℝ _) hc⟩
  · have hγ : γ ≠ 1 := by intro h; simp [h] at htwo
    have hpow : γ ^ 2 = 1 := by rw [← htwo]; exact pow_orderOf_eq_one γ
    have hn := DifferentialGeometry.Geometry.Metric.Sphere.Quotient.free_involution_eq_neg G γ hγ hpow
    have hc : (LinearIsometryEquiv.refl ℝ _) * γ.val *
        (LinearIsometryEquiv.refl ℝ _).symm = ThreeManifold.lensPairRotation (-1) (-1) := by
      change 1 * γ.val * 1 = ThreeManifold.lensPairRotation (-1) (-1)
      simpa only [hn, one_mul, mul_one] using lensPairRotation_neg.symm
    exact ⟨-1, -1, LinearIsometryEquiv.refl ℝ _, hc,
      lens_conjugacy_primitive_roots G γ (-1) (-1) (LinearIsometryEquiv.refl ℝ _) hc⟩

private theorem group_ext (G H : SphericalSpaceFormGroup) (h : G.group = H.group) : G = H := by
  cases G
  cases H
  cases h
  rfl

theorem exists_cyclic_lens_group_conjugacy (G : SphericalSpaceFormGroup)
    [cyclic : IsCyclic G.group] : ∃ p : ℕ, ∃ hp : NeZero p, ∃ q : ℤ,
    ∃ hpq : IsCoprime (p : ℤ) q,
    ∃ φ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      conjSphericalSpaceFormGroup G φ = @lensSpaceFormGroup p hp q hpq := by
  obtain ⟨γ, hgen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
  have hgroup : G.group = Subgroup.zpowers γ.val := by
    apply le_antisymm
    · intro g hg
      have hh : (⟨g, hg⟩ : G.group) ∈ Subgroup.zpowers γ := by rw [hgen]; trivial
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hh
      exact Subgroup.mem_zpowers_iff.mpr ⟨n, congrArg Subtype.val hn⟩
    · exact Subgroup.zpowers_le.mpr γ.property
  have hp : NeZero (orderOf γ) := ⟨(orderOf_pos γ).ne'⟩
  have orderNonzero : NeZero (orderOf γ) := hp
  obtain ⟨u, v, φ, hc, hu, hv⟩ := exists_free_lens_rotation_all_orders G γ
  obtain ⟨q, hpq, hroots⟩ := lensPairRotation_zpowers_of_primitive_roots (orderOf γ) u v hu hv
  refine ⟨orderOf γ, hp, q, hpq, φ, ?_⟩
  apply group_ext
  change G.group.map (MulAut.conj φ) = (lensSpaceFormGroup (orderOf γ) q hpq).group
  have hc' : MulAut.conj φ γ.val = lensPairRotation u v := hc
  calc
    G.group.map (MulAut.conj φ) = (Subgroup.zpowers γ.val).map (MulAut.conj φ) :=
      congrArg (fun H => H.map (MulAut.conj φ).toMonoidHom) hgroup
    _ = Subgroup.zpowers (MulAut.conj φ γ.val) :=
      MonoidHom.map_zpowers (MulAut.conj φ).toMonoidHom γ.val
    _ = (lensSpaceFormGroup (orderOf γ) q hpq).group := by rw [hc', hroots]

end DifferentialGeometry.Topology.ThreeManifold.Geometrization

namespace DifferentialGeometry.Topology.ThreeManifold.Geometrization

attribute [local instance] uliftChartedSpace isManifold_ulift

section Lens

variable (p : ℕ) [NeZero p] (q : ℤ) (hpq : IsCoprime (p : ℤ) q)
  (φ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))

def conjugateLensLiftDiffeomorph :
    (GraphManifold.lensSpaceLift.{u} p q hpq).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (conjSphericalSpaceFormGroup (lensSpaceFormGroup p q hpq) φ).manifold.ulift.{0, u}.Carrier :=
  ((uliftDiffeomorph.{0, u} (𝓡 3) (lensSpaceFormGroup p q hpq).manifold.Carrier).symm.trans
    (conjOrbitDiffeomorph (lensSpaceFormGroup p q hpq) φ)).trans
      (uliftDiffeomorph.{0, u} (𝓡 3)
        (conjSphericalSpaceFormGroup (lensSpaceFormGroup p q hpq) φ).manifold.Carrier)

theorem exists_rawGraphPresentation_conjSphericalSpaceForm_lensSpaceFormGroup :
    ∃ R : GraphPresentation.RawGraphPresentation
      (Geometrization.carrier
        (conjSphericalSpaceFormGroup (lensSpaceFormGroup p q hpq) φ).manifold.ulift.{0, u}),
      R.components.count = 2 ∧ R.pairing.count = 1 ∧ R.externalCount = 0 := by
  obtain ⟨R, he, hc, ht, hx⟩ := exists_rawGraphPresentation_of_carrierDiffeomorph
    (W' := Geometrization.carrier
      (conjSphericalSpaceFormGroup (lensSpaceFormGroup p q hpq) φ).manifold.ulift.{0, u})
    (GraphManifold.lensSpaceLiftRawGraphPresentation.{u} p q hpq) (conjugateLensLiftDiffeomorph p q hpq φ)
  obtain ⟨hc₀, ht₀, he₀⟩ := GraphManifold.lensSpaceLiftRawGraphPresentation_counts.{u} p q hpq
  exact ⟨R, hc.trans hc₀, ht.trans ht₀, he.trans he₀⟩

theorem rawGraphPresentation_of_sphericalSpaceForm_lensConjugate :
    Nonempty (GraphPresentation.RawGraphPresentation
      (Geometrization.carrier
        (conjSphericalSpaceFormGroup (lensSpaceFormGroup p q hpq) φ).manifold.ulift.{0, u})) := by
  obtain ⟨R, hR⟩ :=
    exists_rawGraphPresentation_conjSphericalSpaceForm_lensSpaceFormGroup.{u} p q hpq φ
  exact ⟨R⟩

end Lens

theorem exists_rawGraphPresentation_of_sphericalSpaceForm_cyclic (G : SphericalSpaceFormGroup)
    [cyclic : IsCyclic G.group] :
    ∃ R : GraphPresentation.RawGraphPresentation (Geometrization.carrier G.manifold.ulift.{0, u}),
      R.components.count = 2 ∧ R.pairing.count = 1 ∧ R.externalCount = 0 := by
  obtain ⟨p, hp, q, hpq, φ, hc⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.Geometrization.exists_cyclic_lens_group_conjugacy G
  have lensOrderNonzero : NeZero p := hp
  let d : G.manifold.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (lensSpaceFormGroup p q hpq).manifold.Carrier := by
    rw [← hc]
    exact conjOrbitDiffeomorph G φ
  let e : G.manifold.ulift.{0, u}.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (GraphManifold.lensSpaceLift.{u} p q hpq).Carrier :=
    ((uliftDiffeomorph.{0, u} (𝓡 3) G.manifold.Carrier).symm.trans d).trans
      (uliftDiffeomorph.{0, u} (𝓡 3) (lensSpaceFormGroup p q hpq).manifold.Carrier)
  exact GraphManifold.exists_rawGraphPresentation_of_lensSpaceLift_diffeomorph p q hpq e

theorem rawGraphPresentation_of_sphericalSpaceForm_cyclic (G : SphericalSpaceFormGroup)
    [cyclic : IsCyclic G.group] :
    Nonempty (GraphPresentation.RawGraphPresentation (Geometrization.carrier G.manifold.ulift.{0, u})) := by
  obtain ⟨R, hR⟩ := exists_rawGraphPresentation_of_sphericalSpaceForm_cyclic.{u} G
  exact ⟨R⟩

private theorem rawRecognition_toCircle_two_one : (ZMod.toCircle (1 : ZMod 2) : ℂ) = -1 := by
  have h := ZMod.toCircle_natCast (N := 2) 1
  norm_num at h
  calc
    _ = Complex.exp (2 * Real.pi * Complex.I / 2) := h
    _ = Complex.exp (Real.pi * Complex.I) := by congr 1; ring
    _ = -1 := Complex.exp_pi_mul_I
private theorem rawRecognition_lensPairRotation_neg (u : Circle) (hu : (u : ℂ) = -1) :
    lensPairRotation u u = LinearIsometryEquiv.neg ℝ := by
  ext1 x
  apply lensCoordinates.injective
  rw [lensCoordinates_lensPairRotation]
  simp only [hu, neg_one_mul, LinearIsometryEquiv.coe_neg, map_neg]
  rw [WithLp.ext_iff]
  exact Prod.ext rfl rfl

private theorem rawRecognition_lensAction_two_one :
    lensSpaceFormAction 2 1 (Multiplicative.ofAdd (1 : ZMod 2)) =
      LinearIsometryEquiv.neg ℝ := by
  rw [lensSpaceFormAction_apply, Int.cast_one, one_mul, toAdd_ofAdd]
  exact rawRecognition_lensPairRotation_neg _ rawRecognition_toCircle_two_one

open DifferentialGeometry.Topology (antipodalIsometry)

theorem lensSpaceFormGroup_two_one_eq_antipodal (hpq : IsCoprime (2 : ℤ) 1) :
    lensSpaceFormGroup 2 1 hpq = SphericalSpaceFormGroup.antipodal := by
  have h : (lensSpaceFormGroup 2 1 hpq).group =
      SphericalSpaceFormGroup.antipodal.group := by
    ext g
    change (∃ k, lensSpaceFormAction 2 1 k = g) ↔ g = 1 ∨ g = antipodalIsometry
    constructor
    · rintro ⟨k, rfl⟩
      have hk : Multiplicative.toAdd k = 0 ∨ Multiplicative.toAdd k = 1 := by
        generalize Multiplicative.toAdd k = a
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hk with hk | hk
      · left
        have hzero : k = 1 := Multiplicative.toAdd.injective hk
        rw [hzero, map_one]
      · right
        have hone : k = Multiplicative.ofAdd (1 : ZMod 2) :=
          Multiplicative.toAdd.injective hk
        rw [hone, rawRecognition_lensAction_two_one]
        rfl
    · rintro (rfl | rfl)
      · exact ⟨1, map_one _⟩
      · exact ⟨Multiplicative.ofAdd (1 : ZMod 2), rawRecognition_lensAction_two_one⟩
  generalize lensSpaceFormGroup 2 1 hpq = G at h
  generalize SphericalSpaceFormGroup.antipodal = H at h
  cases G
  cases H
  cases h
  rfl

theorem nonempty_rawGraphPresentation_antipodal :
    Nonempty (GraphPresentation.RawGraphPresentation
      (Geometrization.carrier SphericalSpaceFormGroup.antipodal.manifold)) := by
  have h := lensSpaceFormGroup_two_one_eq_antipodal isCoprime_one_right
  exact h ▸ (⟨GraphManifold.lensSpaceRawGraphPresentation 2 1 isCoprime_one_right⟩ :
    Nonempty (GraphPresentation.RawGraphPresentation
      (Geometrization.carrier (lensSpaceFormGroup 2 1 isCoprime_one_right).manifold)))

theorem nonempty_rawGraphPresentation_projectiveThreeSpaceLift :
    Nonempty (GraphPresentation.RawGraphPresentation (Geometrization.carrier projectiveThreeSpaceLift.{u})) := by
  obtain ⟨R⟩ := nonempty_rawGraphPresentation_antipodal
  exact GraphManifold.nonempty_rawGraphPresentation_transport_universe
    (ClosedOrientedManifold.uliftDiffeomorph.{0, u}
      SphericalSpaceFormGroup.antipodal.manifold.toClosedOrientedManifold)
    (ClosedOrientedManifold.uliftDiffeomorph_preservesOrientation.{0, u}
      SphericalSpaceFormGroup.antipodal.manifold.toClosedOrientedManifold)
    ⟨R⟩

end DifferentialGeometry.Topology.ThreeManifold.Geometrization
