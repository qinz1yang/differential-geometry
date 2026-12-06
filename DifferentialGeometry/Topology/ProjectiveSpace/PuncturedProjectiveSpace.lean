module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Topology.Manifold.Involution.QuotientProjection
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
public import DifferentialGeometry.Topology.ProjectiveSpace.Manifold
public import DifferentialGeometry.Topology.ProjectiveSpace.Projectivization
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section

open Set Function Metric Module TopologicalSpace Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ProjectiveSpace

section Setoid

variable (E : Type*) [NormedAddCommGroup E]

def diagonalAntipodalSetoid : Setoid (sphere (0 : E) 1 × ℝ) where
  r p q := q = p ∨ q = (-p.1, -p.2)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro p q (h | h)
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h]; simp)
      trans := by
        rintro p q r (h | h) (h' | h')
        · exact Or.inl (h'.trans h)
        · exact Or.inr (by rw [h', h])
        · exact Or.inr (by rw [h', h])
        · exact Or.inl (by rw [h', h]; simp) }

variable {E}

theorem quotientMk_diagonalAntipodalSetoid_eq_iff {p q : sphere (0 : E) 1 × ℝ} :
    Quotient.mk (diagonalAntipodalSetoid E) p = Quotient.mk (diagonalAntipodalSetoid E) q ↔
      q = p ∨ q = (-p.1, -p.2) :=
  Quotient.eq

end Setoid

section QuotientManifold

variable {E : Type*} [NormedAddCommGroup E]

theorem isOpenMap_quotientMk_diagonalAntipodalSetoid :
    IsOpenMap (Quotient.mk (diagonalAntipodalSetoid E)) := by
  intro U hU
  apply (isQuotientMap_quotient_mk' (s := diagonalAntipodalSetoid E)).isOpen_preimage.mp
  have hsat : Quotient.mk (diagonalAntipodalSetoid E) ⁻¹'
      (Quotient.mk (diagonalAntipodalSetoid E) '' U) =
      U ∪ (fun p : sphere (0 : E) 1 × ℝ => (-p.1, -p.2)) ⁻¹' U := by
    ext p
    constructor
    · rintro ⟨q, hq, heq⟩
      rcases quotientMk_diagonalAntipodalSetoid_eq_iff.mp heq with h | h
      · left
        rw [h]
        exact hq
      · right
        change (-p.1, -p.2) ∈ U
        rw [h]
        simpa using hq
    · rintro (hp | hp)
      · exact ⟨p, hp, rfl⟩
      · exact ⟨(-p.1, -p.2), hp,
          quotientMk_diagonalAntipodalSetoid_eq_iff.mpr (Or.inr (by simp))⟩
  change IsOpen (Quotient.mk (diagonalAntipodalSetoid E) ⁻¹'
    (Quotient.mk (diagonalAntipodalSetoid E) '' U))
  rw [hsat]
  exact hU.union (hU.preimage
    ((continuous_neg.comp continuous_fst).prodMk (continuous_neg.comp continuous_snd)))

variable [InnerProductSpace ℝ E]

theorem isLocalHomeomorph_quotientMk_diagonalAntipodalSetoid :
    IsLocalHomeomorph (Quotient.mk (diagonalAntipodalSetoid E)) :=
  DifferentialGeometry.Topology.Manifold.isLocalHomeomorph_of_free_two_point_fibres
    (fun p : sphere (0 : E) 1 × ℝ => (-p.1, -p.2))
    ((continuous_neg.comp continuous_fst).prodMk (continuous_neg.comp continuous_snd))
    (fun p h => ne_neg_of_mem_unit_sphere ℝ p.1 (congrArg Prod.fst h).symm)
    _ continuous_quotient_mk' isOpenMap_quotientMk_diagonalAntipodalSetoid
    (fun _ _ => quotientMk_diagonalAntipodalSetoid_eq_iff)

variable {m : ℕ} [Fact (finrank ℝ E = m + 1)]

def diagonalAntipodalDiffeomorph :
    (sphere (0 : E) 1 × ℝ) ≃ₘ⟮(𝓡 m).prod 𝓘(ℝ, ℝ), (𝓡 m).prod 𝓘(ℝ, ℝ)⟯
      (sphere (0 : E) 1 × ℝ) where
  toEquiv :=
    { toFun := fun p => (-p.1, -p.2)
      invFun := fun p => (-p.1, -p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  contMDiff_toFun :=
    (contMDiff_neg_sphere.comp contMDiff_fst).prodMk (contDiff_neg.contMDiff.comp contMDiff_snd)
  contMDiff_invFun :=
    (contMDiff_neg_sphere.comp contMDiff_fst).prodMk (contDiff_neg.contMDiff.comp contMDiff_snd)

theorem diagonalAntipodalDiffeomorph_ne_self (p : sphere (0 : E) 1 × ℝ) :
    diagonalAntipodalDiffeomorph (m := m) p ≠ p := fun h =>
  ne_neg_of_mem_unit_sphere ℝ p.1 (congrArg Prod.fst h).symm

instance diagonalAntipodalQuotientChartedSpace :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin m)) ℝ) (Quotient (diagonalAntipodalSetoid E)) :=
  isLocalHomeomorph_quotientMk_diagonalAntipodalSetoid.chartedSpace Quotient.mk_surjective

instance diagonalAntipodalQuotientIsManifold :
    IsManifold ((𝓡 m).prod 𝓘(ℝ, ℝ)) ∞ (Quotient (diagonalAntipodalSetoid E)) :=
  DifferentialGeometry.Topology.Manifold.involutionQuotient_isManifold
    (diagonalAntipodalDiffeomorph (E := E) (m := m)) diagonalAntipodalDiffeomorph_ne_self _
    (fun _ _ => quotientMk_diagonalAntipodalSetoid_eq_iff)
    isLocalHomeomorph_quotientMk_diagonalAntipodalSetoid Quotient.mk_surjective

theorem isLocalDiffeomorph_quotientMk_diagonalAntipodalSetoid :
    IsLocalDiffeomorph ((𝓡 m).prod 𝓘(ℝ, ℝ)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) ∞
      (Quotient.mk (diagonalAntipodalSetoid E)) :=
  DifferentialGeometry.Topology.Manifold.involutionQuotient_projection_isLocalDiffeomorph
    (diagonalAntipodalDiffeomorph (E := E) (m := m)) diagonalAntipodalDiffeomorph_ne_self _
    (fun _ _ => quotientMk_diagonalAntipodalSetoid_eq_iff)
    isLocalHomeomorph_quotientMk_diagonalAntipodalSetoid Quotient.mk_surjective

end QuotientManifold

section Puncture

variable (E : Type*) [NormedAddCommGroup E]

theorem toLp_zero_one_mem_sphere :
    WithLp.toLp 2 ((0 : E), (1 : ℝ)) ∈ sphere (0 : WithLp 2 (E × ℝ)) 1 := by
  rw [mem_sphere_zero_iff_norm, WithLp.norm_toLp_snd, norm_one]

def projectivePuncture : RealProjectiveSpace (WithLp 2 (E × ℝ)) :=
  realProjectiveSpaceQuotientMap ⟨_, toLp_zero_one_mem_sphere E⟩

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def puncturedProjectiveSpace : Opens (RealProjectiveSpace (WithLp 2 (E × ℝ))) :=
  ⟨{projectivePuncture E}ᶜ, isOpen_compl_singleton⟩

instance fact_finrank_withLp_prod_real {m : ℕ} [Fact (finrank ℝ E = m + 1)] :
    Fact (finrank ℝ (WithLp 2 (E × ℝ)) = m + 1 + 1) :=
  ⟨by rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self,
    (Fact.out : finrank ℝ E = m + 1)]⟩

end Puncture

section Diffeomorph

variable {E : Type*} [NormedAddCommGroup E]

private theorem norm_toLp_sphere_prod_real (x : sphere (0 : E) 1) (t : ℝ) :
    ‖WithLp.toLp 2 ((x : E), t)‖ = √(1 + t ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  simp [norm_eq_of_mem_sphere x]

theorem toLp_sphere_prod_real_ne_zero (x : sphere (0 : E) 1) (t : ℝ) :
    WithLp.toLp 2 ((x : E), t) ≠ 0 := by
  intro h
  have h1 := congrArg WithLp.fst h
  rw [WithLp.toLp_fst, WithLp.zero_fst] at h1
  exact ne_zero_of_mem_unit_sphere x h1

private theorem fst_eq_zero_of_mem_sphere_iff (w : sphere (0 : WithLp 2 (E × ℝ)) 1) :
    (w : WithLp 2 (E × ℝ)).fst = 0 ↔ ‖(w : WithLp 2 (E × ℝ)).snd‖ = 1 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (w : WithLp 2 (E × ℝ))
  rw [norm_eq_of_mem_sphere w, one_pow] at h
  constructor
  · intro h0
    rw [h0, norm_zero] at h
    have h1 : ‖(w : WithLp 2 (E × ℝ)).snd‖ ^ 2 = 1 ^ 2 := by linarith
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h1
  · intro h1
    rw [h1] at h
    have h2 : ‖(w : WithLp 2 (E × ℝ)).fst‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)

private theorem quotientMap_eq_projectivePuncture_iff (w : sphere (0 : WithLp 2 (E × ℝ)) 1) :
    realProjectiveSpaceQuotientMap w = projectivePuncture E ↔
      (w : WithLp 2 (E × ℝ)).fst = 0 := by
  rw [projectivePuncture, realProjectiveSpaceQuotientMap_eq_iff]
  constructor
  · rintro (h | h)
    · rw [h]
      rfl
    · rw [h]
      change -(0 : E) = 0
      exact neg_zero
  · intro h0
    have h1 := (fst_eq_zero_of_mem_sphere_iff w).mp h0
    have hw : (w : WithLp 2 (E × ℝ)) =
        WithLp.toLp 2 ((w : WithLp 2 (E × ℝ)).fst, (w : WithLp 2 (E × ℝ)).snd) := rfl
    rcases (abs_eq zero_le_one).mp (Real.norm_eq_abs _ ▸ h1) with hs | hs
    · left
      apply Subtype.ext
      rw [hw, h0, hs]
    · right
      change (w : WithLp 2 (E × ℝ)) = -WithLp.toLp 2 ((0 : E), (1 : ℝ))
      rw [hw, h0, hs, ← WithLp.toLp_neg, Prod.neg_mk, neg_zero]

variable [InnerProductSpace ℝ E]

private theorem inv_sqrt_smul_toLp_mem_sphere (x : sphere (0 : E) 1) (t : ℝ) :
    (√(1 + t ^ 2))⁻¹ • WithLp.toLp 2 ((x : E), t) ∈ sphere (0 : WithLp 2 (E × ℝ)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_toLp_sphere_prod_real]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'

private def sphereProdToSphere (p : sphere (0 : E) 1 × ℝ) : sphere (0 : WithLp 2 (E × ℝ)) 1 :=
  ⟨_, inv_sqrt_smul_toLp_mem_sphere p.1 p.2⟩

private theorem sphereProdToSphere_fst (p : sphere (0 : E) 1 × ℝ) :
    (sphereProdToSphere p : WithLp 2 (E × ℝ)).fst = (√(1 + p.2 ^ 2))⁻¹ • (p.1 : E) := rfl

private theorem sphereProdToSphere_snd (p : sphere (0 : E) 1 × ℝ) :
    (sphereProdToSphere p : WithLp 2 (E × ℝ)).snd = (√(1 + p.2 ^ 2))⁻¹ * p.2 := rfl

private theorem sphereProdToSphere_fst_ne_zero (p : sphere (0 : E) 1 × ℝ) :
    (sphereProdToSphere p : WithLp 2 (E × ℝ)).fst ≠ 0 := by
  rw [sphereProdToSphere_fst]
  exact smul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
    (ne_zero_of_mem_unit_sphere p.1)

private theorem sphereProdToSphere_neg (p : sphere (0 : E) 1 × ℝ) :
    sphereProdToSphere (-p.1, -p.2) = -sphereProdToSphere p := by
  apply Subtype.ext
  change (√(1 + (-p.2) ^ 2))⁻¹ • WithLp.toLp 2 (((-p.1 : sphere (0 : E) 1) : E), -p.2) =
    -((√(1 + p.2 ^ 2))⁻¹ • WithLp.toLp 2 ((p.1 : E), p.2))
  rw [neg_sq, coe_neg_sphere, ← Prod.neg_mk, WithLp.toLp_neg, smul_neg]

private def sphereAwayToSphereProd (w : sphere (0 : WithLp 2 (E × ℝ)) 1)
    (hw : (w : WithLp 2 (E × ℝ)).fst ≠ 0) : sphere (0 : E) 1 × ℝ :=
  (⟨‖(w : WithLp 2 (E × ℝ)).fst‖⁻¹ • (w : WithLp 2 (E × ℝ)).fst, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩,
    (w : WithLp 2 (E × ℝ)).snd / ‖(w : WithLp 2 (E × ℝ)).fst‖)

private theorem sphereProdToSphere_sphereAwayToSphereProd (w : sphere (0 : WithLp 2 (E × ℝ)) 1)
    (hw : (w : WithLp 2 (E × ℝ)).fst ≠ 0) :
    sphereProdToSphere (sphereAwayToSphereProd w hw) = w := by
  have hn : 0 < ‖(w : WithLp 2 (E × ℝ)).fst‖ := norm_pos_iff.mpr hw
  have hnorm := WithLp.prod_norm_sq_eq_of_L2 (w : WithLp 2 (E × ℝ))
  rw [norm_eq_of_mem_sphere w, one_pow, Real.norm_eq_abs, sq_abs] at hnorm
  have hsq : 1 + ((w : WithLp 2 (E × ℝ)).snd / ‖(w : WithLp 2 (E × ℝ)).fst‖) ^ 2 =
      (‖(w : WithLp 2 (E × ℝ)).fst‖⁻¹) ^ 2 := by
    field_simp
    linarith
  apply Subtype.ext
  change (√(1 + ((w : WithLp 2 (E × ℝ)).snd / ‖(w : WithLp 2 (E × ℝ)).fst‖) ^ 2))⁻¹ •
      WithLp.toLp 2 (‖(w : WithLp 2 (E × ℝ)).fst‖⁻¹ • (w : WithLp 2 (E × ℝ)).fst,
        (w : WithLp 2 (E × ℝ)).snd / ‖(w : WithLp 2 (E × ℝ)).fst‖) =
    WithLp.toLp 2 ((w : WithLp 2 (E × ℝ)).fst, (w : WithLp 2 (E × ℝ)).snd)
  rw [hsq, Real.sqrt_sq (inv_nonneg.mpr hn.le), inv_inv, ← WithLp.toLp_smul, Prod.smul_mk,
    smul_smul, mul_inv_cancel₀ hn.ne', one_smul, smul_eq_mul, mul_div_cancel₀ _ hn.ne']

private theorem sphereAwayToSphereProd_sphereProdToSphere (p : sphere (0 : E) 1 × ℝ) :
    sphereAwayToSphereProd (sphereProdToSphere p) (sphereProdToSphere_fst_ne_zero p) = p := by
  have hc : 0 < (√(1 + p.2 ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hnorm : ‖(sphereProdToSphere p : WithLp 2 (E × ℝ)).fst‖ = (√(1 + p.2 ^ 2))⁻¹ := by
    rw [sphereProdToSphere_fst, norm_smul, Real.norm_of_nonneg hc.le, norm_eq_of_mem_sphere p.1,
      mul_one]
  apply Prod.ext
  · apply Subtype.ext
    change ‖(sphereProdToSphere p : WithLp 2 (E × ℝ)).fst‖⁻¹ •
      (sphereProdToSphere p : WithLp 2 (E × ℝ)).fst = (p.1 : E)
    rw [hnorm, sphereProdToSphere_fst, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  · change (sphereProdToSphere p : WithLp 2 (E × ℝ)).snd /
      ‖(sphereProdToSphere p : WithLp 2 (E × ℝ)).fst‖ = p.2
    rw [hnorm, sphereProdToSphere_snd, mul_div_cancel_left₀ _ hc.ne']

open scoped Classical in
private def sphereToQuotient (q₀ : Quotient (diagonalAntipodalSetoid E))
    (w : sphere (0 : WithLp 2 (E × ℝ)) 1) : Quotient (diagonalAntipodalSetoid E) :=
  if hw : (w : WithLp 2 (E × ℝ)).fst = 0 then q₀
  else Quotient.mk _ (sphereAwayToSphereProd w hw)

private theorem sphereToQuotient_of_ne (q₀ : Quotient (diagonalAntipodalSetoid E))
    (w : sphere (0 : WithLp 2 (E × ℝ)) 1) (hw : (w : WithLp 2 (E × ℝ)).fst ≠ 0) :
    sphereToQuotient q₀ w = Quotient.mk _ (sphereAwayToSphereProd w hw) := by
  rw [sphereToQuotient, dite_eq_right hw]

private theorem sphereToQuotient_neg (q₀ : Quotient (diagonalAntipodalSetoid E))
    (w : sphere (0 : WithLp 2 (E × ℝ)) 1) : sphereToQuotient q₀ (-w) = sphereToQuotient q₀ w := by
  have hfst : ((-w : sphere (0 : WithLp 2 (E × ℝ)) 1) : WithLp 2 (E × ℝ)).fst =
      -(w : WithLp 2 (E × ℝ)).fst := by
    rw [coe_neg_sphere, WithLp.neg_fst]
  by_cases hw : (w : WithLp 2 (E × ℝ)).fst = 0
  · have hw' : ((-w : sphere (0 : WithLp 2 (E × ℝ)) 1) : WithLp 2 (E × ℝ)).fst = 0 := by
      rw [hfst, hw, neg_zero]
    rw [sphereToQuotient, sphereToQuotient, dite_eq_left hw, dite_eq_left hw']
  · have hw' : ((-w : sphere (0 : WithLp 2 (E × ℝ)) 1) : WithLp 2 (E × ℝ)).fst ≠ 0 := by
      rw [hfst]
      exact neg_ne_zero.mpr hw
    rw [sphereToQuotient_of_ne q₀ _ hw, sphereToQuotient_of_ne q₀ _ hw']
    apply quotientMk_diagonalAntipodalSetoid_eq_iff.mpr
    right
    apply Prod.ext
    · apply Subtype.ext
      change ‖(w : WithLp 2 (E × ℝ)).fst‖⁻¹ • (w : WithLp 2 (E × ℝ)).fst =
        -(‖((-w : sphere (0 : WithLp 2 (E × ℝ)) 1) : WithLp 2 (E × ℝ)).fst‖⁻¹ •
          ((-w : sphere (0 : WithLp 2 (E × ℝ)) 1) : WithLp 2 (E × ℝ)).fst)
      rw [hfst, norm_neg, smul_neg, neg_neg]
    · change (w : WithLp 2 (E × ℝ)).snd / ‖(w : WithLp 2 (E × ℝ)).fst‖ =
        -(((-w : sphere (0 : WithLp 2 (E × ℝ)) 1) : WithLp 2 (E × ℝ)).snd /
          ‖((-w : sphere (0 : WithLp 2 (E × ℝ)) 1) : WithLp 2 (E × ℝ)).fst‖)
      rw [hfst, norm_neg, coe_neg_sphere, WithLp.neg_snd, neg_div, neg_neg]

private def projectiveToQuotient (q₀ : Quotient (diagonalAntipodalSetoid E))
    (y : RealProjectiveSpace (WithLp 2 (E × ℝ))) : Quotient (diagonalAntipodalSetoid E) :=
  Quotient.lift (sphereToQuotient q₀) (by
    intro a b hab
    have hq : realProjectiveSpaceQuotientMap a = realProjectiveSpaceQuotientMap b :=
      Quotient.sound hab
    rcases realProjectiveSpaceQuotientMap_eq_iff.mp hq with rfl | h
    · rfl
    · have hab' : a = -b := Subtype.ext h
      rw [hab', sphereToQuotient_neg]) y

private theorem projectiveToQuotient_quotientMap (q₀ : Quotient (diagonalAntipodalSetoid E))
    (w : sphere (0 : WithLp 2 (E × ℝ)) 1) :
    projectiveToQuotient q₀ (realProjectiveSpaceQuotientMap w) = sphereToQuotient q₀ w := rfl

variable [FiniteDimensional ℝ E]

private theorem quotientMap_sphereProdToSphere_mem (p : sphere (0 : E) 1 × ℝ) :
    realProjectiveSpaceQuotientMap (sphereProdToSphere p) ∈ puncturedProjectiveSpace E := by
  intro h
  exact sphereProdToSphere_fst_ne_zero p ((quotientMap_eq_projectivePuncture_iff _).mp h)

private def quotientToPunctured :
    Quotient (diagonalAntipodalSetoid E) → puncturedProjectiveSpace E :=
  Quotient.lift (fun p => ⟨realProjectiveSpaceQuotientMap (sphereProdToSphere p),
      quotientMap_sphereProdToSphere_mem p⟩) (by
    rintro p q (h | h)
    · rw [h]
    · apply Subtype.ext
      change realProjectiveSpaceQuotientMap (sphereProdToSphere p) =
        realProjectiveSpaceQuotientMap (sphereProdToSphere q)
      rw [h, sphereProdToSphere_neg]
      exact realProjectiveSpaceQuotientMap_eq_iff.mpr (Or.inr (by rw [coe_neg_sphere, neg_neg])))

private theorem coe_quotientToPunctured_mk (p : sphere (0 : E) 1 × ℝ) :
    (quotientToPunctured (Quotient.mk _ p) : RealProjectiveSpace (WithLp 2 (E × ℝ))) =
      realProjectiveSpaceQuotientMap (sphereProdToSphere p) := rfl

private theorem projectiveToQuotient_quotientToPunctured (q₀ : Quotient (diagonalAntipodalSetoid E))
    (q : Quotient (diagonalAntipodalSetoid E)) :
    projectiveToQuotient q₀ (quotientToPunctured q : RealProjectiveSpace (WithLp 2 (E × ℝ))) =
      q := by
  induction q using Quotient.inductionOn with
  | _ p =>
    rw [coe_quotientToPunctured_mk, projectiveToQuotient_quotientMap,
      sphereToQuotient_of_ne q₀ _ (sphereProdToSphere_fst_ne_zero p),
      sphereAwayToSphereProd_sphereProdToSphere]

private theorem quotientToPunctured_projectiveToQuotient (q₀ : Quotient (diagonalAntipodalSetoid E))
    (y : puncturedProjectiveSpace E) :
    quotientToPunctured (projectiveToQuotient q₀ y.1) = y := by
  obtain ⟨w, hw⟩ := realProjectiveSpaceQuotientMap_surjective y.1
  have hne : (w : WithLp 2 (E × ℝ)).fst ≠ 0 := by
    intro h0
    apply y.2
    rw [← hw]
    exact (quotientMap_eq_projectivePuncture_iff w).mpr h0
  apply Subtype.ext
  rw [← hw, projectiveToQuotient_quotientMap, sphereToQuotient_of_ne q₀ w hne,
    coe_quotientToPunctured_mk, sphereProdToSphere_sphereAwayToSphereProd]

private theorem contMDiff_sphereProdToSphere {m : ℕ} [Fact (finrank ℝ E = m + 1)] :
    ContMDiff ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 (m + 1)) ∞ (sphereProdToSphere (E := E)) := by
  have hs : ContDiff ℝ ∞ (fun q : E × ℝ => (√(1 + q.2 ^ 2))⁻¹) := by
    refine ContDiff.inv ((contDiff_const.add (contDiff_snd.pow 2)).sqrt fun q => ?_) fun q => ?_
    · positivity
    · exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hL : ContDiff ℝ ∞ (fun q : E × ℝ => WithLp.toLp 2 q) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff
  have hin : ContMDiff ((𝓡 m).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × ℝ) ∞
      (fun p : sphere (0 : E) 1 × ℝ => ((p.1 : E), p.2)) :=
    (contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space contMDiff_snd
  exact ((hs.smul hL).contMDiff.comp hin).codRestrict_sphere fun p =>
    inv_sqrt_smul_toLp_mem_sphere p.1 p.2

private theorem contMDiff_quotientToPunctured {m : ℕ} [Fact (finrank ℝ E = m + 1)] :
    ContMDiff ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 (m + 1)) ∞ (quotientToPunctured (E := E)) := by
  apply isLocalDiffeomorph_quotientMk_diagonalAntipodalSetoid.contMDiff_of_comp_of_surjective
    Quotient.mk_surjective
  apply (ContMDiff.subtypeVal_comp_iff (puncturedProjectiveSpace E) _).mp
  exact (realProjectiveSpaceQuotientMap_isLocalDiffeomorph (E := WithLp 2 (E × ℝ))
    (n := m + 1)).contMDiff.comp contMDiff_sphereProdToSphere

private theorem contMDiff_sphereAwayToSphereProd {m : ℕ} [Fact (finrank ℝ E = m + 1)]
    (U : Opens (sphere (0 : WithLp 2 (E × ℝ)) 1))
    (hU : ∀ w ∈ U, (w : WithLp 2 (E × ℝ)).fst ≠ 0) :
    ContMDiff (𝓡 (m + 1)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) ∞
      (fun v : U => sphereAwayToSphereProd v.1 (hU v.1 v.2)) := by
  have hc : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, WithLp 2 (E × ℝ)) ∞
      (fun v : U => ((v.1 : sphere (0 : WithLp 2 (E × ℝ)) 1) : WithLp 2 (E × ℝ))) :=
    contMDiff_coe_sphere.comp contMDiff_subtype_val
  have hfst : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, E) ∞ (fun v : U =>
      ‖(v.1 : WithLp 2 (E × ℝ)).fst‖⁻¹ • (v.1 : WithLp 2 (E × ℝ)).fst) := by
    intro v
    have hne := hU v.1 v.2
    exact ((((contDiffAt_norm ℝ hne).comp _ (WithLp.fstL 2 ℝ E ℝ).contDiff.contDiffAt).inv
      (norm_ne_zero_iff.mpr hne)).smul
        (WithLp.fstL 2 ℝ E ℝ).contDiff.contDiffAt).contMDiffAt.comp v (hc v)
  have hsnd : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (fun v : U =>
      (v.1 : WithLp 2 (E × ℝ)).snd / ‖(v.1 : WithLp 2 (E × ℝ)).fst‖) := by
    intro v
    have hne := hU v.1 v.2
    exact ((WithLp.sndL 2 ℝ E ℝ).contDiff.contDiffAt.div
      ((contDiffAt_norm ℝ hne).comp _ (WithLp.fstL 2 ℝ E ℝ).contDiff.contDiffAt)
      (norm_ne_zero_iff.mpr hne)).contMDiffAt.comp v (hc v)
  exact (hfst.codRestrict_sphere fun v => (sphereAwayToSphereProd v.1 (hU v.1 v.2)).1.2).prodMk
    hsnd

private theorem contMDiff_projectiveToQuotient {m : ℕ} [Fact (finrank ℝ E = m + 1)]
    (q₀ : Quotient (diagonalAntipodalSetoid E)) :
    ContMDiff (𝓡 (m + 1)) ((𝓡 m).prod 𝓘(ℝ, ℝ)) ∞
      (fun y : puncturedProjectiveSpace E => projectiveToQuotient q₀ y.1) := by
  intro y
  obtain ⟨z, hz⟩ := realProjectiveSpaceQuotientMap_surjective y.1
  let S : Opens (sphere (0 : WithLp 2 (E × ℝ)) 1) :=
    ⟨{w | (w : WithLp 2 (E × ℝ)).fst ≠ 0}, isOpen_ne_fun
      ((WithLp.fstL 2 ℝ E ℝ).continuous.comp continuous_subtype_val) continuous_const⟩
  have hS : ∀ w ∈ S, (w : WithLp 2 (E × ℝ)).fst ≠ 0 := fun w hw => hw
  have hzS : z ∈ S := by
    intro h0
    apply y.2
    rw [← hz]
    exact (quotientMap_eq_projectivePuncture_iff z).mpr h0
  let z' : S := ⟨z, hzS⟩
  have hp : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡 (m + 1)) ∞
      (fun w : S => realProjectiveSpaceQuotientMap w.1) :=
    isLocalDiffeomorph_restrict_open S
      (realProjectiveSpaceQuotientMap_isLocalDiffeomorph.isLocalDiffeomorphOn _)
  let hlocal := hp z'
  have hv : ContMDiffAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞
      (Subtype.val : puncturedProjectiveSpace E → RealProjectiveSpace (WithLp 2 (E × ℝ))) y :=
    contMDiff_subtype_val.contMDiffAt
  have hi : ContMDiffAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞
      (fun q : puncturedProjectiveSpace E => hlocal.localInverse q.1) y := by
    have hl := hlocal.contMDiffAt_localInverse
    change ContMDiffAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ hlocal.localInverse
      (realProjectiveSpaceQuotientMap z) at hl
    rw [hz] at hl
    exact hl.comp y hv
  have hsm := (isLocalDiffeomorph_quotientMk_diagonalAntipodalSetoid (E := E)
    (m := m)).contMDiff.contMDiffAt.comp y
      ((contMDiff_sphereAwayToSphereProd (m := m) S hS _).comp y hi)
  apply hsm.congr_of_eventuallyEq
  have hevent := hlocal.localInverse_eventuallyEq_right
  change (fun q => realProjectiveSpaceQuotientMap (hlocal.localInverse q).1) =ᶠ[
    𝓝 (realProjectiveSpaceQuotientMap z)] id at hevent
  rw [hz] at hevent
  have hevent' := hevent.comp_tendsto (continuous_subtype_val.tendsto y)
  filter_upwards [hevent'] with q hq
  have hq' : realProjectiveSpaceQuotientMap (hlocal.localInverse q.1).1 = q.1 := hq
  change projectiveToQuotient q₀ q.1 = Quotient.mk _
    (sphereAwayToSphereProd (hlocal.localInverse q.1).1 (hS _ (hlocal.localInverse q.1).2))
  conv_lhs => rw [← hq']
  rw [projectiveToQuotient_quotientMap,
    sphereToQuotient_of_ne q₀ _ (hS _ (hlocal.localInverse q.1).2)]

theorem exists_diffeomorph_tautologicalLineBundle_puncturedProjectiveSpace
    {m : ℕ} [Fact (finrank ℝ E = m + 1)] :
    ∃ Φ : Quotient (diagonalAntipodalSetoid E) ≃ₘ⟮(𝓡 m).prod 𝓘(ℝ, ℝ), 𝓡 (m + 1)⟯
        puncturedProjectiveSpace E,
      ∀ (x : sphere (0 : E) 1) (t : ℝ),
        realProjectiveSpaceToProjectivization
            (Φ (Quotient.mk _ (x, t)) : RealProjectiveSpace (WithLp 2 (E × ℝ))) =
          Projectivization.mk ℝ (WithLp.toLp 2 ((x : E), t))
            (toLp_sphere_prod_real_ne_zero x t) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ E = m + 1)
  obtain ⟨x₀⟩ : Nonempty (sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  refine ⟨{ toEquiv := ⟨quotientToPunctured,
              fun y => projectiveToQuotient (Quotient.mk _ (x₀, 0)) y.1,
              projectiveToQuotient_quotientToPunctured _,
              quotientToPunctured_projectiveToQuotient _⟩
            contMDiff_toFun := contMDiff_quotientToPunctured
            contMDiff_invFun := contMDiff_projectiveToQuotient _ }, ?_⟩
  intro x t
  exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨(√(1 + t ^ 2))⁻¹, rfl⟩

end Diffeomorph

end DifferentialGeometry.Topology.ProjectiveSpace
