module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Geometry.Exponential.Flat.EuclideanAxis
public import DifferentialGeometry.Geometry.Exponential.Flat.SmallRotations

@[expose] public section
section UniformDisplacement

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Exponential.Flat

variable {V : Type*} [instV : NormedAddCommGroup V]
  [instSpace : NormedSpace ℝ V] [instFD : FiniteDimensional ℝ V]

theorem exists_uniform_affine_displacement (G : Subgroup (V ≃ᵃⁱ[ℝ] V)) {R : ℝ}
    (hdisc : ∀ B : ℝ, Set.Finite {g : G | ‖(g : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ B})
    (hcov : ∀ x : V, ∃ k : G, ‖x - (k : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ R)
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : V, (g : V ≃ᵃⁱ[ℝ] V) x ≠ x) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : G, g ≠ 1 → ∀ x : V, c ≤ ‖(g : V ≃ᵃⁱ[ℝ] V) x - x‖ := by
  classical
  let S : Set G := {g | ‖(g : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ 2 * R + 1 ∧ g ≠ 1}
  have hS : S.Finite := (hdisc (2 * R + 1)).subset fun g hg => hg.1
  let K : Set ℝ := ⋃ g ∈ S,
    (fun y : V => ‖(g : V ≃ᵃⁱ[ℝ] V) y - y‖) '' Metric.closedBall 0 R
  have hK : IsCompact K := hS.isCompact_biUnion fun g hg =>
    (isCompact_closedBall (0 : V) R).image
      ((g : V ≃ᵃⁱ[ℝ] V).continuous.sub continuous_id).norm
  have hKpos : ∀ b ∈ K, 0 < b := by
    intro b hb
    rcases Set.mem_iUnion.mp hb with ⟨g, hg⟩
    rcases Set.mem_iUnion.mp hg with ⟨hgs, hy⟩
    rcases hy with ⟨y, hy, rfl⟩
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hfree g hgs.2 y))
  obtain ⟨c₀, hc₀, hmin⟩ := hK.exists_forall_le' continuous_id.continuousOn hKpos
  refine ⟨min c₀ 1, lt_min hc₀ zero_lt_one, ?_⟩
  intro g hgne x
  by_cases hsmall : ‖(g : V ≃ᵃⁱ[ℝ] V) x - x‖ < 1
  · obtain ⟨k, hk⟩ := hcov x
    let y := (k : V ≃ᵃⁱ[ℝ] V).symm x
    let a : G := k⁻¹ * g * k
    have hy : ‖y‖ ≤ R := by
      have heq := (k : V ≃ᵃⁱ[ℝ] V).isometry.dist_eq y 0
      change dist ((k : V ≃ᵃⁱ[ℝ] V) ((k : V ≃ᵃⁱ[ℝ] V).symm x))
        ((k : V ≃ᵃⁱ[ℝ] V) 0) = dist y 0 at heq
      rw [AffineIsometryEquiv.apply_symm_apply, dist_zero_right, dist_eq_norm] at heq
      exact heq ▸ hk
    have hmovement : ‖(a : V ≃ᵃⁱ[ℝ] V) y - y‖ =
        ‖(g : V ≃ᵃⁱ[ℝ] V) x - x‖ := by
      change ‖(k : V ≃ᵃⁱ[ℝ] V).symm
        ((g : V ≃ᵃⁱ[ℝ] V) ((k : V ≃ᵃⁱ[ℝ] V) ((k : V ≃ᵃⁱ[ℝ] V).symm x))) -
          (k : V ≃ᵃⁱ[ℝ] V).symm x‖ = ‖(g : V ≃ᵃⁱ[ℝ] V) x - x‖
      rw [AffineIsometryEquiv.apply_symm_apply, ← dist_eq_norm, ← dist_eq_norm]
      exact (k : V ≃ᵃⁱ[ℝ] V).symm.isometry.dist_eq _ _
    have ha0 : ‖(a : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ 2 * R + 1 := by
      have htri := dist_triangle ((a : V ≃ᵃⁱ[ℝ] V) 0) ((a : V ≃ᵃⁱ[ℝ] V) y) 0
      have htri' := dist_triangle ((a : V ≃ᵃⁱ[ℝ] V) y) y 0
      rw [(a : V ≃ᵃⁱ[ℝ] V).isometry.dist_eq, dist_zero_left, dist_zero_right,
        dist_zero_right] at htri
      simp only [dist_eq_norm, sub_zero] at htri'
      rw [hmovement] at htri'
      linarith
    have hane : a ≠ 1 := by
      intro ha
      apply hgne
      have hh := congrArg (fun z : G => k * z * k⁻¹) ha
      simpa [a, mul_assoc] using hh
    have hmem : ‖(a : V ≃ᵃⁱ[ℝ] V) y - y‖ ∈ K := by
      refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨⟨ha0, hane⟩, ?_⟩⟩
      exact ⟨y, mem_closedBall_zero_iff.mpr hy, rfl⟩
    exact (min_le_left c₀ 1).trans (hmovement ▸ hmin _ hmem)
  · exact (min_le_right c₀ 1).trans (le_of_not_gt hsmall)

end DifferentialGeometry.Geometry.Exponential.Flat
end

end UniformDisplacement

section AxisSeparation

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Exponential.Flat

variable {V : Type*} [instV : NormedAddCommGroup V]
  [instInner : InnerProductSpace ℝ V] [instFD : FiniteDimensional ℝ V]

omit instFD in
theorem affineRotationNorm_conjugate (g k : V ≃ᵃⁱ[ℝ] V) :
    affineRotationNorm (k * g * k⁻¹) = affineRotationNorm g := by
  have hop : affineLinearOperator (k * g * k⁻¹) - ContinuousLinearMap.id ℝ V =
      (k.linearIsometryEquiv : V →L[ℝ] V).comp
        ((affineLinearOperator g - ContinuousLinearMap.id ℝ V).comp
          ((k⁻¹).linearIsometryEquiv : V →L[ℝ] V)) := by
    ext x
    change k.linearIsometryEquiv (g.linearIsometryEquiv ((k⁻¹).linearIsometryEquiv x)) - x =
      k.linearIsometryEquiv
        (g.linearIsometryEquiv ((k⁻¹).linearIsometryEquiv x) - (k⁻¹).linearIsometryEquiv x)
    rw [map_sub]
    have hid := congrArg (fun L : V ≃ₗᵢ[ℝ] V => L x) (affineLinearHom.map_mul k k⁻¹)
    simp only [mul_inv_cancel, map_one] at hid
    change x = k.linearIsometryEquiv ((k⁻¹).linearIsometryEquiv x) at hid
    rw [← hid]
  unfold affineRotationNorm
  rw [hop, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

omit instFD in
theorem affine_axis_displacement_formula (g : V ≃ᵃⁱ[ℝ] V) {p q : V}
    (hp : g p = p + q) (x : V) :
    g x - x = q + (g.linearIsometryEquiv (x - p) - (x - p)) := by
  have hx := affineIsometry_apply g x
  have hp' := affineIsometry_apply g p
  rw [hp] at hp'
  rw [map_sub]
  linear_combination (norm := abel) hx - hp'

omit instFD in
theorem affineRotationNorm_le_two (g : V ≃ᵃⁱ[ℝ] V) : affineRotationNorm g ≤ 2 := by
  have hlin : ‖affineLinearOperator g‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp [affineLinearOperator]
  have hid : ‖ContinuousLinearMap.id ℝ V‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp
  exact (norm_sub_le _ _).trans (by linarith)

omit instFD in
theorem affine_conjugate_axis_movement (g k : V ≃ᵃⁱ[ℝ] V) {p q p' : V}
    (hp : g p = p + q) (hp' : (k * g * k⁻¹) p' = p' + k.linearIsometryEquiv q) :
    ‖(k * g * k⁻¹) p - g p‖ ≤
      affineRotationNorm g * ‖p - p'‖ + affineRotationNorm k * ‖q‖ := by
  have hformula := affine_axis_displacement_formula (k * g * k⁻¹) hp' p
  have hval : (k * g * k⁻¹) p - g p =
      (affineLinearOperator (k * g * k⁻¹) - ContinuousLinearMap.id ℝ V) (p - p') +
        (affineLinearOperator k - ContinuousLinearMap.id ℝ V) q := by
    change (k * g * k⁻¹) p - g p =
      ((k * g * k⁻¹).linearIsometryEquiv (p - p') - (p - p')) +
        (k.linearIsometryEquiv q - q)
    rw [hp]
    linear_combination (norm := abel) hformula
  rw [hval]
  refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
    (ContinuousLinearMap.le_opNorm _ _)) |>.trans ?_
  rw [← affineRotationNorm, ← affineRotationNorm, affineRotationNorm_conjugate]

theorem exists_near_conjugate_axis_separation (G : Subgroup (V ≃ᵃⁱ[ℝ] V)) {R : ℝ}
    (hdisc : ∀ B : ℝ, Set.Finite {a : G | ‖(a : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ B})
    (hcov : ∀ x : V, ∃ k : G, ‖x - (k : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ R)
    (hfree : ∀ a : G, a ≠ 1 → ∀ x : V, (a : V ≃ᵃⁱ[ℝ] V) x ≠ x)
    (g : G) (q : V) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ k : G,
      affineRotationNorm (k : V ≃ᵃⁱ[ℝ] V) < η → ∀ p p' : V,
      (g : V ≃ᵃⁱ[ℝ] V) p = p + q →
      ((k * g * k⁻¹ : G) : V ≃ᵃⁱ[ℝ] V) p' =
        p' + (k : V ≃ᵃⁱ[ℝ] V).linearIsometryEquiv q →
      ‖p - p'‖ < c → k * g * k⁻¹ = g := by
  obtain ⟨m, hm, hmin⟩ := exists_uniform_affine_displacement G hdisc hcov hfree
  refine ⟨m / (4 * (‖q‖ + 1)), m / 8, by positivity, by positivity, ?_⟩
  intro k hk p p' hp hp' hdist
  have hbound := affine_conjugate_axis_movement (g : V ≃ᵃⁱ[ℝ] V)
    (k : V ≃ᵃⁱ[ℝ] V) hp hp'
  change ‖((k * g * k⁻¹ : G) : V ≃ᵃⁱ[ℝ] V) p - (g : V ≃ᵃⁱ[ℝ] V) p‖ ≤
    affineRotationNorm (g : V ≃ᵃⁱ[ℝ] V) * ‖p - p'‖ +
      affineRotationNorm (k : V ≃ᵃⁱ[ℝ] V) * ‖q‖ at hbound
  have hrot := affineRotationNorm_le_two (g : V ≃ᵃⁱ[ℝ] V)
  have hrotk : 0 ≤ affineRotationNorm (k : V ≃ᵃⁱ[ℝ] V) := norm_nonneg _
  have hkq : affineRotationNorm (k : V ≃ᵃⁱ[ℝ] V) * ‖q‖ < m / 4 := by
    have hmul := (lt_div_iff₀ (by positivity : 0 < 4 * (‖q‖ + 1))).mp hk
    nlinarith [norm_nonneg q]
  have hsmall : ‖((k * g * k⁻¹ : G) : V ≃ᵃⁱ[ℝ] V) p - (g : V ≃ᵃⁱ[ℝ] V) p‖ < m := by
    have hproduct := mul_le_mul_of_nonneg_right hrot (norm_nonneg (p - p'))
    nlinarith
  by_contra hne
  have hne' : (k * g * k⁻¹) * g⁻¹ ≠ 1 := by
    intro heq
    exact hne (mul_inv_eq_one.mp heq)
  have hh := hmin ((k * g * k⁻¹) * g⁻¹) hne' ((g : V ≃ᵃⁱ[ℝ] V) p)
  change m ≤ ‖((k * g * k⁻¹ : G) : V ≃ᵃⁱ[ℝ] V)
    ((g : V ≃ᵃⁱ[ℝ] V).symm ((g : V ≃ᵃⁱ[ℝ] V) p)) - (g : V ≃ᵃⁱ[ℝ] V) p‖ at hh
  rw [AffineIsometryEquiv.symm_apply_apply] at hh
  exact (not_lt_of_ge hh) hsmall

end DifferentialGeometry.Geometry.Exponential.Flat
end

end AxisSeparation

section BasedRotations

set_option autoImplicit false

noncomputable section

open Set Submodule

namespace DifferentialGeometry.Geometry.Exponential.Flat

variable {V : Type*} [instV : NormedAddCommGroup V]
  [instInner : InnerProductSpace ℝ V] [instFD : FiniteDimensional ℝ V]

omit instFD in
theorem affine_recenter_zero (g : V ≃ᵃⁱ[ℝ] V) (p : V) :
    (MulAut.conj (AffineIsometryEquiv.constVAdd ℝ V (-p)) g) 0 = g p - p := by
  rw [MulAut.conj_apply]
  have hinv : (AffineIsometryEquiv.constVAdd ℝ V (-p))⁻¹ =
      AffineIsometryEquiv.constVAdd ℝ V p := by rw [affine_constVAdd_neg, inv_inv]
  rw [hinv]
  change -p + g (p + 0) = g p - p
  simp only [add_zero, sub_eq_add_neg, add_comm]

theorem smallRotation_displacements_span_at (G : Subgroup (V ≃ᵃⁱ[ℝ] V)) {R ε : ℝ}
    (hcov : ∀ x : V, ∃ g : G, ‖x - (g : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ R)
    (hε : 0 < ε) (p : V) :
    Submodule.span ℝ {v : V | ∃ g : G,
      affineRotationNorm (g : V ≃ᵃⁱ[ℝ] V) < ε ∧ (g : V ≃ᵃⁱ[ℝ] V) p - p = v} = ⊤ := by
  let a := AffineIsometryEquiv.constVAdd ℝ V (-p)
  let Φ : (V ≃ᵃⁱ[ℝ] V) →* (V ≃ᵃⁱ[ℝ] V) := (MulAut.conj a).toMonoidHom
  let H := G.map Φ
  have hHcov : ∀ x : V, ∃ g : H, ‖x - (g : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ R + ‖p‖ := by
    intro x
    obtain ⟨g, hg⟩ := hcov (x + p)
    let g' : H := ⟨Φ g, Subgroup.mem_map_of_mem Φ g.property⟩
    refine ⟨g', ?_⟩
    have hzero : (g' : V ≃ᵃⁱ[ℝ] V) 0 = (g : V ≃ᵃⁱ[ℝ] V) p - p :=
      affine_recenter_zero (g : V ≃ᵃⁱ[ℝ] V) p
    rw [hzero]
    have hdist := norm_add_le (x + p - (g : V ≃ᵃⁱ[ℝ] V) 0)
      ((g : V ≃ᵃⁱ[ℝ] V) 0 - (g : V ≃ᵃⁱ[ℝ] V) p)
    have hnorm : ‖(g : V ≃ᵃⁱ[ℝ] V) 0 - (g : V ≃ᵃⁱ[ℝ] V) p‖ = ‖p‖ := by
      rw [← dist_eq_norm, (g : V ≃ᵃⁱ[ℝ] V).isometry.dist_eq, dist_zero_left]
    rw [hnorm] at hdist
    have heq : x - ((g : V ≃ᵃⁱ[ℝ] V) p - p) =
        (x + p - (g : V ≃ᵃⁱ[ℝ] V) 0) +
          ((g : V ≃ᵃⁱ[ℝ] V) 0 - (g : V ≃ᵃⁱ[ℝ] V) p) := by abel
    rw [heq]
    exact hdist.trans (add_le_add hg le_rfl)
  have hspan := smallRotation_displacements_span H hHcov hε
  apply top_unique
  rw [← hspan]
  apply Submodule.span_mono
  rintro v ⟨g', hrot, hv⟩
  obtain ⟨g, hg, heq⟩ := Subgroup.mem_map.mp g'.property
  refine ⟨⟨g, hg⟩, ?_, ?_⟩
  · have hnorm := affineRotationNorm_conjugate g a
    rw [← heq] at hrot
    exact hnorm ▸ hrot
  · rw [← hv, ← heq]
    exact (affine_recenter_zero g p).symm

end DifferentialGeometry.Geometry.Exponential.Flat
end

end BasedRotations

section NearConjugateAxes

set_option autoImplicit false

noncomputable section

open Set Submodule

namespace DifferentialGeometry.Geometry.Exponential.Flat

variable {V : Type*} [instV : NormedAddCommGroup V]
  [instInner : InnerProductSpace ℝ V]

private theorem nearConjugate_linear_apply (g k : V ≃ᵃⁱ[ℝ] V) (x : V) :
    (k * g * k⁻¹).linearIsometryEquiv (k.linearIsometryEquiv x) =
      k.linearIsometryEquiv (g.linearIsometryEquiv x) := by
  have hi := congrArg (fun L : V ≃ₗᵢ[ℝ] V => L x) (affineLinearHom.map_mul k⁻¹ k)
  simp only [inv_mul_cancel, map_one] at hi
  change x = (k⁻¹).linearIsometryEquiv (k.linearIsometryEquiv x) at hi
  change k.linearIsometryEquiv
    (g.linearIsometryEquiv ((k⁻¹).linearIsometryEquiv (k.linearIsometryEquiv x))) =
      k.linearIsometryEquiv (g.linearIsometryEquiv x)
  rw [← hi]

private theorem nearConjugate_fixed_le (g k : V ≃ᵃⁱ[ℝ] V)
    (hk : affineRotationNorm k < 1) (hcomm : Commute g (k * g * k⁻¹))
    (w : V) (hw : g.linearIsometryEquiv w = w) :
    (k * g * k⁻¹).linearIsometryEquiv w = w := by
  let A := g.linearIsometryEquiv
  let B := k.linearIsometryEquiv
  let C := (k * g * k⁻¹).linearIsometryEquiv
  let u := C w - w
  have hAC : A (C w) = C (A w) := by
    have hlin := congrArg (fun L : V ≃ₗᵢ[ℝ] V => L w) (hcomm.map affineLinearHom).eq
    exact hlin
  have hAu : A u = u := by
    dsimp [u]
    rw [map_sub, hAC, hw]
  have hCBu : C (B u) = B u := by
    dsimp [C, B]
    rw [nearConjugate_linear_apply, hAu]
  have horth : inner ℝ (B u) u = 0 := by
    dsimp [u]
    rw [inner_sub_right, ← hCBu, C.inner_map_map, hCBu, sub_self]
  have hsquare := norm_sub_sq_real (B u) u
  rw [horth, B.norm_map, mul_zero, sub_zero] at hsquare
  have hbound : ‖B u - u‖ ≤ affineRotationNorm k * ‖u‖ := by
    exact ContinuousLinearMap.le_opNorm
      (affineLinearOperator k - ContinuousLinearMap.id ℝ V) u
  have hu : u = 0 := by
    by_contra hne
    have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hne
    have hlt : ‖B u - u‖ < ‖u‖ :=
      hbound.trans_lt (by nlinarith)
    nlinarith [norm_nonneg (B u - u), sq_nonneg ‖u‖]
  exact sub_eq_zero.mp hu

private theorem nearConjugate_inverse_norm (k : V ≃ᵃⁱ[ℝ] V) :
    affineRotationNorm k⁻¹ = affineRotationNorm k := by
  have h := affineRotationNorm_mul_inv (1 : V ≃ᵃⁱ[ℝ] V) k
  simp only [one_mul] at h
  rw [h, norm_sub_rev]
  rfl

theorem nearConjugate_fixedSpace_eq (g k : V ≃ᵃⁱ[ℝ] V)
    (hk : affineRotationNorm k < 1) (hcomm : Commute g (k * g * k⁻¹)) :
    ((g.linearIsometryEquiv : V →ₗ[ℝ] V) - LinearMap.id).ker =
      (((k * g * k⁻¹).linearIsometryEquiv : V →ₗ[ℝ] V) - LinearMap.id).ker := by
  have hc : k⁻¹ * (k * g * k⁻¹) * (k⁻¹)⁻¹ = g := by group
  have hki : affineRotationNorm k⁻¹ < 1 := by rw [nearConjugate_inverse_norm]; exact hk
  apply le_antisymm
  · intro w hw
    exact sub_eq_zero.mpr (nearConjugate_fixed_le g k hk hcomm w (sub_eq_zero.mp hw))
  · intro w hw
    have hrev : Commute (k * g * k⁻¹) (k⁻¹ * (k * g * k⁻¹) * (k⁻¹)⁻¹) := by
      rw [hc]
      exact hcomm.symm
    have hv := nearConjugate_fixed_le (k * g * k⁻¹) k⁻¹ hki hrev w
      (sub_eq_zero.mp hw)
    rw [hc] at hv
    exact sub_eq_zero.mpr hv

theorem nearConjugate_axis_points (g k : V ≃ᵃⁱ[ℝ] V)
    (hk : affineRotationNorm k < 1) (hcomm : Commute g (k * g * k⁻¹))
    {p q p' q' : V} (hp : g p = p + q) (hq : g.linearIsometryEquiv q = q)
    (hp' : (k * g * k⁻¹) p' = p' + q')
    (hq' : (k * g * k⁻¹).linearIsometryEquiv q' = q') :
    g.linearIsometryEquiv (p - p') = p - p' := by
  let h := k * g * k⁻¹
  let A := g.linearIsometryEquiv
  let C := h.linearIsometryEquiv
  have hfix := nearConjugate_fixedSpace_eq g k hk hcomm
  have hCq : C q = q := by
    have hm : q ∈ ((A : V →ₗ[ℝ] V) - LinearMap.id).ker := sub_eq_zero.mpr hq
    rw [hfix] at hm
    exact sub_eq_zero.mp hm
  have hcommPoint : g (h p) = h (g p) := by
    exact congrArg (fun f : V ≃ᵃⁱ[ℝ] V => f p) hcomm.eq
  have hgHp : g (h p) = h p + q := by
    rw [hcommPoint, hp]
    change h.linearIsometryEquiv q = q at hCq
    simpa only [vadd_eq_add, hCq, add_comm] using h.map_vadd p q
  have hdelta : A (h p - p) = h p - p := by
    have hm := g.map_vsub (h p) p
    simp only [hgHp, hp, vsub_eq_sub] at hm
    simpa only [add_sub_add_right_eq_sub] using hm
  have hAq' : A q' = q' := by
    have hm : q' ∈ ((C : V →ₗ[ℝ] V) - LinearMap.id).ker := sub_eq_zero.mpr hq'
    rw [← hfix] at hm
    exact sub_eq_zero.mp hm
  let u := C (p - p') - (p - p')
  have hformula : h p - p = q' + u := by
    have h1 := affineIsometry_apply h p
    have h2 := affineIsometry_apply h p'
    rw [hp'] at h2
    dsimp [u, C]
    rw [map_sub]
    linear_combination (norm := abel) h1 - h2
  have hAu : A u = u := by
    have heq : u = (h p - p) - q' := by rw [hformula]; abel
    rw [heq, map_sub, hdelta, hAq']
  have hCu : C u = u := by
    have hm : u ∈ ((A : V →ₗ[ℝ] V) - LinearMap.id).ker := sub_eq_zero.mpr hAu
    rw [hfix] at hm
    exact sub_eq_zero.mp hm
  have hzero : inner ℝ u u = 0 := by
    change inner ℝ u (C (p - p') - (p - p')) = 0
    rw [inner_sub_right, ← hCu, C.inner_map_map, hCu, sub_self]
  have hCd : C (p - p') = p - p' := sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  have hm : p - p' ∈ ((C : V →ₗ[ℝ] V) - LinearMap.id).ker := sub_eq_zero.mpr hCd
  rw [← hfix] at hm
  exact sub_eq_zero.mp hm

end DifferentialGeometry.Geometry.Exponential.Flat
end

end NearConjugateAxes


set_option autoImplicit false

noncomputable section

open Set Submodule

namespace DifferentialGeometry.Geometry.Exponential.Flat

variable {V : Type*} [instV : NormedAddCommGroup V]
  [instInner : InnerProductSpace ℝ V] [instFD : FiniteDimensional ℝ V]

def affineAxisPoint (g : V ≃ᵃⁱ[ℝ] V) : V := (exists_affineAxis_point g).choose

def affineAxisVector (g : V ≃ᵃⁱ[ℝ] V) : V :=
  (exists_affineAxis_point g).choose_spec.choose

theorem affineAxisPoint_apply (g : V ≃ᵃⁱ[ℝ] V) :
    g (affineAxisPoint g) = affineAxisPoint g + affineAxisVector g :=
  (exists_affineAxis_point g).choose_spec.choose_spec.1

theorem affineAxisVector_fixed (g : V ≃ᵃⁱ[ℝ] V) :
    g.linearIsometryEquiv (affineAxisVector g) = affineAxisVector g :=
  (exists_affineAxis_point g).choose_spec.choose_spec.2

def affineAxis (g : V ≃ᵃⁱ[ℝ] V) : Set V :=
  {p | g.linearIsometryEquiv (g p - p) = g p - p}

theorem mem_affineAxis_iff {g : V ≃ᵃⁱ[ℝ] V} {p : V} :
    p ∈ affineAxis g ↔ g p = p + affineAxisVector g := by
  constructor
  · intro hp
    have hq := affine_axis_vector_unique g (affineAxisPoint_apply g)
      (affineAxisVector_fixed g) (p := affineAxisPoint g) (p' := p)
      (q' := g p - p) (by abel) hp
    rw [hq]
    abel
  · intro hp
    change g.linearIsometryEquiv (g p - p) = g p - p
    rw [hp, add_sub_cancel_left, affineAxisVector_fixed]

theorem affineAxis_nonempty (g : V ≃ᵃⁱ[ℝ] V) : (affineAxis g).Nonempty :=
  ⟨affineAxisPoint g, mem_affineAxis_iff.mpr (affineAxisPoint_apply g)⟩

theorem affineAxisVector_conjugate (g k : V ≃ᵃⁱ[ℝ] V) :
    affineAxisVector (k * g * k⁻¹) = k.linearIsometryEquiv (affineAxisVector g) := by
  obtain ⟨hp, hq⟩ := affine_axis_conjugate g k
    (affineAxisPoint_apply g) (affineAxisVector_fixed g)
  exact affine_axis_vector_unique (k * g * k⁻¹)
    (affineAxisPoint_apply _) (affineAxisVector_fixed _) hp hq

theorem affineAxis_sub_vector (g : V ≃ᵃⁱ[ℝ] V) {p : V} (hp : p ∈ affineAxis g) :
    p - affineAxisVector g ∈ affineAxis g := by
  apply mem_affineAxis_iff.mpr
  have hf := affineIsometry_apply g (p - affineAxisVector g)
  have hfp := affineIsometry_apply g p
  rw [mem_affineAxis_iff.mp hp] at hfp
  rw [g.linearIsometryEquiv.map_sub, affineAxisVector_fixed] at hf
  linear_combination (norm := abel) hf - hfp

theorem affineAxis_image (g k : V ≃ᵃⁱ[ℝ] V) {p : V} (hp : p ∈ affineAxis g) :
    k p ∈ affineAxis (k * g * k⁻¹) := by
  apply mem_affineAxis_iff.mpr
  rw [affineAxisVector_conjugate]
  exact (affine_axis_conjugate g k (mem_affineAxis_iff.mp hp)
    (affineAxisVector_fixed g)).1

theorem affine_axis_contraction (g k : V ≃ᵃⁱ[ℝ] V) {p p' : V}
    (hp : p ∈ affineAxis g) (hp' : p' ∈ affineAxis (k * g * k⁻¹)) :
    ‖(k * g * k⁻¹) (p - affineAxisVector g) - p‖ ≤
      affineRotationNorm g * ‖p - p'‖ + affineRotationNorm k * ‖affineAxisVector g‖ := by
  let h := k * g * k⁻¹
  let q := affineAxisVector g
  have hpval := mem_affineAxis_iff.mp hp'
  rw [affineAxisVector_conjugate] at hpval
  have hformula := affine_axis_displacement_formula h hpval (p - q)
  have hfixed : h.linearIsometryEquiv (k.linearIsometryEquiv q) =
      k.linearIsometryEquiv q := by
    exact (affine_axis_conjugate g k (mem_affineAxis_iff.mp hp)
      (affineAxisVector_fixed g)).2
  have heq : h (p - q) - p =
      (affineLinearOperator h - ContinuousLinearMap.id ℝ V) (p - p') +
        h.linearIsometryEquiv ((affineLinearOperator k - ContinuousLinearMap.id ℝ V) q) := by
    change h (p - q) - p = (h.linearIsometryEquiv (p - p') - (p - p')) +
      h.linearIsometryEquiv (k.linearIsometryEquiv q - q)
    simp only [h.linearIsometryEquiv.map_sub, hfixed]
    dsimp [q] at hformula ⊢
    rw [h.linearIsometryEquiv.map_sub, h.linearIsometryEquiv.map_sub] at hformula
    linear_combination (norm := abel) hformula
  rw [heq]
  have hb := (norm_add_le
    ((affineLinearOperator h - ContinuousLinearMap.id ℝ V) (p - p'))
    (h.linearIsometryEquiv ((affineLinearOperator k - ContinuousLinearMap.id ℝ V) q)))
    |>.trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
      (by simpa only [LinearIsometryEquiv.norm_map] using
        ContinuousLinearMap.le_opNorm (affineLinearOperator k - ContinuousLinearMap.id ℝ V) q))
  change ‖(affineLinearOperator h - ContinuousLinearMap.id ℝ V) (p - p') +
    h.linearIsometryEquiv ((affineLinearOperator k - ContinuousLinearMap.id ℝ V) q)‖ ≤
    affineRotationNorm h * ‖p - p'‖ + affineRotationNorm k * ‖q‖ at hb
  simpa only [h, affineRotationNorm_conjugate] using hb

theorem smallRotation_is_translation (G : Subgroup (V ≃ᵃⁱ[ℝ] V)) {R : ℝ}
    (hdisc : ∀ B : ℝ, Set.Finite {a : G | ‖(a : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ B})
    (hcov : ∀ x : V, ∃ k : G, ‖x - (k : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ R)
    (hfree : ∀ a : G, a ≠ 1 → ∀ x : V, (a : V ≃ᵃⁱ[ℝ] V) x ≠ x)
    (g : G) (hrot : affineRotationNorm (g : V ≃ᵃⁱ[ℝ] V) < 1 / 4) :
    (g : V ≃ᵃⁱ[ℝ] V).linearIsometryEquiv = 1 := by
  classical
  let q := affineAxisVector (g : V ≃ᵃⁱ[ℝ] V)
  let p₀ := affineAxisPoint (g : V ≃ᵃⁱ[ℝ] V)
  obtain ⟨η, c, hη, hc, hsep⟩ :=
    exists_near_conjugate_axis_separation G hdisc hcov hfree g q
  let ε := min (min η 1) (c / (8 * (‖q‖ + 1)))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεη : ε ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hεone : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hεq : ε * ‖q‖ < c / 4 := by
    have hb : ε * (8 * (‖q‖ + 1)) ≤ c :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [norm_nonneg q]
  let C : Set G := {h | ∃ k : G, affineRotationNorm (k : V ≃ᵃⁱ[ℝ] V) < ε ∧
    h = k * g * k⁻¹ ∧ h ≠ g}
  by_contra hnot
  have hC : C.Nonempty := by
    by_contra he
    have hcomm : ∀ k : G, affineRotationNorm (k : V ≃ᵃⁱ[ℝ] V) < ε →
        k * g * k⁻¹ = g := by
      intro k hk
      by_contra hne
      exact he ⟨k * g * k⁻¹, k, hk, rfl, hne⟩
    let F := ((g : V ≃ᵃⁱ[ℝ] V).linearIsometryEquiv : V →ₗ[ℝ] V) - LinearMap.id
    have hspan := smallRotation_displacements_span_at G hcov hε p₀
    have hle : Submodule.span ℝ {v | ∃ k : G,
        affineRotationNorm (k : V ≃ᵃⁱ[ℝ] V) < ε ∧ (k : V ≃ᵃⁱ[ℝ] V) p₀ - p₀ = v} ≤
        F.ker := by
      apply Submodule.span_le.mpr
      rintro v ⟨k, hk, rfl⟩
      have haxis := affineAxis_image (g : V ≃ᵃⁱ[ℝ] V) (k : V ≃ᵃⁱ[ℝ] V)
        (mem_affineAxis_iff.mpr (affineAxisPoint_apply (g : V ≃ᵃⁱ[ℝ] V)))
      change (k : V ≃ᵃⁱ[ℝ] V) p₀ ∈ affineAxis
        ((k * g * k⁻¹ : G) : V ≃ᵃⁱ[ℝ] V) at haxis
      rw [hcomm k hk] at haxis
      have heq := (g : V ≃ᵃⁱ[ℝ] V).map_vsub ((k : V ≃ᵃⁱ[ℝ] V) p₀) p₀
      rw [mem_affineAxis_iff.mp haxis, affineAxisPoint_apply] at heq
      exact sub_eq_zero.mpr (by simpa [F] using heq)
    rw [hspan] at hle
    have hz : F = 0 := LinearMap.ker_eq_top.mp (top_le_iff.mp hle)
    apply hnot
    ext v
    have hv := congrArg (fun L : V →ₗ[ℝ] V => L v) hz
    exact sub_eq_zero.mp hv
  let D : Set ℝ := {r | ∃ h ∈ C, ∃ p ∈ affineAxis (g : V ≃ᵃⁱ[ℝ] V),
    ∃ p' ∈ affineAxis (h : V ≃ᵃⁱ[ℝ] V), r = ‖p - p'‖}
  have hD : D.Nonempty := by
    obtain ⟨h, hh⟩ := hC
    obtain ⟨p, hp⟩ := affineAxis_nonempty (g : V ≃ᵃⁱ[ℝ] V)
    obtain ⟨p', hp'⟩ := affineAxis_nonempty (h : V ≃ᵃⁱ[ℝ] V)
    exact ⟨‖p - p'‖, h, hh, p, hp, p', hp', rfl⟩
  have hDc : ∀ r ∈ D, c ≤ r := by
    rintro r ⟨h, ⟨k, hk, heq, hne⟩, p, hp, p', hp', rfl⟩
    by_contra hlt
    subst h
    have hp'val := mem_affineAxis_iff.mp hp'
    change (↑k * ↑g * (↑k)⁻¹ : V ≃ᵃⁱ[ℝ] V) p' =
      p' + affineAxisVector (↑k * ↑g * (↑k)⁻¹) at hp'val
    rw [affineAxisVector_conjugate] at hp'val
    exact hne (hsep k (hk.trans_le hεη) p p'
      (mem_affineAxis_iff.mp hp) hp'val (lt_of_not_ge hlt))
  have hDb : BddBelow D := ⟨c, hDc⟩
  let d := sInf D
  have hcd : c ≤ d := le_csInf hD hDc
  have hd : 0 < d := hc.trans_le hcd
  obtain ⟨r, hr, hrd⟩ := (csInf_lt_iff hDb hD).mp (by linarith : sInf D < 2 * d)
  obtain ⟨h, hh, p, hp, p', hp', rfl⟩ := hr
  obtain ⟨k, hk, heq, hne⟩ := hh
  subst h
  let h : G := k * g * k⁻¹
  let k' : G := h * g⁻¹
  have hk' : affineRotationNorm (k' : V ≃ᵃⁱ[ℝ] V) < ε := by
    have hb := affineRotationNorm_commutator (k : V ≃ᵃⁱ[ℝ] V) (g : V ≃ᵃⁱ[ℝ] V)
    change affineRotationNorm (k' : V ≃ᵃⁱ[ℝ] V) ≤
      2 * affineRotationNorm (k : V ≃ᵃⁱ[ℝ] V) * affineRotationNorm
        (g : V ≃ᵃⁱ[ℝ] V) at hb
    have hkg : 0 ≤ affineRotationNorm (k : V ≃ᵃⁱ[ℝ] V) := norm_nonneg _
    nlinarith
  have hconj : k' * g * k'⁻¹ = h * g * h⁻¹ := by dsimp [k']; group
  have hnewne : h * g * h⁻¹ ≠ g := by
    intro hn
    have hcomm : Commute (g : V ≃ᵃⁱ[ℝ] V) (h : V ≃ᵃⁱ[ℝ] V) := by
      have he : g * h = h * g := by
        have hv := congrArg (fun a : G => a * h) hn
        simpa only [mul_assoc, inv_mul_cancel, mul_one] using hv.symm
      exact congrArg Subtype.val he
    have hdifference := nearConjugate_axis_points (g : V ≃ᵃⁱ[ℝ] V)
      (k : V ≃ᵃⁱ[ℝ] V) (hk.trans_le hεone) hcomm
      (mem_affineAxis_iff.mp hp) (affineAxisVector_fixed _) (mem_affineAxis_iff.mp hp')
      (affineAxisVector_fixed _)
    have hgp' : (g : V ≃ᵃⁱ[ℝ] V) p' = p' + q := by
      have hv := (g : V ≃ᵃⁱ[ℝ] V).map_vsub p p'
      rw [mem_affineAxis_iff.mp hp] at hv
      change (g : V ≃ᵃⁱ[ℝ] V).linearIsometryEquiv (p - p') =
        p + affineAxisVector (g : V ≃ᵃⁱ[ℝ] V) - (g : V ≃ᵃⁱ[ℝ] V) p' at hv
      rw [hdifference] at hv
      dsimp [q]
      linear_combination (norm := abel) hv
    have hp'val := mem_affineAxis_iff.mp hp'
    change (↑k * ↑g * (↑k)⁻¹ : V ≃ᵃⁱ[ℝ] V) p' =
      p' + affineAxisVector (↑k * ↑g * (↑k)⁻¹) at hp'val
    rw [affineAxisVector_conjugate] at hp'val
    exact hne (hsep k (hk.trans_le hεη) p' p' hgp' hp'val
      (by simpa using hc))
  have hnew : h * g * h⁻¹ ∈ C := ⟨k', hk', hconj.symm, hnewne⟩
  let x := p - q
  have hx : x ∈ affineAxis (g : V ≃ᵃⁱ[ℝ] V) := affineAxis_sub_vector _ hp
  have hy : (h : V ≃ᵃⁱ[ℝ] V) x ∈ affineAxis ((h * g * h⁻¹ : G) : V ≃ᵃⁱ[ℝ] V) :=
    affineAxis_image _ _ hx
  have hb := affine_axis_contraction (g : V ≃ᵃⁱ[ℝ] V) (k : V ≃ᵃⁱ[ℝ] V) hp hp'
  have hkq : affineRotationNorm (k : V ≃ᵃⁱ[ℝ] V) * ‖q‖ < c / 4 :=
    (mul_le_mul_of_nonneg_right hk.le (norm_nonneg q)).trans_lt hεq
  have hsmall : ‖(h : V ≃ᵃⁱ[ℝ] V) x - p‖ < d := by
    have hmul := mul_lt_mul_of_pos_right hrot (by positivity : 0 < 2 * d)
    have hrnon := norm_nonneg (p - p')
    have hgrot : 0 ≤ affineRotationNorm (g : V ≃ᵃⁱ[ℝ] V) := norm_nonneg _
    change ‖(h : V ≃ᵃⁱ[ℝ] V) x - p‖ ≤
      affineRotationNorm (g : V ≃ᵃⁱ[ℝ] V) * ‖p - p'‖ +
        affineRotationNorm (k : V ≃ᵃⁱ[ℝ] V) * ‖q‖ at hb
    nlinarith
  have hmem : ‖p - (h : V ≃ᵃⁱ[ℝ] V) x‖ ∈ D := ⟨h * g * h⁻¹, hnew, p, hp,
    (h : V ≃ᵃⁱ[ℝ] V) x, hy, rfl⟩
  have hdist : ‖p - (h : V ≃ᵃⁱ[ℝ] V) x‖ < d := by
    rw [norm_sub_rev]
    exact hsmall
  exact (not_lt_of_ge (csInf_le hDb hmem)) hdist

theorem affineTranslationModule_span_eq_top (G : Subgroup (V ≃ᵃⁱ[ℝ] V)) {R : ℝ}
    (hdisc : ∀ B : ℝ, Set.Finite {a : G | ‖(a : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ B})
    (hcov : ∀ x : V, ∃ k : G, ‖x - (k : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ R)
    (hfree : ∀ a : G, a ≠ 1 → ∀ x : V, (a : V ≃ᵃⁱ[ℝ] V) x ≠ x) :
    Submodule.span ℝ (affineTranslationModule G : Set V) = ⊤ := by
  have hs := smallRotation_displacements_span G hcov (by norm_num : (0 : ℝ) < 1 / 4)
  apply top_le_iff.mp
  rw [← hs]
  apply Submodule.span_mono
  rintro v ⟨g, hg, rfl⟩
  apply mem_affineTranslationModule.mpr
  have hlin := smallRotation_is_translation G hdisc hcov hfree g hg
  have heq : AffineIsometryEquiv.constVAdd ℝ V ((g : V ≃ᵃⁱ[ℝ] V) 0) = g := by
    ext x
    rw [affineIsometry_apply (g : V ≃ᵃⁱ[ℝ] V) x, hlin]
    change (g : V ≃ᵃⁱ[ℝ] V) 0 + x = x + (g : V ≃ᵃⁱ[ℝ] V) 0
    exact add_comm _ _
  rw [heq]
  exact g.property

end DifferentialGeometry.Geometry.Exponential.Flat
