import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarLevelTorus
import DifferentialGeometry.Topology.Manifold.Boundary.DefiningFunction
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import DifferentialGeometry.Topology.Compactness.Tube

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

universe u

section Blend

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

theorem mfderiv_cutoffBlend_pos {h ρ : M → ℝ} {φ : ℝ → ℝ} {c : ℝ} {y : M}
    {v : TangentSpace I y}
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h y) (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ y)
    (hφ : DifferentiableAt ℝ φ (ρ y)) (hφ0 : 0 ≤ φ (ρ y)) (hφ1 : φ (ρ y) ≤ 1)
    (hφ' : deriv φ (ρ y) ≤ 0) (hD : ρ y - c - h y ≤ 0)
    (hhv : 0 < (show ℝ from mfderiv I 𝓘(ℝ, ℝ) h y v))
    (hρv : 0 < (show ℝ from mfderiv I 𝓘(ℝ, ℝ) ρ y v)) :
    0 < (show ℝ from
      mfderiv I 𝓘(ℝ, ℝ) (fun y => h y + φ (ρ y) * (ρ y - c - h y)) y v) := by
  set Lh : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) h y with hLh
  set Lρ : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) ρ y with hLρ
  have hh' : HasMFDerivAt I 𝓘(ℝ, ℝ) h y Lh := hh.hasMFDerivAt
  have hρ' : HasMFDerivAt I 𝓘(ℝ, ℝ) ρ y Lρ := hρ.hasMFDerivAt
  have hcst : ∀ k : ℝ, HasMFDerivAt I 𝓘(ℝ, ℝ) (fun _ : M => k) y (0 : E →L[ℝ] ℝ) :=
    fun k => hasMFDerivAt_const k y
  set Lφ : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ (ρ y))).comp Lρ with hLφ
  have hφρ : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => φ (ρ y)) y Lφ :=
    hφ.hasDerivAt.hasFDerivAt.hasMFDerivAt.comp y hρ'
  have hD' : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => ρ y - c - h y) y ((Lρ - 0 - Lh : E →L[ℝ] ℝ)) :=
    (hρ'.sub (hcst c)).sub hh'
  have hall : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => h y + φ (ρ y) * (ρ y - c - h y)) y
      ((Lh + (φ (ρ y) • (Lρ - 0 - Lh) + (ρ y - c - h y) • Lφ) : E →L[ℝ] ℝ)) :=
    hh'.add (hφρ.mul hD')
  change 0 < (show ℝ from mfderiv I 𝓘(ℝ, ℝ)
    (fun y => h y + φ (ρ y) * (ρ y - c - h y)) y v)
  rw [hall.mfderiv]
  change 0 < Lh v at hhv
  change 0 < Lρ v at hρv
  have hval : ∀ w : E,
      ((Lh + (φ (ρ y) • (Lρ - 0 - Lh) + (ρ y - c - h y) • Lφ)) : E →L[ℝ] ℝ) w =
      Lh w + (φ (ρ y) * (Lρ w - Lh w) + (ρ y - c - h y) * (deriv φ (ρ y) * Lρ w)) := by
    intro w
    simp only [sub_zero, hLφ, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ContinuousLinearMap.coe_comp, comp_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, one_apply_eq_self]
    ring
  change 0 < ((Lh + (φ (ρ y) • (Lρ - 0 - Lh) + (ρ y - c - h y) • Lφ)) : E →L[ℝ] ℝ) v
  rw [hval v]
  have hcross : 0 ≤ (ρ y - c - h y) * (deriv φ (ρ y) * Lρ v) :=
    mul_nonneg_of_nonpos_of_nonpos hD (mul_nonpos_of_nonpos_of_nonneg hφ' hρv.le)
  set m : ℝ := min (Lh v) (Lρ v) with hm
  have hm0 : 0 < m := lt_min hhv hρv
  have hm1 : m ≤ Lh v := min_le_left _ _
  have hm2 : m ≤ Lρ v := min_le_right _ _
  nlinarith [mul_nonneg (sub_nonneg.mpr hφ1) (sub_nonneg.mpr hm1),
    mul_nonneg hφ0 (sub_nonneg.mpr hm2)]

end Blend

theorem CompactCarrier.exists_boundary_definingFunction (W : CompactCarrier.{u})
    (hb : ∃ y : W.Carrier, W.model.IsBoundaryPoint y) :
    ∃ (ρ : W.Carrier → ℝ) (O : Set W.Carrier), IsOpen O ∧ ContMDiff W.model 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ x, 0 ≤ ρ x) ∧ (∀ x, ρ x = 0 ↔ W.model.IsBoundaryPoint x) ∧
      (∀ x, W.model.IsBoundaryPoint x → x ∈ O) ∧
      ∃ V : (y : W.Carrier) → TangentSpace W.model y,
        ContMDiff W.model W.model.tangent ∞
          (fun y => (⟨y, V y⟩ : TangentBundle W.model W.Carrier)) ∧
        (∀ y ∈ O, mfderiv W.model 𝓘(ℝ, ℝ) ρ y (V y) = (1 : ℝ)) ∧
        ∀ y, W.model.IsBoundaryPoint y → 0 < (show EuclideanSpace ℝ (Fin 3) from V y) 0 := by
  cases W with
  | mk k M orientation =>
    cases k with
    | closed =>
      exfalso
      obtain ⟨(y : M), hy⟩ := hb
      have hh := ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 3) (M := M)
      have hy' : y ∈ (𝓡 3).boundary M := hy
      rw [hh] at hy'
      exact hy'
    | withBoundary =>
      have hB : IsCompact ((𝓡∂ 3).boundary M) :=
        ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).isCompact
      obtain ⟨r, O, hr, hrn, hr0, -, hBO, V, hV, -, hunit, hpos⟩ :=
        DifferentialGeometry.Manifold.Boundary.exists_global_boundary_definingFunction hB
      exact ⟨r, O, O.isOpen, hr, hrn, hr0, fun x hx => hBO hx, V, hV, hunit,
        fun y hy => hpos ⟨y, hy⟩⟩

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
  {X : Set W.Carrier}

theorem CuspEmbedding.exists_collar_subset (e : CuspEmbedding W g K δ X) {O : Set W.Carrier}
    (hO : IsOpen O) (hXO : X ⊆ O) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧ ∀ p : CuspHalfSpace, p.2.val 0 ≤ s₀ → e.toFun p ∈ O := by
  have hmem : ∀ q ∈ (univ : Set Topology.Torus) ×ˢ Icc (0 : ℝ) 1,
      ((q.1, halfSpaceOneLift q.2) : CuspHalfSpace) ∈ cuspDomain := by
    intro q hq
    change (halfSpaceOneLift q.2).1 0 < cuspDepth
    rw [halfSpaceOneLift_val_zero, max_eq_left hq.2.1]
    exact hq.2.2.trans_lt (by norm_num [cuspDepth])
  have hφc : ContinuousOn (fun q : Topology.Torus × ℝ => e.toFun (q.1, halfSpaceOneLift q.2))
      ((univ : Set Topology.Torus) ×ˢ Icc (0 : ℝ) 1) :=
    e.contMDiffOn.continuousOn.comp
      (contMDiffOn_cuspVertical.continuousOn.mono (prod_mono subset_rfl fun s hs => hs.1)) hmem
  have hlift0 : halfSpaceOneLift 0 = halfZero := by
    apply Subtype.ext
    ext i
    fin_cases i
    simp [halfSpaceOneLift_val_zero, halfZero, halfSpacePoint]
  have hX0 : ∀ x ∈ (univ : Set Topology.Torus),
      (fun q : Topology.Torus × ℝ => e.toFun (q.1, halfSpaceOneLift q.2)) (x, 0) ∈ X := by
    intro x _
    change e.toFun (x, halfSpaceOneLift 0) ∈ X
    rw [hlift0]
    exact (Set.ext_iff.mp e.boundary_image _).mp ⟨x, rfl⟩
  have hO' : O ∈ 𝓝ˢ[univ] X := by
    simpa using hO.mem_nhdsSet.mpr hXO
  obtain ⟨s₀, hs₀, hs₀1, hsub⟩ := IsCompact.exists_image_prod_Icc_subset
    (S := (univ : Set Topology.Torus)) isCompact_univ (a := (0 : ℝ)) (b := 1) (by norm_num)
    (T := X) (V := univ) (O := O)
    (f := fun q : Topology.Torus × ℝ => e.toFun (q.1, halfSpaceOneLift q.2))
    hφc (mapsTo_univ _ _) hX0 hO'
  refine ⟨s₀, hs₀, hs₀1, fun p hp => ?_⟩
  have hpEq : ((p.1, halfSpaceOneLift (p.2.val 0)) : CuspHalfSpace) = p :=
    Prod.ext rfl (halfSpaceOneLift_val_zero_self p.2)
  have hmemc : (p.1, p.2.val 0) ∈ (univ : Set Topology.Torus) ×ˢ Icc (0 : ℝ) s₀ :=
    ⟨mem_univ _, p.2.2, hp⟩
  have hthis := hsub (mem_image_of_mem _ hmemc)
  simpa only [hpEq] using hthis

theorem exists_sqrt_inner_le_of_contMDiff {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] (g : SmoothRiemannianMetric I M)
    {V : (y : M) → TangentSpace I y}
    (hV : ContMDiff I I.tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle I M))) :
    ∃ C : ℝ, ∀ y, Real.sqrt (g.inner y (V y) (V y)) ≤ C := by
  have happ : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun m : M => (⟨m, g.inner m (V m) (V m)⟩ : TotalSpace ℝ (Bundle.Trivial M ℝ))) :=
    ContMDiff.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ) (b := id) g.contMDiff hV hV
  have hc : Continuous fun m : M => g.inner m (V m) (V m) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hpx := happ x
    rw [Bundle.contMDiffAt_totalSpace] at hpx
    exact hpx.2.continuousAt
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Real.continuous_sqrt.comp hc).continuousOn
  exact ⟨C, fun y => (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
    (hC y (mem_univ y)))⟩

end DifferentialGeometry.Geometry.Collapse
