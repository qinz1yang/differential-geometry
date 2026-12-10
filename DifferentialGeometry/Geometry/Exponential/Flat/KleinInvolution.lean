module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Topology.Manifold.AddCirclePeriodicCover
public import DifferentialGeometry.Analysis.InnerProductSpace.GlideLattice
public import DifferentialGeometry.Geometry.Exponential.Flat.FlatTorusSmooth
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Lift

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function Module
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Exponential.Flat

section Flat

local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
  [T2Space S] [CompactSpace S] [ConnectedSpace S]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_isometric_periodic_cover_of_flat (o : SmoothOrientation (𝓡 2) S)
    (g : SmoothRiemannianMetric (𝓡 2) S)
    (hflat : ∀ x (v w z u : TangentSpace (𝓡 2) x), metricRm04StandardAt g x v w z u = 0) :
    ∃ (c : E2 → S) (Λ : Submodule ℤ E2) (_ : DiscreteTopology Λ), IsZLattice ℝ Λ ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ c ∧ IsCoveringMap c ∧ Surjective c ∧
      (∀ y v w : E2, g.inner (c y) (mfderiv (𝓡 2) (𝓡 2) c y v) (mfderiv (𝓡 2) (𝓡 2) c y w) =
        ⟪v, w⟫_ℝ) ∧
      ∀ y z, c y = c z ↔ z - y ∈ Λ := by
  let _ : IsManifold (𝓡 2) 1 S :=
    IsManifold.of_le (I := 𝓡 2) (M := S) (n := (∞ : WithTop ℕ∞)) (by decide)
  let _ : TopologicalSpace.MetrizableSpace S := Manifold.metrizableSpace (𝓡 2) S
  let _ : T3Space S := inferInstance
  let _ : RiemannianBundle (fun x : S => TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E2 (fun x : S => TangentSpace (𝓡 2) x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace S := EMetricSpace.ofRiemannianMetric (𝓡 2) S
  let _ : CompleteSpace S := (RiemannianMetricComplete.of_compact g).complete
  have hEg : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := 𝓡 2) (M := S) g := fun z v =>
    DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓡 2) g z v
  have hR := Exponential.Flat.riemannOp_eq_zero_of_flat g hflat
  obtain ⟨O, -⟩ := exists_manifoldOrientation_eq_of_smoothOrientation (𝓡 2) o
  let O2 : ManifoldOrientation (𝓡 2) S 2 :=
    Eq.rec (motive := fun m _ => ManifoldOrientation (𝓡 2) S m) O finrank_euclideanSpace_fin
  obtain ⟨p⟩ : Nonempty S := inferInstance
  let F : E2 → S := fun z =>
    Intrinsic.Geodesic.expMapIntrinsic (I := 𝓡 2) g hEg p (show TangentSpace (𝓡 2) p from z)
  obtain ⟨hloc, hisoF, hcovF, hsurjF⟩ :=
    Exponential.Flat.flat_expMapIntrinsic_isLocalIsometry_isCoveringMap (I := 𝓡 2) g hEg hR p
  obtain ⟨ΛF, hdiscF, hfibF⟩ :=
    Exponential.Flat.flat_exists_translationLattice (I := 𝓡 2) (by simp) O2 g hEg hR p
  have hfr : finrank ℝ (TangentSpace (𝓡 2) p) = 2 := finrank_euclideanSpace_fin
  let eI : TangentSpace (𝓡 2) p ≃ₗᵢ[ℝ] E2 :=
    ((stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p)).reindex (finCongr hfr)).repr
  let eL : E2 ≃ₗ[ℝ] E2 := eI.toLinearEquiv
  let eE : E2 ≃L[ℝ] E2 := eL.toContinuousLinearEquiv
  let c : E2 → S := fun y => F (eE.symm y)
  have hcloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ c := fun y =>
    IsLocalDiffeomorphAt.comp (P := S) (𝓡 2) (eE.symm.toDiffeomorph.isLocalDiffeomorph y)
      (hloc _)
  have hccov : IsCoveringMap c := hcovF.comp_homeomorph eE.symm.toHomeomorph
  have hcsurj : Surjective c := hsurjF.comp eE.symm.surjective
  let Λ : Submodule ℤ E2 :=
    (ΛF.comap (eE.symm : E2 →L[ℝ] E2).toLinearMap.toAddMonoidHom).toIntSubmodule
  have hmem : ∀ x, x ∈ Λ ↔ eE.symm x ∈ ΛF := fun x => Iff.rfl
  have hfib : ∀ y z, c y = c z ↔ z - y ∈ Λ := fun y z => by
    rw [hmem, map_sub]
    exact hfibF _ _
  let f : Λ → ΛF := fun x => ⟨eE.symm x, x.property⟩
  have hdisc : DiscreteTopology Λ := DiscreteTopology.of_continuous_injective (f := f)
    ((eE.symm.continuous.comp continuous_subtype_val).subtype_mk _)
    (fun x x' h => Subtype.ext (eE.symm.injective (congrArg Subtype.val h)))
  have hopen : ∀ n : ℕ, IsOpen (c '' Metric.ball (0 : E2) n) := fun n =>
    hcloc.isLocalHomeomorph.isOpenMap _ Metric.isOpen_ball
  have hcover : (univ : Set S) ⊆ ⋃ n : ℕ, c '' Metric.ball (0 : E2) n := by
    intro q _
    obtain ⟨y, rfl⟩ := hcsurj q
    obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
    exact mem_iUnion.mpr ⟨n, y, mem_ball_zero_iff.mpr hn, rfl⟩
  have hmono : Monotone fun n : ℕ => c '' Metric.ball (0 : E2) n := fun a b hab =>
    image_mono (_root_.Metric.ball_subset_ball (by exact_mod_cast hab))
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover _ hopen hcover hmono.directed_le
  have hcocpt : ∀ y : E2, ∃ l ∈ Λ, ‖y - l‖ ≤ n := by
    intro y
    obtain ⟨z, hz, hcz⟩ := hn (mem_univ (c y))
    refine ⟨y - z, (hfib z y).mp hcz, ?_⟩
    rw [sub_sub_cancel]
    exact (mem_ball_zero_iff.mp hz).le
  have hZ : IsZLattice ℝ Λ := isZLattice_of_cocompact Λ hcocpt
  refine ⟨c, Λ, hdisc, hZ, hcloc, hccov, hcsurj, fun y v w => ?_, hfib⟩
  have hlin : ∀ u : E2, mfderiv (𝓡 2) (𝓡 2) (fun x : E2 => eE.symm x) y u = eE.symm u := by
    intro u
    rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rfl
  have hd : ∀ u : E2, mfderiv (𝓡 2) (𝓡 2) c y u =
      mfderiv (𝓡 2) (𝓡 2) F (eE.symm y) (eE.symm u) := by
    intro u
    have h := mfderiv_comp_apply (x := y) (g := F) (f := fun x : E2 => eE.symm x)
      ((hloc.contMDiff (eE.symm y)).mdifferentiableAt (by simp))
      (eE.symm.toDiffeomorph.contMDiff.mdifferentiableAt (by simp)) u
    rw [hlin] at h
    exact h
  rw [hd, hd, hisoF]
  change inner ℝ (eI.symm v) (eI.symm w) = _
  rw [← eI.inner_map_map, eI.apply_symm_apply, eI.apply_symm_apply]

omit [T2Space S] [CompactSpace S] [ConnectedSpace S] in
private theorem fderiv_norm_eq_of_isometric_lift
    (g : SmoothRiemannianMetric (𝓡 2) S) {c : E2 → S}
    (hcloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ c)
    (hciso : ∀ y v w : E2,
      g.inner (c y) (mfderiv (𝓡 2) (𝓡 2) c y v) (mfderiv (𝓡 2) (𝓡 2) c y w) = ⟪v, w⟫_ℝ)
    {τ : S → S} (hτ : ContMDiff (𝓡 2) (𝓡 2) ∞ τ)
    (hτiso : ∀ x (v w : TangentSpace (𝓡 2) x),
      g.inner (τ x) (mfderiv (𝓡 2) (𝓡 2) τ x v) (mfderiv (𝓡 2) (𝓡 2) τ x w) = g.inner x v w)
    {σ : E2 → E2} (hσs : ContMDiff (𝓡 2) 𝓘(ℝ, E2) ∞ σ)
    (hσ : ∀ y, c (σ y) = τ (c y)) : ∀ y v, ‖fderiv ℝ σ y v‖ = ‖v‖ := by
  have hchain : ∀ y v, mfderiv (𝓡 2) (𝓡 2) c (σ y) (fderiv ℝ σ y v) =
      mfderiv (𝓡 2) (𝓡 2) τ (c y) (mfderiv (𝓡 2) (𝓡 2) c y v) := by
    intro y v
    have h1 := mfderiv_comp_apply (x := y) ((hcloc.contMDiff (σ y)).mdifferentiableAt (by simp))
      ((hσs y).mdifferentiableAt (by simp)) v
    have h2 := mfderiv_comp_apply (x := y) ((hτ (c y)).mdifferentiableAt (by simp))
      ((hcloc.contMDiff y).mdifferentiableAt (by simp)) v
    have hcomp : c ∘ σ = τ ∘ c := funext hσ
    rw [hcomp] at h1
    have h3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) σ y = fderiv ℝ σ y := by rw [mfderiv_eq_fderiv]; rfl
    rw [← h3]
    exact h1.symm.trans h2
  have key : ∀ (q q' : S) (a b a' b' : E2), q = q' → a = a' → b = b' →
      g.inner q a b = g.inner q' a' b' := by
    rintro q q' a b a' b' rfl rfl rfl
    rfl
  intro y v
  have hin : ⟪fderiv ℝ σ y v, fderiv ℝ σ y v⟫_ℝ = ⟪v, v⟫_ℝ := by
    rw [← hciso (σ y) (fderiv ℝ σ y v) (fderiv ℝ σ y v), ← hciso y v v,
      ← hτiso (c y) (mfderiv (𝓡 2) (𝓡 2) c y v) (mfderiv (𝓡 2) (𝓡 2) c y v)]
    exact key _ _ _ _ _ _ (hσ y) (hchain y v) (hchain y v)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hin
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hin

private theorem klein_glide_difference
    (A : E2 ≃ₗᵢ[ℝ] E2) (b u v q : E2) (j : ℤ)
    (hAu : A u = u) (hAv : A v = -v)
    (hq : A q + b - q = ((j : ℝ) + 1 / 2) • u) (s t : ℝ) :
    (A (q + s • u + t • v) + b) - (q + (s + 1 / 2) • u + (-t) • v) =
      j • u + (0 : ℤ) • v := by
  have hAq : A q = ((j : ℝ) + 1 / 2) • u + q - b := by rw [← hq]; abel
  rw [map_add, map_add, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul, hAu, hAv, hAq,
    ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  module

theorem exists_klein_diffeomorph_of_flat_involution (o : SmoothOrientation (𝓡 2) S)
    (g : SmoothRiemannianMetric (𝓡 2) S)
    (hflat : ∀ x (v w z u : TangentSpace (𝓡 2) x), metricRm04StandardAt g x v w z u = 0)
    (τ : S → S) (hτ : ContMDiff (𝓡 2) (𝓡 2) ∞ τ) (hτinv : ∀ x, τ (τ x) = x)
    (hτfree : ∀ x, τ x ≠ x)
    (hτiso : ∀ x (v w : TangentSpace (𝓡 2) x),
      g.inner (τ x) (mfderiv (𝓡 2) (𝓡 2) τ x v) (mfderiv (𝓡 2) (𝓡 2) τ x w) = g.inner x v w)
    (hτbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) (𝓡 2) τ x))
    (hτrev : ∀ x, (pullbackSmoothOrientation (𝓡 2) (𝓡 2) τ hτ hτbij o).val x = -o.val x) :
    ∃ Φ : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃ₘ⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), 𝓡 2⟯ S,
      ∀ x y : AddCircle (1 : ℝ),
        Φ (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), -y) = τ (Φ (x, y)) := by
  obtain ⟨c, Λ, hdisc, hZ, hcloc, hccov, hcsurj, hciso, hfib⟩ :=
    exists_isometric_periodic_cover_of_flat o g hflat
  obtain ⟨e₀, he₀⟩ := hcsurj (τ (c 0))
  obtain ⟨σc, ⟨-, hσc⟩, -⟩ := hccov.existsUnique_continuousMap_lifts
    ⟨τ ∘ c, hτ.continuous.comp hcloc.contMDiff.continuous⟩ 0 e₀ he₀
  let σ : E2 → E2 := σc
  have hσ : ∀ y, c (σ y) = τ (c y) := fun y => congrFun hσc y
  have hσs : ContMDiff (𝓡 2) 𝓘(ℝ, E2) ∞ σ := by
    apply contMDiff_of_continuous_of_comp_isLocalDiffeomorph hcloc σc.continuous
    have h : c ∘ σ = τ ∘ c := funext hσ
    rw [h]
    exact hτ.comp hcloc.contMDiff
  have hσσ : ∀ y, σ (σ y) - y ∈ Λ := fun y =>
    (hfib y (σ (σ y))).mp (by rw [hσ, hσ, hτinv])
  let kσ : E2 → Λ := fun y => ⟨σ (σ y) - y, hσσ y⟩
  have hkσ : Continuous kσ :=
    ((σc.continuous.comp σc.continuous).sub continuous_id).subtype_mk _
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : E2, l₀ = σ (σ 0) := ⟨_, rfl⟩
  have hσσ' : ∀ y, σ (σ y) = y + l₀ := fun y => by
    have h := congrArg Subtype.val (hkσ.isConst_of_preconnectedSpace y 0)
    change σ (σ y) - y = σ (σ 0) - 0 at h
    rw [sub_zero, ← hl₀] at h
    rw [← h]
    abel
  have hl₀Λ : l₀ ∈ Λ := by
    have h := hσσ 0
    rwa [sub_zero, ← hl₀] at h
  have hσinj : Injective σ := fun a a' h => by
    have h' := congrArg σ h
    rw [hσσ', hσσ'] at h'
    exact add_right_cancel h'
  let ψ : E2 → E2 := fun y => σ (y - l₀)
  have hσψ : ∀ y, σ (ψ y) = y := fun y => by
    change σ (σ (y - l₀)) = y
    rw [hσσ', sub_add_cancel]
  have hψσ : ∀ y, ψ (σ y) = y := fun y => hσinj (hσψ (σ y))
  let σE : E2 ≃ E2 := ⟨σ, ψ, hψσ, hσψ⟩
  have hσd : Differentiable ℝ σ :=
    (contMDiff_iff_contDiff.mp hσs).differentiable (by simp)
  have hψd : Differentiable ℝ ψ := fun y =>
    (hσd (y - l₀)).comp y (differentiableAt_id.sub_const l₀)
  have hσn : ∀ y v, ‖fderiv ℝ σ y v‖ = ‖v‖ :=
    fderiv_norm_eq_of_isometric_lift g hcloc hciso hτ hτiso hσs hσ
  have hψn : ∀ y v, ‖fderiv ℝ ψ y v‖ = ‖v‖ := by
    intro y v
    have h : fderiv ℝ ψ y = fderiv ℝ σ (y - l₀) := fderiv_comp_sub (f := σ) l₀
    rw [h, hσn]
  obtain ⟨Aff, hAff⟩ := exists_affineIsometryEquiv_of_fderiv_norm_le σE hσd
    (fun y v => (hσn y v).le) hψd (fun y v => (hψn y v).le)
  let A := Aff.linearIsometryEquiv
  have hσaff : ∀ z, σ z = A z + σ 0 := by
    intro z
    have h1 : Aff z = A z + Aff 0 := by simpa using Aff.map_vadd (0 : E2) z
    have hz : Aff z = σ z := congrFun hAff z
    have h0 : Aff 0 = σ 0 := congrFun hAff 0
    rw [← hz, ← h0, h1]
  have hAΛ : ∀ l ∈ Λ, A l ∈ Λ := by
    intro l hl
    have hc0 : c 0 = c l := (hfib 0 l).mpr (by rwa [sub_zero])
    have h := (hfib (σ 0) (σ l)).mp (by rw [hσ, hσ, hc0])
    rwa [hσaff l, add_sub_cancel_right] at h
  have hb : A (σ 0) + σ 0 = l₀ := by
    have h := hσσ' 0
    rw [hσaff (σ 0), zero_add] at h
    exact h
  have hA2 : ∀ z, A (A z) = z := by
    intro z
    have h := hσσ' z
    rw [hσaff (σ z), hσaff z, map_add, add_assoc, hb] at h
    exact add_right_cancel h
  have hfree : ∀ z, A z + σ 0 - z ∉ Λ := by
    intro z hz
    rw [← hσaff z] at hz
    apply hτfree (c z)
    rw [← hσ]
    exact ((hfib z (σ z)).mpr hz).symm
  have hcbij : ∀ w, Bijective (mfderiv (𝓡 2) (𝓡 2) c w) := fun w => by
    obtain ⟨L, hL⟩ := (hcloc w).isInvertible_mfderiv (by simp)
    rw [← hL]
    exact L.bijective
  have hdetσ := det_fderiv_neg_of_comp_eq_of_reverses hcloc.contMDiff hcbij o hτ hτbij hτrev
    (hσs.mdifferentiable (by simp)) hσ 0
  have hfdA : fderiv ℝ σ 0 = (A : E2 →L[ℝ] E2) := by
    have hfun : σ = fun z => A z + σ 0 := funext hσaff
    rw [hfun]
    exact ((A : E2 →L[ℝ] E2).hasFDerivAt.add_const (σ 0)).fderiv
  have hdet : LinearMap.det (A.toLinearEquiv : E2 →ₗ[ℝ] E2) < 0 := by
    rw [hfdA] at hdetσ
    exact hdetσ
  obtain ⟨u, v, q, j, hli, -, hmem, hAu, hAv, hq⟩ :=
    Analysis.exists_glide_lattice_normal_form finrank_euclideanSpace_fin Λ A (σ 0) hAΛ hA2 hdet
      (by rw [hb]; exact hl₀Λ) hfree
  have hfib' : ∀ y z, c y = c z ↔ ∃ m n : ℤ, z - y = m • u + n • v := fun y z => by
    rw [hfib, hmem]
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_addCircle_prod_apply_of_periodic_cover
    finrank_euclideanSpace_fin hcloc hcsurj hli hfib' q
  refine ⟨Φ, fun x y => ?_⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  change Φ (((s : ℝ) : AddCircle (1 : ℝ)) + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)),
    -((t : ℝ) : AddCircle (1 : ℝ))) = τ (Φ (((s : ℝ) : AddCircle (1 : ℝ)),
      ((t : ℝ) : AddCircle (1 : ℝ))))
  rw [← AddCircle.coe_add, ← AddCircle.coe_neg, hΦ, hΦ, ← hσ, hσaff]
  apply (hfib' _ _).mpr
  refine ⟨j, 0, ?_⟩
  exact klein_glide_difference A (σ 0) u v q j hAu hAv hq s t

end Flat

end DifferentialGeometry.Geometry.Exponential.Flat
