module

public import DifferentialGeometry.Geometry.Exponential.RadialFlat

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Function MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Exponential.Flat

open Connection Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem flat_expMapIntrinsic_isLocalIsometry_isCoveringMap [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (hR : ∀ x (X Y Z : TangentSpace I x), riemannOp (leviCivitaConnection (I := I) g) x X Y Z = 0)
    (p : M) :
    IsLocalDiffeomorph 𝓘(ℝ, E) I ∞
        (fun z : E => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (show TangentSpace I p from z)) ∧
      (∀ u v w : E,
        g.inner (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (show TangentSpace I p from u))
          (mfderiv 𝓘(ℝ, E) I
            (fun z : E => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (show TangentSpace I p from z)) u v)
          (mfderiv 𝓘(ℝ, E) I
            (fun z : E => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (show TangentSpace I p from z)) u w) =
          inner ℝ (show TangentSpace I p from v) (show TangentSpace I p from w)) ∧
      IsCoveringMap
        (fun z : E => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (show TangentSpace I p from z)) ∧
      Surjective
        (fun z : E => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (show TangentSpace I p from z)) := by
  refine ⟨expMapIntrinsic_isLocalDiffeomorph_of_riemannOp_eq_zero (I := I) g hEnorm hR p,
    fun u v w => (expMapIntrinsic_mfderiv_inner_of_riemannOp_eq_zero (I := I) g hEnorm hR p
      u v w).symm,
    expMapIntrinsic_isCoveringMap_of_riemannOp_eq_zero (I := I) g hEnorm hR p, fun q => ?_⟩
  obtain ⟨v, hv, -⟩ := hopf_rinow_expMapIntrinsic_surjective_minimizing (I := I) g hEnorm p q
  exact ⟨v, hv⟩

section Connected

variable [ConnectedSpace M]

theorem exists_flat_cover_metric {n : ℕ} (hn : Module.finrank ℝ E = n)
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (hR : ∀ x (X Y Z : TangentSpace I x), riemannOp (leviCivitaConnection (I := I) g) x X Y Z = 0) :
    ∃ p : EuclideanSpace ℝ (Fin n) → M,
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ p ∧ IsCoveringMap p ∧
      Function.Surjective p ∧
      ∀ (x v w : EuclideanSpace ℝ (Fin n)), g.inner (p x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I p x v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I p x w) = inner ℝ v w := by
  classical
  obtain ⟨a⟩ := (inferInstance : Nonempty M)
  let F : E → M := fun x => Intrinsic.Geodesic.expMapIntrinsic g hEnorm a (show TangentSpace I a from x)
  obtain ⟨hF, hmetricF, hcovF, hsurjF⟩ :=
    flat_expMapIntrinsic_isLocalIsometry_isCoveringMap g hEnorm hR a
  let o := ((stdOrthonormalBasis ℝ (TangentSpace I a)).reindex (finCongr hn)).repr
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (show (E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) → E ≃L[ℝ] EuclideanSpace ℝ (Fin n)
      from LinearEquiv.toContinuousLinearEquiv) o.toLinearEquiv
  let p : EuclideanSpace ℝ (Fin n) → M := F ∘ e.symm
  have hl : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ p := by
    intro x
    exact (e.symm.toDiffeomorph.isLocalDiffeomorph x).comp I M (hF (e.symm x))
  have hmetric : ∀ (x v w : EuclideanSpace ℝ (Fin n)), g.inner (p x)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I p x v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I p x w) = inner ℝ v w := by
    intro x v w
    have hD (z : EuclideanSpace ℝ (Fin n)) :
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I p x z =
        mfderiv 𝓘(ℝ, E) I F (e.symm x) (e.symm z) := by
      have hc := mfderiv_comp x ((hF.contMDiff (e.symm x)).mdifferentiableAt (by simp))
        ((e.symm.toDiffeomorph.contMDiff x).mdifferentiableAt (by simp))
      rw [e.symm.mfderiv_eq] at hc
      exact congrArg (fun D => D z) hc
    change g.inner (F (e.symm x)) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I p x v)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I p x w) = inner ℝ v w
    rw [hD v, hD w, hmetricF]
    exact o.symm.inner_map_map v w
  exact ⟨p, hl, hcovF.comp_homeomorph e.symm.toHomeomorph,
    hsurjF.comp e.symm.surjective, hmetric⟩

end Connected

theorem enorm_mfderiv_expMapIntrinsic_of_flat
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (hR : ∀ x (X Y Z : TangentSpace I x), riemannOp (leviCivitaConnection (I := I) g) x X Y Z = 0)
    (p : M) (u w : E) :
    ‖(mfderiv 𝓘(ℝ, E) I
        (fun z : E => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (show TangentSpace I p from z)) u w :
          TangentSpace I (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (show TangentSpace I p from u)))‖ₑ =
      ‖(show TangentSpace I p from w)‖ₑ := by
  rw [hEnorm, ← expMapIntrinsic_mfderiv_inner_of_riemannOp_eq_zero (I := I) g hEnorm hR p u w w,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), ofReal_norm]

theorem edist_expMapIntrinsic_le_of_flat
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (hR : ∀ x (X Y Z : TangentSpace I x), riemannOp (leviCivitaConnection (I := I) g) x X Y Z = 0)
    (p : M) (u v : TangentSpace I p) :
    edist (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p u) (Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p v) ≤
      ‖u - v‖ₑ := by
  let F : E → M := fun z => Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p (show TangentSpace I p from z)
  have hF : ContMDiff 𝓘(ℝ, E) I ∞ F :=
    (expMapIntrinsic_isLocalDiffeomorph_of_riemannOp_eq_zero (I := I) g hEnorm hR p).contMDiff
  let ℓ : ℝ → E := fun t => (u : E) + t • ((v : E) - u)
  have hℓ : ContDiff ℝ ∞ ℓ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hℓd : ∀ t, HasDerivAt ℓ ((v : E) - u) t := by
    intro t
    have h := ((hasDerivAt_id' t).smul_const ((v : E) - u)).const_add (u : E)
    rwa [one_smul] at h
  let c : ℝ → M := F ∘ ℓ
  have hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c := hF.comp hℓ.contMDiff
  have hderiv : ∀ t, mfderiv 𝓘(ℝ, ℝ) I c t 1 = mfderiv 𝓘(ℝ, E) I F (ℓ t) ((v : E) - u) := by
    intro t
    have hcomp := mfderiv_comp (I' := 𝓘(ℝ, E)) t ((hF (ℓ t)).mdifferentiableAt (by simp))
      (hℓ.contMDiff.mdifferentiableAt (n := ∞) (by simp) (x := t))
    rw [hcomp]
    change mfderiv 𝓘(ℝ, E) I F (ℓ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ℓ t 1) = _
    rw [mfderiv_eq_fderiv, (hℓd t).hasFDerivAt.fderiv]
    exact congrArg (mfderiv 𝓘(ℝ, E) I F (ℓ t)) (one_smul ℝ ((v : E) - u))
  have hlen : Manifold.pathELength I c 0 1 = ‖v - u‖ₑ := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    have hconst : ∀ t, ‖mfderiv 𝓘(ℝ, ℝ) I c t 1‖ₑ = ‖v - u‖ₑ := by
      intro t
      rw [hderiv t]
      exact enorm_mfderiv_expMapIntrinsic_of_flat (I := I) g hEnorm hR p (ℓ t) ((v : E) - u)
    simp only [hconst, lintegral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
  have hc0 : c 0 = Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p u := by
    change F ((u : E) + (0 : ℝ) • ((v : E) - u)) = _
    rw [zero_smul, add_zero]
  have hc1 : c 1 = Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p v := by
    change F ((u : E) + (1 : ℝ) • ((v : E) - u)) = _
    rw [one_smul, add_sub_cancel]
  rw [IsRiemannianManifold.out (I := I), eNorm_sub_rev, ← hlen]
  exact Manifold.riemannianEDist_le_pathELength ((hc.of_le (by simp)).contMDiffOn) hc0 hc1
    zero_le_one

end DifferentialGeometry.Geometry.Exponential.Flat
