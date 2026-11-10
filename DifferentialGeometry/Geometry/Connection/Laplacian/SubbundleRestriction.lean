module

public import DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundle
public import DifferentialGeometry.Geometry.Connection.Hessian.Restriction

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle CovariantDerivative
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

namespace DifferentialGeometry.Geometry.Connection

theorem rawBundleConnLap_restrict_subtypeVal
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) [hcov : ContMDiffCovariantDerivative cov ∞]
    (S : ContMDiffVectorSubbundle (I := I) (F := F) (V := V) (n := ∞))
    (hS : IsCovariantlyInvariantSubmoduleFamily cov S.fiber) :
    letI := S.totalSpaceTopology
    letI := S.fiberBundle
    ∀ (σ : Cₛ^∞⟮I; Fin S.rank → ℝ, fun x => S.fiber x⟯) (x : M),
      (rawBundleConnLap g (cov.restrict S hS) σ x : V x) =
        rawBundleConnLap g cov (fun y => (σ y : V y)) x := by
  let _ := S.totalSpaceTopology
  let _ := S.fiberBundle
  let _ := S.vectorPrebundle.toVectorBundle
  let _ := S.contMDiffVectorBundle
  intro σ x
  let τ : Cₛ^∞⟮I; F, V⟯ :=
    ⟨fun y => (σ y : V y), (S.contMDiff_section_iff σ).mp σ.contMDiff⟩
  have hD : ContMDiffCovariantDerivative (cov.restrict S hS) ∞ :=
    cov.contMDiff_restrict S hS hcov
  have hDσ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] (Fin S.rank → ℝ))) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] (Fin S.rank → ℝ)) y (cov.restrict S hS σ y)) :=
    contMDiffOn_univ.mp (hD.contMDiff.contMDiff (by simpa using σ.contMDiff.contMDiffOn))
  have hDτ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] F) y (cov τ y)) :=
    contMDiffOn_univ.mp (hcov.contMDiff.contMDiff (by simpa using τ.contMDiff.contMDiffOn))
  have hleft := congrArg (fun z : S.fiber x => (z : V x))
    (rawBundleConnLap_eq_sum_hessian_of_mdifferentiableAt (I := I) g (cov.restrict S hS)
      (s := fun y => σ y) (x := x) (hDσ.mdifferentiableAt (by simp)))
  have hleft' : (rawBundleConnLap g (cov.restrict S hS) σ x : V x) =
      ∑ i : Fin (Module.finrank ℝ E),
        (((cov.restrict S hS).hessian (leviCivitaConnection (I := I) g) σ x
          (smoothOrthoFrame (I := I) g x i x))
          (smoothOrthoFrame (I := I) g x i x) : V x) := by
    simpa only [Submodule.coe_sum, Submodule.coe_sub] using hleft
  calc
    (rawBundleConnLap g (cov.restrict S hS) σ x : V x) =
        ∑ i : Fin (Module.finrank ℝ E),
          (((cov.restrict S hS).hessian (leviCivitaConnection (I := I) g) σ x
            (smoothOrthoFrame (I := I) g x i x))
            (smoothOrthoFrame (I := I) g x i x) : V x) := hleft'
    _ = ∑ i : Fin (Module.finrank ℝ E),
          cov.hessian (leviCivitaConnection (I := I) g) (fun y => (σ y : V y)) x
            (smoothOrthoFrame (I := I) g x i x)
            (smoothOrthoFrame (I := I) g x i x) := by
      apply Finset.sum_congr rfl
      intro i _
      let _ : NeZero (Module.finrank ℝ E) :=
        ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
      exact CovariantDerivative.restrict_hessian_subtypeVal cov S hS
        (leviCivitaConnection (I := I) g) σ x
        (smoothOrthoFrame (I := I) g x i x)
        (smoothOrthoFrame (I := I) g x i x)
    _ = rawBundleConnLap g cov (fun y => (σ y : V y)) x := by
      exact (rawBundleConnLap_eq_sum_hessian_of_mdifferentiableAt (I := I) g cov
        (s := fun y => (σ y : V y)) (x := x)
        (hDτ.mdifferentiableAt (by simp))).symm


end DifferentialGeometry.Geometry.Connection
