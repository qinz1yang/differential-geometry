module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

set_option autoImplicit false

open Set Function Manifold
open scoped ContDiff Manifold

noncomputable section

namespace DifferentialGeometry.Geometry

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem surjective_fderiv_of_surjective_mfderiv_comp {EM HM M : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
    (F : ι → M → ℝ) (Psi : ι → E2 → ℝ) (phi : E2 × Circle → M)
    (hphi : IsSmoothEmbedding ((𝓡 2).prod (𝓡 1)) I ∞ phi)
    (hdim : Module.finrank ℝ EM = 3) (x0 : E2) (z0 : Circle)
    (hPsi : ∀ i, DifferentiableAt ℝ (Psi i) x0)
    (hFPsi : ∀ i x z, F i (phi (x, z)) = Psi i x)
    (hsurj : Surjective fun v : TangentSpace I (phi (x0, z0)) =>
      fun i => mvfderiv I (F i) (phi (x0, z0)) v) :
    Surjective fun v : E2 => fun i => fderiv ℝ (Psi i) x0 v := by
  classical
  have hF : ∀ i, MDiffAt (F i) (phi (x0, z0)) := by
    intro i
    by_contra hnd
    obtain ⟨v, hv⟩ := hsurj (Pi.single i 1)
    have h0 : mvfderiv I (F i) (phi (x0, z0)) v = 0 := by
      simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hnd]
    have h1 := congrFun hv i
    rw [Pi.single_eq_same] at h1
    exact zero_ne_one (h0.symm.trans h1)
  have hinj := hphi.isImmersion.mfderiv_injective (by simp) (x0, z0)
  have hphim : MDiffAt phi (x0, z0) := hphi.contMDiff.mdifferentiableAt (by simp)
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ EM := by
    simp [Module.finrank_prod, hdim]
  have hsA : Surjective (mfderiv ((𝓡 2).prod (𝓡 1)) I phi (x0, z0)) := by
    have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv ((𝓡 2).prod (𝓡 1)) I phi (x0, z0) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EM).toLinearMap) hfr).mp hinj
    exact h
  have hchain : ∀ i (u : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
      mvfderiv I (F i) (phi (x0, z0)) (mfderiv ((𝓡 2).prod (𝓡 1)) I phi (x0, z0) u) =
        fderiv ℝ (Psi i) x0 u.1 := by
    intro i u
    have hcomp := mfderiv_comp (I := (𝓡 2).prod (𝓡 1)) (I' := I) (I'' := 𝓘(ℝ, ℝ)) (x0, z0)
      (hF i) hphim
    have heq : (F i ∘ phi) = fun q => Psi i q.1 := funext fun q => hFPsi i q.1 q.2
    have hPsim : MDiffAt (Psi i) x0 := (hPsi i).mdifferentiableAt
    have hcomp2 := mfderiv_comp (I := (𝓡 2).prod (𝓡 1)) (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℝ)) (x0, z0)
      (g := Psi i) (f := Prod.fst) hPsim mdifferentiableAt_fst
    have h3 : mfderiv ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℝ) (F i ∘ phi) (x0, z0) u =
        fderiv ℝ (Psi i) x0 u.1 := by
      rw [heq]
      change mfderiv ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℝ) (Psi i ∘ Prod.fst) (x0, z0) u = _
      rw [hcomp2]
      simp [mfderiv_fst, mfderiv_eq_fderiv]
      rfl
    rw [hcomp] at h3
    exact h3
  intro b
  obtain ⟨v, hv⟩ := hsurj b
  obtain ⟨u, rfl⟩ := hsA v
  refine ⟨u.1, ?_⟩
  funext i
  exact (hchain i u).symm.trans (congrFun hv i)

end DifferentialGeometry.Geometry
