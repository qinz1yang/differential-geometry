module

public import DifferentialGeometry.Geometry.Metric.CylinderAxial
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold IsManifold
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology

namespace ModelWithCorners

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]

noncomputable def diffeomorphOfContinuousLinearEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E ≃L[ℝ] F) :
    Diffeomorph I (𝓘(ℝ, F)) H F ∞ := by
  refine
    { toEquiv := (I.toHomeomorph.trans L.toHomeomorph).toEquiv
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · exact L.contDiff.contMDiff.comp I.contMDiff
  · have hI : ContMDiff 𝓘(ℝ, E) I ∞ I.symm := by
      rw [← contMDiffOn_univ, ← I.range_eq_univ]
      exact I.contMDiffOn_symm
    exact hI.comp L.symm.contDiff.contMDiff

end ModelWithCorners

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
abbrev NormalC := (EuclideanSpace ℝ (Fin 2)) × ℝ
abbrev NormalCollarModel := (𝓡 2).prod 𝓘(ℝ)
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable (hdim : Module.finrank ℝ E = 3)

def coreAmbientLinearEquiv : E ≃L[ℝ] NormalC :=
  (LinearEquiv.ofFinrankEq (R := ℝ) E NormalC (by simpa using hdim)).toContinuousLinearEquiv

def coreBoundaryAmbientLinearEquiv : ((EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] E :=
  ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))).prodCongr
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ))).trans (coreAmbientLinearEquiv hdim).symm

def coreAmbientCoordinateDiffeomorph : H ≃ₘ⟮I, 𝓘(ℝ, NormalC)⟯ NormalC where
  toEquiv := (ModelWithCorners.diffeomorphOfContinuousLinearEquiv I
    (coreAmbientLinearEquiv hdim)).toEquiv
  contMDiff_toFun := (ModelWithCorners.diffeomorphOfContinuousLinearEquiv I
    (coreAmbientLinearEquiv hdim)).contMDiff_toFun
  contMDiff_invFun := (ModelWithCorners.diffeomorphOfContinuousLinearEquiv I
    (coreAmbientLinearEquiv hdim)).contMDiff_invFun

def coreAmbientNormalizingHomeomorph (a σ : ℝ) (hσ : σ ^ 2 = 1) : (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) ≃ₜ H :=
  (NormalCollarModel.toHomeomorph.trans
    (cylinderAxialDiffeomorph (I := 𝓡 2) (M := (EuclideanSpace ℝ (Fin 2))) a σ hσ).toHomeomorph).trans
      (coreAmbientCoordinateDiffeomorph I hdim).symm.toHomeomorph

theorem coreAmbientNormalizingHomeomorph_contMDiff (a σ : ℝ) (hσ : σ ^ 2 = 1) :
    ContMDiff NormalCollarModel I ∞ (coreAmbientNormalizingHomeomorph I hdim a σ hσ) := by
  have hA : ContDiff ℝ ∞ (fun z : NormalC => (z.1, a + σ * z.2)) := by fun_prop
  exact (coreAmbientCoordinateDiffeomorph I hdim).symm.contMDiff.comp
    (hA.contMDiff.comp NormalCollarModel.contMDiff)

theorem coreAmbientNormalizingHomeomorph_symm_contMDiff (a σ : ℝ) (hσ : σ ^ 2 = 1) :
    ContMDiff I NormalCollarModel ∞ (coreAmbientNormalizingHomeomorph I hdim a σ hσ).symm := by
  have hA : ContDiff ℝ ∞ (fun z : NormalC => (z.1, σ * (z.2 - a))) := by fun_prop
  have hIC : ContMDiff 𝓘(ℝ, NormalC) NormalCollarModel ∞ NormalCollarModel.symm := by
    rw [← contMDiffOn_univ, ← NormalCollarModel.range_eq_univ]
    exact NormalCollarModel.contMDiffOn_symm
  exact hIC.comp (hA.contMDiff.comp (coreAmbientCoordinateDiffeomorph I hdim).contMDiff)

theorem coreAmbientNormalizingHomeomorph_extend (a σ : ℝ) (hσ : σ ^ 2 = 1) (z : (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ)) :
    I (coreAmbientNormalizingHomeomorph I hdim a σ hσ z) =
      (coreAmbientLinearEquiv hdim).symm (z.1, a + σ * z.2) := by
  exact I.right_inv (by rw [I.range_eq_univ]; trivial)
end DifferentialGeometry.Topology.ThreeManifold.Surgery
