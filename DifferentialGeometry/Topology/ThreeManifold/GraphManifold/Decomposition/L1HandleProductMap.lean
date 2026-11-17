module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import DifferentialGeometry.Geometry.Euclidean.PlaneRotation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NecksProfilesApplications
public import DifferentialGeometry.Analysis.Calculus.RadialProfileCylinder
public import DifferentialGeometry.Analysis.Calculus.RadialProfileDeriv
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance diskCharts_ASML1b3M : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmooth_ASML1b3M : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

def handleProfileMix (P₀ P₁ : ℝ → ℝ) (b s : ℝ) : ℝ := (1 - b) * P₀ s + b * P₁ s

section Mix

variable {P₀ P₁ : ℝ → ℝ}

theorem contDiff_handleProfileMix (hP₀ : ContDiff ℝ ∞ P₀) (hP₁ : ContDiff ℝ ∞ P₁) (b : ℝ) :
    ContDiff ℝ ∞ (handleProfileMix P₀ P₁ b) :=
  (contDiff_const.mul hP₀).add (contDiff_const.mul hP₁)

theorem handleProfileMix_one (hP₀1 : P₀ 1 = 1) (hP₁1 : P₁ 1 = 1) (b : ℝ) :
    handleProfileMix P₀ P₁ b 1 = 1 := by
  simp only [handleProfileMix, hP₀1, hP₁1]
  ring

theorem handleProfileMix_pos {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hP₀pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₀ s) (hP₁pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₁ s) :
    ∀ s, 0 ≤ s → s ≤ 1 → 0 < handleProfileMix P₀ P₁ b s := fun s hs hs' =>
  DifferentialGeometry.Topology.ThreeManifold.Seifert.convex_comb_pos hb0 hb1 (hP₀pos s hs hs') (hP₁pos s hs hs')

theorem handleProfileMix_mono (hP₀ : ContDiff ℝ ∞ P₀) (hP₁ : ContDiff ℝ ∞ P₁) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hP₀mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₀ (r ^ 2)) r)
    (hP₁mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₁ (r ^ 2)) r) :
    ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * handleProfileMix P₀ P₁ b (r ^ 2)) r := by
  intro r hr hr'
  have e : (fun r : ℝ => r * handleProfileMix P₀ P₁ b (r ^ 2)) =
      fun r => (1 - b) * (r * P₀ (r ^ 2)) + b * (r * P₁ (r ^ 2)) := by
    funext r
    simp only [handleProfileMix]
    ring
  have hd0 : HasDerivAt (fun r : ℝ => r * P₀ (r ^ 2)) (deriv (fun r : ℝ => r * P₀ (r ^ 2)) r) r :=
    (DifferentialGeometry.Analysis.hasDerivAt_mul_comp_sq hP₀ r).differentiableAt.hasDerivAt
  have hd1 : HasDerivAt (fun r : ℝ => r * P₁ (r ^ 2)) (deriv (fun r : ℝ => r * P₁ (r ^ 2)) r) r :=
    (DifferentialGeometry.Analysis.hasDerivAt_mul_comp_sq hP₁ r).differentiableAt.hasDerivAt
  have hsum : HasDerivAt (fun r : ℝ => (1 - b) * (r * P₀ (r ^ 2)) + b * (r * P₁ (r ^ 2)))
      ((1 - b) * deriv (fun r : ℝ => r * P₀ (r ^ 2)) r +
        b * deriv (fun r : ℝ => r * P₁ (r ^ 2)) r) r :=
    (hd0.const_mul (1 - b)).add (hd1.const_mul b)
  rw [e, hsum.deriv]
  exact DifferentialGeometry.Topology.ThreeManifold.Seifert.convex_comb_pos hb0 hb1 (hP₀mono r hr hr') (hP₁mono r hr hr')

end Mix

theorem handleDiskMap_surjOn (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hP1 : P 1 = 1) :
    SurjOn (handleDiskMap A P) (closedBall 0 1) (closedBall 0 1) := by
  change SurjOn (fun z : EuclideanSpace ℝ (Fin 2) => A (P (‖z‖ ^ 2) • z))
    (closedBall 0 1) (closedBall 0 1)
  exact DifferentialGeometry.Analysis.surjOn_radial_disk A hP hP1

def handleProductMap (A₀ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (α : ℝ)
    (P₀ P₁ β φ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (handleDiskMap ((Geometry.Euclidean.handlePlaneRot (β p.2 * α)).trans A₀) (handleProfileMix P₀ P₁ (β p.2)) p.1,
    φ p.2)

section Ambient

variable (A₀ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (α : ℝ)
  {P₀ P₁ β φ : ℝ → ℝ}

private def handleProductRotation
    (A₀ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (α b : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Geometry.Euclidean.handlePlaneRot (b * α)).trans A₀

private theorem handleProductMap_eq_radial :
    handleProductMap A₀ α P₀ P₁ β φ =
      fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
        (handleProductRotation A₀ α (β p.2)
          (((1 - β p.2) * P₀ (‖p.1‖ ^ 2) + β p.2 * P₁ (‖p.1‖ ^ 2)) • p.1),
          φ p.2) :=
  rfl

theorem handleProductMap_fst (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (handleProductMap A₀ α P₀ P₁ β φ p).1 =
      A₀ (Geometry.Euclidean.handlePlaneRot (β p.2 * α) (handleProfileMix P₀ P₁ (β p.2) (‖p.1‖ ^ 2) • p.1)) :=
  rfl

theorem handleProductMap_snd (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (handleProductMap A₀ α P₀ P₁ β φ p).2 = φ p.2 :=
  rfl

theorem contDiff_handleProductMap (hP₀ : ContDiff ℝ ∞ P₀) (hP₁ : ContDiff ℝ ∞ P₁)
    (hβ : ContDiff ℝ ∞ β) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (handleProductMap A₀ α P₀ P₁ β φ) := by
  have hb : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => β p.2) := hβ.comp contDiff_snd
  have hn : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ‖p.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_fst
  have hmix : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      handleProfileMix P₀ P₁ (β p.2) (‖p.1‖ ^ 2)) :=
    ((contDiff_const.sub hb).mul (hP₀.comp hn)).add (hb.mul (hP₁.comp hn))
  have hrot := Geometry.Euclidean.contDiff_handlePlaneRot.comp
    ((hb.mul (contDiff_const (c := α))).prodMk (hmix.smul contDiff_fst))
  exact (A₀.toContinuousLinearEquiv.contDiff.comp hrot).prodMk (hφ.comp contDiff_snd)

theorem bijective_fderiv_handleProductMap (hP₀ : ContDiff ℝ ∞ P₀) (hP₁ : ContDiff ℝ ∞ P₁)
    (hP₀pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₀ s) (hP₁pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₁ s)
    (hP₀mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₀ (r ^ 2)) r)
    (hP₁mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₁ (r ^ 2)) r)
    (hβ : ContDiff ℝ ∞ β) (hφ : ContDiff ℝ ∞ φ) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp : ‖p.1‖ ≤ 1) (hb0 : 0 ≤ β p.2) (hb1 : β p.2 ≤ 1) (hφp : deriv φ p.2 ≠ 0) :
    Bijective (fderiv ℝ (handleProductMap A₀ α P₀ P₁ β φ) p) := by
  rw [handleProductMap_eq_radial]
  exact DifferentialGeometry.Analysis.bijective_fderiv_radial_profile_cylinder_of_differentiableAt
    (rot := handleProductRotation A₀ α)
    hP₀ hP₁ hP₀pos hP₁pos hP₀mono hP₁mono ⟨hb0, hb1⟩ hφ hp hφp
    (by
      rw [← handleProductMap_eq_radial]
      exact (contDiff_handleProductMap A₀ α hP₀ hP₁ hβ hφ).differentiable (by simp) p)

theorem handleProductMap_mapsTo (hP₀ : ContDiff ℝ ∞ P₀) (hP₁ : ContDiff ℝ ∞ P₁)
    (hP₀1 : P₀ 1 = 1) (hP₁1 : P₁ 1 = 1)
    (hP₀pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₀ s) (hP₁pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₁ s)
    (hP₀mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₀ (r ^ 2)) r)
    (hP₁mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₁ (r ^ 2)) r)
    (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1) (hφ : MapsTo φ (Icc 0 1) (Icc 0 1)) :
    MapsTo (handleProductMap A₀ α P₀ P₁ β φ) (closedBall 0 1 ×ˢ Icc 0 1)
      (closedBall 0 1 ×ˢ Icc 0 1) := by
  rw [handleProductMap_eq_radial]
  exact DifferentialGeometry.Analysis.mapsTo_radial_profile_cylinder
      (rot := handleProductRotation A₀ α)
      hP₀ hP₁ hP₀1 hP₁1 hP₀pos hP₁pos hP₀mono hP₁mono
      (fun t => ⟨hβ0 t, hβ1 t⟩) hφ

theorem handleProductMap_injOn (hP₀ : ContDiff ℝ ∞ P₀) (hP₁ : ContDiff ℝ ∞ P₁)
    (hP₀pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₀ s) (hP₁pos : ∀ s, 0 ≤ s → s ≤ 1 → 0 < P₁ s)
    (hP₀mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₀ (r ^ 2)) r)
    (hP₁mono : ∀ r, 0 ≤ r → r ≤ 1 → 0 < deriv (fun r : ℝ => r * P₁ (r ^ 2)) r)
    (hβ0 : ∀ t, 0 ≤ β t) (hβ1 : ∀ t, β t ≤ 1) (hφ : StrictMonoOn φ (Icc 0 1)) :
    InjOn (handleProductMap A₀ α P₀ P₁ β φ) (closedBall 0 1 ×ˢ Icc 0 1) := by
  rw [handleProductMap_eq_radial]
  exact DifferentialGeometry.Analysis.injOn_radial_profile_cylinder
      (rot := handleProductRotation A₀ α)
      hP₀ hP₁ hP₀pos hP₁pos hP₀mono hP₁mono
      (fun t => ⟨hβ0 t, hβ1 t⟩) hφ

theorem handleProductMap_surjOn (hP₀ : ContDiff ℝ ∞ P₀) (hP₁ : ContDiff ℝ ∞ P₁)
    (hP₀1 : P₀ 1 = 1) (hP₁1 : P₁ 1 = 1) (hφ : ContinuousOn φ (Icc 0 1)) (hφ0 : φ 0 = 0)
    (hφ1 : φ 1 = 1) :
    SurjOn (handleProductMap A₀ α P₀ P₁ β φ) (closedBall 0 1 ×ˢ Icc 0 1)
      (closedBall 0 1 ×ˢ Icc 0 1) := by
  rw [handleProductMap_eq_radial]
  exact DifferentialGeometry.Analysis.surjOn_radialProfile
      (rot := handleProductRotation A₀ α)
      hP₀ hP₁ hP₀1 hP₁1 hφ hφ0 hφ1

end Ambient

def handleVal (q : ClosedCell 2 × Icc (0 : ℝ) 1) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  ((q.1 : EuclideanSpace ℝ (Fin 2)), (q.2 : ℝ))

theorem isSmoothEmbedding_handleVal :
    IsSmoothEmbedding ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ handleVal := by
  change IsSmoothEmbedding ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
    (Prod.map Subtype.val Subtype.val)
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  let _ : ChartedSpace (EuclideanHalfSpace (1 + 1)) (ClosedCell (1 + 1)) :=
    DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1
  let _ : IsManifold (𝓡∂ (1 + 1)) ∞ (ClosedCell (1 + 1)) :=
    DifferentialGeometry.Topology.Handle.closedCellIsManifold 1
  exact (DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_closedCell_inclusion 1).prodMap
    (isSmoothEmbedding_subtypeVal_Icc (x := (0 : ℝ)) (y := 1))

theorem bijective_mfderiv_handleVal (q : ClosedCell 2 × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) handleVal q) :=
  DifferentialGeometry.Topology.Manifold.bijective_mfderiv_of_isImmersionAt
    ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) handleVal q
    (isSmoothEmbedding_handleVal.isImmersion.isImmersionAt q) (by simp)

theorem handleVal_mem (q : ClosedCell 2 × Icc (0 : ℝ) 1) :
    handleVal q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (0 : ℝ) 1 :=
  ⟨mem_closedBall_zero_iff.mpr q.1.2, q.2.2⟩

theorem injective_handleVal : Injective handleVal := by
  rintro ⟨z, t⟩ ⟨z', t'⟩ h
  simp only [handleVal, Prod.mk.injEq] at h
  rw [Subtype.ext h.1, Subtype.ext h.2]

def handleLift (F : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (hF : MapsTo F (closedBall 0 1 ×ˢ Icc 0 1) (closedBall 0 1 ×ˢ Icc 0 1))
    (q : ClosedCell 2 × Icc (0 : ℝ) 1) : ClosedCell 2 × Icc (0 : ℝ) 1 :=
  (⟨(F (handleVal q)).1, mem_closedBall_zero_iff.mp (hF (handleVal_mem q)).1⟩,
    ⟨(F (handleVal q)).2, (hF (handleVal_mem q)).2⟩)

section Lift

variable {F : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  (hF : MapsTo F (closedBall 0 1 ×ˢ Icc 0 1) (closedBall 0 1 ×ˢ Icc 0 1))

theorem handleVal_handleLift (q : ClosedCell 2 × Icc (0 : ℝ) 1) :
    handleVal (handleLift F hF q) = F (handleVal q) :=
  rfl

theorem handleVal_comp_handleLift : handleVal ∘ handleLift F hF = F ∘ handleVal :=
  rfl

theorem contMDiff_handleLift (hFs : ContDiff ℝ ∞ F) :
    ContMDiff ((𝓡∂ 2).prod (𝓡∂ 1)) ((𝓡∂ 2).prod (𝓡∂ 1)) ∞ (handleLift F hF) := by
  have hc : Continuous (fun q => F (handleVal q)) :=
    hFs.continuous.comp isSmoothEmbedding_handleVal.contMDiff.continuous
  apply (ContMDiff.iff_comp_isImmersion isSmoothEmbedding_handleVal.isImmersion).mpr
  refine ⟨((continuous_fst.comp hc).subtype_mk _).prodMk ((continuous_snd.comp hc).subtype_mk _),
    ?_⟩
  rw [handleVal_comp_handleLift]
  exact hFs.contMDiff.comp isSmoothEmbedding_handleVal.contMDiff

theorem bijective_mfderiv_handleLift (hFs : ContDiff ℝ ∞ F) (q : ClosedCell 2 × Icc (0 : ℝ) 1)
    (hD : Bijective (fderiv ℝ F (handleVal q))) :
    Bijective (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) ((𝓡∂ 2).prod (𝓡∂ 1)) (handleLift F hF) q) := by
  have hι := isSmoothEmbedding_handleVal
  have hR := contMDiff_handleLift hF hFs
  have h1 : mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      (handleVal ∘ handleLift F hF) q =
      (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) handleVal
        (handleLift F hF q)).comp
        (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) ((𝓡∂ 2).prod (𝓡∂ 1)) (handleLift F hF) q) :=
    mfderiv_comp q (hι.contMDiff.mdifferentiableAt (by simp)) (hR.mdifferentiableAt (by simp))
  have hFm : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) F (handleVal q) (fderiv ℝ F (handleVal q)) :=
    (hFs.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt
  have h2 := (hFm.comp q (hι.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [← handleVal_comp_handleLift hF, h1] at h2
  have hcomp : Bijective ((mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      handleVal (handleLift F hF q)).comp
      (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) ((𝓡∂ 2).prod (𝓡∂ 1)) (handleLift F hF) q)) := by
    rw [h2]
    exact hD.comp (bijective_mfderiv_handleVal q)
  exact ((bijective_mfderiv_handleVal _).of_comp_iff' _).mp hcomp

theorem injective_handleLift (hinj : InjOn F (closedBall 0 1 ×ˢ Icc 0 1)) :
    Injective (handleLift F hF) := fun q q' h =>
  injective_handleVal (hinj (handleVal_mem q) (handleVal_mem q')
    (by rw [← handleVal_handleLift hF, ← handleVal_handleLift hF, h]))

theorem surjective_handleLift (hsurj : SurjOn F (closedBall 0 1 ×ˢ Icc 0 1)
    (closedBall 0 1 ×ˢ Icc 0 1)) : Surjective (handleLift F hF) := by
  intro q
  obtain ⟨p, hp, hpq⟩ := hsurj (handleVal_mem q)
  refine ⟨(⟨p.1, mem_closedBall_zero_iff.mp hp.1⟩, ⟨p.2, hp.2⟩), injective_handleVal ?_⟩
  rw [handleVal_handleLift]
  exact hpq

end Lift

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
