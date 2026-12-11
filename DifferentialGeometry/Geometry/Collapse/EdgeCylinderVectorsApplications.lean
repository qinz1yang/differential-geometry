module

public import DifferentialGeometry.Geometry.Collapse.EdgeModelFibreDisk
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.MinimizingDirections

public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open _root_.Bundle

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

section

variable {S : Type*} [MetricSpace S] [ChartedSpace E2 S]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]
  {X : Type*}

theorem mfderiv_edgeCylinder_comp {z₀ : S} {Δ : ℝ} {r : WithTop ℕ∞} (hr : r ≠ 0)
    (Θ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (ℝ × S) N r) {F : N → ℝ × ℝ}
    (x : edgeModelCylinder z₀ Δ) (hF : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ) F (Θ x))
    (v : ℝ × E2) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ) (fun z : edgeModelCylinder z₀ Δ => F (Θ z)) x v =
      mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ) F (Θ x)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) v) := by
  have hΘ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) :=
    Θ.mdifferentiable hr _
  have hd := (hF.hasMFDerivAt.comp (x : ℝ × S) hΘ.hasMFDerivAt).comp x
    (DifferentialGeometry.hasMFDerivAt_subtype_val (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) _ x)
  have hmf : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
      (fun z : edgeModelCylinder z₀ Δ => F (Θ z)) x =
      ((mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ) F (Θ x)).comp
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S))).comp
        (ContinuousLinearMap.id ℝ (ℝ × E2)) := hd.mfderiv
  rw [hmf]
  rfl

theorem mfderiv_edgeCylinder_model {z₀ : S} {h : S → ℝ} {Δ : ℝ}
    (x : edgeModelCylinder z₀ Δ) (hhx : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) h (x : ℝ × S).2)
    (v : ℝ × E2) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
      (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × S).1, Δ * h (y : ℝ × S).2) : ℝ × ℝ)) x v =
      (v.1, Δ * mvfderiv (𝓡 2) h (x : ℝ × S).2 v.2) := by
  have hs : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2)
      (fun y : edgeModelCylinder z₀ Δ => (y : ℝ × S).2) x
      ((ContinuousLinearMap.snd ℝ ℝ E2).comp (ContinuousLinearMap.id ℝ (ℝ × E2))) :=
    (hasMFDerivAt_snd (x : ℝ × S)).comp x (DifferentialGeometry.hasMFDerivAt_subtype_val _ x)
  have hf : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ)
      (fun y : edgeModelCylinder z₀ Δ => (y : ℝ × S).1) x
      ((ContinuousLinearMap.fst ℝ ℝ E2).comp (ContinuousLinearMap.id ℝ (ℝ × E2))) :=
    (hasMFDerivAt_fst (x : ℝ × S)).comp x (DifferentialGeometry.hasMFDerivAt_subtype_val _ x)
  have hg := (hhx.hasMFDerivAt.comp x hs).const_smul Δ
  have hv : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
      (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × S).1, Δ * h (y : ℝ × S).2) : ℝ × ℝ)) x
      (((ContinuousLinearMap.fst ℝ ℝ E2).comp (ContinuousLinearMap.id ℝ (ℝ × E2))).prod
        (Δ • (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h (x : ℝ × S).2).comp
          ((ContinuousLinearMap.snd ℝ ℝ E2).comp (ContinuousLinearMap.id ℝ (ℝ × E2))))) :=
    ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩
  rw [hv.mfderiv]
  rfl

theorem edgeCylinder_row_of_covector_bound [IsManifold 𝓘(ℝ, E3) ∞ N] {z₀ : S} {h : S → ℝ} {Δ : ℝ}
    {r : WithTop ℕ∞}
    (hr : r ≠ 0) (Θ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (ℝ × S) N r) (j : N → X)
    {f H : X → ℝ} {n : ℕ∞ω}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) n E3 (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (x : edgeModelCylinder z₀ Δ) (hhx : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) h (x : ℝ × S).2)
    (hfj : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => f (j y)) (Θ x))
    (hHj : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => H (j y)) (Θ x))
    (hVV : G.inner (Θ x) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2)))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2))) = 1)
    (h3 : ∀ Z : E3, |mvfderiv 𝓘(ℝ, E3) (fun y => f (j y)) (Θ x) Z -
      G.inner (Θ x) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2))) Z| ≤
        1 / 1000 * Real.sqrt (G.inner (Θ x) Z Z)) :
    ∃ X₀ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) x,
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × S).1, Δ * h (y : ℝ × S).2) : ℝ × ℝ))
        x X₀).1 = 1 ∧
      |(mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun z : edgeModelCylinder z₀ Δ => ((f (j (Θ z)), H (j (Θ z))) : ℝ × ℝ)) x X₀).1 - 1|
        ≤ 1 / 1000 := by
  refine ⟨((1 : ℝ), (0 : E2)), ?_, ?_⟩
  · rw [mfderiv_edgeCylinder_model x hhx]
  · have hpair : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => ((f (j y), H (j y)) : ℝ × ℝ)) (Θ x) := hfj.prodMk_space hHj
    have hpair_deriv : ∀ Z : TangentSpace 𝓘(ℝ, E3) (Θ x),
        mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => ((f (j y), H (j y)) : ℝ × ℝ)) (Θ x) Z =
          (mvfderiv 𝓘(ℝ, E3) (fun y => f (j y)) (Θ x) Z,
            mvfderiv 𝓘(ℝ, E3) (fun y => H (j y)) (Θ x) Z) := by
      intro Z
      have hd : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => ((f (j y), H (j y)) : ℝ × ℝ)) (Θ x)
          ((mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => f (j y)) (Θ x)).prod
            (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => H (j y)) (Θ x))) :=
        ⟨hfj.hasMFDerivAt.1.prodMk hHj.hasMFDerivAt.1,
          hfj.hasMFDerivAt.2.prodMk hHj.hasMFDerivAt.2⟩
      rw [hd.mfderiv]
      rfl
    rw [mfderiv_edgeCylinder_comp hr Θ (F := fun y => ((f (j y), H (j y)) : ℝ × ℝ)) x hpair,
      hpair_deriv]
    have h := h3 (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2)))
    rw [hVV, Real.sqrt_one, mul_one] at h
    exact h

theorem edgeCylinder_vectors_of_covector_bounds [IsManifold 𝓘(ℝ, E3) ∞ N] {z₀ : S} {h : S → ℝ}
    {Δ : ℝ} {r : WithTop ℕ∞}
    (hr : r ≠ 0) (Θ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (ℝ × S) N r) (j : N → X)
    {f H : X → ℝ} {GN : N → ℝ} {n : ℕ∞ω}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) n E3 (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (x : edgeModelCylinder z₀ Δ) (hhx : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) h (x : ℝ × S).2)
    (hfj : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => f (j y)) (Θ x))
    (hHj : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => H (j y)) (Θ x))
    (hVV : G.inner (Θ x) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2)))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2))) = 1)
    (hVY : ∀ Y : E2, G.inner (Θ x)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2)))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((0 : ℝ), Y)) = 0)
    (h3 : ∀ Z : E3, |mvfderiv 𝓘(ℝ, E3) (fun y => f (j y)) (Θ x) Z -
      G.inner (Θ x) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2))) Z| ≤
        1 / 1000 * Real.sqrt (G.inner (Θ x) Z Z))
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 1000)
    (h4 : ∀ Z : E3, |mvfderiv 𝓘(ℝ, E3) (fun y => H (j y)) (Θ x) Z - mvfderiv 𝓘(ℝ, E3) GN (Θ x) Z| ≤
      c * Real.sqrt (G.inner (Θ x) Z Z))
    (hGN : ∀ (a : ℝ) (Y : E2), mvfderiv 𝓘(ℝ, E3) GN (Θ x)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) (a, Y)) =
        Δ * mvfderiv (𝓡 2) h (x : ℝ × S).2 Y)
    {Y : E2}
    (hY1 : G.inner (Θ x) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((0 : ℝ), Y))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((0 : ℝ), Y)) ≤ 1)
    (hY2 : 1 / 2 ≤ Δ * mvfderiv (𝓡 2) h (x : ℝ × S).2 Y) :
    ∃ X₁ X₂ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) x,
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × S).1, Δ * h (y : ℝ × S).2) : ℝ × ℝ))
        x X₁).1 = 1 ∧
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × S).1, Δ * h (y : ℝ × S).2) : ℝ × ℝ))
        x X₂).1 = 0 ∧
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × S).1, Δ * h (y : ℝ × S).2) : ℝ × ℝ))
        x X₁).2 = 0 ∧
      1 / 2 ≤ (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × S).1, Δ * h (y : ℝ × S).2) : ℝ × ℝ))
        x X₂).2 ∧
      |(mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun z : edgeModelCylinder z₀ Δ => ((f (j (Θ z)), H (j (Θ z))) : ℝ × ℝ)) x X₁).1 - 1|
          ≤ 1 / 1000 ∧
      |(mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun z : edgeModelCylinder z₀ Δ => ((f (j (Θ z)), H (j (Θ z))) : ℝ × ℝ)) x X₂).1|
          ≤ 1 / 1000 ∧
      |(mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun z : edgeModelCylinder z₀ Δ => ((f (j (Θ z)), H (j (Θ z))) : ℝ × ℝ)) x X₁).2|
          ≤ 1 / 1000 ∧
      |(mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun z : edgeModelCylinder z₀ Δ => ((f (j (Θ z)), H (j (Θ z))) : ℝ × ℝ)) x X₂).2 -
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
          (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × S).1, Δ * h (y : ℝ × S).2) : ℝ × ℝ))
          x X₂).2| ≤ 1 / 1000 := by
  have hpair : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((f (j y), H (j y)) : ℝ × ℝ)) (Θ x) := hfj.prodMk_space hHj
  have hw : ∀ v : ℝ × E2, mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
      (fun z : edgeModelCylinder z₀ Δ => ((f (j (Θ z)), H (j (Θ z))) : ℝ × ℝ)) x v =
      (mvfderiv 𝓘(ℝ, E3) (fun y => f (j y)) (Θ x)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) v),
        mvfderiv 𝓘(ℝ, E3) (fun y => H (j y)) (Θ x)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) v)) := by
    intro v
    have hpair_deriv : ∀ Z : TangentSpace 𝓘(ℝ, E3) (Θ x),
        mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => ((f (j y), H (j y)) : ℝ × ℝ)) (Θ x) Z =
          (mvfderiv 𝓘(ℝ, E3) (fun y => f (j y)) (Θ x) Z,
            mvfderiv 𝓘(ℝ, E3) (fun y => H (j y)) (Θ x) Z) := by
      intro Z
      have hd : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => ((f (j y), H (j y)) : ℝ × ℝ)) (Θ x)
          ((mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => f (j y)) (Θ x)).prod
            (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => H (j y)) (Θ x))) :=
        ⟨hfj.hasMFDerivAt.1.prodMk hHj.hasMFDerivAt.1,
          hfj.hasMFDerivAt.2.prodMk hHj.hasMFDerivAt.2⟩
      rw [hd.mfderiv]
      rfl
    rw [mfderiv_edgeCylinder_comp hr Θ (F := fun y => ((f (j y), H (j y)) : ℝ × ℝ)) x hpair,
      hpair_deriv]
  have hsY : Real.sqrt (G.inner (Θ x)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((0 : ℝ), Y))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((0 : ℝ), Y))) ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
    exact Real.sqrt_le_sqrt hY1
  have hdh0 : mvfderiv (𝓡 2) h (x : ℝ × S).2 (0 : E2) = 0 :=
    (mvfderiv (𝓡 2) h (x : ℝ × S).2).map_zero
  refine ⟨((1 : ℝ), (0 : E2)), ((0 : ℝ), Y), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mfderiv_edgeCylinder_model x hhx]
  · rw [mfderiv_edgeCylinder_model x hhx]
  · rw [mfderiv_edgeCylinder_model x hhx]
    dsimp only
    rw [hdh0, mul_zero]
  · rw [mfderiv_edgeCylinder_model x hhx]
    exact hY2
  · rw [hw]
    have h := h3 (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2)))
    rw [hVV, Real.sqrt_one, mul_one] at h
    exact h
  · rw [hw]
    have h := h3 (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((0 : ℝ), Y))
    rw [hVY Y, sub_zero] at h
    exact h.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hsY (show (0 : ℝ) ≤ 1 / 1000 by norm_num))
  · rw [hw]
    have h := h4 (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2)))
    rw [hGN, hdh0, mul_zero, sub_zero, hVV, Real.sqrt_one, mul_one] at h
    exact h.trans hc
  · rw [hw, mfderiv_edgeCylinder_model x hhx]
    dsimp only
    have h := h4 (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((0 : ℝ), Y))
    rw [hGN] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hsY hc0).trans
      (by simpa only [mul_one] using hc))

end

theorem mfderiv_edgeCylinder_eq_verticalField {N W S : Type} [MetricSpace N]
    [ChartedSpace E3 N] [IsManifold 𝓘(ℝ, E3) ∞ N] [MetricSpace W] [TopologicalSpace S]
    [ChartedSpace E2 S] {n : ℕ∞ω}
    {r : WithTop ℕ∞}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) n E3 (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (e : N ≃ᵢ WithLp 2 (ℝ × W))
    (Θ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (ℝ × S) N r) {ℓ : ℝ}
    (hΘV : ∀ p : ℝ × S,
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p ((1 : ℝ), (0 : E2)) ∈
        G.finiteMinimizingDirectionsTo
          {e.symm (WithLp.toLp 2 ((e (Θ p)).fst + ℓ, (e (Θ p)).snd))} (Θ p))
    (V : ∀ y : N, TangentSpace 𝓘(ℝ, E3) y)
    (hVdir : ∀ y, G.finiteMinimizingDirectionsTo
      {e.symm (WithLp.toLp 2 ((e y).fst + ℓ, (e y).snd))} y = {V y}) (p : ℝ × S) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p ((1 : ℝ), (0 : E2)) = V (Θ p) := by
  have h := hΘV p
  rw [hVdir (Θ p)] at h
  exact h

theorem edgeCylinder_vectors_of_productChart {S : Type*} [MetricSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold 𝓘(ℝ, E3) ∞ N] {X : Type*}
    {z₀ : S} {h : S → ℝ} {Δ : ℝ} {r : WithTop ℕ∞}
    (hr : r ≠ 0) (Θ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (ℝ × S) N r) (j : N → X)
    {f H : X → ℝ} {GN : N → ℝ} {n n' : ℕ∞ω}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) n E3 (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (κ : ContMDiffRiemannianMetric (𝓡 2) n' E2 (TangentSpace (𝓡 2) : S → Type _))
    (hpull : ∀ (p : ℝ × S) (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p),
      G.inner (Θ p) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p v)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p w) = v.1 * w.1 + κ.inner p.2 v.2 w.2)
    (V : ∀ y : N, TangentSpace 𝓘(ℝ, E3) y)
    (x : edgeModelCylinder z₀ Δ)
    (hΘV : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2)) =
      V (Θ x))
    (hhx : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) h (x : ℝ × S).2)
    (hfj : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => f (j y)) (Θ x))
    (hHj : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => H (j y)) (Θ x))
    (h3 : ∀ Z : TangentSpace 𝓘(ℝ, E3) (Θ x),
      |mvfderiv 𝓘(ℝ, E3) (fun y => f (j y)) (Θ x) Z - G.inner (Θ x) (V (Θ x)) Z| ≤
        1 / 1000 * Real.sqrt (G.inner (Θ x) Z Z))
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 1000)
    (h4 : ∀ Z : E3, |mvfderiv 𝓘(ℝ, E3) (fun y => H (j y)) (Θ x) Z - mvfderiv 𝓘(ℝ, E3) GN (Θ x) Z| ≤
      c * Real.sqrt (G.inner (Θ x) Z Z))
    (hGN : ∀ (a : ℝ) (Y : E2), mvfderiv 𝓘(ℝ, E3) GN (Θ x)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) (a, Y)) =
        Δ * mvfderiv (𝓡 2) h (x : ℝ × S).2 Y)
    {Y : E2} (hY1 : κ.inner (x : ℝ × S).2 Y Y ≤ 1)
    (hY2 : 1 / 2 ≤ Δ * mvfderiv (𝓡 2) h (x : ℝ × S).2 Y) :
    ∃ X₁ X₂ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) x,
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × S).1, Δ * h (y : ℝ × S).2) : ℝ × ℝ))
        x X₁).1 = 1 ∧
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × S).1, Δ * h (y : ℝ × S).2) : ℝ × ℝ))
        x X₂).1 = 0 ∧
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × S).1, Δ * h (y : ℝ × S).2) : ℝ × ℝ))
        x X₁).2 = 0 ∧
      1 / 2 ≤ (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × S).1, Δ * h (y : ℝ × S).2) : ℝ × ℝ))
        x X₂).2 ∧
      |(mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun z : edgeModelCylinder z₀ Δ => ((f (j (Θ z)), H (j (Θ z))) : ℝ × ℝ)) x X₁).1 - 1|
          ≤ 1 / 1000 ∧
      |(mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun z : edgeModelCylinder z₀ Δ => ((f (j (Θ z)), H (j (Θ z))) : ℝ × ℝ)) x X₂).1|
          ≤ 1 / 1000 ∧
      |(mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun z : edgeModelCylinder z₀ Δ => ((f (j (Θ z)), H (j (Θ z))) : ℝ × ℝ)) x X₁).2|
          ≤ 1 / 1000 ∧
      |(mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun z : edgeModelCylinder z₀ Δ => ((f (j (Θ z)), H (j (Θ z))) : ℝ × ℝ)) x X₂).2 -
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
          (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × S).1, Δ * h (y : ℝ × S).2) : ℝ × ℝ))
          x X₂).2| ≤ 1 / 1000 := by
  have hVV : G.inner (Θ x)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2)))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2))) = 1 := by
    rw [hpull (x : ℝ × S) ((1 : ℝ), (0 : E2)) ((1 : ℝ), (0 : E2))]
    have hz : κ.inner (x : ℝ × S).2 (0 : E2) = 0 := (κ.inner (x : ℝ × S).2).map_zero
    rw [hz]
    change (1 : ℝ) * 1 + 0 = 1
    norm_num
  have hVY : ∀ Y : E2, G.inner (Θ x)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2)))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((0 : ℝ), Y)) = 0 := by
    intro Y
    rw [hpull (x : ℝ × S) ((1 : ℝ), (0 : E2)) ((0 : ℝ), Y)]
    have hz : κ.inner (x : ℝ × S).2 (0 : E2) = 0 := (κ.inner (x : ℝ × S).2).map_zero
    rw [hz]
    change (1 : ℝ) * 0 + 0 = 0
    norm_num
  have hY1' : G.inner (Θ x) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((0 : ℝ), Y))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((0 : ℝ), Y)) ≤ 1 := by
    rw [hpull (x : ℝ × S) ((0 : ℝ), Y) ((0 : ℝ), Y)]
    change (0 : ℝ) * 0 + κ.inner (x : ℝ × S).2 Y Y ≤ 1
    rw [mul_zero, zero_add]
    exact hY1
  have h3' : ∀ Z : E3, |mvfderiv 𝓘(ℝ, E3) (fun y => f (j y)) (Θ x) Z -
      G.inner (Θ x) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2))) Z| ≤
        1 / 1000 * Real.sqrt (G.inner (Θ x) Z Z) := by
    intro Z
    rw [hΘV]
    exact h3 Z
  exact edgeCylinder_vectors_of_covector_bounds hr Θ j G x hhx hfj hHj hVV hVY h3' hc0 hc h4 hGN
    hY1' hY2

theorem edgeCylinder_row_of_productChart {S : Type*} [MetricSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold 𝓘(ℝ, E3) ∞ N] {X : Type*}
    {z₀ : S} {h : S → ℝ} {Δ : ℝ} {r : WithTop ℕ∞}
    (hr : r ≠ 0) (Θ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (ℝ × S) N r) (j : N → X)
    {f H : X → ℝ} {n n' : ℕ∞ω}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) n E3 (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (κ : ContMDiffRiemannianMetric (𝓡 2) n' E2 (TangentSpace (𝓡 2) : S → Type _))
    (hpull : ∀ (p : ℝ × S) (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p),
      G.inner (Θ p) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p v)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p w) = v.1 * w.1 + κ.inner p.2 v.2 w.2)
    (V : ∀ y : N, TangentSpace 𝓘(ℝ, E3) y)
    (x : edgeModelCylinder z₀ Δ)
    (hΘV : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2)) =
      V (Θ x))
    (hhx : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) h (x : ℝ × S).2)
    (hfj : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => f (j y)) (Θ x))
    (hHj : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => H (j y)) (Θ x))
    (h3 : ∀ Z : TangentSpace 𝓘(ℝ, E3) (Θ x),
      |mvfderiv 𝓘(ℝ, E3) (fun y => f (j y)) (Θ x) Z - G.inner (Θ x) (V (Θ x)) Z| ≤
        1 / 1000 * Real.sqrt (G.inner (Θ x) Z Z)) :
    ∃ X₀ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) x,
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × S).1, Δ * h (y : ℝ × S).2) : ℝ × ℝ))
        x X₀).1 = 1 ∧
      |(mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun z : edgeModelCylinder z₀ Δ => ((f (j (Θ z)), H (j (Θ z))) : ℝ × ℝ)) x X₀).1 - 1|
        ≤ 1 / 1000 := by
  have hVV : G.inner (Θ x)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2)))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2))) = 1 := by
    rw [hpull (x : ℝ × S) ((1 : ℝ), (0 : E2)) ((1 : ℝ), (0 : E2))]
    have hz : κ.inner (x : ℝ × S).2 (0 : E2) = 0 := (κ.inner (x : ℝ × S).2).map_zero
    rw [hz]
    change (1 : ℝ) * 1 + 0 = 1
    norm_num
  have h3' : ∀ Z : E3, |mvfderiv 𝓘(ℝ, E3) (fun y => f (j y)) (Θ x) Z -
      G.inner (Θ x) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ (x : ℝ × S) ((1 : ℝ), (0 : E2))) Z| ≤
        1 / 1000 * Real.sqrt (G.inner (Θ x) Z Z) := by
    intro Z
    rw [hΘV]
    exact h3 Z
  exact edgeCylinder_row_of_covector_bound (h := h) hr Θ j G x hhx hfj hHj hVV h3'

end DifferentialGeometry.Geometry.Collapse
