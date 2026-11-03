module

public import DifferentialGeometry.Geometry.Collapse.FiniteCategory.ExactSplitting.SplittingOrientation
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceOrientation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter WithLp Manifold Function Module
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.ExactSplitting DifferentialGeometry.Topology.Manifold

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "P" => Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - Module.finrank ℝ ℝ) → ℝ

local instance nezero_finrank_euclidean_three_surfaceOrientationNoncompact :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; decide⟩

universe u

def lineSurfaceIndex :
    Fin 1 ⊕ Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) ≃
      Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
  finSumFinEquiv.trans (finCongr (by simp))

theorem surfaceFactor_oriented_smoothCarrier {N W : Type u} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N] [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [SecondCountableTopology N]
    [MetricSpace W] {k : ℕ}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) (((k : ℕ∞) : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hk : 2 ≤ (k : ℕ∞))
    (hnorm : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E3) x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x v v)))
    (oN : ManifoldOrientation (𝓡 3) N 3) (e : N ≃ᵢ WithLp 2 (ℝ × W)) :
    letI := splittingFactorChartedSpace G hk hnorm e
    letI := splittingFactor_isManifold_one G hk hnorm e
    ∃ (S : Type u) (_ : MetricSpace S) (_ : ChartedSpace E2 S) (_ : IsManifold (𝓡 2) ∞ S)
      (φ : S ≃ₜ {x : N // (e x).fst = 0}),
      ContMDiff (𝓡 2) 𝓘(ℝ, P) ((k + 2 : ℕ) : ℕ∞ω) φ ∧
      ContMDiff 𝓘(ℝ, P) (𝓡 2) ((k + 2 : ℕ) : ℕ∞ω) φ.symm ∧
      ∃ (hbij : ∀ s, Bijective (ambientSplitFrame 𝓘(ℝ, E3) (𝓡 2) (Subtype.val ∘ φ)
          (fun s => splittingFrame G e (φ s).val) s))
        (oS : SmoothOrientation (𝓡 2) S),
        (∀ (s : S) (b : Basis (Fin (finrank ℝ E2)) ℝ E2), b.orientation = oS.val s ↔
          (splitFrameBasis (Basis.singleton (Fin 1) ℝ) b lineSurfaceIndex
            (ambientSplitFrameEquiv 𝓘(ℝ, E3) (𝓡 2) (Subtype.val ∘ φ)
              (fun s => splittingFrame G e (φ s).val) hbij s).toLinearEquiv).orientation =
            (smoothOrientationOfManifoldOrientation (𝓡 3)
              (manifoldOrientationCast (by simp) oN)).val (φ s).val) ∧
        ∃ O : ManifoldOrientation (𝓡 2) S 2,
          O = manifoldOrientationCast (by simp)
            (Classical.choose (exists_manifoldOrientation_eq_of_smoothOrientation (𝓡 2) oS)) := by
  let _ := splittingFactorChartedSpace G hk hnorm e
  let _ := splittingFactor_isManifold_one G hk hnorm e
  obtain ⟨S, mS, cS, iS, φ, hφ, hφs, hbij, oS, hiff⟩ :=
    exists_oriented_smoothCarrier_splittingFactor G hk hnorm e splittingSurfaceModelEquiv
      (Basis.singleton (Fin 1) ℝ) lineSurfaceIndex
      (smoothOrientationOfManifoldOrientation (𝓡 3) (manifoldOrientationCast (by simp) oN))
  exact ⟨S, mS, cS, iS, φ, hφ, hφs, hbij, oS, hiff, _, rfl⟩

theorem surfaceFactor_smoothCarrier_orientable {N W : Type u} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N] [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [SecondCountableTopology N]
    [MetricSpace W] {k : ℕ}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) (((k : ℕ∞) : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hk : 2 ≤ (k : ℕ∞))
    (hnorm : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E3) x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x v v)))
    (oN : ManifoldOrientation (𝓡 3) N 3) (e : N ≃ᵢ WithLp 2 (ℝ × W)) :
    letI := splittingFactorChartedSpace G hk hnorm e
    ∃ (S : Type u) (_ : MetricSpace S) (_ : ChartedSpace E2 S) (_ : IsManifold (𝓡 2) ∞ S)
      (φ : S ≃ₜ {x : N // (e x).fst = 0}),
      ContMDiff (𝓡 2) 𝓘(ℝ, P) ((k + 2 : ℕ) : ℕ∞ω) φ ∧
      ContMDiff 𝓘(ℝ, P) (𝓡 2) ((k + 2 : ℕ) : ℕ∞ω) φ.symm ∧
      Nonempty (ManifoldOrientation (𝓡 2) S 2) := by
  let _ := splittingFactorChartedSpace G hk hnorm e
  obtain ⟨S, mS, cS, iS, φ, hφ, hφs, -, -, -, O, -⟩ :=
    surfaceFactor_oriented_smoothCarrier G hk hnorm oN e
  exact ⟨S, mS, cS, iS, φ, hφ, hφs, ⟨O⟩⟩

end DifferentialGeometry.Geometry.Collapse
