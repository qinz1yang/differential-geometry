module

public import DifferentialGeometry.Geometry.Boundary.ExtremumNormal
public import DifferentialGeometry.Geometry.Boundary.PullbackNormal
public import DifferentialGeometry.Geometry.Boundary.SublevelMetric

public section

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry.Geometry.Boundary.Manifold Geometry.Operator
open scoped _root_.Manifold ContDiff

noncomputable section

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
theorem mfderiv_outwardNormal_sublevelMetric (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
    ∀ x : BoundaryManifold (modelWithCornersEuclideanHalfSpace (m + 1)) (DifferentialGeometry.Topology.Morse.SublevelSpace f a),
      mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I
        (fun y : DifferentialGeometry.Topology.Morse.SublevelSpace f a => y.1) x.1 (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (sublevelMetric I g f a hf hreg) x) =
        levelSetOutwardNormal g f x.1.1 := by
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
  intro x
  let J := modelWithCornersEuclideanHalfSpace (m + 1)
  let ι : DifferentialGeometry.Topology.Morse.SublevelSpace f a → M := fun y => y.1
  have hι : ContMDiff J I ∞ ι := DifferentialGeometry.Topology.Morse.contMDiff_manifoldSublevelEuclideanInclusion I f a hf hreg
  have hιd := (hι x.1).mdifferentiableAt (by simp)
  have hfd := (hf x.1.1).mdifferentiableAt (by simp)
  have hbij := DifferentialGeometry.Topology.Morse.mfderiv_manifoldSublevelEuclideanInclusion_bijective I f a hf hreg x.1
  have hx : f x.1.1 = a :=
    (DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isBoundaryPoint_iff I f a hf hreg x.1).mp x.2
  have hmax : IsLocalMax (f ∘ ι) x.1 := by
    apply Filter.Eventually.of_forall
    intro y
    change f y.1 ≤ f x.1.1
    rw [hx]
    exact y.2
  have hregι : mfderiv J 𝓘(ℝ, ℝ) (f ∘ ι) x.1 ≠ 0 := by
    intro hz
    apply hreg x.1.1 hx
    change mfderiv I 𝓘(ℝ, ℝ) f x.1.1 = 0
    ext v
    obtain ⟨w, rfl⟩ := hbij.surjective v
    have hc := congrArg (fun L => L w) (mfderiv_comp x.1 hfd hιd)
    rw [hz] at hc
    exact hc.symm
  have hn := outwardNormal_eq_levelSetOutwardNormal_of_isLocalMax
    (sublevelMetric I g f a hf hreg) hmax (hfd.comp x.1 hιd) hregι
  rw [hn]
  exact mfderiv_levelSetOutwardNormal_pullback g ι hι
    (fun y => (DifferentialGeometry.Topology.Morse.mfderiv_manifoldSublevelEuclideanInclusion_bijective I f a hf hreg y).injective)
    f x.1 hfd hbij.surjective

omit [T2Space M] in
theorem sublevelMetric_outwardNormal_inner (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
    ∀ (x : BoundaryManifold (modelWithCornersEuclideanHalfSpace (m + 1)) (DifferentialGeometry.Topology.Morse.SublevelSpace f a)) v,
      (sublevelMetric I g f a hf hreg).inner x.1 (DifferentialGeometry.Geometry.Boundary.Normal.outwardNormal (sublevelMetric I g f a hf hreg) x) v =
        (Real.sqrt (normGradSqFun g f x.1.1))⁻¹ * mvfderiv I f x.1.1
          (mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I
            (fun y : DifferentialGeometry.Topology.Morse.SublevelSpace f a => y.1) x.1 v) := by
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
  intro x v
  rw [sublevelMetric_inner, mfderiv_outwardNormal_sublevelMetric, levelSetOutwardNormal_inner]

end

end DifferentialGeometry.Geometry.Boundary
