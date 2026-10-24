import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ImmersedPersistence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LoopFamilyVelocityExtension
import DifferentialGeometry.Topology.LoopSpace.ImmersionStability
import DifferentialGeometry.Topology.Manifold.AddCircle.Descent
import DifferentialGeometry.Topology.Manifold.IntervalExtension
import DifferentialGeometry.Geometry.LoopSpace.LoopFamilyExtension

noncomputable section

open Set Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiff_uncurry_of_smoothOn_univ
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) univ) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) I ∞
      (fun p : ℝ × Surgery.Topology.Circle => γ p.1 p.2) := by
  have hlift : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => γ p.2 (p.1 : Surgery.Topology.Circle)) := by
    have h : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
        (fun p : ℝ × ℝ => γ p.2 (p.1 : Surgery.Topology.Circle)) univ := by
      simpa only [CurveMap.SmoothOn, CurveMap.lift, curveOfLoopFamily, univ_prod_univ] using hγ
    exact contMDiffOn_univ.mp h
  exact (DifferentialGeometry.Topology.contMDiff_prod_circle_iff
    (J := I) (N := M) (γ := γ)).mpr hlift

theorem smoothOn_curveOfLoopFamily_of_contMDiff
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) I ∞
      (fun p : ℝ × Surgery.Topology.Circle => γ p.1 p.2)) (J : Set ℝ) :
    (curveOfLoopFamily γ).SmoothOn (I := I) J := by
  have hlift : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun p : ℝ × ℝ => γ p.2 (p.1 : Surgery.Topology.Circle)) :=
    (DifferentialGeometry.Topology.contMDiff_prod_circle_iff
      (J := I) (N := M) (γ := γ)).mp hγ
  exact hlift.contMDiffOn.mono (by intro p hp; exact mem_univ p)

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

theorem exists_smooth_loopFamily_extension
    {a b : ℝ} {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (R : Width.SmoothTubularRetraction e)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b)) :
    ∃ γext : ℝ → ContinuousFreeLoop M,
      (curveOfLoopFamily γext).SmoothOn (I := I) univ ∧
      ∀ t ∈ Icc a b, γext t = γ t := by
  rcases le_or_gt a b with hab | hlt
  · exact DifferentialGeometry.Geometry.exists_smooth_loopFamily_extension_of_retraction
      (I := I) (e := e.map) (r := R.retract) (U := R.neighborhood)
      e.smooth R.isOpen_neighborhood R.range_subset R.smoothOn R.leftInverse hab γ hγ
  · refine ⟨fun _ => ContinuousMap.const Surgery.Topology.Circle (γ a 0), ?_, ?_⟩
    · rw [CurveMap.SmoothOn]
      have hconst : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun _ : ℝ × ℝ => γ a 0) := contMDiff_const
      simpa only [CurveMap.lift, curveOfLoopFamily, ContinuousMap.const_apply, univ_prod_univ] using
        hconst.contMDiffOn
    · intro t ht
      exact absurd ht (by
        simp only [Icc_eq_empty_of_lt hlt, mem_empty_iff_false, not_false_eq_true])

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_smooth_immersed_loopFamily_extension
    {a b : ℝ} (hab : a ≤ b) {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (R : Width.SmoothTubularRetraction e)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b)) :
    ∃ γext : ℝ → ContinuousFreeLoop M, ∃ lo hi : ℝ,
      lo < a ∧ b < hi ∧
      (curveOfLoopFamily γext).SmoothOn (I := I) univ ∧
      (curveOfLoopFamily γext).ImmersedOn (I := I) (Icc lo hi) ∧
      ∀ t ∈ Icc a b, γext t = γ t := by
  exact DifferentialGeometry.Geometry.exists_smooth_immersed_loopFamily_extension_of_retraction
    (I := I) (e := e.map) (r := R.retract) (U := R.neighborhood)
    e.smooth R.isOpen_neighborhood R.range_subset R.smoothOn R.leftInverse hab γ hγ hi

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end

section

noncomputable section

open Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open DifferentialGeometry.RicciFlow.Surgery.Topology (ContinuousFreeLoop)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem deriv_embeddedLoopFamily_eq {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (γ : ℝ → ContinuousFreeLoop M) {J : Set ℝ}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) J) {t : ℝ} (ht : t ∈ J) (r : ℝ) :
    deriv (fun s : ℝ => e.map (γ t (s : Surgery.Topology.Circle))) r =
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e.map (γ t (r : Surgery.Topology.Circle))
        ((curveOfLoopFamily γ).X (I := I) r t) := by
  exact DifferentialGeometry.Topology.deriv_loop_family_comp e.map e.smooth
    (fun p => γ p.1 p.2) hγ ht r

theorem norm_deriv_embeddedLoopFamily_sub_le_iteratedFDerivWithin_one {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (γ Γ : ℝ → ContinuousFreeLoop M) {a b : ℝ} (hab : a < b)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hΓ : (curveOfLoopFamily Γ).SmoothOn (I := I) (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) (r : ℝ) :
    ‖deriv (fun s : ℝ => e.map (Γ t (s : Surgery.Topology.Circle))) r -
      deriv (fun s : ℝ => e.map (γ t (s : Surgery.Topology.Circle))) r‖ ≤
      ‖iteratedFDerivWithin ℝ 1
          (fun q : ℝ × ℝ => e.map (Γ q.2 (q.1 : Surgery.Topology.Circle)))
          (univ ×ˢ Icc a b) (r, t) -
        iteratedFDerivWithin ℝ 1
          (fun q : ℝ × ℝ => e.map (γ q.2 (q.1 : Surgery.Topology.Circle)))
          (univ ×ˢ Icc a b) (r, t)‖ := by
  exact DifferentialGeometry.Topology.norm_deriv_loop_family_sub_le_iteratedFDerivWithin_one
    e.map e.smooth (fun p => γ p.1 p.2) (fun p => Γ p.1 p.2) hab hγ hΓ ht r

theorem exists_loopFamily_immersion_separation_radius {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (γ : ℝ → ContinuousFreeLoop M) {a b : ℝ} (hab : a < b)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ Γ : ℝ → ContinuousFreeLoop M,
        (curveOfLoopFamily Γ).SmoothOn (I := I) (Icc a b) →
        (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
          ‖iteratedFDerivWithin ℝ 1
              (fun p : ℝ × ℝ => e.map (Γ p.2 (p.1 : Surgery.Topology.Circle))) (univ ×ˢ Icc a b) q -
            iteratedFDerivWithin ℝ 1
              (fun p : ℝ × ℝ => e.map (γ p.2 (p.1 : Surgery.Topology.Circle)))
              (univ ×ˢ Icc a b) q‖ < ε) →
        (curveOfLoopFamily Γ).ImmersedOn (I := I) (Icc a b) ∧
        ∀ t ∈ Icc a b, ∀ z w : Surgery.Topology.Circle,
          z ≠ w → Γ t z = Γ t w → δ ≤ dist z w := by
  obtain ⟨ε, hε, δ, hδ, hstable⟩ :=
    DifferentialGeometry.Topology.exists_loop_family_immersion_separation_radius
      e.map e.smooth e.injective_mfderiv (fun p => γ p.1 p.2) hab hγ hi
  exact ⟨ε, hε, δ, hδ, fun Γ hΓ hclose => hstable (fun p => Γ p.1 p.2) hΓ hclose⟩

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end

end
