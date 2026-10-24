import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Congruence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Defs
import DifferentialGeometry.Geometry.Comparison.NormalCoordinates.ExponentialBallPartialDiffeomorph

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [T2Space N]
  [IsManifold I ∞ N]

theorem exists_partial_diffeomorph_metric_approximation_of_subset
    [Nonempty M]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (U : Set M) (hU : IsOpen U) (K : Set M) (hKU : K ⊆ U)
    (F : M → N)
    (hloc : IsLocalDiffeomorphOn I I (∞ : WithTop ℕ∞) F U)
    (hinj : Set.InjOn F U)
    (eps : ℝ) (p : ℕ)
    (hfwd : MapMetricApproximationOn (I := I) K eps p F g h)
    (hrev : MapMetricApproximationOn (I := I) (F '' K) eps p
      (Function.invFunOn F U) h g) :
    ∃ Phi : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞),
      K ⊆ Phi.source ∧
      Set.EqOn (Phi : M → N) F U ∧
      Nonempty (PartialDiffeomorphMetricApproximation (I := I) K eps p Phi g h) := by
  obtain ⟨Φ, hsrc, htgt, hEq⟩ :=
    DifferentialGeometry.Geometry.Riemannian.exists_partial_diffeomorph_of_is_local_diffeomorph_on_inj_on
      hloc hU hinj
  have hKsub : K ⊆ Φ.source := by rw [hsrc]; exact hKU
  have hev_fwd : ∀ x ∈ K, (Φ : M → N) =ᶠ[nhds x] F := fun x hx =>
    Filter.eventuallyEq_of_mem (hU.mem_nhds (hKU hx)) hEq
  have fwdΦ : MapMetricApproximationOn (I := I) K eps p (Φ : M → N) g h :=
    hfwd.congr hev_fwd
  have hsymmEq : Set.EqOn (Φ.symm : N → M) (Function.invFunOn F U) Φ.target := by
    intro z hz
    rw [htgt] at hz
    obtain ⟨x, hxU, rfl⟩ := hz
    have hΦx : (Φ : M → N) x = F x := hEq hxU
    have h1 : (Φ.symm : N → M) (F x) = x := by
      rw [← hΦx]; exact Φ.toPartialEquiv.left_inv (by rw [hsrc]; exact hxU)
    have h2 : Function.invFunOn F U (F x) = x := hinj.leftInvOn_invFunOn hxU
    rw [h1, h2]
  have hsetEq : (Φ : M → N) '' K = F '' K :=
    Set.EqOn.image_eq (fun x hx => hEq (hKU hx))
  have revΦ : MapMetricApproximationOn (I := I) ((Φ : M → N) '' K) eps p
      (Φ.symm : N → M) h g := by
    rw [hsetEq]
    refine hrev.congr (fun y hy => ?_)
    have hy_target : y ∈ Φ.target := by rw [htgt]; exact Set.image_mono hKU hy
    exact Filter.eventuallyEq_of_mem (Φ.open_target.mem_nhds hy_target) hsymmEq
  exact ⟨Φ, hKsub, hEq,
    ⟨{ source_sub := hKsub, forward := fwdΦ, reverse := revΦ }⟩⟩

theorem exists_partial_diffeomorph_metric_approximation_on_compact
    [Nonempty M]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (U : Set M) (hU : IsOpen U) (K : Set M) (_hK : IsCompact K) (hKU : K ⊆ U)
    (F : M → N)
    (hloc : IsLocalDiffeomorphOn I I (∞ : WithTop ℕ∞) F U)
    (hinj : Set.InjOn F U)
    (eps : ℝ) (p : ℕ)
    (hfwd : MapMetricApproximationOn (I := I) K eps p F g h)
    (hrev : MapMetricApproximationOn (I := I) (F '' K) eps p
      (Function.invFunOn F U) h g) :
    ∃ Phi : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞),
      K ⊆ Phi.source ∧
      Set.EqOn (Phi : M → N) F U ∧
      Nonempty (PartialDiffeomorphMetricApproximation (I := I) K eps p Phi g h) :=
  exists_partial_diffeomorph_metric_approximation_of_subset
    g h U hU K hKU F hloc hinj eps p hfwd hrev

end DifferentialGeometry.CheegerGromovCompactness
