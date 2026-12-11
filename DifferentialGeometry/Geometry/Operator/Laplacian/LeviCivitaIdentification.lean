module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Divergence.FrameInvariance
public import DifferentialGeometry.Geometry.Operator.Family.Basic

public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local
open DifferentialGeometry.Geometry.Metric.TensorInner.Fiber

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
variable [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank Real E)] in
omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem divergence_levi_eq
    (g : SmoothRiemannianMetric I M)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    divergence (I := I) (leviCivitaConnection (I := I) g) Z.toFun x =
      Formula.divergenceG (I := I) g Z x := by
  classical
  by_cases hdim : Module.finrank Real E = 0
  · have htang : Module.finrank Real (TangentSpace I x) = 0 := hdim
    let : Subsingleton (TangentSpace I x) :=
      Module.finrank_zero_iff.mp htang
    rw [divergence_eq]
    rw [Subsingleton.elim (leviCivitaConnection (I := I) g Z.toFun x).toLinearMap 0]
    simp only [map_zero, divergence_g_def, localDivergence_def]
    change 0 = (∑ _i : Fin (Module.finrank Real E), _) / _
    have huniv : (Finset.univ : Finset (Fin (Module.finrank Real E))) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i _
      have hi0 : i.val < 0 := by
        simpa only [hdim] using i.isLt
      exact (Nat.not_lt_zero _ hi0).elim
    rw [huniv]
    simp
  let : NeZero (Module.finrank Real E) := ⟨hdim⟩
  let D := (tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core Real (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace Real (TangentSpace I x) :=
    @InnerProductSpace.ofCore Real (TangentSpace I x) _ _ _ D.toCore.toCore
  let ob := stdOrthonormalBasis Real (TangentSpace I x)
  let basis := ob.toBasis
  have hON : ∀ i j, g.inner x (basis i) (basis j) =
      if i = j then (1 : Real) else 0 := by
    intro i j
    have hinner : Inner.inner Real (ob i) (ob j) = D.inner (ob i) (ob j) :=
      DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D (ob i) (ob j)
    have hob := ob.inner_eq_ite i j
    change g.inner x (ob.toBasis i) (ob.toBasis j) =
      if i = j then (1 : Real) else 0
    rw [← MetricData.TangentMetricData.realizes_inner (tangentMetricData (I := I) g x)
      (ob.toBasis i) (ob.toBasis j)]
    change D.inner (ob i) (ob j) = if i = j then (1 : Real) else 0
    rw [← hinner]
    exact hob
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (fun i j => if i = j then (1 : Real) else 0) := by
    intro i j
    constructor <;> simp [hON]
  rw [divergence_eq]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.linearMap_trace_eq_sum_inv_inner_apply (I := I) g x basis
    (fun i j => if i = j then 1 else 0) hinv]
  rw [← metricTracePair0SAt_nablaCov_eq_divergence (I := I) g Z x]
  rw [metricTracePair0SAt_eq_sum_basis (I := I) g basis
    (fun i j => if i = j then 1 else 0) hinv]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [nablaCovTensor_apply]
  simp only [vec2]
  norm_num

omit [NeZero (Module.finrank Real E)] in
omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem laplacian_levi_eq
    (g : SmoothRiemannianMetric I M) {f : M → Real}
    (hf : ContMDiff I 𝓘(Real, Real) ∞ f) (x : M) :
    laplacian (I := I) (leviCivitaConnection (I := I) g) g f x =
      ΔG (I := I) g ⟨_, hf⟩ x := by
  have hdiv := divergence_levi_eq (I := I) g (gradG (I := I) g ⟨_, hf⟩) x
  unfold laplacian ΔG
  have hgrad : gradientFun (I := I) g f = (gradG (I := I) g ⟨f, hf⟩).toFun := by
    funext y
    unfold gradientFun gradG gradFun mvfderiv
    rfl
  rw [hgrad]
  exact hdiv

omit [NeZero (Module.finrank Real E)] in
omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem Δ_g_congr_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) {f h : M → Real} {x : M}
    (hf : ContMDiff I 𝓘(Real, Real) ∞ f)
    (hh : ContMDiff I 𝓘(Real, Real) ∞ h)
    (heq : f =ᶠ[nhds x] h) :
    ΔG (I := I) g ⟨f, hf⟩ x = ΔG (I := I) g ⟨h, hh⟩ x := by
  rw [← laplacian_levi_eq (I := I) g hf x]
  rw [← laplacian_levi_eq (I := I) g hh x]
  exact laplacian_congr_of_eventuallyEq (I := I)
    (leviCivitaConnection (I := I) g) g hf.contMDiffAt hh.contMDiffAt heq

omit [NeZero (Module.finrank Real E)] in
omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
omit [T2Space M] in
theorem Δ_g_neg
    (g : SmoothRiemannianMetric I M) {f : M → Real} {x : M}
    (hf : ContMDiff I 𝓘(Real, Real) ∞ f) :
    ΔG (I := I) g ⟨fun y => -f y, hf.neg⟩ x =
      -ΔG (I := I) g ⟨f, hf⟩ x := by
  classical
  let F : C^∞⟮I, M; ℝ⟯ := ⟨f, hf⟩
  have hadd := Δ_g_add (I := I) g F (-F) x
  have hcancel : ΔG (I := I) g (F + -F) x = 0 := by
    rw [add_neg_cancel]
    exact Δ_g_const (I := I) g (0 : Real) x
  change ΔG (I := I) g (-F) x = -ΔG (I := I) g F x
  linarith

omit [NeZero (Module.finrank Real E)] in
omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem laplacianAt_eq_delta
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real) (t : Real)
    {f : M → Real} (hf : ContMDiff I 𝓘(Real, Real) ∞ f)
    (hconn : G.connection t = leviCivitaConnection (I := I) (G.metric t)) (x : M) :
    Family.laplacianAt (I := I) G t f x = ΔG (I := I) (G.metric t) ⟨_, hf⟩ x := by
  unfold Family.laplacianAt
  rw [hconn]
  exact laplacian_levi_eq (I := I) (G.metric t) hf x

end DifferentialGeometry.Geometry.Operator

end
