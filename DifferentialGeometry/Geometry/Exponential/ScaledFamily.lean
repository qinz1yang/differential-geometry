module

public import DifferentialGeometry.Geometry.Bundle.TotalSpaceOpenDisk
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalOpenDiskBundle
public import DifferentialGeometry.Geometry.Bundle.TotalSpaceSmul

@[expose] public section

set_option autoImplicit false
open scoped Manifold ContDiff Topology
open Set Function Bundle Filter
noncomputable section
namespace DifferentialGeometry.Geometry.Exponential

open DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
  DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem contMDiffAt_smul_tangent (V : N → TangentBundle I M) (a : N → ℝ) {p₀ : N}
    (hV : ContMDiffAt J I.tangent ∞ V p₀) (ha : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ a p₀) :
    ContMDiffAt J I.tangent ∞
      (fun p : N => (⟨(V p).proj, a p • (V p).snd⟩ : TangentBundle I M)) p₀ := by
  have hpair : ContMDiffAt J (𝓘(ℝ, ℝ).prod I.tangent) ∞ (fun p : N => (a p, V p)) p₀ :=
    ha.prodMk hV
  exact (DifferentialGeometry.Geometry.Bundle.VectorBundle.contMDiff_totalSpace_smul
    (IB := I) (F := E) (V := TangentSpace I) (a p₀, V p₀)).comp p₀ hpair

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem contMDiff_smul_tangent (V : N → TangentBundle I M) (a : N → ℝ)
    (hV : ContMDiff J I.tangent ∞ V) (ha : ContMDiff J 𝓘(ℝ, ℝ) ∞ a) :
    ContMDiff J I.tangent ∞ (fun p : N => (⟨(V p).proj, a p • (V p).snd⟩ : TangentBundle I M)) :=
  fun p₀ => contMDiffAt_smul_tangent V a (hV p₀) (ha p₀)

section Complete
variable [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem contMDiff_scaledExp (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (V : N → TangentBundle I M) (a : N → ℝ)
    (hV : ContMDiff J I.tangent ∞ V) (ha : ContMDiff J 𝓘(ℝ, ℝ) ∞ a) :
    ContMDiff J I ∞ (fun p : N =>
      expMapIntrinsic g hEnorm (V p).proj (a p • (V p).snd)) :=
  (Intrinsic.intrinsicExp_smooth (I := I) g hEnorm).comp (contMDiff_smul_tangent V a hV ha)

def transferIsotopy (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (v : M → TangentBundle I M) (χ : M → ℝ) : ℝ × M → M := fun q : ℝ × M =>
  expMapIntrinsic g hEnorm (v q.2).proj ((q.1 * χ q.2) • (v q.2).snd)

theorem contMDiff_transferIsotopy (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (v : M → TangentBundle I M) (χ : M → ℝ)
    (hv : ContMDiff I I.tangent ∞ v) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (transferIsotopy g hEnorm v χ) :=
  contMDiff_scaledExp (J := 𝓘(ℝ, ℝ).prod I) g hEnorm (fun q : ℝ × M => v q.2) (fun q : ℝ × M => q.1 * χ q.2)
    (hv.comp contMDiff_snd) (contMDiff_fst.mul (hχ.comp contMDiff_snd))

theorem transferIsotopy_zero (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (v : M → TangentBundle I M) (χ : M → ℝ) (hsec : ∀ p, (v p).proj = p) (p : M) :
    transferIsotopy g hEnorm v χ (0, p) = p := by
  unfold transferIsotopy
  simp only [zero_mul, zero_smul]
  have := expMapIntrinsic_zero (I := I) g hEnorm (v p).proj
  rw [hsec] at this ⊢
  exact this

end Complete
end DifferentialGeometry.Geometry.Exponential
