module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic




open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

def tensorHsCongr (g : SmoothRiemannianMetric I M) (r s : ℕ) {a b : ℝ}
    (h : a = b) :
    TensorHs (I := I) (M := M) g r s a ≃ₗᵢ[ℝ]
      TensorHs (I := I) (M := M) g r s b := by
  cases h
  exact LinearIsometryEquiv.refl ℝ _

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsCongr_coeff (g : SmoothRiemannianMetric I M) (r s : ℕ) {a b : ℝ}
    (h : a = b) (v : TensorHs (I := I) (M := M) g r s a)
    (i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    (tensorHsCongr (I := I) (M := M) g r s h v).coeff i = v.coeff i := by
  cases h
  rfl

def tensorHsCongrL (g : SmoothRiemannianMetric I M) (r s : ℕ) {a b : ℝ}
    (h : a = b) :
    TensorHs (I := I) (M := M) g r s a →L[ℝ]
      TensorHs (I := I) (M := M) g r s b :=
  (tensorHsCongr (I := I) (M := M) g r s h).toLinearIsometry.toContinuousLinearMap

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorHsCongr_refl (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (a : ℝ) :
    tensorHsCongr (I := I) (M := M) g r s (rfl : a = a) =
      LinearIsometryEquiv.refl ℝ _ :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorHsCongrL_refl (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (a : ℝ) :
    tensorHsCongrL (I := I) (M := M) g r s (rfl : a = a) =
      ContinuousLinearMap.id ℝ (TensorHs (I := I) (M := M) g r s a) :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsCongrL_apply {a b : ℝ} (h : a = b)
    (u : TensorHs (I := I) (M := M) g r s a) :
    tensorHsCongrL (I := I) (M := M) g r s h u =
      tensorHsCongr (I := I) (M := M) g r s h u :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_tensorHsCongr {a b : ℝ} (h : a = b)
    (u : TensorHs (I := I) (M := M) g r s a) :
    ‖tensorHsCongr (I := I) (M := M) g r s h u‖ = ‖u‖ :=
  (tensorHsCongr (I := I) (M := M) g r s h).norm_map u

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsCongr_incl {a b c d : ℝ}
    (hac : a = c) (hbd : b = d) (hab : a ≤ b) (hcd : c ≤ d)
    (u : TensorHs (I := I) (M := M) g r s b) :
    tensorHsCongr (I := I) (M := M) g r s hac
        (SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          hab u) =
      SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s) hcd
        (tensorHsCongr (I := I) (M := M) g r s hbd u) := by
  cases hac
  cases hbd
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorHsCongrL_incl {a b c d : ℝ}
    (hac : a = c) (hbd : b = d) (hab : a ≤ b) (hcd : c ≤ d) :
    (tensorHsCongrL (I := I) (M := M) g r s hac).comp
        (SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          hab) =
      (SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
          hcd).comp
        (tensorHsCongrL (I := I) (M := M) g r s hbd) := by
  cases hac
  cases hbd
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_congr_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b : ℝ} (h : a = b)
    (L : X →L[ℝ] TensorHs (I := I) (M := M) g r s a) :
    ‖(tensorHsCongrL (I := I) (M := M) g r s h).comp L‖ = ‖L‖ := by
  cases h
  rw [tensorHsCongrL_refl, ContinuousLinearMap.id_comp]

omit [NeZero (Module.finrank ℝ E)] in
theorem opNorm_comp_congr_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {a b : ℝ} (h : a = b)
    (L : TensorHs (I := I) (M := M) g r s b →L[ℝ] X) :
    ‖L.comp (tensorHsCongrL (I := I) (M := M) g r s h)‖ ≤ ‖L‖ := by
  cases h
  rw [tensorHsCongrL_refl, ContinuousLinearMap.comp_id]


omit [NeZero (Module.finrank ℝ E)] in
theorem congrOp_aemeas {g : SmoothRiemannianMetric I M} {p q b T : ℝ}
    (hpq : p = q)
    (A : ℝ → TensorHs (I := I) (M := M) g 0 2 q →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 b)
    (hA : AEStronglyMeasurable A (timeMeasure T)) :
    AEStronglyMeasurable
      (fun t => (A t).comp (tensorHsCongrL (I := I) (M := M) g 0 2 hpq))
      (timeMeasure T) := by
  cases hpq
  simpa only [tensorHsCongrL_refl, ContinuousLinearMap.comp_id] using hA

omit [NeZero (Module.finrank ℝ E)] in
theorem congrOp_memLp {g : SmoothRiemannianMetric I M} {p q b T : ℝ}
    (hpq : p = q)
    (A : ℝ → TensorHs (I := I) (M := M) g 0 2 q →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 b)
    (hA : MemLp A 2 (timeMeasure T)) :
    MemLp (fun t => (A t).comp (tensorHsCongrL (I := I) (M := M) g 0 2 hpq)) 2
      (timeMeasure T) := by
  cases hpq
  simpa only [tensorHsCongrL_refl, ContinuousLinearMap.comp_id] using hA

omit [NeZero (Module.finrank ℝ E)] in
theorem congrOp_norm_le {g : SmoothRiemannianMetric I M} {p q b T C : ℝ}
    (hpq : p = q)
    (A : ℝ → TensorHs (I := I) (M := M) g 0 2 q →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 b)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ C) :
    ∀ᵐ t ∂timeMeasure T,
      ‖(A t).comp (tensorHsCongrL (I := I) (M := M) g 0 2 hpq)‖ ≤ C := by
  filter_upwards [hC] with t ht
  exact (opNorm_comp_congr_le (I := I) (M := M) hpq (A t)).trans ht

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_tensorHsInclusion_tensorHsCongr (g : SmoothRiemannianMetric I M)
    {a b c d : ℝ} (hac : a = c) (hbd : b = d) (hab : a ≤ b) (hcd : c ≤ d)
    (u : TensorHs (I := I) (M := M) g 0 2 b) :
    ‖SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2) hcd
        (tensorHsCongr (I := I) (M := M) g 0 2 hbd u)‖ =
      ‖SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2) hab u‖ := by
  rw [← tensorHsCongr_incl (I := I) (M := M) hac hbd hab hcd u,
    norm_tensorHsCongr]

omit [NeZero (Module.finrank ℝ E)] in
theorem liftCompat_congr {g : SmoothRiemannianMetric I M}
    {aLo aHi pLo pHi qLo qHi : ℝ}
    (hLo : pLo = qLo) (hHi : pHi = qHi)
    (hOrd : aLo ≤ aHi) (hp : pLo ≤ pHi) (hq : qLo ≤ qHi)
    (AHi : TensorHs (I := I) (M := M) g 0 2 qHi →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 aHi)
    (ALo : TensorHs (I := I) (M := M) g 0 2 qLo →L[ℝ]
      TensorHs (I := I) (M := M) g 0 2 aLo)
    (hsq : (SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          hOrd).comp AHi =
        ALo.comp
          (SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            hq)) :
    (SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          hOrd).comp
        (AHi.comp (tensorHsCongrL (I := I) (M := M) g 0 2 hHi)) =
      (ALo.comp (tensorHsCongrL (I := I) (M := M) g 0 2 hLo)).comp
        (SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2) hp) := by
  have hnat := tensorHsCongrL_incl (I := I) (M := M) (g := g) (r := 0) (s := 2)
    hLo hHi hp hq
  rw [ContinuousLinearMap.comp_assoc, hnat,
    ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, hsq]




end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic

end
