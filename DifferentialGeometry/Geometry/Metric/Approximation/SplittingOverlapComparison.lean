module

public import DifferentialGeometry.Analysis.InnerProductSpace.OverlapComparisonChain
public import DifferentialGeometry.Geometry.Comparison.RiemannianDirectionalComparison
public import DifferentialGeometry.Geometry.Metric.Approximation.OverlapComparison
public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
public import DifferentialGeometry.Geometry.Metric.Approximation.CoisometryAlignment
public import DifferentialGeometry.Geometry.Metric.Approximation.CommonLongChordEstimates
public import DifferentialGeometry.Geometry.Metric.Approximation.RawScaleThreshold
public import DifferentialGeometry.Geometry.Metric.Approximation.UniformSplittingCompatibility

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric
open DifferentialGeometry.Geometry.Comparison
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.Geometry.Metric.Approximation

variable {X A B : Type*} [MetricSpace X] [MetricSpace A] [MetricSpace B]

theorem exists_raw_factor_data_of_splittingCompatible {p : X} {a₀ : A} {b₀ : B}
    {j k : ℕ} {δ ε τ a : ℝ}
    (φ : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin j)), a₀)) δ)
    (ψ : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), b₀)) ε)
    (hcomp : SplittingCompatible φ ψ τ) (ha2 : 2 * a ≤ τ⁻¹) :
    ∃ Q : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin (k - j))),
      ∃ f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin j), f 0 = 0 ∧
        (∀ v w, ‖v‖ < 2 * a → ‖w‖ < 2 * a → |‖f v - f w‖ - ‖v - w‖| ≤ τ) ∧
        ∀ x ∈ ball p τ⁻¹,
          ‖(φ.toFun x).fst - f (splittingFirstBlock Q (ψ.toFun x).fst - 0) - 0‖ ≤ τ := by
  obtain ⟨-, Q, E, F, hQ⟩ := hcomp
  refine ⟨Q, E.toFun, E.basepoint, fun v w hv hw => ?_, fun x hx => ?_⟩
  · have hv' : v ∈ ball (0 : EuclideanSpace ℝ (Fin j)) τ⁻¹ := by
      rw [mem_ball_zero_iff]; linarith
    have hw' : w ∈ ball (0 : EuclideanSpace ℝ (Fin j)) τ⁻¹ := by
      rw [mem_ball_zero_iff]; linarith
    have h := E.distortion v hv' w hw'
    rwa [dist_eq_norm, dist_eq_norm] at h
  · have h := (WithLp.dist_fst_le _ _).trans (hQ x hx)
    rw [WithLp.toLp_fst, dist_comm, dist_eq_norm] at h
    simpa only [sub_zero, splittingFirstBlock_apply] using h

theorem exists_coisometry_overlap_comparison_of_splittingCompatible
    {T : X → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
    [∀ x, CompleteSpace (T x)] {p : X} {a₀ : A} {b₀ : B} {j k : ℕ} {δ₁ ε τ a : ℝ}
    (φ : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin j)), a₀)) δ₁)
    (ψ : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), b₀)) ε)
    (hcomp : SplittingCompatible φ ψ τ) (S D : Set X) (ha0 : 0 < a)
    (ha : 20 * (j : ℝ) * τ ≤ a) (ha2 : 2 * a ≤ τ⁻¹) (hS : S ⊆ ball p τ⁻¹)
    (hSa : ∀ x ∈ S, ‖(ψ.toFun x).fst‖ ≤ a)
    (dF : ∀ x, T x →L[ℝ] EuclideanSpace ℝ (Fin j)) (dG : ∀ x, T x →L[ℝ] EuclideanSpace ℝ (Fin k))
    {αF αG ℓ₀ t β δ : ℝ} (hαF : 0 ≤ αF) (hℓ₀ : 0 < ℓ₀) (ht : 0 < t) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hF : ∀ x ∈ D, ∀ i, ‖(EuclideanSpace.proj i : StrongDual ℝ _).comp (dF x)‖ ≤ 1 + αF)
    (hG : ∀ x ∈ D, ‖dG x‖ ≤ 1 + αG) (hDS : D ⊆ S)
    (htests : ∀ x ∈ D, ∀ i : Fin j, ∃ w : T x, ‖w‖ = 1 ∧ ∃ y z : X, ∃ ℓ : ℝ, ℓ₀ ≤ ℓ ∧ z ∈ S ∧
      ℓ - β ≤ (φ.toFun y).fst i - (φ.toFun x).fst i ∧
      (φ.toFun y).fst i - (φ.toFun z).fst i ≤ ℓ - t + δ ∧
      |dF x w i - ((φ.toFun y).fst i - (φ.toFun x).fst i) / ℓ| ≤ αF ∧
      ‖dG x w - t⁻¹ • ((ψ.toFun z).fst - (ψ.toFun x).fst)‖ ≤ αG) :
    ∃ Λ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin j), ∃ b,
      Λ.comp (ContinuousLinearMap.adjoint Λ) = ContinuousLinearMap.id ℝ _ ∧
      (∀ x ∈ S, ‖(φ.toFun x).fst - Λ (ψ.toFun x).fst - b‖ ≤ τ + 24 * j * τ) ∧
      ∀ x ∈ D, ‖dF x - Λ.comp (dG x)‖ ≤ 2 * Real.sqrt (j * (4 * max (αF + β / ℓ₀)
        (αG + (β + δ + 2 * (τ + 24 * j * τ)) / t) +
          max (αF + β / ℓ₀) (αG + (β + δ + 2 * (τ + 24 * j * τ)) / t) ^ 2)) := by
  have hτ : 0 < τ := by
    obtain ⟨-, -, E, -, -⟩ := hcomp
    exact E.error_pos
  obtain ⟨Q, f, hf0, hfdist, hraw⟩ := exists_raw_factor_data_of_splittingCompatible φ ψ hcomp ha2
  exact InnerProductSpace.exists_coisometry_overlap_comparison
    (fun x => (ψ.toFun x).fst) (fun x => (φ.toFun x).fst) S D (splittingFirstBlock Q)
    (splittingFirstBlock_comp_adjoint Q) 0 0 ha0 hτ.le ha hτ.le f hf0 hfdist
    (fun x hx => hraw x (hS hx))
    (fun x hx => by
      rw [sub_zero]
      exact (calc ‖splittingFirstBlock Q ((ψ.toFun x).fst)‖
          = ‖(Q ((ψ.toFun x).fst)).fst‖ := by rw [splittingFirstBlock_apply]
        _ ≤ ‖Q ((ψ.toFun x).fst)‖ := WithLp.norm_fst_le _ _
        _ = ‖(ψ.toFun x).fst‖ := Q.norm_map _).trans (hSa x hx))
    dF dG hαF hℓ₀ ht hβ hδ hF hG hDS htests

theorem norm_sub_comp_le_of_splittingCompatible_common_endpoints
    {TX : X → Type*} [∀ x, NormedAddCommGroup (TX x)] [∀ x, InnerProductSpace ℝ (TX x)]
    [∀ x, CompleteSpace (TX x)] {p : X} {a₀ : A} {b₀ : B} {j k : ℕ} {δ₁ ε τ a L T s H α : ℝ}
    (φ : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin j)), a₀)) δ₁)
    (ψ : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), b₀)) ε)
    (hcomp : SplittingCompatible φ ψ τ) (ha0 : 0 < a) (ha : 20 * (j : ℝ) * τ ≤ a)
    (ha2 : 2 * a ≤ τ⁻¹) (hHτ : H ≤ τ⁻¹) (hHε : H ≤ ε⁻¹) (hHa : H + ε ≤ a)
    (hT : 0 ≤ T) (hα : 0 ≤ α) (hs : T + 2 * (3 * ε) < s) (hH : L + s + 3 * (3 * ε) < H)
    (W : ∀ x : X, X → Set (TX x)) (hW : ∀ x y, x ≠ y → (W x y).Nonempty)
    (hWunit : ∀ x y, ∀ w ∈ W x y, ‖w‖ = 1)
    (dF : ∀ x, TX x →L[ℝ] EuclideanSpace ℝ (Fin j)) (dG : ∀ x, TX x →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hF : ∀ x ∈ ball p L, ∀ i, ‖(EuclideanSpace.proj i : StrongDual ℝ _).comp (dF x)‖ ≤ 1 + α)
    (hG : ∀ x ∈ ball p L, ‖dG x‖ ≤ 1 + α)
    (htestF : ∀ x ∈ ball p L, ∀ y ∈ ball p H, T < dist x y → ∀ w ∈ W x y,
      ‖dF x w - (dist x y)⁻¹ • ((φ.toFun y).fst - (φ.toFun x).fst)‖ ≤ α)
    (htestG : ∀ x ∈ ball p L, ∀ y ∈ ball p H, T < dist x y → ∀ w ∈ W x y,
      ‖dG x w - (dist x y)⁻¹ • ((ψ.toFun y).fst - (ψ.toFun x).fst)‖ ≤ α) :
    ∃ Λ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin j), ∃ b,
      Λ.comp (ContinuousLinearMap.adjoint Λ) = ContinuousLinearMap.id ℝ _ ∧
      (∀ x ∈ ball p H, ‖(φ.toFun x).fst - Λ (ψ.toFun x).fst - b‖ ≤ (1 + 24 * j) * τ) ∧
      ∀ x ∈ ball p L, ‖dF x - Λ.comp (dG x)‖ ≤
        2 * Real.sqrt (j * (4 * (α + (3 * (3 * ε) + 2 * ((1 + 24 * j) * τ)) / (s - 2 * (3 * ε))) +
          (α + (3 * (3 * ε) + 2 * ((1 + 24 * j) * τ)) / (s - 2 * (3 * ε))) ^ 2)) := by
  have hτ : 0 < τ := by
    obtain ⟨-, -, E, -, -⟩ := hcomp
    exact E.error_pos
  have hε := ψ.error_pos
  obtain ⟨Λ, b, hΛ, hal⟩ := exists_coisometry_alignment_of_splittingCompatible φ ψ hcomp ha0 ha ha2
  have hΨ : ∀ x ∈ ball p H, ‖(φ.toFun x).fst - Λ (ψ.toFun x).fst - b‖ ≤ (1 + 24 * j) * τ :=
    fun x hx => hal x (ball_subset_ball hHτ hx)
      ((ψ.norm_euclidean_fst_le (ball_subset_ball hHε hx)).trans
        (by linarith [mem_ball.mp hx]))
  refine ⟨Λ, b, hΛ, hΨ, ?_⟩
  have hup : (ψ.toFun p).fst = 0 := by rw [ψ.basepoint]; rfl
  have hzp : (ψ.toFun p).snd = b₀ := by rw [ψ.basepoint]; rfl
  exact norm_sub_comp_le_of_common_endpoints (fun x => (ψ.toFun x).fst)
    (fun x => (ψ.toFun x).snd) (fun x => (φ.toFun x).fst) Λ hΛ b (δ := 3 * ε)
    (E := (1 + 24 * j) * τ) hT (by linarith) (by positivity) hα hs hH hup hzp
    (fun x hx y hy => (ψ.product_distortion_le hHε x hx y hy).trans (by linarith))
    (ψ.product_cover hHε le_rfl) hΨ W hW hWunit dF dG hF hG htestF htestG


section OverlapParameter

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_overlap_coisometry_parameter_riemannian {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) (hkn : k ≤ Module.finrank ℝ E)
    {τ ν a : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (hν : 0 < ν) (hνone : ν < 1)
    (ha0 : 0 < a) (ha : 20 * (j : ℝ) * τ ≤ a) (ha2 : 2 * a ≤ τ⁻¹) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [SigmaCompactSpace M] [CompleteSpace M] (g : SmoothRiemannianMetric I M),
      (∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) → ∀ p : M,
      (∀ y ∈ ball p σ⁻¹, SectionalBoundedBelowAt g y (-σ)) →
      (¬ ∃ (W : Type u) (m : MetricSpace W), letI := m
        ∃ w : W, Nonempty (KleinerLottApproximation.KleinerLottApprox p
          (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (k + 1))), w)) ν)) →
      ∀ (A B : Type u) [MetricSpace A] [MetricSpace B] (a₀ : A) (b₀ : B) (p' : M)
        {C ε₁ ε₂ : ℝ}, 0 ≤ C → dist p' p ≤ C →
      ∀ (φ : KleinerLottApproximation.KleinerLottApprox p' (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin j)), a₀)) ε₁)
        (ψ : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), b₀)) ε₂),
        ε₁ ≤ recenterTolerance σ C → 3 * ε₂ ≤ σ →
        ∃ Λ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin j), ∃ c,
          Λ.comp (ContinuousLinearMap.adjoint Λ) = ContinuousLinearMap.id ℝ _ ∧
          ∀ x ∈ ball p τ⁻¹, ‖(ψ.toFun x).fst‖ ≤ a →
            ‖(φ.toFun x).fst - Λ (ψ.toFun x).fst - c‖ ≤ (1 + 24 * j) * τ := by
  obtain ⟨σ, hσ, hσone, hprop⟩ :=
    exists_splitting_compatibility_parameter_riemannian.{u} (I := I) hj hjk hkn hτ hτone hν hνone
  refine ⟨σ, hσ, hσone, ?_⟩
  intro M _ _ _ _ _ g hmetric p hsec hno A B _ _ a₀ b₀ p' C ε₁ ε₂ hC hp φ ψ hε₁ hε₂
  let φ' := φ.recenterEuclidean p hσ hσone hC hε₁ hp
  let ψ' := ψ.weaken hε₂ hσone
  obtain ⟨Λ, c, hΛ, hal⟩ := exists_coisometry_alignment_of_splittingCompatible φ' ψ'
    (hprop M g hmetric p hsec hno A B (φ.toFun p).snd b₀ φ' ψ') ha0 ha ha2
  refine ⟨Λ, c + (φ.toFun p).fst, hΛ, fun x hx hxa => ?_⟩
  have h := hal x hx hxa
  simp only [φ', ψ', KleinerLottApproximation.KleinerLottApprox.recenterEuclidean_apply, KleinerLottApproximation.KleinerLottApprox.weaken_toFun,
    WithLp.toLp_fst] at h
  convert h using 2
  abel

end OverlapParameter

section ScaledRawParameter

universe u uE uH

variable {E : Type uE} [normE : NormedAddCommGroup E] [spaceE : NormedSpace ℝ E]
    [finiteE : FiniteDimensional ℝ E] {H : Type uH} [topH : TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [boundaryI : I.Boundaryless]

theorem exists_scaled_raw_coisometry_parameter_riemannian {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) (hkn : k ≤ Module.finrank ℝ E)
    {τ ν a : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (hν : 0 < ν) (hνone : ν < 1)
    (ha0 : 0 < a) (ha : 20 * (j : ℝ) * τ ≤ a) (ha2 : 2 * a ≤ τ⁻¹) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∀ C : ℝ, 0 ≤ C → ∃ η : ℝ, 0 < η ∧
    ∀ (M : Type u) [mM : MetricSpace M] [_chartsM : ChartedSpace H M]
      [_smoothM : IsManifold I ∞ M] [_sigmaM : SigmaCompactSpace M] [_completeM : CompleteSpace M]
      (g : SmoothRiemannianMetric I M),
      (∀ x y, riemannianEDistOf g x y = ENNReal.ofReal (dist x y)) → ∀ p : M,
      (∀ y ∈ ball p σ⁻¹, SectionalBoundedBelowAt g y (-σ)) →
      (¬ ∃ (W : Type u) (mW : MetricSpace W), letI _residualExclusionMetric := mW
        ∃ w : W, Nonempty (KleinerLottApproximation.KleinerLottApprox p
          (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (k + 1))), w)) ν)) →
      ∀ (A B : Type u) [_mA : MetricSpace A] [_mB : MetricSpace B] (q : A) (b : B)
        (p' : M) {ε₁ ε₂ c : ℝ} (hc : 0 < c),
      (1 / 2 : ℝ) ≤ c → c ≤ 2 → dist p p' ≤ C → ε₁ ≤ η → 3 * ε₂ ≤ σ →
      ∀ (φ : @KleinerLottApproximation.KleinerLottApprox M (WithLp 2 (EuclideanSpace ℝ (Fin j) × A))
          (mM.rescale c⁻¹ (inv_pos.mpr hc)) inferInstance p' (WithLp.toLp 2 (0, q)) ε₁)
        (ψ : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), b)) ε₂),
      let raw := @KleinerLottApproximation.KleinerLottApprox.toFun M (WithLp 2 (EuclideanSpace ℝ (Fin j) × A))
        (mM.rescale c⁻¹ (inv_pos.mpr hc)) inferInstance p' (WithLp.toLp 2 (0, q)) ε₁ φ
      ∃ Λ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin j),
      Λ.comp (ContinuousLinearMap.adjoint Λ) = ContinuousLinearMap.id ℝ _ ∧
      ∀ x ∈ ball p τ⁻¹, ‖(ψ.toFun x).fst‖ ≤ a →
        ‖c • (raw x).fst - Λ (ψ.toFun x).fst - c • (raw p).fst‖ ≤
          2 * (1 + 24 * j) * τ := by
  obtain ⟨σ, hσ, hσone, hprop⟩ :=
    exists_splitting_compatibility_parameter_riemannian.{u} (I := I) hj hjk hkn hτ hτone hν hνone
  refine ⟨σ, hσ, hσone, fun C hC =>
    ⟨rawScaleQuality σ (2 * C), rawScaleQuality_pos hσ (by positivity), ?_⟩⟩
  intro M mM chartsM smoothM sigmaM completeM g hmetric p hsec hno
    A B mA mB q b p' ε₁ ε₂ c hc hcmin hcmax hp hε₁ hε₂ φ ψ
  obtain ⟨Φ, hΦ⟩ := exists_reference_scaled_raw_splitting hc φ p hcmin hcmax hσ hσone
    C hC hp hε₁
  let raw := @KleinerLottApproximation.KleinerLottApprox.toFun M (WithLp 2 (EuclideanSpace ℝ (Fin j) × A))
    (mM.rescale c⁻¹ (inv_pos.mpr hc)) inferInstance p' (WithLp.toLp 2 (0, q)) ε₁ φ
  let scaledResidualMetric : MetricSpace A := mA.rescale c hc
  let Ψ := ψ.weaken hε₂ hσone
  obtain ⟨Λ, d, hΛ, hal⟩ := exists_coisometry_alignment_of_splittingCompatible Φ Ψ
    (hprop M g hmetric p hsec hno A B (raw p).snd b Φ Ψ) ha0 ha ha2
  have hΦp : (Φ.toFun p).fst = 0 := by
    exact congrArg WithLp.fst Φ.basepoint
  have hΨp : (Ψ.toFun p).fst = 0 := by
    exact congrArg WithLp.fst Ψ.basepoint
  have hd : ‖d‖ ≤ (1 + 24 * j) * τ := by
    have hh := hal p (mem_ball_self (inv_pos.mpr hτ)) (by rw [hΨp]; simp [ha0.le])
    simpa only [hΦp, hΨp, map_zero, sub_self, zero_sub, norm_neg] using hh
  refine ⟨Λ, hΛ, fun x hx hxa => ?_⟩
  have hmain : ‖(Φ.toFun x).fst - Λ (Ψ.toFun x).fst‖ ≤ 2 * (1 + 24 * j) * τ := by
    calc
      _ = ‖((Φ.toFun x).fst - Λ (Ψ.toFun x).fst - d) + d‖ := by rw [sub_add_cancel]
      _ ≤ ‖(Φ.toFun x).fst - Λ (Ψ.toFun x).fst - d‖ + ‖d‖ := norm_add_le _ _
      _ ≤ (1 + 24 * j) * τ + (1 + 24 * j) * τ := add_le_add (hal x hx hxa) hd
      _ = _ := by ring
  have hcoord := congrArg WithLp.fst (hΦ x)
  change (Φ.toFun x).fst = c • ((raw x).fst - (raw p).fst) at hcoord
  rw [smul_sub] at hcoord
  change ‖c • (raw x).fst - Λ (ψ.toFun x).fst - c • (raw p).fst‖ ≤ _
  change ‖(Φ.toFun x).fst - Λ (ψ.toFun x).fst‖ ≤ _ at hmain
  rw [hcoord] at hmain
  convert hmain using 2
  abel

end ScaledRawParameter

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

section CenteredAffine

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  [CompleteSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem centered_affine_c1_of_splittingCompatible {j k : ℕ} {A B : Type*}
    [MetricSpace A] [MetricSpace B]
    (g : SmoothRiemannianMetric I M) (hmetric : TensorInner.Tangent.IsMetricNorm g)
    (F : M → EuclideanSpace ℝ (Fin j)) (G : M → EuclideanSpace ℝ (Fin k))
    {p : M} {a₀ : A} {b₀ : B} {δ₁ ε τ a L T s H₀ α : ℝ}
    (φ : DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox p
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin j)), a₀)) δ₁)
    (ψ : DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox p
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), b₀)) ε)
    (hcomp : DifferentialGeometry.Geometry.Metric.Approximation.SplittingCompatible φ ψ τ) (ha0 : 0 < a)
    (ha : 20 * (j : ℝ) * τ ≤ a) (ha2 : 2 * a ≤ τ⁻¹) (hHτ : H₀ ≤ τ⁻¹) (hHε : H₀ ≤ ε⁻¹)
    (hHa : H₀ + ε ≤ a) (hL : 0 < L) (hT : 0 ≤ T) (hα : 0 ≤ α) (hs : T + 2 * (3 * ε) < s)
    (hH : L + s + 3 * (3 * ε) < H₀)
    (hF : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) 1 F (ball p L))
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 1 G (ball p L))
    (hDF : ∀ x ∈ ball p L, ∀ i : Fin j,
      ‖(EuclideanSpace.proj i : StrongDual ℝ _).comp (mvfderiv I F x)‖ ≤ 1 + α)
    (hDG : ∀ x ∈ ball p L, ‖mvfderiv I G x‖ ≤ 1 + α)
    (htestF : ∀ x ∈ ball p L, ∀ y ∈ ball p H₀, T < dist x y →
      ∀ w ∈ minimizingInitialDirections g hmetric x y,
        ‖mvfderiv I F x w - (dist x y)⁻¹ • ((φ.toFun y).fst - (φ.toFun x).fst)‖ ≤ α)
    (htestG : ∀ x ∈ ball p L, ∀ y ∈ ball p H₀, T < dist x y →
      ∀ w ∈ minimizingInitialDirections g hmetric x y,
        ‖mvfderiv I G x w - (dist x y)⁻¹ • ((ψ.toFun y).fst - (ψ.toFun x).fst)‖ ≤ α) :
    ∃ Λ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin j), ∃ b,
      Λ.comp (ContinuousLinearMap.adjoint Λ) = ContinuousLinearMap.id ℝ _ ∧
      (∀ x ∈ ball p H₀, ‖(φ.toFun x).fst - Λ (ψ.toFun x).fst - b‖ ≤ (1 + 24 * j) * τ) ∧
      ∀ x ∈ ball p L,
        max ‖F x - (Λ (G x) + (F p - Λ (G p)))‖ ‖mvfderiv I F x - Λ.comp (mvfderiv I G x)‖ ≤
          max 1 L * (2 * Real.sqrt (j * (4 * (α + (3 * (3 * ε) + 2 * ((1 + 24 * j) * τ)) /
            (s - 2 * (3 * ε))) + (α + (3 * (3 * ε) + 2 * ((1 + 24 * j) * τ)) /
              (s - 2 * (3 * ε))) ^ 2))) := by
  obtain ⟨Λ, b, hΛ, hval, hd⟩ :=
    DifferentialGeometry.Geometry.Metric.Approximation.norm_sub_comp_le_of_splittingCompatible_common_endpoints
      (TX := fun x : M => TangentSpace I x) φ ψ hcomp ha0 ha ha2 hHτ hHε hHa hT hα hs hH
      (minimizingInitialDirections g hmetric) (minimizingInitialDirections_nonempty g hmetric)
      (fun _x _y _w hw => hw.1) (mvfderiv I F) (mvfderiv I G) hDF hDG htestF htestG
  exact ⟨Λ, b, hΛ, hval, fun x hx =>
    ((DifferentialGeometry.Geometry.Comparison.centered_affine_c1_of_mfderiv_bound g hmetric F G Λ p hL
      (c := 2 * Real.sqrt (j * (4 * (α + (3 * (3 * ε) + 2 * ((1 + 24 * j) * τ)) /
        (s - 2 * (3 * ε))) + (α + (3 * (3 * ε) + 2 * ((1 + 24 * j) * τ)) /
          (s - 2 * (3 * ε))) ^ 2)))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg _)) hF hG hd) x hx).2⟩

theorem exists_centered_affine_c1_parameter_riemannian (g : SmoothRiemannianMetric I M)
    (hmetric : TensorInner.Tangent.IsMetricNorm g) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) (hkn : k ≤ Module.finrank ℝ E)
    {τ ν a : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (hν : 0 < ν) (hνone : ν < 1)
    (ha0 : 0 < a) (ha : 20 * (j : ℝ) * τ ≤ a) (ha2 : 2 * a ≤ τ⁻¹) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∀ p : M,
      (∀ y ∈ ball p σ⁻¹, SectionalBoundedBelowAt g y (-σ)) →
      (¬ ∃ (W : Type u) (m : MetricSpace W), letI := m
        ∃ w : W, Nonempty (DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox p
          (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin (k + 1))), w)) ν)) →
      ∀ (A B : Type u) [MetricSpace A] [MetricSpace B] (a₀ : A) (b₀ : B)
        (φ : DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox p
          (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin j)), a₀)) σ)
        (ψ : DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox p
          (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), b₀)) σ)
        (F : M → EuclideanSpace ℝ (Fin j)) (G : M → EuclideanSpace ℝ (Fin k))
        {L T s H₀ α : ℝ}, H₀ ≤ τ⁻¹ → H₀ ≤ σ⁻¹ → H₀ + σ ≤ a → 0 < L → 0 ≤ T → 0 ≤ α →
        T + 2 * (3 * σ) < s → L + s + 3 * (3 * σ) < H₀ →
        ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) 1 F (ball p L) →
        ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 1 G (ball p L) →
        (∀ x ∈ ball p L, ∀ i : Fin j,
          ‖(EuclideanSpace.proj i : StrongDual ℝ _).comp (mvfderiv I F x)‖ ≤ 1 + α) →
        (∀ x ∈ ball p L, ‖mvfderiv I G x‖ ≤ 1 + α) →
        (∀ x ∈ ball p L, ∀ y ∈ ball p H₀, T < dist x y →
          ∀ w ∈ minimizingInitialDirections g hmetric x y,
            ‖mvfderiv I F x w - (dist x y)⁻¹ • ((φ.toFun y).fst - (φ.toFun x).fst)‖ ≤ α) →
        (∀ x ∈ ball p L, ∀ y ∈ ball p H₀, T < dist x y →
          ∀ w ∈ minimizingInitialDirections g hmetric x y,
            ‖mvfderiv I G x w - (dist x y)⁻¹ • ((ψ.toFun y).fst - (ψ.toFun x).fst)‖ ≤ α) →
        ∃ Λ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin j), ∃ b,
          Λ.comp (ContinuousLinearMap.adjoint Λ) = ContinuousLinearMap.id ℝ _ ∧
          (∀ x ∈ ball p H₀, ‖(φ.toFun x).fst - Λ (ψ.toFun x).fst - b‖ ≤ (1 + 24 * j) * τ) ∧
          ∀ x ∈ ball p L,
            max ‖F x - (Λ (G x) + (F p - Λ (G p)))‖
              ‖mvfderiv I F x - Λ.comp (mvfderiv I G x)‖ ≤
              max 1 L * (2 * Real.sqrt (j * (4 * (α + (3 * (3 * σ) + 2 * ((1 + 24 * j) * τ)) /
                (s - 2 * (3 * σ))) + (α + (3 * (3 * σ) + 2 * ((1 + 24 * j) * τ)) /
                  (s - 2 * (3 * σ))) ^ 2))) := by
  obtain ⟨σ, hσ, hσone, hprop⟩ :=
    DifferentialGeometry.Geometry.Metric.Approximation.exists_splitting_compatibility_parameter_riemannian.{u} (I := I)
      hj hjk hkn hτ hτone hν hνone
  exact ⟨σ, hσ, hσone, fun p hsec hno A B _ _ a₀ b₀ φ ψ F G L T s H₀ α hHτ hHσ hHa hL hT hα
    hs hH hF hG hDF hDG htestF htestG =>
    centered_affine_c1_of_splittingCompatible g hmetric F G φ ψ
      (hprop M g (DifferentialGeometry.simultaneousMetricAlignment g hmetric)
        p hsec hno A B a₀ b₀ φ ψ)
      ha0 ha ha2 hHτ hHσ hHa hL hT hα hs hH hF hG hDF hDG htestF htestG⟩

end CenteredAffine

attribute [instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

end DifferentialGeometry.Geometry.Metric.Approximation
