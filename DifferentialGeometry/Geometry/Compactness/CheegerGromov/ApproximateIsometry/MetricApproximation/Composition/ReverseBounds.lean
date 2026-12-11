module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Composition.ForwardBounds

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.PartialDiffeomorphMetricApproximationBounds


open _root_.Bundle
open scoped Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

section Composition

open TopologicalSpace

noncomputable def transReverse
    {P : Type u} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    [T2Space N] [hSigmaCompactN : SigmaCompactSpace N]
    [T2Space P] [SigmaCompactSpace P]
    [IsManifold I 1 N] [IsManifold I ((∞ : WithTop ℕ∞) + 1) N]
    [IsManifold I 1 P] [IsManifold I 2 P] [IsManifold I ((∞ : WithTop ℕ∞) + 1) P]
    (Φ : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    (Φ' : PartialDiffeomorph I I N P (∞ : WithTop ℕ∞))
    {U₁ : Opens M} (hU₁ : (U₁ : Set M) ⊆ Φ.source)
    {K₂ : Opens N} (hK₂ : (K₂ : Set N) ⊆ Φ'.source)
    (himg : (Φ : M → N) '' (U₁ : Set M) ⊆ (K₂ : Set N))
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ (U₁ : Set M))
    {c0 cov c0' cov' q e1 c0'' cov'' : Real} {p : Nat}
    (hc0'_half : c0' ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq_c0 : c0' / (1 - c0') ≤ q) (hq_cov : cov' ≤ q)
    (he1_0 : 0 ≤ e1) (he1_c0 : c0 ≤ e1) (he1_cov : cov ≤ e1)
    (C : Real) (hC0 : 0 ≤ C)
    (hc0_out : c0' + c0 * (1 + q) ≤ c0'')
    (hcov_out : q + e1 * C ≤ cov'')
    (hC : ∀ {M' : Type u} [TopologicalSpace M'] [ChartedSpace H M']
      [T2Space M'] [IsManifold I ∞ M'] [SigmaCompactSpace M']
      [IsManifold I 1 M'] [IsManifold I 2 M']
      [IsManifold I ((∞ : WithTop ℕ∞) + 1) M']
      {u : Set M'}, IsOpen u →
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M')
        (δ₀ δ₁ : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := M') (n := (∞ : WithTop ℕ∞)) 2)
        (eps0 eps1 : Real), 0 ≤ eps0 → eps0 ≤ 1 → 0 ≤ eps1 →
        (∀ x ∈ u, ∀ v : TangentSpace I x,
          (1 + eps0)⁻¹ * g₁.inner x v v ≤ g₀.inner x v v ∧
            g₀.inner x v v ≤ (1 + eps0) * g₁.inner x v v) →
        (∀ x ∈ u, ∀ j, 1 ≤ j → j ≤ p →
          Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x (2 + j)
            (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) g₁ 2
              (MetricCompatibility.Tensor.metricTensorField (I := I) g₀) j x)) ≤ eps0) →
        (∀ x ∈ u, ∀ r, 0 < r → r ≤ p →
          Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₀ x (2 + r)
            (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) g₀ 2 δ₀ r x)) ≤ eps0) →
        (∀ x ∈ u, ∀ k, k ≤ p →
          Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x (2 + k)
            (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) g₁ 2 δ₁ k x)) ≤ eps1) →
        ∀ x ∈ u, ∀ r, 0 < r → r ≤ p →
          Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₀ x (2 + r)
            (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) g₀ 2
              (δ₀ + δ₁ : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
                (I := I) (M := M') (n := (∞ : WithTop ℕ∞)) 2) r x)) ≤ eps0 + eps1 * C)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (h' : SmoothRiemannianMetric I P)
    (D₁ : PartialDiffeomorphMetricApproximationBounds (I := I) (U₁ : Set M) c0 cov p Φ g h)
    (D₂ : PartialDiffeomorphMetricApproximationBounds (I := I) (K₂ : Set N) c0' cov' p Φ' h h') :
    MapMetricApproximationBoundsOn (I := I)
      ((_root_.PartialDiffeomorph.trans (I := I) Φ Φ' : M → P) '' K)
      c0'' cov'' p
      ((_root_.PartialDiffeomorph.trans (I := I) Φ Φ').symm : P → M) h' g := by
  let _ := hSigmaCompactN
  classical
  set Ψ := _root_.PartialDiffeomorph.trans (I := I) Φ Φ' with hΨdef
  have hsrcU : (U₁ : Set M) ⊆ Ψ.source := by
    intro y hy
    exact ⟨hU₁ hy, hK₂ (himg (Set.mem_image_of_mem _ hy))⟩
  have hKsrc : K ⊆ Ψ.source := fun y hy => hsrcU (hKU hy)
  haveI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let KG : Set M := Classical.choose (exists_compact_between hK U₁.2 hKU)
  have hKGspec := Classical.choose_spec (exists_compact_between hK U₁.2 hKU)
  have hKGcpt : IsCompact KG := hKGspec.1
  have hKKG : K ⊆ interior KG := hKGspec.2.1
  have hKGU : KG ⊆ (U₁ : Set M) := hKGspec.2.2
  set V : Opens M := ⟨interior KG, isOpen_interior⟩ with hVdef
  have hKV : K ⊆ (V : Set M) := hKKG
  have hVKG : (V : Set M) ⊆ KG := interior_subset
  have hΨcont : ContinuousOn (Ψ : M → P) KG :=
    Ψ.contMDiffOn_toFun.continuousOn.mono (fun y hy => hsrcU (hKGU hy))
  have hΨKG_compact : IsCompact ((Ψ : M → P) '' KG) := hKGcpt.image_of_continuousOn hΨcont
  have hΨKG_target : (Ψ : M → P) '' KG ⊆ Ψ.symm.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact Ψ.map_source' (hsrcU (hKGU hy))
  let pullRev := DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.exists_metric_tensor_field_eq_pullback_on_compact (I := I) Ψ.symm hΨKG_compact hΨKG_target g h'
  let Pr := Classical.choose pullRev
  let Gr := Classical.choose (Classical.choose_spec pullRev)
  have hPrspec := Classical.choose_spec (Classical.choose_spec pullRev)
  have hPGr : Pr = MetricCompatibility.Tensor.metricTensorField (I := I) Gr := hPrspec.1
  have hGrinner : ∀ y ∈ (Ψ : M → P) '' KG, ∀ v w : TangentSpace I y,
      Gr.inner y v w = g.inner ((Ψ.symm : P → M) y)
        (mfderiv I I (Ψ.symm : P → M) y v) (mfderiv I I (Ψ.symm : P → M) y w) :=
    hPrspec.2.1
  have hPrapply : ∀ y ∈ (Ψ : M → P) '' KG, ∀ v : Fin 2 → TangentSpace I y,
      Pr y v = g.inner ((Ψ.symm : P → M) y)
        (mfderiv I I (Ψ.symm : P → M) y (v 0))
        (mfderiv I I (Ψ.symm : P → M) y (v 1)) :=
    hPrspec.2.2
  have hKimg : (Ψ : M → P) '' K ⊆ (Ψ : M → P) '' KG :=
    Set.image_mono (fun y hy => hVKG (hKV hy))
  have hVsrc : (V : Set M) ⊆ Ψ.source := fun y hy => hsrcU (hKGU (hVKG hy))
  set VP : Opens P := ⟨(Ψ : M → P) '' (V : Set M), image_opens_isOpen (I := I) Ψ hVsrc⟩
    with hVPdef
  have hVPKG : (VP : Set P) ⊆ (Ψ : M → P) '' KG := Set.image_mono hVKG
  have hΨKG_target' : (Ψ : M → P) '' KG ⊆ Φ'.symm.source := by
    rintro _ ⟨y, hy, rfl⟩
    have : (Φ : M → N) y ∈ (K₂ : Set N) := himg (Set.mem_image_of_mem _ (hKGU hy))
    exact Φ'.map_source' (hK₂ this)
  let pullMid := DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.exists_metric_tensor_field_eq_pullback_on_compact (I := I) Φ'.symm hΨKG_compact hΨKG_target' h h'
  let P₂r := Classical.choose pullMid
  let G₂r := Classical.choose (Classical.choose_spec pullMid)
  have hP₂rspec := Classical.choose_spec (Classical.choose_spec pullMid)
  have hPG₂r : P₂r = MetricCompatibility.Tensor.metricTensorField (I := I) G₂r := hP₂rspec.1
  have hG₂rinner : ∀ y ∈ (Ψ : M → P) '' KG, ∀ v w : TangentSpace I y,
      G₂r.inner y v w = h.inner ((Φ'.symm : P → N) y)
        (mfderiv I I (Φ'.symm : P → N) y v)
        (mfderiv I I (Φ'.symm : P → N) y w) :=
    hP₂rspec.2.1
  have hP₂rapply : ∀ y ∈ (Ψ : M → P) '' KG, ∀ v : Fin 2 → TangentSpace I y,
      P₂r y v = h.inner ((Φ'.symm : P → N) y)
        (mfderiv I I (Φ'.symm : P → N) y (v 0))
        (mfderiv I I (Φ'.symm : P → N) y (v 1)) :=
    hP₂rspec.2.2
  set δ₀r := D₂.reverse.pullback - MetricCompatibility.Tensor.metricTensorField (I := I) h'
    with hδ₀rdef
  set δ₁r := Pr - P₂r with hδ₁rdef
  set δN₁r := D₁.reverse.pullback - MetricCompatibility.Tensor.metricTensorField (I := I) h
    with hδN₁rdef
  have hVPimgK₂ : ∀ y ∈ (VP : Set P), (Φ'.symm : P → N) y ∈ (K₂ : Set N) ∧
      (Φ'.symm : P → N) y ∈ (Φ : M → N) '' (U₁ : Set M) ∧ y ∈ Φ'.target := by
    rintro y ⟨m, hm, rfl⟩
    have hmU : m ∈ (U₁ : Set M) := hKGU (hVKG hm)
    have hΦm : (Φ : M → N) m ∈ (K₂ : Set N) := himg (Set.mem_image_of_mem _ hmU)
    have hyt : ((Ψ : M → P) m) ∈ Φ'.target := by
      have : (Ψ : M → P) m = (Φ' : N → P) ((Φ : M → N) m) := rfl
      rw [this]
      exact Φ'.map_source' (hK₂ hΦm)
    have hsymm : (Φ'.symm : P → N) ((Ψ : M → P) m) = (Φ : M → N) m := by
      have : (Ψ : M → P) m = (Φ' : N → P) ((Φ : M → N) m) := rfl
      rw [this]
      exact Φ'.left_inv' (hK₂ hΦm)
    refine ⟨?_, ?_, hyt⟩
    · rw [hsymm]; exact hΦm
    · rw [hsymm]; exact Set.mem_image_of_mem _ hmU
  have hc0Tr : ∀ y ∈ (VP : Set P),
      DifferentialGeometry.Geometry.Metric.Convergence.metricTensorErrorNorm (I := I) P₂r h' y ≤ c0' := by
    intro y hyVP
    obtain ⟨hyK₂, hyU₁image, hyt⟩ := hVPimgK₂ y hyVP
    have hyKG : y ∈ (Ψ : M → P) '' KG := hVPKG hyVP
    have hyΦ'K₂ : y ∈ (Φ' : N → P) '' (K₂ : Set N) := by
      refine ⟨(Φ'.symm : P → N) y, hyK₂, ?_⟩
      exact Φ'.right_inv' hyt
    have hval : P₂r y = D₂.reverse.pullback y := by
      apply TensorField.tensor0SSpace_ext (I := I) 2 y
      intro w
      change TensorField.Tensor0SSpace.eval (P₂r y) w =
        TensorField.Tensor0SSpace.eval (D₂.reverse.pullback y) w
      have hp := hP₂rapply y hyKG w
      change TensorField.Tensor0SSpace.eval (P₂r y) w = _ at hp
      have hd := D₂.reverse.pullback_apply y hyΦ'K₂ w
      change TensorField.Tensor0SSpace.eval (D₂.reverse.pullback y) w = _ at hd
      exact hp.trans hd.symm
    unfold DifferentialGeometry.Geometry.Metric.Convergence.metricTensorErrorNorm
    rw [hval]
    exact D₂.reverse.c0_small y hyΦ'K₂
  have hG₂rc0 : ∀ y ∈ (VP : Set P), DifferentialGeometry.Geometry.Metric.Convergence.metricTensorErrorNorm (I := I)
      (MetricCompatibility.Tensor.metricTensorField (I := I) G₂r) h' y ≤ c0' := by
    intro y hy
    rw [← hPG₂r]
    exact hc0Tr y hy
  have hEqG₂r := DifferentialGeometry.Geometry.Metric.Convergence.inner_bounds_of_metricTensorErrorNorm_le (I := I) G₂r h' hG₂rc0
  have hchainr : ∀ y ∈ (VP : Set P), ∀ v : TangentSpace I y,
      mfderiv I I (Ψ.symm : P → M) y v
        = mfderiv I I (Φ.symm : N → M) ((Φ'.symm : P → N) y)
            (mfderiv I I (Φ'.symm : P → N) y v) := by
    intro y hyVP v
    obtain ⟨hyK₂, hyU₁image, hyt⟩ := hVPimgK₂ y hyVP
    have hΦ'sd : MDifferentiableAt I I (Φ'.symm : P → N) y :=
      (Φ'.symm.contMDiffOn_toFun.contMDiffAt
        (Φ'.symm.open_source.mem_nhds hyt)).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hΦst : (Φ'.symm : P → N) y ∈ Φ.target := by
      obtain ⟨m, hmU, hmeq⟩ := hyU₁image
      rw [← hmeq]
      exact Φ.map_source' (hU₁ hmU)
    have hΦsd : MDifferentiableAt I I (Φ.symm : N → M) ((Φ'.symm : P → N) y) :=
      (Φ.symm.contMDiffOn_toFun.contMDiffAt
        (Φ.symm.open_source.mem_nhds hΦst)).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have h := mfderiv_comp y hΦsd hΦ'sd
    have happ := DFunLike.congr_fun h v
    have hfun : (Ψ.symm : P → M) =
        (Φ.symm : N → M) ∘ (Φ'.symm : P → N) := by
      rw [hΨdef]
      rfl
    rw [hfun]
    simpa [ContinuousLinearMap.comp_apply] using happ
  have hδ₁rpt : ∀ y ∈ (VP : Set P), ∀ v : Fin 2 → TangentSpace I y,
      δ₁r y v = δN₁r ((Φ'.symm : P → N) y)
        (fun q => mfderiv I I (Φ'.symm : P → N) y (v q)) := by
    intro y hyVP v
    obtain ⟨hyK₂, hyU₁image, hyt⟩ := hVPimgK₂ y hyVP
    have hyKG : y ∈ (Ψ : M → P) '' KG := hVPKG hyVP
    have hL : δ₁r y v = Pr y v - P₂r y v := by
      simp [hδ₁rdef, ContMDiffSection.coe_sub, Pi.sub_apply]
    have hR : δN₁r ((Φ'.symm : P → N) y)
        (fun q => mfderiv I I (Φ'.symm : P → N) y (v q))
        = D₁.reverse.pullback ((Φ'.symm : P → N) y)
            (fun q => mfderiv I I (Φ'.symm : P → N) y (v q))
          - MetricCompatibility.Tensor.metricTensorField (I := I) h ((Φ'.symm : P → N) y)
              (fun q => mfderiv I I (Φ'.symm : P → N) y (v q)) := by
      simp [hδN₁rdef, ContMDiffSection.coe_sub, Pi.sub_apply]
    rw [hL, hR, hPrapply y hyKG v, hP₂rapply y hyKG v,
      D₁.reverse.pullback_apply ((Φ'.symm : P → N) y) hyU₁image
        (fun q => mfderiv I I (Φ'.symm : P → N) y (v q)),
      MetricCompatibility.Tensor.metricTensorField_apply]
    rw [hchainr y hyVP (v 0), hchainr y hyVP (v 1)]
    rfl
  have hG₂rV : ∀ y ∈ (VP : Set P), ∀ v w : TangentSpace I y,
      G₂r.inner y v w = h.inner ((Φ'.symm : P → N) y)
        (mfderiv I I (Φ'.symm : P → N) y v)
        (mfderiv I I (Φ'.symm : P → N) y w) :=
    fun y hy v w => hG₂rinner y (hVPKG hy) v w
  haveI : SecondCountableTopology H := I.secondCountableTopology
  haveI : LocallyCompactSpace P := Manifold.locallyCompact_of_finiteDimensional I
  haveI := ChartedSpace.secondCountable_of_sigmaCompact H P
  haveI : LocallyCompactSpace (VP : Set P) := VP.2.locallyCompactSpace
  haveI : SigmaCompactSpace (VP : Set P) := inferInstance
  haveI : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional I
  haveI := ChartedSpace.secondCountable_of_sigmaCompact H N
  haveI : LocallyCompactSpace ((Φ'.symm : P → N) '' (VP : Set P) : Set N) :=
    (image_opens_isOpen (I := I) Φ'.symm
      (fun y hy => (hVPimgK₂ y hy).2.2)).locallyCompactSpace
  haveI : SigmaCompactSpace ((Φ'.symm : P → N) '' (VP : Set P) : Set N) := inferInstance
  have hδ₁rtow : ∀ (hNVP : Nonempty VP) (a : ℕ) (y : P) (hy : y ∈ (VP : Set P)),
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) a δ₁r G₂r G₂r y
        = DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) a δN₁r h h ((Φ'.symm : P → N) y) := by
    intro hNVP a y hy
    exact DifferentialGeometry.Geometry.Metric.Pullback.tensor02_cov_deriv_norm_with_eq_of_partial_diffeomorph (I := I) Φ'.symm (V := VP)
      (fun z hz => (hVPimgK₂ z hz).2.2) h δN₁r δ₁r G₂r hδ₁rpt hG₂rV a y hy
  have hgptr : ∀ y ∈ (VP : Set P), ∀ v : Fin 2 → TangentSpace I y,
      MetricCompatibility.Tensor.metricTensorField (I := I) h' y v
        = D₂.forward.pullback ((Φ'.symm : P → N) y)
            (fun q => mfderiv I I (Φ'.symm : P → N) y (v q)) := by
    intro y hyVP v
    obtain ⟨hyK₂, hyU₁image, hyt⟩ := hVPimgK₂ y hyVP
    have hfg : (Φ' : N → P) ∘ (Φ'.symm : P → N) =ᶠ[nhds y] id := by
      filter_upwards [Φ'.open_target.mem_nhds hyt] with z hz
      exact Φ'.right_inv' hz
    have hΦ'sd : MDifferentiableAt I I (Φ'.symm : P → N) y :=
      (Φ'.symm.contMDiffOn_toFun.contMDiffAt
        (Φ'.symm.open_source.mem_nhds hyt)).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hΦ'd : MDifferentiableAt I I (Φ' : N → P) ((Φ'.symm : P → N) y) :=
      (Φ'.contMDiffOn_toFun.contMDiffAt
        (Φ'.open_source.mem_nhds (Φ'.map_target' hyt))).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hcomp : (mfderiv I I (Φ' : N → P) ((Φ'.symm : P → N) y)).comp
        (mfderiv I I (Φ'.symm : P → N) y) = ContinuousLinearMap.id ℝ (TangentSpace I y) := by
      rw [← mfderiv_comp y hΦ'd hΦ'sd, hfg.mfderiv_eq]
      exact mfderiv_id
    have happ : ∀ w : TangentSpace I y,
        mfderiv I I (Φ' : N → P) ((Φ'.symm : P → N) y)
          (mfderiv I I (Φ'.symm : P → N) y w) = w := by
      intro w
      have hw := DFunLike.congr_fun hcomp w
      change mfderiv I I (Φ' : N → P) ((Φ'.symm : P → N) y)
          (mfderiv I I (Φ'.symm : P → N) y w) =
        (ContinuousLinearMap.id ℝ (TangentSpace I y)) w
      exact hw
    rw [D₂.forward.pullback_apply ((Φ'.symm : P → N) y) hyK₂
        (fun q => mfderiv I I (Φ'.symm : P → N) y (v q))]
    rw [MetricCompatibility.Tensor.metricTensorField_apply]
    have hr : (Φ' : N → P) ((Φ'.symm : P → N) y) = y := Φ'.right_inv' hyt
    rw [happ (v 0), happ (v 1), hr]
  have hgKrtow : ∀ (hNVP : Nonempty VP) (a : ℕ) (y : P) (hy : y ∈ (VP : Set P)),
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) a
          (MetricCompatibility.Tensor.metricTensorField (I := I) h') G₂r G₂r y
        = DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) a D₂.forward.pullback h h
            ((Φ'.symm : P → N) y) := by
    intro hNVP a y hy
    exact DifferentialGeometry.Geometry.Metric.Pullback.tensor02_cov_deriv_norm_with_eq_of_partial_diffeomorph (I := I) Φ'.symm (V := VP)
      (fun z hz => (hVPimgK₂ z hz).2.2) h D₂.forward.pullback
      (MetricCompatibility.Tensor.metricTensorField (I := I) h') G₂r hgptr hG₂rV a y hy
  have hc0'_nonneg : 0 ≤ c0' := D₂.forward.c0_nonneg
  have hc0_nonneg : 0 ≤ c0 := D₁.forward.c0_nonneg
  have hequivF5r : ∀ y ∈ (VP : Set P), ∀ v : TangentSpace I y,
      (1 + q)⁻¹ * G₂r.inner y v v ≤ h'.inner y v v ∧
        h'.inner y v v ≤ (1 + q) * G₂r.inner y v v := by
    intro y hy v
    exact MetricApproximation.Composition.metric_equiv_of_div_one_sub_le hc0'_half hq0 hq_c0
      (DifferentialGeometry.metric_inner_self_nonneg (I := I) h' y v) (hEqG₂r y hy v)
  have hδ₀rF5 : ∀ y ∈ (VP : Set P), ∀ r : ℕ, 0 < r → r ≤ p →
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) h' y (2 + r)
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) h' 2 δ₀r r y)) ≤ q := by
    intro y hyVP r hr0 hrp
    obtain ⟨hyK₂, hyU₁image, hyt⟩ := hVPimgK₂ y hyVP
    have hyΦ'K₂ : y ∈ (Φ' : N → P) '' (K₂ : Set N) :=
      ⟨(Φ'.symm : P → N) y, hyK₂, Φ'.right_inv' hyt⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hsub := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov_sub (I := I) h' 2 D₂.reverse.pullback
      (MetricCompatibility.Tensor.metricTensorField (I := I) h') (r' + 1)
    rw [hδ₀rdef, hsub, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov_metric_zero, sub_zero]
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) h' y
    have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
      (I := I) h' basis hON
    rw [← DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.tensor02CovDerivNormWith_eq_iterCov (I := I) D₂.reverse.pullback h' (r' + 1) basis hinv]
    calc DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) (r' + 1) D₂.reverse.pullback h' h' y
        ≤ cov' := D₂.reverse.cov_small (r' + 1) (by omega) hrp y hyΦ'K₂
      _ ≤ q := hq_cov
  have hgKrF5 : ∀ (hNVP : Nonempty VP), ∀ y ∈ (VP : Set P), ∀ j : ℕ, 1 ≤ j → j ≤ p →
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) G₂r y (2 + j)
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) G₂r 2 (MetricCompatibility.Tensor.metricTensorField (I := I) h') j y))
        ≤ q := by
    intro hNVP y hyVP j hj1 hjp
    obtain ⟨hyK₂, _, _⟩ := hVPimgK₂ y hyVP
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) G₂r y
    have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
      (I := I) G₂r basis hON
    rw [← DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.tensor02CovDerivNormWith_eq_iterCov (I := I)
      (MetricCompatibility.Tensor.metricTensorField (I := I) h') G₂r j basis hinv]
    rw [hgKrtow hNVP j y hyVP]
    calc DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) j D₂.forward.pullback h h
          ((Φ'.symm : P → N) y)
        ≤ cov' := D₂.forward.cov_small j hj1 hjp ((Φ'.symm : P → N) y) hyK₂
      _ ≤ q := hq_cov
  have hδ₁rF5 : ∀ (hNVP : Nonempty VP), ∀ y ∈ (VP : Set P), ∀ k : ℕ, k ≤ p →
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) G₂r y (2 + k)
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) G₂r 2 δ₁r k y)) ≤ e1 := by
    intro hNVP y hyVP k hkp
    obtain ⟨hyK₂, hyU₁image, hyt⟩ := hVPimgK₂ y hyVP
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) G₂r y
    have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
      (I := I) G₂r basis hON
    rw [← DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.tensor02CovDerivNormWith_eq_iterCov (I := I) δ₁r G₂r k basis hinv]
    rw [hδ₁rtow hNVP k y hyVP]
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · subst hk0
      have hc0 := D₁.reverse.c0_small ((Φ'.symm : P → N) y) hyU₁image
      calc DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) 0 δN₁r h h ((Φ'.symm : P → N) y)
          = DifferentialGeometry.Geometry.Metric.Convergence.metricTensorErrorNorm (I := I) D₁.reverse.pullback h
              ((Φ'.symm : P → N) y) := by
            unfold DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith DifferentialGeometry.Geometry.Metric.Convergence.metricTensorErrorNorm
            congr 1
        _ ≤ c0 := hc0
        _ ≤ e1 := he1_c0
    · calc DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) k δN₁r h h ((Φ'.symm : P → N) y)
          = DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) k D₁.reverse.pullback h h
              ((Φ'.symm : P → N) y) := by
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            have hfield : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDeriv (I := I) δN₁r h (k' + 1)
                = DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDeriv (I := I) D₁.reverse.pullback h (k' + 1) := by
              rw [hδN₁rdef, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_sub,
                DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.covDerivOfField_eq_iterCov (I := I) h
                  (MetricCompatibility.Tensor.metricTensorField (I := I) h) (k' + 1),
                DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov_metric_zero]
              simp
            unfold DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith
            rw [hfield]
        _ ≤ cov := D₁.reverse.cov_small k hk1 hkp ((Φ'.symm : P → N) y) hyU₁image
        _ ≤ e1 := he1_cov
  have hCpr := hC (M' := P) (u := (VP : Set P)) VP.2 h' G₂r
    δ₀r δ₁r q e1 hq0 hq1 he1_0
    hequivF5r
    (fun y hy j hj1 hjp => hgKrF5 ⟨⟨y, hy⟩⟩ y hy j hj1 hjp)
    hδ₀rF5
    (fun y hy k hkp => hδ₁rF5 ⟨⟨y, hy⟩⟩ y hy k hkp)
  have hgermzr : ∀ (a : ℕ) (y : P), y ∈ (VP : Set P) →
      ∀ slots : Fin (a + 2) → TangentSpace I y,
      TensorField.Tensor0SSpace.eval
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField (I := I) h' (P₂r - D₂.reverse.pullback) a y) slots = 0 := by
    intro a y hyVP slots
    have : Nonempty VP := ⟨⟨y, hyVP⟩⟩
    have hA0 : ∀ (q : VP) (w : Fin 2 → TangentSpace I q),
        (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
          (I := I) (M := VP) (n := (∞ : WithTop ℕ∞)) 2) q w
          = (P₂r - D₂.reverse.pullback) (q : P) w := by
      intro q w
      obtain ⟨hqK₂, _, hqt⟩ := hVPimgK₂ (q : P) q.2
      have hqΦ'K₂ : (q : P) ∈ (Φ' : N → P) '' (K₂ : Set N) :=
        ⟨(Φ'.symm : P → N) q, hqK₂, Φ'.right_inv' hqt⟩
      have hv : P₂r (q : P) w = D₂.reverse.pullback (q : P) w := by
        rw [hP₂rapply _ (hVPKG q.2) w,
          D₂.reverse.pullback_apply _ hqΦ'K₂ w]
      with_unfolding_all
        change 0 = P₂r (q : P) w - D₂.reverse.pullback (q : P) w
        exact (sub_eq_zero.mpr hv).symm
    have hres := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_restrictOpen (I := I) h' VP
      (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := VP) (n := (∞ : WithTop ℕ∞)) 2)
      (P₂r - D₂.reverse.pullback) hA0 a ⟨y, hyVP⟩ slots
    change TensorField.Tensor0SSpace.eval
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField (I := I) (h'.restrictOpen (I := I) VP)
          (0 : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
            (I := I) (M := VP) (n := (∞ : WithTop ℕ∞)) 2) a ⟨y, hyVP⟩) slots =
      TensorField.Tensor0SSpace.eval
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField (I := I) h' (P₂r - D₂.reverse.pullback) a y) slots at hres
    rw [← hres, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_zero_tensor]
    exact TensorField.Tensor0SSpace.eval_zero slots
  have hcovPr : ∀ a : ℕ, 1 ≤ a → a ≤ p → ∀ y ∈ (Ψ : M → P) '' K,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) a Pr h' h' y ≤ q + e1 * C := by
    intro a ha1 hap y hyK
    have hyVP : y ∈ (VP : Set P) := by
      obtain ⟨m, hm, rfl⟩ := hyK
      exact ⟨m, hKV hm, rfl⟩
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have hgermzrI : ∀ slots : Fin (2 + (a' + 1)) → TangentSpace I y,
        TensorField.Tensor0SSpace.eval
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) h' 2 (P₂r - D₂.reverse.pullback) (a' + 1) y) slots = 0 := by
      intro slots
      have hfe := DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.covDerivOfField_eq_iterCov (I := I) h'
        (P₂r - D₂.reverse.pullback) (a' + 1)
      have hx1 := DFunLike.congr_fun hfe y
      have hx2 := DFunLike.congr_fun hx1
        (fun q => slots ((DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.acEquiv (a' + 1)).symm q))
      change _ = (ContinuousMultilinearMap.domDomCongr
        (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.acEquiv (a' + 1)) _) _ at hx2
      rw [ContinuousMultilinearMap.domDomCongr_apply] at hx2
      have hslots : (fun q => slots ((DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.acEquiv (a' + 1)).symm
          ((DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.acEquiv (a' + 1)) q))) = slots := by
        funext q
        rw [Equiv.symm_apply_apply]
      rw [hslots] at hx2
      exact hx2.symm.trans (hgermzr (a' + 1) y hyVP _)
    have hdecI : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) h' 2 Pr (a' + 1) y
        = DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) h' 2 (δ₀r + δ₁r) (a' + 1) y := by
      have hsplit : (δ₀r + δ₁r : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E)
          (H := H) (I := I) (M := P) (n := (∞ : WithTop ℕ∞)) 2)
          = (Pr - MetricCompatibility.Tensor.metricTensorField (I := I) h')
            - (P₂r - D₂.reverse.pullback) := by
        rw [hδ₀rdef, hδ₁rdef]
        exact MetricApproximation.Composition.add_sub_add_sub_eq_sub_sub _ _ _ _
      apply TensorField.tensor0SSpace_ext (I := I) (2 + (a' + 1)) y
      intro slots
      change TensorField.Tensor0SSpace.eval
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) h' 2 Pr (a' + 1) y) slots =
        TensorField.Tensor0SSpace.eval
          (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) h' 2 (δ₀r + δ₁r) (a' + 1) y) slots
      rw [hsplit, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov_sub, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov_sub, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov_metric_zero, sub_zero]
      simp only [ContMDiffSection.coe_sub, Pi.sub_apply]
      rw [TensorField.Tensor0SSpace.eval_sub, hgermzrI slots, sub_zero]
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) h' y
    have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
      (I := I) h' basis hON
    rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.tensor02CovDerivNormWith_eq_iterCov (I := I) Pr h' (a' + 1) basis hinv, hdecI]
    exact hCpr y hyVP (a' + 1) (by omega) hap
  have hc0Pr : ∀ y ∈ (Ψ : M → P) '' K,
      DifferentialGeometry.Geometry.Metric.Convergence.metricTensorErrorNorm (I := I) Pr h' y ≤ c0' + c0 * (1 + q) := by
    intro y hyK
    have hyVP : y ∈ (VP : Set P) := by
      obtain ⟨m, hm, rfl⟩ := hyK
      exact ⟨m, hKV hm, rfl⟩
    obtain ⟨hyK₂, _, hyt⟩ := hVPimgK₂ y hyVP
    have hyΦ'K₂ : y ∈ (Φ' : N → P) '' (K₂ : Set N) :=
      ⟨(Φ'.symm : P → N) y, hyK₂, Φ'.right_inv' hyt⟩
    have h3 : P₂r y = D₂.reverse.pullback y := by
      apply TensorField.tensor0SSpace_ext (I := I) 2 y
      intro w
      change TensorField.Tensor0SSpace.eval (P₂r y) w =
        TensorField.Tensor0SSpace.eval (D₂.reverse.pullback y) w
      have hp := hP₂rapply _ (hVPKG hyVP) w
      change TensorField.Tensor0SSpace.eval (P₂r y) w = _ at hp
      have hd := D₂.reverse.pullback_apply _ hyΦ'K₂ w
      change TensorField.Tensor0SSpace.eval (D₂.reverse.pullback y) w = _ at hd
      exact hp.trans hd.symm
    have hval : Pr y - MetricCompatibility.Tensor.metricTensorField (I := I) h' y
        = δ₀r y + δ₁r y := by
      simp only [hδ₀rdef, hδ₁rdef, ContMDiffSection.coe_sub, Pi.sub_apply]
      rw [← h3]
      exact MetricApproximation.Composition.sub_eq_sub_add_sub _ _ _
    unfold DifferentialGeometry.Geometry.Metric.Convergence.metricTensorErrorNorm
    rw [hval]
    obtain ⟨basis, hON⟩ :=
      DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) h' y
    have hinv := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
      (I := I) h' basis hON
    have htri := DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.sqrt_normSq0S_add_le (I := I) h' (δ₀r y) (δ₁r y) basis hinv
    have ht0 : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) h' y 2 (δ₀r y)) ≤ c0' := by
      have hc := D₂.reverse.c0_small y hyΦ'K₂
      unfold DifferentialGeometry.Geometry.Metric.Convergence.metricTensorErrorNorm at hc
      have h1 : δ₀r y = D₂.reverse.pullback y
          - MetricCompatibility.Tensor.metricTensorField (I := I) h' y := by
        simp [hδ₀rdef, ContMDiffSection.coe_sub, Pi.sub_apply]
      rw [h1]
      exact hc
    have ht1 : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) h' y 2 (δ₁r y))
        ≤ (1 + q) * c0 := by
      have hMUE : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) (VP : Set P) G₂r h' (1 + q) :=
        ⟨by linarith, fun z hz v => hequivF5r z hz v⟩
      have hcompn := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn.sqrt_normSq0S_le (I := I) hMUE hyVP (δ₁r y)
      have hG₂δ : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) G₂r y 2 (δ₁r y)) ≤ c0 := by
        change DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) 0 δ₁r G₂r G₂r y ≤ c0
        rw [hδ₁rtow ⟨⟨y, hyVP⟩⟩ 0 y hyVP]
        have hc := D₁.reverse.c0_small ((Φ'.symm : P → N) y) (hVPimgK₂ y hyVP).2.1
        calc DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith (I := I) 0 δN₁r h h ((Φ'.symm : P → N) y)
            = DifferentialGeometry.Geometry.Metric.Convergence.metricTensorErrorNorm (I := I) D₁.reverse.pullback h
                ((Φ'.symm : P → N) y) := by
              unfold DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith DifferentialGeometry.Geometry.Metric.Convergence.metricTensorErrorNorm
              congr 1
          _ ≤ c0 := hc
      have hsq : Real.sqrt ((1 + q) ^ 2) = 1 + q := by
        rw [Real.sqrt_sq (by linarith)]
      calc Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) h' y 2 (δ₁r y))
          ≤ Real.sqrt ((1 + q) ^ 2)
            * Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) G₂r y 2 (δ₁r y)) := hcompn
        _ = (1 + q) * Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) G₂r y 2 (δ₁r y)) := by
            rw [hsq]
        _ ≤ (1 + q) * c0 := mul_le_mul_of_nonneg_left hG₂δ (by linarith)
    calc Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) h' y 2 (δ₀r y + δ₁r y))
        ≤ Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) h' y 2 (δ₀r y))
          + Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) h' y 2 (δ₁r y)) := htri
      _ ≤ c0' + (1 + q) * c0 := add_le_add ht0 ht1
      _ = c0' + c0 * (1 + q) := by ring
  have hc0''0 : 0 ≤ c0'' := by
    have hbase : 0 ≤ c0' + c0 * (1 + q) := by
      exact add_nonneg hc0'_nonneg (mul_nonneg hc0_nonneg (by linarith))
    exact le_trans hbase hc0_out
  have hcov''0 : 0 ≤ cov'' := by
    have hbase : 0 ≤ q + e1 * C := add_nonneg hq0 (mul_nonneg he1_0 hC0)
    exact le_trans hbase hcov_out
  exact
    { c0_nonneg := hc0''0
      cov_nonneg := hcov''0
      smoothOn := Ψ.symm.contMDiffOn_toFun.mono
        (fun y hy => hΨKG_target (hKimg hy))
      pullback := Pr
      pullback_apply := fun y hy v => hPrapply y (hKimg hy) v
      c0_small := fun y hy => le_trans (hc0Pr y hy) hc0_out
      cov_small := fun a h1 h2 y hy => le_trans (hcovPr a h1 h2 y hy) hcov_out }

end Composition


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.PartialDiffeomorphMetricApproximationBounds
