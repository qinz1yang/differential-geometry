module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.ModelWindow
public import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
public import DifferentialGeometry.Geometry.Neck.StandardCap.NormalizedInsertionNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.QuotientCollapse
public import DifferentialGeometry.Geometry.Curvature.Bounds.ReferenceCurvatureBounds
public import DifferentialGeometry.Geometry.Curvature.EmbeddingCurvatureJets
public import DifferentialGeometry.Topology.Manifold.LocalCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.NormalizedInsertionPinching
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

noncomputable section

section
open DifferentialGeometry.Geometry.Neck.StandardCap
open Bundle Manifold Set Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Tensor
open DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology BigOperators ENNReal
namespace DifferentialGeometry.RicciFlow.StandardCap

theorem exists_normalizedDatum_insertedMetric_cap_derivative_bounds :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧ ∀ (A : ℝ) (hA : 0 < A) (m : ℕ),
      ∃ δ₀ > 0, δ₀ < 1 / 2 ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
        ∃ hAB : 2 * A < δ⁻¹, ∀ k : ℕ, m + 2 ≤ k →
          ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
            [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
            [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
            [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
            ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k)
              (q : insertionBall δ⁻¹), ‖(q : InsertionQuotient.E3)‖ ≤ transitionEnd →
              let G := insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric
              (∀ j ≤ m, Real.sqrt (normSq0S G q (4 + j) (iterCov G 4 (metricRm04 G) j q)) ≤ C j) ∧
                |metricScalarAt G q| ≤ C 0 := by
  choose K hK hKb using fun j : ℕ =>
    exists_pos_bound_intrinsic_curvature_derivative_of_metric_jets_on_opens
      j (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  let C : ℕ → ℝ := fun j => 1 + 9 * K j
  have hC (j : ℕ) : 0 < C j := by dsimp only [C]; linarith [hK j]
  refine ⟨C, hC, ?_⟩
  intro A hA m
  obtain ⟨δ₀, hδ₀, hhalf, hmod⟩ := DifferentialGeometry.Geometry.Neck.StandardCap.exists_normalizedDatum_insertedMetric_ball_error_lt
    A hA 0 le_rfl (m + 2) (1 / 2) (by norm_num)
  refine ⟨δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hδle
  obtain ⟨hAB, _hfit, herror⟩ := hmod δ hδ hδle
  refine ⟨hAB, ?_⟩
  intro k hmk E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d q hq
  dsimp only
  let G := insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric
  let G₀ := StandardCap.metric.restrictOpen (insertionBall δ⁻¹)
  have he := herror k hmk g x₀ d
  have hq' : q ∈ {q : insertionBall δ⁻¹ | ‖(q : InsertionQuotient.E3)‖ ≤ transitionEnd + 0} := by simpa using hq
  have hj (s : ℕ) (hs : s ≤ m + 2) : metricDerivNorm s G G₀ G₀ q ≤ 1 / 2 :=
    (metricDerivNorm_lt_of_sup_lt _ _ _ _ _ he hs hq').le
  have hl (v : TangentSpace (𝓡 3) q) : (1 / 2 : ℝ) * G₀.inner q v v ≤ G.inner q v v := by
    have h := (inner_bounds_of_metricDerivNorm_le G₀ G q (hj 0 (by omega)) v).1
    norm_num at h ⊢
    exact h
  have hraw (j : ℕ) (hjm : j ≤ m) :
      Real.sqrt (normSq0S G q (4 + j) (iterCov G 4 (metricRm04 G) j q)) ≤ K j :=
    hKb j (insertionBall δ⁻¹) G q hl (fun s hs => hj s (by omega))
  constructor
  · intro j hjm
    exact (hraw j hjm).trans (by dsimp only [C]; linarith [hK j])
  · have hs : |metricScalarAt G q| ≤
        9 * Real.sqrt (normSq0S G q 4 (metricRm04 G q)) := by
      have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) q) = 3 := by
        change Module.finrank ℝ InsertionQuotient.E3 = 3
        simp
      change |metricScalarAt G q| ≤ 9 * Real.sqrt (normSq0S G q 4 (metricRm04At G q))
      simpa only [hdim, Nat.cast_ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num] using scalar_abs_le_rm G q
    have hb := hraw 0 (Nat.zero_le _)
    change Real.sqrt (normSq0S G q 4 (metricRm04 G q)) ≤ K 0 at hb
    change |metricScalarAt G q| ≤ 1 + 9 * K 0
    linarith only [hs, hb]

private theorem inverse_scale_curvature_norm (U : Opens InsertionQuotient.E3)
    (G : SmoothRiemannianMetric (𝓡 3) U) (Q : ℝ) (hQ : 0 < Q) (j : ℕ) (q : U) :
    Real.sqrt (normSq0S (scaleMetric Q⁻¹ (inv_pos.mpr hQ) G) q (4 + j)
      (iterCov (scaleMetric Q⁻¹ (inv_pos.mpr hQ) G) 4
        (metricRm04 (scaleMetric Q⁻¹ (inv_pos.mpr hQ) G)) j q)) =
      Q ^ (1 + (j : ℝ) / 2) * Real.sqrt (normSq0S G q (4 + j) (iterCov G 4 (metricRm04 G) j q)) := by
  have h := sqrt_normSq0S_iterCov_metricRm04_scaleMetric_sq G (Real.sqrt Q)⁻¹
    (inv_pos.mpr (Real.sqrt_pos.mpr hQ)) j q
  have hscale : ((Real.sqrt Q)⁻¹) ^ 2 = Q⁻¹ := by rw [inv_pow, Real.sq_sqrt hQ.le]
  have hpow : (Real.sqrt Q) ^ (2 + j) = Q ^ (1 + (j : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hQ.le]
    congr 1
    push_cast
    ring
  have hg : scaleMetric ((Real.sqrt Q)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hQ))) G =
      scaleMetric Q⁻¹ (inv_pos.mpr hQ) G := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [scaleMetric_inner, hscale]
  rw [hg, inv_inv, hpow] at h
  exact h

theorem exists_normalizedDatum_physicalInsertedMetric_cap_derivative_bounds :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧ ∀ (A : ℝ) (hA : 0 < A) (m : ℕ),
      ∃ δ₀ > 0, δ₀ < 1 / 2 ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
        ∃ hAB : 2 * A < δ⁻¹, ∀ k : ℕ, m + 2 ≤ k →
          ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
            [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
            [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
            [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
            ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k)
              (q : insertionBall δ⁻¹), ‖(q : InsertionQuotient.E3)‖ ≤ transitionEnd →
              let Q := metricScalarAt g x₀
              let G := scaleMetric Q⁻¹ (inv_pos.mpr d.scalar_pos)
                (insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric)
              (∀ j ≤ m, Real.sqrt (normSq0S G q (4 + j) (iterCov G 4 (metricRm04 G) j q)) ≤
                C j * Q ^ (1 + (j : ℝ) / 2)) ∧ |metricScalarAt G q| ≤ C 0 * Q := by
  obtain ⟨C, hC, hb⟩ := exists_normalizedDatum_insertedMetric_cap_derivative_bounds
  refine ⟨C, hC, ?_⟩
  intro A hA m
  obtain ⟨δ₀, hδ₀, hhalf, hmod⟩ := hb A hA m
  refine ⟨δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hδle
  obtain ⟨hAB, hbound⟩ := hmod δ hδ hδle
  refine ⟨hAB, ?_⟩
  intro k hmk E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d q hq
  obtain ⟨hj, hs⟩ := hbound k hmk g x₀ d q hq
  dsimp only
  constructor
  · intro j hjm
    rw [inverse_scale_curvature_norm (insertionBall δ⁻¹) _ _ d.scalar_pos]
    exact (mul_le_mul_of_nonneg_left (hj j hjm) (Real.rpow_pos_of_pos d.scalar_pos _).le).trans_eq (mul_comm _ _)
  · rw [metricScalarAt_scaleMetric, inv_inv, abs_mul, abs_of_pos d.scalar_pos]
    exact (mul_le_mul_of_nonneg_left hs d.scalar_pos.le).trans_eq (mul_comm _ _)

private theorem sigmaCompactSpace_of_secondCountable
    {M : Type*} [TopologicalSpace M] [ChartedSpace InsertionQuotient.E3 M]
    [hSC : SecondCountableTopology M] : SigmaCompactSpace M :=
  DifferentialGeometry.Topology.Manifold.sigmaCompactSpace_of_chartedSpace (𝓡 3)

section Isometry
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace InsertionQuotient.E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace InsertionQuotient.E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space N]

private theorem restrict_jet_normSq0S_metricRm04
    (g : SmoothRiemannianMetric (𝓡 3) M) (U : Opens M) (j : ℕ) (x : U) :
    Real.sqrt (normSq0S (g.restrictOpen U) x (4 + j)
      (iterCov (g.restrictOpen U) 4 (metricRm04 (g.restrictOpen U)) j x)) =
    Real.sqrt (normSq0S g (x : M) (4 + j) (iterCov g 4 (metricRm04 g) j (x : M))) := by
  have hr : metricRm04 (g.restrictOpen U) = restrictOpen0S 4 (V := U) (metricRm04 g) := by
    apply DFunLike.ext
    intro q
    apply tensor0SSpace_ext (I := 𝓡 3) 4 q
    intro w
    have ht := metricRm04StandardAt_restrictOpen g U q (w 0) (w 1) (w 2) (w 3)
    simp only [mfderiv_subtype_val_apply] at ht
    have hw : vec4 (w 0) (w 1) (w 2) (w 3) = w := by
      funext i
      fin_cases i <;> rfl
    change metricRm04 (g.restrictOpen U) q (vec4 (w 0) (w 1) (w 2) (w 3)) =
      metricRm04 g (q : M) (vec4 (w 0) (w 1) (w 2) (w 3)) at ht
    rw [hw] at ht
    exact ht
  rw [hr, DifferentialGeometry.Geometry.Tensor.iter_cov_restrict_open,
    normSq0S_restrictOpen_apply]
  rfl

private theorem curvature_jets_of_injective_local_isometry_of_sigmaCompact
    {M N : Type*} [TopologicalSpace M] [ChartedSpace InsertionQuotient.E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace InsertionQuotient.E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    [hSigma : SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 3) M) (h : SmoothRiemannianMetric (𝓡 3) N)
    (f : M → N) (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (hmetric : ∀ (x : M) (v w : TangentSpace (𝓡 3) x),
      g.inner x v w = h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w))
    (j : ℕ) (x : M) :
    Real.sqrt (normSq0S g x (4 + j) (iterCov g 4 (metricRm04 g) j x)) =
      Real.sqrt (normSq0S h (f x) (4 + j) (iterCov h 4 (metricRm04 h) j (f x))) :=
  curvature_jets_of_injective_local_isometry g h f hf hinj hmetric j x

private theorem actual_isometry_curvature_jets
    (g : SmoothRiemannianMetric (𝓡 3) M) (h : SmoothRiemannianMetric (𝓡 3) N)
    (D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hmetric : ∀ (y : M) (v w : TangentSpace (𝓡 3) y),
      g.inner y v w = h.inner (D y) (mfderiv (𝓡 3) (𝓡 3) D y v) (mfderiv (𝓡 3) (𝓡 3) D y w))
    (j : ℕ) (x : M) :
    Real.sqrt (normSq0S g x (4 + j) (iterCov g 4 (metricRm04 g) j x)) =
      Real.sqrt (normSq0S h (D x) (4 + j) (iterCov h 4 (metricRm04 h) j (D x))) ∧
      metricScalarAt g x = metricScalarAt h (D x) := by
  let U : Opens M := ⟨(chartAt InsertionQuotient.E3 x).source, (chartAt InsertionQuotient.E3 x).open_source⟩
  have hxU : x ∈ U := mem_chart_source InsertionQuotient.E3 x
  have hSC : SecondCountableTopology U := (chartAt InsertionQuotient.E3 x).secondCountableTopology_source
  have hSigma : SigmaCompactSpace U := sigmaCompactSpace_of_secondCountable (hSC := hSC)
  have hlocal : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun y : U => D (y : M)) :=
    DifferentialGeometry.isLocalDiffeomorph_comp D.isLocalDiffeomorph
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val U)
  have hmf (y : U) (v : TangentSpace (𝓡 3) y) :
      mfderiv (𝓡 3) (𝓡 3) ((D : M → N) ∘ (Subtype.val : U → M)) y v =
        mfderiv (𝓡 3) (𝓡 3) (D : M → N) (y : M) v := by
    rw [mfderiv_comp (f := (Subtype.val : U → M)) (g := (D : M → N)) y
      (D.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓡 3) (n := ∞) (U := U)).mdifferentiableAt (by simp))]
    rw [ContinuousLinearMap.comp_apply, DifferentialGeometry.mfderiv_subtype_val_apply]
  have hmetricU : ∀ (y : U) (v w : TangentSpace (𝓡 3) y),
      (g.restrictOpen U).inner y v w =
        h.inner (D (y : M)) (mfderiv (𝓡 3) (𝓡 3) (fun y : U => D (y : M)) y v)
          (mfderiv (𝓡 3) (𝓡 3) (fun y : U => D (y : M)) y w) := by
    intro y v w
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    change g.inner (y : M) v w =
      h.inner (D (y : M))
        (mfderiv (𝓡 3) (𝓡 3) ((D : M → N) ∘ (Subtype.val : U → M)) y v)
        (mfderiv (𝓡 3) (𝓡 3) ((D : M → N) ∘ (Subtype.val : U → M)) y w)
    rw [hmf y v, hmf y w]
    exact hmetric (y : M) v w
  have hinj : Function.Injective (fun y : U => D (y : M)) := fun a b hab => Subtype.ext (D.injective hab)
  have hjet := curvature_jets_of_injective_local_isometry_of_sigmaCompact
    (hSigma := hSigma) (g.restrictOpen U) h (fun y : U => D (y : M)) hlocal hinj hmetricU j
    ⟨x, hxU⟩
  have hcurv : Real.sqrt (normSq0S g x (4 + j) (iterCov g 4 (metricRm04 g) j x)) =
      Real.sqrt (normSq0S h (D x) (4 + j) (iterCov h 4 (metricRm04 h) j (D x))) := by
    simpa only [restrict_jet_normSq0S_metricRm04 g U j ⟨x, hxU⟩] using hjet
  refine ⟨hcurv, ?_⟩
  have hg : g = Diffeomorph.pullbackMetric h D := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [Diffeomorph.pullbackMetric_inner]
    exact hmetric y v w
  rw [hg]
  exact metricScalarAt_pullback h D x
end Isometry

attribute [local instance] InsertionQuotient.quotientChartedSpace InsertionQuotient.quotientIsManifold

theorem exists_normalizedDatum_positiveSideInsertionMetric_cap_derivative_bounds :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧ ∀ (A : ℝ) (hA : 0 < A) (m : ℕ),
      ∃ δ₀ > 0, δ₀ < 1 / 2 ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
        ∃ hAB : 2 * A < δ⁻¹, ∀ k : ℕ, m + 2 ≤ k →
          ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
            [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
            [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
            [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
            ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ k),
              let hB := inv_pos.mpr d.precision_pos
              letI := radialCapAttachmentChartedSpace transitionEnd_pos hB
              ∀ q : InsertionQuotient hB,
                q ∈ range (adjunctionCell (radialCapBoundary transitionEnd_pos) (retainedBoundary hB)) →
                let Q := metricScalarAt g x₀
                let G := d.positiveSideInsertionMetric hA hAB
                (∀ j ≤ m, Real.sqrt (normSq0S G q (4 + j) (iterCov G 4 (metricRm04 G) j q)) ≤
                  C j * Q ^ (1 + (j : ℝ) / 2)) ∧ |metricScalarAt G q| ≤ C 0 * Q := by
  obtain ⟨C, hC, hb⟩ := exists_normalizedDatum_physicalInsertedMetric_cap_derivative_bounds
  refine ⟨C, hC, ?_⟩
  intro A hA m
  obtain ⟨δ₀, hδ₀, hhalf, hmod⟩ := hb A hA m
  refine ⟨δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hδle
  obtain ⟨hAB, hbound⟩ := hmod δ hδ hδle
  refine ⟨hAB, ?_⟩
  intro k hmk E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  dsimp only
  intro q hq
  let D : InsertionQuotient (inv_pos.mpr d.precision_pos) ≃ₘ⟮𝓡 3, 𝓡 3⟯ insertionBall δ⁻¹ :=
    radialCapAttachmentDiffeomorph transitionEnd_pos (inv_pos.mpr d.precision_pos)
  have hx : ‖(D q : InsertionQuotient.E3)‖ ≤ transitionEnd := by
    obtain ⟨x, rfl⟩ := hq
    rw [show (D (adjunctionCell (radialCapBoundary transitionEnd_pos)
      (retainedBoundary (inv_pos.mpr d.precision_pos)) x) : InsertionQuotient.E3) = x.val from
        radialCapAttachmentHomeomorph_cap transitionEnd_pos (inv_pos.mpr d.precision_pos) x]
    exact x.property
  obtain ⟨hj, hs⟩ := hbound k hmk g x₀ d (D q) hx
  let out := d.positiveSideCollapseMetric hA hAB
  have hmetric (y : InsertionQuotient (inv_pos.mpr d.precision_pos))
      (v w : TangentSpace (𝓡 3) y) :
      (d.positiveSideInsertionMetric hA hAB).inner y v w =
        out.inner (D y) (mfderiv (𝓡 3) (𝓡 3) D y v) (mfderiv (𝓡 3) (𝓡 3) D y w) := by
    rw [d.positiveSideInsertionMetric_eq_pullback_collapseMetric]
    erw [Diffeomorph.pullbackMetricCross_inner]
  constructor
  · intro j hjm
    have hn := actual_isometry_curvature_jets (d.positiveSideInsertionMetric hA hAB) out D hmetric j q
    exact hn.1.le.trans (hj j hjm)
  · have hn := actual_isometry_curvature_jets (d.positiveSideInsertionMetric hA hAB) out D hmetric 0 q
    exact (congrArg abs hn.2).le.trans hs


theorem exists_uniform_positiveCoordinate_static_estimates :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧ ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ (hAB : 2 * A < δ⁻¹) (hfit : D + 1 ≤ transitionEnd + δ⁻¹),
          collapseTip A ∈ Ioo (-δ⁻¹) (-2 * A - transitionEnd) ∧
          ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
            [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
            [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
            [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
            ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ (m + 4)),
              let out := d.positiveSideInsertionMetric hA hAB
              metricDerivENormSupOn
                {x : modelWindow (D + 1) | (riemannianEDistOf metric 0 x.val).toReal < D} m
                (modelWindowPullback (inv_pos.mpr d.precision_pos) hfit
                  (scaleMetric (metricScalarAt g x₀) d.scalar_pos out))
                (metric.restrictOpen (modelWindow (D + 1))) (metric.restrictOpen (modelWindow (D + 1))) <
                ENNReal.ofReal ε ∧
              (∀ x, 0 < metricScalarAt out x) ∧
              (∀ a : ℝ, 0 < a →
                (∀ q : openCylinder δ⁻¹,
                  (metricScalarAt g (d.controlledMap q),
                    2 * leastCurvatureOperatorEigenvalueAt g (d.controlledMap q)
                      (metricAlgebraicCurvatureTensorAt g (d.controlledMap q))) ∈ fixedHamiltonIveyRegion a) →
                ∀ x, (metricScalarAt out x,
                  2 * leastCurvatureOperatorEigenvalueAt out x (metricAlgebraicCurvatureTensorAt out x)) ∈
                  fixedHamiltonIveyRegion a) ∧
              ∀ q : InsertionQuotient (inv_pos.mpr d.precision_pos),
                q ∈ range (adjunctionCell (radialCapBoundary transitionEnd_pos)
                  (retainedBoundary (inv_pos.mpr d.precision_pos))) →
                (∀ j ≤ m, Real.sqrt (normSq0S out q (4 + j) (iterCov out 4 (metricRm04 out) j q)) ≤
                  C j * (metricScalarAt g x₀) ^ (1 + (j : ℝ) / 2)) ∧
                  |metricScalarAt out q| ≤ C 0 * metricScalarAt g x₀ := by
  obtain ⟨C, hC, hder⟩ := exists_normalizedDatum_positiveSideInsertionMetric_cap_derivative_bounds
  obtain ⟨A, hA, hAsmall, δp, hδp, hδphalf, hpin⟩ :=
    exists_normalizedDatum_positiveSideInsertionMetric_pinching
  refine ⟨C, hC, A, hA, hAsmall, ?_⟩
  intro D hD m ε hε
  obtain ⟨δw, hδw, _, hwin⟩ := exists_normalizedDatum_modelWindow_error_lt A hA D hD m ε hε
  obtain ⟨δc, hδc, _, hcurv⟩ := hder A hA m
  let δt := (2 * A + 5 * transitionEnd / 2 + 3)⁻¹
  have hδt : 0 < δt := inv_pos.mpr (by linarith [transitionEnd_pos])
  let δ₀ := min δp (min δw (min δc δt))
  have hδ₀ : 0 < δ₀ := lt_min hδp (lt_min hδw (lt_min hδc hδt))
  refine ⟨δ₀, hδ₀, (min_le_left _ _).trans_lt hδphalf, ?_⟩
  intro δ hδ hle
  have hp : δ ≤ δp := hle.trans (min_le_left _ _)
  have hw : δ ≤ δw := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc : δ ≤ δc := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht : δ ≤ δt := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hAB, hb⟩ := hpin δ hδ hp
  obtain ⟨_, hfit, hwbound⟩ := hwin δ hδ hw
  obtain ⟨_, hcbound⟩ := hcurv δ hδ hc
  refine ⟨hAB, hfit, collapseTip_mem_buffer hA hδ ht, ?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  obtain ⟨hR, hHI⟩ := hb (m + 4) (by omega) g x₀ d
  exact ⟨hwbound (m + 4) (by omega) g x₀ d, hR, hHI,
    hcbound (m + 4) (by omega) g x₀ d⟩

end DifferentialGeometry.RicciFlow.StandardCap
end
