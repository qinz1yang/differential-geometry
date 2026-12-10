module

public import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletH1Compl
public import DifferentialGeometry.Analysis.Integration.L2.CompactSupport
public import DifferentialGeometry.Analysis.Integration.Measure.Boundary
public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic.WithBoundary





variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

abbrev DirichletDensity.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

variable [T2Space M] [CompactSpace M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem denseRange_smoothToLpDirichlet
    (g : SmoothRiemannianMetric (DirichletDensity.halfSpaceModel n) M) :
    DenseRange (smoothToLpDirichlet g) := by
  classical
  let μ : Measure M := riemannianVolumeMeasure (I := DirichletDensity.halfSpaceModel n) (M := M) g
  have : IsFiniteMeasure μ := by
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := DirichletDensity.halfSpaceModel n) (M := M) g
  have : IsFiniteMeasureOnCompacts μ := by
    exact riemannianVolumeMeasure_isFiniteMeasureOnCompacts
      (I := DirichletDensity.halfSpaceModel n) (M := M) g
  have : IsLocallyFiniteMeasure μ := by
    exact riemannianVolumeMeasure_isLocallyFiniteMeasure
      (I := DirichletDensity.halfSpaceModel n) (M := M) g
  have : μ.Regular := by
    exact riemannianVolumeMeasure_regular (I := DirichletDensity.halfSpaceModel n) (M := M) g
  change Dense (Set.range (smoothToLpDirichlet g))
  rw [Metric.dense_iff]
  intro u r hr
  have hr2 : 0 < r / 2 := by linarith
  obtain ⟨f, hf_compact, huf⟩ :=
    DifferentialGeometry.Analysis.Integration.L2.compactlySupportedSmoothFunctions_denseRange_in_Lp
      (I := DirichletDensity.halfSpaceModel n) (M := M) g (p := 2) (by norm_num) (by norm_num) u hr2
  let fLp : Lp ℝ 2 μ :=
    (DifferentialGeometry.Analysis.Integration.L2.compactlySupportedSmoothFunctions_memLp
      (I := DirichletDensity.halfSpaceModel n) (M := M) (p := 2) g hf_compact).toLp (f : M → ℝ)
  obtain ⟨C, hC⟩ := f.contMDiff.continuous.bounded_above_of_compact_support hf_compact
  let B : ℝ := max C 0 + 1
  have hB_pos : 0 < B := by
    dsimp [B]
    linarith [le_max_right C 0]
  have hf_bound : ∀ x : M, ‖(f : M → ℝ) x‖ ≤ B := by
    intro x
    exact (hC x).trans (by
      dsimp [B]
      linarith [le_max_left C 0])
  let δ : ℝ := r / (2 * B)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  let q : ℝ≥0∞ := ENNReal.ofReal δ
  have hq_ne : q ≠ 0 := by
    dsimp [q]
    exact (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  have hq_sq_ne : q ^ (2 : ℝ) ≠ 0 := by
    simp [hq_ne]
  have hinter_meas : MeasurableSet ((DirichletDensity.halfSpaceModel n).interior M) :=
    ((DirichletDensity.halfSpaceModel n).isOpen_interior (n := ∞) (by simp)).measurableSet
  obtain ⟨K, hK_int, hK_compact, hμ_small⟩ :=
    hinter_meas.exists_isCompact_sdiff_lt
      (measure_ne_top μ ((DirichletDensity.halfSpaceModel n).interior M)) hq_sq_ne
  obtain ⟨χ, hχ_smooth, -, hχ_one, hχ_support, hχ_range⟩ :=
    DifferentialGeometry.Analysis.exists_mfd_bump (I := DirichletDensity.halfSpaceModel n) (M := M) hK_compact
      ((DirichletDensity.halfSpaceModel n).isOpen_interior (n := ∞) (by simp)) hK_int
  let v : SmoothScalarDirichlet g :=
    { toFun := fun x => χ x * (f : M → ℝ) x
      smooth := hχ_smooth.mul f.contMDiff
      interior_support :=
        (tsupport_mul_subset_left (f := χ) (g := (f : M → ℝ))).trans hχ_support }
  have hv_memLp : MemLp v.toFun 2 μ := by
    exact v.memLp_two
  have hf_memLp : MemLp (f : M → ℝ) 2 μ := by
    exact DifferentialGeometry.Analysis.Integration.L2.compactlySupportedSmoothFunctions_memLp
      (I := DirichletDensity.halfSpaceModel n) (M := M) (p := 2) g hf_compact
  let S : Set M := (DirichletDensity.halfSpaceModel n).interior M \ K
  have hS_meas : MeasurableSet S :=
    hinter_meas.diff hK_compact.isClosed.measurableSet
  have hboundary_zero : μ ((DirichletDensity.halfSpaceModel n).boundary M) = 0 := by
    exact Integration.Measure.riemannianVolumeMeasure_boundary_eq_zero (I := DirichletDensity.halfSpaceModel n) g
  have hae_interior : ∀ᵐ x ∂μ, x ∈ (DirichletDensity.halfSpaceModel n).interior M := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hboundary_zero] with x hx
    rw [← (DirichletDensity.halfSpaceModel n).compl_boundary]
    exact hx
  have hpoint : ∀ᵐ x ∂μ,
      ‖(f : M → ℝ) x - v.toFun x‖ ≤ ‖S.indicator (fun _ : M => B) x‖ := by
    filter_upwards [hae_interior] with x hx_int
    by_cases hxK : x ∈ K
    · have hχx : χ x = 1 := by
        simpa only [Pi.one_apply] using hχ_one.self_of_nhdsSet hxK
      have hxS : x ∉ S := fun hx => hx.2 hxK
      simp [v, hχx, Set.indicator_of_notMem hxS]
    · have hxS : x ∈ S := ⟨hx_int, hxK⟩
      have hχx := hχ_range ⟨x, rfl⟩
      have hcoef_nonneg : 0 ≤ 1 - χ x := sub_nonneg.mpr hχx.2
      have hcoef_le : 1 - χ x ≤ 1 := by linarith [hχx.1]
      have hcoef_abs : |1 - χ x| ≤ 1 := by
        rw [abs_of_nonneg hcoef_nonneg]
        exact hcoef_le
      rw [Set.indicator_of_mem hxS]
      change |(f : M → ℝ) x - χ x * (f : M → ℝ) x| ≤ |B|
      rw [abs_of_pos hB_pos]
      calc
        |(f : M → ℝ) x - χ x * (f : M → ℝ) x| =
            |1 - χ x| * |(f : M → ℝ) x| := by rw [← abs_mul]; congr 1; ring
        _ ≤ 1 * B := mul_le_mul hcoef_abs (by simpa [Real.norm_eq_abs] using hf_bound x)
          (abs_nonneg _) zero_le_one
        _ = B := one_mul B
  have heLp_bound :
      eLpNorm ((f : M → ℝ) - v.toFun) 2 μ ≤
        ‖(B : ℝ)‖ₑ * μ S ^ (1 / (2 : ℝ≥0∞).toReal) := by
    calc
      eLpNorm ((f : M → ℝ) - v.toFun) 2 μ ≤
          eLpNorm (S.indicator (fun _ : M => B)) 2 μ :=
        eLpNorm_mono_ae
          (f.contMDiff.continuous.sub v.smooth.continuous).aestronglyMeasurable hpoint
      _ = ‖(B : ℝ)‖ₑ * μ S ^ (1 / (2 : ℝ≥0∞).toReal) :=
        eLpNorm_indicator_const hS_meas.nullMeasurableSet (by norm_num) (by norm_num)
  have hroot : μ S ^ (1 / (2 : ℝ≥0∞).toReal) < q := by
    change μ S ^ (1 / 2 : ℝ) < q
    calc
      μ S ^ (1 / 2 : ℝ) < (q ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_lt_rpow hμ_small (by norm_num)
      _ = q := by
        rw [← ENNReal.rpow_mul]
        norm_num
  have hB_enorm_ne_zero : ‖(B : ℝ)‖ₑ ≠ 0 := by
    simpa using hB_pos.ne'
  have hB_enorm_ne_top : ‖(B : ℝ)‖ₑ ≠ ⊤ := by finiteness
  have htarget : ‖(B : ℝ)‖ₑ * q = ENNReal.ofReal (r / 2) := by
    rw [Real.eNorm_eq_ofReal hB_pos.le]
    dsimp [q]
    rw [← ENNReal.ofReal_mul hB_pos.le]
    congr 1
    dsimp [δ]
    field_simp
  have heLp_lt : eLpNorm ((f : M → ℝ) - v.toFun) 2 μ < ENNReal.ofReal (r / 2) :=
    heLp_bound.trans_lt
      ((ENNReal.mul_lt_mul_right hB_enorm_ne_zero hB_enorm_ne_top hroot).trans_eq htarget)
  have hfv : dist fLp (smoothToLpDirichlet g v) < r / 2 := by
    change dist (hf_memLp.toLp (f : M → ℝ)) (hv_memLp.toLp v.toFun) < r / 2
    rw [Lp.dist_edist, Lp.edist_toLp_toLp]
    have hreal := (ENNReal.toReal_lt_toReal (hf_memLp.sub hv_memLp).ne
      ENNReal.ofReal_ne_top).mpr heLp_lt
    rwa [ENNReal.toReal_ofReal hr2.le] at hreal
  refine ⟨smoothToLpDirichlet g v, ?_, ⟨v, rfl⟩⟩
  rw [Metric.mem_ball, dist_comm]
  have huf_dist : dist u fLp < r / 2 := by
    rw [dist_eq_norm]
    exact huf
  calc
    dist u (smoothToLpDirichlet g v) ≤
        dist u fLp + dist fLp (smoothToLpDirichlet g v) := dist_triangle _ _ _
    _ < r / 2 + r / 2 := add_lt_add huf_dist hfv
    _ = r := by ring

theorem denseRange
    (g : SmoothRiemannianMetric (DirichletDensity.halfSpaceModel n) M) :
    DenseRange (H1ComplDirichletToLp g) := by
  apply DenseRange.of_comp (g := smoothToH1ComplDirichlet g)
  convert denseRange_smoothToLpDirichlet g using 1
  funext f
  exact H1ComplDirichletToLp_smoothToH1ComplDirichlet g f

theorem resolventDirichlet_injective
    (g : SmoothRiemannianMetric (DirichletDensity.halfSpaceModel n) M) :
    Function.Injective (resolventDirichlet g) := by
  intro f h hfh
  apply sub_eq_zero.mp
  apply (denseRange g).eq_zero_of_inner_right (𝕜 := ℝ)
  intro v
  have hvar := resolventDirichlet_inner_eq_lpFunctional g (f - h) v
  rw [(resolventDirichlet g).map_sub, hfh, sub_self, inner_zero_left] at hvar
  exact hvar.symm





end DifferentialGeometry.Analysis.Elliptic.WithBoundary

section DirichletVariationalLaplacianSource

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic.WithBoundary





variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

abbrev DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

variable [T2Space M] [CompactSpace M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian


def dirichletLaplacianDomain
    (g : SmoothRiemannianMetric (DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) M) :
    Submodule ℝ (H1ComplDirichlet g) :=
  LinearMap.range (resolventDirichlet g).toLinearMap

lemma dirichletLaplacianDomain_mem_iff
    (g : SmoothRiemannianMetric (DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) M) {u : H1ComplDirichlet g} :
    u ∈ dirichletLaplacianDomain g ↔
      ∃ f : Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) (M := M) g),
        u = resolventDirichlet g f := by
  unfold dirichletLaplacianDomain
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, hf.symm⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, hf.symm⟩

def dirichletResolventEquiv
    (g : SmoothRiemannianMetric (DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) M) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) (M := M) g) ≃ₗ[ℝ]
      dirichletLaplacianDomain g :=
  LinearEquiv.ofInjective (resolventDirichlet g).toLinearMap
    (resolventDirichlet_injective g)

@[simp] theorem dirichletResolventEquiv_apply
    (g : SmoothRiemannianMetric (DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) (M := M) g)) :
    (dirichletResolventEquiv g f : H1ComplDirichlet g) =
      resolventDirichlet g f := rfl

@[simp] theorem resolventDirichlet_dirichletResolventEquiv_symm
    (g : SmoothRiemannianMetric (DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) M)
    (u : dirichletLaplacianDomain g) :
    resolventDirichlet g ((dirichletResolventEquiv g).symm u) =
      (u : H1ComplDirichlet g) :=
  LinearEquiv.ofInjective_symm_apply _ _

def dirichletLaplacian
    (g : SmoothRiemannianMetric (DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) M) :
    dirichletLaplacianDomain g →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) (M := M) g) :=
  ((H1ComplDirichletToLp g).toLinearMap.comp
    (dirichletLaplacianDomain g).subtype) -
  (dirichletResolventEquiv g).symm.toLinearMap

@[simp] lemma dirichletLaplacian_apply
    (g : SmoothRiemannianMetric (DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) M)
    (u : dirichletLaplacianDomain g) :
    dirichletLaplacian g u =
      H1ComplDirichletToLp g (u : H1ComplDirichlet g) -
        (dirichletResolventEquiv g).symm u := by
  unfold dirichletLaplacian
  rw [LinearMap.sub_apply]
  rfl

theorem dirichletLaplacian_resolvent
    (g : SmoothRiemannianMetric (DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) (M := M) g)) :
    dirichletLaplacian g
        ⟨resolventDirichlet g f,
          (dirichletLaplacianDomain_mem_iff g).mpr ⟨f, rfl⟩⟩ =
      H1ComplDirichletToLp g (resolventDirichlet g f) - f := by
  rw [dirichletLaplacian_apply]
  have hpreimage :
      (dirichletResolventEquiv g).symm
          ⟨resolventDirichlet g f,
            (dirichletLaplacianDomain_mem_iff g).mpr ⟨f, rfl⟩⟩ = f := by
    apply resolventDirichlet_injective g
    rw [resolventDirichlet_dirichletResolventEquiv_symm]
  rw [hpreimage]

lemma smoothToH1ComplDirichlet_mem_dirichletLaplacianDomain
    {g : SmoothRiemannianMetric (DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) M}
    (u : SmoothScalarDirichlet g) :
    smoothToH1ComplDirichlet g u ∈ dirichletLaplacianDomain g := by
  rw [dirichletLaplacianDomain_mem_iff]
  exact ⟨u.oneSubLapClassicalLp,
    smoothToH1ComplDirichlet_eq_resolventDirichlet_oneSubLap u⟩

theorem dirichletLaplacian_smoothToH1ComplDirichlet
    {g : SmoothRiemannianMetric (DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) M}
    (u : SmoothScalarDirichlet g) :
    dirichletLaplacian g
        ⟨smoothToH1ComplDirichlet g u,
          smoothToH1ComplDirichlet_mem_dirichletLaplacianDomain u⟩ =
      smoothToLpDirichlet g u - u.oneSubLapClassicalLp := by
  rw [show (⟨smoothToH1ComplDirichlet g u,
        smoothToH1ComplDirichlet_mem_dirichletLaplacianDomain u⟩ :
        dirichletLaplacianDomain g) =
      ⟨resolventDirichlet g u.oneSubLapClassicalLp,
        (dirichletLaplacianDomain_mem_iff g).mpr
          ⟨u.oneSubLapClassicalLp, rfl⟩⟩ from ?_]
  · rw [dirichletLaplacian_resolvent]
    rw [← smoothToH1ComplDirichlet_eq_resolventDirichlet_oneSubLap u]
    rw [H1ComplDirichletToLp_smoothToH1ComplDirichlet]
  · apply Subtype.ext
    exact smoothToH1ComplDirichlet_eq_resolventDirichlet_oneSubLap u

private lemma h1Inner_eq_lpInner_with_dirichletPreimage
    (g : SmoothRiemannianMetric (DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) M)
    (u v : dirichletLaplacianDomain g) :
    ⟪(u : H1ComplDirichlet g), (v : H1ComplDirichlet g)⟫_ℝ =
      ⟪H1ComplDirichletToLp g (v : H1ComplDirichlet g),
        (dirichletResolventEquiv g).symm u⟫_ℝ := by
  have hu : (u : H1ComplDirichlet g) =
      resolventDirichlet g ((dirichletResolventEquiv g).symm u) :=
    (resolventDirichlet_dirichletResolventEquiv_symm g u).symm
  rw [hu]
  exact resolventDirichlet_inner_eq_lpFunctional g
    ((dirichletResolventEquiv g).symm u) (v : H1ComplDirichlet g)

private lemma lpInner_dirichletPreimage_swap
    (g : SmoothRiemannianMetric (DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) M)
    (u v : dirichletLaplacianDomain g) :
    ⟪H1ComplDirichletToLp g (v : H1ComplDirichlet g),
        (dirichletResolventEquiv g).symm u⟫_ℝ =
      ⟪H1ComplDirichletToLp g (u : H1ComplDirichlet g),
        (dirichletResolventEquiv g).symm v⟫_ℝ := by
  rw [← h1Inner_eq_lpInner_with_dirichletPreimage g u v]
  rw [← h1Inner_eq_lpInner_with_dirichletPreimage g v u]
  exact real_inner_comm _ _

theorem dirichletLaplacian_symmetric
    (g : SmoothRiemannianMetric (DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) M)
    (u v : dirichletLaplacianDomain g) :
    ⟪H1ComplDirichletToLp g (u : H1ComplDirichlet g),
        dirichletLaplacian g v⟫_ℝ =
      ⟪dirichletLaplacian g u,
        H1ComplDirichletToLp g (v : H1ComplDirichlet g)⟫_ℝ := by
  rw [dirichletLaplacian_apply, dirichletLaplacian_apply]
  rw [inner_sub_right, inner_sub_left]
  have hswap := lpInner_dirichletPreimage_swap g v u
  have hswap' :
      ⟪H1ComplDirichletToLp g (u : H1ComplDirichlet g),
          (dirichletResolventEquiv g).symm v⟫_ℝ =
        ⟪(dirichletResolventEquiv g).symm u,
          H1ComplDirichletToLp g (v : H1ComplDirichlet g)⟫_ℝ := by
    rw [hswap, real_inner_comm]
  linarith [hswap']

theorem inner_resolventDirichlet_oneSubLap
    (g : SmoothRiemannianMetric (DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) (M := M) g))
    (φ : SmoothScalarDirichlet g) :
    ⟪H1ComplDirichletToLp g (resolventDirichlet g f), φ.oneSubLapClassicalLp⟫_ℝ =
      ⟪f, smoothToLpDirichlet g φ⟫_ℝ := by
  rw [← resolventDirichlet_inner_eq_lpFunctional g φ.oneSubLapClassicalLp,
    ← smoothToH1ComplDirichlet_eq_resolventDirichlet_oneSubLap φ, real_inner_comm,
    resolventDirichlet_inner_eq_lpFunctional,
    H1ComplDirichletToLp_smoothToH1ComplDirichlet, real_inner_comm]

theorem dirichletLaplacian_inner_smooth
    (g : SmoothRiemannianMetric (DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) M)
    (u : dirichletLaplacianDomain g) (φ : SmoothScalarDirichlet g) :
    ⟪dirichletLaplacian g u, smoothToLpDirichlet g φ⟫_ℝ =
      ⟪H1ComplDirichletToLp g u,
        smoothToLpDirichlet g φ - φ.oneSubLapClassicalLp⟫_ℝ := by
  let v : dirichletLaplacianDomain g :=
    ⟨smoothToH1ComplDirichlet g φ,
      smoothToH1ComplDirichlet_mem_dirichletLaplacianDomain φ⟩
  have h := dirichletLaplacian_symmetric g u v
  rw [show H1ComplDirichletToLp g (v : H1ComplDirichlet g) =
      smoothToLpDirichlet g φ from
        H1ComplDirichletToLp_smoothToH1ComplDirichlet g φ,
    show dirichletLaplacian g v =
      smoothToLpDirichlet g φ - φ.oneSubLapClassicalLp from
        dirichletLaplacian_smoothToH1ComplDirichlet φ] at h
  exact h.symm

theorem integral_resolventDirichlet_oneSubLap
    (g : SmoothRiemannianMetric (DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) (M := M) g))
    (φ : SmoothScalarDirichlet g) :
    (∫ x, H1ComplDirichletToLp g (resolventDirichlet g f) x *
        (φ.toFun x - DifferentialGeometry.Geometry.Operator.WithBoundary.ΔGWithBoundary
          (I := DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) g φ.smooth φ.interior_support x)
      ∂(riemannianVolumeMeasure (I := DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) (M := M) g)) =
      ∫ x, f x * φ.toFun x
        ∂(riemannianVolumeMeasure (I := DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) (M := M) g) := by
  have h := inner_resolventDirichlet_oneSubLap g f φ
  simp only [L2.inner_def, RCLike.inner_apply, conj_trivial] at h
  have hφ := MemLp.coeFn_toLp φ.memLp_two
  have hΔφ := MemLp.coeFn_toLp φ.oneSubLap_memLp
  calc
    _ = ∫ x, φ.oneSubLapClassicalLp x *
        H1ComplDirichletToLp g (resolventDirichlet g f) x
          ∂(riemannianVolumeMeasure (I := DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) (M := M) g) := by
      apply integral_congr_ae
      filter_upwards [hΔφ] with x hx
      change (φ.oneSubLapClassicalLp : M → ℝ) x = _ at hx
      rw [hx, mul_comm]
    _ = ∫ x, smoothToLpDirichlet g φ x * f x
        ∂(riemannianVolumeMeasure (I := DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) (M := M) g) := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hφ] with x hx
      change smoothToLpDirichlet g φ x = φ.toFun x at hx
      rw [hx, mul_comm]

theorem integral_dirichletLaplacian_mul_smooth
    (g : SmoothRiemannianMetric (DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) M)
    (u : dirichletLaplacianDomain g) (φ : SmoothScalarDirichlet g) :
    (∫ x, dirichletLaplacian g u x * φ.toFun x
      ∂(riemannianVolumeMeasure (I := DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) (M := M) g)) =
      ∫ x, H1ComplDirichletToLp g u x *
        DifferentialGeometry.Geometry.Operator.WithBoundary.ΔGWithBoundary
          (I := DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) g φ.smooth φ.interior_support x
        ∂(riemannianVolumeMeasure (I := DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) (M := M) g) := by
  have h := dirichletLaplacian_inner_smooth g u φ
  simp only [L2.inner_def, RCLike.inner_apply, conj_trivial] at h
  have hφ := MemLp.coeFn_toLp φ.memLp_two
  have hΔφ := MemLp.coeFn_toLp φ.oneSubLap_memLp
  calc
    _ = ∫ x, smoothToLpDirichlet g φ x * dirichletLaplacian g u x
        ∂(riemannianVolumeMeasure (I := DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) (M := M) g) := by
      apply integral_congr_ae
      filter_upwards [hφ] with x hx
      change smoothToLpDirichlet g φ x = φ.toFun x at hx
      rw [hx, mul_comm]
    _ = ∫ x, (smoothToLpDirichlet g φ - φ.oneSubLapClassicalLp) x *
        H1ComplDirichletToLp g u x
          ∂(riemannianVolumeMeasure (I := DirichletDensity.DirichletVariationalLaplacian.halfSpaceModel n) (M := M) g) := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (smoothToLpDirichlet g φ) φ.oneSubLapClassicalLp,
        hφ, hΔφ] with x hsub hx hΔx
      change smoothToLpDirichlet g φ x = φ.toFun x at hx
      change (φ.oneSubLapClassicalLp : M → ℝ) x = _ at hΔx
      rw [hsub, Pi.sub_apply, hx, hΔx]
      ring





end DifferentialGeometry.Analysis.Elliptic.WithBoundary

end

noncomputable section

open Manifold MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Elliptic.WithBoundary

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n


theorem dirichletLaplacian_inner_h1ComplDirichlet
    (q : SmoothRiemannianMetric I_hs M)
    (u : dirichletLaplacianDomain q) (v : H1ComplDirichlet q) :
    ⟪dirichletLaplacian q u, H1ComplDirichletToLp q v⟫_ℝ =
      ⟪H1ComplDirichletToLp q (u : H1ComplDirichlet q), H1ComplDirichletToLp q v⟫_ℝ -
        ⟪(u : H1ComplDirichlet q), v⟫_ℝ := by
  rw [dirichletLaplacian_apply, inner_sub_left]
  have hu := resolventDirichlet_inner_eq_lpFunctional q
    ((dirichletResolventEquiv q).symm u) v
  rw [resolventDirichlet_dirichletResolventEquiv_symm] at hu
  rw [hu, real_inner_comm ((dirichletResolventEquiv q).symm u)]

end DifferentialGeometry.Analysis.Elliptic.WithBoundary

end

end DirichletVariationalLaplacianSource
