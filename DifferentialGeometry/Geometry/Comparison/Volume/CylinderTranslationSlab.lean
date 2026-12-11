module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.Order.Floor.Ring
public import DifferentialGeometry.Geometry.Metric.Pullback.CrossVolumeNaturality
public import DifferentialGeometry.Topology.Covering.DeckAction
public import DifferentialGeometry.Analysis.Integration.Measure.MeasureCast
public import DifferentialGeometry.Geometry.Metric.Product.SurfaceProductVolume
public import DifferentialGeometry.Geometry.Comparison.Volume.UniversalCoverNoncollapse
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import DifferentialGeometry.Topology.LocalHomeomorph.LocalHomeomorphism

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Comparison.Volume

open _root_.Bundle Set MeasureTheory
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff ENNReal

private theorem cylinderSlab_image_eq_range {X Y : Type*}
    (q : X × ℝ → Y) (A : X ≃ X) (c : ℝ) (hc : c ≠ 0)
    (hdeck : ∀ x s, q (A x, s + c) = q (x, s)) :
    q '' (univ ×ˢ Ioo (-|c|) |c|) = range q := by
  let fibers : ℝ → Set Y := fun s => range (fun x : X => q (x, s))
  have hperiod : Function.Periodic fibers c := by
    intro s
    ext z
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨A.symm x, ?_⟩
      exact (hdeck (A.symm x) s).symm.trans (by simpa only [A.apply_symm_apply] using hx)
    · rintro ⟨x, hx⟩
      exact ⟨A x, (hdeck x s).trans hx⟩
  have hperiodAbs : Function.Periodic fibers |c| := by
    by_cases hc0 : 0 ≤ c
    · simpa only [abs_of_nonneg hc0] using hperiod
    · simpa only [abs_of_neg (lt_of_not_ge hc0)] using hperiod.neg
  have hpos : 0 < |c| := abs_pos.mpr hc
  apply Subset.antisymm
  · rintro z ⟨p, _, hp⟩
    exact ⟨p, hp⟩
  · rintro z ⟨⟨x, s⟩, rfl⟩
    let u := s - (⌊s / |c|⌋ : ℤ) * |c|
    have hu0 : 0 ≤ u := Int.sub_floor_div_mul_nonneg s hpos
    have huL : u < |c| := Int.sub_floor_div_mul_lt s hpos
    have hfu : fibers u = fibers s := hperiodAbs.sub_int_mul_eq ⌊s / |c|⌋
    have hx : q (x, s) ∈ fibers s := ⟨x, rfl⟩
    rw [← hfu] at hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨(y, u), ⟨mem_univ _, by change -|c| < u ∧ u < |c|; exact ⟨by linarith, huL⟩⟩, hy⟩

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]

private local instance cylinderSlabMeasurable : MeasurableSpace M := borel M
private local instance cylinderSlabBorel : BorelSpace M := ⟨rfl⟩
private local instance cylinderSlabLiftMeasurable : MeasurableSpace (UniversalCover M) :=
  borel (UniversalCover M)
private local instance cylinderSlabLiftBorel : BorelSpace (UniversalCover M) := ⟨rfl⟩
private local instance cylinderSlabSphereMeasurable : MeasurableSpace SphereTwo := borel SphereTwo
private local instance cylinderSlabSphereBorel : BorelSpace SphereTwo := ⟨rfl⟩
private local instance cylinderSlabProductMeasurable : MeasurableSpace (SphereTwo × ℝ) :=
  borel (SphereTwo × ℝ)
private local instance cylinderSlabProductBorel : BorelSpace (SphereTwo × ℝ) := ⟨rfl⟩
private local instance cylinderSlabC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

omit [CompleteSpace E] in
theorem cylinderDeck_translation_total_volume_le
    (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric (𝓡 2) SphereTwo)
    (Psi : (SphereTwo × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover M)
    (hproduct : ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) g).inner (Psi (x, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (w, b)) =
        h.inner x v w + a * b)
    (gamma : FundamentalGroup M (default : M)) (A : SphereTwo ≃ SphereTwo)
    (c : ℝ) (hc : c ≠ 0)
    (hdeck : ∀ (x : SphereTwo) (s : ℝ),
      gamma • Psi (x, s) = Psi (A x, s + c)) :
    riemannianVolumeMeasure (I := I) (M := M) g univ ≤
      ENNReal.ofReal (2 * |c|) *
        riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) h univ := by
  let _ : SecondCountableTopology H := I.secondCountableTopology
  let _ : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact H M
  let _ : PathConnectedSpace M :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  let _ : SigmaCompactSpace (UniversalCover M) :=
    Psi.toHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  let q : SphereTwo × ℝ → M := fun p => UniversalCover.proj (Psi p)
  let U : Set (SphereTwo × ℝ) := univ ×ˢ Ioo (-|c|) |c|
  let gP : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ, ℝ)) (SphereTwo × ℝ) :=
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (UniversalCover.liftedMetric (I := I) g) Psi
  have hqdeck : ∀ x s, q (A x, s + c) = q (x, s) := by
    intro x s
    change UniversalCover.proj (Psi (A x, s + c)) = UniversalCover.proj (Psi (x, s))
    rw [← hdeck x s, UniversalCover.proj_deckAct]
  have hqsurj : Function.Surjective q := by
    intro y
    let y' : UniversalCover M :=
      ⟨y, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (default : M) y)⟩
    refine ⟨Psi.symm y', ?_⟩
    change UniversalCover.proj (Psi (Psi.symm y')) = y
    rw [Psi.apply_symm_apply]
    rfl
  have hqU : q '' U = univ :=
    (cylinderSlab_image_eq_range q A c hc hqdeck).trans (range_eq_univ.mpr hqsurj)
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have himage : (UniversalCover.proj : UniversalCover M → M) ''
      ((Psi : SphereTwo × ℝ → UniversalCover M) '' U) = univ := by
    rw [← image_comp]
    exact hqU
  have hcover : riemannianVolumeMeasure (I := I) (M := M) g univ ≤
      riemannianVolumeMeasure (I := I) (M := UniversalCover M)
        (UniversalCover.liftedMetric (I := I) g)
        ((Psi : SphereTwo × ℝ → UniversalCover M) '' U) := by
    exact himage ▸ Comparison.Volume.universalCover_volume_image_le_geometry g
      ((Psi : SphereTwo × ℝ → UniversalCover M) '' U) (Psi.toHomeomorph.isOpenMap U hU)
  have hPhiMeas : MeasurableEmbedding (Psi : SphereTwo × ℝ → UniversalCover M) :=
    Psi.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hvolume : riemannianVolumeMeasure (I := (𝓡 2).prod 𝓘(ℝ, ℝ))
      (M := SphereTwo × ℝ) gP U =
      riemannianVolumeMeasure (I := I) (M := UniversalCover M)
        (UniversalCover.liftedMetric (I := I) g)
        ((Psi : SphereTwo × ℝ → UniversalCover M) '' U) := by
    have hpre : (Psi : SphereTwo × ℝ → UniversalCover M) ⁻¹'
        ((Psi : SphereTwo × ℝ → UniversalCover M) '' U) = U :=
      Set.preimage_image_eq U
        (show Function.Injective (Psi : SphereTwo × ℝ → UniversalCover M) from Psi.injective)
    exact (congrArg (riemannianVolumeMeasure (I := (𝓡 2).prod 𝓘(ℝ, ℝ))
      (M := SphereTwo × ℝ) gP) hpre).symm.trans
        ((Metric.Pullback.volumeMeasurePreserving_pullbackMetricCross
          (UniversalCover.liftedMetric (I := I) g) Psi).measure_preimage_emb hPhiMeas
            ((Psi : SphereTwo × ℝ → UniversalCover M) '' U))
  have hprodSeparate : ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      gP.inner (x, s) (v, a) (w, b) = h.inner x v w + a * b := by
    intro x s v w a b
    exact (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner
      (UniversalCover.liftedMetric (I := I) g) Psi (x, s) (v, a) (w, b)).trans
        (hproduct x s v w a b)
  calc
    riemannianVolumeMeasure (I := I) (M := M) g univ ≤
        riemannianVolumeMeasure (I := I) (M := UniversalCover M)
          (UniversalCover.liftedMetric (I := I) g)
          ((Psi : SphereTwo × ℝ → UniversalCover M) '' U) := hcover
    _ = riemannianVolumeMeasure (I := (𝓡 2).prod 𝓘(ℝ, ℝ))
        (M := SphereTwo × ℝ) gP U := hvolume.symm
    _ = ENNReal.ofReal (2 * |c|) *
        riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) h univ := by
      simp only [DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_product_real_of_inner_eq h gP hprodSeparate,
        DifferentialGeometry.Analysis.Integration.Measure.measure_cast_apply
          (@BorelSpace.measurable_eq (SphereTwo × ℝ) _
            (@Prod.instMeasurableSpace SphereTwo ℝ _ _) inferInstance)]
      change ((riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) h).prod
        (volume : Measure ℝ))
        (univ ×ˢ Ioo (-|c|) |c|) = _
      rw [Measure.prod_prod, Real.volume_Ioo, sub_neg_eq_add, ← two_mul, mul_comm]

end DifferentialGeometry.Geometry.Comparison.Volume

end
