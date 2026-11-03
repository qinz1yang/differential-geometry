module

public import DifferentialGeometry.Geometry.Metric.Pullback.CrossVolumeNaturality
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.LocalVolumeOrder
public import DifferentialGeometry.Geometry.Metric.OpenRestrictionVolume
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens
public import DifferentialGeometry.Topology.SigmaCompactOpen
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace Manifold Bundle MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [MeasurableSpace N] [BorelSpace N]

omit [CompleteSpace E] [MeasurableSpace N] [BorelSpace N] in
theorem volume_image_le_of_quadratic_bound
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (F : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    {A : Set M} (hA : MeasurableSet A) (hsource : A ⊆ F.source)
    {Q : ℝ} (hQ : 0 < Q)
    (hmetric : ∀ x ∈ A, ∀ v : TangentSpace I x,
      h.inner (F x) (mfderiv I I (F : M → N) x v)
        (mfderiv I I (F : M → N) x v) ≤ Q * g.inner x v v) :
    riemannianVolumeMeasure (I := I) (M := N) h ((F : M → N) '' A) ≤
      ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
        riemannianVolumeMeasure (I := I) (M := M) g A := by
  let U : Opens M := ⟨F.source, F.open_source⟩
  have hU : (U : Set M) ⊆ F.source := subset_rfl
  let V : Opens N := ⟨(F : M → N) '' (U : Set M), image_opens_isOpen F hU⟩
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let _ : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  let _ : MeasurableSpace V := borel V
  let _ : BorelSpace V := ⟨rfl⟩
  let e : U ≃ₘ⟮I, I⟯ V := PartialDiffeomorph.toOpensDiffeo F hU
  let B : Set U := (Subtype.val : U → M) ⁻¹' A
  let gU := g.restrictOpen U
  let hV := h.restrictOpen V
  let gP := Diffeomorph.pullbackMetricCross hV e
  have hB : MeasurableSet B := hA.preimage continuous_subtype_val.measurable
  have hvalB : (Subtype.val : U → M) '' B = A := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hx
      exact ⟨⟨x, hsource hx⟩, hx, rfl⟩
  have himage : (Subtype.val : V → N) '' ((e : U → V) '' B) =
      (F : M → N) '' A := by
    rw [Set.image_image]
    change (fun x : U => F (x : M)) '' B = (F : M → N) '' A
    rw [← Set.image_image, hvalB]
  have he : MeasurableEmbedding (e : U → V) :=
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpres := (DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.volumeMeasurePreserving_pullbackMetricCross hV e).measure_preimage_emb he
    ((e : U → V) '' B)
  rw [he.injective.preimage_image] at hpres
  have hcomp : ∀ x ∈ B, ∀ v : TangentSpace I x,
      gP.inner x v v ≤ Q * gU.inner x v v := by
    intro x hx v
    dsimp only [gP, gU, hV]
    rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner,
      SmoothRiemannianMetric.restrictOpen_inner]
    dsimp only [e]
    rw [PartialDiffeomorph.mfderiv_toOpensDiffeo]
    exact hmetric (x : M) hx v
  calc
    riemannianVolumeMeasure (I := I) (M := N) h ((F : M → N) '' A) =
        riemannianVolumeMeasure (I := I) (M := V) hV ((e : U → V) '' B) := by
      rw [DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_restrictOpen_apply, himage]
    _ = riemannianVolumeMeasure (I := I) (M := U) gP B := hpres.symm
    _ ≤ ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
        riemannianVolumeMeasure (I := I) (M := U) gU B :=
      DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_le_on gU gP hB hQ hcomp
    _ = ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
        riemannianVolumeMeasure (I := I) (M := M) g A := by
      rw [DifferentialGeometry.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_restrictOpen_apply, hvalB]

end DifferentialGeometry.Geometry.Metric
