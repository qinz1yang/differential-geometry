import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.WindowGluing
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Sobolev.ReferenceSolutions

noncomputable section
open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.RicciFlow.Extinction.CurveShortening

open private
  fixedAmbientSobolev
  DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion.fixedAmbientSobolev
  continuous_fixedAmbientSobolev
  DifferentialGeometry.RicciFlow.Extinction.CurveShortening.SmoothImmersion.continuous_fixedAmbientSobolev from
  DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Sobolev.ReferenceSolutions

namespace DifferentialGeometry.Geometry.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}

theorem continuousOn_fixedAmbientSobolev_slice
    (e : DifferentialGeometry.RicciFlow.Extinction.Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {a b : ℝ} (hab : a < b) {c : CurveMap M}
    (hc : c.SmoothOn (I := I) (Icc a b))
    (hi : c.ImmersedOn (I := I) (Icc a b)) :
    Continuous (fun t : Icc a b =>
      fixedAmbientSobolev e g₀ (SmoothImmersion.slice c hc hi t.val t.property)) := by
  let : TopologicalSpace (SmoothImmersion (I := I) (M := M)) := smoothImmersionTopology e
  let : TopologicalSpace (CurveMap M) := smoothCylinderTopology e (Icc a b)
  have hconst : @Continuous Unit (CurveMap M) inferInstance
      (smoothCylinderTopology e (Icc a b)) (fun _ => c) := continuous_const
  have hpair : Continuous (fun q : Unit × Icc a b =>
      SmoothImmersion.slice c hc hi q.2.val q.2.property) :=
    continuous_iff_continuousAt.mpr fun q =>
      continuousAt_slice_smoothImmersion e hab hconst (fun _ => hc) (fun _ => hi) q
  have hslice : Continuous (fun t : Icc a b =>
      SmoothImmersion.slice c hc hi t.val t.property) :=
    hpair.comp ((continuous_const : Continuous (fun _ : Icc a b => ())).prodMk continuous_id)
  exact (continuous_fixedAmbientSobolev e g₀).comp hslice

end DifferentialGeometry.Geometry.CurveShortening
