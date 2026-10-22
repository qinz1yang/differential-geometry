import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Parameters
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspExterior
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExteriorDiskComparisons
import DifferentialGeometry.Analysis.ODE.AreaUpperBarrier
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.MeridianTopBasic

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

open DifferentialGeometry.RicciFlow.LongTime

structure PrescribedCuspMeridianTop_CPQ {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} (cores : PersistentHyperbolicCores F K) where
  exterior : PersistentCuspExterior cores
  model : Fin cores.count
  port : Fin (exterior.truncation model).count
  loop : freeLoop Torus
  embedded : Topology.IsEmbedding loop
  smooth : ContMDiff 𝓘(ℝ, ℝ) torusModel ∞ (loopLift loop)
  geodesic : DifferentialGeometry.Geometry.Riemannian.Geodesic.IsGeodesic
    ((exterior.truncation model).cusp port).torusMetric (loopLift loop)
  primitive : ∃ e : FundamentalGroup Torus (loop 0) ≃*
      Multiplicative ℤ × Multiplicative ℤ, e (loopDegreeClass loop 1) = (Multiplicative.ofAdd 1, 1)
  short : ∃ L : ℝ, 0 < L ∧ L < 1 ∧ ∀ s : ℝ,
    let v := mfderiv 𝓘(ℝ, ℝ) torusModel (loopLift loop) s 1;
    ((exterior.truncation model).cusp port).torusMetric.inner (loopLift loop s) v v ≤ L ^ 2
  transported : (t : ℝ) → exterior.start ≤ t → freeLoop (postStage F.observation t).Carrier
  prescribed : ∀ t (ht : exterior.start ≤ t) x,
    transported t ht x = cores.map model t (exterior.after_cores.trans ht)
      ((exterior.truncation model).cuspMap port (loop x, halfZero))
  fills : ∀ t (ht : exterior.start ≤ t), ∃ u : C(closedDisk, (postStage F.observation t).Carrier),
    diskTrace u = transported t ht ∧ Set.range u ⊆ exterior.region t

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

def prescribedCuspMeridian_toTop_CPQ (M : PrescribedCuspMeridian cores) :
    PrescribedCuspMeridianTop_CPQ cores where
  exterior := M.exterior
  model := M.model
  port := M.port
  loop := M.loop
  embedded := M.embedded
  smooth := M.smooth
  geodesic := M.geodesic
  primitive := M.primitive
  short := M.short
  transported := M.transported
  prescribed := M.prescribed
  fills := fun t ht => by
    obtain ⟨u, hu⟩ := M.spans t ht
    exact ⟨u, hu.1, hu.2.2.2.1⟩

def PrescribedCuspMeridianTop_CPQ.toPrescribedCuspMeridian (M : PrescribedCuspMeridianTop_CPQ cores)
    (hP2 : ∀ (t : ℝ) (ht : M.exterior.start ≤ t),
      (∃ u : C(closedDisk, (postStage F.observation t).Carrier),
        diskTrace u = M.transported t ht ∧ Set.range u ⊆ M.exterior.region t) →
      ∃ u : C(closedDisk, (postStage F.observation t).Carrier),
        isExteriorSpanningDisk (M.exterior.region t) (M.transported t ht) u) :
    PrescribedCuspMeridian cores where
  exterior := M.exterior
  model := M.model
  port := M.port
  loop := M.loop
  embedded := M.embedded
  smooth := M.smooth
  geodesic := M.geodesic
  primitive := M.primitive
  short := M.short
  transported := M.transported
  prescribed := M.prescribed
  spans := fun t ht => hP2 t ht (M.fills t ht)

theorem nonempty_top_iff_CPQ (hP2 : ∀ (M : PrescribedCuspMeridianTop_CPQ cores) (t : ℝ)
    (ht : M.exterior.start ≤ t),
      (∃ u : C(closedDisk, (postStage F.observation t).Carrier),
        diskTrace u = M.transported t ht ∧ Set.range u ⊆ M.exterior.region t) →
      ∃ u : C(closedDisk, (postStage F.observation t).Carrier),
        isExteriorSpanningDisk (M.exterior.region t) (M.transported t ht) u) :
    Nonempty (PrescribedCuspMeridianTop_CPQ cores) ↔ Nonempty (PrescribedCuspMeridian cores) :=
  ⟨fun ⟨M⟩ => ⟨M.toPrescribedCuspMeridian (hP2 M)⟩, fun ⟨M⟩ => ⟨prescribedCuspMeridian_toTop_CPQ M⟩⟩

end DifferentialGeometry.RicciFlow.LongTime
