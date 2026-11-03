module

public import Mathlib.MeasureTheory.Measure.Prod
public import DifferentialGeometry.Analysis.Calculus.Derivative.LocallyLipschitz
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.Density
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section


noncomputable section

open Filter MeasureTheory Set

open scoped Topology

namespace DifferentialGeometry.Analysis

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local instance instMeasurableSpaceSliceDifferentiability : MeasurableSpace E := borel E
local instance instBorelSpaceSliceDifferentiability : BorelSpace E := ⟨rfl⟩

theorem ae_differentiableAt_slices_of_locallyLipschitzOn
    {f : ℝ × E → ℝ} {W : Set E} {a c a' c' : ℝ}
    (hW : IsOpen W) (haa : a < a') (hcc : c' < c)
    (hlip : LocallyLipschitzOn (Icc a c ×ˢ W) f) :
    ∀ᵐ z ∂(volume.restrict (Ioc a' c')).prod
        ((DifferentialGeometry.Integral.Measure.modelHaar (E := E)).restrict W),
      DifferentiableAt ℝ (fun t : ℝ => f (t, z.2)) z.1 ∧
      DifferentiableAt ℝ (fun y : E => f (z.1, y)) z.2 := by
  have hopen : LocallyLipschitzOn (Ioo a c ×ˢ W) f :=
    hlip.mono fun _ hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2⟩
  have hdiff := hopen.ae_differentiableAt_of_isOpen
    (μ := (volume : Measure ℝ).prod
      (DifferentialGeometry.Integral.Measure.modelHaar (E := E)))
    (isOpen_Ioo.prod hW)
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_of_ae hdiff,
    ae_restrict_mem (measurableSet_Ioc.prod hW.measurableSet)] with z hz hzs
  have hzO : z ∈ Ioo a c ×ˢ W :=
    ⟨⟨haa.trans hzs.1.1, hzs.1.2.trans_lt hcc⟩, hzs.2⟩
  have hd : DifferentiableAt ℝ f z := hz hzO
  have ht := hd.comp z.1 (show DifferentiableAt ℝ (fun t : ℝ => (t, z.2)) z.1 from
    differentiableAt_id.prodMk (differentiableAt_const z.2))
  have hs := hd.comp z.2 (show DifferentiableAt ℝ (fun y : E => (z.1, y)) z.2 from
    (differentiableAt_const z.1).prodMk differentiableAt_id)
  exact ⟨ht, hs⟩

end

end DifferentialGeometry.Analysis
