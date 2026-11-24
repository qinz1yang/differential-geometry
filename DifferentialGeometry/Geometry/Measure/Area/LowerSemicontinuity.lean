module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Order.LiminfLimsup
public import DifferentialGeometry.Geometry.Measure.Area.EuclideanDisk
public import DifferentialGeometry.Analysis.Integration.Measure.LowerSemicontinuity

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open DifferentialGeometry.Topology (closedDisk)
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem continuous_euclideanAreaDensity_fderiv :
    Continuous fun A : ℂ →L[ℝ] E => twoJacobian (A 1) (A Complex.I) := by
  unfold twoJacobian
  fun_prop

theorem tendsto_euclideanAreaDensity_of_tendsto_fderiv {u : ℂ → E} {v : ℕ → ℂ → E} {z : ℂ}
    (h : Tendsto (fun j => fderiv ℝ (v j) z) atTop (𝓝 (fderiv ℝ u z))) :
    Tendsto (fun j => euclideanAreaDensity (v j) z) atTop (𝓝 (euclideanAreaDensity u z)) :=
  (continuous_euclideanAreaDensity_fderiv.tendsto (fderiv ℝ u z)).comp h

section FiniteDimensional

variable [FiniteDimensional ℝ E]

theorem lintegral_euclideanAreaDensity_le_liminf {u : ℂ → E} {v : ℕ → ℂ → E} {s : Set ℂ}
    (h : ∀ᵐ z ∂(volume.restrict s),
      Tendsto (fun j => euclideanAreaDensity (v j) z) atTop (𝓝 (euclideanAreaDensity u z))) :
    ∫⁻ z in s, ENNReal.ofReal (euclideanAreaDensity u z) ≤
      liminf (fun j => ∫⁻ z in s, ENNReal.ofReal (euclideanAreaDensity (v j) z)) atTop := by
  have hlim : ∀ᵐ z ∂(volume.restrict s),
      liminf (fun j => ENNReal.ofReal (euclideanAreaDensity (v j) z)) atTop =
        ENNReal.ofReal (euclideanAreaDensity u z) :=
    (h.mono fun z hz => (ENNReal.continuous_ofReal.tendsto _).comp hz).mono
      fun _ hx => hx.liminf_eq
  calc
    ∫⁻ z in s, ENNReal.ofReal (euclideanAreaDensity u z) =
        ∫⁻ z in s,
          liminf (fun j => ENNReal.ofReal (euclideanAreaDensity (v j) z)) atTop :=
      (lintegral_congr_ae hlim).symm
    _ ≤ liminf (fun j => ∫⁻ z in s,
          ENNReal.ofReal (euclideanAreaDensity (v j) z)) atTop :=
      lintegral_liminf_le' fun j =>
        (measurable_euclideanAreaDensity (v j)).ennreal_ofReal.aemeasurable

theorem euclideanArea_le_of_tendsto {u : ℂ → E} {v : ℕ → ℂ → E} {s : Set ℂ} {a : ℝ}
    (hint : ∀ j, IntegrableOn (euclideanAreaDensity (v j)) s)
    (h : ∀ᵐ z ∂(volume.restrict s),
      Tendsto (fun j => euclideanAreaDensity (v j) z) atTop (𝓝 (euclideanAreaDensity u z)))
    (ha : Tendsto (fun j => euclideanArea (v j) s) atTop (𝓝 a)) :
    euclideanArea u s ≤ a := by
  obtain ⟨B, hB⟩ := ha.isBoundedUnder_le
  have hbdd : ∃ B : ℝ, ∀ᶠ n in atTop,
      ∫ z in s, euclideanAreaDensity (v n) z ∂volume ≤ B :=
    ⟨B, by simpa only [Filter.eventually_map, Function.comp_apply, euclideanArea] using hB⟩
  have hmain := DifferentialGeometry.Analysis.integral_le_liminf_of_tendsto_ae_of_nonneg
    (f := euclideanAreaDensity u) (g := fun j => euclideanAreaDensity (v j))
    (measurable_euclideanAreaDensity u).aestronglyMeasurable hint
    (ae_of_all _ fun z => euclideanAreaDensity_nonneg u z)
    (fun j => ae_of_all _ fun z => euclideanAreaDensity_nonneg (v j) z)
    h hbdd
  have hlim : liminf (fun j => ∫ z in s, euclideanAreaDensity (v j) z ∂volume) atTop = a := by
    simpa only [euclideanArea] using ha.liminf_eq
  simpa only [euclideanArea, hlim] using hmain

theorem euclideanArea_le_of_tendsto_fderiv {u : ℂ → E} {v : ℕ → ℂ → E} {s : Set ℂ} {a : ℝ}
    (hint : ∀ j, IntegrableOn (euclideanAreaDensity (v j)) s)
    (h : ∀ᵐ z ∂(volume.restrict s),
      Tendsto (fun j => fderiv ℝ (v j) z) atTop (𝓝 (fderiv ℝ u z)))
    (ha : Tendsto (fun j => euclideanArea (v j) s) atTop (𝓝 a)) :
    euclideanArea u s ≤ a :=
  euclideanArea_le_of_tendsto hint
    (h.mono fun _ hz => tendsto_euclideanAreaDensity_of_tendsto_fderiv hz) ha

theorem euclideanArea_le_of_tendsto_fderiv_of_lipschitz {u : ℂ → E} {v : ℕ → ℂ → E} {s : Set ℂ}
    {a : ℝ} {C : ℝ≥0} [IsFiniteMeasure (volume.restrict s)] (hv : ∀ j, LipschitzWith C (v j))
    (h : ∀ᵐ z ∂(volume.restrict s),
      Tendsto (fun j => fderiv ℝ (v j) z) atTop (𝓝 (fderiv ℝ u z)))
    (ha : Tendsto (fun j => euclideanArea (v j) s) atTop (𝓝 a)) :
    euclideanArea u s ≤ a :=
  euclideanArea_le_of_tendsto_fderiv (fun j => integrableOn_euclideanAreaDensity (hv j) s) h ha

theorem euclideanArea_le_liminf {u : ℂ → E} {v : ℕ → ℂ → E} {s : Set ℂ}
    (hint : ∀ j, IntegrableOn (euclideanAreaDensity (v j)) s)
    (hbdd : ∃ B : ℝ, ∀ j, euclideanArea (v j) s ≤ B)
    (h : ∀ᵐ z ∂(volume.restrict s),
      Tendsto (fun j => euclideanAreaDensity (v j) z) atTop (𝓝 (euclideanAreaDensity u z))) :
    euclideanArea u s ≤ liminf (fun j => euclideanArea (v j) s) atTop := by
  obtain ⟨B, hB⟩ := hbdd
  have hmain := DifferentialGeometry.Analysis.integral_le_liminf_of_tendsto_ae_of_nonneg
    (f := euclideanAreaDensity u) (g := fun j => euclideanAreaDensity (v j))
    (measurable_euclideanAreaDensity u).aestronglyMeasurable hint
    (ae_of_all _ fun z => euclideanAreaDensity_nonneg u z)
    (fun j => ae_of_all _ fun z => euclideanAreaDensity_nonneg (v j) z)
    h ⟨B, Eventually.of_forall (by simpa only [euclideanArea] using hB)⟩
  simpa only [euclideanArea] using hmain

section Disk

attribute [local instance] DifferentialGeometry.Geometry.instIsFiniteMeasureComplexRestrictVolumeClosedBallOfNatReal_differentialGeometry

theorem euclideanDiskArea_le_of_tendsto_fderiv {u : closedDisk → E} {v : ℕ → closedDisk → E}
    {a : ℝ}
    (hint : ∀ j, IntegrableOn (euclideanAreaDensity (diskExtension (v j)))
      (Metric.closedBall 0 1))
    (h : ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0 : ℂ) 1)),
      Tendsto (fun j => fderiv ℝ (diskExtension (v j)) z) atTop
        (𝓝 (fderiv ℝ (diskExtension u) z)))
    (ha : Tendsto (fun j => euclideanDiskArea (v j)) atTop (𝓝 a)) :
    euclideanDiskArea u ≤ a :=
  euclideanArea_le_of_tendsto_fderiv hint h ha

theorem euclideanDiskArea_le_of_tendsto_fderiv_of_lipschitz {u : closedDisk → E}
    {v : ℕ → closedDisk → E} {a : ℝ} {C : ℝ≥0} (hv : ∀ j, LipschitzWith C (v j))
    (h : ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0 : ℂ) 1)),
      Tendsto (fun j => fderiv ℝ (diskExtension (v j)) z) atTop
        (𝓝 (fderiv ℝ (diskExtension u) z)))
    (ha : Tendsto (fun j => euclideanDiskArea (v j)) atTop (𝓝 a)) :
    euclideanDiskArea u ≤ a :=
  euclideanArea_le_of_tendsto_fderiv_of_lipschitz (s := Metric.closedBall 0 1)
    (fun j => diskExtension_lipschitz (hv j)) h ha

end Disk

end FiniteDimensional

end DifferentialGeometry.Geometry
