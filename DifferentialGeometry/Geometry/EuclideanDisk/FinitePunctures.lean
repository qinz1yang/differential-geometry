module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import DifferentialGeometry.Topology.ClosedBall.Punctures
public import Mathlib.Analysis.CStarAlgebra.Classes
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk

@[expose] public section

open Set Metric DifferentialGeometry.Topology
open scoped InnerProductSpace

namespace DifferentialGeometry.Geometry

theorem isPreconnected_closedDisk_compl_of_finite {D : Set closedDisk} (hD : D.Finite)
    (hinterior : ∀ z ∈ D, ‖(z : ℂ)‖ < 1) : IsPreconnected (Dᶜ : Set closedDisk) := by
  let S : Set ℂ := Subtype.val '' D
  have hS : S.Finite := hD.image Subtype.val
  have hS' : ∀ y ∈ S, ‖y - 0‖ < 1 := by
    rintro y ⟨z, hz, rfl⟩
    simpa using hinterior z hz
  have hfin : 2 ≤ Module.finrank ℝ ℂ := by
    exact Complex.finrank_real_complex.ge
  have hball : IsPreconnected (Metric.closedBall (0 : ℂ) 1 \ S) :=
    isPreconnected_closedBall_diff_finite (E := ℂ) (x := 0) (r := 1) hfin (by norm_num) hS hS'
  have himage : Subtype.val '' (Dᶜ : Set closedDisk) =
      Metric.closedBall (0 : ℂ) 1 \ S := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z.property, ?_⟩
      rintro ⟨w, hw, hwz⟩
      exact hz (Subtype.ext hwz ▸ hw)
    · rintro ⟨hx, hxS⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      intro hxD
      exact hxS ⟨⟨x, hx⟩, hxD, rfl⟩
  rw [← himage] at hball
  exact _root_.Topology.IsInducing.subtypeVal.isPreconnected_image.mp hball

end DifferentialGeometry.Geometry
