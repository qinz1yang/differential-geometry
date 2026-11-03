module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem classicalPartial_memWkp_and_wkpNorm_le
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hu_mem : MemWkp (d := d) (k + 1) p u Ω) (l : Fin d) :
    MemWkp (d := d) k p
        (fun x => (fderiv ℝ u x) (EuclideanSpace.single l 1)) Ω ∧
      iteratedWeakSobolevNorm (d := d) k p
          (fun x => (fderiv ℝ u x) (EuclideanSpace.single l 1)) Ω ≤
        iteratedWeakSobolevNorm (d := d) (k + 1) p u Ω := by
  classical
  have hu_W1 : DeGiorgi.MemW1p (d := d) p u Ω := hu_mem.memW1p
  have h_ae := chosenWeakPartial_smooth_ae_eq (d := d) hp hΩ hu hu_W1 l
  constructor
  · have h_chosen_mem : MemWkp (d := d) k p
        (chosenWeakPartialOrZero (d := d) p l u Ω) Ω :=
      hu_mem.chosenWeakPartial_mem l
    exact (MemWkp_congr_ae (d := d) hp hΩ h_ae).mp h_chosen_mem
  · rw [← wkpNorm_congr_ae (d := d) hp hΩ h_ae]
    exact wkpNorm_chosenWeakPartial_le_wkpNorm_succ (d := d) k u l

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry

end
