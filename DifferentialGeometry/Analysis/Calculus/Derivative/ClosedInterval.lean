module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import DifferentialGeometry.Analysis.TimeInterval

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivWithinAt_Icc_endpoints_of_tendsto_deriv
    {f : ℝ → E} {a b : ℝ} {La Lb : E} (hab : a < b)
    (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hfa : ContinuousWithinAt f (Ioo a b) a)
    (hfb : ContinuousWithinAt f (Ioo a b) b)
    (hla : Tendsto (deriv f) (𝓝[>] a) (𝓝 La))
    (hlb : Tendsto (deriv f) (𝓝[<] b) (𝓝 Lb)) :
    HasDerivWithinAt f La (Icc a b) a ∧ HasDerivWithinAt f Lb (Icc a b) b := by
  constructor
  · exact (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hfa
      (Ioo_mem_nhdsGT hab) hla).mono Icc_subset_Ici_self
  · exact (hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hfb
      (Ioo_mem_nhdsLT hab) hlb).mono Icc_subset_Iic_self


theorem derivWithin_abs_Icc_inter_Iic_ne_derivWithin_abs_Icc :
    derivWithin (fun s : ℝ => |s|) (Set.Icc (-1 : ℝ) 1 ∩ Set.Iic 0) 0 ≠
      derivWithin (fun s : ℝ => |s|) (Set.Icc (-1 : ℝ) 1) 0 := by
  have hset : Set.Icc (-1 : ℝ) 1 ∩ Set.Iic 0 = Set.Icc (-1 : ℝ) 0 := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by linarith⟩, h2⟩
  have hleft : derivWithin (fun s : ℝ => |s|) (Set.Icc (-1 : ℝ) 1 ∩ Set.Iic 0) 0 = -1 := by
    rw [hset]
    have hder : HasDerivWithinAt (fun s : ℝ => |s|) (-1) (Set.Icc (-1 : ℝ) 0) 0 :=
      (hasDerivWithinAt_neg (0 : ℝ) (Set.Icc (-1 : ℝ) 0)).congr_of_mem
        (fun s hs => abs_of_nonpos hs.2) ⟨by norm_num, le_rfl⟩
    exact hder.derivWithin
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) 0 ⟨by norm_num, le_rfl⟩)
  have hright : derivWithin (fun s : ℝ => |s|) (Set.Icc (-1 : ℝ) 1) 0 = 0 := by
    have hnot : ¬ DifferentiableWithinAt ℝ (fun s : ℝ => |s|) (Set.Icc (-1 : ℝ) 1) 0 :=
      fun hd => not_differentiableAt_abs_zero
        (hd.differentiableAt (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)))
    rw [derivWithin_zero_of_not_differentiableWithinAt hnot]
  rw [hleft, hright]
  norm_num

theorem derivWithin_id_closedOpen_leftEndpoint (T : ℝ) (hT : 0 < T) :
    derivWithin (fun s : ℝ => s) ((DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen 0 T hT).carrier ∩ Set.Iic 0) 0 =
        0 ∧
      derivWithin (fun s : ℝ => s) (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen 0 T hT).carrier 0 = 1 := by
  refine ⟨DifferentialGeometry.Geometry.Curvature.derivWithin_closedOpen_inter_Iic_leftEndpoint (fun s : ℝ => s) hT, ?_⟩
  exact ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Ico (0 : ℝ) T 0 ⟨le_rfl, hT⟩)

theorem not_forall_derivWithin_inter_Iic_eq :
    ¬ (∀ (f : ℝ → ℝ) (s : Set ℝ) (t : ℝ), derivWithin f (s ∩ Set.Iic t) t = derivWithin f s t) :=
  fun h => derivWithin_abs_Icc_inter_Iic_ne_derivWithin_abs_Icc
    (h (fun s : ℝ => |s|) (Set.Icc (-1 : ℝ) 1) 0)
end DifferentialGeometry.Analysis
