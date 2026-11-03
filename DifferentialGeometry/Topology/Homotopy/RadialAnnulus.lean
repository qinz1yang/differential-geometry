module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

noncomputable section
open Set Metric
open scoped unitInterval

namespace DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radialAnnulus_homotopyEquiv_sphere (K : Set E) (c : E) (r : ℝ) (hr : 0 < r)
    (hS : Metric.sphere c r ⊆ K) (hK : Convex ℝ K) :
    ContinuousMap.HomotopyEquiv {x : E // x ∈ K ∧ r ≤ ‖x - c‖}
      ↥(Metric.sphere c r) := by
  have hsub : Continuous fun x : {x : E // x ∈ K ∧ r ≤ ‖x - c‖} => x.1 - c :=
    continuous_subtype_val.sub continuous_const
  have hne : ∀ x : {x : E // x ∈ K ∧ r ≤ ‖x - c‖}, x.1 - c ≠ 0 := by
    intro x h
    have := x.2.2
    rw [h, norm_zero] at this
    linarith
  let radial : C({x : E // x ∈ K ∧ r ≤ ‖x - c‖}, ↥(Metric.sphere c r)) :=
    ⟨fun x => ⟨c + r • NormedSpace.normalize (x.1 - c), by
      rw [Metric.mem_sphere, dist_eq_norm]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
        NormedSpace.norm_normalize (hne x), mul_one]⟩, by
      apply Continuous.subtype_mk
      have hnorm : Continuous fun x : {x : E // x ∈ K ∧ r ≤ ‖x - c‖} =>
          NormedSpace.normalize (x.1 - c) :=
        (hsub.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hne x))).smul hsub
      exact continuous_const.add (continuous_const.smul hnorm)⟩
  let incl : C(↥(Metric.sphere c r), {x : E // x ∈ K ∧ r ≤ ‖x - c‖}) :=
    ⟨fun z => ⟨z.1, hS z.2, by
      have hz := z.2
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      linarith⟩, continuous_subtype_val.subtype_mk _⟩
  have hcomp : radial.comp incl = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    have hzn : ‖z.1 - c‖ = r := by
      have hz := z.2
      rwa [Metric.mem_sphere, dist_eq_norm] at hz
    have hznz : z.1 - c ≠ 0 := by
      intro h
      rw [h, norm_zero] at hzn
      linarith
    change c + r • NormedSpace.normalize (z.1 - c) = z.1
    rw [NormedSpace.normalize, hzn, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  let hom : ContinuousMap.Homotopy (incl.comp radial) (ContinuousMap.id _) := {
    toFun p :=
      ⟨(1 - (p.1 : ℝ)) • (radial p.2).1 + (p.1 : ℝ) • p.2.1, by
        have hn : 0 < ‖p.2.1 - c‖ := hr.trans_le p.2.2.2
        let a : E := c + (r / ‖p.2.1 - c‖ : ℝ) • (p.2.1 - c)
        have ha : a ∈ Metric.sphere c r := by
          rw [Metric.mem_sphere, dist_eq_norm]
          dsimp [a]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hn.le),
            div_mul_cancel₀ r hn.ne']
        have hrad : (radial p.2).1 = a := by
          change c + r • NormedSpace.normalize (p.2.1 - c) = a
          rw [NormedSpace.normalize, smul_smul]
          dsimp [a]
          rw [div_eq_mul_inv]
        rw [hrad]
        have hline : (1 - (p.1 : ℝ)) • a + (p.1 : ℝ) • p.2.1 =
            AffineMap.lineMap a p.2.1 (p.1 : ℝ) := by
          rw [AffineMap.lineMap_apply_module]
        rw [hline]
        exact hK.lineMap_mem (hS ha) p.2.2.1 p.1.2, by
        have hn : 0 < ‖p.2.1 - c‖ := hr.trans_le p.2.2.2
        let u : E := NormedSpace.normalize (p.2.1 - c)
        let n : ℝ := ‖p.2.1 - c‖
        have hu : (radial p.2).1 - c = r • u := by
          change c + r • NormedSpace.normalize (p.2.1 - c) - c = r • u
          rw [add_sub_cancel_left]
        have hx : p.2.1 - c = n • u := by
          have := (NormedSpace.norm_smul_normalize (p.2.1 - c)).symm
          simpa only [u, n] using this
        have hu_norm : ‖u‖ = 1 := by
          simpa only [u] using NormedSpace.norm_normalize (x := p.2.1 - c) (hne p.2)
        have hc : (1 - (p.1 : ℝ)) • c + (p.1 : ℝ) • c = c := by
          rw [← add_smul]
          norm_num
        have hval : (1 - (p.1 : ℝ)) • (radial p.2).1 + (p.1 : ℝ) • p.2.1 - c =
            ((1 - (p.1 : ℝ)) * r + (p.1 : ℝ) * n) • u := by
          calc (1 - (p.1 : ℝ)) • (radial p.2).1 + (p.1 : ℝ) • p.2.1 - c
              = ((1 - (p.1 : ℝ)) • (radial p.2).1 + (p.1 : ℝ) • p.2.1) -
                  ((1 - (p.1 : ℝ)) • c + (p.1 : ℝ) • c) := by rw [hc]
            _ = ((1 - (p.1 : ℝ)) • (radial p.2).1 - (1 - (p.1 : ℝ)) • c) +
                  ((p.1 : ℝ) • p.2.1 - (p.1 : ℝ) • c) := by abel
            _ = (1 - (p.1 : ℝ)) • ((radial p.2).1 - c) + (p.1 : ℝ) • (p.2.1 - c) := by
                  rw [smul_sub, smul_sub]
            _ = (1 - (p.1 : ℝ)) • (r • u) + (p.1 : ℝ) • (n • u) := by rw [hu, hx]
            _ = ((1 - (p.1 : ℝ)) * r + (p.1 : ℝ) * n) • u := by
                  rw [smul_smul, smul_smul, ← add_smul]
        have hs : 0 ≤ (1 - (p.1 : ℝ)) * r + (p.1 : ℝ) * n :=
          add_nonneg (mul_nonneg (sub_nonneg.2 p.1.2.2) hr.le)
            (mul_nonneg p.1.2.1 hn.le)
        rw [hval, norm_smul, Real.norm_of_nonneg hs, hu_norm, mul_one]
        have hnle : r ≤ n := p.2.2.2
        nlinarith [p.1.2.1, p.1.2.2]⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      fun_prop
    map_zero_left x := by
      apply Subtype.ext
      change (1 - (0 : ℝ)) • (radial x).1 + (0 : ℝ) • x.1 = (radial x).1
      simp
    map_one_left x := by
      apply Subtype.ext
      change (1 - (1 : ℝ)) • (radial x).1 + (1 : ℝ) • x.1 = x.1
      simp }
  refine ⟨radial, incl, ⟨hom⟩, ?_⟩
  rw [hcomp]

end DifferentialGeometry.Topology
