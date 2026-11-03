module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Completeness.IteratedSobolevQuot
import all DifferentialGeometry.Analysis.Sobolev.Euclidean.Completeness.IteratedSobolevQuot

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ} {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable [Fact (IsOpen Ω)] [Fact (1 ≤ p)]

abbrev W1p (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) [Fact (IsOpen Ω)] : Type _ :=
  EuclidWkpQ (d := d) 1 p Fact.out Ω

@[reducible] noncomputable instance w1pNormedAddCommGroup :
    NormedAddCommGroup (W1p (d := d) p Ω) :=
  ewkpNormedGroup (d := d) 1 p Fact.out Ω

@[reducible] noncomputable instance w1pNormedSpace :
    NormedSpace ℝ (W1p (d := d) p Ω) :=
  ewkpNormedSpace (d := d) 1 p Fact.out Ω

noncomputable def weakPartialFun (k : Fin d) :
    W1p (d := d) p Ω → Lp ℝ p (volume.restrict Ω) :=
  Quotient.lift
    (fun u : EuclidWkp (d := d) 1 p Fact.out Ω =>
      (chosenWeakPartialOrZero_memLp_of_mem
        (d := d) (Ω := Ω) (MemWkp.one_iff_memW1p.mp u.2) k).toLp
        (chosenWeakPartialOrZero (d := d) p k u.1 Ω))
    (by
      intro u v huv
      apply Lp.ext
      have hcongr := chosenWeakPartialOrZero_ae_congr (d := d) (show 1 ≤ p from Fact.out) (show IsOpen Ω from Fact.out)
        (Ω := Ω) (u := u.1) (v := v.1) huv k
      exact (MemLp.coeFn_toLp _).trans (hcongr.trans (MemLp.coeFn_toLp _).symm))

theorem weakPartialFun_add (k : Fin d) (a b : W1p (d := d) p Ω) :
    weakPartialFun (d := d) (p := p) (Ω := Ω) k (a + b) =
      weakPartialFun (d := d) (p := p) (Ω := Ω) k a +
        weakPartialFun (d := d) (p := p) (Ω := Ω) k b := by
  refine Quotient.inductionOn₂ a b ?_
  intro u v
  change weakPartialFun (d := d) (p := p) (Ω := Ω) k
      (Quotient.mk (euclidWkpSetoid (d := d) 1 p Fact.out Ω) (u + v)) =
    weakPartialFun (d := d) (p := p) (Ω := Ω) k
        (Quotient.mk (euclidWkpSetoid (d := d) 1 p Fact.out Ω) u) +
      weakPartialFun (d := d) (p := p) (Ω := Ω) k
        (Quotient.mk (euclidWkpSetoid (d := d) 1 p Fact.out Ω) v)
  unfold weakPartialFun
  simp only [Quotient.lift_mk]
  apply Lp.ext
  have hLu := MemLp.coeFn_toLp
    (chosenWeakPartialOrZero_memLp_of_mem (d := d) (Ω := Ω)
      (MemWkp.one_iff_memW1p.mp (u + v).2) k)
  have hLv := MemLp.coeFn_toLp
    (chosenWeakPartialOrZero_memLp_of_mem (d := d) (Ω := Ω)
      (MemWkp.one_iff_memW1p.mp u.2) k)
  have hLw := MemLp.coeFn_toLp
    (chosenWeakPartialOrZero_memLp_of_mem (d := d) (Ω := Ω)
      (MemWkp.one_iff_memW1p.mp v.2) k)
  have hadd := chosenWeakPartialOrZero_add_ae (d := d) (show 1 ≤ p from Fact.out) (show IsOpen Ω from Fact.out)
    (Ω := Ω) (u := u.1) (v := v.1)
    (MemWkp.one_iff_memW1p.mp u.2) (MemWkp.one_iff_memW1p.mp v.2) k
  have hcoe := Lp.coeFn_add
    ((chosenWeakPartialOrZero_memLp_of_mem (d := d) (Ω := Ω)
      (MemWkp.one_iff_memW1p.mp u.2) k).toLp
        (chosenWeakPartialOrZero (d := d) p k u.1 Ω))
    ((chosenWeakPartialOrZero_memLp_of_mem (d := d) (Ω := Ω)
      (MemWkp.one_iff_memW1p.mp v.2) k).toLp
        (chosenWeakPartialOrZero (d := d) p k v.1 Ω))
  refine hLu.trans ?_
  refine hadd.trans ?_
  exact (Filter.EventuallyEq.add hLv hLw).symm.trans hcoe.symm

theorem weakPartialFun_smul (k : Fin d) (c : ℝ) (a : W1p (d := d) p Ω) :
    weakPartialFun (d := d) (p := p) (Ω := Ω) k (c • a) =
      c • weakPartialFun (d := d) (p := p) (Ω := Ω) k a := by
  refine Quotient.inductionOn a ?_
  intro u
  change weakPartialFun (d := d) (p := p) (Ω := Ω) k
      (Quotient.mk (euclidWkpSetoid (d := d) 1 p Fact.out Ω) (c • u)) =
    c • weakPartialFun (d := d) (p := p) (Ω := Ω) k
      (Quotient.mk (euclidWkpSetoid (d := d) 1 p Fact.out Ω) u)
  unfold weakPartialFun
  simp only [Quotient.lift_mk]
  apply Lp.ext
  have hLu := MemLp.coeFn_toLp
    (chosenWeakPartialOrZero_memLp_of_mem (d := d) (Ω := Ω)
      (MemWkp.one_iff_memW1p.mp (c • u).2) k)
  have hLv := MemLp.coeFn_toLp
    (chosenWeakPartialOrZero_memLp_of_mem (d := d) (Ω := Ω)
      (MemWkp.one_iff_memW1p.mp u.2) k)
  have hsmul := chosenWeakPartialOrZero_const_smul_ae (d := d) (show 1 ≤ p from Fact.out) (show IsOpen Ω from Fact.out)
    (Ω := Ω) (u := u.1) (MemWkp.one_iff_memW1p.mp u.2) c k
  have hcoe := Lp.coeFn_smul c
    ((chosenWeakPartialOrZero_memLp_of_mem (d := d) (Ω := Ω)
      (MemWkp.one_iff_memW1p.mp u.2) k).toLp
        (chosenWeakPartialOrZero (d := d) p k u.1 Ω))
  refine hLu.trans ?_
  refine hsmul.trans ?_
  refine (hLv.const_smul c).symm.trans ?_
  exact hcoe.symm

noncomputable def weakPartialLinearMap (k : Fin d) :
    W1p (d := d) p Ω →ₗ[ℝ] Lp ℝ p (volume.restrict Ω) where
  toFun := weakPartialFun (d := d) (p := p) (Ω := Ω) k
  map_add' := weakPartialFun_add (d := d) (p := p) (Ω := Ω) k
  map_smul' := weakPartialFun_smul (d := d) (p := p) (Ω := Ω) k

private noncomputable def w1pNorm (a : W1p (d := d) p Ω) : ℝ :=
  @Norm.norm (W1p (d := d) p Ω)
    (NormedAddCommGroup.toNorm (E := W1p (d := d) p Ω)) a

private theorem weakPartialLinearMap_norm_le (k : Fin d) (a : W1p (d := d) p Ω) :
    ‖weakPartialLinearMap (d := d) (p := p) (Ω := Ω) k a‖ ≤ w1pNorm (d := d) (p := p) (Ω := Ω) a := by
  refine Quotient.inductionOn a ?_
  intro u
  change ‖weakPartialFun (d := d) (p := p) (Ω := Ω) k
      (Quotient.mk (euclidWkpSetoid (d := d) 1 p Fact.out Ω) u)‖ ≤
    (ewkpNorm (d := d) 1 p Fact.out Ω
      (Quotient.mk (euclidWkpSetoid (d := d) 1 p Fact.out Ω) u)).toReal
  rw [show ewkpNorm (d := d) 1 p Fact.out Ω
      (Quotient.mk (euclidWkpSetoid (d := d) 1 p Fact.out Ω) u) =
      iteratedWeakSobolevNorm (d := d) 1 p u.1 Ω from rfl]
  unfold weakPartialFun
  simp only [Quotient.lift_mk]
  rw [MeasureTheory.Lp.norm_toLp]
  change (eLpNorm (chosenWeakPartialOrZero (d := d) p k u.1 Ω) p
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω)).toReal ≤
    (iteratedWeakSobolevNorm (d := d) 1 p u.1 Ω).toReal
  refine ENNReal.toReal_mono (ne_of_lt ?_) ?_
  · exact wkpNorm_lt_top_of_memWkp (d := d) u.2
  · simpa only [wkpNorm_zero] using
      (wkpNorm_chosenWeakPartial_le_wkpNorm_succ (d := d) (k := 0) (p := p) (Ω := Ω) u.1 k)

noncomputable def weakPartialCLM (k : Fin d) :
    W1p (d := d) p Ω →L[ℝ] Lp ℝ p (volume.restrict Ω) :=
  (weakPartialLinearMap (d := d) (p := p) (Ω := Ω) k).mkContinuous 1
    (fun a => by
      rw [show ‖a‖ = w1pNorm (d := d) (p := p) (Ω := Ω) a from rfl]
      simpa using weakPartialLinearMap_norm_le (d := d) (p := p) (Ω := Ω) k a)

theorem weakPartialCLM_apply (k : Fin d) (u : W1p (d := d) p Ω) :
    weakPartialCLM (d := d) (p := p) (Ω := Ω) k u =
      (chosenWeakPartialOrZero_memLp_of_mem (d := d) (Ω := Ω)
        (MemWkp.one_iff_memW1p.mp (Quotient.out u).2) k).toLp
        (chosenWeakPartialOrZero (d := d) p k (Quotient.out u).1 Ω) := by
  conv_lhs => rw [← emk_erep (d := d) 1 p (Fact.out : 1 ≤ p) Ω u]
  rfl

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
