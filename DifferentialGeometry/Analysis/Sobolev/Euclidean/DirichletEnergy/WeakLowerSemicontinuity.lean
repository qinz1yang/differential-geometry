module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Bounded
public import DifferentialGeometry.External.DeGiorgi.WeakFormulation.SmoothTests
public import DifferentialGeometry.Topology.Order.LiminfSum
public import DifferentialGeometry.Analysis.Integration.Lp.Bilinear

@[expose] public section
section FoldedInnerProductSpaceWeakLowerSemicontinuity

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem norm_sq_le_liminf_of_tendsto_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {x : H} {u : ℕ → H}
    (h : ∀ z : H, Tendsto (fun n => inner ℝ (u n) z) atTop (𝓝 (inner ℝ x z))) :
    ‖x‖ ^ 2 ≤ liminf (fun n => ‖u n‖ ^ 2) atTop := by
  have hpt : ∀ z : H, ∃ C : ℝ, ∀ n, ‖(innerSL ℝ (u n)) z‖ ≤ C := by
    intro z
    have hz : Tendsto (fun n => (innerSL ℝ (u n)) z) atTop (𝓝 (inner ℝ x z)) := by
      simpa only [innerSL_apply_apply] using h z
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hz).exists_norm_le
    exact ⟨C, fun n => hC ((innerSL ℝ (u n)) z) ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  have hCnn : 0 ≤ C := (norm_nonneg (u 0)).trans (by
    simpa only [innerSL_apply_norm] using hC 0)
  have hnorm : ∀ n, ‖u n‖ ≤ C := by
    intro n
    simpa only [innerSL_apply_norm] using hC n
  have hq_le : ∀ n : ℕ, ‖u n‖ ^ 2 ≤ C ^ 2 := fun n =>
    pow_le_pow_left₀ (norm_nonneg (u n)) (hnorm n) 2
  have hq_upper : atTop.IsCoboundedUnder (· ≥ ·) (fun n : ℕ => ‖u n‖ ^ 2) :=
    isCoboundedUnder_ge_of_eventually_le (l := atTop)
      (f := fun n : ℕ => ‖u n‖ ^ 2) (x := C ^ 2) (Eventually.of_forall hq_le)
  have hq_lower : atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ => ‖u n‖ ^ 2) := by
    refine isBoundedUnder_of_eventually_ge (a := 0) ?_
    exact Eventually.of_forall fun n : ℕ => sq_nonneg (‖u n‖)
  have hmap : (liminf (fun n => ‖u n‖ ^ 2) atTop + ‖x‖ ^ 2) / 2 =
      liminf (fun n => (‖u n‖ ^ 2 + ‖x‖ ^ 2) / 2) atTop := by
    have hc : ContinuousAt (fun t : ℝ => (t + ‖x‖ ^ 2) / 2)
        (liminf (fun n => ‖u n‖ ^ 2) atTop) := by fun_prop
    have hm := Monotone.map_liminf_of_continuousAt (F := atTop)
      (f := fun t : ℝ => (t + ‖x‖ ^ 2) / 2) (fun a b hab => by linarith)
      (fun n => ‖u n‖ ^ 2) hc hq_upper hq_lower
    have hfun : (fun n => (‖u n‖ ^ 2 + ‖x‖ ^ 2) / 2) =
        (fun t : ℝ => (t + ‖x‖ ^ 2) / 2) ∘ (fun n => ‖u n‖ ^ 2) := rfl
    rw [hfun]
    exact hm
  have hinner : Tendsto (fun n => inner ℝ (u n) x) atTop (𝓝 (‖x‖ ^ 2)) := by
    simpa only [real_inner_self_eq_norm_sq] using h x
  have hlim : liminf (fun n => inner ℝ (u n) x) atTop = ‖x‖ ^ 2 := hinner.liminf_eq
  have hle : liminf (fun n => inner ℝ (u n) x) atTop ≤
      liminf (fun n => (‖u n‖ ^ 2 + ‖x‖ ^ 2) / 2) atTop := by
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_) hinner.isBoundedUnder_ge ?_
    · have h1 : inner ℝ (u n) x ≤ ‖u n‖ * ‖x‖ := real_inner_le_norm _ _
      have h2 : 2 * (‖u n‖ * ‖x‖) ≤ ‖u n‖ ^ 2 + ‖x‖ ^ 2 := by
        nlinarith only [sq_nonneg (‖u n‖ - ‖x‖)]
      linarith
    · refine isCoboundedUnder_ge_of_eventually_le (l := atTop)
        (f := fun n : ℕ => (‖u n‖ ^ 2 + ‖x‖ ^ 2) / 2)
        (x := (C ^ 2 + ‖x‖ ^ 2) / 2) (Eventually.of_forall fun n => ?_)
      nlinarith only [hq_le n]
  rw [hlim, ← hmap] at hle
  linarith

end DifferentialGeometry.Analysis.InnerProductSpace

end
end FoldedInnerProductSpaceWeakLowerSemicontinuity


noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Y" => Lp E 2 (volume.restrict Ω)

theorem gradLpOfWitness_eq_add_of_sub (hΩ : IsOpen Ω)
    {u b : E → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hb : DeGiorgi.MemW1pWitness 2 b Ω)
    (hd : DeGiorgi.MemW1pWitness 2 (fun x => u x - b x) Ω) :
    DeGiorgi.gradLpOfWitness hu = DeGiorgi.gradLpOfWitness hd +
      DeGiorgi.gradLpOfWitness hb := by
  have hcoord (i : Fin d) :
      (fun x => hu.weakGrad x i) =ᵐ[volume.restrict Ω]
        (fun x => hd.weakGrad x i + hb.weakGrad x i) := by
    apply DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ (hu.isWeakGrad i)
      (by simpa only [DeGiorgi.MemW1pWitness.add, PiLp.add_apply, sub_add_cancel] using
        (hd.add hb).isWeakGrad i)
      ((hu.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    exact (((hd.add hb).weakGrad_component_memLp i).locallyIntegrable (by norm_num))
  apply Lp.ext
  filter_upwards [hu.weakGrad_memLp.coeFn_toLp,
    hd.weakGrad_memLp.coeFn_toLp, hb.weakGrad_memLp.coeFn_toLp,
    Lp.coeFn_add (DeGiorgi.gradLpOfWitness hd) (DeGiorgi.gradLpOfWitness hb),
    ae_all_iff.mpr hcoord] with x hux hdx hbx hadd hx
  rw [hadd]
  change hu.weakGrad_memLp.toLp hu.weakGrad x =
    hd.weakGrad_memLp.toLp hd.weakGrad x + hb.weakGrad_memLp.toLp hb.weakGrad x
  rw [hux, hdx, hbx]
  exact PiLp.ext hx

theorem norm_gradLpOfWitness_sq_le_liminf_of_weak_sub (hΩ : IsOpen Ω)
    {u : ℕ → E → ℝ} {v b : E → ℝ}
    (hu : ∀ n, DeGiorgi.MemW1pWitness 2 (u n) Ω)
    (hv : DeGiorgi.MemW1pWitness 2 v Ω)
    (hb : DeGiorgi.MemW1pWitness 2 b Ω)
    (hdu : ∀ n, DeGiorgi.MemW1pWitness 2 (fun x => u n x - b x) Ω)
    (hdv : DeGiorgi.MemW1pWitness 2 (fun x => v x - b x) Ω)
    (hweak : ∀ z : Y, Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hdu n)) z)
      atTop (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness hdv) z))) :
    ‖DeGiorgi.gradLpOfWitness hv‖ ^ 2 ≤
      liminf (fun n => ‖DeGiorgi.gradLpOfWitness (hu n)‖ ^ 2) atTop := by
  have hfull (z : Y) : Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hu n)) z)
      atTop (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness hv) z)) := by
    simp only [gradLpOfWitness_eq_add_of_sub hΩ (hu _) hb (hdu _),
      gradLpOfWitness_eq_add_of_sub hΩ hv hb hdv, inner_add_left]
    exact (hweak z).add_const _
  exact DifferentialGeometry.Analysis.InnerProductSpace.norm_sq_le_liminf_of_tendsto_inner
    (x := DeGiorgi.gradLpOfWitness hv)
    (u := fun n => DeGiorgi.gradLpOfWitness (hu n)) hfull

theorem norm_gradLpOfWitness_sq_eq_integral
    {u : E → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω) :
    ‖DeGiorgi.gradLpOfWitness hu‖ ^ 2 = ∫ x in Ω, ‖hu.weakGrad x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (DeGiorgi.gradLpOfWitness hu)]
  change (∫ x in Ω, inner ℝ (DeGiorgi.gradLpOfWitness hu x)
    (DeGiorgi.gradLpOfWitness hu x)) = _
  apply integral_congr_ae
  filter_upwards [hu.weakGrad_memLp.coeFn_toLp] with x hx
  change inner ℝ (hu.weakGrad_memLp.toLp hu.weakGrad x)
    (hu.weakGrad_memLp.toLp hu.weakGrad x) = _
  rw [hx, real_inner_self_eq_norm_sq]

theorem sum_norm_gradLpOfWitness_sq_le_liminf_of_weak_sub
    {ι : Type*} [Fintype ι] (hΩ : IsOpen Ω)
    {u : ℕ → E → EuclideanSpace ℝ ι} {v b : E → EuclideanSpace ℝ ι}
    (hu : ∀ i n, DeGiorgi.MemW1pWitness 2 (fun x => u n x i) Ω)
    (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω)
    (hb : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => b x i) Ω)
    (hdu : ∀ i n, DeGiorgi.MemW1pWitness 2 (fun x => u n x i - b x i) Ω)
    (hdv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i - b x i) Ω)
    {C : ℝ} (hbound : ∀ n, ∑ i, ‖DeGiorgi.gradLpOfWitness (hu i n)‖ ^ 2 ≤ C)
    (hweak : ∀ i (z : Y), Tendsto
      (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hdu i n)) z)
      atTop (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hdv i)) z))) :
    (∑ i, ‖DeGiorgi.gradLpOfWitness (hv i)‖ ^ 2) ≤
      liminf (fun n => ∑ i, ‖DeGiorgi.gradLpOfWitness (hu i n)‖ ^ 2) atTop := by
  classical
  let q (i : ι) (n : ℕ) := ‖DeGiorgi.gradLpOfWitness (hu i n)‖ ^ 2
  have hlo (i : ι) : IsBoundedUnder (· ≥ ·) atTop (q i) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n in atTop, 0 ≤ q i n
    exact Eventually.of_forall fun n => sq_nonneg _
  have hhi (i : ι) : IsBoundedUnder (· ≤ ·) atTop (q i) := by
    refine ⟨C, ?_⟩
    change ∀ᶠ n in atTop, q i n ≤ C
    exact Eventually.of_forall fun n =>
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖DeGiorgi.gradLpOfWitness (hu j n)‖)
        (Finset.mem_univ i)).trans (hbound n)
  have hlsc (i : ι) : ‖DeGiorgi.gradLpOfWitness (hv i)‖ ^ 2 ≤ liminf (q i) atTop :=
    norm_gradLpOfWitness_sq_le_liminf_of_weak_sub hΩ (hu i) (hv i) (hb i)
      (hdu i) (hdv i) (hweak i)
  have hsum := sum_liminf_le Finset.univ q (fun i _ => hlo i) (fun i _ => hhi i)
  have heq : (∑ i, q i) = (fun n => ∑ i, q i n) := by
    funext n
    exact Finset.sum_apply n Finset.univ q
  rw [heq] at hsum
  exact (Finset.sum_le_sum fun i _ => hlsc i).trans hsum

end DifferentialGeometry.Analysis.Sobolev.Euclidean
