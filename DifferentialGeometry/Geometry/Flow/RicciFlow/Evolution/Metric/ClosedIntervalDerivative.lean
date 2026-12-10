module

public import Mathlib.Topology.Algebra.MvPolynomial
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Analysis.Calculus.Derivative.Elementary
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciPairing

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem metric_inner_hasDerivWithinAt_on_closed_interval
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b t : ℝ} (hab : a < b) (hcarrier : Icc a b ⊆ D.carrier)
    (hregular : Ioo a b ⊆ D.regular) (ht : t ∈ Icc a b)
    (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (fun s => (S.metric s).inner x v w)
      (-2 * S.ricciAt t x (vec2 v w)) (Icc a b) t := by
  have hint (s : ℝ) (hs : s ∈ Ioo a b) :
      HasDerivAt (fun r => (S.metric r).inner x v w)
        (-2 * S.ricciAt s x (vec2 v w)) s :=
    metricDerivAt S hS ⟨s, hregular hs⟩ x v w
  have hRic : ContinuousOn (fun s => S.ricciAt s x (vec2 v w)) D.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hS.ricciCont.eval_continuous (P := {s : ℝ // s ∈ D.carrier})
      (τ := Subtype.val) (b := fun _ => x) continuous_subtype_val
      (fun s => s.2) continuous_const (v := fun i _ => vec2 v w i)
      (fun _ => continuous_const)
  have hsub : Ioo a b ⊆ D.carrier := Ioo_subset_Icc_self.trans hcarrier
  have hmetric (s : ℝ) (hs : s ∈ Icc a b) :
      ContinuousWithinAt (fun r => (S.metric r).inner x v w) (Ioo a b) s :=
    (hS.smoothMetric.coeff_cont x v w s (hcarrier hs)).mono hsub
  have hrhs (s : ℝ) (hs : s ∈ Icc a b) :
      ContinuousWithinAt (fun r => -2 * S.ricciAt r x (vec2 v w)) (Ioo a b) s :=
    continuousWithinAt_const.mul ((hRic s (hcarrier hs)).mono hsub)
  let f : ℝ → ℝ := fun s => (S.metric s).inner x v w
  have hdiff : DifferentiableOn ℝ f (Ioo a b) :=
    fun s hs => (hint s hs).differentiableAt.differentiableWithinAt
  have hla : Tendsto (deriv f) (𝓝[>] a) (𝓝 (-2 * S.ricciAt a x (vec2 v w))) :=
    ((hrhs a ⟨le_rfl, hab.le⟩).mono_of_mem_nhdsWithin
      (Ioo_mem_nhdsGT hab)).tendsto.congr'
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hab)
          fun s hs => (hint s hs).deriv.symm)
  have hlb : Tendsto (deriv f) (𝓝[<] b) (𝓝 (-2 * S.ricciAt b x (vec2 v w))) :=
    ((hrhs b ⟨hab.le, le_rfl⟩).mono_of_mem_nhdsWithin
      (Ioo_mem_nhdsLT hab)).tendsto.congr'
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hab)
          fun s hs => (hint s hs).deriv.symm)
  have hpair := DifferentialGeometry.Analysis.hasDerivWithinAt_Icc_endpoints_of_tendsto_deriv
    hab hdiff (hmetric a ⟨le_rfl, hab.le⟩)
      (hmetric b ⟨hab.le, le_rfl⟩) hla hlb
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simpa [f] using hpair.1
  · rcases lt_or_eq_of_le ht.2 with htb | htb
    · exact (hint t ⟨hat, htb⟩).hasDerivWithinAt
    · subst t
      simpa [f] using hpair.2

end DifferentialGeometry.RicciFlow
