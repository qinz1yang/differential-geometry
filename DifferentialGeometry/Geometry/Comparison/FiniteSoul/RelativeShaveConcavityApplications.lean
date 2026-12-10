module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.ClosedGeodesicSlice
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.RelativeInteriorSpec
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.ShaveFootPoint
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.ShaveHinge
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.ShaveOrthogonalShift
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.TransverseShiftGeneral
public import DifferentialGeometry.Geometry.Metric.InnerProductPositivity
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

public section

section
set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem snd_mem_sliceTangent_of_right
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (p : TangentBundle I M) {t δ : ℝ} (hδ : 0 < δ)
    (h : ∀ τ ∈ Ioo t (t + δ), (g.geodesicFlow p τ).proj ∈ S) :
    (g.geodesicFlow p t).snd ∈ sliceTangent I S (g.geodesicFlow p t).proj := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  refine snd_mem_sliceTangent_of_eventually g hr1 (g.geodesicFlow p t)
    (fun s => by rw [hD]; exact mem_univ _) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  rw [← geodesicFlow_add_of_complete g hr hnorm]
  exact h _ ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem snd_mem_sliceTangent_of_left
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S : Set M} (p : TangentBundle I M) {t δ : ℝ} (hδ : 0 < δ)
    (h : ∀ τ ∈ Ioo (t - δ) t, (g.geodesicFlow p τ).proj ∈ S) :
    (g.geodesicFlow p t).snd ∈ sliceTangent I S (g.geodesicFlow p t).proj := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  set P := g.geodesicFlow p t with hP
  have hneg : ((-1 : ℝ) • P.snd : TangentSpace I P.proj) ∈ sliceTangent I S P.proj := by
    refine snd_mem_sliceTangent_of_eventually g hr1
      (⟨P.proj, (-1 : ℝ) • P.snd⟩ : TangentBundle I M) (fun s => by rw [hD]; exact mem_univ _) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    rw [proj_geodesicFlow_neg_snd g hr hnorm P s, hP, ← geodesicFlow_add_of_complete g hr hnorm]
    exact h _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h2 := (sliceTangent I S P.proj).smul_mem (-1 : ℝ) hneg
  rwa [smul_smul, show (-1 : ℝ) * (-1) = 1 by norm_num, one_smul] at h2

theorem IsTotallyConvexFinite.proj_geodesicFlow_mem_maxSliceLocusOfOrder_of_end
    {g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _)}
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hconv : IsTotallyConvexFinite g C) (p : TangentBundle I M) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hp : p.proj ∈ C) (hend : (g.geodesicFlow p ℓ).proj ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) :
    ∀ t ∈ Ioc 0 ℓ, (g.geodesicFlow p t).proj ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C := by
  have hmaps : ∀ t ∈ Icc 0 ℓ, (g.geodesicFlow p t).proj ∈ C :=
    hconv p ℓ hℓ.le hp (maxSliceLocusOfOrder_subset hend)
  intro t ht
  rcases eq_or_lt_of_le ht.2 with htℓ | htℓ
  · rw [htℓ]; exact hend
  · exact hconv.proj_geodesicFlow_mem_maxSliceLocusOfOrder hr hnorm p hmaps ⟨hℓ.le, le_rfl⟩ hend t
      ⟨ht.1, htℓ⟩

theorem IsTotallyConvexFinite.proj_geodesicFlow_mem_maxSliceLocusOfOrder_of_start
    {g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _)}
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hconv : IsTotallyConvexFinite g C) (p : TangentBundle I M) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hp : p.proj ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) (hend : (g.geodesicFlow p ℓ).proj ∈ C) :
    ∀ t ∈ Ico 0 ℓ, (g.geodesicFlow p t).proj ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hp0 : (g.geodesicFlow p 0).proj ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C := by
    rw [g.geodesicFlow_zero hr1]; exact hp
  have hmaps : ∀ t ∈ Icc 0 ℓ, (g.geodesicFlow p t).proj ∈ C :=
    hconv p ℓ hℓ.le (maxSliceLocusOfOrder_subset hp) hend
  intro t ht
  rcases eq_or_lt_of_le ht.1 with ht0 | ht0
  · rw [← ht0]; exact hp0
  · exact hconv.proj_geodesicFlow_mem_maxSliceLocusOfOrder hr hnorm p hmaps ⟨le_rfl, hℓ.le⟩ hp0 t
      ⟨ht0, ht.2⟩

theorem proj_geodesicFlow_mem_maxSliceLocusOfOrder_of_forall_notMem
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C) (p : TangentBundle I M)
    (hp : p.proj ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C)
    (hv : p.snd ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) p.proj) {T : ℝ}
    (hstay : ∀ t ∈ Icc 0 T, (g.geodesicFlow p t).proj ∉ relBoundaryOfOrder I (r : ℕ∞ω) C) :
    ∀ t ∈ Icc 0 T, (g.geodesicFlow p t).proj ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  set Z := maxSliceLocusOfOrder I (r : ℕ∞ω) C with hZdef
  set γ : ℝ → M := fun t => (g.geodesicFlow p t).proj with hγdef
  set σ : ℝ := Real.sqrt (g.inner p.proj p.snd p.snd) with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hγc : Continuous γ := by
    refine LipschitzWith.continuous (K := ⟨σ, hσ0⟩) (LipschitzWith.of_dist_le_mul fun a b => ?_)
    rw [Real.dist_eq, abs_sub_comm]
    exact g.dist_proj_geodesicFlow_le hr1 hnorm (fun τ _ => by rw [hD]; exact mem_univ _)
  have htg : IsTotallyGeodesicFinite g Z := isTotallyGeodesicFinite_maxSliceLocusOfOrder g hr hnorm hconv
  have hclZ : closure Z ⊆ C := closure_minimal maxSliceLocusOfOrder_subset hCcl
  have hmemZ : ∀ t ∈ Icc 0 T, γ t ∈ C → γ t ∈ Z := fun t ht hC => by
    by_contra hZ
    exact hstay t ht ⟨hC, hZ⟩
  set s : Set ℝ := {t | ∀ τ ∈ Icc 0 t, γ τ ∈ Z} with hsdef
  have h0 : γ 0 ∈ Z := by
    change (g.geodesicFlow p 0).proj ∈ Z
    rw [g.geodesicFlow_zero hr1]; exact hp
  have hsub : Icc 0 T ⊆ s := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · refine isClosed_of_closure_subset fun x hx => ?_
      have hxI : x ∈ Icc 0 T :=
        isClosed_Icc.closure_subset (closure_mono inter_subset_right hx)
      refine ⟨fun τ hτ => ?_, hxI⟩
      rcases eq_or_lt_of_le hτ.2 with hτx | hτx
      · have hcl : γ x ∈ closure Z := by
          refine map_mem_closure hγc hx fun y hy => ?_
          exact hy.1 y ⟨hy.2.1, le_rfl⟩
        rw [hτx]
        exact hmemZ x hxI (hclZ hcl)
      · obtain ⟨y, hyU, hys⟩ := mem_closure_iff.1 hx (Ioi τ) isOpen_Ioi hτx
        exact hys.1 τ ⟨hτ.1, le_of_lt hyU⟩
    · intro τ hτ
      have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      rw [hτ0]; exact h0
    · rintro x ⟨hxs, hxI⟩
      have hxZ : γ x ∈ Z := hxs x ⟨hxI.1, le_rfl⟩
      have hvx : (g.geodesicFlow p x).snd ∈ sliceTangent I Z (g.geodesicFlow p x).proj := by
        rcases eq_or_lt_of_le hxI.1 with hx0 | hx0
        · have hflow0 : g.geodesicFlow p x = p := by rw [← hx0]; exact g.geodesicFlow_zero hr1 p
          rw [hflow0]; exact hv
        · exact snd_mem_sliceTangent_of_left g hr hnorm p hx0 fun τ hτ =>
            hxs τ ⟨by linarith [hτ.1], hτ.2.le⟩
      obtain ⟨δ, hδ, hδZ⟩ := htg _ hxZ _ hvx
      refine Filter.mem_of_superset (Ioo_mem_nhdsGT (show x < x + δ by linarith)) ?_
      intro y hy τ hτ
      rcases le_or_gt τ x with hτx | hτx
      · exact hxs τ ⟨hτ.1, hτx⟩
      · have h1 := hδZ (τ - x) ⟨by linarith, by linarith [hy.2, hτ.2]⟩
        change (g.geodesicFlow p τ).proj ∈ Z
        rw [show τ = x + (τ - x) by ring, geodesicFlow_add_of_complete g hr hnorm]
        exact h1
  intro t ht
  exact hsub ht t ⟨ht.1, le_rfl⟩

theorem proj_geodesicFlow_mem_maxSliceLocusOfOrder_of_mul_lt
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C) {y : M}
    (hy : y ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) {v : E}
    (hv : v ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) y) {T : ℝ}
    (hlt : T * Real.sqrt (g.inner y v v) < infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C)) :
    ∀ t ∈ Icc 0 T, (g.geodesicFlow (⟨y, v⟩ : TangentBundle I M) t).proj ∈
      maxSliceLocusOfOrder I (r : ℕ∞ω) C := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  refine proj_geodesicFlow_mem_maxSliceLocusOfOrder_of_forall_notMem g hr hnorm hCcl hconv
    (⟨y, v⟩ : TangentBundle I M) hy hv fun t ht hB => ?_
  have hd := g.dist_proj_geodesicFlow_le hr1 hnorm (p := (⟨y, v⟩ : TangentBundle I M)) (s := 0)
    (t := t) (fun τ _ => by rw [hD]; exact mem_univ _)
  rw [g.geodesicFlow_zero hr1] at hd
  change dist y _ ≤ Real.sqrt (g.inner y v v) * |t - 0| at hd
  rw [sub_zero, abs_of_nonneg ht.1] at hd
  have h1 := infDist_le_dist_of_mem (x := y) hB
  have h2 : Real.sqrt (g.inner y v v) * t ≤ T * Real.sqrt (g.inner y v v) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ht.2 (Real.sqrt_nonneg _)
  linarith

theorem expMap_mem_maxSliceLocusOfOrder_of_lt_infDist
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C) {y : M}
    (hy : y ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) {v : E}
    (hv : v ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) y)
    (hlt : Real.sqrt (g.inner y v v) < infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C)) :
    g.expMap (⟨y, v⟩ : TangentBundle I M) ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  have h := proj_geodesicFlow_mem_maxSliceLocusOfOrder_of_mul_lt g hr hnorm hCcl hconv hy hv
    (by rw [one_mul]; exact hlt) 1 ⟨zero_le_one, le_rfl⟩
  have he : g.expMap (⟨y, v⟩ : TangentBundle I M) =
      (g.geodesicFlow (⟨y, v⟩ : TangentBundle I M) 1).proj := by
    rw [← g.expMap_smul_eq_proj_geodesicFlow hr1 y v 1 (by rw [hD]; exact mem_univ _)]
    exact congrArg (fun w : E => g.expMap (⟨y, w⟩ : TangentBundle I M)) (one_smul ℝ v).symm
  rw [he]
  exact h

theorem exists_unit_foot_of_isClosed [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {B : Set M} (hBcl : IsClosed B) (hB : B.Nonempty) (x : M) :
    ∃ u : E, g.inner x u u = 1 ∧ g.expMap (⟨x, infDist x B • u⟩ : TangentBundle I M) ∈ B := by
  have : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  obtain ⟨z, hz, hdist⟩ := hBcl.exists_infDist_eq_dist hB x
  obtain ⟨u, hu, -, hend⟩ := g.exists_unit_segment_expMap hr hnorm x z
  refine ⟨u, hu, ?_⟩
  rw [hdist, hend]
  exact hz

theorem foot_segment_relBoundaryOfOrder
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hconv : IsTotallyConvexFinite g C) {y : M} (hy : y ∈ C) {u : E}
    (hu : g.inner y u u = 1)
    (hfoot : g.expMap (⟨y, infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C) • u⟩ : TangentBundle I M) ∈
      relBoundaryOfOrder I (r : ℕ∞ω) C) :
    (∀ t ∈ Icc 0 (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C)),
        (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) t).proj ∈ C) ∧
      (∀ t ∈ Ico 0 (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C)),
        (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) t).proj ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) ∧
      ∀ t ∈ Icc 0 (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C)),
        infDist (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) t).proj
            (relBoundaryOfOrder I (r : ℕ∞ω) C) =
          infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C) - t := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  set B := relBoundaryOfOrder I (r : ℕ∞ω) C with hBdef
  set l := infDist y B with hl
  have hl0 : 0 ≤ l := infDist_nonneg
  have hflow : ∀ τ : ℝ, g.expMap (⟨y, τ • u⟩ : TangentBundle I M) =
      (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) τ).proj := fun τ =>
    g.expMap_smul_eq_proj_geodesicFlow hr1 y u τ (by rw [hD]; exact mem_univ _)
  have hC : ∀ t ∈ Icc 0 l, (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) t).proj ∈ C :=
    hconv _ l hl0 hy (by rw [← hflow]; exact relBoundaryOfOrder_subset hfoot)
  obtain ⟨-, hτ⟩ := dist_infDist_expMap_smul_of_foot g hr hnorm hu hfoot
  have hdist : ∀ t ∈ Icc 0 l,
      infDist (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) t).proj B = l - t := fun t ht => by
    rw [← hflow]; exact (hτ t ht).2
  refine ⟨hC, fun t ht => ?_, hdist⟩
  by_contra hZ
  have hB : (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) t).proj ∈ B :=
    ⟨hC t ⟨ht.1, ht.2.le⟩, hZ⟩
  have h0 := hdist t ⟨ht.1, ht.2.le⟩
  rw [infDist_zero_of_mem hB] at h0
  linarith [ht.2]

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

end
end

section
set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem isClosed_relBoundaryOfOrder
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C) :
    IsClosed (relBoundaryOfOrder I (r : ℕ∞ω) C) := by
  obtain ⟨O, hO, hCO⟩ := exists_isOpen_inter_eq_maxSliceLocusOfOrder g hr hnorm hconv
  have heq : relBoundaryOfOrder I (r : ℕ∞ω) C = C ∩ Oᶜ := by
    ext x
    constructor
    · rintro ⟨hxC, hxN⟩
      refine ⟨hxC, fun hxO => hxN ?_⟩
      rw [← hCO]
      exact ⟨hxC, hxO⟩
    · rintro ⟨hxC, hxO⟩
      refine ⟨hxC, fun hxN => hxO ?_⟩
      rw [← hCO] at hxN
      exact hxN.2
  rw [heq]
  exact hCcl.inter hO.isClosed_compl

theorem closure_maxSliceLocusOfOrder
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hCne : C.Nonempty) (hconv : IsTotallyConvexFinite g C) :
    closure (maxSliceLocusOfOrder I (r : ℕ∞ω) C) = closure C :=
  Subset.antisymm (closure_mono maxSliceLocusOfOrder_subset)
    (closure_minimal (subset_closure_maxSliceLocusOfOrder g hr hnorm hCne hconv) isClosed_closure)

theorem maxSliceDimOfOrder_eq_finrank_iff
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hCne : C.Nonempty) (hconv : IsTotallyConvexFinite g C) :
    maxSliceDimOfOrder I (r : ℕ∞ω) C = Module.finrank ℝ E ↔ (interior C).Nonempty := by
  constructor
  · intro hd
    rw [← maxSliceLocusOfOrder_eq_interior g hr hnorm hconv hd]
    exact maxSliceLocusOfOrder_nonempty hCne
  · intro hint
    exact le_antisymm (maxSliceDimOfOrder_le C)
      (le_maxSliceDimOfOrder ⟨interior C, hint, interior_subset,
        IsEmbeddedSliceOfOrder.of_isOpen isOpen_interior⟩)

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
end
end

section
set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] in
theorem coe_ne_zero_of_two_le (hr : 2 ≤ r) : (r : ℕ∞ω) ≠ 0 := by
  have h : (1 : ℕ∞) ≤ r := one_le_two.trans hr
  have h' : (1 : ℕ∞ω) ≤ r := by exact_mod_cast h
  exact (zero_lt_one.trans_le h').ne'

theorem hasMFDerivAt_expMap_smul_zero
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : M) (v : E) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ => g.expMap (⟨p, s • v⟩ : TangentBundle I M)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  have h := g.hasMFDerivAt_geodesicFlow_proj hr1 (p := (⟨p, v⟩ : TangentBundle I M)) (t := 0)
    (by rw [hD]; exact mem_univ _)
  have hX0 : (g.geodesicFlow (⟨p, v⟩ : TangentBundle I M) 0).snd = v := by
    rw [g.geodesicFlow_zero hr1]
  rw [hX0] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact g.expMap_smul_eq_proj_geodesicFlow hr1 p v s (by rw [hD]; exact mem_univ _)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] in
theorem hasDerivAt_comp_of_hasMFDerivAt {f : M → E} {γ : ℝ → M} {X : E}
    (hf : MDifferentiableAt I 𝓘(ℝ, E) f (γ 0))
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight X)) :
    HasDerivAt (fun t => f (γ t)) (mfderiv I 𝓘(ℝ, E) f (γ 0) X) 0 := by
  have h3 : HasFDerivAt (fun t => f (γ t))
      (show ℝ →L[ℝ] E from (mfderiv I 𝓘(ℝ, E) f (γ 0)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight X)) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.mp (hf.hasMFDerivAt.comp 0 hγ)
  refine h3.hasDerivAt.congr_deriv ?_
  change (mfderiv I 𝓘(ℝ, E) f (γ 0)) (((1 : ℝ →L[ℝ] ℝ).smulRight X) 1) =
    (mfderiv I 𝓘(ℝ, E) f (γ 0)) X
  rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] in
theorem mfderiv_symm_apply_mfderiv_of_source {k : WithTop ℕ∞} (hk : k ≠ 0)
    {c : PartialDiffeomorph 𝓘(ℝ, E) I E M k} {X : E} (hX : X ∈ c.source) (w : E) :
    mfderiv I 𝓘(ℝ, E) c.symm (c X) (mfderiv 𝓘(ℝ, E) I c X w) = w := by
  have hcdiff : MDifferentiableAt 𝓘(ℝ, E) I c X := c.mdifferentiableAt hk hX
  have hcx : c X ∈ c.target := c.toPartialEquiv.map_source hX
  have hsymm : MDifferentiableAt I 𝓘(ℝ, E) c.symm (c X) := c.symm.mdifferentiableAt hk hcx
  have hcomp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : E => c.symm (c y)) X =
      (mfderiv I 𝓘(ℝ, E) c.symm (c X)).comp (mfderiv 𝓘(ℝ, E) I c X) :=
    mfderiv_comp X hsymm hcdiff
  have heq : (fun y : E => c.symm (c y)) =ᶠ[𝓝 X] id := by
    filter_upwards [c.open_source.mem_nhds hX] with y hy
    exact c.toPartialEquiv.left_inv hy
  rw [heq.mfderiv_eq, mfderiv_id] at hcomp
  exact congrArg (fun L : TangentSpace 𝓘(ℝ, E) X →L[ℝ] TangentSpace 𝓘(ℝ, E) X => L w) hcomp.symm

theorem expMap_smul_mem_maxSliceLocusOfOrder_of_mem
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hconv : IsTotallyConvexFinite g C) {p : M} (hp : p ∈ C) {v : E} {s₀ : ℝ}
    (hs₀ : 0 < s₀)
    (h : g.expMap (⟨p, s₀ • v⟩ : TangentBundle I M) ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) :
    ∀ s ∈ Ioc 0 s₀, g.expMap (⟨p, s • v⟩ : TangentBundle I M) ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  have hflow : ∀ τ : ℝ, g.expMap (⟨p, τ • v⟩ : TangentBundle I M) =
      (g.geodesicFlow (⟨p, v⟩ : TangentBundle I M) τ).proj := fun τ =>
    g.expMap_smul_eq_proj_geodesicFlow hr1 p v τ (by rw [hD]; exact mem_univ _)
  intro s hs
  rw [hflow] at h ⊢
  exact hconv.proj_geodesicFlow_mem_maxSliceLocusOfOrder_of_end hr hnorm _ hs₀ hp h s hs

theorem eventually_expMap_smul_mem_of_frequently
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hconv : IsTotallyConvexFinite g C) {p : M} (hp : p ∈ C) {v : E}
    (h : ∃ᶠ s in 𝓝[>] (0 : ℝ),
      g.expMap (⟨p, s • v⟩ : TangentBundle I M) ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      g.expMap (⟨p, s • v⟩ : TangentBundle I M) ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C := by
  obtain ⟨s₀, hs₀, hs₀pos⟩ := (h.and_eventually self_mem_nhdsWithin).exists
  have hs₀pos' : (0 : ℝ) < s₀ := hs₀pos
  filter_upwards [Ioo_mem_nhdsGT hs₀pos'] with s hs
  exact expMap_smul_mem_maxSliceLocusOfOrder_of_mem g hr hnorm hconv hp hs₀pos' hs₀ s
    ⟨hs.1, hs.2.le⟩

theorem mem_maxSliceLocusOfOrder_of_inner_neg
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hconv : IsTotallyConvexFinite g C) {p : M} {v : E}
    (h₁ : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      g.expMap (⟨p, s • v⟩ : TangentBundle I M) ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C)
    (h₂ : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      g.expMap (⟨p, s • ((-1 : ℝ) • v)⟩ : TangentBundle I M) ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) :
    p ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  set Z := maxSliceLocusOfOrder I (r : ℕ∞ω) C with hZdef
  set P0 : TangentBundle I M := ⟨p, v⟩ with hP0
  obtain ⟨a, ha, hapos⟩ := (h₁.and self_mem_nhdsWithin).exists
  obtain ⟨b, hb, hbpos⟩ := (h₂.and self_mem_nhdsWithin).exists
  have hapos' : (0 : ℝ) < a := hapos
  have hbpos' : (0 : ℝ) < b := hbpos
  have hA : (g.geodesicFlow P0 a).proj ∈ Z := by
    rw [← g.expMap_smul_eq_proj_geodesicFlow hr1 p v a (by rw [hD]; exact mem_univ _)]
    exact ha
  have hB : (g.geodesicFlow P0 (-b)).proj ∈ Z := by
    have h1 := g.expMap_smul_eq_proj_geodesicFlow hr1 p ((-1 : ℝ) • v) b
      (by rw [hD]; exact mem_univ _)
    have h2 := proj_geodesicFlow_neg_snd g hr hnorm P0 b
    rw [← h2]
    change (g.geodesicFlow (⟨p, (-1 : ℝ) • v⟩ : TangentBundle I M) b).proj ∈ Z
    rw [← h1]
    exact hb
  set Q := g.geodesicFlow P0 (-b) with hQ
  have hQt : ∀ τ : ℝ, (g.geodesicFlow Q τ).proj = (g.geodesicFlow P0 (-b + τ)).proj := fun τ => by
    rw [hQ, ← geodesicFlow_add_of_complete g hr hnorm]
  have hQ0 : (g.geodesicFlow Q 0).proj ∈ Z := by rw [hQt, add_zero]; exact hB
  have hQend : (g.geodesicFlow Q (a + b)).proj ∈ C := by
    rw [hQt, show -b + (a + b) = a by ring]
    exact maxSliceLocusOfOrder_subset hA
  have hmaps : ∀ t ∈ Icc 0 (a + b), (g.geodesicFlow Q t).proj ∈ C :=
    hconv Q (a + b) (by linarith)
      (by have h0 := maxSliceLocusOfOrder_subset hQ0; rwa [g.geodesicFlow_zero hr1] at h0) hQend
  have h := hconv.proj_geodesicFlow_mem_maxSliceLocusOfOrder hr hnorm Q hmaps
    ⟨le_rfl, by linarith⟩ hQ0 b ⟨hbpos', by linarith⟩
  rw [hQt, show -b + b = 0 by ring, g.geodesicFlow_zero hr1] at h
  exact h

theorem symm_mem_sliceTangent_of_mem
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hconv : IsTotallyConvexFinite g C) {q : M}
    (hq : q ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) {e : PartialDiffeomorph 𝓘(ℝ, E) I E M (r : ℕ∞ω)}
    (hexp : ∀ v ∈ e.source, e v = g.expMap (⟨q, v⟩ : TangentBundle I M)) {a : M}
    (haZ : a ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) (haT : a ∈ e.target) :
    e.symm a ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) q := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  set u : E := e.symm a with hu
  have husrc : u ∈ e.source := e.toPartialEquiv.map_target haT
  have heu : e u = a := e.toPartialEquiv.right_inv haT
  have hend : (g.geodesicFlow (⟨q, u⟩ : TangentBundle I M) 1).proj ∈
      maxSliceLocusOfOrder I (r : ℕ∞ω) C := by
    have h2 : (g.geodesicFlow (⟨q, u⟩ : TangentBundle I M) 1).proj =
        g.expMap (⟨q, u⟩ : TangentBundle I M) := by
      rw [← g.expMap_smul_eq_proj_geodesicFlow hr1 q u 1 (by rw [hD]; exact mem_univ _)]
      exact congrArg (fun w : E => g.expMap (⟨q, w⟩ : TangentBundle I M)) (one_smul ℝ u)
    rw [h2, ← hexp u husrc, heu]
    exact haZ
  have hseg := hconv.proj_geodesicFlow_mem_maxSliceLocusOfOrder_of_end hr hnorm
    (⟨q, u⟩ : TangentBundle I M) one_pos (maxSliceLocusOfOrder_subset hq) hend
  have h := snd_mem_sliceTangent_of_eventually g hr1 (⟨q, u⟩ : TangentBundle I M)
    (fun s => by rw [hD]; exact mem_univ _)
    (by filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs using hseg s ⟨hs.1, hs.2.le⟩)
  exact h

theorem mfderiv_symm_mem_sliceTangent_of_inner
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hconv : IsTotallyConvexFinite g C) {q : M}
    (hq : q ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) {e : PartialDiffeomorph 𝓘(ℝ, E) I E M (r : ℕ∞ω)}
    (hexp : ∀ v ∈ e.source, e v = g.expMap (⟨q, v⟩ : TangentBundle I M)) {p : M} (hpT : p ∈ e.target)
    {v : E} (hv : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      g.expMap (⟨p, s • v⟩ : TangentBundle I M) ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) :
    e.symm p ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) q ∧
      (mfderiv I 𝓘(ℝ, E) e.symm p v : E) ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) q := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hk : (r : ℕ∞ω) ≠ 0 := coe_ne_zero_of_two_le hr
  set Z := maxSliceLocusOfOrder I (r : ℕ∞ω) C with hZdef
  have hZ : IsEmbeddedSliceOfOrder I (r : ℕ∞ω) (maxSliceDimOfOrder I (r : ℕ∞ω) C) Z :=
    isEmbeddedSliceOfOrder_maxSliceLocusOfOrder g hr hnorm hconv
  set K : Submodule ℝ E := sliceTangent I Z q with hKdef
  have hKcl : IsClosed (K : Set E) := by
    have : FiniteDimensional ℝ K := finiteDimensional_sliceTangent_ofOrder hk hZ hq
    exact K.isClosed_of_finiteDimensional
  set γv : ℝ → M := fun s => g.expMap (⟨p, s • v⟩ : TangentBundle I M) with hγvdef
  have hγ0 : γv 0 = p := by
    simp only [hγvdef, zero_smul]
    exact g.expMap_zero hr1 p
  have hγd := hasMFDerivAt_expMap_smul_zero g hr hnorm p v
  have hderiv : HasDerivAt (fun s => e.symm (γv s)) (mfderiv I 𝓘(ℝ, E) e.symm p v) 0 := by
    have h := hasDerivAt_comp_of_hasMFDerivAt (f := e.symm) (γ := γv)
      (by rw [hγ0]; exact e.symm.mdifferentiableAt hk hpT) hγd
    rw [hγ0] at h
    exact h
  have hcont : ContinuousAt (fun s => e.symm (γv s)) 0 := hderiv.continuousAt
  have hγc : ContinuousAt γv 0 := hγd.continuousAt
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), e.symm (γv s) ∈ K := by
    have hT : ∀ᶠ s in 𝓝 (0 : ℝ), γv s ∈ e.target :=
      hγc.preimage_mem_nhds (by rw [hγ0]; exact e.open_target.mem_nhds hpT)
    filter_upwards [hv, hT.filter_mono nhdsWithin_le_nhds] with s hs hsT
    exact symm_mem_sliceTangent_of_mem g hr hnorm hconv hq hexp hs hsT
  have h0 : e.symm p ∈ K := by
    have h := hKcl.mem_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
    rw [hγ0] at h
    exact h
  refine ⟨h0, ?_⟩
  refine mem_of_hasDerivAt_of_eventually_sub_mem hKcl hderiv ?_
  filter_upwards [hev] with s hs
  have h0' : e.symm (γv 0) ∈ K := by rw [hγ0]; exact h0
  exact K.sub_mem hs h0'

theorem exists_inner_sub_smul
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hconv : IsTotallyConvexFinite g C) {q : M}
    (hq : q ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) {e : PartialDiffeomorph 𝓘(ℝ, E) I E M (r : ℕ∞ω)}
    (hexp : ∀ v ∈ e.source, e v = g.expMap (⟨q, v⟩ : TangentBundle I M)) {p : M} (hpT : p ∈ e.target)
    (hpC : p ∈ C) {a b : E}
    (ha : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      g.expMap (⟨p, s • a⟩ : TangentBundle I M) ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C)
    (hb : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      g.expMap (⟨p, s • b⟩ : TangentBundle I M) ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      g.expMap (⟨p, s • (a - ε • b)⟩ : TangentBundle I M) ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C := by
  have hk : (r : ℕ∞ω) ≠ 0 := coe_ne_zero_of_two_le hr
  set Z := maxSliceLocusOfOrder I (r : ℕ∞ω) C with hZdef
  set d := maxSliceDimOfOrder I (r : ℕ∞ω) C with hddef
  have hZ : IsEmbeddedSliceOfOrder I (r : ℕ∞ω) d Z :=
    isEmbeddedSliceOfOrder_maxSliceLocusOfOrder g hr hnorm hconv
  obtain ⟨ρp, hρp, hch⟩ := DistanceSmoothing.exists_uniform_normal_partialDiffeomorph g hr hnorm
    (isCompact_singleton (x := p))
  obtain ⟨ep, hsrc, htgt, hexpp, -, hbal, h0p, he0, -⟩ := hch p rfl
  set K : Submodule ℝ E := sliceTangent I Z q with hKdef
  set Aₗ : E →ₗ[ℝ] E := (mfderiv I 𝓘(ℝ, E) e.symm p).toLinearMap with hAdef
  set Bₗ : E →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, E) I e (e.symm p)).toLinearMap with hBdef
  have hpsrc : e.symm p ∈ e.source := e.toPartialEquiv.map_target hpT
  have hBA : ∀ u : E, Bₗ (Aₗ u) = u := fun u =>
    mfderiv_symm_apply_mfderiv_ofOrder hk (c := e.symm) hpT u
  have hAB : ∀ w : E, Aₗ (Bₗ w) = w := by
    intro w
    have h := mfderiv_symm_apply_mfderiv_of_source hk hpsrc w
    have hep : e (e.symm p) = p := e.toPartialEquiv.right_inv hpT
    rw [hep] at h
    exact h
  set Aeq : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap Aₗ Bₗ (LinearMap.ext hAB) (LinearMap.ext hBA)
    with hAeqdef
  set L : Submodule ℝ E := Submodule.comap Aeq.toLinearMap K with hLdef
  have hmemL : ∀ u : E, u ∈ L ↔ (mfderiv I 𝓘(ℝ, E) e.symm p u : E) ∈ K := fun u => Iff.rfl
  have hLdim : Module.finrank ℝ L = d := by
    rw [hLdef, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
    exact finrank_sliceTangent_ofOrder hk hZ hq
  have hinnerL : ∀ u : E, (∀ᶠ s in 𝓝[>] (0 : ℝ), g.expMap (⟨p, s • u⟩ : TangentBundle I M) ∈ Z) →
      u ∈ L := fun u hu =>
    (hmemL u).2 (mfderiv_symm_mem_sliceTangent_of_inner g hr hnorm hconv hq hexp hpT hu).2
  set V : Set E := ep.symm '' (Z ∩ ep.target) with hVdef
  have hV : IsEmbeddedSliceOfOrder 𝓘(ℝ, E) (r : ℕ∞ω) d V :=
    (hZ.inter_open ep.open_target).image ep.symm fun y hy => hy.2
  have hVsrc : ∀ u ∈ V, u ∈ ep.source ∧ ep u ∈ Z := by
    rintro _ ⟨y, hy, rfl⟩
    have h3 : ep (ep.symm y) = y := ep.toPartialEquiv.right_inv hy.2
    refine ⟨ep.toPartialEquiv.map_target hy.2, ?_⟩
    show ep (ep.symm y) ∈ Z
    rw [h3]; exact hy.1
  have hinner_of_mem : ∀ u ∈ ep.source, ep u ∈ Z → ∀ t ∈ Ioc (0 : ℝ) 1,
      g.expMap (⟨p, t • u⟩ : TangentBundle I M) ∈ Z := by
    intro u hu hZu
    have h1 : g.expMap (⟨p, (1 : ℝ) • u⟩ : TangentBundle I M) ∈ Z := by
      have h2 : g.expMap (⟨p, (1 : ℝ) • u⟩ : TangentBundle I M) = ep u := by
        rw [hexpp u hu]
        exact congrArg (fun w : E => g.expMap (⟨p, w⟩ : TangentBundle I M)) (one_smul ℝ u)
      rw [h2]; exact hZu
    exact expMap_smul_mem_maxSliceLocusOfOrder_of_mem g hr hnorm hconv hpC one_pos h1
  have hVL : V ⊆ (L.toAffineSubspace : Set E) := by
    intro u hu
    obtain ⟨husrc, hZu⟩ := hVsrc u hu
    refine hinnerL u ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact hinner_of_mem u husrc hZu t ⟨ht.1, ht.2.le⟩
  have hdimA : Module.finrank ℝ L.toAffineSubspace.direction = d := by
    rw [Submodule.toAffineSubspace_direction]; exact hLdim
  have haL : a ∈ L := hinnerL a ha
  have hbL : b ∈ L := hinnerL b hb
  have hsrcev : ∀ᶠ s in 𝓝 (0 : ℝ), s • a ∈ ep.source := by
    have hc : ContinuousAt (fun s : ℝ => s • a) 0 := (continuous_id.smul continuous_const).continuousAt
    exact hc.preimage_mem_nhds (by simpa using ep.open_source.mem_nhds h0p)
  have htgtev : ∀ᶠ s in 𝓝 (0 : ℝ), g.expMap (⟨p, s • a⟩ : TangentBundle I M) ∈ ep.target := by
    have hc : ContinuousAt (fun s : ℝ => g.expMap (⟨p, s • a⟩ : TangentBundle I M)) 0 :=
      (hasMFDerivAt_expMap_smul_zero g hr hnorm p a).continuousAt
    refine hc.preimage_mem_nhds ?_
    have h00 : g.expMap (⟨p, (0 : ℝ) • a⟩ : TangentBundle I M) = p := by
      rw [zero_smul]; exact g.expMap_zero (one_le_two.trans hr) p
    rw [h00]
    exact ep.open_target.mem_nhds (by rw [htgt]; exact mem_ball_self hρp)
  obtain ⟨t, ⟨htZ, htsrc, httgt⟩, htpos⟩ := ((ha.and ((hsrcev.and htgtev).filter_mono
    nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  have htpos' : (0 : ℝ) < t := htpos
  have hepta : ep (t • a) = g.expMap (⟨p, t • a⟩ : TangentBundle I M) := hexpp _ htsrc
  have htaV : t • a ∈ V := ⟨ep (t • a), ⟨by rw [hepta]; exact htZ, by rw [hepta]; exact httgt⟩,
    ep.toPartialEquiv.left_inv htsrc⟩
  obtain ⟨ε₀, hε₀, hball⟩ := hV.exists_ball_affine_subset hk hVL hdimA htaV
  set ε : ℝ := ε₀ / (2 * t * (‖b‖ + 1)) with hεdef
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, ?_⟩
  have hxL : t • (a - ε • b) ∈ L := L.smul_mem t (L.sub_mem haL (L.smul_mem ε hbL))
  have hxd : dist (t • (a - ε • b)) (t • a) < ε₀ := by
    rw [dist_eq_norm, smul_sub, sub_sub_cancel_left, norm_neg, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos htpos', abs_of_pos hε]
    have h1 : t * (ε * ‖b‖) ≤ t * ε * (‖b‖ + 1) := by nlinarith [norm_nonneg b]
    have h2 : t * ε * (‖b‖ + 1) = ε₀ / 2 := by
      rw [hεdef]; field_simp
    linarith
  have hxV : t • (a - ε • b) ∈ V := hball _ (Submodule.mem_toAffineSubspace.2 hxL) hxd
  obtain ⟨hxsrc, hxZ⟩ := hVsrc _ hxV
  have hx : g.expMap (⟨p, t • (a - ε • b)⟩ : TangentBundle I M) ∈ Z := by
    rw [← hexpp _ hxsrc]; exact hxZ
  filter_upwards [Ioo_mem_nhdsGT htpos'] with s hs
  exact expMap_smul_mem_maxSliceLocusOfOrder_of_mem g hr hnorm hconv hpC htpos' hx s
    ⟨hs.1, hs.2.le⟩

theorem expMap_smul_mem_maxSliceLocusOfOrder_of_notMem
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C) {p : M} {e : E} {n T : ℝ}
    (hn : 0 < n)
    (hin : ∀ τ ∈ Ioc 0 n, g.expMap (⟨p, τ • e⟩ : TangentBundle I M) ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C)
    (hav : ∀ τ ∈ Ioo 0 T, g.expMap (⟨p, τ • e⟩ : TangentBundle I M) ∉ relBoundaryOfOrder I (r : ℕ∞ω) C) :
    ∀ τ ∈ Ioo 0 T, g.expMap (⟨p, τ • e⟩ : TangentBundle I M) ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  have hflow : ∀ τ : ℝ, g.expMap (⟨p, τ • e⟩ : TangentBundle I M) =
      (g.geodesicFlow (⟨p, e⟩ : TangentBundle I M) τ).proj := fun τ =>
    g.expMap_smul_eq_proj_geodesicFlow hr1 p e τ (by rw [hD]; exact mem_univ _)
  intro τ hτ
  rcases le_or_gt τ n with hτn | hτn
  · exact hin τ ⟨hτ.1, hτn⟩
  · set τ₁ : ℝ := n / 2 with hτ₁def
    have hτ₁ : 0 < τ₁ := by positivity
    set P₁ := g.geodesicFlow (⟨p, e⟩ : TangentBundle I M) τ₁ with hP₁
    have hP₁Z : P₁.proj ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C := by
      rw [hP₁, ← hflow]; exact hin τ₁ ⟨hτ₁, by linarith⟩
    have hv : P₁.snd ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) P₁.proj :=
      snd_mem_sliceTangent_of_left g hr hnorm _ hτ₁ fun σ hσ => by
        rw [← hflow]; exact hin σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have h := proj_geodesicFlow_mem_maxSliceLocusOfOrder_of_forall_notMem g hr hnorm hCcl hconv P₁
      hP₁Z hv (T := τ - τ₁) (fun t ht => by
        rw [hP₁, ← geodesicFlow_add_of_complete g hr hnorm, ← hflow]
        exact hav _ ⟨by linarith [ht.1], by linarith [ht.2, hτ.2]⟩) (τ - τ₁) ⟨by linarith, le_rfl⟩
    rw [hP₁, ← geodesicFlow_add_of_complete g hr hnorm, show τ₁ + (τ - τ₁) = τ by ring,
      ← hflow] at h
    exact h

theorem dist_expMap_lt_of_hinge [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {p : M} {w : E} (hw : g.inner p w w = 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hmin : dist p (g.expMap (⟨p, r₀ • w⟩ : TangentBundle I M)) = r₀) {ρ₁ : ℝ}
    (hrad : ∀ e : E, g.inner p e e = 1 → ∀ s ∈ Ico 0 ρ₁,
      dist p (g.expMap (⟨p, s • e⟩ : TangentBundle I M)) = s)
    {c₀ : ℝ} {e : E} (he : g.inner p e e = 1) (hwe : c₀ ≤ g.inner p w e) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ1 : τ < ρ₁) (hτ2 : τ < 2 * r₀ * c₀) :
    dist (g.expMap (⟨p, r₀ • w⟩ : TangentBundle I M)) (g.expMap (⟨p, τ • e⟩ : TangentBundle I M)) <
      r₀ := by
  have hh := dist_sq_le_hinge_finite g hr hnorm hsec p hr₀ hτ0 hw he hmin (hrad e he τ ⟨hτ0.le, hτ1⟩)
  have h1 : 2 * r₀ * τ * c₀ ≤ 2 * r₀ * τ * g.inner p w e :=
    mul_le_mul_of_nonneg_left hwe (by positivity)
  have h2 : τ ^ 2 < 2 * r₀ * τ * c₀ := by nlinarith
  by_contra hge
  push Not at hge
  have h3 : r₀ ^ 2 ≤ dist (g.expMap (⟨p, r₀ • w⟩ : TangentBundle I M))
      (g.expMap (⟨p, τ • e⟩ : TangentBundle I M)) ^ 2 := pow_le_pow_left₀ hr₀.le hge 2
  nlinarith

theorem inner_of_acute [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C) {q : M}
    (hq : q ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) {e : PartialDiffeomorph 𝓘(ℝ, E) I E M (r : ℕ∞ω)}
    (hexp : ∀ v ∈ e.source, e v = g.expMap (⟨q, v⟩ : TangentBundle I M))
    (hdist : ∀ v ∈ e.source, dist q (e v) = Real.sqrt (g.inner q v v)) {p : M} (hpT : p ∈ e.target)
    (hpC : p ∈ C) {w : E} (hw : g.inner p w w = 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hqw : g.expMap (⟨p, r₀ • w⟩ : TangentBundle I M) = q) (hpq : dist p q = r₀)
    (hqB : infDist q (relBoundaryOfOrder I (r : ℕ∞ω) C) = r₀)
    (hwin : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      g.expMap (⟨p, s • w⟩ : TangentBundle I M) ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C)
    {z : E} (hzK : (mfderiv I 𝓘(ℝ, E) e.symm p z : E) ∈
      sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) q)
    (hzw : 0 < g.inner p w z) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      g.expMap (⟨p, s • z⟩ : TangentBundle I M) ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hk : (r : ℕ∞ω) ≠ 0 := coe_ne_zero_of_two_le hr
  set Z := maxSliceLocusOfOrder I (r : ℕ∞ω) C with hZdef
  set B := relBoundaryOfOrder I (r : ℕ∞ω) C with hBdef
  have hclZ : closure Z ⊆ C := closure_minimal maxSliceLocusOfOrder_subset hCcl
  have hnotB : ∀ x : M, dist q x < r₀ → x ∉ B := fun x hx hxB => by
    have h := infDist_le_dist_of_mem (x := q) hxB
    linarith
  set X : E := e.symm p with hXdef
  have hXsrc : X ∈ e.source := e.toPartialEquiv.map_target hpT
  have heX : e X = p := e.toPartialEquiv.right_inv hpT
  have hXK : X ∈ sliceTangent I Z q :=
    (mfderiv_symm_mem_sliceTangent_of_inner g hr hnorm hconv hq hexp hpT hwin).1
  set W : E := mfderiv I 𝓘(ℝ, E) e.symm p z with hWdef
  have hBW : (mfderiv 𝓘(ℝ, E) I e X W : E) = z :=
    mfderiv_symm_apply_mfderiv_ofOrder hk (c := e.symm) hpT z
  set cur : ℝ → M := fun s => e (X + s • W) with hcurdef
  have hcur0 : cur 0 = p := by
    simp only [hcurdef, zero_smul, add_zero]
    exact heX
  have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => X + s • W) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight W) := by
    have h := (((hasDerivAt_id (0 : ℝ)).smul_const W).const_add X).hasFDerivAt
    simp only [one_smul] at h
    exact h.hasMFDerivAt
  have hX0 : (fun s : ℝ => X + s • W) 0 = X := by
    change X + (0 : ℝ) • W = X
    rw [zero_smul, add_zero]
  have he' : HasMFDerivAt 𝓘(ℝ, E) I e ((fun s : ℝ => X + s • W) 0) (mfderiv 𝓘(ℝ, E) I e X) := by
    rw [hX0]
    exact (e.mdifferentiableAt hk hXsrc).hasMFDerivAt
  have hcurd : HasMFDerivAt 𝓘(ℝ, ℝ) I cur 0 ((1 : ℝ →L[ℝ] ℝ).smulRight z) := by
    refine (he'.comp (0 : ℝ) hlin).congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    change mfderiv 𝓘(ℝ, E) I e X ((1 : ℝ) • W) = (1 : ℝ) • z
    rw [one_smul, one_smul]
    exact hBW
  have hpnq : p ∉ ({q} : Set M) := by
    intro h
    rw [mem_singleton_iff] at h
    rw [h, dist_self] at hpq
    linarith
  have hu : (w : TangentSpace I p) ∈ g.finiteMinimizingDirectionsTo {q} p := by
    refine ⟨hw, ?_⟩
    rw [infDist_singleton, hpq]
    exact (show g.expMap (⟨p, r₀ • w⟩ : TangentBundle I M) ∈ ({q} : Set M) by
      rw [hqw]; exact mem_singleton q)
  have hfv := g.eventually_infDist_sub_le_finite_of_eq hr hnorm isClosed_singleton
    (singleton_nonempty q) hcur0 hcurd hpnq hu (c := -(g.inner p w z) / 2) (by linarith)
  have hsrcev : ∀ᶠ s in 𝓝 (0 : ℝ), X + s • W ∈ e.source := by
    have hc : ContinuousAt (fun s : ℝ => X + s • W) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    exact hc.preimage_mem_nhds (by simpa using e.open_source.mem_nhds hXsrc)
  have hcurZ : ∀ᶠ s in 𝓝[>] (0 : ℝ), cur s ∈ Z := by
    filter_upwards [hfv, hsrcev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hsrc
      hspos
    have hspos' : (0 : ℝ) < s := hspos
    have hd : dist q (cur s) < r₀ := by
      rw [infDist_singleton, infDist_singleton, hpq] at hs
      rw [dist_comm]
      have h1 : s * (-(g.inner p w z) / 2) < 0 := by
        have := mul_pos hspos' hzw
        nlinarith
      linarith
    have hmemK : X + s • W ∈ sliceTangent I Z q :=
      (sliceTangent I Z q).add_mem hXK ((sliceTangent I Z q).smul_mem s hzK)
    have hlen : Real.sqrt (g.inner q (X + s • W) (X + s • W)) < infDist q B := by
      rw [← hdist _ hsrc, hqB]
      exact hd
    have h := expMap_mem_maxSliceLocusOfOrder_of_lt_infDist g hr hnorm hCcl hconv hq hmemK hlen
    change e (X + s • W) ∈ Z
    rw [hexp _ hsrc]
    exact h
  obtain ⟨ρp, hρp, hch⟩ := DistanceSmoothing.exists_uniform_normal_partialDiffeomorph g hr hnorm
    (isCompact_singleton (x := p))
  obtain ⟨ep, -, htgtp, hexpp, -, -, h0p, he0p, hderivp⟩ := hch p rfl
  have hpTp : p ∈ ep.target := by rw [htgtp]; exact mem_ball_self hρp
  have hsymm0 : ep.symm p = 0 := by
    rw [← he0p]
    exact ep.toPartialEquiv.left_inv h0p
  set U : ℝ → E := fun s => ep.symm (cur s) with hUdef
  have hU0 : U 0 = 0 := by
    change ep.symm (cur 0) = 0
    rw [hcur0]
    exact hsymm0
  have hUd : HasDerivAt U z 0 := by
    have h := hasDerivAt_comp_of_hasMFDerivAt (f := ep.symm) (γ := cur)
      (by rw [hcur0]; exact ep.symm.mdifferentiableAt hk hpTp) hcurd
    rw [hcur0] at h
    have hid : (mfderiv I 𝓘(ℝ, E) ep.symm p z : E) = z := by
      have h2 := mfderiv_symm_apply_mfderiv_ofOrder hk (c := ep.symm) hpTp z
      have hd' : HasMFDerivAt 𝓘(ℝ, E) I ep (ep.symm p) (ContinuousLinearMap.id ℝ E) := by
        rw [hsymm0]; exact hderivp
      change mfderiv 𝓘(ℝ, E) I ep (ep.symm p) (mfderiv I 𝓘(ℝ, E) ep.symm p z) = z at h2
      rw [hd'.mfderiv] at h2
      exact h2
    rw [hid] at h
    exact h
  have hslope : Tendsto (fun s : ℝ => s⁻¹ • U s) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have h := hUd.tendsto_slope.mono_left (nhdsWithin_mono _ (s := Set.Ioi (0 : ℝ))
      fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => Set.mem_compl_singleton_iff.mpr (ne_of_gt ht))
    refine h.congr' (Eventually.of_forall fun s => ?_)
    rw [slope_def_module, hU0, sub_zero, sub_zero]
  set N : E → ℝ := fun v => Real.sqrt (g.inner p v v) with hNdef
  have hNc : Continuous N := by
    refine Real.continuous_sqrt.comp ?_
    exact (g.inner p).continuous₂.comp (continuous_id.prodMk continuous_id)
  have hz0 : z ≠ 0 := by
    intro hz
    have h0 : g.inner p w z = 0 := by rw [hz]; exact (g.inner p w).map_zero
    linarith
  have hNz : 0 < N z := Real.sqrt_pos.2 (g.pos p z hz0)
  set F : E → E := fun v => (N v)⁻¹ • v with hFdef
  have hFc : ContinuousAt F z := ((hNc.continuousAt).inv₀ hNz.ne').smul continuousAt_id
  have hNsmul : ∀ c : ℝ, 0 ≤ c → ∀ v : E, N (c • v) = c * N v := by
    intro c hc v
    change Real.sqrt (g.inner p (c • v) (c • v)) = c * Real.sqrt (g.inner p v v)
    have h1 : g.inner p (c • v) (c • v) = c ^ 2 * g.inner p v v := by
      rw [shaveInner_smul_left, shaveInner_smul_right]; ring
    rw [h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have hFscale : ∀ c : ℝ, 0 < c → ∀ v : E, F (c • v) = F v := by
    intro c hc v
    change (N (c • v))⁻¹ • (c • v) = (N v)⁻¹ • v
    rw [hNsmul c hc.le, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne',
      mul_one]
  have hunitF : ∀ v : E, v ≠ 0 → g.inner p (F v) (F v) = 1 := by
    intro v hv
    have hpos := g.pos p v hv
    change g.inner p ((N v)⁻¹ • v) ((N v)⁻¹ • v) = 1
    rw [shaveInner_smul_left, shaveInner_smul_right]
    have hsq : N v ^ 2 = g.inner p v v := Real.sq_sqrt hpos.le
    have hN0 : N v ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    field_simp
    linarith
  have hÛ : Tendsto (fun s => F (U s)) (𝓝[>] (0 : ℝ)) (𝓝 (F z)) := by
    have h := hFc.tendsto.comp hslope
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hFscale s⁻¹ (inv_pos.2 hs) (U s)
  set c₀ : ℝ := g.inner p w (F z) / 2 with hc₀def
  have hwFz : g.inner p w (F z) = (N z)⁻¹ * g.inner p w z := by
    change g.inner p w ((N z)⁻¹ • z) = _
    rw [shaveInner_smul_right]
  have hc₀ : 0 < c₀ := by
    rw [hc₀def, hwFz]
    have := mul_pos (inv_pos.2 hNz) hzw
    linarith
  have hc₀ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), c₀ < g.inner p w (F (U s)) := by
    have hcw : Continuous (fun v : E => g.inner p w v) := (g.inner p w).continuous
    have h := (hcw.tendsto (F z)).comp hÛ
    exact h.eventually (lt_mem_nhds (by rw [hc₀def]; linarith))
  have hUne : ∀ᶠ s in 𝓝[>] (0 : ℝ), U s ≠ 0 := by
    have h := hslope.eventually (isOpen_ne.mem_nhds hz0)
    filter_upwards [h, self_mem_nhdsWithin] with s hs hspos
    intro hU
    apply hs
    rw [hU, smul_zero]
  have hcurT : ∀ᶠ s in 𝓝[>] (0 : ℝ), cur s ∈ ep.target := by
    have hc : ContinuousAt cur 0 := hcurd.continuousAt
    have h : ∀ᶠ s in 𝓝 (0 : ℝ), cur s ∈ ep.target :=
      hc.preimage_mem_nhds (by rw [hcur0]; exact ep.open_target.mem_nhds hpTp)
    exact h.filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ₁, hρ₁, hrad⟩ := exists_radial_dist_eq g hr hnorm p
  set τ₀ : ℝ := min ρ₁ (2 * r₀ * c₀) with hτ₀def
  have hτ₀ : 0 < τ₀ := lt_min hρ₁ (by positivity)
  have hmin : dist p (g.expMap (⟨p, r₀ • w⟩ : TangentBundle I M)) = r₀ := by rw [hqw]; exact hpq
  have havoid : ∀ e' : E, g.inner p e' e' = 1 → c₀ ≤ g.inner p w e' → ∀ τ ∈ Ioo 0 τ₀,
      g.expMap (⟨p, τ • e'⟩ : TangentBundle I M) ∉ B := by
    intro e' he' hwe' τ hτ
    apply hnotB
    have h := dist_expMap_lt_of_hinge g hr hnorm hsec hw hr₀ hmin hrad he' hwe' hτ.1
      (lt_of_lt_of_le hτ.2 (min_le_left _ _)) (lt_of_lt_of_le hτ.2 (min_le_right _ _))
    rwa [hqw] at h
  have hgood : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ τ ∈ Ioo 0 τ₀,
      g.expMap (⟨p, τ • F (U s)⟩ : TangentBundle I M) ∈ Z := by
    filter_upwards [hcurZ, hcurT, hUne, hc₀ev] with s hsZ hsT hsne hsc
    set u : E := U s with hudef
    have husrc : u ∈ ep.source := ep.toPartialEquiv.map_target hsT
    have hepu : ep u = cur s := ep.toPartialEquiv.right_inv hsT
    have hNu : 0 < N u := Real.sqrt_pos.2 (g.pos p u hsne)
    have h1 : g.expMap (⟨p, (1 : ℝ) • u⟩ : TangentBundle I M) ∈ Z := by
      have h2 : g.expMap (⟨p, (1 : ℝ) • u⟩ : TangentBundle I M) = ep u := by
        rw [hexpp u husrc]
        exact congrArg (fun v : E => g.expMap (⟨p, v⟩ : TangentBundle I M)) (one_smul ℝ u)
      rw [h2, hepu]
      exact hsZ
    have hseg := expMap_smul_mem_maxSliceLocusOfOrder_of_mem g hr hnorm hconv hpC one_pos h1
    have hin : ∀ τ ∈ Ioc 0 (N u), g.expMap (⟨p, τ • F u⟩ : TangentBundle I M) ∈ Z := by
      intro τ hτ
      have hv : (τ • F u : E) = (τ / N u) • u := by
        change τ • ((N u)⁻¹ • u) = (τ / N u) • u
        rw [smul_smul, div_eq_mul_inv]
      have heq : g.expMap (⟨p, τ • F u⟩ : TangentBundle I M) =
          g.expMap (⟨p, (τ / N u) • u⟩ : TangentBundle I M) :=
        congrArg (fun v : E => g.expMap (⟨p, v⟩ : TangentBundle I M)) hv
      rw [heq]
      exact hseg (τ / N u) ⟨div_pos hτ.1 hNu, (div_le_one hNu).2 hτ.2⟩
    exact expMap_smul_mem_maxSliceLocusOfOrder_of_notMem g hr hnorm hCcl hconv hNu hin
      fun τ hτ => havoid (F u) (hunitF u hsne) hsc.le τ hτ
  have hlimZ : ∀ τ ∈ Ioo 0 τ₀, g.expMap (⟨p, τ • F z⟩ : TangentBundle I M) ∈ Z := by
    intro τ hτ
    have hsm : Continuous (fun v : E => τ • v) := continuous_const.smul continuous_id
    have hcont : Continuous (fun v : E => g.expMap (⟨p, τ • v⟩ : TangentBundle I M)) :=
      (g.continuous_expMap_of_completeSpace hr hnorm).comp
        ((FiberBundle.totalSpaceMk_isInducing E (TangentSpace I) p).continuous.comp hsm)
    have htend : Tendsto (fun s => g.expMap (⟨p, τ • F (U s)⟩ : TangentBundle I M)) (𝓝[>] (0 : ℝ))
        (𝓝 (g.expMap (⟨p, τ • F z⟩ : TangentBundle I M))) := (hcont.tendsto _).comp hÛ
    have hmemC : g.expMap (⟨p, τ • F z⟩ : TangentBundle I M) ∈ C :=
      hclZ (mem_closure_of_tendsto htend (hgood.mono fun s hs => hs τ hτ))
    by_contra hZ
    exact havoid (F z) (hunitF z hz0) (by rw [hc₀def]; linarith) τ hτ ⟨hmemC, hZ⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < τ₀ / N z by positivity)] with s hs
  have hv : (s • z : E) = (s * N z) • F z := by
    change s • z = (s * N z) • ((N z)⁻¹ • z)
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hNz.ne', mul_one]
  have heq : g.expMap (⟨p, s • z⟩ : TangentBundle I M) =
      g.expMap (⟨p, (s * N z) • F z⟩ : TangentBundle I M) :=
    congrArg (fun v : E => g.expMap (⟨p, v⟩ : TangentBundle I M)) hv
  have h1 := hs.2
  rw [lt_div_iff₀ hNz] at h1
  have key := hlimZ _ ⟨mul_pos hs.1 hNz, h1⟩
  rw [← heq] at key
  exact key

theorem eventually_expMap_notMem_maxSliceLocusOfOrder_of_foot [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C) {y : M} (hy : y ∈ C) {u : E}
    (hu : g.inner y u u = 1) (hl : 0 < infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C))
    (hfoot : (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M)
      (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C))).proj ∈ relBoundaryOfOrder I (r : ℕ∞ω) C)
    (ξ : E)
    (hξ : 0 ≤ g.inner (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M)
      (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C))).proj ξ
      (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C))).snd) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), g.expMap (⟨(g.geodesicFlow (⟨y, u⟩ : TangentBundle I M)
      (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C))).proj, s • ξ⟩ : TangentBundle I M) ∉
        maxSliceLocusOfOrder I (r : ℕ∞ω) C := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  set Z := maxSliceLocusOfOrder I (r : ℕ∞ω) C with hZdef
  set B := relBoundaryOfOrder I (r : ℕ∞ω) C with hBdef
  set l := infDist y B with hldef
  set P := g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) l with hP
  set p : M := P.proj with hpdef
  have hflow : ∀ τ : ℝ, g.expMap (⟨y, τ • u⟩ : TangentBundle I M) =
      (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) τ).proj := fun τ =>
    g.expMap_smul_eq_proj_geodesicFlow hr1 y u τ (by rw [hD]; exact mem_univ _)
  have hfoot' : g.expMap (⟨y, l • u⟩ : TangentBundle I M) ∈ B := by rw [hflow]; exact hfoot
  obtain ⟨-, hsegZ, hsegd⟩ := foot_segment_relBoundaryOfOrder g hr hnorm hconv hy hu hfoot'
  obtain ⟨hseg, -⟩ := dist_infDist_expMap_smul_of_foot g hr hnorm hu hfoot'
  have hpC : p ∈ C := relBoundaryOfOrder_subset hfoot
  have hpZ : p ∉ Z := hfoot.2
  have hPunit : g.inner p P.snd P.snd = 1 := by
    rw [hpdef, hP, g.inner_geodesicFlow_eq hr1 _ l (by rw [hD]; exact mem_univ _)]
    exact hu
  set vP : E := P.snd with hvPdef
  set w : E := (-1 : ℝ) • vP with hwdef
  have hw : g.inner p w w = 1 := by
    rw [hwdef, shaveInner_smul_left, shaveInner_smul_right, hPunit]; norm_num
  have hwflow : ∀ s : ℝ, g.expMap (⟨p, s • w⟩ : TangentBundle I M) =
      (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) (l - s)).proj := by
    intro s
    have h1 := g.expMap_smul_eq_proj_geodesicFlow hr1 p w s (by rw [hD]; exact mem_univ _)
    have h2 := proj_geodesicFlow_neg_snd g hr hnorm P s
    calc g.expMap (⟨p, s • w⟩ : TangentBundle I M)
        = (g.geodesicFlow (⟨p, w⟩ : TangentBundle I M) s).proj := h1
      _ = (g.geodesicFlow P (-s)).proj := h2
      _ = (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) (l - s)).proj := by
          rw [hP, ← geodesicFlow_add_of_complete g hr hnorm, ← sub_eq_add_neg]
  have hwin : ∀ᶠ s in 𝓝[>] (0 : ℝ), g.expMap (⟨p, s • w⟩ : TangentBundle I M) ∈ Z := by
    filter_upwards [Ioo_mem_nhdsGT hl] with s hs
    have h := hsegZ (l - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [← hwflow] at h
    exact h
  have : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  obtain ⟨ρ, hρ, hch⟩ := DistanceSmoothing.exists_uniform_normal_partialDiffeomorph g hr hnorm
    (isCompact_closedBall p l)
  set r₀ : ℝ := min (l / 2) (ρ / 2) with hr₀def
  have hr₀ : 0 < r₀ := lt_min (by linarith) (by linarith)
  have hr₀l : r₀ ≤ l / 2 := min_le_left _ _
  have hr₀ρ : r₀ ≤ ρ / 2 := min_le_right _ _
  set q : M := (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) (l - r₀)).proj with hqdef
  have hqZ : q ∈ Z := hsegZ (l - r₀) ⟨by linarith, by linarith⟩
  have hqB : infDist q B = r₀ := by
    rw [hqdef, hsegd (l - r₀) ⟨by linarith, by linarith⟩]; ring
  have hpq : dist p q = r₀ := by
    have h := hseg l ⟨hl.le, le_rfl⟩ (l - r₀) ⟨by linarith, by linarith⟩
    rw [hflow, hflow] at h
    rw [hpdef, hP, hqdef, h, show l - (l - r₀) = r₀ by ring, abs_of_pos hr₀]
  have hqw : g.expMap (⟨p, r₀ • w⟩ : TangentBundle I M) = q := hwflow r₀
  have hqK : q ∈ closedBall p l := by
    rw [mem_closedBall, dist_comm, hpq]; linarith
  obtain ⟨e, -, htgt, hexp, hdist, -, -, -, -⟩ := hch q hqK
  have hpT : p ∈ e.target := by
    rw [htgt, mem_ball, hpq]; linarith
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  simp only [not_not] at hcon
  have hξin := eventually_expMap_smul_mem_of_frequently g hr hnorm hconv hpC hcon
  obtain ⟨ε, hε, hvin⟩ := exists_inner_sub_smul g hr hnorm hconv hqZ hexp hpT hpC hξin hwin
  set v : E := ξ - ε • w with hvdef
  have hvK := (mfderiv_symm_mem_sliceTangent_of_inner g hr hnorm hconv hqZ hexp hpT hvin).2
  set z : E := (-1 : ℝ) • v with hzdef
  have hzK : (mfderiv I 𝓘(ℝ, E) e.symm p z : E) ∈ sliceTangent I Z q := by
    have h := (sliceTangent I Z q).smul_mem (-1 : ℝ) hvK
    have hlin : (mfderiv I 𝓘(ℝ, E) e.symm p z : E) =
        (-1 : ℝ) • (mfderiv I 𝓘(ℝ, E) e.symm p v : E) :=
      (mfderiv I 𝓘(ℝ, E) e.symm p).map_smul (-1) v
    rw [hlin]
    exact h
  have hzw : 0 < g.inner p w z := by
    have h1 : g.inner p w z = -(g.inner p w ξ) + ε := by
      rw [hzdef, hvdef, shaveInner_smul_right, shaveInner_sub_right, shaveInner_smul_right, hw]
      ring
    have h2 : g.inner p w ξ = -(g.inner p ξ vP) := by
      rw [hwdef, shaveInner_smul_left, shaveInner_symm]
      ring
    rw [h1, h2]
    linarith
  have hzin := inner_of_acute g hr hnorm hsec hCcl hconv hqZ hexp hdist hpT hpC hw hr₀ hqw hpq hqB
    hwin hzK hzw
  exact hpZ (mem_maxSliceLocusOfOrder_of_inner_neg g hr hnorm hconv hvin hzin)

theorem expMap_notMem_maxSliceLocusOfOrder_of_foot [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C) {K : Set M}
    (hK : IsCompact K) :
    ∃ ρ > 0, ∀ y ∈ C, ∀ u : E, g.inner y u u = 1 →
      0 < infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C) →
      (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M)
        (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C))).proj ∈ relBoundaryOfOrder I (r : ℕ∞ω) C →
      (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M)
        (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C))).proj ∈ K →
      ∀ ξ : E, 0 ≤ g.inner (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M)
          (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C))).proj ξ
          (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M)
            (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C))).snd →
        g.inner (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M)
          (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C))).proj ξ ξ < ρ ^ 2 →
        g.expMap (⟨(g.geodesicFlow (⟨y, u⟩ : TangentBundle I M)
          (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C))).proj, ξ⟩ : TangentBundle I M) ∉
            maxSliceLocusOfOrder I (r : ℕ∞ω) C := by
  obtain ⟨ρ, hρ, hcone⟩ := exists_expMap_smul_mem_maxSliceLocusOfOrder g hr hnorm hK
  refine ⟨ρ, hρ, fun y hy u hu hl hfoot hPK ξ hξ hlen hmem => ?_⟩
  have hev := eventually_expMap_notMem_maxSliceLocusOfOrder_of_foot g hr hnorm hsec hCcl hconv hy hu
    hl hfoot ξ hξ
  have hall := hcone hconv _ hPK (relBoundaryOfOrder_subset hfoot) ξ hlen hmem
  obtain ⟨s, hs, hsI⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
  exact hs (hall s ⟨hsI.1, hsI.2.le⟩)

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

end
end

section
set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem mem_sliceTangent_of_expMap_mem
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hconv : IsTotallyConvexFinite g C) {x : M}
    (hx : x ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) {W : E} {d : ℝ} (hd : 0 < d)
    (hend : g.expMap (⟨x, d • W⟩ : TangentBundle I M) ∈ C) :
    W ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) x := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  have hflow : ∀ τ : ℝ, g.expMap (⟨x, τ • W⟩ : TangentBundle I M) =
      (g.geodesicFlow (⟨x, W⟩ : TangentBundle I M) τ).proj := fun τ =>
    g.expMap_smul_eq_proj_geodesicFlow hr1 x W τ (by rw [hD]; exact mem_univ _)
  have hZ := hconv.proj_geodesicFlow_mem_maxSliceLocusOfOrder_of_start hr hnorm
    (⟨x, W⟩ : TangentBundle I M) hd hx (by rw [← hflow]; exact hend)
  exact snd_mem_sliceTangent_of_eventually g hr1 (⟨x, W⟩ : TangentBundle I M)
    (fun s => by rw [hD]; exact mem_univ _)
    (by filter_upwards [Ioo_mem_nhdsGT hd] with s hs using hZ s ⟨hs.1.le, hs.2⟩)

theorem snd_mem_sliceTangent_of_mem_maxSliceLocusOfOrder
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hconv : IsTotallyConvexFinite g C) (p : TangentBundle I M) {ℓ s : ℝ}
    (hmaps : ∀ t ∈ Icc 0 ℓ, (g.geodesicFlow p t).proj ∈ C) (hs : s ∈ Ioo 0 ℓ)
    (hsZ : (g.geodesicFlow p s).proj ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) :
    (g.geodesicFlow p s).snd ∈
      sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) (g.geodesicFlow p s).proj := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  obtain ⟨U, hU, hsU, hUeq⟩ := maxSliceLocusOfOrder_eq_near g hr hnorm hconv hsZ
  set σ : ℝ := Real.sqrt (g.inner p.proj p.snd p.snd) with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hγc : Continuous (fun t : ℝ => (g.geodesicFlow p t).proj) := by
    refine LipschitzWith.continuous (K := ⟨σ, hσ0⟩) (LipschitzWith.of_dist_le_mul fun a b => ?_)
    rw [Real.dist_eq, abs_sub_comm]
    exact g.dist_proj_geodesicFlow_le hr1 hnorm (fun τ _ => by rw [hD]; exact mem_univ _)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hγc) s hsU
  have hδ' : 0 < min δ (ℓ - s) := lt_min hδ (by linarith [hs.2])
  refine snd_mem_sliceTangent_of_right g hr hnorm p hδ' fun τ hτ => ?_
  have hτU : (g.geodesicFlow p τ).proj ∈ U := by
    refine hball ?_
    rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith [hτ.1])]
    linarith [hτ.2, min_le_left δ (ℓ - s)]
  have hτC : (g.geodesicFlow p τ).proj ∈ C :=
    hmaps τ ⟨by linarith [hτ.1, hs.1], by linarith [hτ.2, min_le_right δ (ℓ - s)]⟩
  have h : (g.geodesicFlow p τ).proj ∈ U ∩ maxSliceLocusOfOrder I (r : ℕ∞ω) C := by
    rw [hUeq]; exact ⟨hτU, hτC⟩
  exact h.2

theorem infDist_relBoundaryOfOrder_step_of_inner_nonpos [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂) {C : Set M}
    (hshiftZ : ∀ x ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C, ∃ ρ > 0,
      ∀ y ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C, dist x y < ρ → ∀ u w : E,
      g.inner y u u = 1 → g.inner y w w = 1 → g.inner y u w = 0 →
      u ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) y →
      w ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) y →
      g.expMap (⟨y, infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C) • u⟩ : TangentBundle I M) ∈
        relBoundaryOfOrder I (r : ℕ∞ω) C →
      ∀ h ∈ Ico 0 ρ, infDist (g.expMap (⟨y, h • w⟩ : TangentBundle I M))
          (relBoundaryOfOrder I (r : ℕ∞ω) C) ≤ infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C))
    {x : M} (hx : x ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) {u : E} (hu : g.inner x u u = 1)
    (huT : u ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) x)
    (hfoot : g.expMap (⟨x, infDist x (relBoundaryOfOrder I (r : ℕ∞ω) C) • u⟩ : TangentBundle I M) ∈
      relBoundaryOfOrder I (r : ℕ∞ω) C)
    {e : E} (he : g.inner x e e = 1) (heT : e ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) x)
    (hc : g.inner x u e ≤ 0) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), infDist (g.expMap (⟨x, h • e⟩ : TangentBundle I M))
        (relBoundaryOfOrder I (r : ℕ∞ω) C) ≤
      infDist x (relBoundaryOfOrder I (r : ℕ∞ω) C) - h * g.inner x u e := by
  set B := relBoundaryOfOrder I (r : ℕ∞ω) C with hBdef
  obtain ⟨ρ₀, hρ₀, hshift⟩ := hshiftZ x hx
  obtain ⟨ρ₁, hρ₁, hrad⟩ := exists_radial_dist_eq g hr hnorm x
  set c : ℝ := g.inner x u e with hcdef
  have heu : g.inner x e u = c := by rw [shaveInner_symm]
  have hw2 : g.inner x (e - c • u) (e - c • u) = 1 - c ^ 2 := by
    simp only [shaveInner_sub_left, shaveInner_sub_right, shaveInner_smul_left,
      shaveInner_smul_right, he, hu, heu, ← hcdef]
    ring
  have hnn : 0 ≤ g.inner x (e - c • u) (e - c • u) :=
    DifferentialGeometry.Geometry.Metric.finite_inner_self_nonneg g x _
  rw [hw2] at hnn
  set n : ℝ := Real.sqrt (1 - c ^ 2) with hndef
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  have hnsq : n ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hnn
  have hn1 : n ≤ 1 := by nlinarith [sq_nonneg c]
  rcases eq_or_lt_of_le hn0 with hnzero | hnpos
  · have hc1 : c = -1 := by
      have h := hnsq
      rw [← hnzero] at h
      nlinarith
    filter_upwards [Ioo_mem_nhdsGT hρ₁] with h hh
    have hd : dist x (g.expMap (⟨x, h • e⟩ : TangentBundle I M)) = h :=
      hrad e he h ⟨hh.1.le, hh.2⟩
    have htri : infDist (g.expMap (⟨x, h • e⟩ : TangentBundle I M)) B ≤
        infDist x B + dist (g.expMap (⟨x, h • e⟩ : TangentBundle I M)) x :=
      infDist_le_infDist_add_dist
    rw [dist_comm, hd] at htri
    refine htri.trans (le_of_eq ?_)
    rw [hc1]
    ring
  · have hne : n ≠ 0 := ne_of_gt hnpos
    have hw : g.inner x (n⁻¹ • (e - c • u)) (n⁻¹ • (e - c • u)) = 1 := by
      rw [shaveInner_smul_left, shaveInner_smul_right, hw2, ← hnsq]
      field_simp
    have huw : g.inner x u (n⁻¹ • (e - c • u)) = 0 := by
      rw [shaveInner_smul_right, shaveInner_sub_right, shaveInner_smul_right, hu, ← hcdef]
      ring
    have hwe : g.inner x (n⁻¹ • (e - c • u)) e = n := by
      rw [shaveInner_smul_left, shaveInner_sub_left, shaveInner_smul_left, he, ← hcdef]
      have h1 : 1 - c * c = n ^ 2 := by rw [hnsq]; ring
      rw [h1]
      field_simp
    have hwT : (n⁻¹ • (e - c • u) : E) ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) x :=
      (sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) x).smul_mem n⁻¹
        ((sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) x).sub_mem heT
          ((sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) x).smul_mem c huT))
    have hδ : 0 < min ρ₀ ρ₁ := lt_min hρ₀ hρ₁
    filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    obtain ⟨hh0, hhδ⟩ := hh
    have hhρ₀ : h < ρ₀ := lt_of_lt_of_le hhδ (min_le_left _ _)
    have hhρ₁ : h < ρ₁ := lt_of_lt_of_le hhδ (min_le_right _ _)
    have hhn0 : 0 < h * n := mul_pos hh0 hnpos
    have hhnle : h * n ≤ h := by nlinarith
    have hshiftb : infDist (g.expMap (⟨x, (h * n) • (n⁻¹ • (e - c • u))⟩ : TangentBundle I M))
        B ≤ infDist x B :=
      hshift x hx (by rw [dist_self]; exact hρ₀) u (n⁻¹ • (e - c • u)) hu hw huw huT hwT hfoot
        (h * n) ⟨hhn0.le, lt_of_le_of_lt hhnle hhρ₀⟩
    have hminw : dist x (g.expMap (⟨x, (h * n) • (n⁻¹ • (e - c • u))⟩ : TangentBundle I M)) =
        h * n := hrad _ hw (h * n) ⟨hhn0.le, lt_of_le_of_lt hhnle hhρ₁⟩
    have hmine : dist x (g.expMap (⟨x, h • e⟩ : TangentBundle I M)) = h :=
      hrad e he h ⟨hh0.le, hhρ₁⟩
    have hhinge := dist_sq_le_hinge_finite g hr hnorm hsec x hhn0 hh0 hw he hminw hmine
    rw [hwe] at hhinge
    have hcn : (0 : ℝ) ≤ h * (-c) := mul_nonneg hh0.le (by linarith)
    have hsq : dist (g.expMap (⟨x, (h * n) • (n⁻¹ • (e - c • u))⟩ : TangentBundle I M))
        (g.expMap (⟨x, h • e⟩ : TangentBundle I M)) ^ 2 ≤ (h * (-c)) ^ 2 := by
      have heq : (h * n) ^ 2 + h ^ 2 - 2 * (h * n) * h * n = (h * (-c)) ^ 2 := by
        linear_combination (-h ^ 2) * hnsq
      linarith
    have hdle : dist (g.expMap (⟨x, (h * n) • (n⁻¹ • (e - c • u))⟩ : TangentBundle I M))
        (g.expMap (⟨x, h • e⟩ : TangentBundle I M)) ≤ h * (-c) := by
      have hroot := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hcn] at hroot
    have hfinal : infDist (g.expMap (⟨x, h • e⟩ : TangentBundle I M)) B ≤
        infDist (g.expMap (⟨x, (h * n) • (n⁻¹ • (e - c • u))⟩ : TangentBundle I M)) B +
          dist (g.expMap (⟨x, h • e⟩ : TangentBundle I M))
            (g.expMap (⟨x, (h * n) • (n⁻¹ • (e - c • u))⟩ : TangentBundle I M)) :=
      infDist_le_infDist_add_dist
    rw [dist_comm] at hfinal
    refine hfinal.trans ((add_le_add hshiftb hdle).trans (le_of_eq ?_))
    ring

theorem infDist_relBoundaryOfOrder_step_of_inner_pos [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂) {C : Set M}
    (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C)
    (hshiftZ : ∀ x ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C, ∃ ρ > 0,
      ∀ y ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C, dist x y < ρ → ∀ u w : E,
      g.inner y u u = 1 → g.inner y w w = 1 → g.inner y u w = 0 →
      u ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) y →
      w ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) y →
      g.expMap (⟨y, infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C) • u⟩ : TangentBundle I M) ∈
        relBoundaryOfOrder I (r : ℕ∞ω) C →
      ∀ h ∈ Ico 0 ρ, infDist (g.expMap (⟨y, h • w⟩ : TangentBundle I M))
          (relBoundaryOfOrder I (r : ℕ∞ω) C) ≤ infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C))
    {x : M} (hx : x ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) {u : E} (hu : g.inner x u u = 1)
    (hfoot : g.expMap (⟨x, infDist x (relBoundaryOfOrder I (r : ℕ∞ω) C) • u⟩ : TangentBundle I M) ∈
      relBoundaryOfOrder I (r : ℕ∞ω) C)
    {e : E} (he : g.inner x e e = 1) (heT : e ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) x)
    (hc : 0 < g.inner x u e) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), infDist (g.expMap (⟨x, h • e⟩ : TangentBundle I M))
        (relBoundaryOfOrder I (r : ℕ∞ω) C) ≤
      infDist x (relBoundaryOfOrder I (r : ℕ∞ω) C) - h * g.inner x u e := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  set Z := maxSliceLocusOfOrder I (r : ℕ∞ω) C with hZdef
  set B := relBoundaryOfOrder I (r : ℕ∞ω) C with hBdef
  obtain ⟨ρ₀, hρ₀, hshift⟩ := hshiftZ x hx
  obtain ⟨ρ₁, hρ₁, hrad⟩ := exists_radial_dist_eq g hr hnorm x
  have hBcl : IsClosed B := isClosed_relBoundaryOfOrder g hr hnorm hCcl hconv
  have hfne : B.Nonempty := ⟨_, hfoot⟩
  have hlpos : 0 < infDist x B := (hBcl.notMem_iff_infDist_pos hfne).1 fun hB => hB.2 hx
  have hxC : x ∈ C := maxSliceLocusOfOrder_subset hx
  obtain ⟨-, hsegZ, -⟩ := foot_segment_relBoundaryOfOrder g hr hnorm hconv hxC hu hfoot
  have hc1 : g.inner x u e ≤ 1 := by
    have hcs := DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.abs_finite_inner_le g x u e
    rw [hu, he, Real.sqrt_one, mul_one] at hcs
    exact (abs_le.mp hcs).2
  obtain ⟨hseg, hτ⟩ := dist_infDist_expMap_smul_of_foot g hr hnorm hu hfoot
  set l : ℝ := infDist x B with hldef
  set c : ℝ := g.inner x u e with hcdef
  have hτlip : ∀ s t : ℝ, dist (g.expMap (⟨x, s • u⟩ : TangentBundle I M))
      (g.expMap (⟨x, t • u⟩ : TangentBundle I M)) ≤ |t - s| := by
    intro s t
    have h := g.dist_expMap_smul_le_of_completeSpace hr1 hnorm (x := x) u s t
    rwa [hu, Real.sqrt_one, one_mul] at h
  have hτc : Continuous (fun t : ℝ => g.expMap (⟨x, t • u⟩ : TangentBundle I M)) := by
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun s t => ?_)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm]
    exact hτlip s t
  have hτ0 : g.expMap (⟨x, (0 : ℝ) • u⟩ : TangentBundle I M) = x := by
    rw [zero_smul]; exact g.expMap_zero hr1 x
  have hflowx : ∀ τ : ℝ, g.expMap (⟨x, τ • u⟩ : TangentBundle I M) =
      (g.geodesicFlow (⟨x, u⟩ : TangentBundle I M) τ).proj := fun τ =>
    g.expMap_smul_eq_proj_geodesicFlow hr1 x u τ (by rw [hD]; exact mem_univ _)
  have hδ : 0 < min (min (ρ₀ / 4) ρ₁) (l / 4) := lt_min (lt_min (by linarith) hρ₁) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
  obtain ⟨hh0, hhδ⟩ := hh
  have hhρ₀ : h < ρ₀ / 4 := lt_of_lt_of_le hhδ ((min_le_left _ _).trans (min_le_left _ _))
  have hhρ₁ : h < ρ₁ := lt_of_lt_of_le hhδ ((min_le_left _ _).trans (min_le_right _ _))
  have hhl : h < l / 4 := lt_of_lt_of_le hhδ (min_le_right _ _)
  have hxz : dist x (g.expMap (⟨x, h • e⟩ : TangentBundle I M)) = h := hrad e he h ⟨hh0.le, hhρ₁⟩
  have hzZ : g.expMap (⟨x, h • e⟩ : TangentBundle I M) ∈ Z := by
    have hheT : (h • e : E) ∈ sliceTangent I Z x := (sliceTangent I Z x).smul_mem h heT
    refine expMap_mem_maxSliceLocusOfOrder_of_lt_infDist g hr hnorm hCcl hconv hx hheT ?_
    have h1 : g.inner x (h • e) (h • e) = h ^ 2 := by
      rw [shaveInner_smul_left, shaveInner_smul_right, he]; ring
    rw [h1, Real.sqrt_sq hh0.le]
    linarith
  set z : M := g.expMap (⟨x, h • e⟩ : TangentBundle I M) with hzdef
  change infDist z B ≤ l - h * c
  have hzx : dist z x = h := by rw [dist_comm]; exact hxz
  obtain ⟨t₀, ht₀mem, ht₀min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlpos.le)
    ((continuous_const.dist hτc).continuousOn :
      ContinuousOn (fun t => dist z (g.expMap (⟨x, t • u⟩ : TangentBundle I M))) (Icc 0 l))
  have hmin : ∀ t ∈ Icc 0 l, dist z (g.expMap (⟨x, t₀ • u⟩ : TangentBundle I M)) ≤
      dist z (g.expMap (⟨x, t • u⟩ : TangentBundle I M)) := fun t ht => ht₀min ht
  have hxt₀ : dist x (g.expMap (⟨x, t₀ • u⟩ : TangentBundle I M)) = t₀ := (hτ t₀ ht₀mem).1
  have hψt₀ : infDist (g.expMap (⟨x, t₀ • u⟩ : TangentBundle I M)) B = l - t₀ :=
    (hτ t₀ ht₀mem).2
  set τ₀ : M := g.expMap (⟨x, t₀ • u⟩ : TangentBundle I M) with hτ₀def
  have hmin0 : dist z τ₀ ≤ dist z (g.expMap (⟨x, (0 : ℝ) • u⟩ : TangentBundle I M)) :=
    hmin 0 ⟨le_rfl, hlpos.le⟩
  rw [hτ0, hzx] at hmin0
  set rr : ℝ := dist z τ₀ with hrrdef
  have hrrnn : 0 ≤ rr := dist_nonneg
  have ht₀le : t₀ ≤ 2 * h := by
    have htri : dist x τ₀ ≤ dist x z + dist z τ₀ := dist_triangle _ _ _
    rw [hxt₀, hxz] at htri
    linarith
  have ht₀pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀mem.1 with hzero | hposi
    · exfalso
      have hτ₀x : τ₀ = x := by rw [hτ₀def, ← hzero]; exact hτ0
      have hrr_eq : rr = h := by rw [hrrdef, hτ₀x]; exact hzx
      have hspos : 0 < min l (h * c) := lt_min hlpos (mul_pos hh0 hc)
      have hsl : min l (h * c) ≤ l := min_le_left _ _
      have hshc : min l (h * c) ≤ h * c := min_le_right _ _
      have hminu : dist x (g.expMap (⟨x, min l (h * c) • u⟩ : TangentBundle I M)) =
          min l (h * c) := (hτ _ ⟨hspos.le, hsl⟩).1
      have hhinge : dist (g.expMap (⟨x, min l (h * c) • u⟩ : TangentBundle I M)) z ^ 2 ≤
          min l (h * c) ^ 2 + h ^ 2 - 2 * min l (h * c) * h * c :=
        dist_sq_le_hinge_finite g hr hnorm hsec x hspos hh0 hu he hminu hxz
      have hmins : rr ≤ dist z (g.expMap (⟨x, min l (h * c) • u⟩ : TangentBundle I M)) :=
        hmin _ ⟨hspos.le, hsl⟩
      have hge : h ≤ dist (g.expMap (⟨x, min l (h * c) • u⟩ : TangentBundle I M)) z := by
        rw [dist_comm]; linarith
      exact Nonnegative.hinge_foot_start_false hspos hh0 hc hge hshc hhinge
    · exact hposi
  have ht₀l : t₀ < l := by linarith
  have hτ₀Z : τ₀ ∈ Z := by
    rw [hτ₀def, hflowx]; exact hsegZ t₀ ⟨ht₀pos.le, ht₀l⟩
  rcases eq_or_lt_of_le hrrnn with hr0 | hrrpos
  · have hzeq : z = τ₀ := dist_eq_zero.1 (by rw [← hrrdef]; exact hr0.symm)
    have ht₀h : t₀ = h := by rw [← hxt₀, ← hzeq]; exact hxz
    rw [hzeq, hψt₀, ht₀h]
    nlinarith
  · have hPproj : (g.geodesicFlow (⟨x, u⟩ : TangentBundle I M) t₀).proj = τ₀ :=
      (g.expMap_smul_eq_proj_geodesicFlow hr1 x u t₀ (by rw [hD]; exact mem_univ _)).symm
    obtain ⟨V, hVdef⟩ : ∃ V : E, V = (g.geodesicFlow (⟨x, u⟩ : TangentBundle I M) t₀).snd :=
      ⟨_, rfl⟩
    have hfwd : ∀ s : ℝ, g.expMap (⟨τ₀, s • V⟩ : TangentBundle I M) =
        g.expMap (⟨x, (t₀ + s) • u⟩ : TangentBundle I M) := by
      intro s
      have h1 := proj_geodesicFlow_add_eq_expMap g hr hnorm (⟨x, u⟩ : TangentBundle I M) t₀ s
      have h2 := g.expMap_smul_eq_proj_geodesicFlow hr1 x u (t₀ + s) (by rw [hD]; exact mem_univ _)
      calc g.expMap (⟨τ₀, s • V⟩ : TangentBundle I M)
          = g.expMap (⟨(g.geodesicFlow (⟨x, u⟩ : TangentBundle I M) t₀).proj, s • V⟩ :
              TangentBundle I M) := expMap_mk_congr g hPproj.symm (s • V)
        _ = (g.geodesicFlow (⟨x, u⟩ : TangentBundle I M) (t₀ + s)).proj := by
            subst hVdef; exact h1.symm
        _ = g.expMap (⟨x, (t₀ + s) • u⟩ : TangentBundle I M) := h2.symm
    have hVu : g.inner τ₀ V V = 1 := by
      have h3 := g.inner_geodesicFlow_eq hr1 (⟨x, u⟩ : TangentBundle I M) t₀
        (by rw [hD]; exact mem_univ _)
      rw [← hPproj]
      subst hVdef
      exact h3.trans hu
    have hVT : V ∈ sliceTangent I Z τ₀ := by
      have hd : 0 < l - t₀ := by linarith
      refine mem_sliceTangent_of_expMap_mem g hr hnorm hconv hτ₀Z (d := (l - t₀) / 2)
        (by positivity) ?_
      rw [hfwd, hflowx]
      exact maxSliceLocusOfOrder_subset (hsegZ _ ⟨by linarith, by linarith⟩)
    have hback : g.expMap (⟨τ₀, t₀ • ((-1 : ℝ) • V)⟩ : TangentBundle I M) = x := by
      have hv : (t₀ • ((-1 : ℝ) • V) : E) = (-t₀) • V := by rw [smul_smul, mul_neg_one]
      calc g.expMap (⟨τ₀, t₀ • ((-1 : ℝ) • V)⟩ : TangentBundle I M)
          = g.expMap (⟨τ₀, (-t₀) • V⟩ : TangentBundle I M) :=
            congrArg (fun w : E => g.expMap (⟨τ₀, w⟩ : TangentBundle I M)) hv
        _ = g.expMap (⟨x, (t₀ + -t₀) • u⟩ : TangentBundle I M) := hfwd (-t₀)
        _ = x := by rw [add_neg_cancel]; exact hτ0
    have hnegV : g.inner τ₀ ((-1 : ℝ) • V) ((-1 : ℝ) • V) = 1 := by
      rw [shaveInner_smul_left, shaveInner_smul_right, hVu]; norm_num
    have hminback : dist τ₀ (g.expMap (⟨τ₀, t₀ • ((-1 : ℝ) • V)⟩ : TangentBundle I M)) = t₀ := by
      rw [hback, dist_comm]; exact hxt₀
    obtain ⟨W, hW, -, hWend⟩ := g.exists_unit_segment_expMap hr hnorm τ₀ z
    have hτ₀z : dist τ₀ z = rr := by rw [hrrdef, dist_comm]
    have hWend' : g.expMap (⟨τ₀, rr • W⟩ : TangentBundle I M) = z := by
      rw [← hτ₀z]; exact hWend
    have hminW : dist τ₀ (g.expMap (⟨τ₀, rr • W⟩ : TangentBundle I M)) = rr := by
      rw [hWend']; exact hτ₀z
    have hWT : W ∈ sliceTangent I Z τ₀ :=
      mem_sliceTangent_of_expMap_mem g hr hnorm hconv hτ₀Z hrrpos
        (by rw [hWend']; exact maxSliceLocusOfOrder_subset hzZ)
    have hloc : ∀ᶠ s in 𝓝 (0 : ℝ), dist (g.expMap (⟨τ₀, rr • W⟩ : TangentBundle I M)) τ₀ ≤
        dist (g.expMap (⟨τ₀, rr • W⟩ : TangentBundle I M))
          (g.expMap (⟨τ₀, s • V⟩ : TangentBundle I M)) := by
      filter_upwards [Ioo_mem_nhds (show -t₀ < (0 : ℝ) by linarith)
        (show (0 : ℝ) < l - t₀ by linarith)] with s hs
      have h5 := hmin (t₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [← hfwd s] at h5
      rw [hWend']
      exact h5
    have hperp : g.inner τ₀ W V = 0 :=
      inner_eq_zero_of_isLocalMin_dist g hr hnorm hsec hVu hW hrrpos hminW hloc
    have hinge2 : dist x z ^ 2 ≤ t₀ ^ 2 + rr ^ 2 - 2 * t₀ * rr * g.inner τ₀ ((-1 : ℝ) • V) W := by
      have h4 := dist_sq_le_hinge_finite g hr hnorm hsec τ₀ ht₀pos hrrpos hnegV hW hminback hminW
      rwa [hback, hWend'] at h4
    have hVW : g.inner τ₀ ((-1 : ℝ) • V) W = 0 := by
      rw [shaveInner_smul_left, shaveInner_symm g τ₀ V W, hperp, mul_zero]
    rw [hVW, hxz] at hinge2
    have hpyth : h ^ 2 ≤ t₀ ^ 2 + rr ^ 2 := by linarith
    have hinge1 : dist τ₀ z ^ 2 ≤ t₀ ^ 2 + h ^ 2 - 2 * t₀ * h * c :=
      dist_sq_le_hinge_finite g hr hnorm hsec x ht₀pos hh0 hu he hxt₀ hxz
    rw [hτ₀z] at hinge1
    have ht₀ge : h * c ≤ t₀ := Nonnegative.hinge_foot_mul_le ht₀pos hinge1 hpyth
    have hfoot₀ : g.expMap (⟨τ₀, infDist τ₀ B • V⟩ : TangentBundle I M) ∈ B := by
      rw [hψt₀, hfwd (l - t₀), show t₀ + (l - t₀) = l by ring]
      exact hfoot
    have hVW' : g.inner τ₀ V W = 0 := by rw [shaveInner_symm]; exact hperp
    have hsh : infDist (g.expMap (⟨τ₀, rr • W⟩ : TangentBundle I M)) B ≤ infDist τ₀ B :=
      hshift τ₀ hτ₀Z (by rw [hxt₀]; linarith) V W hVu hW hVW' hVT hWT hfoot₀ rr ⟨hrrnn, by linarith⟩
    rw [hWend', hψt₀] at hsh
    linarith

theorem infDist_relBoundaryOfOrder_step_of_shift [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂) {C : Set M}
    (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C)
    (hshiftZ : ∀ x ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C, ∃ ρ > 0,
      ∀ y ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C, dist x y < ρ → ∀ u w : E,
      g.inner y u u = 1 → g.inner y w w = 1 → g.inner y u w = 0 →
      u ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) y →
      w ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) y →
      g.expMap (⟨y, infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C) • u⟩ : TangentBundle I M) ∈
        relBoundaryOfOrder I (r : ℕ∞ω) C →
      ∀ h ∈ Ico 0 ρ, infDist (g.expMap (⟨y, h • w⟩ : TangentBundle I M))
          (relBoundaryOfOrder I (r : ℕ∞ω) C) ≤ infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C))
    {x : M} (hx : x ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) {u : E} (hu : g.inner x u u = 1)
    (huT : u ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) x)
    (hfoot : g.expMap (⟨x, infDist x (relBoundaryOfOrder I (r : ℕ∞ω) C) • u⟩ : TangentBundle I M) ∈
      relBoundaryOfOrder I (r : ℕ∞ω) C)
    {e : E} (he : g.inner x e e = 1) (heT : e ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) x) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), infDist (g.expMap (⟨x, h • e⟩ : TangentBundle I M))
        (relBoundaryOfOrder I (r : ℕ∞ω) C) ≤
      infDist x (relBoundaryOfOrder I (r : ℕ∞ω) C) - h * g.inner x u e := by
  rcases le_or_gt (g.inner x u e) 0 with hc | hc
  · exact infDist_relBoundaryOfOrder_step_of_inner_nonpos g hr hnorm hsec hshiftZ hx hu huT hfoot he
      heT hc
  · exact infDist_relBoundaryOfOrder_step_of_inner_pos g hr hnorm hsec hCcl hconv hshiftZ hx hu
      hfoot he heT hc

theorem exists_upper_support_infDist_relBoundaryOfOrder_of_shift [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂) {C : Set M}
    (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C)
    (hshiftZ : ∀ x ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C, ∃ ρ > 0,
      ∀ y ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C, dist x y < ρ → ∀ u w : E,
      g.inner y u u = 1 → g.inner y w w = 1 → g.inner y u w = 0 →
      u ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) y →
      w ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) y →
      g.expMap (⟨y, infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C) • u⟩ : TangentBundle I M) ∈
        relBoundaryOfOrder I (r : ℕ∞ω) C →
      ∀ h ∈ Ico 0 ρ, infDist (g.expMap (⟨y, h • w⟩ : TangentBundle I M))
          (relBoundaryOfOrder I (r : ℕ∞ω) C) ≤ infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C))
    (p : TangentBundle I M) {ℓ s : ℝ} (hmaps : ∀ t ∈ Icc 0 ℓ, (g.geodesicFlow p t).proj ∈ C)
    (hs : s ∈ Ioo 0 ℓ) (hsZ : (g.geodesicFlow p s).proj ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) :
    ∃ c : ℝ, ∀ᶠ y in 𝓝 s, infDist (g.geodesicFlow p y).proj (relBoundaryOfOrder I (r : ℕ∞ω) C) ≤
      infDist (g.geodesicFlow p s).proj (relBoundaryOfOrder I (r : ℕ∞ω) C) + c * (y - s) := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  set Z := maxSliceLocusOfOrder I (r : ℕ∞ω) C with hZdef
  set B := relBoundaryOfOrder I (r : ℕ∞ω) C with hBdef
  set σ : ℝ := Real.sqrt (g.inner p.proj p.snd p.snd) with hσ
  have hlip : ∀ a b : ℝ, dist (g.geodesicFlow p a).proj (g.geodesicFlow p b).proj ≤ σ * |b - a| :=
    fun a b => g.dist_proj_geodesicFlow_le hr1 hnorm (fun τ _ => by rw [hD]; exact mem_univ _)
  rcases B.eq_empty_or_nonempty with hB | hB
  · refine ⟨0, Eventually.of_forall fun y => ?_⟩
    rw [hB, infDist_empty, infDist_empty]
    simp
  have hσnn : 0 ≤ σ := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hσnn with hσ0 | hσpos
  · refine ⟨0, Eventually.of_forall fun y => ?_⟩
    have h := hlip s y
    rw [← hσ0, zero_mul] at h
    have heq : (g.geodesicFlow p y).proj = (g.geodesicFlow p s).proj :=
      (dist_le_zero.1 h).symm
    rw [heq]
    simp
  have hBcl : IsClosed B := isClosed_relBoundaryOfOrder g hr hnorm hCcl hconv
  set x : M := (g.geodesicFlow p s).proj with hxdef
  obtain ⟨u, hu, hfoot⟩ := exists_unit_foot_of_isClosed g hr hnorm hBcl hB x
  have hxC : x ∈ C := maxSliceLocusOfOrder_subset hsZ
  have hlx : 0 < infDist x B := (hBcl.notMem_iff_infDist_pos hB).1 fun hxB => hxB.2 hsZ
  obtain ⟨-, hsegZ, -⟩ := foot_segment_relBoundaryOfOrder g hr hnorm hconv hxC hu hfoot
  have huT : u ∈ sliceTangent I Z x :=
    snd_mem_sliceTangent_of_eventually g hr1 (⟨x, u⟩ : TangentBundle I M)
      (fun τ => by rw [hD]; exact mem_univ _)
      (by filter_upwards [Ioo_mem_nhdsGT hlx] with τ hτ using hsegZ τ ⟨hτ.1.le, hτ.2⟩)
  obtain ⟨v, hvdef⟩ : ∃ v : E, v = (g.geodesicFlow p s).snd := ⟨_, rfl⟩
  have hvT : v ∈ sliceTangent I Z x := by
    rw [hvdef]
    exact snd_mem_sliceTangent_of_mem_maxSliceLocusOfOrder g hr hnorm hconv p hmaps hs hsZ
  have hvv : g.inner (g.geodesicFlow p s).proj v v = σ ^ 2 := by
    subst hvdef
    rw [g.inner_geodesicFlow_eq hr1 p s (by rw [hD]; exact mem_univ _), hσ,
      Real.sq_sqrt (DifferentialGeometry.Geometry.Metric.finite_inner_self_nonneg g _ _)]
  have hσne : σ ≠ 0 := ne_of_gt hσpos
  obtain ⟨e, hedef⟩ : ∃ e : E, e = σ⁻¹ • v := ⟨_, rfl⟩
  have he : g.inner (g.geodesicFlow p s).proj e e = 1 := by
    rw [hedef, shaveInner_smul_left, shaveInner_smul_right, hvv]
    field_simp
  have heT : e ∈ sliceTangent I Z x := by
    rw [hedef]; exact (sliceTangent I Z x).smul_mem σ⁻¹ hvT
  obtain ⟨e', he'def⟩ : ∃ e' : E, e' = (-1 : ℝ) • e := ⟨_, rfl⟩
  have he' : g.inner (g.geodesicFlow p s).proj e' e' = 1 := by
    rw [he'def, shaveInner_smul_left, shaveInner_smul_right, he]
    norm_num
  have he'T : e' ∈ sliceTangent I Z x := by
    rw [he'def]; exact (sliceTangent I Z x).smul_mem (-1 : ℝ) heT
  have hue' : g.inner (g.geodesicFlow p s).proj u e' = -g.inner (g.geodesicFlow p s).proj u e := by
    rw [he'def, shaveInner_smul_right]
    ring
  have hflow : ∀ y : ℝ, (g.geodesicFlow p y).proj =
      g.expMap (⟨(g.geodesicFlow p s).proj, (y - s) • v⟩ : TangentBundle I M) := by
    intro y
    have h1 := proj_geodesicFlow_add_eq_expMap g hr hnorm p s (y - s)
    rw [add_sub_cancel] at h1
    subst hvdef
    exact h1
  have hfwd : ∀ y : ℝ, (g.geodesicFlow p y).proj =
      g.expMap (⟨(g.geodesicFlow p s).proj, (σ * (y - s)) • e⟩ : TangentBundle I M) := by
    intro y
    have hv' : ((σ * (y - s)) • (σ⁻¹ • v) : E) = (y - s) • v := by
      rw [smul_smul]
      congr 1
      field_simp
    rw [hflow y, hedef]
    exact (congrArg (fun w : E => g.expMap (⟨(g.geodesicFlow p s).proj, w⟩ : TangentBundle I M))
      hv').symm
  have hbwd : ∀ y : ℝ, (g.geodesicFlow p y).proj =
      g.expMap (⟨(g.geodesicFlow p s).proj, (σ * (s - y)) • e'⟩ : TangentBundle I M) := by
    intro y
    have hv' : ((σ * (s - y)) • ((-1 : ℝ) • (σ⁻¹ • v)) : E) = (y - s) • v := by
      rw [smul_smul, smul_smul]
      congr 1
      field_simp
      ring
    rw [hflow y, he'def, hedef]
    exact (congrArg (fun w : E => g.expMap (⟨(g.geodesicFlow p s).proj, w⟩ : TangentBundle I M))
      hv').symm
  have hstep1 := infDist_relBoundaryOfOrder_step_of_shift g hr hnorm hsec hCcl hconv hshiftZ hsZ hu
    huT hfoot he heT
  have hstep2 := infDist_relBoundaryOfOrder_step_of_shift g hr hnorm hsec hCcl hconv hshiftZ hsZ hu
    huT hfoot he' he'T
  obtain ⟨δ₁, hδ₁, hP₁⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hstep1)
  obtain ⟨δ₂, hδ₂, hP₂⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hstep2)
  set c : ℝ := g.inner (g.geodesicFlow p s).proj u e with hcdef
  refine ⟨-(σ * c), ?_⟩
  have hε : 0 < min δ₁ δ₂ / σ := div_pos (lt_min hδ₁ hδ₂) hσpos
  filter_upwards [Ioo_mem_nhds (show s - min δ₁ δ₂ / σ < s by linarith)
    (show s < s + min δ₁ δ₂ / σ by linarith)] with y hy
  have hσδ : ∀ a : ℝ, 0 < a → a < min δ₁ δ₂ / σ → σ * a < min δ₁ δ₂ := by
    intro a ha hlt
    have h := mul_lt_mul_of_pos_left hlt hσpos
    rwa [mul_div_cancel₀ _ hσne] at h
  rcases lt_trichotomy y s with hlt | hyeq | hgt
  · have hh0 : 0 < σ * (s - y) := mul_pos hσpos (by linarith)
    have hlt2 := hσδ (s - y) (by linarith) (by linarith [hy.1])
    have hres : infDist (g.expMap (⟨(g.geodesicFlow p s).proj, (σ * (s - y)) • e'⟩ :
        TangentBundle I M)) B ≤ infDist (g.geodesicFlow p s).proj B -
          σ * (s - y) * g.inner (g.geodesicFlow p s).proj u e' :=
      hP₂ (by rw [Real.dist_eq, sub_zero, abs_of_pos hh0]; exact lt_of_lt_of_le hlt2 (min_le_right _ _))
        hh0
    rw [← hbwd y, hue'] at hres
    refine hres.trans (le_of_eq ?_)
    ring
  · rw [hyeq, sub_self, mul_zero, add_zero]
  · have hh0 : 0 < σ * (y - s) := mul_pos hσpos (by linarith)
    have hlt2 := hσδ (y - s) (by linarith) (by linarith [hy.2])
    have hres : infDist (g.expMap (⟨(g.geodesicFlow p s).proj, (σ * (y - s)) • e⟩ :
        TangentBundle I M)) B ≤ infDist (g.geodesicFlow p s).proj B - σ * (y - s) * c :=
      hP₁ (by rw [Real.dist_eq, sub_zero, abs_of_pos hh0]; exact lt_of_lt_of_le hlt2 (min_le_left _ _))
        hh0
    rw [← hfwd y] at hres
    refine hres.trans (le_of_eq ?_)
    ring

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

end
end

section
set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem exists_mem_relBoundaryOfOrder_of_shift_rectangle
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C) {y : M}
    (hy : y ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) {u : E} (hu : g.inner y u u = 1)
    (hfoot : g.expMap (⟨y, infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C) • u⟩ : TangentBundle I M) ∈
      relBoundaryOfOrder I (r : ℕ∞ω) C)
    {ξ : ℝ → E} {h : ℝ} (hh : 0 ≤ h) (hhl : h < infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C))
    (hξu : ∀ t ∈ Icc 0 (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C)),
      g.inner (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) t).proj (ξ t) (ξ t) = 1)
    (hξT : ∀ t ∈ Ico 0 (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C)),
      ξ t ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C)
        (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) t).proj)
    (hlip : ∀ s ∈ Icc 0 h, ∀ t₁ ∈ Icc 0 (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C)),
      ∀ t₂ ∈ Icc 0 (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C)),
        dist (g.expMap (⟨(g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) t₁).proj, s • ξ t₁⟩ :
            TangentBundle I M))
          (g.expMap (⟨(g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) t₂).proj, s • ξ t₂⟩ :
            TangentBundle I M)) ≤ |t₁ - t₂|)
    (hend : g.expMap (⟨(g.geodesicFlow (⟨y, u⟩ : TangentBundle I M)
        (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C))).proj,
      h • ξ (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C))⟩ : TangentBundle I M) ∉
        maxSliceLocusOfOrder I (r : ℕ∞ω) C) :
    ∃ t ∈ Icc 0 (infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C)),
      g.expMap (⟨(g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) t).proj, h • ξ t⟩ : TangentBundle I M) ∈
        relBoundaryOfOrder I (r : ℕ∞ω) C := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  set Z := maxSliceLocusOfOrder I (r : ℕ∞ω) C with hZdef
  set B := relBoundaryOfOrder I (r : ℕ∞ω) C with hBdef
  set l := infDist y B with hldef
  set γ : ℝ → M := fun t => (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) t).proj with hγdef
  set α : ℝ → ℝ → M := fun s t => g.expMap (⟨γ t, s • ξ t⟩ : TangentBundle I M) with hαdef
  change ∃ t ∈ Icc 0 l, α h t ∈ B
  have hend' : α h l ∉ Z := hend
  have hlip' : ∀ s ∈ Icc 0 h, ∀ t₁ ∈ Icc 0 l, ∀ t₂ ∈ Icc 0 l, dist (α s t₁) (α s t₂) ≤ |t₁ - t₂| :=
    hlip
  have hBcl : IsClosed B := isClosed_relBoundaryOfOrder g hr hnorm hCcl hconv
  have hBne : B.Nonempty := ⟨_, hfoot⟩
  have hl : 0 < l := (hBcl.notMem_iff_infDist_pos hBne).1 fun hB => hB.2 hy
  have hyC : y ∈ C := maxSliceLocusOfOrder_subset hy
  obtain ⟨hsegC, hsegZ, hsegd⟩ := foot_segment_relBoundaryOfOrder g hr hnorm hconv hyC hu hfoot
  have hclZ : closure Z ⊆ C := closure_minimal maxSliceLocusOfOrder_subset hCcl
  have hmemZ : ∀ x : M, x ∈ C → x ∉ B → x ∈ Z := fun x hxC hxB => by
    by_contra hxZ
    exact hxB ⟨hxC, hxZ⟩
  have hPS : ∀ s t : ℝ, α s t = (g.geodesicFlow (⟨γ t, ξ t⟩ : TangentBundle I M) s).proj :=
    fun s t => g.expMap_smul_eq_proj_geodesicFlow hr1 (γ t) (ξ t) s (by rw [hD]; exact mem_univ _)
  have hα0 : ∀ t : ℝ, α 0 t = γ t := fun t => by
    rw [hPS, g.geodesicFlow_zero hr1]
  have hspeed : ∀ t ∈ Icc 0 l, ∀ s : ℝ, 0 ≤ s → dist (γ t) (α s t) ≤ s := by
    intro t ht s hs
    have h1 := g.dist_proj_geodesicFlow_le hr1 hnorm (p := (⟨γ t, ξ t⟩ : TangentBundle I M))
      (s := 0) (t := s) (fun τ _ => by rw [hD]; exact mem_univ _)
    rw [g.geodesicFlow_zero hr1] at h1
    change dist (γ t) _ ≤ Real.sqrt (g.inner (γ t) (ξ t) (ξ t)) * |s - 0| at h1
    rw [hξu t ht, Real.sqrt_one, one_mul, sub_zero, abs_of_nonneg hs] at h1
    rw [hPS]
    exact h1
  have hcolc : ∀ t : ℝ, Continuous (fun s => α s t) := by
    intro t
    set σ : ℝ := Real.sqrt (g.inner (γ t) (ξ t) (ξ t)) with hσ
    have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
    have heq : (fun s => α s t) = fun s => (g.geodesicFlow (⟨γ t, ξ t⟩ : TangentBundle I M) s).proj :=
      funext fun s => hPS s t
    rw [heq]
    refine LipschitzWith.continuous (K := ⟨σ, hσ0⟩) (LipschitzWith.of_dist_le_mul fun a b => ?_)
    rw [Real.dist_eq, abs_sub_comm]
    exact g.dist_proj_geodesicFlow_le hr1 hnorm (fun τ _ => by rw [hD]; exact mem_univ _)
  set A : Set ℝ := {t | t ∈ Icc 0 l ∧ ∃ s ∈ Icc 0 h, α s t ∈ B} with hAdef
  have hγl : γ l ∈ B := by
    have h1 : g.expMap (⟨y, l • u⟩ : TangentBundle I M) = γ l :=
      g.expMap_smul_eq_proj_geodesicFlow hr1 y u l (by rw [hD]; exact mem_univ _)
    rw [← h1]
    exact hfoot
  have hlA : l ∈ A := ⟨⟨hl.le, le_rfl⟩, 0, ⟨le_rfl, hh⟩, by rw [hα0]; exact hγl⟩
  have hAne : A.Nonempty := ⟨l, hlA⟩
  have hAbdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  have hAlow : ∀ t ∈ A, l - h ≤ t := by
    rintro t ⟨htI, s, hsI, hsB⟩
    have h1 : infDist (γ t) B ≤ s := (infDist_le_dist_of_mem hsB).trans (hspeed t htI s hsI.1)
    rw [hsegd t htI] at h1
    linarith [hsI.2]
  set t₀ : ℝ := sInf A with ht₀def
  have ht₀ge : l - h ≤ t₀ := le_csInf hAne hAlow
  have ht₀pos : 0 < t₀ := by linarith
  have ht₀l : t₀ ≤ l := csInf_le hAbdd hlA
  have ht₀I : t₀ ∈ Icc 0 l := ⟨ht₀pos.le, ht₀l⟩
  have hbefore : ∀ t : ℝ, 0 ≤ t → t < t₀ → ∀ s ∈ Icc 0 h, α s t ∈ Z := by
    intro t ht0 htt s hs
    have htl : t < l := lt_of_lt_of_le htt ht₀l
    have hnotA : ∀ s' ∈ Icc 0 h, α s' t ∉ B := fun s' hs' hB =>
      absurd (csInf_le hAbdd ⟨⟨ht0, htl.le⟩, s', hs', hB⟩) (not_le.2 htt)
    have hcol := proj_geodesicFlow_mem_maxSliceLocusOfOrder_of_forall_notMem g hr hnorm hCcl hconv
      (⟨γ t, ξ t⟩ : TangentBundle I M) (hsegZ t ⟨ht0, htl⟩) (hξT t ⟨ht0, htl⟩) (T := h)
      (fun s' hs' => by rw [← hPS]; exact hnotA s' hs')
    rw [hPS]
    exact hcol s hs
  obtain ⟨s₁, hs₁I, hs₁B⟩ : ∃ s ∈ Icc 0 h, α s t₀ ∈ B := by
    have hφc : Continuous fun s => infDist (α s t₀) B := (continuous_infDist_pt B).comp (hcolc t₀)
    obtain ⟨s₁, hs₁mem, hs₁min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hh)
      hφc.continuousOn
    refine ⟨s₁, hs₁mem, ?_⟩
    rw [hBcl.mem_iff_infDist_zero hBne]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) infDist_nonneg
    obtain ⟨t, htA, htlt⟩ := exists_lt_of_csInf_lt hAne (show t₀ < t₀ + ε by linarith)
    obtain ⟨htI, s, hsI, hsB⟩ := htA
    have ht₀t : t₀ ≤ t := csInf_le hAbdd ⟨htI, s, hsI, hsB⟩
    have hd := hlip' s hsI t₀ ht₀I t htI
    have h1 : infDist (α s t₀) B ≤ dist (α s t₀) (α s t) := infDist_le_dist_of_mem hsB
    have h2 : |t₀ - t| ≤ ε := by rw [abs_of_nonpos (by linarith)]; linarith
    have h3 : infDist (α s₁ t₀) B ≤ infDist (α s t₀) B := hs₁min hsI
    linarith
  have hcolC : ∀ s ∈ Icc 0 h, α s t₀ ∈ C := by
    intro s hs
    refine hclZ (Metric.mem_closure_iff.2 fun ε hε => ?_)
    set t : ℝ := max (t₀ / 2) (t₀ - ε / 2) with htdef
    have ht0 : 0 ≤ t := le_trans (by linarith) (le_max_left _ _)
    have htt : t < t₀ := max_lt (by linarith) (by linarith)
    refine ⟨α s t, hbefore t ht0 htt s hs, ?_⟩
    have hd := hlip' s hs t₀ ht₀I t ⟨ht0, htt.le.trans ht₀l⟩
    have hge : t₀ - ε / 2 ≤ t := le_max_right _ _
    rw [abs_of_nonneg (by linarith)] at hd
    linarith
  rcases eq_or_lt_of_le ht₀l with ht₀eq | ht₀lt
  · refine ⟨l, ⟨hl.le, le_rfl⟩, ⟨?_, hend'⟩⟩
    have h1 := hcolC h ⟨hh, le_rfl⟩
    rwa [ht₀eq] at h1
  · refine ⟨t₀, ht₀I, ?_⟩
    have hγt₀ : γ t₀ ∈ Z := hsegZ t₀ ⟨ht₀pos.le, ht₀lt⟩
    rcases eq_or_lt_of_le hs₁I.2 with hs₁h | hs₁h
    · rw [← hs₁h]; exact hs₁B
    · exfalso
      rcases eq_or_lt_of_le hs₁I.1 with hs₁0 | hs₁0
      · rw [← hs₁0, hα0] at hs₁B
        exact hs₁B.2 hγt₀
      · have hmaps : ∀ s ∈ Icc 0 h,
            (g.geodesicFlow (⟨γ t₀, ξ t₀⟩ : TangentBundle I M) s).proj ∈ C := fun s hs => by
          rw [← hPS]; exact hcolC s hs
        have hstart : (g.geodesicFlow (⟨γ t₀, ξ t₀⟩ : TangentBundle I M) 0).proj ∈ Z := by
          rw [g.geodesicFlow_zero hr1]; exact hγt₀
        have hprop := hconv.proj_geodesicFlow_mem_maxSliceLocusOfOrder hr hnorm _ hmaps
          ⟨le_rfl, hh⟩ hstart s₁ ⟨hs₁0, hs₁h⟩
        rw [← hPS] at hprop
        exact hs₁B.2 hprop

theorem exists_relative_orthogonal_shift_of_transverseShift [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C)
    (hshift : ∀ (x : M) (L : ℝ), ∃ ρ > 0, ∀ p : TangentBundle I M, dist x p.proj < ρ →
      g.inner p.proj p.snd p.snd = 1 → ∀ w : E, g.inner p.proj w w = 1 → g.inner p.proj w p.snd = 0 →
        ∃ ξ : ℝ → E, ξ 0 = w ∧
          (∀ t ∈ Icc 0 L, g.inner (g.geodesicFlow p t).proj (ξ t) (ξ t) = 1 ∧
            g.inner (g.geodesicFlow p t).proj (ξ t) (g.geodesicFlow p t).snd = 0) ∧
          (∀ T ∈ Icc 0 L,
            (∀ t ∈ Icc 0 T, (g.geodesicFlow p t).proj ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) →
            w ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) p.proj →
            ∀ t ∈ Icc 0 T,
              ξ t ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) (g.geodesicFlow p t).proj) ∧
          ∀ h ∈ Ico 0 ρ, ∀ t₁ ∈ Icc 0 L, ∀ t₂ ∈ Icc 0 L,
            dist (g.expMap (⟨(g.geodesicFlow p t₁).proj, h • ξ t₁⟩ : TangentBundle I M))
              (g.expMap (⟨(g.geodesicFlow p t₂).proj, h • ξ t₂⟩ : TangentBundle I M)) ≤ |t₁ - t₂|)
    {x : M} (hx : x ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) :
    ∃ ρ > 0, ∀ y ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C, dist x y < ρ → ∀ u w : E,
      g.inner y u u = 1 → g.inner y w w = 1 → g.inner y u w = 0 →
      u ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) y →
      w ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) y →
      g.expMap (⟨y, infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C) • u⟩ : TangentBundle I M) ∈
        relBoundaryOfOrder I (r : ℕ∞ω) C →
      ∀ h ∈ Ico 0 ρ, infDist (g.expMap (⟨y, h • w⟩ : TangentBundle I M))
          (relBoundaryOfOrder I (r : ℕ∞ω) C) ≤ infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C) := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  set Z := maxSliceLocusOfOrder I (r : ℕ∞ω) C with hZdef
  set B := relBoundaryOfOrder I (r : ℕ∞ω) C with hBdef
  have hBcl : IsClosed B := isClosed_relBoundaryOfOrder g hr hnorm hCcl hconv
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · refine ⟨1, one_pos, fun y _ _ u w _ _ _ _ _ hend => ?_⟩
    rw [hBe] at hend
    exact absurd hend (notMem_empty _)
  have hxD : 0 < infDist x B := (hBcl.notMem_iff_infDist_pos hBne).1 fun hB => hB.2 hx
  set L : ℝ := infDist x B + 1 with hLdef
  have : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  obtain ⟨ρ₂, hρ₂, hsh⟩ := hshift x L
  obtain ⟨ρ₃, hρ₃, hRFP⟩ := expMap_notMem_maxSliceLocusOfOrder_of_foot g hr hnorm hsec hCcl hconv
    (isCompact_closedBall x (L + 1))
  refine ⟨min (min (infDist x B / 2) ρ₂) (min ρ₃ 1), by positivity, ?_⟩
  intro y hy hxy u w hu hw huw huT hwT hend h hh
  have hm1 : min (min (infDist x B / 2) ρ₂) (min ρ₃ 1) ≤ infDist x B / 2 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : min (min (infDist x B / 2) ρ₂) (min ρ₃ 1) ≤ ρ₂ :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : min (min (infDist x B / 2) ρ₂) (min ρ₃ 1) ≤ ρ₃ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hm4 : min (min (infDist x B / 2) ρ₂) (min ρ₃ 1) ≤ 1 :=
    (min_le_right _ _).trans (min_le_right _ _)
  set l : ℝ := infDist y B with hldef
  have hl : 0 < l := (hBcl.notMem_iff_infDist_pos hBne).1 fun hB => hB.2 hy
  have hlL : l < L := by
    have h1 : infDist y B ≤ infDist x B + dist y x := infDist_le_infDist_add_dist
    rw [dist_comm] at h1
    have h2 : dist x y < 1 := lt_of_lt_of_le hxy hm4
    rw [hldef, hLdef]
    linarith
  have hhl : h < l := by
    have h1 : infDist x B ≤ infDist y B + dist x y := infDist_le_infDist_add_dist
    have h2 : dist x y < infDist x B / 2 := lt_of_lt_of_le hxy hm1
    have h3 : h < infDist x B / 2 := lt_of_lt_of_le hh.2 hm1
    rw [hldef]
    linarith
  have hwu : g.inner y w u = 0 := by rw [g.symm y w u]; exact huw
  obtain ⟨ξ, hξ0, hξ, hξpre, hlip⟩ := hsh (⟨y, u⟩ : TangentBundle I M) (lt_of_lt_of_le hxy hm2) hu w
    hw hwu
  have hyC : y ∈ C := maxSliceLocusOfOrder_subset hy
  obtain ⟨-, hsegZ, -⟩ := foot_segment_relBoundaryOfOrder g hr hnorm hconv hyC hu hend
  have hξT : ∀ t ∈ Ico 0 l, ξ t ∈ sliceTangent I Z (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) t).proj :=
    fun t ht => hξpre t ⟨ht.1, ht.2.le.trans hlL.le⟩
      (fun τ hτ => hsegZ τ ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩) hwT t ⟨ht.1, le_rfl⟩
  have hhρ₂ : h < ρ₂ := lt_of_lt_of_le hh.2 hm2
  have hlipl : ∀ s ∈ Icc 0 h, ∀ t₁ ∈ Icc 0 l, ∀ t₂ ∈ Icc 0 l,
      dist (g.expMap (⟨(g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) t₁).proj, s • ξ t₁⟩ :
          TangentBundle I M))
        (g.expMap (⟨(g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) t₂).proj, s • ξ t₂⟩ :
          TangentBundle I M)) ≤ |t₁ - t₂| := fun s hs t₁ ht₁ t₂ ht₂ =>
    hlip s ⟨hs.1, lt_of_le_of_lt hs.2 hhρ₂⟩ t₁ ⟨ht₁.1, ht₁.2.trans hlL.le⟩ t₂
      ⟨ht₂.1, ht₂.2.trans hlL.le⟩
  have hfootflow : (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) l).proj ∈ B := by
    rw [← g.expMap_smul_eq_proj_geodesicFlow hr1 y u l (by rw [hD]; exact mem_univ _)]
    exact hend
  have hξl := hξ l ⟨hl.le, hlL.le⟩
  have hdyP : dist y (g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) l).proj ≤ l := by
    have h1 := g.dist_proj_geodesicFlow_le hr1 hnorm (p := (⟨y, u⟩ : TangentBundle I M)) (s := 0)
      (t := l) (fun τ _ => by rw [hD]; exact mem_univ _)
    rw [g.geodesicFlow_zero hr1] at h1
    change dist y _ ≤ Real.sqrt (g.inner y u u) * |l - 0| at h1
    rw [hu, Real.sqrt_one, one_mul, sub_zero, abs_of_pos hl] at h1
    exact h1
  set P := g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) l with hPdef
  have hPK : P.proj ∈ closedBall x (L + 1) := by
    rw [mem_closedBall]
    have h2 := dist_triangle P.proj y x
    have h3 : dist x y < 1 := lt_of_lt_of_le hxy hm4
    rw [dist_comm P.proj y, dist_comm y x] at h2
    linarith
  have hperp : 0 ≤ g.inner P.proj (h • ξ l) P.snd := by
    have h2 : g.inner P.proj (h • ξ l) = h • g.inner P.proj (ξ l) := (g.inner P.proj).map_smul h (ξ l)
    have h3 : g.inner P.proj (h • ξ l) P.snd = h * g.inner P.proj (ξ l) P.snd := by
      rw [h2]; rfl
    rw [h3, hξl.2, mul_zero]
  have hlen : g.inner P.proj (h • ξ l) (h • ξ l) < ρ₃ ^ 2 := by
    have h2 : g.inner P.proj (h • ξ l) (h • ξ l) = h ^ 2 * g.inner P.proj (ξ l) (ξ l) :=
      DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.finite_inner_smul_self g _ h (ξ l)
    rw [h2, hξl.1, mul_one]
    have h1 : h < ρ₃ := lt_of_lt_of_le hh.2 hm3
    nlinarith [hh.1]
  have hcorner := hRFP y hyC u hu hl hfootflow hPK (h • ξ l) hperp hlen
  obtain ⟨t, htI, htB⟩ := exists_mem_relBoundaryOfOrder_of_shift_rectangle g hr hnorm hCcl hconv hy
    hu hend hh.1 hhl (fun t ht => (hξ t ⟨ht.1, ht.2.trans hlL.le⟩).1) hξT hlipl hcorner
  have hc0 : g.expMap (⟨(g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) 0).proj, h • ξ 0⟩ :
      TangentBundle I M) = g.expMap (⟨y, h • w⟩ : TangentBundle I M) := by
    rw [hξ0]
    exact expMap_mk_congr g (by rw [g.geodesicFlow_zero hr1]) (h • w)
  calc infDist (g.expMap (⟨y, h • w⟩ : TangentBundle I M)) B
      = infDist (g.expMap (⟨(g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) 0).proj, h • ξ 0⟩ :
          TangentBundle I M)) B := by rw [hc0]
    _ ≤ dist (g.expMap (⟨(g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) 0).proj, h • ξ 0⟩ :
          TangentBundle I M))
        (g.expMap (⟨(g.geodesicFlow (⟨y, u⟩ : TangentBundle I M) t).proj, h • ξ t⟩ :
          TangentBundle I M)) := infDist_le_dist_of_mem htB
    _ ≤ |0 - t| := hlipl h ⟨hh.1, le_rfl⟩ 0 ⟨le_rfl, hl.le⟩ t htI
    _ = t := by rw [zero_sub, abs_neg, abs_of_nonneg htI.1]
    _ ≤ l := htI.2

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

end
end

section
set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem relShift_hypothesis_of_sectional_nonneg
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {C : Set M} (hconv : IsTotallyConvexFinite g C) :
    ∀ (x : M) (L : ℝ), ∃ ρ > 0, ∀ p : TangentBundle I M, dist x p.proj < ρ →
      g.inner p.proj p.snd p.snd = 1 → ∀ w : E, g.inner p.proj w w = 1 → g.inner p.proj w p.snd = 0 →
        ∃ ξ : ℝ → E, ξ 0 = w ∧
          (∀ t ∈ Icc 0 L, g.inner (g.geodesicFlow p t).proj (ξ t) (ξ t) = 1 ∧
            g.inner (g.geodesicFlow p t).proj (ξ t) (g.geodesicFlow p t).snd = 0) ∧
          (∀ T ∈ Icc 0 L,
            (∀ t ∈ Icc 0 T, (g.geodesicFlow p t).proj ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) →
            w ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) p.proj →
            ∀ t ∈ Icc 0 T,
              ξ t ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) (g.geodesicFlow p t).proj) ∧
          ∀ h ∈ Ico 0 ρ, ∀ t₁ ∈ Icc 0 L, ∀ t₂ ∈ Icc 0 L,
            dist (g.expMap (⟨(g.geodesicFlow p t₁).proj, h • ξ t₁⟩ : TangentBundle I M))
              (g.expMap (⟨(g.geodesicFlow p t₂).proj, h • ξ t₂⟩ : TangentBundle I M)) ≤
                |t₁ - t₂| := by
  have hr2 : 2 ≤ r := le_trans (by norm_num) hr
  have hZ := isEmbeddedSliceOfOrder_maxSliceLocusOfOrder g hr2 hnorm hconv
  have htg := isTotallyGeodesicFinite_maxSliceLocusOfOrder g hr2 hnorm hconv
  intro x L
  obtain ⟨ρ, hρ, hb⟩ := exists_transverse_shift_lipschitz_prefix g hr hnorm hsec x L
  refine ⟨ρ, hρ, fun p hxp hp w hw hwp => ?_⟩
  obtain ⟨ξ, hξ0, -, -, hξu, hξL, hξZ⟩ := hb p hxp hp w hw hwp
  exact ⟨ξ, hξ0, fun t _ => hξu t, fun T hT hγ hwZ => hξZ r hr _ _ hZ htg T hT hγ hwZ, hξL⟩

theorem exists_relative_orthogonal_shift_of_sectional_nonneg [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C) :
    ∀ x ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C, ∃ ρ > 0,
      ∀ y ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C, dist x y < ρ → ∀ u w : E,
      g.inner y u u = 1 → g.inner y w w = 1 → g.inner y u w = 0 →
      u ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) y →
      w ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) y →
      g.expMap (⟨y, infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C) • u⟩ : TangentBundle I M) ∈
        relBoundaryOfOrder I (r : ℕ∞ω) C →
      ∀ h ∈ Ico 0 ρ, infDist (g.expMap (⟨y, h • w⟩ : TangentBundle I M))
          (relBoundaryOfOrder I (r : ℕ∞ω) C) ≤ infDist y (relBoundaryOfOrder I (r : ℕ∞ω) C) :=
  fun _ hx => exists_relative_orthogonal_shift_of_transverseShift g (le_trans (by norm_num) hr) hnorm
    hsec hCcl hconv (relShift_hypothesis_of_sectional_nonneg g hr hnorm hsec hconv) hx

theorem infDist_relBoundaryOfOrder_step_of_sectional_nonneg [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C) {x : M}
    (hx : x ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) {u : E} (hu : g.inner x u u = 1)
    (huT : u ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) x)
    (hfoot : g.expMap (⟨x, infDist x (relBoundaryOfOrder I (r : ℕ∞ω) C) • u⟩ : TangentBundle I M) ∈
      relBoundaryOfOrder I (r : ℕ∞ω) C)
    {e : E} (he : g.inner x e e = 1) (heT : e ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) x) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), infDist (g.expMap (⟨x, h • e⟩ : TangentBundle I M))
        (relBoundaryOfOrder I (r : ℕ∞ω) C) ≤
      infDist x (relBoundaryOfOrder I (r : ℕ∞ω) C) - h * g.inner x u e :=
  infDist_relBoundaryOfOrder_step_of_shift g (le_trans (by norm_num) hr) hnorm hsec hCcl hconv
    (exists_relative_orthogonal_shift_of_sectional_nonneg g hr hnorm hsec hCcl hconv) hx hu huT hfoot
    he heT

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

end
end

section
set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem concaveOn_infDist_relBoundaryOfOrder_of_transverseShift [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C)
    (hshift : ∀ (x : M) (L : ℝ), ∃ ρ > 0, ∀ p : TangentBundle I M, dist x p.proj < ρ →
      g.inner p.proj p.snd p.snd = 1 → ∀ w : E, g.inner p.proj w w = 1 → g.inner p.proj w p.snd = 0 →
        ∃ ξ : ℝ → E, ξ 0 = w ∧
          (∀ t ∈ Icc 0 L, g.inner (g.geodesicFlow p t).proj (ξ t) (ξ t) = 1 ∧
            g.inner (g.geodesicFlow p t).proj (ξ t) (g.geodesicFlow p t).snd = 0) ∧
          (∀ T ∈ Icc 0 L,
            (∀ t ∈ Icc 0 T, (g.geodesicFlow p t).proj ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) →
            w ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) p.proj →
            ∀ t ∈ Icc 0 T,
              ξ t ∈ sliceTangent I (maxSliceLocusOfOrder I (r : ℕ∞ω) C) (g.geodesicFlow p t).proj) ∧
          ∀ h ∈ Ico 0 ρ, ∀ t₁ ∈ Icc 0 L, ∀ t₂ ∈ Icc 0 L,
            dist (g.expMap (⟨(g.geodesicFlow p t₁).proj, h • ξ t₁⟩ : TangentBundle I M))
              (g.expMap (⟨(g.geodesicFlow p t₂).proj, h • ξ t₂⟩ : TangentBundle I M)) ≤ |t₁ - t₂|)
    (p : TangentBundle I M) (ℓ : ℝ) (hmaps : ∀ t ∈ Icc 0 ℓ, (g.geodesicFlow p t).proj ∈ C) :
    ConcaveOn ℝ (Icc 0 ℓ)
      (fun t => infDist (g.geodesicFlow p t).proj (relBoundaryOfOrder I (r : ℕ∞ω) C)) := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hD : g.geodesicFlowDomain = univ := g.geodesicFlowDomain_eq_univ hr hnorm
  set σ : ℝ := Real.sqrt (g.inner p.proj p.snd p.snd) with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hγc : Continuous (fun t : ℝ => (g.geodesicFlow p t).proj) := by
    refine LipschitzWith.continuous (K := ⟨σ, hσ0⟩) (LipschitzWith.of_dist_le_mul fun a b => ?_)
    rw [Real.dist_eq, abs_sub_comm]
    exact g.dist_proj_geodesicFlow_le hr1 hnorm (fun τ _ => by rw [hD]; exact mem_univ _)
  have hshiftZ := fun x (hx : x ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C) =>
    exists_relative_orthogonal_shift_of_transverseShift g hr hnorm hsec hCcl hconv hshift hx
  refine DifferentialGeometry.Geometry.Comparison.Nonnegative.concaveOn_of_linear_upper_support (convex_Icc 0 ℓ)
    ((continuous_infDist_pt _).comp hγc).continuousOn ?_
  intro s hs
  rw [interior_Icc] at hs
  by_cases hsZ : (g.geodesicFlow p s).proj ∈ maxSliceLocusOfOrder I (r : ℕ∞ω) C
  · exact exists_upper_support_infDist_relBoundaryOfOrder_of_shift g hr hnorm hsec hCcl hconv hshiftZ
      p hmaps hs hsZ
  · have hall : ∀ t ∈ Ioo 0 ℓ, (g.geodesicFlow p t).proj ∈ relBoundaryOfOrder I (r : ℕ∞ω) C := by
      intro t ht
      refine ⟨hmaps t (Ioo_subset_Icc_self ht), fun htZ => hsZ ?_⟩
      exact hconv.proj_geodesicFlow_mem_maxSliceLocusOfOrder hr hnorm p hmaps
        (Ioo_subset_Icc_self ht) htZ s hs
    refine ⟨0, ?_⟩
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    rw [infDist_zero_of_mem (hall y hy), infDist_zero_of_mem (hall s hs)]
    simp

theorem concaveOn_infDist_relBoundaryOfOrder_geodesicFlow [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C) (p : TangentBundle I M) (ℓ : ℝ)
    (hmaps : ∀ t ∈ Icc 0 ℓ, (g.geodesicFlow p t).proj ∈ C) :
    ConcaveOn ℝ (Icc 0 ℓ)
      (fun t => infDist (g.geodesicFlow p t).proj (relBoundaryOfOrder I (r : ℕ∞ω) C)) :=
  concaveOn_infDist_relBoundaryOfOrder_of_transverseShift g (le_trans (by norm_num) hr) hnorm hsec hCcl
    hconv (relShift_hypothesis_of_sectional_nonneg g hr hnorm hsec hconv) p ℓ hmaps

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

end
end

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem min_le_infDist_relBoundaryOfOrder_geodesicFlow [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C) (p : TangentBundle I M)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hmaps : ∀ t ∈ Icc 0 ℓ, (g.geodesicFlow p t).proj ∈ C) {t : ℝ}
    (ht : t ∈ Icc 0 ℓ) :
    min (infDist (g.geodesicFlow p 0).proj (relBoundaryOfOrder I (r : ℕ∞ω) C))
        (infDist (g.geodesicFlow p ℓ).proj (relBoundaryOfOrder I (r : ℕ∞ω) C)) ≤
      infDist (g.geodesicFlow p t).proj (relBoundaryOfOrder I (r : ℕ∞ω) C) :=
  (concaveOn_infDist_relBoundaryOfOrder_geodesicFlow g hr hnorm hsec hCcl hconv p ℓ
    hmaps).min_le_of_mem_Icc (left_mem_Icc.2 hℓ) (right_mem_Icc.2 hℓ) ht

theorem isTotallyConvexFinite_superlevel_infDist_relBoundaryOfOrder [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C) (a : ℝ) :
    IsTotallyConvexFinite g {x ∈ C | a ≤ infDist x (relBoundaryOfOrder I (r : ℕ∞ω) C)} := by
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  intro p ℓ hℓ hp hpℓ t ht
  have hmaps : ∀ s ∈ Icc 0 ℓ, (g.geodesicFlow p s).proj ∈ C := hconv p ℓ hℓ hp.1 hpℓ.1
  refine ⟨hmaps t ht, ?_⟩
  have hmin := min_le_infDist_relBoundaryOfOrder_geodesicFlow g hr hnorm hsec hCcl hconv p hℓ hmaps ht
  rw [g.geodesicFlow_zero hr1 p] at hmin
  exact le_trans (le_min hp.2 hpℓ.2) hmin

theorem relBoundaryOfOrder_eq_frontier
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {C : Set M} (hCcl : IsClosed C) (hconv : IsTotallyConvexFinite g C)
    (hd : maxSliceDimOfOrder I (r : ℕ∞ω) C = Module.finrank ℝ E) :
    relBoundaryOfOrder I (r : ℕ∞ω) C = frontier C := by
  rw [relBoundaryOfOrder, maxSliceLocusOfOrder_eq_interior g hr hnorm hconv hd,
    hCcl.frontier_eq]

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

end
