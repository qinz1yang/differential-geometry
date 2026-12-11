module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepChart
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.Geometry.Hyperbolic

def lam (s : ℝ) : ℝ := s * Real.smoothTransition (2 * s - 1)

theorem contDiff_lam : ContDiff ℝ ∞ lam :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem lam_zero {s : ℝ} (h : s ≤ 1 / 2) : lam s = 0 := by
  rw [lam, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem lam_eq {s : ℝ} (h : 1 ≤ s) : lam s = s := by
  rw [lam, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem lam_lt_one {s : ℝ} (h : s < 1) : lam s < 1 := by
  by_cases h2 : s ≤ 1 / 2
  · rw [lam_zero h2]; norm_num
  · have h2 : 1 / 2 < s := not_le.mp h2
    calc lam s = s * Real.smoothTransition (2 * s - 1) := rfl
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (by linarith)
      _ < 1 := by linarith

variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)

instance : Nonempty CuspHalfSpace := ⟨((1 : Circle), (1 : Circle)), halfZero⟩

def cuspW (i : Fin T.count) : Set H.Carrier :=
  T.cuspMap i '' {q : CuspHalfSpace | 0 < q.2.val 0}

def cuspChartOfTruncation (i : Fin T.count) :
    PartialDiffeomorph halfCollarModel (𝓡 3) CuspHalfSpace H.Carrier ∞ :=
  Classical.choose (Hyperbolic.Truncation.exists_interior_partialDiffeomorph (T.cuspEmbedding i))

theorem cuspChart_source (i : Fin T.count) :
    (cuspChartOfTruncation T i).source = {q : CuspHalfSpace | 0 < q.2.val 0} :=
  (Classical.choose_spec (Hyperbolic.Truncation.exists_interior_partialDiffeomorph (T.cuspEmbedding i))).1

theorem cuspChart_target (i : Fin T.count) :
    (cuspChartOfTruncation T i).target = cuspW T i :=
  (Classical.choose_spec (Hyperbolic.Truncation.exists_interior_partialDiffeomorph (T.cuspEmbedding i))).2.1

theorem cuspChart_apply (i : Fin T.count) (q : CuspHalfSpace) :
    (cuspChartOfTruncation T i) q = T.cuspMap i q := by
  have := (Classical.choose_spec (Hyperbolic.Truncation.exists_interior_partialDiffeomorph (T.cuspEmbedding i))).2.2
  exact congrFun this q

theorem isOpen_cuspW (i : Fin T.count) : IsOpen (cuspW T i) := by
  rw [← cuspChart_target]; exact (cuspChartOfTruncation T i).open_target

def cuspHeight (i : Fin T.count) (p : H.Carrier) : ℝ :=
  ((cuspChartOfTruncation T i).symm p).2.val 0

theorem cuspHeight_apply (i : Fin T.count) {q : CuspHalfSpace} (hq : 0 < q.2.val 0) :
    cuspHeight T i (T.cuspMap i q) = q.2.val 0 := by
  have hs : q ∈ (cuspChartOfTruncation T i).source := by rw [cuspChart_source]; exact hq
  have := (cuspChartOfTruncation T i).left_inv hs
  rw [cuspChart_apply] at this
  exact congrArg (fun x : CuspHalfSpace => x.2.val 0) this

theorem contMDiffOn_cuspHeight (i : Fin T.count) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (cuspHeight T i) (cuspW T i) := by
  rw [← cuspChart_target]
  have h1 : ContMDiffOn (𝓡 3) halfCollarModel ∞ (cuspChartOfTruncation T i).symm
      (cuspChartOfTruncation T i).target := (cuspChartOfTruncation T i).symm.contMDiffOn
  exact (DifferentialGeometry.Topology.Manifold.contMDiff_halfSpaceOneCoordinate.comp contMDiff_snd).comp_contMDiffOn h1

def cuspBump (i : Fin T.count) (p : H.Carrier) : ℝ :=
  open Classical in if p ∈ cuspW T i then lam (cuspHeight T i p) else 0

def deepHeight (b : ℝ) (p : H.Carrier) : ℝ := (∑ i, cuspBump T i p) - b

theorem cuspBump_of_mem {i : Fin T.count} {p : H.Carrier} (hp : p ∈ cuspW T i) :
    cuspBump T i p = lam (cuspHeight T i p) := by
  classical
  simp [cuspBump, hp]

theorem cuspBump_of_not_mem {i : Fin T.count} {p : H.Carrier} (hp : p ∉ cuspW T i) :
    cuspBump T i p = 0 := by
  classical
  simp [cuspBump, hp]

theorem mem_cuspW_cuspMap (i : Fin T.count) {q : CuspHalfSpace} (hq : 0 < q.2.val 0) :
    T.cuspMap i q ∈ cuspW T i := ⟨q, hq, rfl⟩

theorem cuspBump_cuspMap (i : Fin T.count) {q : CuspHalfSpace} (hq : 0 < q.2.val 0) :
    cuspBump T i (T.cuspMap i q) = lam (q.2.val 0) := by
  rw [cuspBump_of_mem T (mem_cuspW_cuspMap T i hq), cuspHeight_apply T i hq]

theorem not_mem_cuspW_of_ne {i j : Fin T.count} (hij : i ≠ j) {q : CuspHalfSpace} :
    T.cuspMap i q ∉ cuspW T j := by
  rintro ⟨q', -, h⟩
  exact Set.disjoint_left.mp (T.cusp_disjoint hij.symm) ⟨q', h⟩ ⟨q, rfl⟩

theorem sum_cuspBump_cuspMap (i : Fin T.count) {q : CuspHalfSpace} (hq : 0 < q.2.val 0) :
    ∑ j, cuspBump T j (T.cuspMap i q) = lam (q.2.val 0) := by
  rw [Finset.sum_eq_single i]
  · exact cuspBump_cuspMap T i hq
  · intro j _ hji
    exact cuspBump_of_not_mem T (not_mem_cuspW_of_ne T hji.symm)
  · intro h; exact absurd (Finset.mem_univ i) h

theorem sum_cuspBump_of_forall_not_mem {p : H.Carrier} (hp : ∀ i, p ∉ cuspW T i) :
    ∑ j, cuspBump T j p = 0 :=
  Finset.sum_eq_zero fun j _ => cuspBump_of_not_mem T (hp j)

theorem isClosed_cuspTail (hclosed : ∀ i, IsClosed (range (T.cuspMap i))) (i : Fin T.count)
    (t : ℝ) : IsClosed (T.cuspMap i '' {q : CuspHalfSpace | t ≤ q.2.val 0}) := by
  have hce : Topology.IsClosedEmbedding (T.cuspMap i) :=
    ⟨(T.cuspEmbedding i).isEmbedding, hclosed i⟩
  exact hce.isClosedMap _ (isClosed_le continuous_const
    ((EuclideanSpace.proj 0).continuous.comp (continuous_subtype_val.comp continuous_snd)))

theorem contMDiff_cuspBump (hclosed : ∀ i, IsClosed (range (T.cuspMap i)))
    (i : Fin T.count) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (cuspBump T i) := by
  intro p
  by_cases hp : p ∈ cuspW T i
  · have h1 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p => lam (cuspHeight T i p))
        (cuspW T i) :=
      contDiff_lam.contMDiff.comp_contMDiffOn (contMDiffOn_cuspHeight T i)
    refine (h1.contMDiffAt ((isOpen_cuspW T i).mem_nhds hp)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_cuspW T i).mem_nhds hp] with p' hp'
    exact cuspBump_of_mem T hp'
  · have hK := isClosed_cuspTail T hclosed i (1 / 2)
    have hpK : p ∉ T.cuspMap i '' {q : CuspHalfSpace | 1 / 2 ≤ q.2.val 0} := by
      rintro ⟨q, hq, rfl⟩
      exact hp (mem_cuspW_cuspMap T i (lt_of_lt_of_le (by norm_num) hq))
    have hzero : cuspBump T i =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      filter_upwards [hK.isOpen_compl.mem_nhds hpK] with p' hp'
      by_cases hw : p' ∈ cuspW T i
      · rw [cuspBump_of_mem T hw]
        obtain ⟨q, hq, rfl⟩ := hw
        rw [cuspHeight_apply T i hq]
        apply lam_zero
        by_contra hlt
        exact hp' ⟨q, le_of_lt (not_le.mp hlt), rfl⟩
      · exact cuspBump_of_not_mem T hw
    exact (contMDiffAt_const).congr_of_eventuallyEq hzero

theorem contMDiff_deepHeight (hclosed : ∀ i, IsClosed (range (T.cuspMap i))) (b : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (deepHeight T b) := by
  intro p
  have hs : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p => ∑ i, cuspBump T i p) p :=
    contMDiffAt_finsetSum fun i _ => contMDiff_cuspBump T hclosed i p
  exact hs.sub contMDiffAt_const


namespace HyperbolicTruncation

variable {H : FiniteVolumeHyperbolicModel.{u}}

theorem cuspMap_not_mem_cuspW_of_height_zero (T : HyperbolicTruncation H) (q : Fin T.count)
    {c : CuspHalfSpace} (hc : ¬ 0 < c.2.val 0) (j : Fin T.count) : T.cuspMap q c ∉ cuspW T j := by
  rintro ⟨c', hc', h⟩
  obtain ⟨-, rfl⟩ := T.cuspMap_eq h
  exact hc hc'

end HyperbolicTruncation

end DifferentialGeometry.Geometry.Hyperbolic
