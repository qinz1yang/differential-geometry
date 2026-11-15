module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing

@[expose] public section

open DifferentialGeometry.Geometry.Hyperbolic

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Geometry.Hyperbolic

universe u

def hpt (s : ℝ) : EuclideanHalfSpace 1 := halfSpacePoint (max s 0) (le_max_right _ _)

theorem hpt_val (s : ℝ) : (hpt s).val 0 = max s 0 := rfl

theorem hpt_of_nonneg {s : ℝ} (hs : 0 ≤ s) : hpt s = halfSpacePoint s hs := by
  apply Subtype.ext
  change WithLp.toLp 2 (fun _ => max s 0) = WithLp.toLp 2 (fun _ => s)
  rw [max_eq_left hs]

theorem hpt_zero : hpt 0 = halfZero := hpt_of_nonneg le_rfl

theorem continuous_hpt : Continuous hpt := by
  refine Continuous.subtype_mk ?_ _
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id.max continuous_const)

theorem halfPoint_injective {s s' : ℝ} {hs : 0 ≤ s} {hs' : 0 ≤ s'}
    (h : halfSpacePoint s hs = halfSpacePoint s' hs') : s = s' := by
  have := congrArg (fun p : EuclideanHalfSpace 1 => p.val 0) h
  exact this

variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H) (q : Fin T.count)

def bcInner (p : Torus × ℝ) : H.Carrier :=
  T.inclusion (T.boundary.collar q (p.1, hpt (-p.2)))

def bcOuter (p : Torus × ℝ) : H.Carrier :=
  T.cuspMap q (p.1, hpt p.2)

def bcFun (p : Torus × ℝ) : H.Carrier :=
  if p.2 ≤ 0 then bcInner T q p else bcOuter T q p

theorem isOpen_bcSource : IsOpen signedCollarSource :=
  (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)

theorem collar_mem_source {p : Torus × ℝ} (hp : -1 < p.2) :
    (p.1, hpt (-p.2)) ∈ (T.boundary.collar q).source := by
  rw [T.boundary.source_eq]
  change (hpt (-p.2)).val 0 < 1
  rw [hpt_val]
  exact max_lt (by linarith) one_pos

theorem continuousOn_bcInner : ContinuousOn (bcInner T q) {p | -1 < p.2} := by
  have h1 : ContinuousOn (fun p : Torus × ℝ => (p.1, hpt (-p.2))) {p | -1 < p.2} := by
    apply Continuous.continuousOn
    exact continuous_fst.prodMk (continuous_hpt.comp continuous_snd.neg)
  exact T.inclusion.continuous.comp_continuousOn
    ((T.boundary.collar q).toOpenPartialHomeomorph.continuousOn.comp h1 (fun p hp => collar_mem_source T q hp))

theorem continuous_bcOuter : Continuous (bcOuter T q) :=
  (T.cuspEmbedding q).isEmbedding.continuous.comp
    (continuous_fst.prodMk (continuous_hpt.comp continuous_snd))

theorem bcInner_zero (t : Torus) :
    bcInner T q (t, 0) = T.inclusion (T.boundary.torusMap q t) := by
  simp only [bcInner, neg_zero, hpt_zero]
  rfl

theorem bcOuter_zero (t : Torus) :
    bcOuter T q (t, 0) = T.inclusion (T.boundary.torusMap q t) := by
  simp only [bcOuter, hpt_zero]
  exact T.cusp_zero q t

theorem bcFun_of_nonpos {p : Torus × ℝ} (h : p.2 ≤ 0) : bcFun T q p = bcInner T q p :=
  by simp [bcFun, h]

theorem bcFun_of_pos {p : Torus × ℝ} (h : 0 < p.2) : bcFun T q p = bcOuter T q p :=
  by simp [bcFun, not_le.2 h]

theorem bcFun_of_nonneg {p : Torus × ℝ} (h : 0 ≤ p.2) : bcFun T q p = bcOuter T q p := by
  rcases h.lt_or_eq with h | h
  · exact bcFun_of_pos T q h
  · rw [bcFun_of_nonpos T q h.symm.le]
    rcases p with ⟨t, s⟩
    have h' : s = 0 := h.symm
    subst h'
    rw [bcInner_zero, bcOuter_zero]

theorem continuousOn_bcFun : ContinuousOn (bcFun T q) signedCollarSource := by
  intro p hp
  have hin : ContinuousAt (bcInner T q) p :=
    (continuousOn_bcInner T q).continuousAt
      ((isOpen_lt continuous_const continuous_snd).mem_nhds hp.1)
  have hout : ContinuousAt (bcOuter T q) p := (continuous_bcOuter T q).continuousAt
  apply ContinuousAt.continuousWithinAt
  rcases lt_trichotomy p.2 0 with h | h | h
  · refine hin.congr ?_
    have : {x : Torus × ℝ | x.2 < 0} ∈ 𝓝 p := (isOpen_lt continuous_snd continuous_const).mem_nhds h
    filter_upwards [this] with x hx using (bcFun_of_nonpos T q (le_of_lt hx)).symm
  · have h1 : ContinuousWithinAt (bcFun T q) {x : Torus × ℝ | x.2 ≤ 0} p :=
      hin.continuousWithinAt.congr (fun x hx => bcFun_of_nonpos T q hx)
        (bcFun_of_nonpos T q h.le)
    have h2 : ContinuousWithinAt (bcFun T q) {x : Torus × ℝ | 0 ≤ x.2} p :=
      hout.continuousWithinAt.congr (fun x hx => bcFun_of_nonneg T q hx)
        (bcFun_of_nonneg T q h.ge)
    have := h1.union h2
    rw [show {x : Torus × ℝ | x.2 ≤ 0} ∪ {x : Torus × ℝ | 0 ≤ x.2} = univ from by
      ext x; simp [le_total], continuousWithinAt_univ] at this
    exact this
  · refine hout.congr ?_
    have : {x : Torus × ℝ | 0 < x.2} ∈ 𝓝 p := (isOpen_lt continuous_const continuous_snd).mem_nhds h
    filter_upwards [this] with x hx using (bcFun_of_pos T q hx).symm

end DifferentialGeometry.Geometry.Hyperbolic
