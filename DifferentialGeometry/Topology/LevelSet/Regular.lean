module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Analysis.Convex.PathConnected
public import DifferentialGeometry.Topology.Ehresmann.ArcEndDefiningFunction
public import DifferentialGeometry.Topology.Manifold.RatioCompatibleDefiner
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Torsion.Free
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Calculus.Implicit
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed

public section

section

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.LevelSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_local_coordinates_of_fderiv_ne_zero
    (hdim : Module.finrank ℝ E = 2) {f : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ 1 f p) (hdf : fderiv ℝ f p ≠ 0)
    {D : Set E} (hD : IsOpen D) (hp : p ∈ D) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) E,
      (0 : ℝ × ℝ) ∈ e.source ∧ e 0 = p ∧ e.target ⊆ D ∧
      ∀ z ∈ e.source, f (e z) = f p + z.2 := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let L := fderiv ℝ f p
  have hLn : L.toLinearMap ≠ 0 := by
    intro h
    apply hdf
    exact ContinuousLinearMap.coe_injective h
  have hLr : L.range = ⊤ := Module.Dual.range_eq_top_of_ne_zero hLn
  have hLk : L.ker.ClosedComplemented := L.ker_closedComplemented_of_finiteDimensional_range
  have hkdim : Module.finrank ℝ L.ker = Module.finrank ℝ ℝ := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hLn
    rw [hdim] at h
    rw [Module.finrank_self]
    omega
  let k : L.ker ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq hkdim
  have hstrict : HasStrictFDerivAt f L p := hf.hasStrictFDerivAt_fderiv (by norm_num)
  let φ₀ := hstrict.implicitToOpenPartialHomeomorphOfComplemented f L hLr hLk
  let φ := φ₀.restrOpen D hD
  have hpφ : p ∈ φ.source :=
    ⟨hstrict.mem_implicitToOpenPartialHomeomorphOfComplemented_source hLr hLk, hp⟩
  have hφp : φ p = (f p, 0) :=
    hstrict.implicitToOpenPartialHomeomorphOfComplemented_self hLr hLk
  let ψ : (ℝ × ℝ) ≃ₜ (ℝ × L.ker) := {
    toFun := fun z => (f p + z.2, k.symm z.1)
    invFun := fun z => (k z.2, z.1 - f p)
    left_inv := by intro z; simp
    right_inv := by intro z; simp
    continuous_toFun :=
      (continuous_const.add continuous_snd).prodMk (k.symm.continuous.comp continuous_fst)
    continuous_invFun :=
      (k.continuous.comp continuous_snd).prodMk (continuous_fst.sub continuous_const) }
  let e := ψ.toOpenPartialHomeomorph.trans φ.symm
  have hψ0 : ψ 0 = φ p := by rw [hφp]; simp [ψ]
  have hsource : (0 : ℝ × ℝ) ∈ e.source := by
    refine ⟨mem_univ _, ?_⟩
    change ψ 0 ∈ φ.target
    rw [hψ0]
    exact φ.map_source hpφ
  refine ⟨e, hsource, ?_, ?_, ?_⟩
  · change φ.symm (ψ 0) = p
    rw [hψ0]
    exact φ.left_inv hpφ
  · intro x hx
    exact hx.1.2
  · intro z hz
    have hzt : ψ z ∈ φ.target := hz.2
    have hval := congrArg Prod.fst (φ.right_inv hzt)
    change f (φ.symm (ψ z)) = f p + z.2 at hval
    exact hval

end DifferentialGeometry.Topology.LevelSet

end

end

section

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.LevelSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem mem_closure_strict_levels_of_fderiv_ne_zero
    (hdim : Module.finrank ℝ E = 2) {f : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ 1 f p) (hdf : fderiv ℝ f p ≠ 0)
    {D : Set E} (hD : IsOpen D) (hp : p ∈ D) :
    p ∈ closure {x | x ∈ D ∧ f p < f x} ∧
      p ∈ closure {x | x ∈ D ∧ f x < f p} := by
  obtain ⟨e, he0, hep, heD, heval⟩ := exists_local_coordinates_of_fderiv_ne_zero hdim hf hdf hD hp
  change e (0, 0) = p at hep
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds he0)
  have hsource (t : ℝ) (ht : |t| < r) : ((0 : ℝ), t) ∈ e.source := by
    apply hrsub
    rw [mem_ball, Prod.dist_eq]
    change max (dist (0 : ℝ) 0) (dist t 0) < r
    simpa only [dist_self, dist_zero_right, Real.norm_eq_abs, max_lt_iff] using And.intro hr ht
  have hcont : ContinuousAt (fun t : ℝ => e (0, t)) 0 :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds he0)).comp_of_eq
      (show ContinuousAt (fun t : ℝ => ((0 : ℝ), t)) 0 from
        (continuous_const.prodMk continuous_id).continuousAt) rfl
  have hpos : e (0, 0) ∈ closure {x | x ∈ D ∧ f p < f x} := by
    apply hcont.continuousWithinAt.mem_closure
      (show (0 : ℝ) ∈ closure (Ioo 0 r) by
        rw [closure_Ioo (by linarith : (0 : ℝ) ≠ r)]
        exact ⟨le_rfl, hr.le⟩)
    intro t ht
    have htS := hsource t (by rw [abs_of_pos ht.1]; exact ht.2)
    refine ⟨heD (e.map_source htS), ?_⟩
    rw [heval _ htS]
    exact lt_add_of_pos_right _ ht.1
  have hneg : e (0, 0) ∈ closure {x | x ∈ D ∧ f x < f p} := by
    apply hcont.continuousWithinAt.mem_closure
      (show (0 : ℝ) ∈ closure (Ioo (-r) 0) by
        rw [closure_Ioo (neg_lt_zero.mpr hr).ne]; exact ⟨by linarith, le_rfl⟩)
    intro t ht
    have htS := hsource t (by rw [abs_of_neg ht.2]; linarith [ht.1])
    refine ⟨heD (e.map_source htS), ?_⟩
    rw [heval _ htS]
    exact add_lt_of_neg_right _ ht.2
  simpa only [hep] using And.intro hpos hneg

theorem mem_closure_Ioo_of_mfderiv_ne_zero {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) (hd : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) (c : ℝ) :
    (f x < c → x ∈ closure {y | f x < f y ∧ f y < c}) ∧
      (c < f x → x ∈ closure {y | c < f y ∧ f y < f x}) := by
  let G : M → ℝ := fun y => f y - f x
  let b : M → ℝ := fun y => c - f y
  let g : M → ℝ := fun y => G y * b y
  have hG : MDifferentiableAt I 𝓘(ℝ, ℝ) G x :=
    (hf.sub contMDiffAt_const).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt I 𝓘(ℝ, ℝ) b x :=
    (contMDiffAt_const.sub hf).mdifferentiableAt (by simp)
  have hGx : G x = 0 := by simp [G]
  have hgx : g x = 0 := by simp [g, hGx]
  have hGd : mfderiv I 𝓘(ℝ, ℝ) G x ≠ 0 := by
    rw [show G = fun y => f y - f x from rfl]
    rw [show mfderiv I 𝓘(ℝ, ℝ) (fun y => f y - f x) x =
        mfderiv I 𝓘(ℝ, ℝ) f x by
      change mfderiv I 𝓘(ℝ, ℝ) (f - (fun _ : M => f x)) x =
        mfderiv I 𝓘(ℝ, ℝ) f x
      erw [mfderiv_sub (f := f) (g := fun _ : M => f x)
        (hf.mdifferentiableAt (by simp)) mdifferentiableAt_const]
      rw [mfderiv_const]
      exact sub_zero (mfderiv I 𝓘(ℝ, ℝ) f x)]
    exact hd
  have hgd (hc : f x ≠ c) : mfderiv I 𝓘(ℝ, ℝ) g x ≠ 0 := by
    rw [show g = fun y => G y * b y from rfl,
      DifferentialGeometry.Topology.Manifold.mfderiv_mul_of_eq_zero hG hb hGx]
    exact smul_ne_zero (sub_ne_zero.mpr (Ne.symm hc)) hGd
  have hcl (hc : f x ≠ c) : x ∈ closure {y | g x < g y} :=
    DifferentialGeometry.Topology.mem_closure_pos_of_nonzero_mfderiv
      (I := I) (hgd hc)
  have above (hc : f x < c) :
      x ∈ closure {y | f x < f y ∧ f y < c} := by
    have hset : {y | g x < g y} = {y | f x < f y ∧ f y < c} := by
      ext y
      simp only [g, G, b, hgx, mem_ofPred_eq]
      constructor
      · intro h
        constructor
        · by_contra hle
          push Not at hle
          have hbneg : c - f y < 0 := by
            by_contra hbnonneg
            push Not at hbnonneg
            have hnonpos : (f y - f x) * (c - f y) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) hbnonneg
            linarith
          linarith
        · by_contra hle
          push Not at hle
          have haneg : f y - f x < 0 := by
            by_contra hanonneg
            push Not at hanonneg
            have hnonpos : (f y - f x) * (c - f y) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hanonneg (by linarith)
            linarith
          linarith
      · rintro ⟨h1, h2⟩
        exact mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
    have hcl' := hcl (ne_of_lt hc)
    rwa [hset] at hcl'
  have below (hc : c < f x) :
      x ∈ closure {y | c < f y ∧ f y < f x} := by
    have hset : {y | g x < g y} = {y | c < f y ∧ f y < f x} := by
      ext y
      simp only [g, G, b, hgx, mem_ofPred_eq]
      constructor
      · intro h
        constructor
        · by_contra hle
          push Not at hle
          have haneg : f y - f x < 0 := by
            by_contra hanonneg
            push Not at hanonneg
            have hnonpos : (f y - f x) * (c - f y) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hanonneg (by linarith)
            linarith
          have hbneg : c - f y < 0 := by
            by_contra hbnonneg
            push Not at hbnonneg
            have hnonpos : (f y - f x) * (c - f y) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) hbnonneg
            linarith
          linarith
        · by_contra hle
          push Not at hle
          have haneg : f y - f x < 0 := by
            by_contra hanonneg
            push Not at hanonneg
            have hnonpos : (f y - f x) * (c - f y) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hanonneg (by linarith)
            linarith
          linarith
      · rintro ⟨h1, h2⟩
        exact mul_pos_of_neg_of_neg (sub_neg.mpr h2) (sub_neg.mpr h1)
    have hcl' := hcl (ne_of_gt hc)
    rwa [hset] at hcl'
  exact ⟨above, below⟩

theorem interior_setOf_le_eq_setOf_lt {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = 0 → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    interior {y | f y ≤ 0} = {y | f y < 0} := by
  apply Subset.antisymm
  · intro p hp
    have hp_mem : p ∈ ({y | f y ≤ 0} : Set M) :=
      (interior_subset : interior ({y | f y ≤ 0} : Set M) ⊆ ({y | f y ≤ 0} : Set M)) hp
    have hp_le : f p ≤ 0 := hp_mem
    rcases lt_or_eq_of_le hp_le with hlt | heq
    · exact hlt
    · exfalso
      have hcl := (mem_closure_Ioo_of_mfderiv_ne_zero (I := I) (f := f) (x := p)
        (hf p) (hreg p heq) 1).1 (by rw [heq]; norm_num)
      have hdisj : Disjoint {y | f y ≤ 0} {y | f p < f y ∧ f y < 1} := by
        rw [Set.disjoint_left]
        intro y hy hyB
        rw [heq] at hyB
        change f y ≤ 0 at hy
        change 0 < f y ∧ f y < 1 at hyB
        linarith [hy, hyB.1]
      obtain ⟨y, hyint, hyB⟩ := mem_closure_iff.1 hcl (interior {y | f y ≤ 0})
        isOpen_interior hp
      exact (Set.disjoint_left.1 hdisj)
        (show y ∈ {y | f y ≤ 0} from interior_subset hyint) hyB
  · intro p hp
    exact interior_maximal (fun y hy => le_of_lt hy)
      (isOpen_lt hf.continuous continuous_const) hp

end DifferentialGeometry.Topology.LevelSet

end

end

section

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.LevelSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_open_isPathConnected_level_inter
    (hdim : Module.finrank ℝ E = 2) {f : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ 1 f p) (hdf : fderiv ℝ f p ≠ 0)
    {D : Set E} (hD : IsOpen D) (hp : p ∈ D) :
    ∃ W : Set E, IsOpen W ∧ p ∈ W ∧ W ⊆ D ∧
      IsPathConnected (W ∩ {x | f x = f p}) := by
  obtain ⟨e, he0, hep, heD, heval⟩ := exists_local_coordinates_of_fderiv_ne_zero hdim hf hdf hD hp
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds he0)
  let W := e '' ball (0 : ℝ × ℝ) r
  have hline (t : ℝ) (ht : t ∈ Ioo (-r) r) : (t, (0 : ℝ)) ∈ ball (0 : ℝ × ℝ) r := by
    rw [mem_ball, Prod.dist_eq]
    change max (dist t 0) (dist (0 : ℝ) 0) < r
    simpa only [dist_self, dist_zero_right, Real.norm_eq_abs, max_lt_iff] using
      And.intro (abs_lt.mpr ht) hr
  have heq : W ∩ {x | f x = f p} = (fun t : ℝ => e (t, 0)) '' Ioo (-r) r := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzlevel⟩
      have hz0 : z.2 = 0 := by
        have h := heval z (hrsub hz)
        change f (e z) = f p at hzlevel
        linarith
      have hz1 : z.1 ∈ Ioo (-r) r := by
        rw [mem_ball, Prod.dist_eq] at hz
        have h := (max_lt_iff.mp hz).1
        change dist z.1 0 < r at h
        simpa only [dist_zero_right, Real.norm_eq_abs, abs_lt, mem_Ioo] using h
      exact ⟨z.1, hz1, congrArg e (Prod.ext rfl hz0.symm)⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨(t, 0), hline t ht, rfl⟩, by simpa using heval (t, 0) (hrsub (hline t ht))⟩
  refine ⟨W, e.isOpen_image_of_subset_source isOpen_ball hrsub,
    hep ▸ mem_image_of_mem e (mem_ball_self hr), ?_, ?_⟩
  · rintro x ⟨z, hz, rfl⟩
    exact heD (e.map_source (hrsub hz))
  · rw [heq]
    apply ((convex_Ioo (-r) r).isPathConnected ⟨0, by constructor <;> linarith⟩).image'
    exact e.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => hrsub (hline t ht))

theorem locallyPathConnectedSpace_level_of_fderiv_ne_zero
    (hdim : Module.finrank ℝ E = 2) {f : E → ℝ} {D : Set E} (hD : IsOpen D) (a : ℝ)
    (hf : ∀ p ∈ D, f p = a → ContDiffAt ℝ 1 f p)
    (hdf : ∀ p ∈ D, f p = a → fderiv ℝ f p ≠ 0) :
    LocallyPathConnectedSpace {x : E // x ∈ D ∧ f x = a} := by
  let L := {x : E | x ∈ D ∧ f x = a}
  refine ⟨fun p => ?_⟩
  rw [Filter.hasBasis_self]
  intro s hs
  obtain ⟨T, hTs, hT, hpT⟩ := _root_.mem_nhds_iff.mp hs
  obtain ⟨U, hU, hUT⟩ := _root_.Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp hT
  have hpU : (p : E) ∈ U := by
    have h := Set.ext_iff.mp hUT p
    exact h.mpr hpT
  obtain ⟨W, hW, hpW, hWD, hc⟩ := exists_open_isPathConnected_level_inter hdim
    (hf p p.property.1 p.property.2) (hdf p p.property.1 p.property.2)
    (hD.inter hU) ⟨p.property.1, hpU⟩
  let A := W ∩ {x : E | f x = a}
  have hAc : IsPathConnected A := by simpa only [p.property.2] using hc
  have hAL : A ⊆ L := fun x hx => ⟨(hWD hx.1).1, hx.2⟩
  have hpre : ((↑) : L → E) ⁻¹' A = ((↑) : L → E) ⁻¹' W := by
    ext x
    exact and_iff_left x.property.2
  refine ⟨((↑) : L → E) ⁻¹' A, ?_, hAc.preimage_coe hAL, ?_⟩
  · rw [hpre]
    exact (hW.preimage continuous_subtype_val).mem_nhds hpW
  · intro x hx
    apply hTs
    exact (Set.ext_iff.mp hUT x).mp (hWD hx.1).2

end DifferentialGeometry.Topology.LevelSet

end

end
