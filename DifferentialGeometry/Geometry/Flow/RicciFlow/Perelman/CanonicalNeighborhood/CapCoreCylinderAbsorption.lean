module

public import DifferentialGeometry.Topology.Diffeomorph.FiberwiseAffine
public import DifferentialGeometry.Topology.ThreeManifold.CapCoreAbsorption
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.BallComplementCylinder
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.CapCylinder
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.CapFilling
public import DifferentialGeometry.Geometry.Neck.CapRegionStructure
public import DifferentialGeometry.Analysis.Calculus.SecondDifference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.Analysis.Normed.Module.RCLike.Real
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.IntermediateValue
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [T2Space M]

theorem CapCore.subset_or_nonempty_union_cylinder_of_frontier
    {K : Set M} (cap : CapCore K)
    (A : PartialDiffeomorph Geometry.Neck.CylinderModel ThreeSpaceModel Cylinder M ∞)
    (hA : univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source)
    (hfront : frontier K = range (fun q : Sphere 2 => A (q,1))) :
    A '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ K ∨
      Nonempty (CapCore (K ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1))) ∧
        K ∩ A '' (univ ×ˢ Icc (0 : ℝ) 1) = range (fun q : Sphere 2 => A (q,1)) ∧
        frontier (K ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1)) =
          range (fun q : Sphere 2 => A (q,0)) := by
  let L := A '' (univ ×ˢ Icc (0 : ℝ) 1)
  have hLc : IsCompact L := (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (A.contMDiffOn_toFun.continuousOn.mono hA)
  have hLr : closure (interior L) = L := by
    apply A.toOpenPartialHomeomorph.closure_interior_image_of_subset_source hA _ hLc.isClosed
    rw [interior_prod_eq,interior_univ,interior_Icc,closure_prod_eq,closure_univ,closure_Ioo zero_ne_one]
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) zero_le_one)
  have hLint : IsPreconnected (interior L) := by
    have hi : interior L = A '' (univ ×ˢ Ioo (0 : ℝ) 1) := by
      have hh := A.toOpenPartialHomeomorph.image_interior_of_subset_source hA
      change A '' interior (univ ×ˢ Icc (0 : ℝ) 1) = interior L at hh
      rw [interior_prod_eq, interior_univ, interior_Icc] at hh
      exact hh.symm
    rw [hi]
    exact (isPreconnected_univ.prod isPreconnected_Ioo).image _
      (A.contMDiffOn_toFun.continuousOn.mono ((prod_mono subset_rfl Ioo_subset_Icc_self).trans hA))
  have hends : frontier L = range (fun q : Sphere 2 => A (q,1)) ∪
      range (fun q : Sphere 2 => A (q,0)) := by
    have h := A.toOpenPartialHomeomorph.image_frontier_of_subset_source hA
      (isClosed_univ.prod isClosed_Icc) hLc.isClosed
    change A '' frontier (univ ×ˢ Icc (0 : ℝ) 1) = frontier L at h
    rw [frontier_univ_prod_eq,frontier_Icc zero_le_one] at h
    rw [← h]
    ext y
    constructor
    · rintro ⟨⟨q,t⟩,⟨_,ht⟩,rfl⟩
      rcases ht with ht | ht
      · have ht : t = 0 := ht
        subst t
        exact Or.inr (mem_range_self q)
      · have ht : t = 1 := ht
        subst t
        exact Or.inl (mem_range_self q)
    · rintro (⟨q,rfl⟩ | ⟨q,rfl⟩)
      · exact ⟨(q,1),⟨mem_univ _,Or.inr rfl⟩,rfl⟩
      · exact ⟨(q,0),⟨mem_univ _,Or.inl rfl⟩,rfl⟩
  have hdis : Disjoint (range (fun q : Sphere 2 => A (q,1)))
      (range (fun q : Sphere 2 => A (q,0))) := by
    rw [disjoint_left]
    rintro y ⟨q,hq⟩ ⟨r,hr⟩
    have hh := congrArg Prod.snd (A.injOn (hA ⟨mem_univ _,⟨zero_le_one, le_rfl⟩⟩)
      (hA ⟨mem_univ _,⟨le_rfl, zero_le_one⟩⟩) (hq.trans hr.symm))
    exact one_ne_zero hh
  have hclosed : IsClosed (range (fun q : Sphere 2 => A (q,0))) :=
    (isCompact_range (A.contMDiffOn_toFun.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const)
      (fun q => hA ⟨mem_univ _,⟨le_rfl, zero_le_one⟩⟩))).isClosed
  let shift : Cylinder ≃ₜ Cylinder :=
    { toFun := fun q => (q.1,1+q.2)
      invFun := fun q => (q.1,q.2-1)
      left_inv := fun q => Prod.ext rfl (add_sub_cancel_left 1 q.2)
      right_inv := fun q => Prod.ext rfl (by
        change 1 + (q.2 - 1) = q.2
        rw [add_comm]
        exact sub_add_cancel q.2 1)
      continuous_toFun := continuous_fst.prodMk (continuous_const.add continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_const) }
  let T := shift.transOpenPartialHomeomorph A.toOpenPartialHomeomorph
  have hT0 (q : Sphere 2) : T (q,0) = A (q,1) := by change A (q,1+0)=_; rw [add_zero]
  have hTs (q : Sphere 2) : (q,0) ∈ T.source := by
    change (q,1+0) ∈ A.source
    rw [add_zero]
    exact hA ⟨mem_univ _,⟨zero_le_one, le_rfl⟩⟩
  rcases DifferentialGeometry.Topology.subset_or_fill_of_shared_cylinder_boundary T hTs
      hLr cap.closure_interior_carrier hLint hclosed
      (by simpa only [hT0] using hends)
      (by simpa only [hT0] using hfront)
      (by simpa only [hT0] using hdis) with hsub | ⟨hinter,_,hunion,_⟩
  · exact Or.inl hsub
  · right
    let D : Cylinder ≃ₘ⟮Geometry.Neck.CylinderModel,Geometry.Neck.CylinderModel⟯ Cylinder :=
      Diffeomorph.fiberwiseAffine (fun _ => (1:ℝ)) (fun _ => (-1:ℝ))
        contMDiff_const contMDiff_const (fun _ => by norm_num)
    let B := D.toPartialDiffeomorph.trans A
    have hB (q : Sphere 2) (t : ℝ) : B (q,t) = A (q,1-t) := by
      change A (q,1+(-1)*t) = A (q,1-t)
      have he : (1 : ℝ) + (-1) * t = 1 - t := by rw [neg_one_mul, sub_eq_add_neg]
      rw [he]
    have hBs : univ ×ˢ Icc (0 : ℝ) 1 ⊆ B.source := by
      rintro ⟨q,t⟩ ⟨_,ht⟩
      refine ⟨mem_univ _, hA ?_⟩
      change (q, 1 + (-1) * t) ∈ univ ×ˢ Icc (0 : ℝ) 1
      exact ⟨mem_univ _, by
        simpa only [neg_one_mul, ← sub_eq_add_neg] using
          (show (1 : ℝ) - t ∈ Icc (0 : ℝ) 1 from
            ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩)⟩
    have hBi : B '' (univ ×ˢ Icc (0 : ℝ) 1) = L := by
      ext y
      constructor
      · rintro ⟨⟨q,t⟩,⟨_,ht⟩,rfl⟩
        exact ⟨(q,1-t),⟨mem_univ _,⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩⟩,(hB q t).symm⟩
      · rintro ⟨⟨q,t⟩,⟨_,ht⟩,rfl⟩
        refine ⟨(q,1-t),⟨mem_univ _,⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩⟩,?_⟩
        rw [hB,sub_sub_cancel]
    have hfrontB : frontier K = range (fun q : Sphere 2 => B (q,0)) := by
      simpa only [hB,sub_zero] using hfront
    have hside (q : Sphere 2) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hq : B (q,t) ∈ K) : t = 0 := by
      have hmem : B (q,t) ∈ K ∩ L := ⟨hq,hBi ▸ mem_image_of_mem B ⟨mem_univ _,ht⟩⟩
      have hf := hinter ▸ hmem
      obtain ⟨z,hz⟩ := hf
      change T (z,0) = B (q,t) at hz
      rw [hT0] at hz
      have he : A (z,1) = A (q,1-t) := hz.trans (hB q t)
      have hh := congrArg Prod.snd (A.injOn (hA ⟨mem_univ _,⟨zero_le_one, le_rfl⟩⟩)
        (hA ⟨mem_univ _,⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩⟩) he)
      exact sub_eq_self.mp hh.symm
    have hc := DifferentialGeometry.Topology.ThreeManifold.CapCore.nonempty_union_cylinder cap B hBs hfrontB hside
    rw [hBi] at hc
    refine ⟨hc, ?_, ?_⟩
    · simpa only [hT0] using hinter
    · exact (congrArg frontier (union_comm K L)).trans hunion

end DifferentialGeometry.Geometry.Neck
