/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import DifferentialGeometry.Topology.Homology.SimplicialChain
public import DifferentialGeometry.Topology.SimplicialComplex.OrderedSimplicialSet
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Separation.Connected
public import DifferentialGeometry.Topology.Homology.BettiNumber
public import DifferentialGeometry.Topology.PiecewiseLinear.DoubleCoverComplex
public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk
public import DifferentialGeometry.Topology.Covering.DoubleCover

@[expose] public section

section OrderedChainCoordinates

noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u
variable {k ι : Type u} [Field k] [LinearOrder ι]

def normalizedChainComplexXIso (K : PreAbstractSimplicialComplex ι) (n : ℕ) :
    ((DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).normalizedChainComplex (ModuleCat.of k k)).X n ≅
      ModuleCat.of k (DirectSum ((DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).nonDegenerate n) fun _ => k) := by
  classical
  exact ((DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).isColimitCofanNormalizedChainComplex (ModuleCat.of k k) n)
    |>.coconePointUniqueUpToIso
      (ModuleCat.coproductCoconeIsColimit
        (fun _ : (DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).nonDegenerate n => ModuleCat.of k k))

noncomputable def orderedNormalizedChainEquiv (K : PreAbstractSimplicialComplex ι)
    [Finite K.faces] (n : ℕ) :
    ((DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).normalizedChainComplex (ModuleCat.of k k)).X n ≃ₗ[k]
      ({s : Finset ι // s ∈ K ∧ s.card = n + 1} → k) := by
  letI : Fintype ((DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).nonDegenerate n) := Fintype.ofFinite _
  exact (normalizedChainComplexXIso (k := k) K n).toLinearEquiv |>.trans
    (DirectSum.linearEquivFunOnFintype k _ (fun _ => k)) |>.trans
    (LinearEquiv.funCongrLeft k k (DifferentialGeometry.Topology.SimplicialComplex.orderedNondegenerateFaceEquiv K n).symm)

theorem orderedNormalizedChainEquiv_generator (K : PreAbstractSimplicialComplex ι)
    [Finite K.faces] (n : ℕ) (s : {s : Finset ι // s ∈ K ∧ s.card = n + 1}) :
    orderedNormalizedChainEquiv (k := k) K n
        (((DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).ιNormalizedChainComplex
          (R := ModuleCat.of k k) (DifferentialGeometry.Topology.SimplicialComplex.orderedSimplexOfFace K s.1 s.2.1 s.2.2).1).hom 1) =
      Pi.single s 1 := by
  classical
  let _ : Fintype ((DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).nonDegenerate n) := Fintype.ofFinite _
  let x := DifferentialGeometry.Topology.SimplicialComplex.orderedSimplexOfFace K s.1 s.2.1 s.2.2
  have hx : (DifferentialGeometry.Topology.SimplicialComplex.orderedNondegenerateFaceEquiv K n).symm s = x := by
    rfl
  have hxs : (DifferentialGeometry.Topology.SimplicialComplex.orderedNondegenerateFaceEquiv K n) x = s := by
    rw [← hx]
    exact (DifferentialGeometry.Topology.SimplicialComplex.orderedNondegenerateFaceEquiv K n).apply_symm_apply s
  have hgen :
      (normalizedChainComplexXIso (k := k) K n).toLinearEquiv
          (((DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).ιNormalizedChainComplex
            (R := ModuleCat.of k k) x.1).hom 1) =
        DirectSum.lof k ((DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).nonDegenerate n) (fun _ => k) x 1 := by
    change ((normalizedChainComplexXIso (k := k) K n).hom.hom
        (((DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).ιNormalizedChainComplex
          (R := ModuleCat.of k k) x.1).hom 1)) = _
    have hcomp :=
      ((DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).isColimitCofanNormalizedChainComplex (ModuleCat.of k k) n)
        |>.comp_coconePointUniqueUpToIso_hom
          (ModuleCat.coproductCoconeIsColimit
            (fun _ : (DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).nonDegenerate n => ModuleCat.of k k))
          ⟨x⟩
    change (DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).ιNormalizedChainComplex x.1 ≫
        (normalizedChainComplexXIso (k := k) K n).hom =
      ModuleCat.ofHom
        (DirectSum.lof k ((DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).nonDegenerate n) (fun _ => k) x) at hcomp
    simpa only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      ModuleCat.hom_ofHom] using congr($(hcomp) (1 : k))
  change (LinearEquiv.funCongrLeft k k (DifferentialGeometry.Topology.SimplicialComplex.orderedNondegenerateFaceEquiv K n).symm)
      ((DirectSum.linearEquivFunOnFintype k _ (fun _ => k))
        ((normalizedChainComplexXIso (k := k) K n).toLinearEquiv
          (((DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).ιNormalizedChainComplex
            (R := ModuleCat.of k k) x.1).hom 1))) = _
  rw [hgen, DirectSum.linearEquivFunOnFintype_lof]
  apply funext
  intro t
  simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  by_cases h : s = t
  · subst t
    rw [hx]
    simp
  · have hxt : x ≠ (DifferentialGeometry.Topology.SimplicialComplex.orderedNondegenerateFaceEquiv K n).symm t := by
      intro hxt
      apply h
      have := congrArg (DifferentialGeometry.Topology.SimplicialComplex.orderedNondegenerateFaceEquiv K n) hxt
      rw [hxs, (DifferentialGeometry.Topology.SimplicialComplex.orderedNondegenerateFaceEquiv K n).apply_symm_apply] at this
      exact this
    simp [hxt, h]

theorem orderedNormalizedChainEquiv_ι (K : PreAbstractSimplicialComplex ι)
    [Finite K.faces] (n : ℕ) (x : (DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).nonDegenerate n) :
    orderedNormalizedChainEquiv (k := k) K n
        (((DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).ιNormalizedChainComplex
          (R := ModuleCat.of k k) x.1).hom 1) =
      Pi.single (DifferentialGeometry.Topology.SimplicialComplex.orderedNondegenerateFaceEquiv K n x) 1 := by
  let s := DifferentialGeometry.Topology.SimplicialComplex.orderedNondegenerateFaceEquiv K n x
  have hy : DifferentialGeometry.Topology.SimplicialComplex.orderedSimplexOfFace K s.1 s.2.1 s.2.2 = x := by
    exact (DifferentialGeometry.Topology.SimplicialComplex.orderedNondegenerateFaceEquiv K n).symm_apply_apply x
  have h := orderedNormalizedChainEquiv_generator (k := k) K n s
  rw [show (DifferentialGeometry.Topology.SimplicialComplex.orderedSimplexOfFace K s.1 s.2.1 s.2.2).1 = x.1 from
    congrArg Subtype.val hy] at h
  simpa [s] using h

noncomputable def orderedNormalizedBoundary (K : PreAbstractSimplicialComplex ι)
    [Finite K.faces] (n : ℕ) :
    ({s : Finset ι // s ∈ K ∧ s.card = n + 2} → k) →ₗ[k]
      ({s : Finset ι // s ∈ K ∧ s.card = n + 1} → k) := by
  let C := (DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).normalizedChainComplex (ModuleCat.of k k)
  let eTop := orderedNormalizedChainEquiv (k := k) K (n + 1)
  exact (orderedNormalizedChainEquiv (k := k) K n).toLinearMap.comp
    ((C.d (n + 1) n).hom.comp eTop.symm.toLinearMap)

theorem vertices_delta_orderedSimplexOfFace (K : PreAbstractSimplicialComplex ι)
    {n : ℕ} (s : Finset ι) (hs : s ∈ K) (hn : s.card = n + 2) (i : Fin (n + 2)) :
    Finset.univ.image
        (((DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).δ i (DifferentialGeometry.Topology.SimplicialComplex.orderedSimplexOfFace K s hs hn).1).val.obj) =
      s.erase (s.orderEmbOfFin hn i) := by
  classical
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨j, hj⟩
    change s.orderEmbOfFin hn (i.succAbove j) = v at hj
    refine ⟨?_, ?_⟩
    · intro hv
      have heq : i.succAbove j = i := by
        apply (s.orderEmbOfFin hn).injective
        exact hj.trans hv
      exact Fin.succAbove_ne i j heq
    · rw [← hj]
      exact Finset.orderEmbOfFin_mem s hn _
  · rintro ⟨hvi, hvs⟩
    have hvRange : v ∈ Set.range (s.orderEmbOfFin hn) := by
      rw [Finset.range_orderEmbOfFin]
      exact hvs
    obtain ⟨j, hj⟩ := hvRange
    have hji : j ≠ i := by
      intro hji
      apply hvi
      rw [← hj, hji]
    obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hji
    refine ⟨q, ?_⟩
    change s.orderEmbOfFin hn (i.succAbove q) = v
    rw [hq, hj]

def orderedFaceErase (K : PreAbstractSimplicialComplex ι) {n : ℕ}
    (s : {s : Finset ι // s ∈ K ∧ s.card = n + 2}) (i : Fin (n + 2)) :
    {t : Finset ι // t ∈ K ∧ t.card = n + 1} := by
  let v := s.1.orderEmbOfFin s.2.2 i
  have hv : v ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2.2 i
  refine ⟨s.1.erase v, ?_, ?_⟩
  · exact (K.isRelLowerSet_faces s.2.1).2 (Finset.erase_subset v s.1)
      (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv, s.2.2]; omega))
  · rw [Finset.card_erase_of_mem hv, s.2.2]
    omega

theorem orderedSimplicialSet_nonDegenerate_delta (K : PreAbstractSimplicialComplex ι)
    {n : ℕ} (x : (DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).nonDegenerate (n + 1)) (i : Fin (n + 2)) :
    (DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).δ i x.1 ∈ (DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).nonDegenerate n := by
  let _ : (DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).Nonsingular := by
    unfold DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet
    infer_instance
  exact SSet.nonDegenerate_δ x.2 i

theorem orderedNondegenerateFaceEquiv_delta (K : PreAbstractSimplicialComplex ι)
    {n : ℕ} (s : {s : Finset ι // s ∈ K ∧ s.card = n + 2}) (i : Fin (n + 2)) :
    DifferentialGeometry.Topology.SimplicialComplex.orderedNondegenerateFaceEquiv K n
        ⟨(DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K).δ i (DifferentialGeometry.Topology.SimplicialComplex.orderedSimplexOfFace K s.1 s.2.1 s.2.2).1,
          orderedSimplicialSet_nonDegenerate_delta K
            (DifferentialGeometry.Topology.SimplicialComplex.orderedSimplexOfFace K s.1 s.2.1 s.2.2) i⟩ =
      orderedFaceErase K s i := by
  apply Subtype.ext
  exact vertices_delta_orderedSimplexOfFace K s.1 s.2.1 s.2.2 i

theorem orderedNormalizedBoundary_single (K : PreAbstractSimplicialComplex ι)
    [Finite K.faces] (n : ℕ)
    (s : {s : Finset ι // s ∈ K ∧ s.card = n + 2}) :
    orderedNormalizedBoundary (k := k) K n (Pi.single s 1) =
      ∑ i : Fin (n + 2), (-1 : k) ^ i.1 • Pi.single (orderedFaceErase K s i) 1 := by
  classical
  let X := DifferentialGeometry.Topology.SimplicialComplex.orderedSimplicialSet K
  let x := DifferentialGeometry.Topology.SimplicialComplex.orderedSimplexOfFace K s.1 s.2.1 s.2.2
  let C := X.normalizedChainComplex (ModuleCat.of k k)
  let eTop := orderedNormalizedChainEquiv (k := k) K (n + 1)
  have hinput : eTop.symm (Pi.single s 1) =
      (X.ιNormalizedChainComplex (R := ModuleCat.of k k) x.1).hom 1 := by
    apply eTop.injective
    simp only [eTop, LinearEquiv.apply_symm_apply]
    exact (orderedNormalizedChainEquiv_generator (k := k) K (n + 1) s).symm
  change orderedNormalizedChainEquiv (k := k) K n
      ((C.d (n + 1) n).hom (eTop.symm (Pi.single s 1))) = _
  rw [hinput]
  have hd := X.ιNormalizedChainComplex_d (R := ModuleCat.of k k) x.1
  have hd1 := congr($(hd) (1 : k))
  change (C.d (n + 1) n).hom
      ((X.ιNormalizedChainComplex (R := ModuleCat.of k k) x.1).hom 1) = _ at hd1
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul,
    LinearMap.smul_apply] at hd1
  rw [hd1, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_zsmul]
  rw [orderedNormalizedChainEquiv_ι (k := k) K n
    ⟨X.δ i x.1, orderedSimplicialSet_nonDegenerate_delta K x i⟩]
  rw [orderedNondegenerateFaceEquiv_delta K s i]
  rw [← Int.cast_smul_eq_zsmul k]
  simp

end DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u
variable {E : Type u}

theorem incidenceIndex_orderEmbOfFin (r : LinearOrder E) (s : Finset E)
    {n : ℕ} (hn : s.card = n) (i : Fin n) :
    Homology.incidenceIndex r s (s.orderEmbOfFin hn i) = i := by
  let _ := r
  classical
  have hfilter : s.filter (fun w => w < s.orderEmbOfFin hn i) =
      (Finset.Iio i).image (s.orderEmbOfFin hn) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro ⟨hws, hwi⟩
      have hwRange : w ∈ Set.range (s.orderEmbOfFin hn) := by
        rw [Finset.range_orderEmbOfFin]
        exact hws
      obtain ⟨j, rfl⟩ := hwRange
      exact ⟨j, (s.orderEmbOfFin hn).lt_iff_lt.mp hwi, rfl⟩
    · rintro ⟨j, hji, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s hn j, (s.orderEmbOfFin hn).lt_iff_lt.mpr hji⟩
  rw [Homology.incidenceIndex, hfilter, Finset.card_image_of_injective _
    (s.orderEmbOfFin hn).injective, Fin.card_Iio]

theorem incidenceSign_orderEmbOfFin (r : LinearOrder E) (s : Finset E)
    {n : ℕ} (hn : s.card = n) (i : Fin n) :
    Homology.incidenceSign r s (s.orderEmbOfFin hn i) = (-1 : ℤ) ^ i.1 := by
  let _ := r
  rw [Homology.incidenceSign, incidenceIndex_orderEmbOfFin r s hn i]

end DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u
variable {k ι : Type u} [Field k] [LinearOrder ι]

theorem orderedNormalizedBoundary_single_apply (K : PreAbstractSimplicialComplex ι)
    [Finite K.faces] (n : ℕ)
    (s : {s : Finset ι // s ∈ K ∧ s.card = n + 2})
    (t : {t : Finset ι // t ∈ K ∧ t.card = n + 1}) :
    orderedNormalizedBoundary (k := k) K n (Pi.single s 1) t =
      (DifferentialGeometry.Topology.Homology.simplexBoundaryCoefficient
        (inferInstance : LinearOrder ι) s.1 t.1 : k) := by
  classical
  let f : ι → k := fun v =>
    if s.1.erase v = t.1 then
      (DifferentialGeometry.Topology.Homology.incidenceSign
        (inferInstance : LinearOrder ι) s.1 v : k)
    else 0
  calc
    orderedNormalizedBoundary (k := k) K n (Pi.single s 1) t =
        (∑ i : Fin (n + 2), (-1 : k) ^ i.1 • Pi.single (orderedFaceErase K s i) 1) t :=
      congrFun (orderedNormalizedBoundary_single (k := k) K n s) t
    _ = ∑ i : Fin (n + 2), f ((s.1.orderIsoOfFin s.2.2) i) := by
      simp only [Finset.sum_apply, Pi.smul_apply]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hst : orderedFaceErase K s i = t
      · subst t
        rw [Pi.single_eq_same]
        simp [f, orderedFaceErase,
          DifferentialGeometry.Topology.PiecewiseLinear.incidenceSign_orderEmbOfFin]
      · have hv : s.1.erase (s.1.orderEmbOfFin s.2.2 i) ≠ t.1 := by
          intro hv
          apply hst
          apply Subtype.ext
          exact hv
        rw [Pi.single_eq_of_ne (fun h => hst h.symm)]
        simp [f, hv]
    _ = ∑ v : s.1, f v :=
      (s.1.orderIsoOfFin s.2.2).toEquiv.sum_comp (fun v : s.1 => f v)
    _ = ∑ v ∈ s.1, if s.1.erase v = t.1 then
          (DifferentialGeometry.Topology.Homology.incidenceSign
            (inferInstance : LinearOrder ι) s.1 v : k) else 0 := by
      change (∑ v : s.1, f v) = ∑ v ∈ s.1, f v
      simpa only using Finset.sum_coe_sort s.1 f
    _ = _ := by
      rw [DifferentialGeometry.Topology.Homology.simplexBoundaryCoefficient]
      push_cast
      rfl

theorem orderedNormalizedBoundary_apply (K : PreAbstractSimplicialComplex ι)
    [Finite K.faces] (n : ℕ)
    (c : {s : Finset ι // s ∈ K ∧ s.card = n + 2} → k)
    (t : {t : Finset ι // t ∈ K ∧ t.card = n + 1}) :
    orderedNormalizedBoundary (k := k) K n c t =
      ∑ᶠ s, c s *
        (DifferentialGeometry.Topology.Homology.simplexBoundaryCoefficient
          (inferInstance : LinearOrder ι) s.1 t.1 : k) := by
  classical
  let _ : Finite {s : Finset ι // s ∈ K ∧ s.card = n + 2} :=
    Finite.of_injective
      (fun s => (⟨s.1, s.2.1⟩ : K.faces))
      (fun _ _ h => Subtype.ext (congrArg (fun x : K.faces => x.1) h))
  let _ : Fintype {s : Finset ι // s ∈ K ∧ s.card = n + 2} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hdecomp : c = ∑ s, Pi.single s (c s) := by
    ext s
    simpa only [Finset.sum_apply] using (Fintype.sum_pi_single s c).symm
  calc
    orderedNormalizedBoundary (k := k) K n c t =
        orderedNormalizedBoundary (k := k) K n (∑ s, Pi.single s (c s)) t :=
      congrArg (fun x => orderedNormalizedBoundary (k := k) K n x t) hdecomp
    _ = ∑ s, orderedNormalizedBoundary (k := k) K n (Pi.single s (c s)) t := by
      rw [map_sum, Finset.sum_apply]
    _ = ∑ s, c s *
        (DifferentialGeometry.Topology.Homology.simplexBoundaryCoefficient
          (inferInstance : LinearOrder ι) s.1 t.1 : k) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hsingle : Pi.single s (c s) = c s • Pi.single s (1 : k) := by
        ext u
        by_cases hsu : s = u <;> simp [hsu]
      rw [hsingle, map_smul, Pi.smul_apply,
        orderedNormalizedBoundary_single_apply]
      exact smul_eq_mul (c s) _

end DifferentialGeometry.Topology.PiecewiseLinear
end
end OrderedChainCoordinates

section HomologyCocycle

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private def zmodTwoOfBool : Bool → ZMod 2
  | false => 0
  | true => 1

private def boolOfZModTwo (x : ZMod 2) : Bool :=
  match x.val with
  | 0 => false
  | _ + 1 => true

private theorem zmodTwoOfBool_injective : Function.Injective zmodTwoOfBool := by
  intro a b
  cases a <;> cases b <;> simp [zmodTwoOfBool]

private theorem zmodTwoOfBool_boolOfZModTwo (x : ZMod 2) :
    zmodTwoOfBool (boolOfZModTwo x) = x := by
  fin_cases x
  · rfl
  · rfl

private theorem zmodTwoOfBool_xor (a b : Bool) :
    zmodTwoOfBool (Bool.xor a b) = zmodTwoOfBool a + zmodTwoOfBool b := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · change (0 : ZMod 2) = 2
    exact (ZMod.natCast_self 2).symm

private theorem exists_edgeFunctional_of_nontrivial_homology
    {k : Type} [Field k] (S : ShortComplex (ModuleCat k))
    [Nontrivial S.homology] :
    ∃ φ : Module.Dual k S.X₂,
      (∀ b : S.X₁, φ (S.f b) = 0) ∧
      ∃ z : LinearMap.ker S.g.hom, φ z.1 ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : S.homology)
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero k ha
  obtain ⟨z, hz⟩ := moduleHomologyClass_surjective S a
  let φZ : Module.Dual k (LinearMap.ker S.g.hom) :=
    ψ.comp (moduleHomologyClass S)
  let φ : Module.Dual k S.X₂ := Subspace.dualLift (LinearMap.ker S.g.hom) φZ
  refine ⟨φ, ?_, ?_⟩
  · intro b
    have hmem : S.f b ∈ LinearMap.ker S.g.hom := by
      change S.g (S.f b) = 0
      have h := congrArg (fun q : S.X₁ ⟶ S.X₃ => q b) S.zero
      change S.g (S.f b) = 0 at h
      exact h
    rw [show φ (S.f b) = φZ ⟨S.f b, hmem⟩ from Subspace.dualLift_of_mem hmem]
    have hz0 : moduleHomologyClass S ⟨S.f b, hmem⟩ = 0 :=
      (moduleHomologyClass_eq_zero_iff S _).2 ⟨b, rfl⟩
    simp [φZ, hz0]
  · refine ⟨z, ?_⟩
    rw [show φ z.1 = φZ z from Subspace.dualLift_of_subtype z]
    simpa [φZ, hz] using hψ

private theorem simplexBoundaryCoefficient_mod_two
    {E : Type} (r : LinearOrder E) {s t : Finset E}
    (hcard : t.card + 1 = s.card) :
    (Homology.simplexBoundaryCoefficient r s t : ZMod 2) = if t ⊆ s then 1 else 0 := by
  classical
  by_cases hts : t ⊆ s
  · rw [ite_eq_left hts]
    rcases simplexBoundaryCoefficient_eq_one_or_neg_one r hts hcard with h | h
    · simp [h]
    · rw [h]
      simpa only [Int.cast_neg, Int.cast_one] using
        ZMod.neg_eq_self_mod_two (1 : ZMod 2)
  · rw [ite_eq_right hts]
    have hzero : Homology.simplexBoundaryCoefficient r s t = 0 := by
      rw [Homology.simplexBoundaryCoefficient]
      apply Finset.sum_eq_zero
      intro v hv
      have hne : s.erase v ≠ t := by
        intro h
        apply hts
        rw [← h]
        exact Finset.erase_subset v s
      simp [hne]
    simp [hzero]

private theorem eq_pair_or_pair_or_pair_of_card_two_subset_triple
    {E : Type} [DecidableEq E] {s : Finset E} {a b c : E}
    (hs : s.card = 2) (hsub : s ⊆ {a, b, c}) :
    s = {a, b} ∨ s = {b, c} ∨ s = {a, c} := by
  classical
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
  have hx : x = a ∨ x = b ∨ x = c := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub (by simp)
  have hy : y = a ∨ y = b ∨ y = c := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub (by simp)
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp_all [Finset.pair_comm]

private noncomputable def pairChain
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E)
    (a b : E) :
    {s : Finset E // s ∈ K.faces ∧ s.card = 2} → ZMod 2 :=
  by
    classical
    exact if h : {a, b} ∈ K.faces ∧ ({a, b} : Finset E).card = 2 then
      Pi.single ⟨{a, b}, h⟩ 1
    else 0

private theorem pairChain_self
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E)
    (a : E) : pairChain K a a = 0 := by
  simp [pairChain]

private theorem pairChain_symm
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E)
    (a b : E) : pairChain K a b = pairChain K b a := by
  unfold pairChain
  rw [Finset.pair_comm a b]

private theorem pairChain_of_face
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E)
    {a b : E} (hab : {a, b} ∈ K.faces) (hne : a ≠ b) :
    pairChain K a b = Pi.single ⟨{a, b}, hab, Finset.card_pair hne⟩ 1 := by
  simp [pairChain, hab, Finset.card_pair hne]

private theorem orderedNormalizedBoundary_triangle_mod_two
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {a b c : E} (habc : {a, b, c} ∈ K.faces)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    PiecewiseLinear.orderedNormalizedBoundary (k := ZMod 2)
        K.toPreAbstractSimplicialComplex 1
        (Pi.single ⟨{a, b, c}, habc, by simp [hab, hbc, hac]⟩ 1) =
      pairChain K a b + pairChain K b c + pairChain K a c := by
  classical
  have habFace : {a, b} ∈ K.faces :=
    K.down_closed habc (by simp) (by simp)
  have hbcFace : {b, c} ∈ K.faces :=
    K.down_closed habc (by simp) (by simp)
  have hacFace : {a, c} ∈ K.faces :=
    K.down_closed habc (by simp) (by simp)
  let eab : {s : Finset E // s ∈ K.faces ∧ s.card = 2} :=
    ⟨{a, b}, habFace, Finset.card_pair hab⟩
  let ebc : {s : Finset E // s ∈ K.faces ∧ s.card = 2} :=
    ⟨{b, c}, hbcFace, Finset.card_pair hbc⟩
  let eac : {s : Finset E // s ∈ K.faces ∧ s.card = 2} :=
    ⟨{a, c}, hacFace, Finset.card_pair hac⟩
  have eabNeEbc : eab ≠ ebc := by
    intro h
    have hsets := congrArg (fun e : {s : Finset E // s ∈ K.faces ∧ s.card = 2} => e.1) h
    change ({a, b} : Finset E) = {b, c} at hsets
    have haMem : a ∈ ({b, c} : Finset E) := by
      rw [← hsets]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at haMem
    exact haMem.elim hab hac
  have eabNeEac : eab ≠ eac := by
    intro h
    have hsets := congrArg (fun e : {s : Finset E // s ∈ K.faces ∧ s.card = 2} => e.1) h
    change ({a, b} : Finset E) = {a, c} at hsets
    have hbMem : b ∈ ({a, c} : Finset E) := by
      rw [← hsets]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbMem
    exact hbMem.elim (Ne.symm hab) hbc
  have ebcNeEac : ebc ≠ eac := by
    intro h
    have hsets := congrArg (fun e : {s : Finset E // s ∈ K.faces ∧ s.card = 2} => e.1) h
    change ({b, c} : Finset E) = {a, c} at hsets
    have hbMem : b ∈ ({a, c} : Finset E) := by
      rw [← hsets]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbMem
    exact hbMem.elim (Ne.symm hab) hbc
  rw [show pairChain K a b = Pi.single eab 1 by
      simpa only [eab] using pairChain_of_face K habFace hab,
    show pairChain K b c = Pi.single ebc 1 by
      simpa only [ebc] using pairChain_of_face K hbcFace hbc,
    show pairChain K a c = Pi.single eac 1 by
      simpa only [eac] using pairChain_of_face K hacFace hac]
  funext t
  rw [PiecewiseLinear.orderedNormalizedBoundary_single_apply]
  rw [simplexBoundaryCoefficient_mod_two (hcard := by
    rw [t.2.2]
    dsimp
    simp [hab, hbc, hac])]
  by_cases hsub : t.1 ⊆ {a, b, c}
  · rw [ite_eq_left hsub]
    rcases eq_pair_or_pair_or_pair_of_card_two_subset_triple t.2.2 hsub with h | h | h
    · have ht : t = eab := Subtype.ext h
      subst t
      simp [eabNeEbc, eabNeEac]
    · have ht : t = ebc := Subtype.ext h
      subst t
      simp [eabNeEbc, ebcNeEac]
    · have ht : t = eac := Subtype.ext h
      subst t
      simp [eabNeEac, ebcNeEac]
  · rw [ite_eq_right hsub]
    have habNe : t ≠ eab := by
      intro h
      apply hsub
      rw [h]
      simp [eab]
    have hbcNe : t ≠ ebc := by
      intro h
      apply hsub
      rw [h]
      simp [ebc]
    have hacNe : t ≠ eac := by
      intro h
      apply hsub
      rw [h]
      simp [eac]
    simp [habNe, hbcNe, hacNe]

private def singletonVertex
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    {K : Geometry.SimplicialComplex ℝ E}
    (v : {s : Finset E // s ∈ K.faces ∧ s.card = 1}) : E :=
  v.1.min' (Finset.card_pos.mp (by rw [v.2.2]; decide))

private theorem singletonVertex_singleton
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    {K : Geometry.SimplicialComplex ℝ E}
    {a : E} (ha : {a} ∈ K.faces) :
    singletonVertex (K := K) ⟨{a}, ha, Finset.card_singleton a⟩ = a := by
  simp [singletonVertex]

private noncomputable def vertexFunctional
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (δ : E → Bool) :
    ({s : Finset E // s ∈ K.faces ∧ s.card = 1} → ZMod 2) →ₗ[ZMod 2] ZMod 2 := by
  let _ : Finite {s : Finset E // s ∈ K.faces ∧ s.card = 1} := Finite.of_injective
    (fun s => (⟨s.1, s.2.1⟩ : K.faces))
    (fun _ _ h => Subtype.ext (congrArg (fun x : K.faces => x.1) h))
  let _ : Fintype {s : Finset E // s ∈ K.faces ∧ s.card = 1} := Fintype.ofFinite _
  exact {
    toFun := fun x => ∑ v, zmodTwoOfBool (δ (singletonVertex v)) * x v
    map_add' := by
      intro x y
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      ring }

private theorem vertexFunctional_single
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (δ : E → Bool) (v : {s : Finset E // s ∈ K.faces ∧ s.card = 1}) :
    vertexFunctional K δ (Pi.single v 1) = zmodTwoOfBool (δ (singletonVertex v)) := by
  classical
  let _ : Finite {s : Finset E // s ∈ K.faces ∧ s.card = 1} := Finite.of_injective
    (fun s => (⟨s.1, s.2.1⟩ : K.faces))
    (fun _ _ h => Subtype.ext (congrArg (fun x : K.faces => x.1) h))
  let _ : Fintype {s : Finset E // s ∈ K.faces ∧ s.card = 1} := Fintype.ofFinite _
  change (∑ w, zmodTwoOfBool (δ (singletonVertex w)) *
      ((Pi.single v (1 : ZMod 2) :
        {s : Finset E // s ∈ K.faces ∧ s.card = 1} → ZMod 2) w)) =
    zmodTwoOfBool (δ (singletonVertex v))
  rw [Finset.sum_eq_single v]
  · simp
  · intro w hw hwv
    simp [Pi.single, hwv]
  · simp

private theorem eq_singleton_or_singleton_of_card_one_subset_pair
    {E : Type} [DecidableEq E] {s : Finset E} {a b : E}
    (hs : s.card = 1) (hsub : s ⊆ {a, b}) : s = {a} ∨ s = {b} := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hs
  subst s
  have hxmem : x = a ∨ x = b := by
    simpa only [Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton] using hsub
  rcases hxmem with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem orderedNormalizedBoundary_pair_mod_two
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {a b : E} (habFace : {a, b} ∈ K.faces) (hab : a ≠ b) :
    PiecewiseLinear.orderedNormalizedBoundary (k := ZMod 2)
        K.toPreAbstractSimplicialComplex 0
        (Pi.single ⟨{a, b}, habFace, Finset.card_pair hab⟩ 1) =
      Pi.single ⟨{a}, K.down_closed habFace (by simp) (by simp), Finset.card_singleton a⟩ 1 +
      Pi.single ⟨{b}, K.down_closed habFace (by simp) (by simp), Finset.card_singleton b⟩ 1 := by
  classical
  let va : {s : Finset E // s ∈ K.faces ∧ s.card = 1} :=
    ⟨{a}, K.down_closed habFace (by simp) (by simp), Finset.card_singleton a⟩
  let vb : {s : Finset E // s ∈ K.faces ∧ s.card = 1} :=
    ⟨{b}, K.down_closed habFace (by simp) (by simp), Finset.card_singleton b⟩
  have vaNeVb : va ≠ vb := by
    intro h
    have hsets := congrArg
      (fun v : {s : Finset E // s ∈ K.faces ∧ s.card = 1} => v.1) h
    change ({a} : Finset E) = {b} at hsets
    exact hab (Finset.singleton_inj.mp hsets)
  change PiecewiseLinear.orderedNormalizedBoundary (k := ZMod 2)
      K.toPreAbstractSimplicialComplex 0
      (Pi.single ⟨{a, b}, habFace, Finset.card_pair hab⟩ 1) =
    Pi.single va 1 + Pi.single vb 1
  funext t
  rw [PiecewiseLinear.orderedNormalizedBoundary_single_apply]
  rw [simplexBoundaryCoefficient_mod_two (hcard := by
    rw [t.2.2]
    dsimp
    simp [hab])]
  by_cases hsub : t.1 ⊆ {a, b}
  · rw [ite_eq_left hsub]
    rcases eq_singleton_or_singleton_of_card_one_subset_pair t.2.2 hsub with h | h
    · have ht : t = va := Subtype.ext h
      subst t
      simp [vaNeVb]
    · have ht : t = vb := Subtype.ext h
      subst t
      simp [vaNeVb]
  · rw [ite_eq_right hsub]
    have hva : t ≠ va := by
      intro h
      apply hsub
      rw [h]
      simp [va]
    have hvb : t ≠ vb := by
      intro h
      apply hsub
      rw [h]
      simp [vb]
    simp [hva, hvb]

namespace SimplicialBoolCocycle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem exists_not_isCoboundary_of_bettiNumber_one_pos
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hbettiPos : 0 < Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 1) :
    ∃ ε : SimplicialBoolCocycle K, ¬ ε.IsCoboundary := by
  let _ : LinearOrder E := linearOrderOfSTO WellOrderingRel
  let X := SimplicialComplex.orderedSimplicialSet K.toPreAbstractSimplicialComplex
  let R := ModuleCat.of (ZMod 2) (ZMod 2)
  let C := X.normalizedChainComplex R
  let e₀ := PiecewiseLinear.orderedNormalizedChainEquiv (k := ZMod 2)
    K.toPreAbstractSimplicialComplex 0
  let e₁ := PiecewiseLinear.orderedNormalizedChainEquiv (k := ZMod 2)
    K.toPreAbstractSimplicialComplex 1
  let e₂ := PiecewiseLinear.orderedNormalizedChainEquiv (k := ZMod 2)
    K.toPreAbstractSimplicialComplex 2
  have hnorm := (isoOfQuasiIsoAt (X.toNormalizedChainComplex R) 1).toLinearEquiv.finrank_eq
  change Module.finrank (ZMod 2) ((X.chainComplex R).homology 1) =
    Module.finrank (ZMod 2) (C.homology 1) at hnorm
  have hreal := (DifferentialGeometry.Topology.SimplicialSet.SSet.realizationHomologyIso R X 1).toLinearEquiv.finrank_eq
  let F := (singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj R
  let e : _root_.SSet.toTop.obj X ≅ TopCat.of K.space :=
    TopCat.isoOfHomeo (by simpa [X] using
      SimplicialComplex.geometricRealizationHomeomorphism K)
  have hhomeo := (F.mapIso e).toLinearEquiv.finrank_eq
  have hbetti : Module.finrank (ZMod 2) (C.homology 1) =
      Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 1 := by
    calc
      Module.finrank (ZMod 2) (C.homology 1) =
          Module.finrank (ZMod 2) ((X.chainComplex R).homology 1) := hnorm.symm
      _ = Module.finrank (ZMod 2)
          (((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj R).obj
            (_root_.SSet.toTop.obj X)) := hreal
      _ = Module.finrank (ZMod 2)
          (((singularHomologyFunctor (ModuleCat (ZMod 2)) 1).obj R).obj
            (TopCat.of K.space)) := by simpa [F, X] using hhomeo
      _ = Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 1 := rfl
  let _ : Nontrivial (C.homology 1) :=
    Module.nontrivial_of_finrank_pos (hbetti ▸ hbettiPos)
  let S := C.sc' 2 1 0
  let eh := C.homologyIsoSc' 2 1 0 (by simp) (by simp)
  let _ : Nontrivial S.homology := by
    change Nontrivial ((C.sc' 2 1 0).homology)
    exact eh.symm.toLinearEquiv.toEquiv.nontrivial
  obtain ⟨φ, hφBoundary, z, hφz⟩ :=
    exists_edgeFunctional_of_nontrivial_homology S
  let φC : Module.Dual (ZMod 2) (C.X 1) := φ
  have hφBoundaryC (b : C.X 2) : φC (C.d 2 1 b) = 0 := by
    exact hφBoundary b
  let zC : LinearMap.ker (C.d 1 0).hom := ⟨z.1, z.2⟩
  have hφzC : φC zC.1 ≠ 0 := hφz
  let ω : E → E → ZMod 2 := fun a b => φC (e₁.symm (pairChain K a b))
  let ε : SimplicialBoolCocycle K := {
    parity := fun a b => boolOfZModTwo (ω a b)
    symm := by
      intro a b _
      apply zmodTwoOfBool_injective
      rw [zmodTwoOfBool_boolOfZModTwo, zmodTwoOfBool_boolOfZModTwo]
      simp only [ω]
      rw [pairChain_symm K a b]
    self := by
      intro a _
      apply zmodTwoOfBool_injective
      rw [zmodTwoOfBool_boolOfZModTwo]
      change φC (e₁.symm (pairChain K a a)) = 0
      rw [pairChain_self K a]
      rw [map_zero e₁.symm]
      exact map_zero φC
    cocycle := by
      intro a b c habc
      apply zmodTwoOfBool_injective
      rw [zmodTwoOfBool_xor, zmodTwoOfBool_boolOfZModTwo,
        zmodTwoOfBool_boolOfZModTwo, zmodTwoOfBool_boolOfZModTwo]
      by_cases hab : a = b
      · subst b
        have haa : ω a a = 0 := by
          simp only [ω]
          rw [pairChain_self K a]
          rw [map_zero e₁.symm]
          exact map_zero φC
        rw [haa, zero_add]
      by_cases hbc : b = c
      · subst c
        have hbb : ω b b = 0 := by
          simp only [ω]
          rw [pairChain_self K b]
          rw [map_zero e₁.symm]
          exact map_zero φC
        rw [hbb, add_zero]
      by_cases hac : a = c
      · subst c
        rw [show ω b a = ω a b by simp only [ω]; rw [pairChain_symm K b a]]
        rw [show ω a a = 0 by
          simp only [ω]
          rw [pairChain_self K a]
          rw [map_zero e₁.symm]
          exact map_zero φC]
        exact CharTwo.add_self_eq_zero _
      have habcOrder : ({a, b, c} : Finset E) ∈ K.faces := by
        convert habc using 1
        ext x
        simp
      let q : {s : Finset E // s ∈ K.faces ∧ s.card = 3} :=
        ⟨{a, b, c}, habcOrder, by simp [hab, hbc, hac]⟩
      have hcoord := orderedNormalizedBoundary_triangle_mod_two K habcOrder hab hbc hac
      have hchain : C.d 2 1 (e₂.symm (Pi.single q 1)) =
          e₁.symm (pairChain K a b + pairChain K b c + pairChain K a c) := by
        apply e₁.injective
        rw [e₁.apply_symm_apply]
        simpa [PiecewiseLinear.orderedNormalizedBoundary, C, X, e₁, e₂, q] using hcoord
      have hzero := hφBoundaryC (e₂.symm (Pi.single q 1))
      rw [hchain] at hzero
      simp only [map_add] at hzero
      change (ω a b + ω b c) + ω a c = 0 at hzero
      have hneg : ω a b + ω b c = -(ω a c) :=
        eq_neg_of_add_eq_zero_left hzero
      simpa only [ZMod.neg_eq_self_mod_two] using hneg }
  refine ⟨ε, ?_⟩
  intro hε
  obtain ⟨δ, hδ⟩ := hε
  let gCoord := vertexFunctional K δ
  let g : Module.Dual (ZMod 2) (C.X 0) := gCoord.comp e₀.toLinearMap
  have hbasis (s : {s : Finset E // s ∈ K.faces ∧ s.card = 2}) :
      φC (e₁.symm (Pi.single s 1)) =
        g (C.d 1 0 (e₁.symm (Pi.single s 1))) := by
    rcases s with ⟨s, hsFace, hsCard⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hsCard
    have hsCardEq : hsCard = Finset.card_pair hab := Subsingleton.elim _ _
    cases hsCardEq
    have hδBool : ε.parity a b = Bool.xor (δ a) (δ b) := hδ a b (by
      convert hsFace using 1
      ext x
      simp)
    change boolOfZModTwo (ω a b) = Bool.xor (δ a) (δ b) at hδBool
    have hδZ := congrArg zmodTwoOfBool hδBool
    rw [zmodTwoOfBool_boolOfZModTwo, zmodTwoOfBool_xor] at hδZ
    have haFace : {a} ∈ K.faces := K.down_closed hsFace (by simp) (by simp)
    have hbFace : {b} ∈ K.faces := K.down_closed hsFace (by simp) (by simp)
    have hcoord := orderedNormalizedBoundary_pair_mod_two K hsFace hab
    have hdcoord : e₀ (C.d 1 0
          (e₁.symm (Pi.single ⟨{a, b}, hsFace, Finset.card_pair hab⟩ 1))) =
        Pi.single
            ⟨{a}, haFace, Finset.card_singleton a⟩ 1 +
          Pi.single
            ⟨{b}, hbFace, Finset.card_singleton b⟩ 1 := by
      simpa [PiecewiseLinear.orderedNormalizedBoundary, C, X, e₀, e₁] using hcoord
    dsimp only [g, LinearMap.comp_apply]
    change _ = gCoord (e₀ (C.d 1 0
      (e₁.symm (Pi.single ⟨{a, b}, hsFace, Finset.card_pair hab⟩ 1))))
    rw [hdcoord, map_add, vertexFunctional_single, vertexFunctional_single,
      singletonVertex_singleton (K := K) haFace,
      singletonVertex_singleton (K := K) hbFace]
    rw [← pairChain_of_face K hsFace hab]
    simpa only [ω] using hδZ
  have hall (x : C.X 1) : φC x = g (C.d 1 0 x) := by
    let _ : Finite {s : Finset E // s ∈ K.faces ∧ s.card = 2} := Finite.of_injective
      (fun s => (⟨s.1, s.2.1⟩ : K.faces))
      (fun _ _ h => Subtype.ext (congrArg (fun y : K.faces => y.1) h))
    let _ : Fintype {s : Finset E // s ∈ K.faces ∧ s.card = 2} := Fintype.ofFinite _
    have hx : x = ∑ s, (e₁ x s) • e₁.symm (Pi.single s 1) := by
      apply e₁.injective
      rw [map_sum]
      funext t
      simp only [map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      symm
      convert Fintype.sum_pi_single t (e₁ x) using 1
      apply Finset.sum_congr rfl
      intro s hs
      by_cases hst : s = t <;> simp [hst]
    rw [hx]
    rw [map_sum φC, map_sum (C.d 1 0).hom, map_sum g]
    simp only [map_smul]
    apply Finset.sum_congr rfl
    intro s hs
    exact congrArg ((e₁ x s) • ·) (hbasis s)
  have hcycle := hall zC.1
  rw [show C.d 1 0 zC.1 = 0 from zC.2, map_zero] at hcycle
  exact hφzC hcycle

end SimplicialBoolCocycle

end DifferentialGeometry.Topology.PiecewiseLinear
end
end HomologyCocycle

section RelativeRegularNeighborhoodDoubleCover

set_option autoImplicit false
noncomputable section

open Set Bundle Topology DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Core

variable {M : Type u} [TopologicalSpace M] [T2Space M]

theorem exists_double_cover_core
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [ConnectedSpace K.space]
    (ε : SimplicialBoolCocycle K) (hε : ¬ ε.IsCoboundary)
    {Nb : Set M} (e : K.space ≃ₜ Nb)
    {f : C(closedDisk, M)} (hLN : range f ⊆ Nb) {R : M → M} (hRmaps : MapsTo R Nb (range f))
    {H : unitInterval × M → M} (hHc : ContinuousOn H (univ ×ˢ Nb))
    (hH0 : ∀ x ∈ Nb, H (0, x) = x) (hH1 : ∀ x ∈ Nb, H (1, x) = R x)
    (hHfix : ∀ t, ∀ x ∈ range f, H (t, x) = x) (hHmaps : ∀ t, MapsTo (fun x => H (t, x)) Nb Nb)
    {O : Set M} (hO : IsOpen O) (hNO : Nb ⊆ O) {G : unitInterval × M → M}
    (hGc : ContinuousOn G (univ ×ˢ O)) (hG0 : ∀ x ∈ O, G (0, x) = x)
    (hG1 : ∀ x ∈ O, G (1, x) ∈ Nb) (hGfix : ∀ t, ∀ x ∈ Nb, G (t, x) = x)
    (hGmaps : ∀ t, MapsTo (fun x => G (t, x)) O O) :
    ∃ (X' : Type u) (_ : TopologicalSpace X') (p : X' → M) (τ : X' → X') (f' : C(closedDisk, X')),
      T2Space X' ∧ Continuous p ∧ range p = O ∧ IsCoveringMapOn p O ∧ ConnectedSpace X' ∧
      IsConnected O ∧ Continuous τ ∧ (∀ x, p (τ x) = p x) ∧ (∀ x, τ (τ x) = x) ∧
      (∀ x, τ x ≠ x) ∧ (∀ x y, p x = p y → y = x ∨ y = τ x) ∧
      IsConnected (p ⁻¹' range f) ∧ (∀ z, p (f' z) = f z) := by
  let _ : LocallyPathConnectedSpace closedDisk :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  exact DifferentialGeometry.Topology.Covering.exists_connected_double_cover_of_not_is_coboundary
    ε hε e hLN hRmaps hHc hH0 hH1 hHfix hHmaps hO hNO hGc hG0 hG1 hGfix hGmaps

theorem exists_homeomorph_of_presentation {N' : ℕ}
    {Ab : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N'))}
    (hAb : Ab.faces.Finite) {hb : EuclideanSpace ℝ (Fin N') → M}
    (hbc : ContinuousOn hb Ab.space) (hbi : InjOn hb Ab.space) {Nb : Set M}
    (hbN : hb '' Ab.space = Nb) : ∃ e : Ab.space ≃ₜ Nb, ∀ x, (e x : M) = hb x := by
  have : CompactSpace Ab.space := isCompact_iff_compactSpace.mp
    (hAb.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ)
  have hcont : Continuous fun x : Ab.space => hb x := hbc.domRestrict
  have hinj : Function.Injective fun x : Ab.space => hb x := fun x y hxy =>
    Subtype.ext (hbi x.2 y.2 hxy)
  have hrange : range (fun x : Ab.space => hb x) = Nb := by
    rw [← hbN]
    ext x
    simp
  exact ⟨(hcont.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hrange), fun _ => rfl⟩

theorem exists_double_cover_of_relRegularNbhd
    {N' : ℕ} {Ab : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N'))}
    (hAb : Ab.faces.Finite) {hb : EuclideanSpace ℝ (Fin N') → M}
    (hbc : ContinuousOn hb Ab.space) (hbi : InjOn hb Ab.space) {Nb : Set M}
    (hbN : hb '' Ab.space = Nb) (hNb : IsConnected Nb)
    (ε : SimplicialBoolCocycle Ab) (hε : ¬ ε.IsCoboundary)
    {f : C(closedDisk, M)} (hLN : range f ⊆ Nb) {R : M → M} (hRmaps : MapsTo R Nb (range f))
    {H : unitInterval × M → M} (hHc : ContinuousOn H (univ ×ˢ Nb))
    (hH0 : ∀ x ∈ Nb, H (0, x) = x) (hH1 : ∀ x ∈ Nb, H (1, x) = R x)
    (hHfix : ∀ t, ∀ x ∈ range f, H (t, x) = x) (hHmaps : ∀ t, MapsTo (fun x => H (t, x)) Nb Nb)
    {O : Set M} (hO : IsOpen O) (hNO : Nb ⊆ O) {G : unitInterval × M → M}
    (hGc : ContinuousOn G (univ ×ˢ O)) (hG0 : ∀ x ∈ O, G (0, x) = x)
    (hG1 : ∀ x ∈ O, G (1, x) ∈ Nb) (hGfix : ∀ t, ∀ x ∈ Nb, G (t, x) = x)
    (hGmaps : ∀ t, MapsTo (fun x => G (t, x)) O O) :
    ∃ (X' : Type u) (_ : TopologicalSpace X') (p : X' → M) (τ : X' → X') (f' : C(closedDisk, X')),
      T2Space X' ∧ Continuous p ∧ range p = O ∧ IsCoveringMapOn p O ∧ ConnectedSpace X' ∧
      IsConnected O ∧ Continuous τ ∧ (∀ x, p (τ x) = p x) ∧ (∀ x, τ (τ x) = x) ∧
      (∀ x, τ x ≠ x) ∧ (∀ x y, p x = p y → y = x ∨ y = τ x) ∧
      IsConnected (p ⁻¹' range f) ∧ (∀ z, p (f' z) = f z) := by
  have : Finite Ab.faces := hAb.to_subtype
  obtain ⟨e, -⟩ := exists_homeomorph_of_presentation hAb hbc hbi hbN
  have : ConnectedSpace Nb := isConnected_iff_connectedSpace.mp hNb
  have : ConnectedSpace Ab.space := e.symm.surjective.connectedSpace e.symm.continuous
  exact exists_double_cover_core ε hε e hLN hRmaps hHc hH0 hH1 hHfix hHmaps hO hNO hGc hG0 hG1
    hGfix hGmaps

end Core

section Betti

theorem exists_double_cover_of_relRegularNbhd_of_betti {M : Type} [TopologicalSpace M]
    [T2Space M] {Nb : Set M}
    (hpres : ∃ (N' : ℕ) (Ab : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N')))
      (hb : EuclideanSpace ℝ (Fin N') → M), Ab.faces.Finite ∧ ContinuousOn hb Ab.space ∧
      InjOn hb Ab.space ∧ hb '' Ab.space = Nb)
    (hNb : IsConnected Nb) (hbetti : 0 < Homology.bettiNumber (ZMod 2) (TopCat.of Nb) 1)
    {f : C(closedDisk, M)} (hLN : range f ⊆ Nb) {R : M → M} (hRmaps : MapsTo R Nb (range f))
    {H : unitInterval × M → M} (hHc : ContinuousOn H (univ ×ˢ Nb))
    (hH0 : ∀ x ∈ Nb, H (0, x) = x) (hH1 : ∀ x ∈ Nb, H (1, x) = R x)
    (hHfix : ∀ t, ∀ x ∈ range f, H (t, x) = x) (hHmaps : ∀ t, MapsTo (fun x => H (t, x)) Nb Nb)
    {O : Set M} (hO : IsOpen O) (hNO : Nb ⊆ O) {G : unitInterval × M → M}
    (hGc : ContinuousOn G (univ ×ˢ O)) (hG0 : ∀ x ∈ O, G (0, x) = x)
    (hG1 : ∀ x ∈ O, G (1, x) ∈ Nb) (hGfix : ∀ t, ∀ x ∈ Nb, G (t, x) = x)
    (hGmaps : ∀ t, MapsTo (fun x => G (t, x)) O O) :
    ∃ (X' : Type) (_ : TopologicalSpace X') (p : X' → M) (τ : X' → X') (f' : C(closedDisk, X')),
      T2Space X' ∧ Continuous p ∧ range p = O ∧ IsCoveringMapOn p O ∧ ConnectedSpace X' ∧
      IsConnected O ∧ Continuous τ ∧ (∀ x, p (τ x) = p x) ∧ (∀ x, τ (τ x) = x) ∧
      (∀ x, τ x ≠ x) ∧ (∀ x y, p x = p y → y = x ∨ y = τ x) ∧
      IsConnected (p ⁻¹' range f) ∧ (∀ z, p (f' z) = f z) := by
  obtain ⟨N', Ab, hb, hAb, hbc, hbi, hbN⟩ := hpres
  have : Finite Ab.faces := hAb.to_subtype
  obtain ⟨e, -⟩ := exists_homeomorph_of_presentation hAb hbc hbi hbN
  have : ConnectedSpace Nb := isConnected_iff_connectedSpace.mp hNb
  have : ConnectedSpace Ab.space := e.symm.surjective.connectedSpace e.symm.continuous
  have hpos : 0 < Homology.bettiNumber (ZMod 2) (TopCat.of Ab.space) 1 := by
    rw [Homology.bettiNumber_eq_of_homotopyEquiv (ZMod 2) (X := TopCat.of Ab.space)
      (Y := TopCat.of Nb) e.toHomotopyEquiv 1]
    exact hbetti
  obtain ⟨ε, hε⟩ := SimplicialBoolCocycle.exists_not_isCoboundary_of_bettiNumber_one_pos Ab hpos
  exact exists_double_cover_core ε hε e hLN hRmaps hHc hH0 hH1 hHfix hHmaps hO hNO hGc hG0 hG1
    hGfix hGmaps

end Betti

end DifferentialGeometry.Topology.PiecewiseLinear
end
end RelativeRegularNeighborhoodDoubleCover
