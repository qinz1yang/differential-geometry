module

public import Mathlib.Algebra.Field.ZMod
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryHomology
public import DifferentialGeometry.Topology.Homology.LocalOrientationClassGeneratorCriterion
public import DifferentialGeometry.Topology.ThreeManifold.Homology
public import Mathlib.Tactic
import all Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
import all Mathlib.Algebra.Category.ModuleCat.Colimits
import all Mathlib.Algebra.Category.ModuleCat.Products
import all Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import all DifferentialGeometry.Topology.Homology.SimplicialChain
import all DifferentialGeometry.Topology.SimplicialComplex.OrderedSimplicialSet
import all DifferentialGeometry.Topology.PiecewiseLinear.PLSimplicialHomologyTopology

public section

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Homology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem orderedNormalizedBoundary_modTwoTopChain
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {m : ℕ}
    (hK : Topology.PiecewiseLinear.IsCombinatorialManifold (m + 1) K) :
    let _ := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
    DifferentialGeometry.Topology.PiecewiseLinear.orderedNormalizedBoundary (k := ZMod 2)
      K.toPreAbstractSimplicialComplex m
      (fun _ : {s : Finset E // s ∈ K.faces ∧ s.card = m + 2} => (1 : ZMod 2)) = 0 := by
  dsimp
  let r := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
  let _ := r
  ext t
  change DifferentialGeometry.Topology.PiecewiseLinear.orderedNormalizedBoundary (k := ZMod 2)
    K.toPreAbstractSimplicialComplex m (fun _ => 1) t = 0
  rw [Topology.PiecewiseLinear.orderedNormalizedBoundary_apply_eq_sum_faceCofaces r K m
    (fun _ : Finset E => (1 : ZMod 2)) t]
  have htwo := hK.card_faceCofaces_eq_two K t.2.1 t.2.2
  calc
    _ = ∑ _s ∈ Topology.PiecewiseLinear.faceCofaces K t.1 (m + 2), (1 : ZMod 2) := by
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨hsK, hscard, hts⟩ :=
        (Topology.PiecewiseLinear.mem_faceCofaces K).mp hs
      rcases Topology.PiecewiseLinear.simplexBoundaryCoefficient_eq_one_or_neg_one r hts
        (by omega) with h | h
      · simp [h]
      · simp [h]
    _ = 0 := by simpa [htwo] using ZMod.natCast_self 2

open Classical in
theorem modTwoTopChain_ne_zero
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {m : ℕ}
    (hK : Topology.PiecewiseLinear.IsCombinatorialManifold (m + 1) K)
    (hne : K.space.Nonempty) :
    (fun _ : {s : Finset E // s ∈ K.faces ∧ s.card = m + 2} => (1 : ZMod 2)) ≠ 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨s, hs, -⟩ := K.mem_space_iff.mp hx
  obtain ⟨t, ht, -, htcard⟩ :=
    Topology.PiecewiseLinear.IsCombinatorialManifold.exists_face_superset_card_eq K hK hs
  intro hzero
  have hz := congrFun hzero ⟨t, ht, htcard⟩
  simp at hz

open Classical in
theorem bettiNumber_top_pos_mod_two
    [FiniteDimensional ℝ E] {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : Topology.PiecewiseLinear.IsCombinatorialManifold n K)
    (hconn : IsConnected K.space) :
    0 < bettiNumber (ZMod 2) (TopCat.of K.space) n := by
  cases n with
  | zero =>
      rw [Topology.PiecewiseLinear.bettiNumber_zero_of_isConnected (K := K) (ZMod 2) hconn]
      norm_num
  | succ m =>
      let r := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
      let _ := r
      let X := Topology.SimplicialComplex.orderedSimplicialSet K.toPreAbstractSimplicialComplex
      let R := ModuleCat.of (ZMod 2) (ZMod 2)
      let C := X.normalizedChainComplex R
      let eTop := DifferentialGeometry.Topology.PiecewiseLinear.orderedNormalizedChainEquiv (k := ZMod 2)
        K.toPreAbstractSimplicialComplex (m + 1)
      let ePrev := DifferentialGeometry.Topology.PiecewiseLinear.orderedNormalizedChainEquiv (k := ZMod 2)
        K.toPreAbstractSimplicialComplex m
      let z := eTop.symm
        (fun _ : {s : Finset E // s ∈ K.faces ∧ s.card = m + 2} => (1 : ZMod 2))
      let _ : FiniteDimensional (ZMod 2) (C.X (m + 1)) :=
        DifferentialGeometry.Topology.SimplicialSet.SSet.finiteDimensional_normalizedChainComplex_X X R (m + 1)
      let _ : FiniteDimensional (ZMod 2) (C.sc' (m + 2) (m + 1) m).X₂ := by
        change FiniteDimensional (ZMod 2) (C.X (m + 1))
        infer_instance
      have hzcycle : C.d (m + 1) m z = 0 := by
        apply ePrev.injective
        simpa [DifferentialGeometry.Topology.PiecewiseLinear.orderedNormalizedBoundary, X, C, ePrev, eTop, z]
          using orderedNormalizedBoundary_modTwoTopChain (m := m) K hK
      have hzne : z ≠ 0 := by
        intro hz
        have h : (fun _ : {s : Finset E // s ∈ K.faces ∧ s.card = m + 2} =>
            (1 : ZMod 2)) = 0 := by
          simpa [z] using congrArg eTop hz
        exact modTwoTopChain_ne_zero (m := m) K hK hconn.nonempty h
      let zker : LinearMap.ker (C.d (m + 1) m).hom := ⟨z, hzcycle⟩
      have hzneKer : zker ≠ 0 := by
        intro hz
        apply hzne
        exact congrArg Subtype.val hz
      have hkerPos : 0 < Module.finrank (ZMod 2) (LinearMap.ker (C.d (m + 1) m).hom) :=
        (Module.finrank_pos_iff_exists_ne_zero (R := ZMod 2)).mpr ⟨zker, hzneKer⟩
      let _ : X.HasDimensionLT (m + 2) :=
        Topology.SimplicialComplex.orderedSimplicialSet_hasDimensionLT
          K.toPreAbstractSimplicialComplex (m + 2) (fun s hs => hK.card_le K hs)
      let _ : Subsingleton (C.X (m + 2)) := ModuleCat.subsingleton_of_isZero
        (X.isZero_normalizedChainComplex_X_of_hasDimensionLT R (m + 2) (m + 2))
      have hd : (C.d (m + 2) (m + 1)).hom = 0 := by
        ext x
        rw [show x = 0 from Subsingleton.elim _ _, map_zero]
        rfl
      have hker := DifferentialGeometry.Topology.PiecewiseLinear.finrank_ker_eq_homology_add_range
        (C.sc' (m + 2) (m + 1) m)
      have hhomPos : 0 < Module.finrank (ZMod 2) (C.homology (m + 1)) := by
        change Module.finrank (ZMod 2) (LinearMap.ker (C.d (m + 1) m).hom) =
          Module.finrank (ZMod 2) (C.sc' (m + 2) (m + 1) m).homology +
            Module.finrank (ZMod 2) (LinearMap.range (C.d (m + 2) (m + 1)).hom) at hker
        have hsc := (CategoryTheory.ShortComplex.homologyMapIso
          (C.isoSc' (m + 2) (m + 1) m (by simp) (by simp))).toLinearEquiv.finrank_eq
        change Module.finrank (ZMod 2) (C.homology (m + 1)) =
          Module.finrank (ZMod 2) (C.sc' (m + 2) (m + 1) m).homology at hsc
        rw [hd, LinearMap.range_zero, finrank_bot, add_zero, ← hsc] at hker
        omega
      have hnorm := (isoOfQuasiIsoAt (X.toNormalizedChainComplex R) (m + 1)).toLinearEquiv.finrank_eq
      change Module.finrank (ZMod 2) ((X.chainComplex R).homology (m + 1)) =
        Module.finrank (ZMod 2) (C.homology (m + 1)) at hnorm
      have hreal := (DifferentialGeometry.Topology.SimplicialSet.SSet.realizationHomologyIso R X (m + 1)).toLinearEquiv.finrank_eq
      let F := (singularHomologyFunctor (ModuleCat (ZMod 2)) (m + 1)).obj R
      let e : _root_.SSet.toTop.obj X ≅ TopCat.of K.space :=
        TopCat.isoOfHomeo (by simpa [X] using
          Topology.SimplicialComplex.geometricRealizationHomeomorphism K)
      have hhomeo := (F.mapIso e).toLinearEquiv.finrank_eq
      change 0 < Module.finrank (ZMod 2)
        (((singularHomologyFunctor (ModuleCat (ZMod 2)) (m + 1)).obj R).obj
          (TopCat.of K.space))
      calc
        0 < Module.finrank (ZMod 2) (C.homology (m + 1)) := hhomPos
        _ = Module.finrank (ZMod 2) ((X.chainComplex R).homology (m + 1)) := hnorm.symm
        _ = Module.finrank (ZMod 2)
            (((singularHomologyFunctor (ModuleCat (ZMod 2)) (m + 1)).obj R).obj
              (_root_.SSet.toTop.obj X)) := hreal
        _ = Module.finrank (ZMod 2)
            (((singularHomologyFunctor (ModuleCat (ZMod 2)) (m + 1)).obj R).obj
              (TopCat.of K.space)) := by simpa [F, X] using hhomeo


section FundamentalClassCriterion

universe u

open scoped _root_.Manifold ContDiff

open _root_.DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]

private theorem bijective_of_surjective_linearMap_int_of_nonempty_linearEquiv_int
    {A : Type*} [AddCommGroup A] [Module ℤ A] (h : Nonempty (A ≃ₗ[ℤ] ℤ))
    (ψ : A →ₗ[ℤ] ℤ) (hψ : Function.Surjective ψ) : Function.Bijective ψ := by
  classical
  obtain ⟨e⟩ := h
  obtain ⟨a, ha⟩ := hψ 1
  have hform : ∀ n : ℤ, ψ (e.symm n) = n * ψ (e.symm 1) := by
    intro n
    have hn : e.symm n = n • e.symm 1 := by
      rw [← map_zsmul]
      simp
    rw [hn, map_zsmul, smul_eq_mul]
  have hka : e a * ψ (e.symm 1) = 1 := by
    have ha' : a = (e a) • e.symm 1 := by
      have h := congrArg e.symm (show e a = (e a) • (1 : ℤ) from by simp)
      rw [map_zsmul, e.symm_apply_apply] at h
      exact h
    have h := congrArg ψ ha'
    rw [map_zsmul, smul_eq_mul, ha] at h
    exact h.symm
  have hunit : ψ (e.symm 1) = 1 ∨ ψ (e.symm 1) = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact hka)
  have hk0 : ψ (e.symm 1) ≠ 0 := by
    rcases hunit with h | h <;> rw [h] <;> norm_num
  have hkk : ψ (e.symm 1) * ψ (e.symm 1) = 1 := by
    rcases hunit with h | h <;> rw [h] <;> norm_num
  refine ⟨fun x y hxy => ?_, fun b => ⟨b • e.symm (ψ (e.symm 1)), ?_⟩⟩
  · have h0 : ψ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hxy' : x - y = e.symm (e (x - y)) := (e.symm_apply_apply (x - y)).symm
    rw [hxy', hform] at h0
    have hz : e (x - y) = 0 := (mul_eq_zero.mp h0).resolve_right hk0
    rw [hz, map_zero] at hxy'
    exact sub_eq_zero.mp hxy'
  · rw [map_zsmul, hform, smul_eq_mul, hkk, mul_one]

theorem exists_unique_fundamentalClass_of_exists_of_localOrientationClass_generator_of_nonempty_linearEquiv_int
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M)
    (hexists : ∃ z : IntegralHomology M 3, ∀ y : M,
      absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y)
    (hlocal : Function.Bijective (fun k : ℤ => k • localOrientationClass o x))
    (hcyclic : Nonempty (IntegralHomology M 3 ≃ₗ[ℤ] ℤ)) :
    ∃! z : IntegralHomology M 3, ∀ y : M,
      absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y := by
  classical
  obtain ⟨z, hz⟩ := hexists
  obtain ⟨φ, hφc, hφa⟩ :=
    (bijective_zsmul_iff_exists_dualBasis (localOrientationClass o x)).mp hlocal
  have hz' : (absoluteToRelative M ({x}ᶜ) 3).hom z = localOrientationClass o x := hz x
  have hAsurj : Function.Surjective ((absoluteToRelative M ({x}ᶜ) 3).hom) := by
    intro w
    refine ⟨(φ w) • z, ?_⟩
    rw [map_zsmul, hz']
    exact (hφa w).symm
  have hφsurj : Function.Surjective φ := by
    intro n
    refine ⟨n • localOrientationClass o x, ?_⟩
    rw [map_zsmul, hφc, smul_eq_mul, mul_one]
  have hsurj : Function.Surjective
      (φ.comp (absoluteToRelative M ({x}ᶜ) 3).hom) := by
    intro n
    obtain ⟨w, hw⟩ := hφsurj n
    obtain ⟨a, ha⟩ := hAsurj w
    exact ⟨a, by rw [LinearMap.comp_apply, ha, hw]⟩
  have hinj : Function.Injective (absoluteToRelative M ({x}ᶜ) 3) := by
    intro a b hab
    refine (bijective_of_surjective_linearMap_int_of_nonempty_linearEquiv_int hcyclic
      (φ.comp (absoluteToRelative M ({x}ᶜ) 3).hom) hsurj).1 ?_
    simpa using congrArg φ hab
  exact ThreeManifold.exists_unique_fundamentalClass_of_exists o ⟨z, hz⟩ ⟨x, hinj⟩

end FundamentalClassCriterion

end DifferentialGeometry.Homology
