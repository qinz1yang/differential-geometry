/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Basic
public import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv
public import DifferentialGeometry.Topology.VanKampen.FullGroupoid

public section

open Set
open scoped ContinuousMap

namespace DifferentialGeometry.Topology

theorem fundamentalGroup_mapOfEq_leftInverse
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (r : C(Y, X)) (hr : Function.LeftInverse r f) (x₀ : X) :
    Function.LeftInverse (FundamentalGroup.mapOfEq r (hr x₀))
      (FundamentalGroup.map f x₀) := by
  intro p
  obtain ⟨q⟩ := p
  rw [FundamentalGroup.mapOfEq_apply]
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient x₀ x₀ at q
  induction q using Path.Homotopic.Quotient.ind with
  | mk p =>
    change Path.Homotopic.Quotient.mk
      (((p.map f.continuous).map r.continuous).cast (hr x₀).symm (hr x₀).symm) =
        Path.Homotopic.Quotient.mk p
    congr 1
    ext t
    exact hr (p t)

theorem injective_fundamentalGroup_map_of_leftInverse
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (r : C(Y, X)) (hr : Function.LeftInverse r f) (x₀ : X) :
    Function.Injective (FundamentalGroup.map f x₀) :=
  (fundamentalGroup_mapOfEq_leftInverse f r hr x₀).injective

theorem bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : Y ≃ₕ X) (f : C(X, Y)) (hf : Function.LeftInverse e f) (x : X) :
    Function.Bijective (FundamentalGroup.map f x) := by
  have hi := fundamentalGroup_mapOfEq_leftInverse f e.toFun hf x
  have he := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv e (f x) x (hf x)
  refine ⟨injective_fundamentalGroup_map_of_leftInverse f e.toFun hf x, ?_⟩
  intro a
  exact ⟨FundamentalGroup.mapOfEq e.toFun (hf x) a, he.1 (hi _)⟩

private noncomputable def clopenRetract {M : Type*} [TopologicalSpace M] (S : Set M) (hS : IsClopen S)
    (x : S) : C(M, S) := by
  classical
  refine ⟨fun y => ⟨if y ∈ S then y else (x : M), ?_⟩, ?_⟩
  · split_ifs with hy
    exacts [hy, x.2]
  · refine Continuous.subtype_mk (Continuous.if (fun a ha => ?_) continuous_id
      continuous_const) _
    rw [show {y : M | y ∈ S} = S from rfl, hS.frontier_eq] at ha
    exact ha.elim

private theorem clopenRetract_apply_of_mem {M : Type*} [TopologicalSpace M] (S : Set M)
    (hS : IsClopen S) (x : S) (y : M) (hy : y ∈ S) :
    (clopenRetract S hS x y : M) = y := by
  simp [clopenRetract, hy]

theorem injective_fundamentalGroup_map_subsetToAmbient_of_isClopen
    {M : Type*} [TopologicalSpace M] (S : Set M) (hS : IsClopen S) (x : S) :
    Function.Injective (FundamentalGroup.map (VanKampen.subsetToAmbient S) x) :=
  injective_fundamentalGroup_map_of_leftInverse (VanKampen.subsetToAmbient S)
    (clopenRetract S hS x)
    (fun z => Subtype.ext (clopenRetract_apply_of_mem S hS x _ z.2)) x

theorem isSimplyConnected_preimage_of_contractible {B : Type*} [TopologicalSpace B] {ε : B → ℂ}
    (hε : _root_.Topology.IsEmbedding ε) {T M : Set ℂ} (hM : range ε = M)
    (hT : (T ∩ M).Nonempty → ContractibleSpace ↥(T ∩ M)) (hne : (ε ⁻¹' T).Nonempty) :
    IsSimplyConnected (ε ⁻¹' T) := by
  have h1 : ε '' (ε ⁻¹' T) = T ∩ M := by rw [image_preimage_eq_inter_range, hM]
  have h2 : (T ∩ M).Nonempty := by
    rw [← h1]
    exact hne.image ε
  have h3 : ContractibleSpace ↥(ε '' (ε ⁻¹' T)) := by
    rw [h1]
    exact hT h2
  have : ContractibleSpace ↥(ε ⁻¹' T) := (hε.homeomorphImage (ε ⁻¹' T)).contractibleSpace
  exact SimplyConnectedSpace.ofContractible ↥(ε ⁻¹' T)

theorem surjective_fundamentalGroup_map_of_clopen_retract
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Z, Y)) (r : C(Y, Z)) (hr : Function.LeftInverse r i)
    (S : Set Y) (hS : IsClopen S) (hiS : ∀ y ∈ S, i (r y) = y) (z : Z) (hz : i z ∈ S) :
    Function.Surjective (FundamentalGroup.map i z) := by
  intro γ
  refine ⟨FundamentalGroup.mapOfEq r (hr z) γ, ?_⟩
  obtain ⟨q⟩ := γ
  change Path.Homotopic.Quotient (i z) (i z) at q
  induction q using Path.Homotopic.Quotient.ind with
  | mk p =>
    have hpS : ∀ s, p s ∈ S := by
      have hcl : IsClopen (p ⁻¹' S) := hS.preimage p.continuous
      have h0 : (0 : unitInterval) ∈ p ⁻¹' S := by
        change p 0 ∈ S
        rw [Path.source]
        exact hz
      have huniv := hcl.eq_univ ⟨0, h0⟩
      intro s
      have hs : s ∈ p ⁻¹' S := huniv ▸ Set.mem_univ s
      exact hs
    rw [FundamentalGroup.mapOfEq_apply]
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.mk
      (((p.map r.continuous).cast (hr z).symm (hr z).symm).map i.continuous) =
        Path.Homotopic.Quotient.mk p
    congr 1
    ext s
    exact hiS _ (hpS s)

theorem bijective_fundamentalGroup_map_of_clopen_retract
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Z, Y)) (r : C(Y, Z)) (hr : Function.LeftInverse r i)
    (S : Set Y) (hS : IsClopen S) (hiS : ∀ y ∈ S, i (r y) = y) (z : Z) (hz : i z ∈ S) :
    Function.Bijective (FundamentalGroup.map i z) :=
  ⟨injective_fundamentalGroup_map_of_leftInverse i r hr z,
    surjective_fundamentalGroup_map_of_clopen_retract i r hr S hS hiS z hz⟩

end DifferentialGeometry.Topology
