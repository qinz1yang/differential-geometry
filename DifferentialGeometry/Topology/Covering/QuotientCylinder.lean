module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Group.Quotient

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Topology

instance (priority := 1000) instVAddZMultiplesRealProd :
    VAdd (AddSubgroup.zmultiples (1 : ℝ)) (ℝ × ℝ) where
  vadd g p := (p.1 + (g : ℝ), p.2)

@[simp] theorem instVAddZMultiplesRealProd_def
    (g : AddSubgroup.zmultiples (1 : ℝ)) (p : ℝ × ℝ) :
    g +ᵥ p = (p.1 + (g : ℝ), p.2) := rfl

instance instAddActionZMultiplesRealProd :
    AddAction (AddSubgroup.zmultiples (1 : ℝ)) (ℝ × ℝ) where
  vadd g p := (p.1 + (g : ℝ), p.2)
  zero_vadd p := by
    change (p.1 + ((0 : AddSubgroup.zmultiples (1 : ℝ)) : ℝ), p.2) = p
    ext <;> simp
  add_vadd g h p := by
    change (p.1 + ((g + h : AddSubgroup.zmultiples (1 : ℝ)) : ℝ), p.2) =
      ((p.1 + (h : ℝ)) + (g : ℝ), p.2)
    rw [AddSubgroup.coe_add]
    ring_nf

instance instContinuousConstVAddZMultiplesRealProd :
    ContinuousConstVAdd (AddSubgroup.zmultiples (1 : ℝ)) (ℝ × ℝ) where
  continuous_const_vadd g := by
    apply Continuous.prodMk
    · exact continuous_fst.add continuous_const
    · exact continuous_snd

noncomputable def quotientRealProdZHomeomorphAddCircleProd :
    Quotient (AddAction.orbitRel (AddSubgroup.zmultiples (1 : ℝ)) (ℝ × ℝ)) ≃ₜ
      AddCircle (1 : ℝ) × ℝ := by
  let f : Quotient (AddAction.orbitRel (AddSubgroup.zmultiples (1 : ℝ)) (ℝ × ℝ)) →
      AddCircle (1 : ℝ) × ℝ :=
    Quotient.lift (fun p : ℝ × ℝ => ((p.1 : AddCircle (1 : ℝ)), p.2)) (by
      intro a b hab
      obtain ⟨g, hg⟩ := AddAction.mem_orbit_iff.mp (AddAction.orbitRel_apply.mp hab)
      change ((a.1 : AddCircle (1 : ℝ)), a.2) = ((b.1 : AddCircle (1 : ℝ)), b.2)
      simp only [instVAddZMultiplesRealProd_def] at hg
      have h1 : a.1 = b.1 + (g : ℝ) := (Prod.ext_iff.mp hg).1.symm
      have h2 : a.2 = b.2 := (Prod.ext_iff.mp hg).2.symm
      have hg0 : ((g : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp g.2
        have hn' : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 := by
          rw [show (n : ℝ) = (n : ℤ) • (1 : ℝ) by rw [zsmul_eq_mul, mul_one]]
          rw [AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
        rw [← hn]
        simpa [zsmul_eq_mul] using hn' 
      rw [h1, h2, AddCircle.coe_add, hg0, add_zero])
  have hf_cont : Continuous f := by
    apply Continuous.quotient_lift
    fun_prop
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn with
      | _ a =>
        induction b using Quotient.inductionOn with
        | _ b =>
          apply Quotient.sound
          change AddAction.orbitRel (AddSubgroup.zmultiples (1 : ℝ)) (ℝ × ℝ) a b
          rw [AddAction.orbitRel_apply, AddAction.mem_orbit_iff]
          change ((a.1 : AddCircle (1 : ℝ)), a.2) = ((b.1 : AddCircle (1 : ℝ)), b.2) at hab
          have h1 : (a.1 : AddCircle (1 : ℝ)) = (b.1 : AddCircle (1 : ℝ)) :=
            congrArg Prod.fst hab
          have h2 : a.2 = b.2 := congrArg (fun p : AddCircle (1 : ℝ) × ℝ => p.2) hab
          have hdiff : ((a.1 - b.1 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
            rw [AddCircle.coe_sub, h1, sub_self]
          obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hdiff
          refine ⟨⟨a.1 - b.1, ?_⟩, ?_⟩
          · rw [AddSubgroup.mem_zmultiples_iff]
            exact ⟨n, hn⟩
          · change (b.1 + (a.1 - b.1), b.2) = a
            ext
            · ring
            · exact h2.symm
    · rintro ⟨c, h⟩
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective c
      exact ⟨Quotient.mk _ (t, h), rfl⟩
  have hf_open : IsOpenMap f := by
    have hq : IsOpenQuotientMap
        (Quotient.mk (AddAction.orbitRel (AddSubgroup.zmultiples (1 : ℝ)) (ℝ × ℝ))) :=
      AddAction.isOpenQuotientMap_quotientMk
    refine hq.isOpenMap_iff.mpr ?_
    have hcomp : f ∘ Quotient.mk (AddAction.orbitRel (AddSubgroup.zmultiples (1 : ℝ))
        (ℝ × ℝ)) = fun p : ℝ × ℝ => ((p.1 : AddCircle (1 : ℝ)), p.2) := rfl
    rw [hcomp]
    exact (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ))).prodMap
      IsOpenMap.id
  exact (Equiv.ofBijective f hf_bij).toHomeomorphOfContinuousOpen hf_cont hf_open

@[simp] theorem quotientRealProdZHomeomorphAddCircleProd_mk (t h : ℝ) :
    quotientRealProdZHomeomorphAddCircleProd
        (Quotient.mk (AddAction.orbitRel (AddSubgroup.zmultiples (1 : ℝ)) (ℝ × ℝ)) (t, h)) =
      ((t : AddCircle (1 : ℝ)), h) := rfl

end DifferentialGeometry.Topology
