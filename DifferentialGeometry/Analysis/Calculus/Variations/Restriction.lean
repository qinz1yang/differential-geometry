module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.Ring.Basic
public import Batteries.Tactic.Lint.Frontend
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Linarith.Frontend

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.Calculus

variable {X : Type*}

theorem isMinOn_subinterval_of_isMinOn
    {F : (Real → X) → Real → Real → Real}
    {Adm : (Real → X) → Real → Real → Prop}
    {gamma : Real → X} {a b c d : Real}
    (hsub : ∀ {eta : Real → X} {s t u v : Real},
      Adm eta s v → s ≤ t → t ≤ u → u ≤ v → Adm eta t u)
    (hadd : ∀ {eta : Real → X} {s t u : Real},
      Adm eta s u → s ≤ t → t ≤ u → F eta s t + F eta t u = F eta s u)
    (hpiece : ∀ {eta delta : Real → X} {s e : Real}, a ≤ s → s ≤ e →
      Adm eta a s → Adm delta s e → eta s = delta s →
        Adm (piecewise (Iic s) eta delta) a e)
    (hcongr : ∀ {eta delta : Real → X} {s t : Real},
      EqOn eta delta (uIoo s t) → F eta s t = F delta s t)
    (hmin : ∀ delta : Real → X, Adm delta a b → delta a = gamma a →
      delta b = gamma b → F gamma a b ≤ F delta a b)
    (hgamma : Adm gamma a b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    ∀ delta : Real → X, Adm delta c d → delta c = gamma c →
      delta d = gamma d → F gamma c d ≤ F delta c d := by
  classical
  intro delta hdelta hdeltaC hdeltaD
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  have hgammaAC : Adm gamma a c := hsub hgamma le_rfl hac (hcd.trans hdb)
  have hgammaAD : Adm gamma a d := hsub hgamma le_rfl (hac.trans hcd) hdb
  have hgammaCD : Adm gamma c d := hsub hgamma hac hcd hdb
  have hgammaDB : Adm gamma d b := hsub hgamma (hac.trans hcd) hdb le_rfl
  let beta : Real → X := piecewise (Iic c) gamma delta
  have hbetaLeft (r : Real) (hr : r ≤ c) : beta r = gamma r :=
    piecewise_eq_of_mem (Iic c) gamma delta hr
  have hbetaRight (r : Real) (hr : c ≤ r) : beta r = delta r := by
    rcases hr.eq_or_lt with hr | hr
    · subst r
      exact (hbetaLeft c le_rfl).trans hdeltaC.symm
    · exact piecewise_eq_of_notMem (Iic c) gamma delta (not_le.mpr hr)
  have hbeta : Adm beta a d :=
    hpiece hac hcd hgammaAC hdelta hdeltaC.symm
  let eta : Real → X := piecewise (Iic d) beta gamma
  have heta : Adm eta a b :=
    hpiece (hac.trans hcd) hdb hbeta hgammaDB ((hbetaRight d hcd).trans hdeltaD)
  have hleft : EqOn eta gamma (Icc a c) := by
    intro r hr
    exact (piecewise_eq_of_mem (Iic d) beta gamma
      (hr.2.trans hcd)).trans (hbetaLeft r hr.2)
  have hmiddle : EqOn eta delta (Icc c d) := by
    intro r hr
    exact (piecewise_eq_of_mem (Iic d) beta gamma hr.2).trans
      (hbetaRight r hr.1)
  have hright : EqOn eta gamma (Icc d b) := by
    intro r hr
    rcases hr.1.eq_or_lt with heq | hlt
    · subst r
      exact (hmiddle ⟨hcd, le_rfl⟩).trans hdeltaD
    · exact piecewise_eq_of_notMem (Iic d) beta gamma (not_le.mpr hlt)
  have hleftU : EqOn eta gamma (uIoo a c) := by
    intro r hr
    rw [uIoo_of_le hac] at hr
    exact hleft ⟨hr.1.le, hr.2.le⟩
  have hmiddleU : EqOn eta delta (uIoo c d) := by
    intro r hr
    rw [uIoo_of_le hcd] at hr
    exact hmiddle ⟨hr.1.le, hr.2.le⟩
  have hrightU : EqOn eta gamma (uIoo d b) := by
    intro r hr
    rw [uIoo_of_le hdb] at hr
    exact hright ⟨hr.1.le, hr.2.le⟩
  have hwhole : F gamma a b ≤ F eta a b :=
    hmin eta heta (hleft ⟨le_rfl, hac⟩) (hright ⟨hdb, le_rfl⟩)
  have hetaAC : Adm eta a c := hsub heta le_rfl hac (hcd.trans hdb)
  have hetaCD : Adm eta c d := hsub heta hac hcd hdb
  have hetaAD : Adm eta a d := hsub heta le_rfl (hac.trans hcd) hdb
  have hetaDB : Adm eta d b := hsub heta (hac.trans hcd) hdb le_rfl
  have hgammaAD_split : F gamma a d = F gamma a c + F gamma c d :=
    (hadd (eta := gamma) (s := a) (u := d) (t := c)
      hgammaAD hac hcd).symm
  have hgammaSplit : F gamma a b = F gamma a d + F gamma d b :=
    (hadd (eta := gamma) (s := a) (u := b) (t := d)
      hgamma (hac.trans hcd) hdb).symm
  have hetaAD_split : F eta a d = F eta a c + F eta c d :=
    (hadd (eta := eta) (s := a) (u := d) (t := c)
      hetaAD hac hcd).symm
  have hetaSplit : F eta a b = F eta a d + F eta d b :=
    (hadd (eta := eta) (s := a) (u := b) (t := d)
      heta (hac.trans hcd) hdb).symm
  rw [hgammaSplit, hgammaAD_split, hetaSplit, hetaAD_split,
    hcongr hleftU, hcongr hmiddleU, hcongr hrightU] at hwhole
  linarith

end DifferentialGeometry.Analysis.Calculus

end
