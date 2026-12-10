module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.Hessian
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.WeightedComposition

public section


set_option autoImplicit false

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates



variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace Real Q]

omit [FiniteDimensional Real E] in
theorem invVelocitySum_contDiff
    {ι : Type*} [Fintype ι]
    {U : Set Q} {V : Set (E × E)}
    {e : OpenPartialHomeomorph (E × E) (E × E)}
    {mu : Q → ι → Real} {xi : Q → ι → E} {ctr : Q → E}
    (he : ContDiffOn Real (∞ : WithTop ℕ∞)
      (e.symm : E × E → E × E) V)
    (hmu : ContDiffOn Real (∞ : WithTop ℕ∞) mu U)
    (hxi : ContDiffOn Real (∞ : WithTop ℕ∞) xi U)
    (hctr : ContDiffOn Real (∞ : WithTop ℕ∞) ctr U)
    (hmap : ∀ z, z ∈ U → ∀ i, (ctr z, xi z i) ∈ V) :
    ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun z => invVelocitySum e (mu z) (xi z) (ctr z)) U := by
  classical
  simp only [invVelocitySum]
  refine ContDiffOn.sum fun i _ => ?_
  exact (contDiffOn_pi.mp hmu i).smul
    (he.snd.comp (hctr.prodMk (contDiffOn_pi.mp hxi i)) (fun z hz => hmap z hz i))

theorem invVelocitySum_convergence
    {ι : Type*} [Fintype ι]
    {U : Set Q} (hU : IsOpen U)
    {V : Set (E × E)} (hV : IsOpen V)
    {e : Nat → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    {mu : Nat → Q → ι → Real} {muInf : Q → ι → Real}
    {xi : Nat → Q → ι → E} {xiInf : Q → ι → E}
    {ctr : Nat → Q → E} {ctrInf : Q → E}
    (he : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts V
      (fun n ↦ ((e n).symm : E × E → E × E)) eInf.symm)
    (hmu : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U mu muInf)
    (hxi : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U xi xiInf)
    (hctr : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U ctr ctrInf)
    (hec : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞)
      ((e n).symm : E × E → E × E) V)
    (heInfC : ContDiffOn Real (∞ : WithTop ℕ∞)
      (eInf.symm : E × E → E × E) V)
    (hmuc : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞) (mu n) U)
    (hmuInfC : ContDiffOn Real (∞ : WithTop ℕ∞) muInf U)
    (hxic : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞) (xi n) U)
    (hxiInfC : ContDiffOn Real (∞ : WithTop ℕ∞) xiInf U)
    (hctrC : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞) (ctr n) U)
    (hctrInfC : ContDiffOn Real (∞ : WithTop ℕ∞) ctrInf U)
    (hmap : ∀ n z, z ∈ U → ∀ i, (ctr n z, xi n z i) ∈ V)
    (hmapInf : ∀ z, z ∈ U → ∀ i, (ctrInf z, xiInf z i) ∈ V) :
    Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
      (fun n z ↦ invVelocitySum (e n) (mu n z) (xi n z) (ctr n z))
      (fun z ↦ invVelocitySum eInf (muInf z) (xiInf z) (ctrInf z)) := by
  classical
  have hsummand : ∀ i,
      Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
        (fun n z ↦ mu n z i • ((e n).symm (ctr n z, xi n z i)).2)
        (fun z ↦ muInf z i • (eInf.symm (ctrInf z, xiInf z i)).2) := by
    intro i
    have hmui : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
        (fun n z ↦ mu n z i) (fun z ↦ muInf z i) :=
      Analysis.Calculus.MapConvergence.mapCInfConvergence_clm hU
        (ContinuousLinearMap.proj i : (ι → Real) →L[Real] Real)
        hmu hmuc hmuInfC
    have hxii : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
        (fun n z ↦ xi n z i) (fun z ↦ xiInf z i) :=
      Analysis.Calculus.MapConvergence.mapCInfConvergence_clm hU
        (ContinuousLinearMap.proj i : (ι → E) →L[Real] E)
        hxi hxic hxiInfC
    have hpair : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
        (fun n z ↦ (ctr n z, xi n z i))
        (fun z ↦ (ctrInf z, xiInf z i)) :=
      Analysis.Calculus.MapConvergence.mapCInfConvergence_prodMk hU hctr hxii hctrC hctrInfC
        (fun n ↦ contDiffOn_pi.mp (hxic n) i)
        (contDiffOn_pi.mp hxiInfC i)
    have hpairC : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞)
        (fun z ↦ (ctr n z, xi n z i)) U :=
      fun n ↦ (hctrC n).prodMk (contDiffOn_pi.mp (hxic n) i)
    have hpairInfC : ContDiffOn Real (∞ : WithTop ℕ∞)
        (fun z ↦ (ctrInf z, xiInf z i)) U :=
      hctrInfC.prodMk (contDiffOn_pi.mp hxiInfC i)
    have hvel : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts V
        (fun n p ↦ ((e n).symm p).2) (fun p ↦ (eInf.symm p).2) :=
      Analysis.Calculus.MapConvergence.mapCInfConvergence_clm hV (ContinuousLinearMap.snd Real E E) he hec heInfC
    have hsingle := Analysis.Calculus.MapConvergence.mapCInfConvergenceOnCompacts_smul_comp hU hV hpair hvel hmui
      hpairC hpairInfC (fun n => (hec n).snd) heInfC.snd
      (fun n => contDiffOn_pi.mp (hmuc n) i) (contDiffOn_pi.mp hmuInfC i)
      (fun n z hz => hmap n z hz i) (fun z hz => hmapInf z hz i)
    simpa only using hsingle
  have hsummandC : ∀ i n, ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun z ↦ mu n z i • ((e n).symm (ctr n z, xi n z i)).2) U := by
    intro i n
    exact (contDiffOn_pi.mp (hmuc n) i).smul
      (((hec n).comp
        ((hctrC n).prodMk (contDiffOn_pi.mp (hxic n) i))
        (fun z hz ↦ hmap n z hz i)).snd)
  have hsummandInfC : ∀ i, ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun z ↦ muInf z i • (eInf.symm (ctrInf z, xiInf z i)).2) U := by
    intro i
    exact (contDiffOn_pi.mp hmuInfC i).smul
      ((heInfC.comp
        (hctrInfC.prodMk (contDiffOn_pi.mp hxiInfC i))
        (fun z hz ↦ hmapInf z hz i)).snd)
  have hpi := Analysis.Calculus.MapConvergence.mapCInfConvergence_pi hU hsummand hsummandC hsummandInfC
  let Lsum : (ι → E) →L[Real] E :=
    ∑ i : ι, ContinuousLinearMap.proj i
  have hpiC : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun z i ↦ mu n z i • ((e n).symm (ctr n z, xi n z i)).2) U :=
    fun n ↦ contDiffOn_pi.mpr fun i ↦ hsummandC i n
  have hpiInfC : ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun z i ↦ muInf z i • (eInf.symm (ctrInf z, xiInf z i)).2) U :=
    contDiffOn_pi.mpr hsummandInfC
  have hsum := Analysis.Calculus.MapConvergence.mapCInfConvergence_clm hU Lsum hpi hpiC hpiInfC
  simpa only [invVelocitySum, Lsum, sum_apply,
    ContinuousLinearMap.proj_apply] using hsum

theorem invVelocityConfiguration_convergence
    {ι : Type*} [Fintype ι]
    {U : Set Q} (hU : IsOpen U)
    {V : Set (E × E)} (hV : IsOpen V)
    {e : Nat → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    {configuration : Nat → Q → (ι → Real) × (ι → E)}
    {configurationInf : Q → (ι → Real) × (ι → E)}
    {ctr : Nat → Q → E} {ctrInf : Q → E}
    (he : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts V
      (fun n ↦ ((e n).symm : E × E → E × E)) eInf.symm)
    (hcfg : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U configuration configurationInf)
    (hctr : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U ctr ctrInf)
    (hec : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞)
      ((e n).symm : E × E → E × E) V)
    (heInfC : ContDiffOn Real (∞ : WithTop ℕ∞)
      (eInf.symm : E × E → E × E) V)
    (hcfgC : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞) (configuration n) U)
    (hcfgInfC : ContDiffOn Real (∞ : WithTop ℕ∞) configurationInf U)
    (hctrC : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞) (ctr n) U)
    (hctrInfC : ContDiffOn Real (∞ : WithTop ℕ∞) ctrInf U)
    (hmap : ∀ n z, z ∈ U → ∀ i, (ctr n z, (configuration n z).2 i) ∈ V)
    (hmapInf : ∀ z, z ∈ U → ∀ i, (ctrInf z, (configurationInf z).2 i) ∈ V) :
    Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
      (fun n z ↦ invVelocitySum (e n) (configuration n z).1 (configuration n z).2 (ctr n z))
      (fun z ↦ invVelocitySum eInf (configurationInf z).1 (configurationInf z).2 (ctrInf z)) := by
  have hmu : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
      (fun n z ↦ (configuration n z).1) (fun z ↦ (configurationInf z).1) :=
    Analysis.Calculus.MapConvergence.mapCInfConvergence_clm hU
      (ContinuousLinearMap.fst Real (ι → Real) (ι → E))
      hcfg hcfgC hcfgInfC
  have hxi : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
      (fun n z ↦ (configuration n z).2) (fun z ↦ (configurationInf z).2) :=
    Analysis.Calculus.MapConvergence.mapCInfConvergence_clm hU
      (ContinuousLinearMap.snd Real (ι → Real) (ι → E))
      hcfg hcfgC hcfgInfC
  exact invVelocitySum_convergence hU hV he hmu hxi hctr hec heInfC
    (fun n ↦ (hcfgC n).fst) hcfgInfC.fst
    (fun n ↦ (hcfgC n).snd) hcfgInfC.snd
    hctrC hctrInfC hmap hmapInf

theorem invVelocityConfiguration_tail
    {ι : Type*} [Fintype ι]
    {U : Set Q} (hU : IsOpen U)
    {V : Set (E × E)} (hV : IsOpen V)
    {e : Nat → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    {configuration : Nat → Q → (ι → Real) × (ι → E)}
    {configurationInf : Q → (ι → Real) × (ι → E)}
    {ctr : Nat → Q → E} {ctrInf : Q → E}
    (he : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts V
      (fun n ↦ ((e n).symm : E × E → E × E)) eInf.symm)
    (hcfg : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U configuration configurationInf)
    (hctr : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U ctr ctrInf)
    (hec : ∀ᶠ n in atTop, ContDiffOn Real (∞ : WithTop ℕ∞)
      ((e n).symm : E × E → E × E) V)
    (heInfC : ContDiffOn Real (∞ : WithTop ℕ∞)
      (eInf.symm : E × E → E × E) V)
    (hcfgC : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞) (configuration n) U)
    (hcfgInfC : ContDiffOn Real (∞ : WithTop ℕ∞) configurationInf U)
    (hctrC : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞) (ctr n) U)
    (hctrInfC : ContDiffOn Real (∞ : WithTop ℕ∞) ctrInf U)
    (hmap : ∀ᶠ n in atTop,
      ∀ z, z ∈ U → ∀ i, (ctr n z, (configuration n z).2 i) ∈ V)
    (hmapInf : ∀ z, z ∈ U → ∀ i,
      (ctrInf z, (configurationInf z).2 i) ∈ V) :
    Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U
      (fun n z ↦ invVelocitySum (e n) (configuration n z).1 (configuration n z).2 (ctr n z))
      (fun z ↦ invVelocitySum eInf (configurationInf z).1 (configurationInf z).2 (ctrInf z)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hec.and hmap)
  let e' : Nat → OpenPartialHomeomorph (E × E) (E × E) := fun n ↦
    if N ≤ n then e n else eInf
  let configuration' : Nat → Q → (ι → Real) × (ι → E) := fun n ↦
    if N ≤ n then configuration n else configurationInf
  let ctr' : Nat → Q → E := fun n ↦
    if N ≤ n then ctr n else ctrInf
  have he' : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts V
      (fun n ↦ ((e' n).symm : E × E → E × E)) eInf.symm := by
    apply he.congr_eventually hV
    · filter_upwards [eventually_ge_atTop N] with n hn
      intro z hz
      simp only [e', ite_eq_left hn]
    · intro z hz
      rfl
  have hcfg' : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U configuration' configurationInf := by
    apply hcfg.congr_eventually hU
    · filter_upwards [eventually_ge_atTop N] with n hn
      intro z hz
      simp only [configuration', ite_eq_left hn]
    · intro z hz
      rfl
  have hctr' : Analysis.Calculus.MapConvergence.MapCInfConvergenceOnCompacts U ctr' ctrInf := by
    apply hctr.congr_eventually hU
    · filter_upwards [eventually_ge_atTop N] with n hn
      intro z hz
      simp only [ctr', ite_eq_left hn]
    · intro z hz
      rfl
  have hec' : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞)
      ((e' n).symm : E × E → E × E) V := by
    intro n
    by_cases hn : N ≤ n
    · simpa only [e', ite_eq_left hn] using (hN n hn).1
    · simpa only [e', ite_eq_right hn] using heInfC
  have hcfgC' : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞) (configuration' n) U := by
    intro n
    by_cases hn : N ≤ n
    · simpa only [configuration', ite_eq_left hn] using hcfgC n
    · simpa only [configuration', ite_eq_right hn] using hcfgInfC
  have hctrC' : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞) (ctr' n) U := by
    intro n
    by_cases hn : N ≤ n
    · simpa only [ctr', ite_eq_left hn] using hctrC n
    · simpa only [ctr', ite_eq_right hn] using hctrInfC
  have hmap' : ∀ n z, z ∈ U → ∀ i,
      (ctr' n z, (configuration' n z).2 i) ∈ V := by
    intro n z hz i
    by_cases hn : N ≤ n
    · simpa only [ctr', configuration', ite_eq_left hn] using (hN n hn).2 z hz i
    · simpa only [ctr', configuration', ite_eq_right hn] using hmapInf z hz i
  have hfilled := invVelocityConfiguration_convergence hU hV he' hcfg' hctr' hec' heInfC
    hcfgC' hcfgInfC hctrC' hctrInfC hmap' hmapInf
  apply hfilled.congr_eventually hU
  · filter_upwards [eventually_ge_atTop N] with n hn
    intro z hz
    simp only [e', configuration', ctr', ite_eq_left hn]
  · intro z hz
    rfl



end DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates
