module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.Nondivergence.LowerOrder
public import DifferentialGeometry.Analysis.Schauder.Parabolic.Jet.Compactness
public import DifferentialGeometry.Analysis.Schauder.Parabolic.Jet.Convergence

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

open DifferentialGeometry.Analysis.Schauder

abbrev Nondivergence.SolutionCompactness.OperatorLimit.Euc (n : Type*) := EuclideanSpace Real n

variable {n F P : Type*} [Fintype n]
  [NormedAddCommGroup F] [NormedSpace Real F]

def parabolicNondivergenceJetOperator
    (a : n → n → P → Real) (b : n → P → Real) (c : P → Real)
    (u dtimeU : P → F) (du : P → Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] F)
    (d2u : P → Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] F) : P → F := by
  classical
  exact fun p ↦ dtimeU p - matrixLap (fun i j ↦ a i j p) (d2u p) -
    ((∑ i, b i p • du p (EuclideanSpace.basisFun n Real i)) + c p • u p)

theorem parabolicNondivergenceOperator_eq_jetOperator
    {Q : Set (ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n))} (hQ : IsOpen Q)
    (a : n → n → ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) → Real)
    (b : n → ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) → Real)
    (c : ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) → Real)
    (u dtimeU : ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) → F)
    (du : ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) → Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] F)
    (d2u : ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) → Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] F)
    (hrealize : ParabolicJetRealizesOn Q u dtimeU du d2u)
    {p : ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n)} (hp : p ∈ Q) :
    parabolicNondivergenceOperator a b c
        (fun t x ↦ u (parabolicPoint t x)) p =
      parabolicNondivergenceJetOperator a b c u dtimeU du d2u p := by
  classical
  have htime : parabolicTimeDerivative
      (fun t x ↦ u (parabolicPoint t x)) p = dtimeU p := by
    unfold parabolicTimeDerivative
    rw [(hrealize.hasDerivAt_time hp).hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hfirst : continuousMultilinearCurryFin1 Real (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) F
      (parabolicSpatialJet 1 (fun t x ↦ u (parabolicPoint t x)) p) = du p := by
    ext v
    simp only [parabolicSpatialJet, continuousMultilinearCurryFin1_apply,
      iteratedFDeriv_one_apply]
    rw [(hrealize.hasFDerivAt_space hp).fderiv]
    rfl
  let spaceSlice : Nondivergence.SolutionCompactness.OperatorLimit.Euc n → ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) :=
    fun x ↦ parabolicPoint p.time x
  let spaceDomain : Set (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) := spaceSlice ⁻¹' Q
  have hspaceSlice : Continuous spaceSlice := by
    let h : Continuous spaceSlice :=
      (continuous_const : Continuous
        (fun _ : Nondivergence.SolutionCompactness.OperatorLimit.Euc n ↦ Metric.Snowflaking.toSnowflaking p.time)).prodMk continuous_id
    exact h
  have hspaceDomain : IsOpen spaceDomain := hQ.preimage hspaceSlice
  have hpSpace : p.space ∈ spaceDomain := by
    change parabolicPoint p.time p.space ∈ Q
    simpa only [parabolicPoint_time_space] using hp
  have hgradient : fderiv Real (fun x ↦ u (spaceSlice x)) =ᶠ[nhds p.space]
      fun x ↦ du (spaceSlice x) := by
    filter_upwards [hspaceDomain.mem_nhds hpSpace] with x hx
    exact (hrealize.hasFDerivAt_space hx).fderiv
  have hsecond : hessianCurryEquiv (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) F
      (parabolicSpatialJet 2 (fun t x ↦ u (parabolicPoint t x)) p) = d2u p := by
    ext v w
    simp only [hessianCurryEquiv, LinearIsometryEquiv.trans_apply,
      continuousMultilinearCurryFin1_apply,
      continuousMultilinearCurryRightEquiv_apply', parabolicSpatialJet,
      iteratedFDeriv_two_apply]
    rw [show (fun x ↦ u (parabolicPoint p.time x)) = fun x ↦ u (spaceSlice x) by
      rfl, hgradient.fderiv_eq, (hrealize.hasFDerivAt_gradient hp).fderiv]
    rfl
  unfold parabolicNondivergenceOperator parabolicVariableMatrixOperator
    parabolicVariableMatrixLap parabolicLowerOrderTerm parabolicDriftTerm
    parabolicGradientComponent parabolicPotentialTerm
    parabolicNondivergenceJetOperator
  simp only [Pi.sub_apply, Pi.add_apply, parabolicPoint_time_space]
  rw [htime, hfirst, hsecond]

theorem tendsto_parabolicNondivergenceJetOperator_apply
    {iota : Type*} {l : Filter iota}
    {aApprox : iota → n → n → P → Real}
    {bApprox : iota → n → P → Real} {cApprox : iota → P → Real}
    {uApprox dtimeUApprox : iota → P → F}
    {duApprox : iota → P → Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] F}
    {d2uApprox : iota → P → Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] F}
    {a : n → n → P → Real} {b : n → P → Real} {c : P → Real}
    {u dtimeU : P → F} {du : P → Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] F}
    {d2u : P → Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] F} {p : P}
    (ha : ∀ i j, Tendsto (fun k ↦ aApprox k i j p) l (nhds (a i j p)))
    (hb : ∀ i, Tendsto (fun k ↦ bApprox k i p) l (nhds (b i p)))
    (hc : Tendsto (fun k ↦ cApprox k p) l (nhds (c p)))
    (hu : Tendsto (fun k ↦ uApprox k p) l (nhds (u p)))
    (hdtimeU : Tendsto (fun k ↦ dtimeUApprox k p) l (nhds (dtimeU p)))
    (hdu : Tendsto (fun k ↦ duApprox k p) l (nhds (du p)))
    (hd2u : Tendsto (fun k ↦ d2uApprox k p) l (nhds (d2u p))) :
    Tendsto
      (fun k ↦ parabolicNondivergenceJetOperator (aApprox k) (bApprox k)
        (cApprox k) (uApprox k) (dtimeUApprox k) (duApprox k) (d2uApprox k) p)
      l (nhds (parabolicNondivergenceJetOperator a b c u dtimeU du d2u p)) := by
  have hlap : Tendsto
      (fun k ↦ matrixLap (fun i j ↦ aApprox k i j p) (d2uApprox k p)) l
      (nhds (matrixLap (fun i j ↦ a i j p) (d2u p))) := by
    classical
    unfold matrixLap
    refine tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    have hi := Filter.Tendsto.comp
      ((ContinuousLinearMap.apply Real (Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] F))
        (EuclideanSpace.basisFun n Real i)).continuous.continuousAt hd2u
    have hij := Filter.Tendsto.comp
      ((ContinuousLinearMap.apply Real F)
        (EuclideanSpace.basisFun n Real j)).continuous.continuousAt hi
    exact (ha i j).smul hij
  have hdrift : Tendsto
      (fun k ↦ ∑ i, bApprox k i p •
        duApprox k p (EuclideanSpace.basisFun n Real i)) l
      (nhds (∑ i, b i p • du p (EuclideanSpace.basisFun n Real i))) := by
    classical
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hi := Filter.Tendsto.comp
      ((ContinuousLinearMap.apply Real F)
        (EuclideanSpace.basisFun n Real i)).continuous.continuousAt hdu
    exact (hb i).smul hi
  unfold parabolicNondivergenceJetOperator
  exact (hdtimeU.sub hlap).sub (hdrift.add (hc.smul hu))

theorem parabolicNondivergenceJetOperator_eq_of_tendsto
    {iota : Type*} {l : Filter iota} [NeBot l]
    {aApprox : iota → n → n → P → Real}
    {bApprox : iota → n → P → Real} {cApprox : iota → P → Real}
    {uApprox dtimeUApprox sourceApprox : iota → P → F}
    {duApprox : iota → P → Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] F}
    {d2uApprox : iota → P → Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] F}
    {a : n → n → P → Real} {b : n → P → Real} {c : P → Real}
    {u dtimeU source : P → F} {du : P → Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] F}
    {d2u : P → Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] F} {p : P}
    (ha : ∀ i j, Tendsto (fun k ↦ aApprox k i j p) l (nhds (a i j p)))
    (hb : ∀ i, Tendsto (fun k ↦ bApprox k i p) l (nhds (b i p)))
    (hc : Tendsto (fun k ↦ cApprox k p) l (nhds (c p)))
    (hu : Tendsto (fun k ↦ uApprox k p) l (nhds (u p)))
    (hdtimeU : Tendsto (fun k ↦ dtimeUApprox k p) l (nhds (dtimeU p)))
    (hdu : Tendsto (fun k ↦ duApprox k p) l (nhds (du p)))
    (hd2u : Tendsto (fun k ↦ d2uApprox k p) l (nhds (d2u p)))
    (hsource : Tendsto (fun k ↦ sourceApprox k p) l (nhds (source p)))
    (hequation : ∀ᶠ k in l,
      parabolicNondivergenceJetOperator (aApprox k) (bApprox k) (cApprox k)
        (uApprox k) (dtimeUApprox k) (duApprox k) (d2uApprox k) p =
          sourceApprox k p) :
    parabolicNondivergenceJetOperator a b c u dtimeU du d2u p = source p := by
  apply tendsto_nhds_unique
    (tendsto_parabolicNondivergenceJetOperator_apply
      ha hb hc hu hdtimeU hdu hd2u)
  exact hsource.congr' (hequation.mono fun _ h ↦ h.symm)

theorem parabolic_nondivergence_equation_on_of_tendsto_locally_uniformly_on
    {iota : Type*} {l : Filter iota} [NeBot l]
    {Q : Set (ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n))} (hQ : IsOpen Q)
    {aApprox : iota → n → n → ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) → Real}
    {bApprox : iota → n → ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) → Real}
    {cApprox : iota → ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) → Real}
    {uApprox dtimeUApprox sourceApprox : iota → ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) → F}
    {duApprox : iota → ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) → Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] F}
    {d2uApprox : iota → ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) →
      Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] F}
    {a : n → n → ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) → Real}
    {b : n → ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) → Real}
    {c : ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) → Real}
    {u dtimeU source : ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) → F}
    {du : ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) → Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] F}
    {d2u : ParabolicPoint (Nondivergence.SolutionCompactness.OperatorLimit.Euc n) → Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] Nondivergence.SolutionCompactness.OperatorLimit.Euc n →L[Real] F}
    (ha : ∀ p ∈ Q, ∀ i j,
      Tendsto (fun k ↦ aApprox k i j p) l (nhds (a i j p)))
    (hb : ∀ p ∈ Q, ∀ i, Tendsto (fun k ↦ bApprox k i p) l (nhds (b i p)))
    (hc : ∀ p ∈ Q, Tendsto (fun k ↦ cApprox k p) l (nhds (c p)))
    (hu : TendstoLocallyUniformlyOn uApprox u l Q)
    (hdtimeU : TendstoLocallyUniformlyOn dtimeUApprox dtimeU l Q)
    (hdu : TendstoLocallyUniformlyOn duApprox du l Q)
    (hd2u : TendstoLocallyUniformlyOn d2uApprox d2u l Q)
    (hsource : ∀ p ∈ Q, Tendsto (fun k ↦ sourceApprox k p) l (nhds (source p)))
    (hrealize : ∀ k, ParabolicJetRealizesOn Q
      (uApprox k) (dtimeUApprox k) (duApprox k) (d2uApprox k))
    (hequation : ∀ᶠ k in l, Set.EqOn
      (parabolicNondivergenceOperator (aApprox k) (bApprox k) (cApprox k)
        (fun t x ↦ uApprox k (parabolicPoint t x))) (sourceApprox k) Q) :
    Set.EqOn (parabolicNondivergenceOperator a b c
      (fun t x ↦ u (parabolicPoint t x))) source Q := by
  have hlimit := parabolic_jet_realizes_on_of_tendsto_locally_uniformly_on hQ
    hu hdtimeU hdu hd2u hrealize
  intro p hp
  rw [parabolicNondivergenceOperator_eq_jetOperator hQ a b c u dtimeU du d2u
    hlimit hp]
  apply parabolicNondivergenceJetOperator_eq_of_tendsto
    (ha p hp) (hb p hp) (hc p hp) (hu.tendsto_at hp) (hdtimeU.tendsto_at hp)
    (hdu.tendsto_at hp) (hd2u.tendsto_at hp) (hsource p hp)
  exact hequation.mono fun k hk ↦ by
    rw [← parabolicNondivergenceOperator_eq_jetOperator hQ (aApprox k) (bApprox k)
      (cApprox k) (uApprox k) (dtimeUApprox k) (duApprox k) (d2uApprox k)
        (hrealize k) hp]
    exact hk hp

end DifferentialGeometry.Analysis.Parabolic.Euclidean

end

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

open DifferentialGeometry.Analysis.Schauder

abbrev Nondivergence.SolutionCompactness.Euc (n : Type*) := EuclideanSpace Real n

variable {n F : Type*} [Fintype n]
  [NormedAddCommGroup F] [NormedSpace Real F] [FiniteDimensional Real F]

theorem exists_classical_nondivergence_solution_subseq_with_locally_holderOnWith
    {Q : Set (ParabolicPoint (Nondivergence.SolutionCompactness.Euc n))} (hQ : IsOpen Q)
    (aApprox : Nat → n → n → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Real)
    (bApprox : Nat → n → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Real)
    (cApprox : Nat → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Real)
    (uApprox dtimeUApprox sourceApprox : Nat → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → F)
    (duApprox : Nat → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Nondivergence.SolutionCompactness.Euc n →L[Real] F)
    (d2uApprox : Nat → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) →
      Nondivergence.SolutionCompactness.Euc n →L[Real] Nondivergence.SolutionCompactness.Euc n →L[Real] F)
    (a : n → n → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Real)
    (b : n → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Real)
    (c : ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Real)
    (source : ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → F)
    {r : NNReal} (hr : 0 < r)
    (huHolder : ∀ K : Set Q, IsCompact K →
      ∃ C : NNReal, ∀ m, HolderOnWith C r (fun p : Q ↦ uApprox m p) K)
    (hdtimeUHolder : ∀ K : Set Q, IsCompact K →
      ∃ C : NNReal, ∀ m, HolderOnWith C r (fun p : Q ↦ dtimeUApprox m p) K)
    (hduHolder : ∀ K : Set Q, IsCompact K →
      ∃ C : NNReal, ∀ m, HolderOnWith C r (fun p : Q ↦ duApprox m p) K)
    (hd2uHolder : ∀ K : Set Q, IsCompact K →
      ∃ C : NNReal, ∀ m, HolderOnWith C r (fun p : Q ↦ d2uApprox m p) K)
    (huBound : ∀ p : Q, ∃ M : Real, ∀ m, ‖uApprox m p‖ ≤ M)
    (hdtimeUBound : ∀ p : Q, ∃ M : Real, ∀ m, ‖dtimeUApprox m p‖ ≤ M)
    (hduBound : ∀ p : Q, ∃ M : Real, ∀ m, ‖duApprox m p‖ ≤ M)
    (hd2uBound : ∀ p : Q, ∃ M : Real, ∀ m, ‖d2uApprox m p‖ ≤ M)
    (ha : ∀ p ∈ Q, ∀ i j,
      Tendsto (fun m ↦ aApprox m i j p) atTop (nhds (a i j p)))
    (hb : ∀ p ∈ Q, ∀ i,
      Tendsto (fun m ↦ bApprox m i p) atTop (nhds (b i p)))
    (hc : ∀ p ∈ Q, Tendsto (fun m ↦ cApprox m p) atTop (nhds (c p)))
    (hsource : ∀ p ∈ Q,
      Tendsto (fun m ↦ sourceApprox m p) atTop (nhds (source p)))
    (hrealize : ∀ m, ParabolicJetRealizesOn Q
      (uApprox m) (dtimeUApprox m) (duApprox m) (d2uApprox m))
    (hequation : ∀ m, Set.EqOn
      (parabolicNondivergenceOperator (aApprox m) (bApprox m) (cApprox m)
        (fun t x ↦ uApprox m (parabolicPoint t x))) (sourceApprox m) Q) :
    ∃ (phi : Nat → Nat)
        (u dtimeU : ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → F)
        (du : ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Nondivergence.SolutionCompactness.Euc n →L[Real] F)
        (d2u : ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Nondivergence.SolutionCompactness.Euc n →L[Real] Nondivergence.SolutionCompactness.Euc n →L[Real] F),
      StrictMono phi ∧
        TendstoLocallyUniformlyOn (fun m ↦ uApprox (phi m)) u atTop Q ∧
        TendstoLocallyUniformlyOn (fun m ↦ dtimeUApprox (phi m)) dtimeU atTop Q ∧
        TendstoLocallyUniformlyOn (fun m ↦ duApprox (phi m)) du atTop Q ∧
        TendstoLocallyUniformlyOn (fun m ↦ d2uApprox (phi m)) d2u atTop Q ∧
        ParabolicJetRealizesOn Q u dtimeU du d2u ∧
        IsParabolicC2On Q (fun t x ↦ u (parabolicPoint t x)) ∧
        Set.EqOn (parabolicNondivergenceOperator a b c
          (fun t x ↦ u (parabolicPoint t x))) source Q ∧
        ∀ K : Set Q, IsCompact K →
          ∃ Cu Ct Cd Cd2 : NNReal,
            HolderOnWith Cu r (fun p : Q ↦ u p) K ∧
            HolderOnWith Ct r (fun p : Q ↦ dtimeU p) K ∧
            HolderOnWith Cd r (fun p : Q ↦ du p) K ∧
            HolderOnWith Cd2 r (fun p : Q ↦ d2u p) K := by
  rcases exists_parabolic_jet_subseq_with_locally_holderOnWith hQ
      uApprox dtimeUApprox duApprox d2uApprox hr
      huHolder hdtimeUHolder hduHolder hd2uHolder
      huBound hdtimeUBound hduBound hd2uBound hrealize with
    ⟨phi, u, dtimeU, du, d2u, hphi, hu, hdtimeU, hdu, hd2u,
      hlimit, hclassical, hholder⟩
  have hphiTendsto : Tendsto phi atTop atTop := hphi.tendsto_atTop
  have hlimitEquation : Set.EqOn (parabolicNondivergenceOperator a b c
      (fun t x ↦ u (parabolicPoint t x))) source Q :=
    parabolic_nondivergence_equation_on_of_tendsto_locally_uniformly_on hQ
      (fun p hp i j ↦ (ha p hp i j).comp hphiTendsto)
      (fun p hp i ↦ (hb p hp i).comp hphiTendsto)
      (fun p hp ↦ (hc p hp).comp hphiTendsto)
      hu hdtimeU hdu hd2u
      (fun p hp ↦ (hsource p hp).comp hphiTendsto)
      (fun m ↦ hrealize (phi m))
      (Filter.Eventually.of_forall fun m ↦ hequation (phi m))
  exact ⟨phi, u, dtimeU, du, d2u, hphi, hu, hdtimeU, hdu, hd2u,
    hlimit, hclassical, hlimitEquation, hholder⟩

theorem exists_classical_nondivergence_solution_subseq_of_lower_jets_gauge
    {Q : Set (ParabolicPoint (Nondivergence.SolutionCompactness.Euc n))} (hQ : IsOpen Q)
    (aApprox : Nat → n → n → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Real)
    (bApprox : Nat → n → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Real)
    (cApprox : Nat → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Real)
    (uApprox dtimeUApprox sourceApprox : Nat → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → F)
    (duApprox : Nat → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Nondivergence.SolutionCompactness.Euc n →L[Real] F)
    (d2uApprox : Nat → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) →
      Nondivergence.SolutionCompactness.Euc n →L[Real] Nondivergence.SolutionCompactness.Euc n →L[Real] F)
    (a : n → n → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Real)
    (b : n → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Real)
    (c : ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Real)
    (source : ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → F)
    {r : NNReal} (hr : 0 < r) (C : NNReal)
    (hgauge : ∀ m, eParabolicC2HolderGaugeWithLowerJetsOn r Q
      (fun t x ↦ uApprox m (parabolicPoint t x)) ≤ C)
    (ha : ∀ p ∈ Q, ∀ i j,
      Tendsto (fun m ↦ aApprox m i j p) atTop (nhds (a i j p)))
    (hb : ∀ p ∈ Q, ∀ i,
      Tendsto (fun m ↦ bApprox m i p) atTop (nhds (b i p)))
    (hc : ∀ p ∈ Q, Tendsto (fun m ↦ cApprox m p) atTop (nhds (c p)))
    (hsource : ∀ p ∈ Q,
      Tendsto (fun m ↦ sourceApprox m p) atTop (nhds (source p)))
    (hrealize : ∀ m, ParabolicJetRealizesOn Q
      (uApprox m) (dtimeUApprox m) (duApprox m) (d2uApprox m))
    (hequation : ∀ m, Set.EqOn
      (parabolicNondivergenceOperator (aApprox m) (bApprox m) (cApprox m)
        (fun t x ↦ uApprox m (parabolicPoint t x))) (sourceApprox m) Q) :
    ∃ (phi : Nat → Nat)
        (u dtimeU : ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → F)
        (du : ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Nondivergence.SolutionCompactness.Euc n →L[Real] F)
        (d2u : ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Nondivergence.SolutionCompactness.Euc n →L[Real] Nondivergence.SolutionCompactness.Euc n →L[Real] F),
      StrictMono phi ∧
        TendstoLocallyUniformlyOn (fun m ↦ uApprox (phi m)) u atTop Q ∧
        TendstoLocallyUniformlyOn (fun m ↦ dtimeUApprox (phi m)) dtimeU atTop Q ∧
        TendstoLocallyUniformlyOn (fun m ↦ duApprox (phi m)) du atTop Q ∧
        TendstoLocallyUniformlyOn (fun m ↦ d2uApprox (phi m)) d2u atTop Q ∧
        ParabolicJetRealizesOn Q u dtimeU du d2u ∧
        IsParabolicC2On Q (fun t x ↦ u (parabolicPoint t x)) ∧
        Set.EqOn (parabolicNondivergenceOperator a b c
          (fun t x ↦ u (parabolicPoint t x))) source Q ∧
        ∀ K : Set Q, IsCompact K →
          ∃ Cu Ct Cd Cd2 : NNReal,
            HolderOnWith Cu r (fun p : Q ↦ u p) K ∧
            HolderOnWith Ct r (fun p : Q ↦ dtimeU p) K ∧
            HolderOnWith Cd r (fun p : Q ↦ du p) K ∧
            HolderOnWith Cd2 r (fun p : Q ↦ d2u p) K := by
  rcases exists_parabolic_jet_subseq_of_lower_jets_gauge hQ
      uApprox dtimeUApprox duApprox d2uApprox hr C hgauge hrealize with
    ⟨phi, u, dtimeU, du, d2u, hphi, hu, hdtimeU, hdu, hd2u,
      hlimit, hclassical, hholder⟩
  have hphiTendsto : Tendsto phi atTop atTop := hphi.tendsto_atTop
  have hlimitEquation : Set.EqOn (parabolicNondivergenceOperator a b c
      (fun t x ↦ u (parabolicPoint t x))) source Q :=
    parabolic_nondivergence_equation_on_of_tendsto_locally_uniformly_on hQ
      (fun p hp i j ↦ (ha p hp i j).comp hphiTendsto)
      (fun p hp i ↦ (hb p hp i).comp hphiTendsto)
      (fun p hp ↦ (hc p hp).comp hphiTendsto)
      hu hdtimeU hdu hd2u
      (fun p hp ↦ (hsource p hp).comp hphiTendsto)
      (fun m ↦ hrealize (phi m))
      (Filter.Eventually.of_forall fun m ↦ hequation (phi m))
  exact ⟨phi, u, dtimeU, du, d2u, hphi, hu, hdtimeU, hdu, hd2u,
    hlimit, hclassical, hlimitEquation, hholder⟩

theorem exists_classical_nondivergence_solution_subseq_of_locally_holderOnWith
    {Q : Set (ParabolicPoint (Nondivergence.SolutionCompactness.Euc n))} (hQ : IsOpen Q)
    (aApprox : Nat → n → n → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Real)
    (bApprox : Nat → n → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Real)
    (cApprox : Nat → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Real)
    (uApprox dtimeUApprox sourceApprox : Nat → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → F)
    (duApprox : Nat → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Nondivergence.SolutionCompactness.Euc n →L[Real] F)
    (d2uApprox : Nat → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) →
      Nondivergence.SolutionCompactness.Euc n →L[Real] Nondivergence.SolutionCompactness.Euc n →L[Real] F)
    (a : n → n → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Real)
    (b : n → ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Real)
    (c : ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Real)
    (source : ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → F)
    {r : NNReal} (hr : 0 < r)
    (huHolder : ∀ K : Set Q, IsCompact K →
      ∃ C : NNReal, ∀ m, HolderOnWith C r (fun p : Q ↦ uApprox m p) K)
    (hdtimeUHolder : ∀ K : Set Q, IsCompact K →
      ∃ C : NNReal, ∀ m, HolderOnWith C r (fun p : Q ↦ dtimeUApprox m p) K)
    (hduHolder : ∀ K : Set Q, IsCompact K →
      ∃ C : NNReal, ∀ m, HolderOnWith C r (fun p : Q ↦ duApprox m p) K)
    (hd2uHolder : ∀ K : Set Q, IsCompact K →
      ∃ C : NNReal, ∀ m, HolderOnWith C r (fun p : Q ↦ d2uApprox m p) K)
    (huBound : ∀ p : Q, ∃ M : Real, ∀ m, ‖uApprox m p‖ ≤ M)
    (hdtimeUBound : ∀ p : Q, ∃ M : Real, ∀ m, ‖dtimeUApprox m p‖ ≤ M)
    (hduBound : ∀ p : Q, ∃ M : Real, ∀ m, ‖duApprox m p‖ ≤ M)
    (hd2uBound : ∀ p : Q, ∃ M : Real, ∀ m, ‖d2uApprox m p‖ ≤ M)
    (ha : ∀ p ∈ Q, ∀ i j,
      Tendsto (fun m ↦ aApprox m i j p) atTop (nhds (a i j p)))
    (hb : ∀ p ∈ Q, ∀ i,
      Tendsto (fun m ↦ bApprox m i p) atTop (nhds (b i p)))
    (hc : ∀ p ∈ Q, Tendsto (fun m ↦ cApprox m p) atTop (nhds (c p)))
    (hsource : ∀ p ∈ Q,
      Tendsto (fun m ↦ sourceApprox m p) atTop (nhds (source p)))
    (hrealize : ∀ m, ParabolicJetRealizesOn Q
      (uApprox m) (dtimeUApprox m) (duApprox m) (d2uApprox m))
    (hequation : ∀ m, Set.EqOn
      (parabolicNondivergenceOperator (aApprox m) (bApprox m) (cApprox m)
        (fun t x ↦ uApprox m (parabolicPoint t x))) (sourceApprox m) Q) :
    ∃ (phi : Nat → Nat)
        (u dtimeU : ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → F)
        (du : ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Nondivergence.SolutionCompactness.Euc n →L[Real] F)
        (d2u : ParabolicPoint (Nondivergence.SolutionCompactness.Euc n) → Nondivergence.SolutionCompactness.Euc n →L[Real] Nondivergence.SolutionCompactness.Euc n →L[Real] F),
      StrictMono phi ∧
        TendstoLocallyUniformlyOn (fun m ↦ uApprox (phi m)) u atTop Q ∧
        TendstoLocallyUniformlyOn (fun m ↦ dtimeUApprox (phi m)) dtimeU atTop Q ∧
        TendstoLocallyUniformlyOn (fun m ↦ duApprox (phi m)) du atTop Q ∧
        TendstoLocallyUniformlyOn (fun m ↦ d2uApprox (phi m)) d2u atTop Q ∧
        ParabolicJetRealizesOn Q u dtimeU du d2u ∧
        IsParabolicC2On Q (fun t x ↦ u (parabolicPoint t x)) ∧
        Set.EqOn (parabolicNondivergenceOperator a b c
          (fun t x ↦ u (parabolicPoint t x))) source Q := by
  rcases exists_classical_nondivergence_solution_subseq_with_locally_holderOnWith
      hQ aApprox bApprox cApprox uApprox dtimeUApprox sourceApprox
      duApprox d2uApprox a b c source hr
      huHolder hdtimeUHolder hduHolder hd2uHolder
      huBound hdtimeUBound hduBound hd2uBound
      ha hb hc hsource hrealize hequation with
    ⟨phi, u, dtimeU, du, d2u, hphi, hu, hdtimeU, hdu, hd2u,
      hlimit, hclassical, hlimitEquation, _⟩
  exact ⟨phi, u, dtimeU, du, d2u, hphi, hu, hdtimeU, hdu, hd2u,
    hlimit, hclassical, hlimitEquation⟩

end DifferentialGeometry.Analysis.Parabolic.Euclidean

end
