module

public import DifferentialGeometry.Analysis.Schauder.Holder.CompactRegularity
public import DifferentialGeometry.Analysis.Schauder.Holder.SecondOrderComposition

@[expose] public section

noncomputable section

open Set
open scoped ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Schauder

variable {V W F : Type*}
  [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup W] [NormedSpace Real W]
  [NormedAddCommGroup F] [NormedSpace Real F]

def parabolicSpatialPullback
    (phi : V → W) (u : Real → W → F) : Real → V → F :=
  fun t x => u t (phi x)

omit [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup W] [NormedSpace Real W]
  [NormedAddCommGroup F] [NormedSpace Real F] in
@[simp]
theorem parabolicSpatialPullback_apply
    (phi : V → W) (u : Real → W → F) (t : Real) (x : V) :
    parabolicSpatialPullback phi u t x = u t (phi x) :=
  rfl

theorem isParabolicC2On_parabolicSpatialPullback
    {Q : Set (ParabolicPoint V)} {R : Set (ParabolicPoint W)}
    {phi : V → W} {u : Real → W → F}
    (hQR : MapsTo (parabolicMap phi) Q R)
    (hphi : ∀ p ∈ Q, ContDiffAt Real 2 phi p.space)
    (hu : IsParabolicC2On R u) :
    IsParabolicC2On Q (parabolicSpatialPullback phi u) := by
  constructor
  · intro p hp
    exact (hu.1 (parabolicMap phi p) (hQR hp)).comp p.space (hphi p hp)
  · intro p hp
    change DifferentiableAt Real (fun t => u t (phi p.space)) p.time
    exact hu.2 (parabolicMap phi p) (hQR hp)

omit [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup W] [NormedSpace Real W] in
@[simp]
theorem parabolicTimeDerivative_parabolicSpatialPullback
    (phi : V → W) (u : Real → W → F) (p : ParabolicPoint V) :
    parabolicTimeDerivative (parabolicSpatialPullback phi u) p =
      parabolicTimeDerivative u (parabolicMap phi p) :=
  rfl

theorem continuousMultilinearCurryFin1_parabolicSpatialJet_one_parabolicSpatialPullback
    {phi : V → W} {u : Real → W → F} {p : ParabolicPoint V}
    (hu : DifferentiableAt Real (u p.time) (phi p.space))
    (hphi : DifferentiableAt Real phi p.space) :
    continuousMultilinearCurryFin1 Real V F
        (parabolicSpatialJet 1 (parabolicSpatialPullback phi u) p) =
      c1PullbackGradient
        (fderiv Real phi p.space)
        (continuousMultilinearCurryFin1 Real W F
          (parabolicSpatialJet 1 u (parabolicMap phi p))) := by
  change continuousMultilinearCurryFin1 Real V F
      (iteratedFDeriv Real 1 (u p.time ∘ phi) p.space) =
    c1PullbackGradient (fderiv Real phi p.space)
      (continuousMultilinearCurryFin1 Real W F
        (iteratedFDeriv Real 1 (u p.time) (phi p.space)))
  exact (continuousMultilinearCurryFin1_iteratedFDeriv_one_comp hu hphi).trans
    (congrArg (fun z => c1PullbackGradient (fderiv Real phi p.space) z)
      (continuousMultilinearCurryFin1_iteratedFDeriv_one_eq_fderiv
        (f := u p.time) (x := phi p.space)).symm)

theorem hessianCurryEquiv_parabolicSpatialJet_two_parabolicSpatialPullback
    {phi : V → W} {u : Real → W → F} {p : ParabolicPoint V}
    (hu : ContDiffAt Real 2 (u p.time) (phi p.space))
    (hphi : ContDiffAt Real 2 phi p.space) :
    hessianCurryEquiv V F
        (parabolicSpatialJet 2 (parabolicSpatialPullback phi u) p) =
      c2PullbackHessian
        (fderiv Real phi p.space)
        (hessianCurryEquiv V W (iteratedFDeriv Real 2 phi p.space))
        (continuousMultilinearCurryFin1 Real W F
          (parabolicSpatialJet 1 u (parabolicMap phi p)))
        (hessianCurryEquiv W F
          (parabolicSpatialJet 2 u (parabolicMap phi p))) := by
  change hessianCurryEquiv V F
      (iteratedFDeriv Real 2 (u p.time ∘ phi) p.space) =
    c2PullbackHessian
      (fderiv Real phi p.space)
      (hessianCurryEquiv V W (iteratedFDeriv Real 2 phi p.space))
      (continuousMultilinearCurryFin1 Real W F
        (iteratedFDeriv Real 1 (u p.time) (phi p.space)))
      (hessianCurryEquiv W F
        (iteratedFDeriv Real 2 (u p.time) (phi p.space)))
  exact (hessianCurryEquiv_iteratedFDeriv_two_comp hu hphi).trans
    (congrArg (fun z => c2PullbackHessian (fderiv Real phi p.space)
        (hessianCurryEquiv V W (iteratedFDeriv Real 2 phi p.space)) z
        (hessianCurryEquiv W F (iteratedFDeriv Real 2 (u p.time) (phi p.space))))
      (continuousMultilinearCurryFin1_iteratedFDeriv_one_eq_fderiv
        (f := u p.time) (x := phi p.space)).symm)

theorem holderWith_continuousMultilinearCurryFin1_parabolicSpatialJet_one
    {R : Set (ParabolicPoint W)} {u : Real → W → F}
    {K alpha : NNReal}
    (h : HolderWith K alpha (R.domRestrict (parabolicSpatialJet 1 u))) :
    HolderWith K alpha
      (R.domRestrict (fun p => continuousMultilinearCurryFin1 Real W F
        (parabolicSpatialJet 1 u p))) := by
  have hcomp :=
    (continuousMultilinearCurryFin1 Real W F).lipschitzWith.holderWith.comp h
  intro p q
  simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul,
    Function.comp_apply, Set.domRestrict_apply] using hcomp p q

theorem holderWith_hessianCurryEquiv_parabolicSpatialJet_two
    {R : Set (ParabolicPoint W)} {u : Real → W → F}
    {K alpha : NNReal}
    (h : HolderWith K alpha (R.domRestrict (parabolicSpatialJet 2 u))) :
    HolderWith K alpha
      (R.domRestrict (fun p => hessianCurryEquiv W F
        (parabolicSpatialJet 2 u p))) := by
  have hcomp := (hessianCurryEquiv W F).lipschitzWith.holderWith.comp h
  intro p q
  simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul,
    Function.comp_apply, Set.domRestrict_apply] using hcomp p q

def parabolicSpatialPullbackGaugeConst
    (alpha L C K1 K2 M1 M2 : NNReal) : NNReal :=
  C + C * M1 + (C * M2 + C * M1 ^ 2) + C +
    c2PullbackHessianHolderConst K1 K2
      (C * L ^ (alpha : Real)) (C * L ^ (alpha : Real))
      M1 M2 C C +
    C * L ^ (alpha : Real)

def parabolicSpatialPullbackGaugeWithLowerJetsConst
    (alpha L C K1 K2 M1 M2 : NNReal) : NNReal :=
  parabolicSpatialPullbackGaugeConst alpha L C K1 K2 M1 M2 +
    C * L ^ (alpha : Real) +
    c1PullbackGradientHolderConst K1 (C * L ^ (alpha : Real)) M1 C

def parabolicSpatialPullbackGaugeWithLowerJetsFactor
    (alpha L K1 K2 M1 M2 : NNReal) : NNReal :=
  parabolicSpatialPullbackGaugeWithLowerJetsConst
    alpha L 1 K1 K2 M1 M2

theorem parabolicSpatialPullbackGaugeWithLowerJetsConst_eq_factor_mul
    (alpha L C K1 K2 M1 M2 : NNReal) :
    parabolicSpatialPullbackGaugeWithLowerJetsConst
        alpha L C K1 K2 M1 M2 =
      parabolicSpatialPullbackGaugeWithLowerJetsFactor
        alpha L K1 K2 M1 M2 * C := by
  unfold parabolicSpatialPullbackGaugeWithLowerJetsFactor
    parabolicSpatialPullbackGaugeWithLowerJetsConst
    parabolicSpatialPullbackGaugeConst c1PullbackGradientHolderConst
    c2PullbackHessianHolderConst
  ring

theorem eParabolicC2HolderGaugeWithLowerJetsOn_parabolicSpatialPullback_le
    {Q : Set (ParabolicPoint V)} {R : Set (ParabolicPoint W)}
    {phi : V → W} {u : Real → W → F}
    {alpha L C K1 K2 M1 M2 : NNReal}
    (hQR : MapsTo (parabolicMap phi) Q R)
    (hmapLip : LipschitzWith L
      (fun p : Q => (⟨parabolicMap phi p.1, hQR p.2⟩ : R)))
    (hphi : ∀ p ∈ Q, ContDiffAt Real 2 phi p.space)
    (hDphiHolder : HolderWith K1 alpha
      (Q.domRestrict (fun p => fderiv Real phi p.space)))
    (hD2phiHolder : HolderWith K2 alpha
      (Q.domRestrict (fun p => hessianCurryEquiv V W
        (iteratedFDeriv Real 2 phi p.space))))
    (hDphiNorm : ∀ p ∈ Q, ‖fderiv Real phi p.space‖ ≤ M1)
    (hD2phiNorm : ∀ p ∈ Q,
      ‖hessianCurryEquiv V W (iteratedFDeriv Real 2 phi p.space)‖ ≤ M2)
    (hu : IsParabolicC2On R u)
    (hsource : eParabolicC2HolderGaugeWithLowerJetsOn alpha R u ≤ C) :
    eParabolicC2HolderGaugeWithLowerJetsOn alpha Q
        (parabolicSpatialPullback phi u) ≤
      parabolicSpatialPullbackGaugeWithLowerJetsConst
        alpha L C K1 K2 M1 M2 := by
  let w := parabolicSpatialPullback phi u
  have hbase : eParabolicC2HolderGaugeOn alpha R u ≤ C :=
    (eParabolicC2HolderGaugeOn_le_with_lower_jets alpha R u).trans hsource
  have hDuR : HolderWith C alpha
      (R.domRestrict (fun p => continuousMultilinearCurryFin1 Real W F
        (parabolicSpatialJet 1 u p))) :=
    holderWith_continuousMultilinearCurryFin1_parabolicSpatialJet_one
      (parabolicSpatialGradient_holderWith_restrict_of_lower_jets hsource)
  have hD2uR : HolderWith C alpha
      (R.domRestrict (fun p => hessianCurryEquiv W F
        (parabolicSpatialJet 2 u p))) :=
    holderWith_hessianCurryEquiv_parabolicSpatialJet_two
      (parabolicSpatialJet_holderWith_restrict hbase)
  have hDuQ : HolderWith (C * L ^ (alpha : Real)) alpha
      (fun p : Q => continuousMultilinearCurryFin1 Real W F
        (parabolicSpatialJet 1 u (parabolicMap phi p.1))) := by
    intro p q
    simpa only [Function.comp_apply, Set.domRestrict_apply, mul_one] using
      (hDuR.comp hmapLip.holderWith) p q
  have hD2uQ : HolderWith (C * L ^ (alpha : Real)) alpha
      (fun p : Q => hessianCurryEquiv W F
        (parabolicSpatialJet 2 u (parabolicMap phi p.1))) := by
    intro p q
    simpa only [Function.comp_apply, Set.domRestrict_apply, mul_one] using
      (hD2uR.comp hmapLip.holderWith) p q
  have hDuNorm : ∀ p : Q,
      ‖continuousMultilinearCurryFin1 Real W F
        (parabolicSpatialJet 1 u (parabolicMap phi p.1))‖ ≤ C := by
    intro p
    rw [(continuousMultilinearCurryFin1 Real W F).norm_map]
    exact parabolicSpatialJet_norm_le hbase (by norm_num) (hQR p.2)
  have hD2uNorm : ∀ p : Q,
      ‖hessianCurryEquiv W F
        (parabolicSpatialJet 2 u (parabolicMap phi p.1))‖ ≤ C := by
    intro p
    rw [(hessianCurryEquiv W F).norm_map]
    exact parabolicSpatialJet_norm_le hbase (by norm_num) (hQR p.2)
  have hgradientCurry : HolderWith
      (c1PullbackGradientHolderConst K1
        (C * L ^ (alpha : Real)) M1 C) alpha
      (fun p : Q => c1PullbackGradient
        (fderiv Real phi p.1.space)
        (continuousMultilinearCurryFin1 Real W F
          (parabolicSpatialJet 1 u (parabolicMap phi p.1)))) := by
    exact holderWith_c1PullbackGradient hDphiHolder hDuQ
      (fun p => hDphiNorm p.1 p.2) hDuNorm
  have hhessianCurry : HolderWith
      (c2PullbackHessianHolderConst K1 K2
        (C * L ^ (alpha : Real)) (C * L ^ (alpha : Real))
        M1 M2 C C) alpha
      (fun p : Q => c2PullbackHessian
        (fderiv Real phi p.1.space)
        (hessianCurryEquiv V W
          (iteratedFDeriv Real 2 phi p.1.space))
        (continuousMultilinearCurryFin1 Real W F
          (parabolicSpatialJet 1 u (parabolicMap phi p.1)))
        (hessianCurryEquiv W F
          (parabolicSpatialJet 2 u (parabolicMap phi p.1)))) := by
    exact holderWith_c2PullbackHessian hDphiHolder hD2phiHolder
      hDuQ hD2uQ (fun p => hDphiNorm p.1 p.2)
      (fun p => hD2phiNorm p.1 p.2) hDuNorm hD2uNorm
  have hgradient : HolderWith
      (c1PullbackGradientHolderConst K1
        (C * L ^ (alpha : Real)) M1 C) alpha
      (Q.domRestrict (parabolicSpatialJet 1 w)) := by
    have hcomp :=
      (continuousMultilinearCurryFin1 Real V F).symm.lipschitzWith.holderWith.comp
        hgradientCurry
    have hfun : (Q.domRestrict (parabolicSpatialJet 1 w)) =
        ((continuousMultilinearCurryFin1 Real V F).symm ∘
          fun p : Q => c1PullbackGradient
            (fderiv Real phi p.1.space)
            (continuousMultilinearCurryFin1 Real W F
              (parabolicSpatialJet 1 u (parabolicMap phi p.1)))) := by
      funext p
      apply (continuousMultilinearCurryFin1 Real V F).injective
      simp only [Function.comp_apply, Set.domRestrict_apply,
        LinearIsometryEquiv.apply_symm_apply]
      exact
        continuousMultilinearCurryFin1_parabolicSpatialJet_one_parabolicSpatialPullback
          ((hu.1 (parabolicMap phi p.1) (hQR p.2)).differentiableAt
            (by norm_num))
          ((hphi p.1 p.2).differentiableAt (by norm_num))
    rw [hfun]
    simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul] using hcomp
  have hhessian : HolderWith
      (c2PullbackHessianHolderConst K1 K2
        (C * L ^ (alpha : Real)) (C * L ^ (alpha : Real))
        M1 M2 C C) alpha
      (Q.domRestrict (parabolicSpatialJet 2 w)) := by
    have hcomp := (hessianCurryEquiv V F).symm.lipschitzWith.holderWith.comp
      hhessianCurry
    have hfun : (Q.domRestrict (parabolicSpatialJet 2 w)) =
        ((hessianCurryEquiv V F).symm ∘
          fun p : Q => c2PullbackHessian
            (fderiv Real phi p.1.space)
            (hessianCurryEquiv V W
              (iteratedFDeriv Real 2 phi p.1.space))
            (continuousMultilinearCurryFin1 Real W F
              (parabolicSpatialJet 1 u (parabolicMap phi p.1)))
            (hessianCurryEquiv W F
              (parabolicSpatialJet 2 u (parabolicMap phi p.1)))) := by
      funext p
      apply (hessianCurryEquiv V F).injective
      simp only [Function.comp_apply, Set.domRestrict_apply,
        LinearIsometryEquiv.apply_symm_apply]
      exact hessianCurryEquiv_parabolicSpatialJet_two_parabolicSpatialPullback
        (hu.1 (parabolicMap phi p.1) (hQR p.2)) (hphi p.1 p.2)
    rw [hfun]
    simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul] using hcomp
  have hvalue : HolderWith (C * L ^ (alpha : Real)) alpha
      (Q.domRestrict (fun p => w p.time p.space)) := by
    intro p q
    simpa only [w, parabolicSpatialPullback_apply, parabolicMap, parabolicPoint_time,
      parabolicPoint_space, Function.comp_apply, Set.domRestrict_apply, mul_one] using
        ((parabolicValue_holderWith_restrict_of_lower_jets hsource).comp
          hmapLip.holderWith) p q
  have htimeHolder : HolderWith (C * L ^ (alpha : Real)) alpha
      (Q.domRestrict (parabolicTimeDerivative w)) := by
    intro p q
    simpa only [w, parabolicTimeDerivative_parabolicSpatialPullback,
      Function.comp_apply, Set.domRestrict_apply, mul_one] using
        ((parabolicTimeDerivative_holderWith_restrict hbase).comp
          hmapLip.holderWith) p q
  let Cspatial : Nat → NNReal := fun j => match j with
    | 0 => C
    | 1 => C * M1
    | 2 => C * M2 + C * M1 ^ 2
    | _ => 0
  have hspatial : ∀ j < 3, ∀ p ∈ Q,
      ‖parabolicSpatialJet j w p‖ ≤ Cspatial j := by
    intro j hj p hp
    interval_cases j
    · dsimp only [Cspatial]
      unfold parabolicSpatialJet w parabolicSpatialPullback
      rw [norm_iteratedFDeriv_zero]
      simpa only [parabolicSpatialJet, parabolicMap_time,
        parabolicMap_space, norm_iteratedFDeriv_zero] using
        parabolicSpatialJet_norm_le (j := 0) hbase (by norm_num) (hQR hp)
    · dsimp only [Cspatial]
      calc ‖parabolicSpatialJet 1 w p‖
          = ‖continuousMultilinearCurryFin1 Real V F
              (parabolicSpatialJet 1 w p)‖ :=
            ((continuousMultilinearCurryFin1 Real V F).norm_map
              (parabolicSpatialJet 1 w p)).symm
        _ = ‖c1PullbackGradient (fderiv Real phi p.space)
              (continuousMultilinearCurryFin1 Real W F
                (parabolicSpatialJet 1 u (parabolicMap phi p)))‖ := by
            rw [continuousMultilinearCurryFin1_parabolicSpatialJet_one_parabolicSpatialPullback
              ((hu.1 (parabolicMap phi p) (hQR hp)).differentiableAt
                (by norm_num))
              ((hphi p hp).differentiableAt (by norm_num))]
        _ ≤ (C : Real) * (M1 : Real) :=
            (norm_c1PullbackGradient_le _ _).trans
              (mul_le_mul (hDuNorm ⟨p, hp⟩) (hDphiNorm p hp)
                (norm_nonneg _) (NNReal.coe_nonneg C))
    · dsimp only [Cspatial]
      calc ‖parabolicSpatialJet 2 w p‖
          = ‖hessianCurryEquiv V F (parabolicSpatialJet 2 w p)‖ :=
            ((hessianCurryEquiv V F).norm_map
              (parabolicSpatialJet 2 w p)).symm
        _ = ‖c2PullbackHessian (fderiv Real phi p.space)
              (hessianCurryEquiv V W (iteratedFDeriv Real 2 phi p.space))
              (continuousMultilinearCurryFin1 Real W F
                (parabolicSpatialJet 1 u (parabolicMap phi p)))
              (hessianCurryEquiv W F
                (parabolicSpatialJet 2 u (parabolicMap phi p)))‖ := by
            rw [hessianCurryEquiv_parabolicSpatialJet_two_parabolicSpatialPullback
              (hu.1 (parabolicMap phi p) (hQR hp)) (hphi p hp)]
        _ ≤ (C : Real) * (M2 : Real) + (C : Real) * (M1 : Real) ^ 2 :=
            (norm_c2PullbackHessian_le _ _ _ _).trans
              (add_le_add
                (mul_le_mul (hDuNorm ⟨p, hp⟩) (hD2phiNorm p hp)
                  (norm_nonneg _) (NNReal.coe_nonneg C))
                (mul_le_mul (hD2uNorm ⟨p, hp⟩)
                  (pow_le_pow_left₀ (norm_nonneg (fderiv Real phi p.space))
                    (hDphiNorm p hp) 2)
                  (pow_nonneg (norm_nonneg (fderiv Real phi p.space)) 2)
                  (NNReal.coe_nonneg C)))
  have htime : ∀ p ∈ Q, ‖parabolicTimeDerivative w p‖ ≤ C := by
    intro p hp
    dsimp only [w]
    rw [parabolicTimeDerivative_parabolicSpatialPullback]
    exact parabolicTimeDerivative_norm_le hbase (hQR hp)
  have hgaugeRaw := eParabolicC2HolderGaugeOn_le Cspatial C
    (c2PullbackHessianHolderConst K1 K2
      (C * L ^ (alpha : Real)) (C * L ^ (alpha : Real))
      M1 M2 C C)
    (C * L ^ (alpha : Real)) hspatial htime hhessian htimeHolder
  have hgauge : eParabolicC2HolderGaugeOn alpha Q w ≤
      parabolicSpatialPullbackGaugeConst alpha L C K1 K2 M1 M2 := by
    refine hgaugeRaw.trans_eq ?_
    unfold Cspatial parabolicSpatialPullbackGaugeConst
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  have hlower := eParabolicC2HolderGaugeWithLowerJetsOn_le
    (parabolicSpatialPullbackGaugeConst alpha L C K1 K2 M1 M2)
    (C * L ^ (alpha : Real))
    (c1PullbackGradientHolderConst K1
      (C * L ^ (alpha : Real)) M1 C)
    hgauge hvalue hgradient
  change eParabolicC2HolderGaugeWithLowerJetsOn alpha Q w ≤
    (parabolicSpatialPullbackGaugeWithLowerJetsConst alpha L C K1 K2 M1 M2 : NNReal)
  convert hlower using 1
  norm_cast

theorem eParabolicC2HolderGaugeWithLowerJetsOn_parabolicSpatialPullback_le_of_lipschitzWith
    {Q : Set (ParabolicPoint V)} {R : Set (ParabolicPoint W)}
    {phi : V → W} {u : Real → W → F}
    {alpha L C K1 K2 M1 M2 : NNReal}
    (hL : 1 ≤ L)
    (hphiLip : LipschitzWith L phi)
    (hQR : MapsTo (parabolicMap phi) Q R)
    (hphi : ∀ p ∈ Q, ContDiffAt Real 2 phi p.space)
    (hDphiHolder : HolderWith K1 alpha
      (Q.domRestrict (fun p => fderiv Real phi p.space)))
    (hD2phiHolder : HolderWith K2 alpha
      (Q.domRestrict (fun p => hessianCurryEquiv V W
        (iteratedFDeriv Real 2 phi p.space))))
    (hDphiNorm : ∀ p ∈ Q, ‖fderiv Real phi p.space‖ ≤ M1)
    (hD2phiNorm : ∀ p ∈ Q,
      ‖hessianCurryEquiv V W (iteratedFDeriv Real 2 phi p.space)‖ ≤ M2)
    (hu : IsParabolicC2On R u)
    (hsource : eParabolicC2HolderGaugeWithLowerJetsOn alpha R u ≤ C) :
    eParabolicC2HolderGaugeWithLowerJetsOn alpha Q
        (parabolicSpatialPullback phi u) ≤
      parabolicSpatialPullbackGaugeWithLowerJetsConst
        alpha L C K1 K2 M1 M2 := by
  have hmapLip : LipschitzWith L
      (fun p : Q => (⟨parabolicMap phi p.1, hQR p.2⟩ : R)) := by
    exact LipschitzWith.subtype_mk
      ((lipschitzWith_parabolicMap hL hphiLip).restrict Q)
      (fun p => hQR p.2)
  exact eParabolicC2HolderGaugeWithLowerJetsOn_parabolicSpatialPullback_le
    hQR hmapLip hphi hDphiHolder hD2phiHolder hDphiNorm hD2phiNorm hu hsource

theorem exists_eParabolicC2HolderGaugeWithLowerJetsOn_parabolicSpatialPullback_le_mul_of_contDiffOn
    {s U : Set V} (hs : IsCompact s) (hsconv : Convex Real s)
    (hU : IsOpen U) (hsU : s ⊆ U)
    {phi : V → W} (hphi : ContDiffOn Real 3 phi U)
    {alpha : NNReal} (halpha : alpha ≤ 1) (J : Set Real) :
    ∃ Kpull : NNReal,
      ∀ {R : Set (ParabolicPoint W)} {u : Real → W → F},
        MapsTo (parabolicMap phi) (parabolicCylinder J s) R →
        IsParabolicC2On R u →
        eParabolicC2HolderGaugeWithLowerJetsOn alpha
            (parabolicCylinder J s) (parabolicSpatialPullback phi u) ≤
          Kpull * eParabolicC2HolderGaugeWithLowerJetsOn alpha R u := by
  obtain ⟨L, K1, K2, M1, M2, hL, hphiLip, hDphiHolder,
      hD2phiHolder, hDphiNorm, hD2phiNorm⟩ :=
    exists_c2Pullback_schauder_bounds_on_compact_convex_of_contDiffOn
      hs hsconv hU hsU hphi halpha J
  let K0 := parabolicSpatialPullbackGaugeWithLowerJetsFactor
    alpha L K1 K2 M1 M2
  let Kpull : NNReal := max 1 K0
  refine ⟨Kpull, ?_⟩
  intro R u hQR hu
  have hparabolicLip : LipschitzOnWith L (parabolicMap phi)
      (parabolicCylinder J s) :=
    lipschitzOnWith_parabolicMap hL hphiLip J
  have hmapLip : LipschitzWith L
      (fun p : parabolicCylinder J s =>
        (⟨parabolicMap phi p.1, hQR p.2⟩ : R)) := by
    exact LipschitzWith.subtype_mk
      (lipschitzOnWith_iff_restrict.mp hparabolicLip)
      (fun p => hQR p.2)
  let sourceGauge :=
    eParabolicC2HolderGaugeWithLowerJetsOn alpha R u
  by_cases htop : sourceGauge = ⊤
  · have hKpullPos : 0 < Kpull :=
      lt_of_lt_of_le zero_lt_one (le_max_left 1 K0)
    have hKpullNe : (Kpull : ENNReal) ≠ 0 := by
      exact_mod_cast hKpullPos.ne'
    simp only [sourceGauge, htop, ENNReal.mul_top hKpullNe, le_top]
  · let C : NNReal := sourceGauge.toNNReal
    have hsourceEq : (C : ENNReal) = sourceGauge :=
      ENNReal.coe_toNNReal htop
    have hsource :
        eParabolicC2HolderGaugeWithLowerJetsOn alpha R u ≤ C := by
      rw [hsourceEq]
    have hraw :=
      eParabolicC2HolderGaugeWithLowerJetsOn_parabolicSpatialPullback_le
        hQR hmapLip
        (fun p hp => ((hphi p.space (hsU hp.2)).contDiffAt
          (hU.mem_nhds (hsU hp.2))).of_le (by norm_num))
        hDphiHolder hD2phiHolder hDphiNorm hD2phiNorm hu hsource
    have hfactor :
        (parabolicSpatialPullbackGaugeWithLowerJetsConst
          alpha L C K1 K2 M1 M2 : ENNReal) =
        (K0 : ENNReal) * C := by
      exact_mod_cast
        parabolicSpatialPullbackGaugeWithLowerJetsConst_eq_factor_mul
          alpha L C K1 K2 M1 M2
    calc
      eParabolicC2HolderGaugeWithLowerJetsOn alpha
          (parabolicCylinder J s) (parabolicSpatialPullback phi u) ≤
          (K0 : ENNReal) * C := hraw.trans_eq hfactor
      _ ≤ (Kpull : ENNReal) * C := by
        gcongr
        exact_mod_cast (le_max_right 1 K0)
      _ = (Kpull : ENNReal) * sourceGauge := by rw [hsourceEq]

theorem exists_eParabolicC2HolderGaugeWithLowerJetsOn_parabolicSpatialPullback_le_of_contDiffOn
    {s U : Set V} (hs : IsCompact s) (hsconv : Convex Real s)
    (hU : IsOpen U) (hsU : s ⊆ U)
    {phi : V → W} (hphi : ContDiffOn Real 3 phi U)
    {alpha : NNReal} (halpha : alpha ≤ 1) (J : Set Real)
    {R : Set (ParabolicPoint W)} {u : Real → W → F}
    (hQR : MapsTo (parabolicMap phi) (parabolicCylinder J s) R)
    (hu : IsParabolicC2On R u) {C : NNReal}
    (hsource : eParabolicC2HolderGaugeWithLowerJetsOn alpha R u ≤ C) :
    ∃ Kpull : NNReal,
      eParabolicC2HolderGaugeWithLowerJetsOn alpha
          (parabolicCylinder J s) (parabolicSpatialPullback phi u) ≤
        Kpull * C := by
  obtain ⟨Kpull, hpull⟩ :=
    exists_eParabolicC2HolderGaugeWithLowerJetsOn_parabolicSpatialPullback_le_mul_of_contDiffOn
      (F := F) hs hsconv hU hsU hphi halpha J
  refine ⟨Kpull, (hpull hQR hu).trans ?_⟩
  exact mul_le_mul_right hsource Kpull

theorem exists_eParabolicC2HolderGaugeWithLowerJetsOn_parabolicSpatialPullback_le_mul
    {s : Set V} (hs : IsCompact s) (hsconv : Convex Real s)
    {phi : V → W} (hphi : ContDiff Real 3 phi)
    {alpha : NNReal} (halpha : alpha ≤ 1) (J : Set Real) :
    ∃ Kpull : NNReal,
      ∀ {R : Set (ParabolicPoint W)} {u : Real → W → F},
        MapsTo (parabolicMap phi) (parabolicCylinder J s) R →
        IsParabolicC2On R u →
        eParabolicC2HolderGaugeWithLowerJetsOn alpha
            (parabolicCylinder J s) (parabolicSpatialPullback phi u) ≤
          Kpull * eParabolicC2HolderGaugeWithLowerJetsOn alpha R u := by
  exact
    exists_eParabolicC2HolderGaugeWithLowerJetsOn_parabolicSpatialPullback_le_mul_of_contDiffOn
      (F := F) hs hsconv isOpen_univ (subset_univ s) hphi.contDiffOn
      halpha J

theorem exists_eParabolicC2HolderGaugeWithLowerJetsOn_parabolicSpatialPullback_le
    {s : Set V} (hs : IsCompact s) (hsconv : Convex Real s)
    {phi : V → W} (hphi : ContDiff Real 3 phi)
    {alpha : NNReal} (halpha : alpha ≤ 1) (J : Set Real)
    {R : Set (ParabolicPoint W)} {u : Real → W → F}
    (hQR : MapsTo (parabolicMap phi) (parabolicCylinder J s) R)
    (hu : IsParabolicC2On R u) {C : NNReal}
    (hsource : eParabolicC2HolderGaugeWithLowerJetsOn alpha R u ≤ C) :
    ∃ Kpull : NNReal,
      eParabolicC2HolderGaugeWithLowerJetsOn alpha
          (parabolicCylinder J s) (parabolicSpatialPullback phi u) ≤
        Kpull * C := by
  exact
    exists_eParabolicC2HolderGaugeWithLowerJetsOn_parabolicSpatialPullback_le_of_contDiffOn
      hs hsconv isOpen_univ (subset_univ s) hphi.contDiffOn halpha J
      hQR hu hsource

end DifferentialGeometry.Analysis.Schauder

end
