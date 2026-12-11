module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.Nondivergence.LowerOrder
public import DifferentialGeometry.Analysis.Schauder.Holder.CompactRegularity
public import DifferentialGeometry.Analysis.Calculus.Retraction.Ball
public import DifferentialGeometry.Analysis.Schauder.Holder.Composition

@[expose] public section

section

noncomputable section

open Real Set
open DifferentialGeometry.Analysis.Calculus
open scoped InnerProductSpace NNReal

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean.Nondivergence

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace Real V]
  [NormedAddCommGroup F]

def parabolicTimeCenteredBallRetraction (tau R : Real) :
    Schauder.ParabolicPoint V → Schauder.ParabolicPoint V :=
  fun p ↦ Schauder.parabolicPoint (p.time - tau) (ballRetraction R p.space)

def parabolicBallRetraction (R : Real) :
    Schauder.ParabolicPoint V → Schauder.ParabolicPoint V :=
  parabolicTimeCenteredBallRetraction 0 R

def parabolicTimeCenteredBallRetractionExtension
    (tau R : Real) (f : Schauder.ParabolicPoint V → F) :
    Schauder.ParabolicPoint V → F :=
  f ∘ parabolicTimeCenteredBallRetraction tau R

def parabolicBallRetractionExtension
    (R : Real) (f : Schauder.ParabolicPoint V → F) :
    Schauder.ParabolicPoint V → F :=
  parabolicTimeCenteredBallRetractionExtension 0 R f

@[simp]
theorem parabolicTimeCenteredBallRetraction_apply
    (tau R : Real) (p : Schauder.ParabolicPoint V) :
    parabolicTimeCenteredBallRetraction tau R p =
      Schauder.parabolicPoint (p.time - tau) (ballRetraction R p.space) :=
  rfl

@[simp]
theorem parabolicTimeCenteredBallRetraction_time
    (tau R : Real) (p : Schauder.ParabolicPoint V) :
    (parabolicTimeCenteredBallRetraction tau R p).time = p.time - tau :=
  rfl

@[simp]
theorem parabolicTimeCenteredBallRetraction_space
    (tau R : Real) (p : Schauder.ParabolicPoint V) :
    (parabolicTimeCenteredBallRetraction tau R p).space =
      ballRetraction R p.space :=
  rfl

omit [NormedAddCommGroup F] in
@[simp]
theorem parabolicTimeCenteredBallRetractionExtension_apply
    (tau R : Real) (f : Schauder.ParabolicPoint V → F) (p : Schauder.ParabolicPoint V) :
    parabolicTimeCenteredBallRetractionExtension tau R f p =
      f (parabolicTimeCenteredBallRetraction tau R p) :=
  rfl

@[simp]
theorem parabolicBallRetraction_apply
    (R : Real) (p : Schauder.ParabolicPoint V) :
    parabolicBallRetraction R p =
      Schauder.parabolicPoint p.time (ballRetraction R p.space) := by
  simp only [parabolicBallRetraction,
    parabolicTimeCenteredBallRetraction_apply, sub_zero]

theorem parabolicBallRetraction_time
    (R : Real) (p : Schauder.ParabolicPoint V) :
    (parabolicBallRetraction R p).time = p.time :=
  by simp only [parabolicBallRetraction,
    parabolicTimeCenteredBallRetraction_time, sub_zero]

@[simp]
theorem parabolicBallRetraction_space
    (R : Real) (p : Schauder.ParabolicPoint V) :
    (parabolicBallRetraction R p).space = ballRetraction R p.space :=
  rfl

omit [NormedAddCommGroup F] in
@[simp]
theorem parabolicBallRetractionExtension_apply
    (R : Real) (f : Schauder.ParabolicPoint V → F) (p : Schauder.ParabolicPoint V) :
    parabolicBallRetractionExtension R f p =
      f (parabolicBallRetraction R p) :=
  rfl

theorem lipschitzWith_one_parabolicTimeCenteredBallRetraction
    (tau : Real) {R : Real} (hR : 0 ≤ R) :
    LipschitzWith 1
      (parabolicTimeCenteredBallRetraction (V := V) tau R) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [NNReal.coe_one, one_mul, ← Schauder.parabolicPoint_time_space p,
    ← Schauder.parabolicPoint_time_space q,
    parabolicTimeCenteredBallRetraction_apply,
    parabolicTimeCenteredBallRetraction_apply,
    Schauder.dist_parabolicPoint, Schauder.dist_parabolicPoint]
  change max (|(p.time - tau) - (q.time - tau)| ^ (1 / 2 : Real))
      (dist (ballRetraction R p.space) (ballRetraction R q.space)) ≤
    max (|p.time - q.time| ^ (1 / 2 : Real)) (dist p.space q.space)
  have hspace :=
    (lipschitzWith_one_ballRetraction (X := V) hR).dist_le_mul
      p.space q.space
  rw [NNReal.coe_one, one_mul] at hspace
  apply max_le
  · rw [show (p.time - tau) - (q.time - tau) = p.time - q.time by ring]
    exact le_max_left _ _
  · exact hspace.trans (le_max_right _ _)

theorem lipschitzWith_one_parabolicBallRetraction
    {R : Real} (hR : 0 ≤ R) :
    LipschitzWith 1 (parabolicBallRetraction (V := V) R) := by
  simpa only [parabolicBallRetraction] using
    lipschitzWith_one_parabolicTimeCenteredBallRetraction (V := V) 0 hR

theorem parabolicBallRetraction_eq_self_of_mem_closedBall
    {R : Real} {p : Schauder.ParabolicPoint V}
    (hp : p.space ∈ Metric.closedBall (0 : V) R) :
    parabolicBallRetraction R p = p := by
  have hnorm : ‖p.space‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hp
  rw [parabolicBallRetraction_apply,
    ballRetraction_eq_self_of_mem hnorm, Schauder.parabolicPoint_time_space]

theorem parabolicBallRetraction_mapsTo_parabolicCylinder_closedBall
    {J : Set Real} {R : Real} (hR : 0 ≤ R) :
    MapsTo (parabolicBallRetraction (V := V) R)
      (Schauder.parabolicCylinder J Set.univ)
      (Schauder.parabolicCylinder J (Metric.closedBall 0 R)) := by
  intro p hp
  refine ⟨?_, ?_⟩
  · simpa only [parabolicBallRetraction_time] using hp.1
  · simpa only [parabolicBallRetraction_space, Metric.mem_closedBall,
      dist_zero_right] using ballRetraction_mem_closedBall hR p.space

theorem parabolicTimeCenteredBallRetraction_mem_ball
    (tau : Real) {R S : Real} (hR : 0 ≤ R) (hRS : R < S)
    {p : Schauder.ParabolicPoint V}
    (htime : |p.time - tau| ^ (1 / 2 : Real) < S) :
    parabolicTimeCenteredBallRetraction tau R p ∈
      Metric.ball (Schauder.parabolicPoint 0 0) S := by
  rw [Metric.mem_ball, ← Schauder.parabolicPoint_time_space p,
    parabolicTimeCenteredBallRetraction_apply, Schauder.dist_parabolicPoint]
  apply max_lt
  · rw [Schauder.parabolicPoint_time, sub_zero]
    exact htime
  · rw [dist_zero_right]
    exact (ballRetraction_mem_closedBall hR p.space).trans_lt hRS

theorem parabolicBallRetraction_mem_ball
    {R S : Real} (hR : 0 ≤ R) (hRS : R < S)
    {p : Schauder.ParabolicPoint V}
    (htime : |p.time| ^ (1 / 2 : Real) < S) :
    parabolicBallRetraction R p ∈
      Metric.ball (Schauder.parabolicPoint 0 0) S := by
  exact parabolicTimeCenteredBallRetraction_mem_ball 0 hR hRS
    (by simpa only [sub_zero] using htime)

theorem parabolicTimeCenteredBallRetraction_mapsTo_ball
    (tau : Real) {J : Set Real} {R S : Real}
    (hR : 0 ≤ R) (hRS : R < S)
    (htime : ∀ t ∈ J, |t - tau| ^ (1 / 2 : Real) < S) :
    MapsTo (parabolicTimeCenteredBallRetraction (V := V) tau R)
      (Schauder.parabolicCylinder J Set.univ)
      (Metric.ball (Schauder.parabolicPoint 0 0) S) := by
  intro p hp
  exact parabolicTimeCenteredBallRetraction_mem_ball tau hR hRS
    (htime p.time hp.1)

theorem parabolicBallRetraction_mapsTo_ball
    {J : Set Real} {R S : Real} (hR : 0 ≤ R) (hRS : R < S)
    (htime : ∀ t ∈ J, |t| ^ (1 / 2 : Real) < S) :
    MapsTo (parabolicBallRetraction (V := V) R)
      (Schauder.parabolicCylinder J Set.univ)
      (Metric.ball (Schauder.parabolicPoint 0 0) S) := by
  have htime' : ∀ t ∈ J, |t - 0| ^ (1 / 2 : Real) < S := by
    intro t ht
    simpa only [sub_zero] using htime t ht
  simpa only [parabolicBallRetraction, sub_zero] using
    parabolicTimeCenteredBallRetraction_mapsTo_ball
      (V := V) 0 hR hRS htime'

omit [NormedAddCommGroup F] in
theorem parabolicTimeCenteredBallRetractionExtension_eq_of_mem_closedBall
    (tau : Real) {R : Real} (f : Schauder.ParabolicPoint V → F)
    {p : Schauder.ParabolicPoint V}
    (hp : p.space ∈ Metric.closedBall (0 : V) R) :
    parabolicTimeCenteredBallRetractionExtension tau R f p =
      f (Schauder.parabolicPoint (p.time - tau) p.space) := by
  rw [parabolicTimeCenteredBallRetractionExtension_apply,
    parabolicTimeCenteredBallRetraction_apply,
    ballRetraction_eq_self_of_mem]
  simpa only [Metric.mem_closedBall, dist_zero_right] using hp

omit [NormedAddCommGroup F] in
theorem parabolicBallRetractionExtension_eq_of_mem_closedBall
    {R : Real} (f : Schauder.ParabolicPoint V → F) {p : Schauder.ParabolicPoint V}
    (hp : p.space ∈ Metric.closedBall (0 : V) R) :
    parabolicBallRetractionExtension R f p = f p := by
  simpa only [parabolicBallRetractionExtension,
    parabolicTimeCenteredBallRetractionExtension_eq_of_mem_closedBall,
    sub_zero, Schauder.parabolicPoint_time_space] using
    parabolicTimeCenteredBallRetractionExtension_eq_of_mem_closedBall
      0 f hp

theorem parabolicTimeCenteredBallRetractionExtension_holderWith
    (tau : Real) {J : Set Real} {R S : Real}
    (hR : 0 ≤ R) (hRS : R < S)
    (htime : ∀ t ∈ J, |t - tau| ^ (1 / 2 : Real) < S)
    {alpha K : NNReal} (f : Schauder.ParabolicPoint V → F)
    (hf : HolderWith K alpha
      ((Metric.ball (Schauder.parabolicPoint 0 0) S).domRestrict f)) :
    HolderWith K alpha
      ((Schauder.parabolicCylinder J Set.univ).domRestrict
        (parabolicTimeCenteredBallRetractionExtension tau R f)) := by
  have hresult := Schauder.holderWith_restrict_comp_of_lipschitzWith
    (parabolicTimeCenteredBallRetraction tau R) f
    (lipschitzWith_one_parabolicTimeCenteredBallRetraction tau hR)
    (parabolicTimeCenteredBallRetraction_mapsTo_ball tau hR hRS htime) hf
  simpa only [parabolicTimeCenteredBallRetractionExtension, mul_one,
    NNReal.one_rpow] using hresult

theorem parabolicBallRetractionExtension_holderWith
    {J : Set Real} {R S : Real} (hR : 0 ≤ R) (hRS : R < S)
    (htime : ∀ t ∈ J, |t| ^ (1 / 2 : Real) < S)
    {alpha K : NNReal} (f : Schauder.ParabolicPoint V → F)
    (hf : HolderWith K alpha
      ((Metric.ball (Schauder.parabolicPoint 0 0) S).domRestrict f)) :
    HolderWith K alpha
      ((Schauder.parabolicCylinder J Set.univ).domRestrict
        (parabolicBallRetractionExtension R f)) := by
  have htime' : ∀ t ∈ J, |t - 0| ^ (1 / 2 : Real) < S := by
    intro t ht
    simpa only [sub_zero] using htime t ht
  simpa only [parabolicBallRetractionExtension, sub_zero] using
    parabolicTimeCenteredBallRetractionExtension_holderWith
      0 hR hRS htime' f hf

theorem norm_parabolicTimeCenteredBallRetractionExtension_le
    (tau : Real) {J : Set Real} {R S : Real}
    (hR : 0 ≤ R) (hRS : R < S)
    (htime : ∀ t ∈ J, |t - tau| ^ (1 / 2 : Real) < S)
    {B : NNReal} (f : Schauder.ParabolicPoint V → F)
    (hf : ∀ p, p ∈ Metric.ball (Schauder.parabolicPoint 0 0) S → ‖f p‖ ≤ B) :
    ∀ p, p ∈ Schauder.parabolicCylinder J Set.univ →
      ‖parabolicTimeCenteredBallRetractionExtension tau R f p‖ ≤ B := by
  intro p hp
  rw [parabolicTimeCenteredBallRetractionExtension_apply]
  exact hf _
    (parabolicTimeCenteredBallRetraction_mapsTo_ball tau hR hRS htime hp)

theorem norm_parabolicBallRetractionExtension_le
    {J : Set Real} {R S : Real} (hR : 0 ≤ R) (hRS : R < S)
    (htime : ∀ t ∈ J, |t| ^ (1 / 2 : Real) < S)
    {B : NNReal} (f : Schauder.ParabolicPoint V → F)
    (hf : ∀ p, p ∈ Metric.ball (Schauder.parabolicPoint 0 0) S → ‖f p‖ ≤ B) :
    ∀ p, p ∈ Schauder.parabolicCylinder J Set.univ →
      ‖parabolicBallRetractionExtension R f p‖ ≤ B := by
  have htime' : ∀ t ∈ J, |t - 0| ^ (1 / 2 : Real) < S := by
    intro t ht
    simpa only [sub_zero] using htime t ht
  simpa only [parabolicBallRetractionExtension, sub_zero] using
    norm_parabolicTimeCenteredBallRetractionExtension_le
      0 hR hRS htime' f hf

theorem norm_sub_parabolicTimeCenteredBallRetractionExtension_le
    (tau : Real) {J : Set Real} {R S : Real}
    (hR : 0 ≤ R) (hRS : R < S)
    (htime : ∀ t ∈ J, |t - tau| ^ (1 / 2 : Real) < S)
    {omega : NNReal} (f0 : F) (f : Schauder.ParabolicPoint V → F)
    (hf : ∀ p, p ∈ Metric.ball (Schauder.parabolicPoint 0 0) S →
      ‖f0 - f p‖ ≤ omega) :
    ∀ p, p ∈ Schauder.parabolicCylinder J Set.univ →
      ‖f0 - parabolicTimeCenteredBallRetractionExtension tau R f p‖ ≤
        omega := by
  intro p hp
  rw [parabolicTimeCenteredBallRetractionExtension_apply]
  exact hf _
    (parabolicTimeCenteredBallRetraction_mapsTo_ball tau hR hRS htime hp)

theorem norm_sub_parabolicBallRetractionExtension_le
    {J : Set Real} {R S : Real} (hR : 0 ≤ R) (hRS : R < S)
    (htime : ∀ t ∈ J, |t| ^ (1 / 2 : Real) < S)
    {omega : NNReal} (f0 : F) (f : Schauder.ParabolicPoint V → F)
    (hf : ∀ p, p ∈ Metric.ball (Schauder.parabolicPoint 0 0) S →
      ‖f0 - f p‖ ≤ omega) :
    ∀ p, p ∈ Schauder.parabolicCylinder J Set.univ →
      ‖f0 - parabolicBallRetractionExtension R f p‖ ≤ omega := by
  have htime' : ∀ t ∈ J, |t - 0| ^ (1 / 2 : Real) < S := by
    intro t ht
    simpa only [sub_zero] using htime t ht
  simpa only [parabolicBallRetractionExtension, sub_zero] using
    norm_sub_parabolicTimeCenteredBallRetractionExtension_le
      0 hR hRS htime' f0 f hf

end DifferentialGeometry.Analysis.Parabolic.Euclidean.Nondivergence

end

end

noncomputable section

open Matrix Real Set
open scoped NNReal RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Analysis.Schauder

abbrev Nondivergence.Localization.Euc (n : Type*) := EuclideanSpace Real n

variable {n : Type*} [Fintype n] [DecidableEq n]

def parabolicMatrixCoefficientRescaleExtension
    (tau R : Real) (rho : NNReal) (p0 : ParabolicPoint (Nondivergence.Localization.Euc n))
    (principal : n → n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real) :
    n → n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real :=
  fun i j ↦ Nondivergence.parabolicTimeCenteredBallRetractionExtension tau R
    (parabolicMatrixCoefficientRescale rho p0 principal i j)

def parabolicDriftCoefficientRescaleExtension
    (tau R : Real) (rho : NNReal) (p0 : ParabolicPoint (Nondivergence.Localization.Euc n))
    (drift : n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real) :
    n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real :=
  fun i ↦ Nondivergence.parabolicTimeCenteredBallRetractionExtension tau R
    (parabolicDriftCoefficientRescale rho p0 drift i)

def parabolicPotentialCoefficientRescaleExtension
    (tau R : Real) (rho : NNReal) (p0 : ParabolicPoint (Nondivergence.Localization.Euc n))
    (potential : ParabolicPoint (Nondivergence.Localization.Euc n) → Real) :
    ParabolicPoint (Nondivergence.Localization.Euc n) → Real :=
  Nondivergence.parabolicTimeCenteredBallRetractionExtension tau R
    (parabolicPotentialCoefficientRescale rho p0 potential)

omit [DecidableEq n] in
@[simp]
theorem parabolicMatrixCoefficientRescaleExtension_apply
    (tau R : Real) (rho : NNReal) (p0 : ParabolicPoint (Nondivergence.Localization.Euc n))
    (principal : n → n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (i j : n) (p : ParabolicPoint (Nondivergence.Localization.Euc n)) :
    parabolicMatrixCoefficientRescaleExtension
        tau R rho p0 principal i j p =
      parabolicMatrixCoefficientRescale rho p0 principal i j
        (Nondivergence.parabolicTimeCenteredBallRetraction tau R p) :=
  rfl

omit [DecidableEq n] in
@[simp]
theorem parabolicDriftCoefficientRescaleExtension_apply
    (tau R : Real) (rho : NNReal) (p0 : ParabolicPoint (Nondivergence.Localization.Euc n))
    (drift : n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (i : n) (p : ParabolicPoint (Nondivergence.Localization.Euc n)) :
    parabolicDriftCoefficientRescaleExtension tau R rho p0 drift i p =
      parabolicDriftCoefficientRescale rho p0 drift i
        (Nondivergence.parabolicTimeCenteredBallRetraction tau R p) :=
  rfl

omit [DecidableEq n] in
@[simp]
theorem parabolicPotentialCoefficientRescaleExtension_apply
    (tau R : Real) (rho : NNReal) (p0 : ParabolicPoint (Nondivergence.Localization.Euc n))
    (potential : ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (p : ParabolicPoint (Nondivergence.Localization.Euc n)) :
    parabolicPotentialCoefficientRescaleExtension
        tau R rho p0 potential p =
      parabolicPotentialCoefficientRescale rho p0 potential
        (Nondivergence.parabolicTimeCenteredBallRetraction tau R p) :=
  rfl

omit [DecidableEq n] in
theorem parabolicMatrixCoefficientRescaleExtension_eq_of_mem_closedBall
    (tau : Real) {R : Real} (rho : NNReal)
    (p0 : ParabolicPoint (Nondivergence.Localization.Euc n))
    (principal : n → n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (i j : n) {p : ParabolicPoint (Nondivergence.Localization.Euc n)}
    (hp : p.space ∈ Metric.closedBall (0 : Nondivergence.Localization.Euc n) R) :
    parabolicMatrixCoefficientRescaleExtension
        tau R rho p0 principal i j p =
      parabolicMatrixCoefficientRescale rho p0 principal i j
        (parabolicPoint (p.time - tau) p.space) := by
  exact Nondivergence.parabolicTimeCenteredBallRetractionExtension_eq_of_mem_closedBall
    tau _ hp

omit [DecidableEq n] in
theorem parabolicDriftCoefficientRescaleExtension_eq_of_mem_closedBall
    (tau : Real) {R : Real} (rho : NNReal)
    (p0 : ParabolicPoint (Nondivergence.Localization.Euc n))
    (drift : n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (i : n) {p : ParabolicPoint (Nondivergence.Localization.Euc n)}
    (hp : p.space ∈ Metric.closedBall (0 : Nondivergence.Localization.Euc n) R) :
    parabolicDriftCoefficientRescaleExtension tau R rho p0 drift i p =
      parabolicDriftCoefficientRescale rho p0 drift i
        (parabolicPoint (p.time - tau) p.space) := by
  exact Nondivergence.parabolicTimeCenteredBallRetractionExtension_eq_of_mem_closedBall
    tau _ hp

omit [DecidableEq n] in
theorem parabolicPotentialCoefficientRescaleExtension_eq_of_mem_closedBall
    (tau : Real) {R : Real} (rho : NNReal)
    (p0 : ParabolicPoint (Nondivergence.Localization.Euc n))
    (potential : ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    {p : ParabolicPoint (Nondivergence.Localization.Euc n)}
    (hp : p.space ∈ Metric.closedBall (0 : Nondivergence.Localization.Euc n) R) :
    parabolicPotentialCoefficientRescaleExtension
        tau R rho p0 potential p =
      parabolicPotentialCoefficientRescale rho p0 potential
        (parabolicPoint (p.time - tau) p.space) := by
  exact Nondivergence.parabolicTimeCenteredBallRetractionExtension_eq_of_mem_closedBall
    tau _ hp

omit [DecidableEq n] in
theorem parabolicMatrixCoefficientRescaleExtension_posDef
    (tau R : Real) (rho : NNReal) (p0 : ParabolicPoint (Nondivergence.Localization.Euc n))
    (principal : n → n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (hA : (Matrix.of fun i j ↦ principal i j p0).PosDef) :
    (Matrix.of fun i j ↦ parabolicMatrixCoefficientRescaleExtension
      tau R rho p0 principal i j (parabolicPoint tau 0)).PosDef := by
  have hcenter : ∀ i j,
      parabolicMatrixCoefficientRescaleExtension
          tau R rho p0 principal i j (parabolicPoint tau 0) =
        principal i j p0 := by
    intro i j
    simp [parabolicMatrixCoefficientRescaleExtension,
      Nondivergence.parabolicTimeCenteredBallRetractionExtension,
      Nondivergence.parabolicTimeCenteredBallRetraction, ballRetraction]
  simpa only [hcenter] using hA

omit [DecidableEq n] in
theorem parabolicNondivergenceOperator_timeCenteredRescaleExtension
    {F : Type*}
    [NormedAddCommGroup F] [NormedSpace Real F]
    (tau : Real) {R : Real} (rho : NNReal)
    (p0 : ParabolicPoint (Nondivergence.Localization.Euc n))
    (principal : n → n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (drift : n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (potential : ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (u : Real → BoundedContinuousFunction (Nondivergence.Localization.Euc n) F)
    (p : ParabolicPoint (Nondivergence.Localization.Euc n))
    (hp : p.space ∈ Metric.closedBall (0 : Nondivergence.Localization.Euc n) R)
    (hspace : ContDiff Real 2
      (u (p0.time + (rho : Real) ^ 2 * (p.time - tau)) :
        Nondivergence.Localization.Euc n → F)) :
    parabolicNondivergenceOperator
        (parabolicMatrixCoefficientRescaleExtension
          tau R rho p0 principal)
        (parabolicDriftCoefficientRescaleExtension
          tau R rho p0 drift)
        (parabolicPotentialCoefficientRescaleExtension
          tau R rho p0 potential)
        (fun t x ↦ BoundedContinuousFunction.parabolicTimeCenteredRescaleAt
          tau rho p0 u t x) p =
      parabolicTimeCenteredSourceRescaleAt tau rho p0
        (parabolicNondivergenceOperator principal drift potential
          (fun t x ↦ u t x)) p := by
  classical
  let pshift : ParabolicPoint (Nondivergence.Localization.Euc n) :=
    parabolicPoint (p0.time - (rho : Real) ^ 2 * tau) p0.space
  have hprincipal : ∀ i j,
      parabolicMatrixCoefficientRescaleExtension
          tau R rho p0 principal i j p =
        parabolicMatrixCoefficientRescale rho pshift principal i j p := by
    intro i j
    rw [parabolicMatrixCoefficientRescaleExtension_eq_of_mem_closedBall
      tau rho p0 principal i j hp]
    change principal i j
        (parabolicTimeCenteredDilationAt tau rho p0 p) =
      principal i j (parabolicDilationAt rho pshift p)
    rw [parabolicTimeCenteredDilationAt_eq_dilationAt]
  have hdrift : ∀ i,
      parabolicDriftCoefficientRescaleExtension
          tau R rho p0 drift i p =
        parabolicDriftCoefficientRescale rho pshift drift i p := by
    intro i
    rw [parabolicDriftCoefficientRescaleExtension_eq_of_mem_closedBall
      tau rho p0 drift i hp]
    change (rho : Real) *
        drift i (parabolicTimeCenteredDilationAt tau rho p0 p) =
      (rho : Real) * drift i (parabolicDilationAt rho pshift p)
    rw [parabolicTimeCenteredDilationAt_eq_dilationAt]
  have hpotential :
      parabolicPotentialCoefficientRescaleExtension
          tau R rho p0 potential p =
        parabolicPotentialCoefficientRescale rho pshift potential p := by
    rw [parabolicPotentialCoefficientRescaleExtension_eq_of_mem_closedBall
      tau rho p0 potential hp]
    change (rho : Real) ^ 2 *
        potential (parabolicTimeCenteredDilationAt tau rho p0 p) =
      (rho : Real) ^ 2 * potential (parabolicDilationAt rho pshift p)
    rw [parabolicTimeCenteredDilationAt_eq_dilationAt]
  have hu : (fun t x ↦
      BoundedContinuousFunction.parabolicTimeCenteredRescaleAt
        tau rho p0 u t x) =
      parabolicRescaleAt rho pshift (fun t x ↦ u t x) := by
    simpa only [pshift] using
      BoundedContinuousFunction.coe_parabolicTimeCenteredRescaleAt
        tau rho p0 u
  have hspace' : ContDiff Real 2
      (u (pshift.time + (rho : Real) ^ 2 * p.time) : Nondivergence.Localization.Euc n → F) := by
    dsimp only [pshift, parabolicPoint_time]
    convert hspace using 1
    ring_nf
  calc
    parabolicNondivergenceOperator
        (parabolicMatrixCoefficientRescaleExtension
          tau R rho p0 principal)
        (parabolicDriftCoefficientRescaleExtension
          tau R rho p0 drift)
        (parabolicPotentialCoefficientRescaleExtension
          tau R rho p0 potential)
        (fun t x ↦ BoundedContinuousFunction.parabolicTimeCenteredRescaleAt
          tau rho p0 u t x) p =
      parabolicNondivergenceOperator
        (parabolicMatrixCoefficientRescale rho pshift principal)
        (parabolicDriftCoefficientRescale rho pshift drift)
        (parabolicPotentialCoefficientRescale rho pshift potential)
        (parabolicRescaleAt rho pshift (fun t x ↦ u t x)) p := by
          rw [hu]
          unfold parabolicNondivergenceOperator
            parabolicVariableMatrixOperator parabolicVariableMatrixLap
            parabolicLowerOrderTerm parabolicDriftTerm
            parabolicPotentialTerm matrixLap
          simp only [Pi.sub_apply, Pi.add_apply]
          simp_rw [hprincipal, hdrift, hpotential]
    _ = parabolicSourceRescaleAt rho pshift
        (parabolicNondivergenceOperator principal drift potential
          (fun t x ↦ u t x)) p :=
      parabolicNondivergenceOperator_rescaleAt rho pshift
        principal drift potential (fun t x ↦ u t x) p hspace'
    _ = parabolicTimeCenteredSourceRescaleAt tau rho p0
        (parabolicNondivergenceOperator principal drift potential
          (fun t x ↦ u t x)) p := by
      rw [parabolicTimeCenteredSourceRescaleAt_eq_parabolicSourceRescaleAt]

omit [DecidableEq n] in
theorem parabolicNondivergenceOperator_timeCenteredRescaleExtension_holderWith
    {F : Type*}
    [NormedAddCommGroup F] [NormedSpace Real F]
    {alpha K : NNReal} {P Q : Set (ParabolicPoint (Nondivergence.Localization.Euc n))}
    (tau : Real) {R : Real} (rho : NNReal)
    (p0 : ParabolicPoint (Nondivergence.Localization.Euc n))
    (principal : n → n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (drift : n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (potential : ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (u : Real → BoundedContinuousFunction (Nondivergence.Localization.Euc n) F)
    (hspaceBall : ∀ p, p ∈ Q →
      p.space ∈ Metric.closedBall (0 : Nondivergence.Localization.Euc n) R)
    (hspace : ∀ p, p ∈ Q → ContDiff Real 2
      (u (p0.time + (rho : Real) ^ 2 * (p.time - tau)) :
        Nondivergence.Localization.Euc n → F))
    (hmap : MapsTo (parabolicTimeCenteredDilationAt tau rho p0) Q P)
    (hoperator : HolderWith K alpha
      (P.domRestrict (parabolicNondivergenceOperator principal drift potential
        (fun t x ↦ u t x)))) :
    HolderWith (K * rho ^ (alpha : Real) * rho ^ 2) alpha
      (Q.domRestrict (parabolicNondivergenceOperator
        (parabolicMatrixCoefficientRescaleExtension
          tau R rho p0 principal)
        (parabolicDriftCoefficientRescaleExtension
          tau R rho p0 drift)
        (parabolicPotentialCoefficientRescaleExtension
          tau R rho p0 potential)
        (fun t x ↦ BoundedContinuousFunction.parabolicTimeCenteredRescaleAt
          tau rho p0 u t x))) := by
  have heq : Q.domRestrict (parabolicNondivergenceOperator
      (parabolicMatrixCoefficientRescaleExtension
        tau R rho p0 principal)
      (parabolicDriftCoefficientRescaleExtension
        tau R rho p0 drift)
      (parabolicPotentialCoefficientRescaleExtension
        tau R rho p0 potential)
      (fun t x ↦ BoundedContinuousFunction.parabolicTimeCenteredRescaleAt
        tau rho p0 u t x)) =
      Q.domRestrict (parabolicTimeCenteredSourceRescaleAt tau rho p0
        (parabolicNondivergenceOperator principal drift potential
          (fun t x ↦ u t x))) := by
    funext p
    exact parabolicNondivergenceOperator_timeCenteredRescaleExtension
      tau rho p0 principal drift potential u p.1
        (hspaceBall p.1 p.2) (hspace p.1 p.2)
  rw [heq]
  exact parabolicTimeCenteredSourceRescaleAt_holderWith
    tau rho p0 _ hmap hoperator

omit [DecidableEq n] in
theorem norm_parabolicNondivergenceOperator_timeCenteredRescaleExtension_le
    {F : Type*}
    [NormedAddCommGroup F] [NormedSpace Real F]
    {P Q : Set (ParabolicPoint (Nondivergence.Localization.Euc n))}
    (tau : Real) {R : Real} (rho : NNReal)
    (p0 : ParabolicPoint (Nondivergence.Localization.Euc n))
    (principal : n → n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (drift : n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (potential : ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (u : Real → BoundedContinuousFunction (Nondivergence.Localization.Euc n) F) (B : NNReal)
    (hspaceBall : ∀ p, p ∈ Q →
      p.space ∈ Metric.closedBall (0 : Nondivergence.Localization.Euc n) R)
    (hspace : ∀ p, p ∈ Q → ContDiff Real 2
      (u (p0.time + (rho : Real) ^ 2 * (p.time - tau)) :
        Nondivergence.Localization.Euc n → F))
    (hmap : MapsTo (parabolicTimeCenteredDilationAt tau rho p0) Q P)
    (hoperator : ∀ p, p ∈ P →
      ‖parabolicNondivergenceOperator principal drift potential
        (fun t x ↦ u t x) p‖ ≤ B) :
    ∀ p, p ∈ Q →
      ‖parabolicNondivergenceOperator
        (parabolicMatrixCoefficientRescaleExtension
          tau R rho p0 principal)
        (parabolicDriftCoefficientRescaleExtension
          tau R rho p0 drift)
        (parabolicPotentialCoefficientRescaleExtension
          tau R rho p0 potential)
        (fun t x ↦ BoundedContinuousFunction.parabolicTimeCenteredRescaleAt
          tau rho p0 u t x) p‖ ≤ rho ^ 2 * B := by
  intro p hp
  rw [parabolicNondivergenceOperator_timeCenteredRescaleExtension
    tau rho p0 principal drift potential u p
      (hspaceBall p hp) (hspace p hp)]
  exact norm_parabolicTimeCenteredSourceRescaleAt_le
    tau rho p0 _ B hmap hoperator p hp

def IsParabolicNondivergenceSchauderScale
    (principal : n → n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (drift : n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (potential : ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (p : ParabolicPoint (Nondivergence.Localization.Euc n))
    (hA : (Matrix.of fun i j ↦ principal i j p).PosDef)
    (alpha : NNReal) (Ka : n → n → NNReal)
    (Kb Bb : n → NNReal) (Kc Bc : NNReal)
    (maxRadius T : Real) (rho : NNReal) : Prop :=
  0 < rho ∧ rho ≤ 1 ∧ (rho : Real) ≤ maxRadius ∧
  (∀ i j, HolderWith (Ka i j * rho ^ (alpha : Real)) alpha
    ((Metric.ball (parabolicPoint 0 0) 1).domRestrict
      (parabolicMatrixCoefficientRescale rho p principal i j))) ∧
  (∀ i j q, q ∈ Metric.ball (parabolicPoint 0 0) 1 →
    ‖principal i j p -
        parabolicMatrixCoefficientRescale rho p principal i j q‖ ≤
      Ka i j * rho ^ (alpha : Real)) ∧
  (∀ i, HolderWith (Kb i * rho ^ (alpha : Real) * rho) alpha
    ((Metric.ball (parabolicPoint 0 0) 1).domRestrict
      (parabolicDriftCoefficientRescale rho p drift i))) ∧
  (∀ i q, q ∈ Metric.ball (parabolicPoint 0 0) 1 →
    ‖parabolicDriftCoefficientRescale rho p drift i q‖ ≤ rho * Bb i) ∧
  HolderWith (Kc * rho ^ (alpha : Real) * rho ^ 2) alpha
    ((Metric.ball (parabolicPoint 0 0) 1).domRestrict
      (parabolicPotentialCoefficientRescale rho p potential)) ∧
  (∀ q, q ∈ Metric.ball (parabolicPoint 0 0) 1 →
    ‖parabolicPotentialCoefficientRescale rho p potential q‖ ≤ rho ^ 2 * Bc) ∧
  spdParabolicSchauderDefectConst
    (Matrix.of fun i j ↦ principal i j p) hA alpha
    (fun i j ↦ Ka i j * rho ^ (alpha : Real))
    (fun i j ↦ Ka i j * rho ^ (alpha : Real)) T < 1

theorem exists_parabolicNondivergenceCoefficientRescaleExtension_schauder_bounds
    (principal : n → n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (drift : n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (potential : ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (p : ParabolicPoint (Nondivergence.Localization.Euc n))
    (hA : (Matrix.of fun i j ↦ principal i j p).PosDef)
    (alpha : NNReal) (Ka : n → n → NNReal)
    (Kb Bb : n → NNReal) (Kc Bc : NNReal)
    (maxRadius T : Real) (rho : NNReal)
    (hscale : IsParabolicNondivergenceSchauderScale
      principal drift potential p hA alpha Ka Kb Bb Kc Bc
        maxRadius T rho)
    (tau : Real) {J : Set Real} {R : Real}
    (hR : 0 ≤ R) (hRone : R < 1)
    (htime : ∀ t ∈ J, |t - tau| ^ (1 / 2 : Real) < 1) :
    ∃ hAext : (Matrix.of fun i j ↦
        parabolicMatrixCoefficientRescaleExtension
          tau R rho p principal i j (parabolicPoint tau 0)).PosDef,
      (∀ i j, HolderWith (Ka i j * rho ^ (alpha : Real)) alpha
        ((parabolicCylinder J Set.univ).domRestrict
          (parabolicMatrixCoefficientRescaleExtension
            tau R rho p principal i j))) ∧
      (∀ i j q, q ∈ parabolicCylinder J Set.univ →
        ‖parabolicMatrixCoefficientRescaleExtension
              tau R rho p principal i j (parabolicPoint tau 0) -
            parabolicMatrixCoefficientRescaleExtension
              tau R rho p principal i j q‖ ≤
          Ka i j * rho ^ (alpha : Real)) ∧
      (∀ i j q, q ∈ parabolicCylinder J Set.univ →
        ‖parabolicMatrixCoefficientRescaleExtension
            tau R rho p principal i j q‖ ≤
          ‖principal i j p‖₊ + Ka i j * rho ^ (alpha : Real)) ∧
      (∀ i, HolderWith (Kb i * rho ^ (alpha : Real) * rho) alpha
        ((parabolicCylinder J Set.univ).domRestrict
          (parabolicDriftCoefficientRescaleExtension
            tau R rho p drift i))) ∧
      (∀ i q, q ∈ parabolicCylinder J Set.univ →
        ‖parabolicDriftCoefficientRescaleExtension
            tau R rho p drift i q‖ ≤ rho * Bb i) ∧
      HolderWith (Kc * rho ^ (alpha : Real) * rho ^ 2) alpha
        ((parabolicCylinder J Set.univ).domRestrict
          (parabolicPotentialCoefficientRescaleExtension
            tau R rho p potential)) ∧
      (∀ q, q ∈ parabolicCylinder J Set.univ →
        ‖parabolicPotentialCoefficientRescaleExtension
            tau R rho p potential q‖ ≤ rho ^ 2 * Bc) ∧
      spdParabolicSchauderDefectConst
        (Matrix.of fun i j ↦
          parabolicMatrixCoefficientRescaleExtension
            tau R rho p principal i j (parabolicPoint tau 0))
        hAext alpha
        (fun i j ↦ Ka i j * rho ^ (alpha : Real))
        (fun i j ↦ Ka i j * rho ^ (alpha : Real)) T < 1 := by
  rcases hscale with ⟨hrho, hrhoOne, hrhoMax, ha, homega,
    hb, hbNorm, hc, hcNorm, hsmall⟩
  have hcenter : ∀ i j,
      parabolicMatrixCoefficientRescaleExtension
          tau R rho p principal i j (parabolicPoint tau 0) =
        principal i j p := by
    intro i j
    simp [parabolicMatrixCoefficientRescaleExtension,
      Nondivergence.parabolicTimeCenteredBallRetractionExtension,
      Nondivergence.parabolicTimeCenteredBallRetraction, ballRetraction]
  have hAext : (Matrix.of fun i j ↦
      parabolicMatrixCoefficientRescaleExtension
        tau R rho p principal i j (parabolicPoint tau 0)).PosDef := by
    simpa only [hcenter] using hA
  refine ⟨hAext, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simpa only [parabolicMatrixCoefficientRescaleExtension] using
      Nondivergence.parabolicTimeCenteredBallRetractionExtension_holderWith
        tau hR hRone htime
        (parabolicMatrixCoefficientRescale rho p principal i j) (ha i j)
  · intro i j q hq
    rw [hcenter]
    exact Nondivergence.norm_sub_parabolicTimeCenteredBallRetractionExtension_le
      (omega := Ka i j * rho ^ (alpha : Real))
      tau hR hRone htime (principal i j p)
      (parabolicMatrixCoefficientRescale rho p principal i j)
      (homega i j) q hq
  · intro i j q hq
    have hoscillation :=
      Nondivergence.norm_sub_parabolicTimeCenteredBallRetractionExtension_le
        (omega := Ka i j * rho ^ (alpha : Real))
        tau hR hRone htime (principal i j p)
        (parabolicMatrixCoefficientRescale rho p principal i j)
        (homega i j) q hq
    have hoscillation' :
        ‖principal i j p -
          parabolicMatrixCoefficientRescaleExtension
            tau R rho p principal i j q‖ ≤
          Ka i j * rho ^ (alpha : Real) := by
      simpa only [parabolicMatrixCoefficientRescaleExtension,
        NNReal.coe_mul, NNReal.coe_rpow] using
        hoscillation
    calc
      ‖parabolicMatrixCoefficientRescaleExtension
          tau R rho p principal i j q‖ ≤
          ‖principal i j p‖ +
            ‖principal i j p -
              parabolicMatrixCoefficientRescaleExtension
                tau R rho p principal i j q‖ :=
        norm_le_norm_add_norm_sub _ _
      _ ≤ ‖principal i j p‖ +
          (Ka i j * rho ^ (alpha : Real) : NNReal) :=
        by
          simpa only [NNReal.coe_mul, NNReal.coe_rpow] using
            add_le_add (le_refl ‖principal i j p‖) hoscillation'
      _ = (‖principal i j p‖₊ +
          Ka i j * rho ^ (alpha : Real) : NNReal) := by
        simp only [NNReal.coe_add, coe_nnNorm]
  · intro i
    simpa only [parabolicDriftCoefficientRescaleExtension] using
      Nondivergence.parabolicTimeCenteredBallRetractionExtension_holderWith
        tau hR hRone htime
        (parabolicDriftCoefficientRescale rho p drift i) (hb i)
  · intro i q hq
    exact Nondivergence.norm_parabolicTimeCenteredBallRetractionExtension_le
      (B := rho * Bb i) tau hR hRone htime
      (parabolicDriftCoefficientRescale rho p drift i) (hbNorm i) q hq
  · simpa only [parabolicPotentialCoefficientRescaleExtension] using
      Nondivergence.parabolicTimeCenteredBallRetractionExtension_holderWith
        tau hR hRone htime
        (parabolicPotentialCoefficientRescale rho p potential) hc
  · intro q hq
    have hcNorm' : ∀ z,
        z ∈ Metric.ball (parabolicPoint 0 0) 1 →
          ‖parabolicPotentialCoefficientRescale rho p potential z‖ ≤
            (rho ^ 2 * Bc : NNReal) := by
      intro z hz
      simpa only [NNReal.coe_mul, NNReal.coe_pow] using hcNorm z hz
    exact Nondivergence.norm_parabolicTimeCenteredBallRetractionExtension_le
      (B := rho ^ 2 * Bc) tau hR hRone htime
      (parabolicPotentialCoefficientRescale rho p potential) hcNorm' q hq
  · simpa only [hcenter] using hsmall

theorem exists_finite_parabolicNondivergence_schauder_cover
    (principal : n → n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (drift : n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (potential : ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    {a t₀ t₁ b r R : Real}
    (hat₀ : a < t₀) (ht₁b : t₁ < b) (hrR : r < R)
    (center : Nondivergence.Localization.Euc n)
    (hpos : ∀ p,
      p ∈ parabolicCylinder (Set.Icc t₀ t₁) (Metric.closedBall center r) →
        (Matrix.of fun i j ↦ principal i j p).PosDef)
    (alpha : NNReal) (halpha : 0 < alpha)
    (Ka : n → n → NNReal) (Kb Bb : n → NNReal) (Kc Bc : NNReal)
    (T : Real)
    (ha : ∀ i j, HolderWith (Ka i j) alpha
      ((parabolicCylinder (Set.Icc a b) (Metric.closedBall center R)).domRestrict
        (principal i j)))
    (hb : ∀ i, HolderWith (Kb i) alpha
      ((parabolicCylinder (Set.Icc a b) (Metric.closedBall center R)).domRestrict
        (drift i)))
    (hc : HolderWith Kc alpha
      ((parabolicCylinder (Set.Icc a b) (Metric.closedBall center R)).domRestrict
        potential))
    (hbNorm : ∀ i p,
      p ∈ parabolicCylinder (Set.Icc a b) (Metric.closedBall center R) →
        ‖drift i p‖ ≤ Bb i)
    (hcNorm : ∀ p,
      p ∈ parabolicCylinder (Set.Icc a b) (Metric.closedBall center R) →
        ‖potential p‖ ≤ Bc) :
    ∃ localScale : ∀ p : ↥(parabolicCylinder (Set.Icc t₀ t₁)
        (Metric.closedBall center r)),
      {rho : NNReal //
        IsParabolicNondivergenceSchauderScale principal drift potential p.1
          (hpos p.1 p.2) alpha Ka Kb Bb Kc Bc
          (parabolicInteriorRadius a t₀ t₁ b r R) T rho},
      ∃ s : Finset ↥(parabolicCylinder (Set.Icc t₀ t₁)
          (Metric.closedBall center r)),
        parabolicCylinder (Set.Icc t₀ t₁) (Metric.closedBall center r) ⊆
          ⋃ p ∈ s, Metric.ball p.1 ((localScale p).1 : Real) := by
  let Q := parabolicCylinder (Set.Icc t₀ t₁) (Metric.closedBall center r)
  have hpoint : ∀ p : Q, ∃ rho : NNReal,
      IsParabolicNondivergenceSchauderScale principal drift potential p.1
        (hpos p.1 p.2) alpha Ka Kb Bb Kc Bc
        (parabolicInteriorRadius a t₀ t₁ b r R) T rho := by
    intro p
    simpa only [IsParabolicNondivergenceSchauderScale] using
      exists_parabolicNondivergenceCoefficientRescale_schauder_bounds_of_holderWith_on_parabolicCylinder
        principal drift potential hat₀ ht₁b hrR p.2 (hpos p.1 p.2)
        alpha halpha Ka Kb Bb Kc Bc T ha hb hc hbNorm hcNorm
  choose rho hrho using hpoint
  let localScale : ∀ p : Q, {rho : NNReal //
      IsParabolicNondivergenceSchauderScale principal drift potential p.1
        (hpos p.1 p.2) alpha Ka Kb Bb Kc Bc
        (parabolicInteriorRadius a t₀ t₁ b r R) T rho} :=
    fun p ↦ ⟨rho p, hrho p⟩
  have hcompact : IsCompact Q :=
    isCompact_parabolicCylinder_Icc t₀ t₁ (isCompact_closedBall center r)
  obtain ⟨s, hs⟩ := exists_finite_ball_cover_of_isCompact hcompact
    (fun p : Q ↦ ((localScale p).1 : Real))
    (fun p ↦ by exact_mod_cast (localScale p).2.1)
  exact ⟨localScale, s, hs⟩

theorem exists_finite_buffered_parabolicNondivergence_schauder_cover
    (principal : n → n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (drift : n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (potential : ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    {a t₀ t₁ b r R : Real}
    (hat₀ : a < t₀) (ht₁b : t₁ < b) (hrR : r < R)
    (center : Nondivergence.Localization.Euc n)
    (hpos : ∀ p,
      p ∈ parabolicCylinder (Set.Icc t₀ t₁) (Metric.closedBall center r) →
        (Matrix.of fun i j ↦ principal i j p).PosDef)
    (alpha : NNReal) (halpha : 0 < alpha)
    (Ka : n → n → NNReal) (Kb Bb : n → NNReal) (Kc Bc : NNReal)
    (T : Real) (theta : NNReal) (htheta : 0 < theta)
    (ha : ∀ i j, HolderWith (Ka i j) alpha
      ((parabolicCylinder (Set.Icc a b) (Metric.closedBall center R)).domRestrict
        (principal i j)))
    (hb : ∀ i, HolderWith (Kb i) alpha
      ((parabolicCylinder (Set.Icc a b) (Metric.closedBall center R)).domRestrict
        (drift i)))
    (hc : HolderWith Kc alpha
      ((parabolicCylinder (Set.Icc a b) (Metric.closedBall center R)).domRestrict
        potential))
    (hbNorm : ∀ i p,
      p ∈ parabolicCylinder (Set.Icc a b) (Metric.closedBall center R) →
        ‖drift i p‖ ≤ Bb i)
    (hcNorm : ∀ p,
      p ∈ parabolicCylinder (Set.Icc a b) (Metric.closedBall center R) →
        ‖potential p‖ ≤ Bc) :
    ∃ localScale : ∀ p : ↥(parabolicCylinder (Set.Icc t₀ t₁)
        (Metric.closedBall center r)),
      {rho : NNReal //
        IsParabolicNondivergenceSchauderScale principal drift potential p.1
          (hpos p.1 p.2) alpha Ka Kb Bb Kc Bc
          (parabolicInteriorRadius a t₀ t₁ b r R) T rho},
        ∃ s : Finset ↥(parabolicCylinder (Set.Icc t₀ t₁)
          (Metric.closedBall center r)),
        ∃ delta : NNReal, 0 < delta ∧
          (∀ p ∈ s, (delta : Real) ≤
            (theta : Real) * ((localScale p).1 : Real)) ∧
          parabolicCylinder (Set.Icc t₀ t₁) (Metric.closedBall center r) ⊆
            ⋃ p ∈ s, Metric.ball p.1
              ((theta : Real) * ((localScale p).1 : Real)) := by
  obtain ⟨localScale, _⟩ :=
    exists_finite_parabolicNondivergence_schauder_cover
      principal drift potential hat₀ ht₁b hrR center hpos alpha halpha
        Ka Kb Bb Kc Bc T ha hb hc hbNorm hcNorm
  let Q := parabolicCylinder (Set.Icc t₀ t₁) (Metric.closedBall center r)
  have hcompact : IsCompact Q :=
    isCompact_parabolicCylinder_Icc t₀ t₁ (isCompact_closedBall center r)
  obtain ⟨s, delta, hdelta, hdeltaLe, hs⟩ :=
    exists_finite_buffered_ball_cover_of_isCompact hcompact
      (fun p : Q ↦ ((localScale p).1 : Real))
      (fun p ↦ by exact_mod_cast (localScale p).2.1) theta htheta
  exact ⟨localScale, s, delta, hdelta, hdeltaLe, hs⟩

theorem exists_parabolicNondivergence_schauder_estimate_of_local_scaledBall_estimates
    {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
    (principal : n → n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (drift : n → ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    (potential : ParabolicPoint (Nondivergence.Localization.Euc n) → Real)
    {a t₀ t₁ b r R : Real}
    (hat₀ : a < t₀) (ht₁b : t₁ < b) (hrR : r < R)
    (center : Nondivergence.Localization.Euc n)
    (hpos : ∀ p,
      p ∈ parabolicCylinder (Set.Icc t₀ t₁) (Metric.closedBall center r) →
        (Matrix.of fun i j ↦ principal i j p).PosDef)
    (alpha : NNReal) (halpha : 0 < alpha)
    (Ka : n → n → NNReal) (Kb Bb : n → NNReal) (Kc Bc : NNReal)
    (T : Real)
    (ha : ∀ i j, HolderWith (Ka i j) alpha
      ((parabolicCylinder (Set.Icc a b) (Metric.closedBall center R)).domRestrict
        (principal i j)))
    (hb : ∀ i, HolderWith (Kb i) alpha
      ((parabolicCylinder (Set.Icc a b) (Metric.closedBall center R)).domRestrict
        (drift i)))
    (hc : HolderWith Kc alpha
      ((parabolicCylinder (Set.Icc a b) (Metric.closedBall center R)).domRestrict
        potential))
    (hbNorm : ∀ i p,
      p ∈ parabolicCylinder (Set.Icc a b) (Metric.closedBall center R) →
        ‖drift i p‖ ≤ Bb i)
    (hcNorm : ∀ p,
      p ∈ parabolicCylinder (Set.Icc a b) (Metric.closedBall center R) →
        ‖potential p‖ ≤ Bc)
    (innerRadius : NNReal) (hinnerRadius : 0 < innerRadius)
    (hinnerRadiusOne : innerRadius ≤ 1)
    (u : Real → Nondivergence.Localization.Euc n → F)
    (hspace : ∀ p,
      p ∈ parabolicCylinder (Set.Icc a b) (Metric.closedBall center R) →
        ContDiff Real 2 (u p.time))
    (localBound : ↥(parabolicCylinder (Set.Icc t₀ t₁)
      (Metric.closedBall center r)) → NNReal → NNReal)
    (hlocal : ∀ p : ↥(parabolicCylinder (Set.Icc t₀ t₁)
        (Metric.closedBall center r)), ∀ rho : NNReal,
      IsParabolicNondivergenceSchauderScale principal drift potential p.1
        (hpos p.1 p.2) alpha Ka Kb Bb Kc Bc
        (parabolicInteriorRadius a t₀ t₁ b r R) T rho →
      eParabolicC2HolderGaugeOn alpha
        (Metric.ball (parabolicPoint 0 0) (innerRadius : Real))
        (parabolicRescaleAt rho p.1 u) ≤ localBound p rho) :
    ∃ localScale : ∀ p : ↥(parabolicCylinder (Set.Icc t₀ t₁)
        (Metric.closedBall center r)),
      {rho : NNReal //
        IsParabolicNondivergenceSchauderScale principal drift potential p.1
          (hpos p.1 p.2) alpha Ka Kb Bb Kc Bc
          (parabolicInteriorRadius a t₀ t₁ b r R) T rho},
      ∃ s : Finset ↥(parabolicCylinder (Set.Icc t₀ t₁)
          (Metric.closedBall center r)),
        ∃ delta : NNReal, 0 < delta ∧
          (∀ p ∈ s, (delta : Real) ≤
            (((localScale p).1 : Real) * (innerRadius : Real)) / 2) ∧
          parabolicCylinder (Set.Icc t₀ t₁) (Metric.closedBall center r) ⊆
            ⋃ p ∈ s, Metric.ball p.1
              ((((localScale p).1 : Real) * (innerRadius : Real)) / 2) ∧
          eParabolicC2HolderGaugeOn alpha
              (parabolicCylinder (Set.Icc t₀ t₁)
                (Metric.closedBall center r)) u ≤
            bufferedParabolicC2HolderGaugeConst alpha
              (∑ p ∈ s, parabolicC2HolderRescaleConst
                (localScale p).1⁻¹ alpha (localBound p (localScale p).1))
              delta := by
  let theta : NNReal := innerRadius / 2
  have htheta : 0 < theta := div_pos hinnerRadius (by norm_num)
  obtain ⟨localScale, s, delta, hdelta, hdeltaLe, hcover⟩ :=
    exists_finite_buffered_parabolicNondivergence_schauder_cover
      principal drift potential hat₀ ht₁b hrR center hpos alpha halpha
        Ka Kb Bb Kc Bc T theta htheta ha hb hc hbNorm hcNorm
  have hbuffer : ∀ p ∈ s, (delta : Real) ≤
      (((localScale p).1 : Real) * (innerRadius : Real)) / 2 := by
    intro p hp
    calc
      (delta : Real) ≤ (theta : Real) * ((localScale p).1 : Real) :=
        hdeltaLe p hp
      _ = (((localScale p).1 : Real) * (innerRadius : Real)) / 2 := by
        simp only [theta, NNReal.coe_div, NNReal.coe_ofNat]
        ring
  have hcover' :
      parabolicCylinder (Set.Icc t₀ t₁) (Metric.closedBall center r) ⊆
        ⋃ p ∈ s, Metric.ball p.1
          ((((localScale p).1 : Real) * (innerRadius : Real)) / 2) := by
    intro q hq
    rcases Set.mem_iUnion₂.mp (hcover hq) with ⟨p, hp, hqp⟩
    apply Set.mem_iUnion₂.mpr
    refine ⟨p, hp, ?_⟩
    simpa only [theta, NNReal.coe_div, NNReal.coe_ofNat,
      show (innerRadius : Real) / 2 * ((localScale p).1 : Real) =
        ((localScale p).1 : Real) * (innerRadius : Real) / 2 by ring] using hqp
  have hlocalSpace : ∀ p ∈ s, ∀ q ∈ Metric.ball p.1
      (((localScale p).1 : Real) * (innerRadius : Real)),
      ContDiff Real 2 (u q.time) := by
    intro p _ q hq
    apply hspace q
    apply ball_parabolicInteriorRadius_subset_parabolicCylinder
      hat₀ ht₁b hrR p.2
    apply Metric.ball_subset_ball _ hq
    calc
      ((localScale p).1 : Real) * (innerRadius : Real) ≤
          ((localScale p).1 : Real) := by
        exact mul_le_of_le_one_right (localScale p).1.coe_nonneg
          (by exact_mod_cast hinnerRadiusOne)
      _ ≤ parabolicInteriorRadius a t₀ t₁ b r R :=
        (localScale p).2.2.2.1
  have hglobal :=
    eParabolicC2HolderGaugeOn_le_of_finite_buffered_scaledBall_rescaleAt
      hdelta s (fun p ↦ p.1) (fun p ↦ (localScale p).1)
        (fun _ ↦ (innerRadius : Real))
        (fun p _ ↦ (localScale p).2.1) hbuffer hcover' u hlocalSpace
        (fun p ↦ localBound p (localScale p).1)
        (fun p _ ↦ hlocal p (localScale p).1 (localScale p).2)
  exact ⟨localScale, s, delta, hdelta, hbuffer, hcover', hglobal⟩

end DifferentialGeometry.Analysis.Parabolic.Euclidean

end
