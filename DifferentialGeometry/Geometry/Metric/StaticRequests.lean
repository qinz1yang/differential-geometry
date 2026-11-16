module

public import DifferentialGeometry.Geometry.Metric.Distance
public import DifferentialGeometry.Geometry.Metric.DerivativeENorm
public import DifferentialGeometry.Geometry.Metric.OpenEmbeddingPullback

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow.StandardCap
abbrev RequestE3 := EuclideanSpace ℝ (Fin 3)

def closedModelBall (D : ℝ) : Set RequestE3 :=
  {x | (riemannianEDistOf Geometry.Neck.StandardCap.metric 0 x).toReal ≤ D}

theorem closedModelBall_eq (D : ℝ) :
    closedModelBall D = Metric.closedBall (0 : RequestE3) D := by
  ext x
  simp only [closedModelBall, mem_ofPred_eq, Geometry.Neck.StandardCap.distance_zero, Metric.mem_closedBall, dist_zero_right]

theorem isCompact_closedModelBall (D : ℝ) : IsCompact (closedModelBall D) := by
  rw [closedModelBall_eq]
  exact isCompact_closedBall _ _

structure StaticRequest where
  radius : ℝ
  order : ℕ
  error : ℝ
  radius_pos : 0 < radius
  error_pos : 0 < error

namespace StaticRequest

def DominatedBy (P P' : StaticRequest) : Prop :=
  P.radius ≤ P'.radius ∧ P.order ≤ P'.order ∧ P'.error ≤ P.error

theorem dominatedBy_refl (P : StaticRequest) : P.DominatedBy P := ⟨le_rfl, le_rfl, le_rfl⟩

protected theorem DominatedBy.trans {P P' P'' : StaticRequest}
    (h : P.DominatedBy P') (h' : P'.DominatedBy P'') : P.DominatedBy P'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h'.2.2.trans h.2.2⟩

def baseline : StaticRequest := ⟨1, 0, 1, by norm_num, by norm_num⟩

def join (P P' : StaticRequest) : StaticRequest where
  radius := 1 + max P.radius P'.radius
  order := max P.order P'.order
  error := min P.error P'.error
  radius_pos := add_pos zero_lt_one (P.radius_pos.trans_le (le_max_left _ _))
  error_pos := lt_min P.error_pos P'.error_pos

theorem dominatedBy_join_left (P P' : StaticRequest) : P.DominatedBy (join P P') :=
  ⟨(le_max_left _ _).trans (by dsimp [join]; linarith), le_max_left _ _, min_le_left _ _⟩

theorem dominatedBy_join_right (P P' : StaticRequest) : P'.DominatedBy (join P P') :=
  ⟨(le_max_right _ _).trans (by dsimp [join]; linarith), le_max_right _ _, min_le_right _ _⟩

def combine : List StaticRequest → StaticRequest
  | [] => baseline
  | [P] => P
  | P :: P' :: ps => join P (combine (P' :: ps))

theorem dominatedBy_combine {ps : List StaticRequest} {P : StaticRequest} (hP : P ∈ ps) :
    P.DominatedBy (combine ps) := by
  induction ps with
  | nil => simp at hP
  | cons Q qs ih =>
    cases qs with
    | nil =>
      have he : P = Q := by simpa only [List.mem_singleton] using hP
      subst P
      exact dominatedBy_refl Q
    | cons Q' qs =>
      rcases List.mem_cons.mp hP with rfl | hp
      · exact dominatedBy_join_left _ _
      · exact (ih hp).trans (dominatedBy_join_right _ _)

def withLoss (P : StaticRequest) (A : ℝ) : StaticRequest where
  radius := P.radius
  order := P.order
  error := P.error / max 1 A
  radius_pos := P.radius_pos
  error_pos := div_pos P.error_pos (zero_lt_one.trans_le (le_max_left _ _))

theorem dominatedBy_withLoss (P : StaticRequest) (A : ℝ) : P.DominatedBy (withLoss P A) := by
  refine ⟨le_rfl, le_rfl, ?_⟩
  exact div_le_self P.error_pos.le (le_max_left _ _)

theorem withLoss_mul_error_le (P : StaticRequest) (A : ℝ) : A * (withLoss P A).error ≤ P.error := by
  have hd : 0 < max 1 A := zero_lt_one.trans_le (le_max_left _ _)
  calc
    A * (P.error / max 1 A) ≤ max 1 A * (P.error / max 1 A) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg P.error_pos.le hd.le)
    _ = P.error := by field_simp

def combineWithLoss (ps : List (StaticRequest × ℝ)) : StaticRequest :=
  combine (ps.map (fun q => withLoss q.1 q.2))

theorem withLoss_dominatedBy_combineWithLoss {ps : List (StaticRequest × ℝ)}
    {P : StaticRequest} {A : ℝ} (hP : (P, A) ∈ ps) :
    (withLoss P A).DominatedBy (combineWithLoss ps) :=
  dominatedBy_combine (List.mem_map.mpr ⟨(P, A), hP, rfl⟩)

theorem norm_lt_error_of_le_mul_of_lt_withLoss (P : StaticRequest) (A : ℝ) (hA : 0 < A)
    {fixedNorm consumerNorm : ℝ≥0∞}
    (hsmall : fixedNorm < ENNReal.ofReal (withLoss P A).error)
    (hcomparison : consumerNorm ≤ ENNReal.ofReal A * fixedNorm) :
    consumerNorm < ENNReal.ofReal P.error := by
  have hs := ENNReal.mul_lt_mul_right (ne_of_gt (ENNReal.ofReal_pos.mpr hA))
    ENNReal.ofReal_ne_top hsmall
  rw [← ENNReal.ofReal_mul hA.le] at hs
  exact (hcomparison.trans_lt hs).trans_le (ENNReal.ofReal_le_ofReal (withLoss_mul_error_le P A))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : SmoothRiemannianMetric I M) (Q : ℝ) (hQ : 0 < Q)
  (U : Opens RequestE3) (J : U → M) (hJ : IsLocalDiffeomorph (𝓡 3) I ∞ J)
  (hinj : Injective J) (p : M)

def IsSatisfied (P : StaticRequest) : Prop :=
  closedModelBall P.radius ⊆ U ∧
  (∀ h0 : (0 : RequestE3) ∈ U, J ⟨0, h0⟩ = p) ∧
  metricDerivENormSupOn {x : U | x.val ∈ closedModelBall P.radius} P.order
    (pullbackMetricOfInjectiveLocalDiffeomorph (scaleMetric Q hQ g) J hJ hinj)
    (Geometry.Neck.StandardCap.metric.restrictOpen U) (Geometry.Neck.StandardCap.metric.restrictOpen U) < ENNReal.ofReal P.error

theorem IsSatisfied.contains_tip {P : StaticRequest}
    (h : P.IsSatisfied g Q hQ U J hJ hinj p) : (0 : RequestE3) ∈ U := by
  apply h.1
  change (riemannianEDistOf Geometry.Neck.StandardCap.metric 0 0).toReal ≤ P.radius
  rw [Geometry.Neck.StandardCap.distance_zero, norm_zero]
  exact P.radius_pos.le

theorem IsSatisfied.mono {P P' : StaticRequest} (hPP' : P.DominatedBy P')
    (h : P'.IsSatisfied g Q hQ U J hJ hinj p) :
    P.IsSatisfied g Q hQ U J hJ hinj p := by
  have hball : closedModelBall P.radius ⊆ closedModelBall P'.radius :=
    fun _ hx => hx.trans hPP'.1
  refine ⟨hball.trans h.1, h.2.1, ?_⟩
  have hm := metricDerivENormSupOn_mono
    (K := {x : U | x.val ∈ closedModelBall P.radius})
    (L := {x : U | x.val ∈ closedModelBall P'.radius})
    (fun _ hx => hball hx) hPP'.2.1
    (pullbackMetricOfInjectiveLocalDiffeomorph (scaleMetric Q hQ g) J hJ hinj)
    (Geometry.Neck.StandardCap.metric.restrictOpen U) (Geometry.Neck.StandardCap.metric.restrictOpen U)
  exact (hm.trans_lt h.2.2).trans_le (ENNReal.ofReal_le_ofReal hPP'.2.2)

theorem IsSatisfied.of_mem_combine {ps : List StaticRequest}
    (h : (combine ps).IsSatisfied g Q hQ U J hJ hinj p)
    {P : StaticRequest} (hP : P ∈ ps) : P.IsSatisfied g Q hQ U J hJ hinj p :=
  h.mono g Q hQ U J hJ hinj p (dominatedBy_combine hP)

theorem IsSatisfied.of_mem_combineWithLoss {ps : List (StaticRequest × ℝ)}
    (h : (combineWithLoss ps).IsSatisfied g Q hQ U J hJ hinj p)
    {P : StaticRequest} {A : ℝ} (hP : (P, A) ∈ ps) (hA : 0 < A)
    (consumerNorm : ℝ≥0∞)
    (hcomparison : consumerNorm ≤ ENNReal.ofReal A * metricDerivENormSupOn
      {x : U | x.val ∈ closedModelBall P.radius} P.order
      (pullbackMetricOfInjectiveLocalDiffeomorph (scaleMetric Q hQ g) J hJ hinj)
      (Geometry.Neck.StandardCap.metric.restrictOpen U) (Geometry.Neck.StandardCap.metric.restrictOpen U)) :
    P.IsSatisfied g Q hQ U J hJ hinj p ∧ consumerNorm < ENNReal.ofReal P.error := by
  have hweak := h.mono g Q hQ U J hJ hinj p (withLoss_dominatedBy_combineWithLoss hP)
  exact ⟨hweak.mono g Q hQ U J hJ hinj p (dominatedBy_withLoss P A),
    norm_lt_error_of_le_mul_of_lt_withLoss P A hA hweak.2.2 hcomparison⟩
end StaticRequest
end DifferentialGeometry.RicciFlow.StandardCap
