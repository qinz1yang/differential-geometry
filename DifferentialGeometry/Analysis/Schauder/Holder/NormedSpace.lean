module

public import DifferentialGeometry.Analysis.Schauder.Holder.Space
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Completeness
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

noncomputable section

open Set
open scoped BigOperators NNReal

namespace DifferentialGeometry.Analysis.Schauder

section BoundedHolder

variable {X F : Type*} [MetricSpace X]
  [NormedAddCommGroup F] [NormedSpace Real F]

def BoundedHolderSpace (alpha : NNReal) : Type _ :=
  ↑(boundedHolderSubmodule (X := X) (F := F) alpha)

instance (alpha : NNReal) :
    AddCommGroup (BoundedHolderSpace (X := X) (F := F) alpha) :=
  inferInstanceAs (AddCommGroup
    ↑(boundedHolderSubmodule (X := X) (F := F) alpha))

instance (alpha : NNReal) :
    Module Real (BoundedHolderSpace (X := X) (F := F) alpha) :=
  inferInstanceAs (Module Real
    ↑(boundedHolderSubmodule (X := X) (F := F) alpha))

def boundedHolderSpaceFun {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) : X → F :=
  f.1

instance {alpha : NNReal} :
    CoeFun (BoundedHolderSpace (X := X) (F := F) alpha)
      (fun _ ↦ X → F) where
  coe := boundedHolderSpaceFun

@[simp]
theorem boundedHolderSpace_zero_apply {alpha : NNReal} (x : X) :
    (0 : BoundedHolderSpace (X := X) (F := F) alpha) x = 0 :=
  rfl

@[simp]
theorem boundedHolderSpace_add_apply {alpha : NNReal}
    (f g : BoundedHolderSpace (X := X) (F := F) alpha) (x : X) :
    (f + g) x = f x + g x :=
  rfl

@[simp]
theorem boundedHolderSpace_neg_apply {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) (x : X) :
    (-f) x = -f x :=
  rfl

@[simp]
theorem boundedHolderSpace_sub_apply {alpha : NNReal}
    (f g : BoundedHolderSpace (X := X) (F := F) alpha) (x : X) :
    (f - g) x = f x - g x :=
  rfl

@[simp]
theorem boundedHolderSpace_sum_apply {ι : Type*} {alpha : NNReal}
    (s : Finset ι)
    (f : ι → BoundedHolderSpace (X := X) (F := F) alpha) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

theorem boundedHolderSpace_isBoundedHolder {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) :
    IsBoundedHolder alpha f :=
  f.2

@[ext]
theorem boundedHolderSpace_ext {alpha : NNReal}
    {f g : BoundedHolderSpace (X := X) (F := F) alpha}
    (h : ∀ x, f x = g x) : f = g := by
  apply Subtype.ext
  funext x
  exact h x

instance (alpha : NNReal) :
    Norm (BoundedHolderSpace (X := X) (F := F) alpha) where
  norm f := (eHolderGauge alpha f).toReal

theorem boundedHolderSpace_normedSpaceCore (alpha : NNReal) :
    NormedSpace.Core Real
      (BoundedHolderSpace (X := X) (F := F) alpha) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c f := by
    change (eHolderGauge alpha (c • boundedHolderSpaceFun f)).toReal =
      ‖c‖ * (eHolderGauge alpha (boundedHolderSpaceFun f)).toReal
    rw [eHolderGauge_smul, ENNReal.toReal_mul]
    rfl
  norm_triangle f g := by
    change (eHolderGauge alpha
      (boundedHolderSpaceFun f + boundedHolderSpaceFun g)).toReal ≤
        (eHolderGauge alpha (boundedHolderSpaceFun f)).toReal +
          (eHolderGauge alpha (boundedHolderSpaceFun g)).toReal
    have hle := eHolderGauge_add_le alpha
      (boundedHolderSpaceFun f) (boundedHolderSpaceFun g)
    have hfinite : eHolderGauge alpha (boundedHolderSpaceFun f) +
        eHolderGauge alpha (boundedHolderSpaceFun g) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨f.2, g.2⟩
    have hreal := ENNReal.toReal_mono hfinite hle
    exact hreal.trans_eq (ENNReal.toReal_add f.2 g.2)
  norm_eq_zero_iff f := by
    constructor
    · intro hnorm
      have hgauge : eHolderGauge alpha (boundedHolderSpaceFun f) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hnorm |>.resolve_right f.2
      apply Subtype.ext
      funext x
      apply norm_eq_zero.mp
      have hx := norm_le_eSupNormOn Set.univ
        (boundedHolderSpaceFun f) x (Set.mem_univ x)
      have hsup : eSupNormOn Set.univ (boundedHolderSpaceFun f) ≤
          eHolderGauge alpha (boundedHolderSpaceFun f) := by
        unfold eHolderGauge
        exact le_add_right le_rfl
      have hzero : ENNReal.ofReal ‖boundedHolderSpaceFun f x‖ = 0 := by
        exact nonpos_iff_eq_zero.mp (by simpa only [hgauge] using hx.trans hsup)
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp hzero) (norm_nonneg _)
    · intro hf
      rw [hf]
      change (eHolderGauge alpha (0 : X → F)).toReal = 0
      simp

instance (alpha : NNReal) :
    NormedAddCommGroup
      (BoundedHolderSpace (X := X) (F := F) alpha) :=
  NormedAddCommGroup.ofCore
    (boundedHolderSpace_normedSpaceCore (X := X) (F := F) alpha)

instance (alpha : NNReal) :
    NormedSpace Real
      (BoundedHolderSpace (X := X) (F := F) alpha) :=
  NormedSpace.ofCore
    (boundedHolderSpace_normedSpaceCore (X := X) (F := F) alpha)

theorem norm_boundedHolderSpace_eq {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) :
    ‖f‖ = (eHolderGauge alpha (boundedHolderSpaceFun f)).toReal :=
  rfl

theorem eHolderGauge_eq_ofReal_norm {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) :
    eHolderGauge alpha (boundedHolderSpaceFun f) = ENNReal.ofReal ‖f‖ := by
  rw [norm_boundedHolderSpace_eq]
  exact (ENNReal.ofReal_toReal f.2).symm

theorem norm_boundedHolderSpace_apply_le {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) (x : X) :
    ‖f x‖ ≤ ‖f‖ := by
  have hx := norm_le_eSupNormOn Set.univ
    (boundedHolderSpaceFun f) x (Set.mem_univ x)
  have hsup : eSupNormOn Set.univ (boundedHolderSpaceFun f) ≤
      eHolderGauge alpha (boundedHolderSpaceFun f) := by
    unfold eHolderGauge
    exact le_add_right le_rfl
  have hreal := ENNReal.toReal_mono f.2 (hx.trans hsup)
  rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hreal
  change ‖boundedHolderSpaceFun f x‖ ≤
    (eHolderGauge alpha (boundedHolderSpaceFun f)).toReal at hreal
  rw [norm_boundedHolderSpace_eq]
  exact hreal

theorem boundedHolderSpace_holderWith {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) :
    HolderWith ‖f‖₊ alpha (boundedHolderSpaceFun f) := by
  have hle : (nnHolderNorm alpha (boundedHolderSpaceFun f) : ENNReal) ≤
      (‖f‖₊ : ENNReal) := by
    calc
      (nnHolderNorm alpha (boundedHolderSpaceFun f) : ENNReal) ≤
          eHolderNorm alpha (boundedHolderSpaceFun f) :=
        coe_nnHolderNorm_le_eHolderNorm
      _ ≤ eHolderGauge alpha (boundedHolderSpaceFun f) := by
        unfold eHolderGauge
        exact le_add_left le_rfl
      _ = (‖f‖₊ : ENNReal) := by
        rw [eHolderGauge_eq_ofReal_norm]
        simp only [ofReal_norm, eNorm_eq_nnNorm]
  exact f.2.memHolder.holderWith.mono (ENNReal.coe_le_coe.mp hle)

def boundedHolderSpaceHolderConst {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) : NNReal :=
  nnHolderNorm alpha (boundedHolderSpaceFun f)

theorem boundedHolderSpace_holderWith_holderConst {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) :
    HolderWith (boundedHolderSpaceHolderConst f) alpha
      (boundedHolderSpaceFun f) :=
  f.2.memHolder.holderWith

def boundedHolderSpaceOscillationAt {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) (x0 : X) : NNReal :=
  (eSupNormOn Set.univ fun x ↦ f x0 - f x).toNNReal

private theorem eSupNormOn_sub_at_ne_top {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) (x0 : X) :
    eSupNormOn Set.univ (fun x ↦ f x0 - f x) ≠ ⊤ := by
  have hle : eSupNormOn Set.univ (fun x ↦ f x0 - f x) ≤
      ((2 * ‖f‖₊ : NNReal) : ENNReal) := by
    rw [eSupNormOn_le]
    intro x _hx
    rw [ENNReal.ofReal_le_coe]
    calc
      ‖f x0 - f x‖ ≤ ‖f x0‖ + ‖f x‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖f‖ :=
        add_le_add (norm_boundedHolderSpace_apply_le f x0)
          (norm_boundedHolderSpace_apply_le f x)
      _ = ((2 * ‖f‖₊ : NNReal) : Real) := by
        simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm]
        ring
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top hle

theorem norm_sub_le_boundedHolderSpaceOscillationAt {alpha : NNReal}
    (f : BoundedHolderSpace (X := X) (F := F) alpha) (x0 x : X) :
    ‖f x0 - f x‖ ≤ boundedHolderSpaceOscillationAt f x0 := by
  rw [← ENNReal.ofReal_le_coe]
  calc
    ENNReal.ofReal ‖f x0 - f x‖ ≤
        eSupNormOn Set.univ (fun y ↦ f x0 - f y) :=
      norm_le_eSupNormOn Set.univ (fun y ↦ f x0 - f y) x
        (Set.mem_univ x)
    _ = (boundedHolderSpaceOscillationAt f x0 : ENNReal) := by
      exact (ENNReal.coe_toNNReal (eSupNormOn_sub_at_ne_top f x0)).symm

end BoundedHolder

section ParabolicHolder

variable {V F : Type*} [MetricSpace V]
  [NormedAddCommGroup F] [NormedSpace Real F]

abbrev ParabolicHolderSpace (alpha : NNReal) : Type _ :=
  BoundedHolderSpace (X := ParabolicPoint V) (F := F) alpha

end ParabolicHolder

section Elliptic

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup F] [NormedSpace Real F]

def ContDiffHolderSpace (k : Nat) (alpha : NNReal) : Type _ :=
  ↑(boundedContDiffHolderOnSubmodule (V := V) (F := F)
    k alpha Set.univ)

instance (k : Nat) (alpha : NNReal) :
    AddCommGroup (ContDiffHolderSpace (V := V) (F := F) k alpha) :=
  inferInstanceAs (AddCommGroup
    ↑(boundedContDiffHolderOnSubmodule (V := V) (F := F)
      k alpha Set.univ))

instance (k : Nat) (alpha : NNReal) :
    Module Real (ContDiffHolderSpace (V := V) (F := F) k alpha) :=
  inferInstanceAs (Module Real
    ↑(boundedContDiffHolderOnSubmodule (V := V) (F := F)
      k alpha Set.univ))

def contDiffHolderSpaceFun {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha) : V → F :=
  f.1

instance {k : Nat} {alpha : NNReal} :
    CoeFun (ContDiffHolderSpace (V := V) (F := F) k alpha)
      (fun _ ↦ V → F) where
  coe := contDiffHolderSpaceFun

@[simp]
theorem contDiffHolderSpace_zero_apply {k : Nat} {alpha : NNReal} (x : V) :
    (0 : ContDiffHolderSpace (V := V) (F := F) k alpha) x = 0 :=
  rfl

@[simp]
theorem contDiffHolderSpace_add_apply {k : Nat} {alpha : NNReal}
    (f g : ContDiffHolderSpace (V := V) (F := F) k alpha) (x : V) :
    (f + g) x = f x + g x :=
  rfl

@[simp]
theorem contDiffHolderSpace_neg_apply {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha) (x : V) :
    (-f) x = -f x :=
  rfl

@[simp]
theorem contDiffHolderSpace_sub_apply {k : Nat} {alpha : NNReal}
    (f g : ContDiffHolderSpace (V := V) (F := F) k alpha) (x : V) :
    (f - g) x = f x - g x :=
  rfl

@[simp]
theorem contDiffHolderSpace_sum_apply {ι : Type*} {k : Nat} {alpha : NNReal}
    (s : Finset ι)
    (f : ι → ContDiffHolderSpace (V := V) (F := F) k alpha) (x : V) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

theorem contDiffHolderSpace_isBoundedContDiffHolderOn
    {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha) :
    IsBoundedContDiffHolderOn k alpha Set.univ f :=
  f.2

@[ext]
theorem contDiffHolderSpace_ext {k : Nat} {alpha : NNReal}
    {f g : ContDiffHolderSpace (V := V) (F := F) k alpha}
    (h : ∀ x, f x = g x) : f = g := by
  apply Subtype.ext
  funext x
  exact h x

instance (k : Nat) (alpha : NNReal) :
    Norm (ContDiffHolderSpace (V := V) (F := F) k alpha) where
  norm f := (eContDiffHolderGaugeOn k alpha Set.univ f).toReal

theorem contDiffHolderSpace_normedSpaceCore (k : Nat) (alpha : NNReal) :
    NormedSpace.Core Real
      (ContDiffHolderSpace (V := V) (F := F) k alpha) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c f := by
    change (eContDiffHolderGaugeOn k alpha Set.univ
      (c • contDiffHolderSpaceFun f)).toReal =
        ‖c‖ * (eContDiffHolderGaugeOn k alpha Set.univ
          (contDiffHolderSpaceFun f)).toReal
    rw [eContDiffHolderGaugeOn_smul k alpha Set.univ
      (contDiffHolderSpaceFun f) c f.2.1.1, ENNReal.toReal_mul]
    rfl
  norm_triangle f g := by
    change (eContDiffHolderGaugeOn k alpha Set.univ
      (contDiffHolderSpaceFun f + contDiffHolderSpaceFun g)).toReal ≤
        (eContDiffHolderGaugeOn k alpha Set.univ
          (contDiffHolderSpaceFun f)).toReal +
        (eContDiffHolderGaugeOn k alpha Set.univ
          (contDiffHolderSpaceFun g)).toReal
    have hle := eContDiffHolderGaugeOn_add_le k alpha Set.univ
      (contDiffHolderSpaceFun f) (contDiffHolderSpaceFun g)
      f.2.1.1 g.2.1.1
    have hfinite :
        eContDiffHolderGaugeOn k alpha Set.univ (contDiffHolderSpaceFun f) +
          eContDiffHolderGaugeOn k alpha Set.univ (contDiffHolderSpaceFun g) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨f.2.2, g.2.2⟩
    have hreal := ENNReal.toReal_mono hfinite hle
    exact hreal.trans_eq (ENNReal.toReal_add f.2.2 g.2.2)
  norm_eq_zero_iff f := by
    constructor
    · intro hnorm
      have hgauge :
          eContDiffHolderGaugeOn k alpha Set.univ
            (contDiffHolderSpaceFun f) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hnorm |>.resolve_right f.2.2
      apply Subtype.ext
      funext x
      apply norm_eq_zero.mp
      have hx := spatialJet_le_eContDiffHolderGaugeOn k alpha Set.univ
        (contDiffHolderSpaceFun f) (j := 0) (Nat.zero_le k) x (Set.mem_univ x)
      rw [hgauge] at hx
      have hzero :
          ‖iteratedFDeriv Real 0 (contDiffHolderSpaceFun f) x‖ = 0 := by
        apply le_antisymm
        · exact ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hx)
        · exact norm_nonneg _
      change ‖contDiffHolderSpaceFun f x‖ = 0
      simpa only [norm_iteratedFDeriv_zero] using hzero
    · intro hf
      rw [hf]
      change (eContDiffHolderGaugeOn k alpha Set.univ (0 : V → F)).toReal = 0
      simp

instance (k : Nat) (alpha : NNReal) :
    NormedAddCommGroup
      (ContDiffHolderSpace (V := V) (F := F) k alpha) :=
  NormedAddCommGroup.ofCore
    (contDiffHolderSpace_normedSpaceCore (V := V) (F := F) k alpha)

instance (k : Nat) (alpha : NNReal) :
    NormedSpace Real
      (ContDiffHolderSpace (V := V) (F := F) k alpha) :=
  NormedSpace.ofCore
    (contDiffHolderSpace_normedSpaceCore (V := V) (F := F) k alpha)

theorem norm_contDiffHolderSpace_eq {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha) :
    ‖f‖ = (eContDiffHolderGaugeOn k alpha Set.univ
      (contDiffHolderSpaceFun f)).toReal :=
  rfl

theorem eContDiffHolderGaugeOn_eq_ofReal_norm {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha) :
    eContDiffHolderGaugeOn k alpha Set.univ (contDiffHolderSpaceFun f) =
      ENNReal.ofReal ‖f‖ := by
  rw [norm_contDiffHolderSpace_eq]
  exact (ENNReal.ofReal_toReal f.2.2).symm

theorem contDiffHolderSpace_iteratedFDeriv_norm_le
    {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha)
    {j : Nat} (hj : j ≤ k) (x : V) :
    ‖iteratedFDeriv Real j (contDiffHolderSpaceFun f) x‖ ≤ ‖f‖ := by
  have hle := spatialJet_le_eContDiffHolderGaugeOn k alpha Set.univ
    (contDiffHolderSpaceFun f) (j := j) hj x (Set.mem_univ x)
  have hreal := ENNReal.toReal_mono f.2.2 hle
  rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hreal
  change ‖iteratedFDeriv Real j (contDiffHolderSpaceFun f) x‖ ≤
    (eContDiffHolderGaugeOn k alpha Set.univ (contDiffHolderSpaceFun f)).toReal at hreal
  rw [norm_contDiffHolderSpace_eq]
  exact hreal

theorem norm_contDiffHolderSpace_apply_le {k : Nat} {alpha : NNReal}
    (f : ContDiffHolderSpace (V := V) (F := F) k alpha) (x : V) :
    ‖f x‖ ≤ ‖f‖ := by
  simpa only [norm_iteratedFDeriv_zero] using
    contDiffHolderSpace_iteratedFDeriv_norm_le f (Nat.zero_le k) x

end Elliptic

section Parabolic

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup F] [NormedSpace Real F]

def ParabolicC2HolderSpace (alpha : NNReal) : Type _ :=
  ↑(boundedParabolicC2HolderOnSubmodule (V := V) (F := F)
    alpha Set.univ)

instance (alpha : NNReal) :
    AddCommGroup (ParabolicC2HolderSpace (V := V) (F := F) alpha) :=
  inferInstanceAs (AddCommGroup
    ↑(boundedParabolicC2HolderOnSubmodule (V := V) (F := F)
      alpha Set.univ))

instance (alpha : NNReal) :
    Module Real (ParabolicC2HolderSpace (V := V) (F := F) alpha) :=
  inferInstanceAs (Module Real
    ↑(boundedParabolicC2HolderOnSubmodule (V := V) (F := F)
      alpha Set.univ))

def parabolicC2HolderSpaceFun {alpha : NNReal}
    (u : ParabolicC2HolderSpace (V := V) (F := F) alpha) :
    Real → V → F :=
  u.1

instance {alpha : NNReal} :
    CoeFun (ParabolicC2HolderSpace (V := V) (F := F) alpha)
      (fun _ ↦ Real → V → F) where
  coe := parabolicC2HolderSpaceFun

@[simp]
theorem parabolicC2HolderSpace_zero_apply {alpha : NNReal}
    (t : Real) (x : V) :
    (0 : ParabolicC2HolderSpace (V := V) (F := F) alpha) t x = 0 :=
  rfl

@[simp]
theorem parabolicC2HolderSpace_add_apply {alpha : NNReal}
    (u v : ParabolicC2HolderSpace (V := V) (F := F) alpha)
    (t : Real) (x : V) :
    (u + v) t x = u t x + v t x :=
  rfl

@[simp]
theorem parabolicC2HolderSpace_neg_apply {alpha : NNReal}
    (u : ParabolicC2HolderSpace (V := V) (F := F) alpha)
    (t : Real) (x : V) :
    (-u) t x = -u t x :=
  rfl

@[simp]
theorem parabolicC2HolderSpace_sub_apply {alpha : NNReal}
    (u v : ParabolicC2HolderSpace (V := V) (F := F) alpha)
    (t : Real) (x : V) :
    (u - v) t x = u t x - v t x :=
  rfl

@[simp]
theorem parabolicC2HolderSpace_sum_apply
    {ι : Type*} {alpha : NNReal} (s : Finset ι)
    (u : ι → ParabolicC2HolderSpace (V := V) (F := F) alpha)
    (t : Real) (x : V) :
    (∑ i ∈ s, u i) t x = ∑ i ∈ s, u i t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

theorem parabolicC2HolderSpace_isBoundedParabolicC2HolderOn
    {alpha : NNReal}
    (u : ParabolicC2HolderSpace (V := V) (F := F) alpha) :
    IsBoundedParabolicC2HolderOn alpha Set.univ u :=
  u.2

@[ext]
theorem parabolicC2HolderSpace_ext {alpha : NNReal}
    {u v : ParabolicC2HolderSpace (V := V) (F := F) alpha}
    (h : ∀ t x, u t x = v t x) : u = v := by
  apply Subtype.ext
  funext t x
  exact h t x

instance (alpha : NNReal) :
    Norm (ParabolicC2HolderSpace (V := V) (F := F) alpha) where
  norm u := (eParabolicC2HolderGaugeOn alpha Set.univ u).toReal

theorem parabolicC2HolderSpace_normedSpaceCore (alpha : NNReal) :
    NormedSpace.Core Real
      (ParabolicC2HolderSpace (V := V) (F := F) alpha) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c u := by
    change (eParabolicC2HolderGaugeOn alpha Set.univ
      (c • parabolicC2HolderSpaceFun u)).toReal =
        ‖c‖ * (eParabolicC2HolderGaugeOn alpha Set.univ
          (parabolicC2HolderSpaceFun u)).toReal
    rw [eParabolicC2HolderGaugeOn_smul alpha Set.univ
      (parabolicC2HolderSpaceFun u) c u.2.1.1, ENNReal.toReal_mul]
    rfl
  norm_triangle u v := by
    change (eParabolicC2HolderGaugeOn alpha Set.univ
      (parabolicC2HolderSpaceFun u + parabolicC2HolderSpaceFun v)).toReal ≤
        (eParabolicC2HolderGaugeOn alpha Set.univ
          (parabolicC2HolderSpaceFun u)).toReal +
        (eParabolicC2HolderGaugeOn alpha Set.univ
          (parabolicC2HolderSpaceFun v)).toReal
    have hle := eParabolicC2HolderGaugeOn_add_le alpha Set.univ
      (parabolicC2HolderSpaceFun u) (parabolicC2HolderSpaceFun v)
      u.2.1.1 v.2.1.1
    have hfinite :
        eParabolicC2HolderGaugeOn alpha Set.univ (parabolicC2HolderSpaceFun u) +
          eParabolicC2HolderGaugeOn alpha Set.univ
            (parabolicC2HolderSpaceFun v) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨u.2.2, v.2.2⟩
    have hreal := ENNReal.toReal_mono hfinite hle
    exact hreal.trans_eq (ENNReal.toReal_add u.2.2 v.2.2)
  norm_eq_zero_iff u := by
    constructor
    · intro hnorm
      have hgauge :
          eParabolicC2HolderGaugeOn alpha Set.univ
            (parabolicC2HolderSpaceFun u) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hnorm |>.resolve_right u.2.2
      apply Subtype.ext
      funext t x
      apply norm_eq_zero.mp
      have hjet := parabolicSpatialJet_le alpha Set.univ
        (parabolicC2HolderSpaceFun u) (j := 0) (by omega)
        (parabolicPoint t x) (Set.mem_univ _)
      rw [hgauge] at hjet
      have hzero :
          ‖parabolicSpatialJet 0 (parabolicC2HolderSpaceFun u)
            (parabolicPoint t x)‖ = 0 := by
        apply le_antisymm
        · exact ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hjet)
        · exact norm_nonneg _
      change ‖parabolicC2HolderSpaceFun u t x‖ = 0
      simpa only [parabolicSpatialJet, parabolicPoint_time,
        parabolicPoint_space, norm_iteratedFDeriv_zero] using hzero
    · intro hu
      rw [hu]
      change (eParabolicC2HolderGaugeOn alpha Set.univ
        (0 : Real → V → F)).toReal = 0
      simp

instance (alpha : NNReal) :
    NormedAddCommGroup
      (ParabolicC2HolderSpace (V := V) (F := F) alpha) :=
  NormedAddCommGroup.ofCore
    (parabolicC2HolderSpace_normedSpaceCore (V := V) (F := F) alpha)

instance (alpha : NNReal) :
    NormedSpace Real
      (ParabolicC2HolderSpace (V := V) (F := F) alpha) :=
  NormedSpace.ofCore
    (parabolicC2HolderSpace_normedSpaceCore (V := V) (F := F) alpha)

theorem norm_parabolicC2HolderSpace_eq {alpha : NNReal}
    (u : ParabolicC2HolderSpace (V := V) (F := F) alpha) :
    ‖u‖ = (eParabolicC2HolderGaugeOn alpha Set.univ
      (parabolicC2HolderSpaceFun u)).toReal :=
  rfl

theorem eParabolicC2HolderGaugeOn_eq_ofReal_norm {alpha : NNReal}
    (u : ParabolicC2HolderSpace (V := V) (F := F) alpha) :
    eParabolicC2HolderGaugeOn alpha Set.univ
      (parabolicC2HolderSpaceFun u) = ENNReal.ofReal ‖u‖ := by
  rw [norm_parabolicC2HolderSpace_eq]
  exact (ENNReal.ofReal_toReal u.2.2).symm

theorem parabolicC2HolderSpace_spatialJet_norm_le {alpha : NNReal}
    (u : ParabolicC2HolderSpace (V := V) (F := F) alpha)
    {j : Nat} (hj : j ≤ 2) (p : ParabolicPoint V) :
    ‖parabolicSpatialJet j (parabolicC2HolderSpaceFun u) p‖ ≤ ‖u‖ := by
  have hle := parabolicSpatialJet_le alpha Set.univ
    (parabolicC2HolderSpaceFun u) (j := j) (by omega) p (Set.mem_univ _)
  have hreal := ENNReal.toReal_mono u.2.2 hle
  rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hreal
  change ‖parabolicSpatialJet j (parabolicC2HolderSpaceFun u) p‖ ≤
    (eParabolicC2HolderGaugeOn alpha Set.univ (parabolicC2HolderSpaceFun u)).toReal at hreal
  rw [norm_parabolicC2HolderSpace_eq]
  exact hreal

theorem parabolicC2HolderSpace_timeDerivative_norm_le {alpha : NNReal}
    (u : ParabolicC2HolderSpace (V := V) (F := F) alpha)
    (p : ParabolicPoint V) :
    ‖parabolicTimeDerivative (parabolicC2HolderSpaceFun u) p‖ ≤ ‖u‖ := by
  have hle := parabolicTimeDerivative_le alpha Set.univ
    (parabolicC2HolderSpaceFun u) p (Set.mem_univ _)
  have hreal := ENNReal.toReal_mono u.2.2 hle
  rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hreal
  change ‖parabolicTimeDerivative (parabolicC2HolderSpaceFun u) p‖ ≤
    (eParabolicC2HolderGaugeOn alpha Set.univ (parabolicC2HolderSpaceFun u)).toReal at hreal
  rw [norm_parabolicC2HolderSpace_eq]
  exact hreal

theorem norm_parabolicC2HolderSpace_apply_le {alpha : NNReal}
    (u : ParabolicC2HolderSpace (V := V) (F := F) alpha)
    (t : Real) (x : V) :
    ‖u t x‖ ≤ ‖u‖ := by
  simpa only [parabolicSpatialJet, parabolicPoint_time,
    parabolicPoint_space, norm_iteratedFDeriv_zero] using
      parabolicC2HolderSpace_spatialJet_norm_le u (j := 0) (by omega)
        (parabolicPoint t x)

end Parabolic

end DifferentialGeometry.Analysis.Schauder
end

noncomputable section

open Set
open scoped BigOperators NNReal Topology

namespace DifferentialGeometry.Analysis.Schauder

section Holder

variable {X G : Type*} [MetricSpace X]
  [NormedAddCommGroup G]

theorem holderWith_tsum {alpha : NNReal} {C : Nat → NNReal}
    {f : Nat → X → G} (hC : Summable C)
    (hf : ∀ n, HolderWith (C n) alpha (f n))
    (hpoint : ∀ x, Summable fun n ↦ f n x) :
    HolderWith (∑' n, C n) alpha (fun x ↦ ∑' n, f n x) := by
  have hfinset : ∀ s : Finset Nat,
      HolderWith (∑ n ∈ s, C n) alpha
        (fun x ↦ ∑ n ∈ s, f n x) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
        intro x y
        simp only [Finset.sum_empty, edist_self]
        exact bot_le
    | @insert n s hn ih =>
        intro x y
        simpa only [Finset.sum_insert hn, Pi.add_apply] using
          ((hf n).add ih) x y
  have hpartial : ∀ N,
      HolderWith (∑' n, C n) alpha
        (fun x ↦ ∑ n ∈ Finset.range N, f n x) := by
    intro N
    exact (hfinset (Finset.range N)).mono
      (hC.sum_le_tsum (Finset.range N) fun _ _ ↦ bot_le)
  intro x y
  exact le_of_tendsto
    ((hpoint x).hasSum.tendsto_sum_nat.edist
      (hpoint y).hasSum.tendsto_sum_nat)
    (Filter.Eventually.of_forall fun N ↦ hpartial N x y)

end Holder

section BoundedHolder

variable {X F : Type*} [MetricSpace X]
  [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F]

private theorem exists_boundedHolderSpace_pointwise_tsum
    {alpha : NNReal}
    (f : Nat → BoundedHolderSpace (X := X) (F := F) alpha)
    (hf : Summable fun n ↦ ‖f n‖) :
    ∃ g : BoundedHolderSpace (X := X) (F := F) alpha,
      (∀ x, g x = ∑' n, f n x) ∧
      ‖g‖ ≤ (((2 : NNReal) * ∑' n, ‖f n‖₊ : NNReal) : Real) := by
  let g : X → F := fun x ↦ ∑' n, f n x
  have hfNN : Summable fun n ↦ ‖f n‖₊ := by
    rw [← NNReal.summable_coe]
    simpa only [coe_nnNorm] using hf
  let S : NNReal := ∑' n, ‖f n‖₊
  have hpointNorm : ∀ x, Summable fun n ↦ ‖f n x‖ := by
    intro x
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_boundedHolderSpace_apply_le (f n) x) hf
  have hpoint : ∀ x, Summable fun n ↦ f n x := by
    intro x
    exact Summable.of_norm (hpointNorm x)
  have hholder : HolderWith S alpha g := by
    exact holderWith_tsum hfNN
      (fun n ↦ boundedHolderSpace_holderWith (f n)) hpoint
  have hsup : eSupNormOn Set.univ g ≤ S := by
    rw [eSupNormOn_le]
    intro x _hx
    have hx : ‖g x‖ ≤ (S : Real) := by
      calc
        ‖g x‖ ≤ ∑' n, ‖f n x‖ :=
          norm_tsum_le_tsum_norm (hpointNorm x)
        _ ≤ ∑' n, ‖f n‖ :=
          (hpointNorm x).tsum_le_tsum
            (fun n ↦ norm_boundedHolderSpace_apply_le (f n) x) hf
        _ = S := by
          dsimp only [S]
          rw [NNReal.coe_tsum]
          simp only [coe_nnNorm]
    simpa only [ENNReal.ofReal_coe_nnreal] using
      ENNReal.ofReal_le_ofReal hx
  have hgauge : eHolderGauge alpha g ≤ ((2 : NNReal) * S : NNReal) := by
    unfold eHolderGauge
    calc
      eSupNormOn Set.univ g + eHolderNorm alpha g ≤
          (S : ENNReal) + S := add_le_add hsup hholder.eHolderNorm_le
      _ = ((2 : NNReal) * S : NNReal) := by
        push_cast
        ring
  have hfinite : IsBoundedHolder alpha g :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top hgauge
  let G : BoundedHolderSpace (X := X) (F := F) alpha := ⟨g, hfinite⟩
  refine ⟨G, fun x ↦ rfl, ?_⟩
  rw [norm_boundedHolderSpace_eq]
  have hreal := ENNReal.toReal_mono
    (show ((((2 : NNReal) * S : NNReal) : ENNReal) ≠ ⊤) from
      ENNReal.coe_ne_top) hgauge
  change (eHolderGauge alpha g).toReal ≤ (((2 : NNReal) * S : NNReal) : Real)
  simpa only [ENNReal.toReal_ofNat, ENNReal.toReal_mul, ENNReal.coe_toReal,
    S] using hreal

instance (alpha : NNReal) :
    CompleteSpace (BoundedHolderSpace (X := X) (F := F) alpha) := by
  apply NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
  intro f hf
  obtain ⟨g, hg, _hgnorm⟩ :=
    exists_boundedHolderSpace_pointwise_tsum f hf
  refine ⟨g, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hfPoint : ∀ x, Summable fun n ↦ f n x := by
    intro x
    exact Summable.of_norm_bounded hf fun n ↦
      norm_boundedHolderSpace_apply_le (f n) x
  have htailBound : ∀ N,
      ‖(∑ n ∈ Finset.range N, f n) - g‖ ≤
        (((2 : NNReal) * ∑' m, ‖f (m + N)‖₊ : NNReal) : Real) := by
    intro N
    have htailSummable : Summable fun m ↦ ‖f (m + N)‖ :=
      (summable_nat_add_iff (f := fun n ↦ ‖f n‖) N).mpr hf
    obtain ⟨tail, htail, htailNorm⟩ :=
      exists_boundedHolderSpace_pointwise_tsum
        (fun m ↦ f (m + N)) htailSummable
    have hdiff : (∑ n ∈ Finset.range N, f n) - g = -tail := by
      apply boundedHolderSpace_ext
      intro x
      rw [boundedHolderSpace_sub_apply, boundedHolderSpace_neg_apply,
        boundedHolderSpace_sum_apply]
      rw [hg x, htail x]
      have hsum := (hfPoint x).sum_add_tsum_nat_add N
      rw [← hsum]
      abel
    rw [hdiff, norm_neg]
    exact htailNorm
  have htailZero : Filter.Tendsto
      (fun N ↦ (((2 : NNReal) *
        ∑' m, ‖f (m + N)‖₊ : NNReal) : Real))
      Filter.atTop (nhds 0) := by
    have hNN :=
      (NNReal.tendsto_sum_nat_add (fun n ↦ ‖f n‖₊)).const_mul
        (2 : NNReal)
    have hNN' : Filter.Tendsto
        (fun N ↦ (2 : NNReal) * ∑' m, ‖f (m + N)‖₊)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hNN
    have hR : Filter.Tendsto
        (fun N ↦ (((2 : NNReal) *
          ∑' m, ‖f (m + N)‖₊ : NNReal) : Real))
        Filter.atTop (nhds (((0 : NNReal) : Real))) :=
      NNReal.tendsto_coe.mpr hNN'
    simpa only [NNReal.coe_zero] using hR
  exact squeeze_zero (fun _ ↦ norm_nonneg _) htailBound htailZero

end BoundedHolder

section Elliptic

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F]

private theorem exists_contDiffHolderSpace_pointwise_tsum
    {k : Nat} {alpha : NNReal}
    (f : Nat → ContDiffHolderSpace (V := V) (F := F) k alpha)
    (hf : Summable fun n ↦ ‖f n‖) :
    ∃ g : ContDiffHolderSpace (V := V) (F := F) k alpha,
      (∀ x, g x = ∑' n, f n x) ∧
      ‖g‖ ≤ ((((k + 2 : Nat) : NNReal) * ∑' n, ‖f n‖₊ : NNReal) : Real) := by
  let g : V → F := fun x ↦ ∑' n, f n x
  have hfNN : Summable fun n ↦ ‖f n‖₊ := by
    rw [← NNReal.summable_coe]
    simpa only [coe_nnNorm] using hf
  let S : NNReal := ∑' n, ‖f n‖₊
  have hcont : ∀ n, ContDiff Real k (contDiffHolderSpaceFun (f n)) := by
    intro n
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (f n).2.1.1 x (Set.mem_univ x)
  have hjetBound : ∀ (j n : Nat) (x : V), (j : ℕ∞) ≤ k →
      ‖iteratedFDeriv Real j (contDiffHolderSpaceFun (f n)) x‖ ≤ ‖f n‖ := by
    intro j n x hj
    exact contDiffHolderSpace_iteratedFDeriv_norm_le (f n)
      (by exact_mod_cast hj) x
  have hgCont : ContDiff Real k g := by
    exact contDiff_tsum (v := fun _ n ↦ ‖f n‖) hcont
      (fun _ _ ↦ hf) hjetBound
  have hjetEq : ∀ (j : Nat), (j : ℕ∞) ≤ k → ∀ x,
      iteratedFDeriv Real j g x =
        ∑' n, iteratedFDeriv Real j (contDiffHolderSpaceFun (f n)) x := by
    intro j hj x
    exact iteratedFDeriv_tsum_apply (v := fun _ n ↦ ‖f n‖) hcont
      (fun _ _ ↦ hf) hjetBound hj x
  have hjetNormSummable : ∀ (j : Nat), (j : ℕ∞) ≤ k → ∀ x,
      Summable fun n ↦
        ‖iteratedFDeriv Real j (contDiffHolderSpaceFun (f n)) x‖ := by
    intro j hj x
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ hjetBound j n x hj) hf
  have hjetSummable : ∀ (j : Nat), (j : ℕ∞) ≤ k → ∀ x,
      Summable fun n ↦
        iteratedFDeriv Real j (contDiffHolderSpaceFun (f n)) x := by
    intro j hj x
    exact Summable.of_norm_bounded hf fun n ↦ hjetBound j n x hj
  have htermHolder : ∀ n, HolderWith ‖f n‖₊ alpha
      (Set.univ.domRestrict
        (iteratedFDeriv Real k (contDiffHolderSpaceFun (f n)))) := by
    intro n
    apply topSpatialJet_holderWith_restrict
    rw [eContDiffHolderGaugeOn_eq_ofReal_norm]
    simp only [ofReal_norm, eNorm_eq_nnNorm, le_refl]
  have htopHolderTsum : HolderWith S alpha
      (fun x : (Set.univ : Set V) ↦
        ∑' n, Set.univ.domRestrict
          (iteratedFDeriv Real k
            (contDiffHolderSpaceFun (f n))) x) := by
    exact holderWith_tsum hfNN htermHolder fun x ↦
      hjetSummable k (by exact_mod_cast (le_refl k)) x
  have htopHolder : HolderWith S alpha
      (Set.univ.domRestrict (iteratedFDeriv Real k g)) := by
    intro x y
    change edist (iteratedFDeriv Real k g x)
      (iteratedFDeriv Real k g y) ≤ _
    rw [hjetEq k (by exact_mod_cast (le_refl k)) x,
      hjetEq k (by exact_mod_cast (le_refl k)) y]
    exact htopHolderTsum x y
  have hspatial : ∀ j ≤ k, ∀ x ∈ (Set.univ : Set V),
      ‖iteratedFDeriv Real j g x‖ ≤ S := by
    intro j hj x _hx
    rw [hjetEq j (by exact_mod_cast hj) x]
    calc
      ‖∑' n, iteratedFDeriv Real j
          (contDiffHolderSpaceFun (f n)) x‖ ≤
          ∑' n, ‖iteratedFDeriv Real j
            (contDiffHolderSpaceFun (f n)) x‖ :=
        norm_tsum_le_tsum_norm (hjetNormSummable j (by exact_mod_cast hj) x)
      _ ≤ ∑' n, ‖f n‖ :=
        (hjetNormSummable j (by exact_mod_cast hj) x).tsum_le_tsum
          (fun n ↦ hjetBound j n x (by exact_mod_cast hj)) hf
      _ = S := by
        dsimp only [S]
        rw [NNReal.coe_tsum]
        simp only [coe_nnNorm]
  have hgauge : eContDiffHolderGaugeOn k alpha Set.univ g ≤
      (∑ _j ∈ Finset.range (k + 1), (S : ENNReal)) + S :=
    eContDiffHolderGaugeOn_le (fun _ ↦ S) S hspatial htopHolder
  have hfinite : eContDiffHolderGaugeOn k alpha Set.univ g ≠ ⊤ := by
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.coe_ne_top,
        ENNReal.coe_ne_top⟩) hgauge
  let G : ContDiffHolderSpace (V := V) (F := F) k alpha :=
    ⟨g, ⟨⟨fun x _ ↦ hgCont.contDiffAt, htopHolder.memHolder⟩, hfinite⟩⟩
  have hgauge' : eContDiffHolderGaugeOn k alpha Set.univ g ≤
      (((k + 2 : Nat) : NNReal) * S : NNReal) := by
    calc
      eContDiffHolderGaugeOn k alpha Set.univ g ≤
          (∑ _j ∈ Finset.range (k + 1), (S : ENNReal)) + S := hgauge
      _ = (((k + 2 : Nat) : NNReal) * S : NNReal) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
  refine ⟨G, fun x ↦ rfl, ?_⟩
  rw [norm_contDiffHolderSpace_eq]
  have hreal := ENNReal.toReal_mono
    (show ((((k + 2 : Nat) : NNReal) * S : NNReal) : ENNReal) ≠ ⊤ from
      ENNReal.coe_ne_top) hgauge'
  change (eContDiffHolderGaugeOn k alpha Set.univ g).toReal ≤
    ((((k + 2 : Nat) : NNReal) * S : NNReal) : Real)
  simpa only [ENNReal.toReal_ofNat, ENNReal.toReal_mul, ENNReal.coe_toReal,
    Nat.cast_ofNat, S] using hreal

instance (k : Nat) (alpha : NNReal) :
    CompleteSpace (ContDiffHolderSpace (V := V) (F := F) k alpha) := by
  apply NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
  intro f hf
  obtain ⟨g, hg, _hgnorm⟩ :=
    exists_contDiffHolderSpace_pointwise_tsum f hf
  refine ⟨g, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hfPoint : ∀ x, Summable fun n ↦ f n x := by
    intro x
    exact Summable.of_norm_bounded hf fun n ↦
      norm_contDiffHolderSpace_apply_le (f n) x
  have htailBound : ∀ N,
      ‖(∑ n ∈ Finset.range N, f n) - g‖ ≤
        ((((k + 2 : Nat) : NNReal) *
          ∑' m, ‖f (m + N)‖₊ : NNReal) : Real) := by
    intro N
    have htailSummable : Summable fun m ↦ ‖f (m + N)‖ :=
      (summable_nat_add_iff (f := fun n ↦ ‖f n‖) N).mpr hf
    obtain ⟨tail, htail, htailNorm⟩ :=
      exists_contDiffHolderSpace_pointwise_tsum
        (fun m ↦ f (m + N)) htailSummable
    have hdiff : (∑ n ∈ Finset.range N, f n) - g = -tail := by
      apply contDiffHolderSpace_ext
      intro x
      rw [contDiffHolderSpace_sub_apply, contDiffHolderSpace_neg_apply,
        contDiffHolderSpace_sum_apply]
      rw [hg x, htail x]
      have hsum := (hfPoint x).sum_add_tsum_nat_add N
      rw [← hsum]
      abel
    rw [hdiff, norm_neg]
    exact htailNorm
  have htailZero : Filter.Tendsto
      (fun N ↦ ((((k + 2 : Nat) : NNReal) *
        ∑' m, ‖f (m + N)‖₊ : NNReal) : Real))
      Filter.atTop (nhds 0) := by
    have hNN :=
      (NNReal.tendsto_sum_nat_add (fun n ↦ ‖f n‖₊)).const_mul
        ((k + 2 : Nat) : NNReal)
    have hNN' : Filter.Tendsto
        (fun N ↦ ((k + 2 : Nat) : NNReal) *
          ∑' m, ‖f (m + N)‖₊)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hNN
    have hR : Filter.Tendsto
        (fun N ↦ ((((k + 2 : Nat) : NNReal) *
          ∑' m, ‖f (m + N)‖₊ : NNReal) : Real))
        Filter.atTop (nhds (((0 : NNReal) : Real))) :=
      NNReal.tendsto_coe.mpr hNN'
    simpa only [NNReal.coe_zero] using hR
  exact squeeze_zero (fun _ ↦ norm_nonneg _) htailBound htailZero

end Elliptic

section Parabolic

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
  [NormedAddCommGroup F] [NormedSpace Real F] [CompleteSpace F]

private theorem exists_parabolicC2HolderSpace_pointwise_tsum
    {alpha : NNReal}
    (u : Nat → ParabolicC2HolderSpace (V := V) (F := F) alpha)
    (hu : Summable fun n ↦ ‖u n‖) :
    ∃ v : ParabolicC2HolderSpace (V := V) (F := F) alpha,
      (∀ t x, v t x = ∑' n, u n t x) ∧
      ‖v‖ ≤ (((6 : NNReal) * ∑' n, ‖u n‖₊ : NNReal) : Real) := by
  let v : Real → V → F := fun t x ↦ ∑' n, u n t x
  have huNN : Summable fun n ↦ ‖u n‖₊ := by
    rw [← NNReal.summable_coe]
    simpa only [coe_nnNorm] using hu
  let S : NNReal := ∑' n, ‖u n‖₊
  have hvalueSummable : ∀ t x, Summable fun n ↦ u n t x := by
    intro t x
    exact Summable.of_norm_bounded hu fun n ↦
      norm_parabolicC2HolderSpace_apply_le (u n) t x
  have hspaceCont : ∀ n t,
      ContDiff Real 2 (parabolicC2HolderSpaceFun (u n) t) := by
    intro n t
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (u n).2.1.1.1 (parabolicPoint t x) (Set.mem_univ _)
  have hspaceJetBound : ∀ (j n : Nat) (t : Real) (x : V),
      (j : ℕ∞) ≤ 2 →
      ‖iteratedFDeriv Real j
        (parabolicC2HolderSpaceFun (u n) t) x‖ ≤ ‖u n‖ := by
    intro j n t x hj
    simpa only [parabolicSpatialJet, parabolicPoint_time,
      parabolicPoint_space] using
        parabolicC2HolderSpace_spatialJet_norm_le (u n)
          (by exact_mod_cast hj) (parabolicPoint t x)
  have hvSpaceCont : ∀ t, ContDiff Real 2 (v t) := by
    intro t
    exact contDiff_tsum (v := fun _ n ↦ ‖u n‖) (fun n ↦ hspaceCont n t)
      (fun _ _ ↦ hu) (fun j n x hj ↦ hspaceJetBound j n t x hj)
  have hspaceJetEq : ∀ (j : Nat), (j : ℕ∞) ≤ 2 → ∀ p,
      parabolicSpatialJet j v p =
        ∑' n, parabolicSpatialJet j
          (parabolicC2HolderSpaceFun (u n)) p := by
    intro j hj p
    unfold parabolicSpatialJet
    exact iteratedFDeriv_tsum_apply (v := fun _ n ↦ ‖u n‖)
      (fun n ↦ hspaceCont n p.time) (fun _ _ ↦ hu)
      (fun q n x hq ↦ hspaceJetBound q n p.time x hq) hj p.space
  have hspaceJetNormSummable : ∀ (j : Nat), (j : ℕ∞) ≤ 2 → ∀ p,
      Summable fun n ↦ ‖parabolicSpatialJet j
        (parabolicC2HolderSpaceFun (u n)) p‖ := by
    intro j hj p
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        simpa only [parabolicSpatialJet] using
          hspaceJetBound j n p.time p.space hj) hu
  have hspaceJetSummable : ∀ (j : Nat), (j : ℕ∞) ≤ 2 → ∀ p,
      Summable fun n ↦ parabolicSpatialJet j
        (parabolicC2HolderSpaceFun (u n)) p := by
    intro j hj p
    exact Summable.of_norm_bounded hu fun n ↦ by
      simpa only [parabolicSpatialJet] using
        hspaceJetBound j n p.time p.space hj
  have htimeHasDerivAt : ∀ n x t,
      HasDerivAt (fun s ↦ u n s x)
        (parabolicTimeDerivative (parabolicC2HolderSpaceFun (u n))
          (parabolicPoint t x)) t := by
    intro n x t
    have hdiff := (u n).2.1.1.2 (parabolicPoint t x) (Set.mem_univ _)
    change HasDerivAt (fun s ↦ (u n) s x) (deriv (fun s ↦ (u n) s x) t) t
    exact hdiff.hasDerivAt
  have htimeBound : ∀ n x t,
      ‖parabolicTimeDerivative (parabolicC2HolderSpaceFun (u n))
        (parabolicPoint t x)‖ ≤ ‖u n‖ := by
    intro n x t
    exact parabolicC2HolderSpace_timeDerivative_norm_le (u n)
      (parabolicPoint t x)
  have hvTimeHasDerivAt : ∀ x t,
      HasDerivAt (fun s ↦ v s x)
        (∑' n, parabolicTimeDerivative
          (parabolicC2HolderSpaceFun (u n)) (parabolicPoint t x)) t := by
    intro x t
    exact hasDerivAt_tsum hu (fun n s ↦ htimeHasDerivAt n x s)
      (fun n s ↦ htimeBound n x s) (hvalueSummable 0 x) t
  have htimeEq : ∀ p, parabolicTimeDerivative v p =
      ∑' n, parabolicTimeDerivative
        (parabolicC2HolderSpaceFun (u n)) p := by
    intro p
    unfold parabolicTimeDerivative
    rw [fderiv_apply_one_eq_deriv]
    exact (hvTimeHasDerivAt p.space p.time).deriv
  have htimeNormSummable : ∀ p, Summable fun n ↦
      ‖parabolicTimeDerivative
        (parabolicC2HolderSpaceFun (u n)) p‖ := by
    intro p
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ parabolicC2HolderSpace_timeDerivative_norm_le (u n) p) hu
  have htimeSummable : ∀ p, Summable fun n ↦
      parabolicTimeDerivative
        (parabolicC2HolderSpaceFun (u n)) p := by
    intro p
    exact Summable.of_norm_bounded hu fun n ↦
      parabolicC2HolderSpace_timeDerivative_norm_le (u n) p
  have htermSpaceHolder : ∀ n, HolderWith ‖u n‖₊ alpha
      (Set.univ.domRestrict (parabolicSpatialJet 2
        (parabolicC2HolderSpaceFun (u n)))) := by
    intro n
    apply parabolicSpatialJet_holderWith_restrict
    rw [eParabolicC2HolderGaugeOn_eq_ofReal_norm]
    simp only [ofReal_norm, eNorm_eq_nnNorm, le_refl]
  have htermTimeHolder : ∀ n, HolderWith ‖u n‖₊ alpha
      (Set.univ.domRestrict (parabolicTimeDerivative
        (parabolicC2HolderSpaceFun (u n)))) := by
    intro n
    apply parabolicTimeDerivative_holderWith_restrict
    rw [eParabolicC2HolderGaugeOn_eq_ofReal_norm]
    simp only [ofReal_norm, eNorm_eq_nnNorm, le_refl]
  have hspaceHolderTsum : HolderWith S alpha
      (fun p : (Set.univ : Set (ParabolicPoint V)) ↦
        ∑' n, Set.univ.domRestrict (parabolicSpatialJet 2
          (parabolicC2HolderSpaceFun (u n))) p) := by
    exact holderWith_tsum huNN htermSpaceHolder fun p ↦
      hspaceJetSummable 2 (by norm_num) p
  have htimeHolderTsum : HolderWith S alpha
      (fun p : (Set.univ : Set (ParabolicPoint V)) ↦
        ∑' n, Set.univ.domRestrict (parabolicTimeDerivative
          (parabolicC2HolderSpaceFun (u n))) p) := by
    exact holderWith_tsum huNN htermTimeHolder fun p ↦ htimeSummable p
  have hspaceHolder : HolderWith S alpha
      (Set.univ.domRestrict (parabolicSpatialJet 2 v)) := by
    intro p q
    change edist (parabolicSpatialJet 2 v p)
      (parabolicSpatialJet 2 v q) ≤ _
    rw [hspaceJetEq 2 (by norm_num) p, hspaceJetEq 2 (by norm_num) q]
    exact hspaceHolderTsum p q
  have htimeHolder : HolderWith S alpha
      (Set.univ.domRestrict (parabolicTimeDerivative v)) := by
    intro p q
    change edist (parabolicTimeDerivative v p)
      (parabolicTimeDerivative v q) ≤ _
    rw [htimeEq p, htimeEq q]
    exact htimeHolderTsum p q
  have hspatial : ∀ j < 3, ∀ p ∈ (Set.univ : Set (ParabolicPoint V)),
      ‖parabolicSpatialJet j v p‖ ≤ S := by
    intro j hj p _hp
    have hj' : (j : ℕ∞) ≤ 2 := by exact_mod_cast (by omega : j ≤ 2)
    rw [hspaceJetEq j hj' p]
    calc
      ‖∑' n, parabolicSpatialJet j
          (parabolicC2HolderSpaceFun (u n)) p‖ ≤
          ∑' n, ‖parabolicSpatialJet j
            (parabolicC2HolderSpaceFun (u n)) p‖ :=
        norm_tsum_le_tsum_norm (hspaceJetNormSummable j hj' p)
      _ ≤ ∑' n, ‖u n‖ :=
        (hspaceJetNormSummable j hj' p).tsum_le_tsum
          (fun n ↦ parabolicC2HolderSpace_spatialJet_norm_le (u n)
            (by omega) p) hu
      _ = S := by
        dsimp only [S]
        rw [NNReal.coe_tsum]
        simp only [coe_nnNorm]
  have htime : ∀ p ∈ (Set.univ : Set (ParabolicPoint V)),
      ‖parabolicTimeDerivative v p‖ ≤ S := by
    intro p _hp
    rw [htimeEq p]
    calc
      ‖∑' n, parabolicTimeDerivative
          (parabolicC2HolderSpaceFun (u n)) p‖ ≤
          ∑' n, ‖parabolicTimeDerivative
            (parabolicC2HolderSpaceFun (u n)) p‖ :=
        norm_tsum_le_tsum_norm (htimeNormSummable p)
      _ ≤ ∑' n, ‖u n‖ :=
        (htimeNormSummable p).tsum_le_tsum
          (fun n ↦ parabolicC2HolderSpace_timeDerivative_norm_le (u n) p) hu
      _ = S := by
        dsimp only [S]
        rw [NNReal.coe_tsum]
        simp only [coe_nnNorm]
  have hgauge : eParabolicC2HolderGaugeOn alpha Set.univ v ≤
      (∑ _j ∈ Finset.range 3, (S : ENNReal)) + S + S + S :=
    eParabolicC2HolderGaugeOn_le (fun _ ↦ S) S S S
      hspatial htime hspaceHolder htimeHolder
  have hgauge' : eParabolicC2HolderGaugeOn alpha Set.univ v ≤
      ((6 : NNReal) * S : NNReal) := by
    calc
      eParabolicC2HolderGaugeOn alpha Set.univ v ≤
          (∑ _j ∈ Finset.range 3, (S : ENNReal)) + S + S + S := hgauge
      _ = ((6 : NNReal) * S : NNReal) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        norm_num
        ring
  have hfinite : eParabolicC2HolderGaugeOn alpha Set.univ v ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top hgauge'
  let Vsum : ParabolicC2HolderSpace (V := V) (F := F) alpha :=
    ⟨v, ⟨⟨⟨fun p _ ↦ (hvSpaceCont p.time).contDiffAt,
      fun p _ ↦ (hvTimeHasDerivAt p.space p.time).differentiableAt⟩,
      hspaceHolder.memHolder, htimeHolder.memHolder⟩, hfinite⟩⟩
  refine ⟨Vsum, fun _ _ ↦ rfl, ?_⟩
  rw [norm_parabolicC2HolderSpace_eq]
  have hreal := ENNReal.toReal_mono
    (show (((6 : NNReal) * S : NNReal) : ENNReal) ≠ ⊤ from
      ENNReal.coe_ne_top) hgauge'
  change (eParabolicC2HolderGaugeOn alpha Set.univ v).toReal ≤
    (((6 : NNReal) * S : NNReal) : Real)
  simpa only [ENNReal.toReal_ofNat, ENNReal.toReal_mul, ENNReal.coe_toReal,
    Nat.cast_ofNat, S] using hreal

instance (alpha : NNReal) :
    CompleteSpace (ParabolicC2HolderSpace (V := V) (F := F) alpha) := by
  apply NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
  intro u hu
  obtain ⟨v, hv, _hvnorm⟩ :=
    exists_parabolicC2HolderSpace_pointwise_tsum u hu
  refine ⟨v, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have huPoint : ∀ t x, Summable fun n ↦ u n t x := by
    intro t x
    exact Summable.of_norm_bounded hu fun n ↦
      norm_parabolicC2HolderSpace_apply_le (u n) t x
  have htailBound : ∀ N,
      ‖(∑ n ∈ Finset.range N, u n) - v‖ ≤
        (((6 : NNReal) * ∑' m, ‖u (m + N)‖₊ : NNReal) : Real) := by
    intro N
    have htailSummable : Summable fun m ↦ ‖u (m + N)‖ :=
      (summable_nat_add_iff (f := fun n ↦ ‖u n‖) N).mpr hu
    obtain ⟨tail, htail, htailNorm⟩ :=
      exists_parabolicC2HolderSpace_pointwise_tsum
        (fun m ↦ u (m + N)) htailSummable
    have hdiff : (∑ n ∈ Finset.range N, u n) - v = -tail := by
      apply parabolicC2HolderSpace_ext
      intro t x
      rw [parabolicC2HolderSpace_sub_apply,
        parabolicC2HolderSpace_neg_apply,
        parabolicC2HolderSpace_sum_apply]
      rw [hv t x, htail t x]
      have hsum := (huPoint t x).sum_add_tsum_nat_add N
      rw [← hsum]
      abel
    rw [hdiff, norm_neg]
    exact htailNorm
  have htailZero : Filter.Tendsto
      (fun N ↦ (((6 : NNReal) *
        ∑' m, ‖u (m + N)‖₊ : NNReal) : Real))
      Filter.atTop (nhds 0) := by
    have hNN :=
      (NNReal.tendsto_sum_nat_add (fun n ↦ ‖u n‖₊)).const_mul
        (6 : NNReal)
    have hNN' : Filter.Tendsto
        (fun N ↦ (6 : NNReal) * ∑' m, ‖u (m + N)‖₊)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hNN
    have hR : Filter.Tendsto
        (fun N ↦ (((6 : NNReal) *
          ∑' m, ‖u (m + N)‖₊ : NNReal) : Real))
        Filter.atTop (nhds (((0 : NNReal) : Real))) :=
      NNReal.tendsto_coe.mpr hNN'
    simpa only [NNReal.coe_zero] using hR
  exact squeeze_zero (fun _ ↦ norm_nonneg _) htailBound htailZero

end Parabolic

end DifferentialGeometry.Analysis.Schauder
