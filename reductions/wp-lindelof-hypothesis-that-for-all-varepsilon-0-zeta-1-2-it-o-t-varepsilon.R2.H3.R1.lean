import OMAReductions.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2

-- 改编自 lefttosolve2/open-math-agents @ 9a3fcaa9，Apache-2.0。
-- 原文件为 Erdos462.erdos_462.R1.H1.R2.H3.R1.lean，沿用 @laurilehtinen 对 OpenAI 证明的移植。
-- 本题将数域上的比较定理与临界线上的分析估计相接。

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Tent ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open Filter Topology
public structure Line where
  a : ℝ
  b : ℝ
public def Line.eval (l : Line) (x : ℝ) := l.a * x + l.b
public instance : CoeFun Line (fun _ ↦ ℝ → ℝ) := ⟨Line.eval⟩
namespace Line
theorem apply (l : Line) (x : ℝ) : l x = l.a * x + l.b := rfl
@[simp] theorem mk_apply (a b x : ℝ) : (Line.mk a b) x = a * x + b := rfl
@[simp] theorem apply_zero (l : Line) : l 0 = l.b := by simp [apply]
theorem continuous (l : Line) : Continuous l := by
  exact (continuous_const.mul continuous_id).add continuous_const
theorem mono {l : Line} (h : 0 ≤ l.a) : Monotone l :=
  fun _ _ h' ↦ add_le_add_left (mul_le_mul_of_nonneg_left h' h) _
theorem anti {l : Line} (h : l.a ≤ 0) : Antitone l :=
  fun _ _ h' ↦ add_le_add_left (mul_le_mul_of_nonpos_left h' h) _
public def lower (l : Line) (r : ℝ) : Line := ⟨l.a, l.b - r⟩
@[simp] theorem lower_a (l : Line) (r : ℝ) : (l.lower r).a = l.a := rfl
@[simp] theorem lower_b (l : Line) (r : ℝ) : (l.lower r).b = l.b - r := rfl
@[simp] theorem lower_apply (l : Line) (r x : ℝ) : l.lower r x = l x - r :=
  (add_sub_assoc ..).symm
@[simp] theorem lower_zero (l : Line) : l.lower 0 = l := by cases l; simp [lower]
end Line
public structure Tent where
  I : Type
  J : Type
  [finI : Fintype I]
  [finJ : Fintype J]
  [ne : Nonempty I]
  head : I → Line
  row : Line
  side : J → Line
  head_pos : ∀ i, 0 < (head i).a
  row_neg : row.a < 0
  side_neg : ∀ j, (side j).a < 0
  head_neg : ∀ i, (head i).b < 0
  head_lt : ∀ i, (head i).b < row.b
  side_lt : ∀ j, (side j).b < row.b
public noncomputable instance _inst_tent_finI (t : Tent) : Fintype t.I := t.finI
public noncomputable instance _inst_tent_finJ (t : Tent) : Fintype t.J := t.finJ
public noncomputable instance _inst_tent_ne (t : Tent) : Nonempty t.I := t.ne
namespace Tent
variable (t : Tent) {x y : ℝ}
public def f (x : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (t.head · x)
public def branch : Option t.J → Line
  | none => t.row
  | some j => t.side j
public def g (x : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (t.branch · x)
public def W (x : ℝ) : ℝ := min (t.f x) (t.g x)
theorem head_le (x : ℝ) (i : t.I) : t.head i x ≤ t.f x :=
  Finset.le_sup' (t.head · x) (Finset.mem_univ i)
theorem row_le (x : ℝ) : t.row x ≤ t.g x :=
  Finset.le_sup' (t.branch · x) (Finset.mem_univ none)
theorem side_le (x : ℝ) (j : t.J) : t.side j x ≤ t.g x :=
  Finset.le_sup' (t.branch · x) (Finset.mem_univ (some j))
theorem f_le : t.f x ≤ y ↔ ∀ i, t.head i x ≤ y := by simp [f]
theorem f_lt : t.f x < y ↔ ∀ i, t.head i x < y := by simp [f]
theorem g_le : t.g x ≤ y ↔ t.row x ≤ y ∧ ∀ j, t.side j x ≤ y := by simp [g, branch, Option.forall]
theorem g_lt : t.g x < y ↔ t.row x < y ∧ ∀ j, t.side j x < y := by simp [g, branch, Option.forall]
theorem continuous_f : Continuous t.f :=
  Continuous.finset_sup'_apply _ (fun _ _ ↦ Line.continuous _)
theorem continuous_g : Continuous t.g :=
  Continuous.finset_sup'_apply _ (fun _ _ ↦ Line.continuous _)
theorem continuous_W : Continuous t.W := t.continuous_f.min t.continuous_g
theorem f_mono : Monotone t.f := fun _ _ h ↦
  Finset.sup'_mono_fun (fun i _ ↦ Line.mono (t.head_pos i).le h)
theorem g_anti : Antitone t.g := fun _ _ h ↦
  Finset.sup'_mono_fun (fun i _ ↦ Line.anti (l := t.branch i) (by
    cases i with
    | none => exact t.row_neg.le
    | some j => exact (t.side_neg j).le) h)
theorem f_neg : t.f 0 < 0 := t.f_lt.mpr fun i ↦ by simpa using t.head_neg i
theorem f_lt_row : t.f 0 < t.row.b := t.f_lt.mpr fun i ↦ by simpa using t.head_lt i
@[simp] theorem g_zero : t.g 0 = t.row.b := by
  refine le_antisymm (t.g_le.mpr ⟨by simp, fun j ↦ ?_⟩) (by simpa using t.row_le 0)
  simpa using (t.side_lt j).le
@[simp] theorem W_zero : t.W 0 = t.f 0 := min_eq_left (by simpa using t.f_lt_row.le)
public def ValidCut (d : ℝ) : Prop := 0 < d ∧ t.f d ≤ 0 ∧ t.f d ≤ t.g d
theorem exists_validCut : ∃ d, t.ValidCut d := by
  have h : ∀ᶠ d in 𝓝[>] (0 : ℝ), t.ValidCut d := by
    have h₁ : ∀ᶠ d in 𝓝 (0 : ℝ), t.f d < 0 :=
      t.continuous_f.continuousAt.eventually (gt_mem_nhds t.f_neg)
    have h₂ : ∀ᶠ d in 𝓝 (0 : ℝ), t.f d < t.g d :=
      t.continuous_f.continuousAt.eventually_lt t.continuous_g.continuousAt
        (by simpa using t.f_lt_row)
    filter_upwards [self_mem_nhdsWithin, (h₁.and h₂).filter_mono nhdsWithin_le_nhds] with d hd h
    exact ⟨hd, h.1.le, h.2.le⟩
  exact h.exists
theorem W_le (x : ℝ) : t.W x ≤ t.row.b := by
  rcases le_total x 0 with h | h
  · exact (min_le_left _ _).trans ((t.f_mono h).trans t.f_lt_row.le)
  · exact (min_le_right _ _).trans ((t.g_anti h).trans (le_of_eq t.g_zero))
theorem ValidCut.nonpos {t : Tent} {d : ℝ} (h : t.ValidCut d) (hx : x ≤ d) :
    t.W x ≤ 0 :=
  (min_le_left _ _).trans ((t.f_mono hx).trans h.2.1)
public def straight (u v : Line) (hu : 0 < u.a) (hv : v.a < 0)
    (hneg : u.b < 0) (hlt : u.b < v.b) : Tent where
  I := Unit
  J := Empty
  head _ := u
  row := v
  side := fun i ↦ i.elim
  head_pos _ := hu
  row_neg := hv
  side_neg := fun i ↦ i.elim
  head_neg _ := hneg
  head_lt _ := hlt
  side_lt := fun i ↦ i.elim
@[simp] theorem f_straight (u v : Line) (hu hv hn hl) (x : ℝ) :
    (straight u v hu hv hn hl).f x = u x :=
  le_antisymm ((f_le _).mpr fun _ ↦ le_rfl) (head_le (straight u v hu hv hn hl) x ())
@[simp] theorem g_straight (u v : Line) (hu hv hn hl) (x : ℝ) :
    (straight u v hu hv hn hl).g x = v x :=
  le_antisymm ((g_le _).mpr ⟨le_rfl, fun i ↦ Empty.elim i⟩) (row_le (straight u v hu hv hn hl) _)
public def damp (r p q : ℝ) : Tent where
  I := t.I
  J := t.J
  head i := (t.head i).lower (max r 0 + max p 0)
  row := t.row.lower (max r 0)
  side j := (t.side j).lower (max r 0 + max q 0)
  head_pos := t.head_pos
  row_neg := t.row_neg
  side_neg := t.side_neg
  head_neg i := sub_neg.mpr ((t.head_neg i).trans_le
    (add_nonneg (le_max_right _ _) (le_max_right _ _)))
  head_lt i := by
    simp only [Line.lower_b]
    linarith only [(t.head_lt i), le_max_right p 0]
  side_lt j := by
    simp only [Line.lower_b]
    linarith only [(t.side_lt j), le_max_right q 0]
public def lower (r : ℝ) : Tent where
  I := t.I
  J := t.J
  head i := (t.head i).lower (max r 0)
  row := t.row.lower (max r 0)
  side j := (t.side j).lower (max r 0)
  head_pos := t.head_pos
  row_neg := t.row_neg
  side_neg := t.side_neg
  head_neg i := sub_neg.mpr ((t.head_neg i).trans_le (le_max_right _ _))
  head_lt i := sub_lt_sub_right (t.head_lt i) _
  side_lt j := sub_lt_sub_right (t.side_lt j) _
@[simp] theorem lower_zero : t.lower 0 = t := by simp [lower]; rfl
@[simp] theorem f_lower (r x : ℝ) : (t.lower r).f x = t.f x - max r 0 := by
  apply eq_of_forall_ge_iff
  intro
  simp only [f_le, sub_le_iff_le_add, lower, Line.lower_apply]
@[simp] theorem g_lower (r x : ℝ) : (t.lower r).g x = t.g x - max r 0 := by
  apply eq_of_forall_ge_iff
  intro
  simp only [g_le, sub_le_iff_le_add, lower, Line.lower_apply]
@[simp] theorem W_lower (r x : ℝ) : (t.lower r).W x = t.W x - max r 0 := by
  simp [W, sub_eq_add_neg, min_add_add_right]
end Tent
public structure Sensors (R L : Type) where
  I : Type
  [fin : Fintype I]
  tent : I → Tent
  z : I → L → R
public noncomputable instance _inst_sensors_fin {R L : Type} (s : Sensors R L) : Fintype s.I := s.fin
namespace Sensors
variable {R R' L : Type} (S T : Sensors R L)
public def empty : Sensors R L := ⟨Empty, Empty.elim, Empty.elim⟩
public def append : Sensors R L where
  I := S.I ⊕ T.I
  tent := Sum.elim S.tent T.tent
  z := Sum.elim S.z T.z
public instance : Append (Sensors R L) := ⟨append⟩
public def lower (r : S.I → ℝ) : Sensors R L where
  I := S.I
  tent i := (S.tent i).lower (r i)
  z := S.z
@[simp] theorem lower_zero : S.lower (fun _ => 0) = S := by simp [lower]; rfl
public def damp (r p q : S.I → ℝ) : Sensors R L where
  I := S.I
  tent i := (S.tent i).damp (r i) (p i) (q i)
  z := S.z
public def map (f : R → R') : Sensors R' L where
  I := S.I
  tent := S.tent
  z i := f ∘ S.z i
public def Has (z : L → R) (t : Tent) : Prop := ∃ i, S.z i = z ∧ S.tent i = t
@[simp] theorem has (i : S.I) : S.Has (S.z i) (S.tent i) := ⟨i, rfl, rfl⟩
variable {S} {z : L → R} {t : Tent}
theorem Has.inl (h : S.Has z t) : (S ++ T).Has z t := by
  rcases h with ⟨i, rfl, rfl⟩
  exact ⟨Sum.inl i, rfl, rfl⟩
theorem Has.inr (h : S.Has z t) : (T ++ S).Has z t := by
  rcases h with ⟨i, rfl, rfl⟩
  exact ⟨Sum.inr i, rfl, rfl⟩
theorem Has.map (f : R → R') (h : S.Has z t) : (S.map f).Has (f ∘ z) t := by
  rcases h with ⟨i, rfl, rfl⟩
  exact ⟨i, rfl, rfl⟩
variable (S)
theorem lower_append (r : S.I → ℝ) (r' : T.I → ℝ) :
    (S ++ T).lower (Sum.elim r r') = S.lower r ++ T.lower r' := by
  change (S.append T).lower _ = (S.lower r).append _
  unfold append lower
  congr 1
  funext i
  cases i <;> rfl
theorem sum_append {M : Type*} [AddCommMonoid M] (f : (S ++ T).I → M) :
    ∑ i, f i = (∑ i, f (Sum.inl i)) + ∑ i, f (Sum.inr i) :=
  Fintype.sum_sum_type _
end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Cover ===
section
open Filter
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
public def Tent.Small (t : Tent) (C : ℝ) : Prop :=
  |t.row.a| ≤ C ∧ (∀ i, |(t.head i).a| ≤ C) ∧ (∀ j, |(t.side j).a| ≤ C)
namespace Sensors
variable {R L : Type}
public def Covers (S : Sensors R L) (z : L → R) (q : ℕ) (v : ℝ) : Prop :=
  ∀ᶠ s : ℝ in atTop, ∃ (n : ℕ) (t : Tent),
    S.Has z t ∧ v * (s / (q : ℝ) ^ n) ≤ t.W (s / (q : ℝ) ^ n)
public def CoversSmall (S : Sensors R L) (z : L → R) (q : ℕ) (v C : ℝ) : Prop :=
  ∀ᶠ s : ℝ in atTop, ∃ (n : ℕ) (t : Tent),
    S.Has z t ∧ t.Small C ∧ v * (s / (q : ℝ) ^ n) ≤ t.W (s / (q : ℝ) ^ n)
variable {S T : Sensors R L} {z : L → R} {q : ℕ} {v C : ℝ}
theorem Covers.mono (h : S.Covers z q v)
    (hST : ∀ ⦃z t⦄, S.Has z t → T.Has z t) :
    T.Covers z q v := by
  filter_upwards [h] with s hs
  obtain ⟨n, t, h, h'⟩ := hs
  exact ⟨n, t, hST h, h'⟩
end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Window ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
public structure Tent.Window (t : Tent) (d u peak : ℝ) : Prop where
  pos : 0 < d
  lt : d < u
  f_neg : t.f d < 0
  f_lt : t.f d < t.g d
  g_neg : t.g u < 0
  bound (s : ℝ) : t.W s < peak
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Signal ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public abbrev Signal (R L X : Type) [CommRing R] := L → MvPolynomial X R
namespace Signal
variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]
public def C : (L → R) →ₐ[R] Signal R L X :=
  AlgHom.pi fun l =>
    (Algebra.ofId R (MvPolynomial X R)).comp (Pi.evalAlgHom R _ l)
theorem C_apply (f : L → R) (l : L) :
    C (X := X) f l = MvPolynomial.C (f l) := rfl
public def var (x : X) : Signal R L X := fun _ => MvPolynomial.X x
theorem var_apply (x : X) (l : L) :
    var (R := R) x l = MvPolynomial.X x := rfl
public def rename (f : X → Y) : Signal R L X →ₐ[R] Signal R L Y :=
  AlgHom.pi fun l => (MvPolynomial.rename f).comp (Pi.evalAlgHom R _ l)
theorem rename_apply (f : X → Y) (z : Signal R L X) (l : L) :
    rename f z l = MvPolynomial.rename f (z l) := rfl
public def map (f : R →+* S) : Signal R L X →+* Signal S L X :=
  RingHom.pi fun l => (MvPolynomial.map f).comp (Pi.evalRingHom _ l)
theorem map_apply (f : R →+* S) (z : Signal R L X) (l : L) :
    map f z l = MvPolynomial.map f (z l) := rfl
public def comap (f : L' → L) : Signal R L X →ₐ[R] Signal R L' X :=
  AlgHom.pi fun l => Pi.evalAlgHom R _ (f l)
theorem comap_apply (f : L' → L) (z : Signal R L X) (l : L') :
    comap f z l = z (f l) := rfl
@[simp]
theorem rename_id (z : Signal R L X) : rename id z = z := by
  funext l
  simp [rename_apply]
theorem rename_rename (f : X → Y) (g : Y → Z) (z : Signal R L X) :
    rename g (rename f z) = rename (g ∘ f) z :=
  funext fun _ => MvPolynomial.rename_rename _ _ _
theorem map_rename (f : X → Y) (g : R →+* S) (z : Signal R L X) :
    map g (rename f z) = rename f (map g z) :=
  funext fun _ => MvPolynomial.map_rename _ _ _
theorem comap_rename (f : X → Y) (g : L' → L) (z : Signal R L X) :
    comap g (rename f z) = rename f (comap g z) := rfl
@[simp]
theorem rename_C (f : X → Y) (z : L → R) : rename f (C z) = C z :=
  funext fun _ => MvPolynomial.rename_C _ _
@[simp]
theorem rename_var (f : X → Y) (x : X) :
    rename (R := R) (L := L) f (var x) = var (f x) :=
  funext fun _ => MvPolynomial.rename_X _ _
@[simp]
theorem map_C (f : R →+* S) (z : L → R) : map (X := X) f (C z) = C (f ∘ z) :=
  funext fun _ => MvPolynomial.map_C _ _
@[simp]
theorem map_var (f : R →+* S) (x : X) : map (L := L) f (var x) = var x :=
  funext fun _ => MvPolynomial.map_X _ _
@[simp]
theorem comap_C (f : L' → L) (z : L → R) : comap (X := X) f (C z) = C (z ∘ f) := rfl
@[simp]
theorem comap_var (f : L' → L) (x : X) : comap (R := R) f (var x) = var x := rfl
public def lin {ι : Type} [Fintype ι] (a : ι → R) (z : ι → Signal R L X) : Signal R L X :=
  ∑ i, a i • z i
@[simp]
theorem rename_lin {ι : Type} [Fintype ι] (f : X → Y)
    (a : ι → R) (z : ι → Signal R L X) :
    rename f (lin a z) = lin a (fun i => rename f (z i)) := by
  simp [lin]
end Signal
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Weight ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public abbrev BoseWeight (R L X : Type) [CommRing R] := L → MvPowerSeries X R
namespace BoseWeight
variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]
public def rename [Finite X] (f : X → Y) : BoseWeight R L X →ₐ[R] BoseWeight R L Y :=
  AlgHom.pi fun l => (MvPowerSeries.rename f).comp (Pi.evalAlgHom R _ l)
theorem rename_apply [Finite X] (f : X → Y) (z : BoseWeight R L X) (l : L) :
    rename f z l = MvPowerSeries.rename f (z l) := rfl
public def map (f : R →+* S) : BoseWeight R L X →+* BoseWeight S L X :=
  RingHom.pi fun l => (MvPowerSeries.map f).comp (Pi.evalRingHom _ l)
theorem map_apply (f : R →+* S) (z : BoseWeight R L X) (l : L) :
    map f z l = MvPowerSeries.map f (z l) := rfl
public def comap (f : L' → L) : BoseWeight R L X →ₐ[R] BoseWeight R L' X :=
  AlgHom.pi fun l => Pi.evalAlgHom R _ (f l)
theorem comap_apply (f : L' → L) (z : BoseWeight R L X) (l : L') :
    comap f z l = z (f l) := rfl
@[simp]
theorem rename_id [Finite X] (z : BoseWeight R L X) : rename id z = z := by
  funext l
  simp [rename_apply]
theorem rename_rename [Finite X] [Finite Y] (f : X → Y) (g : Y → Z) (z : BoseWeight R L X) :
    rename g (rename f z) = rename (g ∘ f) z :=
  funext fun _ => MvPowerSeries.rename_rename _ _ _
theorem map_rename [Finite X] (f : X → Y) (g : R →+* S) (z : BoseWeight R L X) :
    map g (rename f z) = rename f (map g z) :=
  funext fun _ => (MvPowerSeries.rename_map _ _ _).symm
theorem comap_rename [Finite X] (f : X → Y) (g : L' → L) (z : BoseWeight R L X) :
    comap g (rename f z) = rename f (comap g z) := rfl
public def prod [Finite X] [Finite Y] (w : BoseWeight R L X) (u : BoseWeight R L' Y) :
    BoseWeight R (L × L') (X ⊕ Y) :=
  comap Prod.fst (rename Sum.inl w) * comap Prod.snd (rename Sum.inr u)
@[simp]
theorem prod_one_one [Finite X] [Finite Y] :
    prod (R := R) (L := L) (L' := L') (X := X) (Y := Y) 1 1 = 1 := by
  simp [prod]
end BoseWeight
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Word ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
public abbrev Deg (X I : Type*) := (X →₀ ℕ) × (I →₀ ℕ)
public structure Word (n : ℕ) {D : Type*} [AddCommMonoid D] (d : D) where
  val : Fin n → D
  sum_eq : ∑ i, val i = d
namespace Word
variable {n : ℕ} {D : Type*} [AddCommMonoid D] {d : D}
public instance : CoeFun (Word n d) (fun _ => Fin n → D) := ⟨Word.val⟩
theorem ext {a b : Word n d} (h : ∀ i, a i = b i) : a = b := by
  cases a
  cases b
  congr
  exact funext h
@[simp] theorem sum_eq_simp (a : Word n d) : ∑ i, a.val i = d := a.sum_eq
theorem le [PartialOrder D] [CanonicallyOrderedAdd D] (a : Word n d) (i : Fin n) :
    a i ≤ d :=
  (Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ a j)) (Finset.mem_univ i)).trans_eq a.sum_eq
private theorem finite [PartialOrder D] [CanonicallyOrderedAdd D] [LocallyFiniteOrderBot D] :
    Finite (Word n d) :=
  .of_injective (fun a i => (⟨a i, a.le i⟩ : Set.Iic d)) <|
    fun _ _ h => ext (fun i => congrArg Subtype.val (congrFun h i))
public instance {d : ℕ} : Finite (Word n d) := finite
public instance {X I : Type*} {d : Deg X I} : Finite (Word n d) := by
  classical
  exact finite
public def prodEquiv {D' : Type*} [AddCommMonoid D'] (n : ℕ) (d : D × D') :
    Word n d ≃ (Word n d.1 × Word n d.2) where
  toFun a :=
    (⟨fun i => (a i).1, by rw [← Prod.fst_sum, sum_eq]⟩,
     ⟨fun i => (a i).2, by rw [← Prod.snd_sum, sum_eq]⟩)
  invFun p :=
    ⟨fun i => (p.1 i, p.2 i), Prod.ext
      (by rw [Prod.fst_sum]; exact sum_eq _)
      (by rw [Prod.snd_sum]; exact sum_eq _)⟩
  left_inv _ := rfl
  right_inv _ := rfl
public def axesEquiv {I : Type*} [Finite I] (n : ℕ) (d : I →₀ D) :
    Word n d ≃ ((j : I) → Word n (d j)) where
  toFun a j := ⟨fun i => a i j, by rw [← Finsupp.finsetSum_apply, sum_eq]⟩
  invFun p :=
    ⟨fun i => Finsupp.equivFunOnFinite.symm (fun j => p j i), Finsupp.ext fun j =>
      by simp [Finsupp.finsetSum_apply]⟩
  left_inv a := ext fun i => by simp
  right_inv p := by ext; simp
end Word
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Data ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public structure LocalData (R K : Type) (p : ℕ) [CommRing R] [Field K] where
  c : ℝ
  pos : 0 < c
  φ : R →+* K
  pi : K
  pi_spec : pi ^ (p - 1) = -(p : K)
  s : K
  s_spec : s ^ (p ^ 2) = (p : K)⁻¹ ^ (p - 1)
namespace LocalData
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} (D : LocalData R K p)
public def beta : ℝ := D.c * (((p : ℝ) - 1) / (p : ℝ) ^ 2) * Real.log p
theorem beta_pos [Fact p.Prime] : 0 < D.beta := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact mul_pos (mul_pos D.pos (div_pos (sub_pos.mpr hp) (pow_pos (lt_trans zero_lt_one hp) _)))
    (Real.log_pos hp)
public def coeff (j : ℕ) : K := D.pi ^ j / j.factorial
section
variable [CharZero K]
public def exp (n : ℕ) : PowerSeries K :=
  PowerSeries.rescale (D.pi * D.s ^ n) (PowerSeries.exp K)
theorem coeff_exp (n j : ℕ) :
    PowerSeries.coeff j (D.exp n) = D.coeff j * (D.s ^ n) ^ j := by
  simp only [exp, coeff, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, mul_pow, map_div₀,
    map_one, map_natCast]
  ring
variable [Fact p.Prime]
theorem pi_ne_zero : D.pi ≠ 0 := by
  intro h
  have hp : p.Prime := Fact.out
  have h' := D.pi_spec
  rw [h, zero_pow (Nat.sub_pos_of_lt hp.one_lt).ne'] at h'
  exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) h'.symm
theorem coeff_ne_zero (j : ℕ) : D.coeff j ≠ 0 :=
  div_ne_zero (pow_ne_zero _ D.pi_ne_zero) (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
theorem s_ne_zero : D.s ≠ 0 := by
  intro h
  have hp : p.Prime := Fact.out
  have h' := D.s_spec
  rw [h, zero_pow (pow_ne_zero _ hp.ne_zero)] at h'
  exact pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)) h'.symm
end
end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Coupling ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Function Filter Topology
open scoped Classical
variable {S M : Type} {d : S → S → ℝ} {a b x : S} {t : ℝ}
section
public def Between (d : S → S → ℝ) (a b x : S) (t : ℝ) :=
  d a x = t * d a b ∧ d x b = (1 - t) * d a b
public def Pull (d : S → S → ℝ) (i : M) (a b : S) (c : ℝ) (f g : (M → S) → ℝ) :=
  ∀ z t, t ∈ Set.Icc (0 : ℝ) 1 → Between d a b (z i) t →
    g z ≤ f z ∧ g z ≤ f (update z i b) + (1 - t) * c
public def Splits (d : S → S → ℝ) (F : ((M → S) → ℝ) → Prop) :=
  ∀ ⦃f⦄, F f → ∀ (i : M) (a b : S) (z : M → S) (c : ℝ) ⦃ε : ℝ⦄, 0 < ε →
    ∃ g, F g ∧ f z ≤ g z + ε ∧ (Pull d i a b c f g ∨ Pull d i b a (-c) f g)
end
lemma Between.swap (dsymm : ∀ x y, d x y = d y x) (h : Between d a b x t) :
    Between d b a x (1 - t) := by
  rw [Between, dsymm b x, dsymm x a, dsymm b a, sub_sub_cancel]
  exact ⟨h.2, h.1⟩
variable {F : ((M → S) → ℝ) → Prop} {f g : (M → S) → ℝ} {i : M} {z : M → S}
variable (splitter : Splits d F) (dself : ∀ x, d x x = 0) (dsymm : ∀ x y, d x y = d y x)
include splitter dsymm in
lemma single (hf : F f) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hz : Between d a b (z i) t) :
    f z ≤ (1 - t) * f (update z i a) + t * f (update z i b) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, _, h, hp|hp⟩ :=
    splitter hf i a b z (f (update z i a) - f (update z i b)) hε
  · linarith only [h, (hp z t ht hz).2]
  · have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    linarith only [h, (hp z _ ht' (hz.swap dsymm)).2]
include dself in
lemma Pull.start {c : ℝ} (h : Pull d i a b c f g) (hz : z i = a) :
    g z ≤ f z ∧ g z ≤ f (update z i b) + c := by
  simpa only [sub_zero, one_mul] using
    h z 0 (Set.left_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])
include dself in
lemma Pull.stop {c : ℝ} (h : Pull d i a b c f g) (hz : z i = b) :
    g z ≤ f z :=
  (h z 1 (Set.right_mem_Icc.mpr zero_le_one) (by simp [Between, hz, dself])).1
include splitter dself in
lemma couple (hf : F f) (i : M) (p q z : M → S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, F g ∧ f z ≤ g z + ε ∧
      g p ≤ f p ∧ g q ≤ f q ∧
      g (update q i (p i)) + g (update p i (q i)) ≤
        (f p + f q + f (update q i (p i)) + f (update p i (q i))) / 2 := by
  have e₁ := update_self i (p i) q
  have e₂ := update_self i (q i) p
  obtain ⟨g,hg,h,hp|hp⟩ := splitter hf i (p i) (q i) z
    ((f p - f (update p i (q i)) + f (update q i (p i)) - f q) / 2) hε
  · refine ⟨_, hg, h, (hp.start dself rfl).1, hp.stop dself rfl, ?_⟩
    have h₁ := (hp.start dself e₁).2
    rw [update_idem, update_eq_self] at h₁
    linarith only [h₁, hp.stop dself e₂]
  · refine ⟨_, hg, h, hp.stop dself rfl, (hp.start dself rfl).1, ?_⟩
    have h₂ := (hp.start dself e₂).2
    rw [update_idem, update_eq_self] at h₂
    linarith only [h₂, hp.stop dself e₁]
include splitter dself dsymm
theorem Splits.joint (s : Finset M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {p q z : M → S}
    (hz : ∀ i, Between d (p i) (q i) (z i) t)
    (hstatic : ∀ i ∉ s, p i = z i ∧ q i = z i)
    (hf : F f) :
    f z ≤ (1 - t) * f p + t * f q := by
  induction s using Finset.induction_on generalizing p q z f with
  | empty =>
    have hp : p = z := funext fun i => (hstatic i (by simp)).1
    have hq : q = z := funext fun i => (hstatic i (by simp)).2
    rw [hp, hq]
    exact le_of_eq (by ring)
  | @insert i s _ ih =>
    let u := fun n : ℕ => (1 - t) * t * (1 / 2 : ℝ) ^ n
    let avg := fun (r : ℝ) (f : (M → S) → ℝ) =>
      (1 - t - r) * f p + (t - r) * f q + r * (f (update q i (p i)) + f (update p i (q i)))
    suffices h : ∀ n, f z ≤ avg (u n) f by
      have hu : Tendsto u atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)).const_mul ((1 - t) * t)
      have hc : Continuous (fun r => avg r f) := by unfold avg; fun_prop
      simpa [avg] using ge_of_tendsto (hc.continuousAt.tendsto.comp hu) (Eventually.of_forall h)
    have ht' := sub_nonneg.mpr ht.2
    intro n
    induction n generalizing f with
    | zero =>
      have rest (a : S) :
          f (update z i a) ≤ (1 - t) * f (update p i a) + t * f (update q i a) := by
        refine ih ?_ ?_ hf
        · intro j
          by_cases h : j = i
          · simp [Between, h, dself]
          · simpa only [update_of_ne h] using hz j
        · intro j hj
          by_cases h : j = i
          · simp [h]
          · simpa only [update_of_ne h] using hstatic j (by simp [h, hj])
      have rp := rest (p i)
      have rq := rest (q i)
      rw [update_eq_self] at rp rq
      unfold avg u
      linarith only [single splitter dsymm hf ht (hz i),
        mul_le_mul_of_nonneg_left rp ht', mul_le_mul_of_nonneg_left rq ht.1]
    | succ n hn =>
      have h0 : 0 ≤ u n := mul_nonneg (mul_nonneg ht' ht.1) (by positivity)
      have hu : u n ≤ (1 - t) * t := mul_le_of_le_one_right (mul_nonneg ht' ht.1)
        (pow_le_one₀ (by norm_num) (by norm_num))
      have hl : 0 ≤ 1 - t - u n :=
        sub_nonneg.mpr (hu.trans (mul_le_of_le_one_right ht' ht.2))
      have hr : 0 ≤ t - u n := by linarith only [hu, sq_nonneg t]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨g, hg, h, hp, hq, hc⟩ := couple splitter dself hf i p q z hε
      rw [show u (n+1) = u n * (1 / 2) by simp only [u, pow_succ, mul_assoc]]
      have hi := hn hg
      unfold avg at hi ⊢
      linarith only [h, hi, mul_le_mul_of_nonneg_left hp hl, mul_le_mul_of_nonneg_left hq hr,
        mul_le_mul_of_nonneg_left hc h0]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Exterior ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
section Signs
variable (K : Type*) [CommRing K] {Q : ℕ}
public def sign (i : Fin Q) (S : Finset (Fin Q)) : K :=
  (-1) ^ (S.filter (· < i)).card
@[simp] theorem sign_sq (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i S * sign K i S = 1 := by
  simp [sign, ← mul_pow]
@[simp] theorem sign_erase_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (S.erase i) = sign K i S := by
  simp [sign, Finset.filter_erase]
@[simp] theorem sign_insert_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (insert i S) = sign K i S := by
  simp [sign, Finset.filter_insert]
theorem sign_insert (i j : Fin Q) (S : Finset (Fin Q)) (hi : i ∉ S) :
    sign K j (insert i S) = if i < j then -sign K j S else sign K j S := by
  by_cases h : i < j <;> simp [sign, Finset.filter_insert, h, hi, pow_succ]
theorem sign_cancel {i j : Fin Q} {S : Finset (Fin Q)} (hij : i ≠ j)
    (hi : i ∉ S) (hj : j ∈ S) :
    sign K i S * sign K j (insert i S) + sign K j S * sign K i (S.erase j) = 0 := by
  have he := sign_insert K j i (S.erase j) (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at he
  rw [sign_insert K i j S hi]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring
end Signs
open scoped BigOperators
public abbrev Level (Q b : ℕ) := {S : Finset (Fin Q) // S.card = b}
theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  simp [Level, Fintype.card_finset_len]
variable (K : Type*) [CommRing K] {Q b : ℕ}
public def create (i : Fin Q) : Matrix (Level Q (b + 1)) (Level Q b) K :=
  fun U S => if i ∉ S.val ∧ U.val = insert i S.val then sign K i S.val else 0
public def contract (j : Fin Q) : Matrix (Level Q b) (Level Q (b + 1)) K :=
  fun R S => if j ∈ S.val ∧ R.val = S.val.erase j then sign K j S.val else 0
private theorem contract_create_entry (i j : Fin Q) (R S : Level Q b) :
    (contract (b := b) K j * create (b := b) K i) R S =
      if i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j then
        sign K i S.val * sign K j (insert i S.val) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S.val
  · simp [create, hi]
  let U : Level Q (b + 1) := ⟨insert i S.val, by simp [hi, S.property]⟩
  rw [Finset.sum_eq_single U]
  · dsimp [U, create, contract]
    split_ifs <;> simp_all [mul_comm]
  · intro V _ hV
    have hne : V.val ≠ insert i S.val := fun h => hV (Subtype.ext h)
    simp [create, hne]
  · simp
private theorem create_contract_entry (i j : Fin Q) (R S : Level Q (b + 1)) :
    (create (b := b) K i * contract (b := b) K j) R S =
      if j ∈ S.val ∧ i ∉ S.val.erase j ∧ R.val = insert i (S.val.erase j) then
        sign K j S.val * sign K i (S.val.erase j) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ S.val
  · let U : Level Q b := ⟨S.val.erase j, by rw [Finset.card_erase_of_mem hj, S.property]; rfl⟩
    rw [Finset.sum_eq_single U]
    · dsimp [U, create, contract]
      split_ifs <;> simp_all [mul_comm]
    · intro V _ hV
      have hne : V.val ≠ S.val.erase j := fun h => hV (Subtype.ext h)
      simp [contract, hne]
    · simp
  · simp [contract, hj]
theorem anticommutator (i j : Fin Q) :
    contract K j * create K i + create K i * contract K j =
      (if i = j then 1 else 0 : Matrix (Level Q (b + 1)) (Level Q (b + 1)) K) := by
  ext R S
  rw [Matrix.add_apply]
  erw [contract_create_entry (b := b + 1) K i j R S, create_contract_entry (b := b) K i j R S]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S.val
    · simp [hi, Finset.insert_erase hi, Matrix.one_apply,
        Subtype.ext_iff]
    · simp [hi, Finset.erase_insert hi, Matrix.one_apply,
        Subtype.ext_iff]
  · have hji := Ne.symm hij
    by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val
    all_goals simp [hij, hji, hi, hj, Finset.erase_insert_of_ne hij]
    by_cases he : R.val = insert i (S.val.erase j)
    · simpa [he] using sign_cancel K hij hi hj
    · simp [he]
lemma nonempty_Level (h : b ≤ Q) : Nonempty (Level Q b) :=
  Fintype.card_pos_iff.mp (by rw [card_level]; exact Nat.choose_pos h)
open Real in
lemma exists_level (Q : ℕ) (hq : 0 < Q) {d c : ℝ}
    (h : |c| < d * log Q) :
    ∃ b, b + 2 ≤ Q ∧
      d * (log (Nat.card (Level Q (b + 2))) - log (Nat.card (Level Q (b + 1)))) ≤ c ∧
      d * (log (Nat.card (Level Q b)) - log (Nat.card (Level Q (b + 1)))) ≤ -c := by
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image (Finset.range (Q + 1))
    (fun k => d * log (Q.choose k) - c * k) (by simp)
  rw [Finset.mem_range] at hk
  have h₁ : k ≠ 0 := by
    rintro rfl
    have := hm 1 (by simp [hq])
    simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
      mul_one, log_one, mul_zero, sub_zero] at this
    exact ((abs_lt.mp h).2).not_ge (sub_nonpos.mp this)
  have h₂ : k ≠ Q := by
    intro hkQ
    subst k
    have := hm (Q - 1) (by rw [Finset.mem_range]; omega)
    rw [Nat.choose_symm (by omega : 1 ≤ Q), Nat.choose_one_right, Nat.choose_self,
      Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one, log_one] at this
    linarith only [this, (abs_lt.mp h).1]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁
  have u := hm (b+2) (by rw [Finset.mem_range]; omega)
  have l := hm b (by rw [Finset.mem_range]; omega)
  push_cast at u l
  refine ⟨b, by omega, ?_, ?_⟩
  · simp only [Nat.card_eq_fintype_card, card_level]
    linarith only [u]
  · simp only [Nat.card_eq_fintype_card, card_level]
    linarith only [l]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Width ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace WidthLE
section Semiring
variable {R : Type*} [Semiring R] {x y : R} {h k : ℝ}
lemma mono (hx : WidthLE x h) (h' : h ≤ k) : WidthLE x k :=
  fun σ => (hx σ).trans (Real.exp_le_exp.mpr h')
lemma zero : WidthLE (0 : R) h := by
  intro σ; simpa using (Real.exp_pos h).le
lemma one : WidthLE (1 : R) 0 := by
  intro σ; simp
lemma map {S : Type*} [Semiring S] (hx : WidthLE x h) (f : R →+* S) :
    WidthLE (f x) h :=
  fun σ => hx (σ.comp f)
lemma natCast {n : ℕ} (hn : n ≤ Real.exp h) : WidthLE (n : R) h := by
  intro σ
  rwa [map_natCast, Complex.norm_natCast]
lemma mul (hx : WidthLE x h) (hy : WidthLE y k) : WidthLE (x * y) (h + k) := by
  intro σ
  rw [map_mul, norm_mul, Real.exp_add]
  exact mul_le_mul (hx σ) (hy σ) (norm_nonneg _) (Real.exp_pos _).le
lemma pow (hx : WidthLE x h) (n : ℕ) : WidthLE (x ^ n) (n * h) := by
  intro σ
  rw [map_pow, norm_pow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx σ) _
lemma add_of_le (hx : WidthLE x h) (hy : WidthLE y k) {u : ℝ}
    (hu : Real.exp h + Real.exp k ≤ Real.exp u) : WidthLE (x + y) u := by
  intro σ
  rw [map_add]
  exact (norm_add_le _ _).trans ((add_le_add (hx σ) (hy σ)).trans hu)
lemma add_same (hx : WidthLE x h) (hy : WidthLE y h) :
    WidthLE (x + y) (h + Real.log 2) := by
  apply hx.add_of_le hy
  rw [Real.exp_add, Real.exp_log (by norm_num), mul_two]
lemma add (hx : WidthLE x h) (hy : WidthLE y k) :
    WidthLE (x + y) (max h k + Real.log 2) :=
  (hx.mono (le_max_left h k)).add_same (hy.mono (le_max_right h k))
variable {ι : Type*} {s : Finset ι} {f : ι → R}
lemma sum_of_le {u : ι → ℝ} (hf : ∀ i ∈ s, WidthLE (f i) (u i))
    (hs : ∑ i ∈ s, Real.exp (u i) ≤ Real.exp h) : WidthLE (∑ i ∈ s, f i) h := by
  intro σ
  rw [map_sum]
  exact (norm_sum_le_of_le _ (fun i hi => hf i hi σ)).trans hs
lemma sum_of_card (hf : ∀ i ∈ s, WidthLE (f i) h)
    (hs : s.card ≤ Real.exp k) : WidthLE (∑ i ∈ s, f i) (h + k) := by
  apply sum_of_le hf
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
lemma sum (hf : ∀ i ∈ s, WidthLE (f i) h) :
    WidthLE (∑ i ∈ s, f i) (h + Real.log s.card) := by
  apply sum_of_card hf
  rcases (Nat.cast_nonneg (α := ℝ) s.card).eq_or_lt with he | hp
  · exact he ▸ (Real.exp_pos _).le
  exact (Real.exp_log hp).ge
end Semiring
lemma prod {R : Type*} [CommSemiring R] {ι : Type*} {s : Finset ι} {f : ι → R}
    {h : ι → ℝ} (hf : ∀ i ∈ s, WidthLE (f i) (h i)) :
    WidthLE (∏ i ∈ s, f i) (∑ i ∈ s, h i) := by
  intro σ
  rw [map_prod, norm_prod, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i hi => hf i hi σ)
section Ring
variable {R : Type*} [Ring R] {x y : R} {h k : ℝ}
lemma intCast {n : ℤ} (hn : |(n : ℝ)| ≤ Real.exp h) : WidthLE (n : R) h := by
  intro σ
  rwa [map_intCast, Complex.norm_intCast]
lemma neg (hx : WidthLE x h) : WidthLE (-x) h := by
  intro σ
  rw [map_neg, norm_neg]
  exact hx σ
lemma sub (hx : WidthLE x h) (hy : WidthLE y k) :
    WidthLE (x - y) (max h k + Real.log 2) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
lemma sub_same (hx : WidthLE x h) (hy : WidthLE y h) :
    WidthLE (x - y) (h + Real.log 2) := by
  rw [sub_eq_add_neg]; exact hx.add_same hy.neg
end Ring
end WidthLE
open NumberField
variable {K : Type*} [Field K] [NumberField K] {x : 𝓞 K} {h : ℝ}
lemma exists_embedding_of_ringOfIntegers (σ : 𝓞 K →+* ℂ) :
    ∃ σ' : K →+* ℂ, ∀ x : 𝓞 K, σ' x = σ x := by
  have inj : Function.Injective σ := by
    let := σ.toAlgebra
    exact Algebra.IsAlgebraic.injective_tower_top (R := ℤ) (𝓞 K)
      (FaithfulSMul.algebraMap_injective ℤ ℂ)
  exact ⟨IsFractionRing.lift inj, IsFractionRing.lift_algebraMap inj⟩
omit [NumberField K] in
lemma WidthLE.embedding (hx : WidthLE x h) (σ : K →+* ℂ) :
    ‖σ x‖ ≤ Real.exp h :=
  hx (σ.comp (algebraMap _ _))
omit [NumberField K] in
lemma WidthLE.place (hx : WidthLE x h) (v : InfinitePlace K) :
    v x ≤ Real.exp h := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact hx.embedding _
lemma WidthLE.of_embedding (hx : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp h) : WidthLE x h := by
  intro σ
  obtain ⟨σ', hσ'⟩ := exists_embedding_of_ringOfIntegers σ
  rw [← hσ' x]
  exact hx σ'
lemma WidthLE.of_place (hx : ∀ v : InfinitePlace K, v x ≤ Real.exp h) : WidthLE x h :=
  .of_embedding fun σ => hx (.mk σ)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
open NumberField
variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)
lemma q_pos : 0 < P.q := P.prime_q.pos
lemma q_one_lt : 1 < P.q := P.prime_q.one_lt
lemma c_pos : 0 < P.c :=
  div_pos (Real.log_pos (by exact_mod_cast P.q_one_lt))
    (by exact_mod_cast Module.finrank_pos)
lemma width_rep (j) (x) : WidthLE (P.rep j x) (j * P.c + P.C) :=
  P.width_rep' j x
lemma width_repOne (x) : WidthLE (P.repOne x) (P.c + P.C) := by
  unfold repOne
  exact (P.width_rep 1 _).mono (by simp)
lemma width_β (j) : WidthLE (P.β j) (j * P.c + P.C) :=
  P.width_β' j
lemma width_α : WidthLE P.α (P.c + P.C) :=
  (P.width_β 1).mono (by simp)
lemma β_lower (j : ℕ) (σ : 𝓞 K →+* ℂ) :
    Real.exp (j * P.c - P.C) ≤ ‖σ (P.β j)‖ :=
  P.β_lower' j σ
lemma span_α : Ideal.span {P.α} = P.p.asIdeal := by
  rw [α, P.span_β, pow_one]
lemma β_ne_zero (j) : P.β j ≠ 0 := by
  rw [Ne, ← Ideal.span_singleton_eq_bot, P.span_β]
  exact pow_ne_zero _ P.p.ne_bot
lemma α_ne_zero : P.α ≠ 0 := P.β_ne_zero _
lemma β_dvd_β {i j : ℕ} (h : i ≤ j) : P.β i ∣ P.β j := by
  rw [← Ideal.span_singleton_le_span_singleton, P.span_β, P.span_β]
  exact Ideal.pow_le_pow_right h
lemma α_dvd_β {j : ℕ} (h : 0 < j) : P.α ∣ P.β j := P.β_dvd_β h
lemma β_pow_dvd_β {i j t : ℕ} (h : i * t ≤ j) : P.β i ^ t ∣ P.β j := by
  rw [← Ideal.span_singleton_le_span_singleton, ← Ideal.span_singleton_pow,
    P.span_β, P.span_β, ← pow_mul]
  exact Ideal.pow_le_pow_right h
lemma α_pow_dvd_β {j t : ℕ} (h : t ≤ j) : P.α ^ t ∣ P.β j :=
  P.β_pow_dvd_β (by simpa using h)
open Classical in
public def divPow (i t : ℕ) (x : 𝓞 K) : 𝓞 K :=
  if h : P.β i ^ t ∣ x then Classical.choose h else 0
lemma mul_divPow {i t} {x} (h : P.β i ^ t ∣ x) :
    P.β i ^ t * P.divPow i t x = x := by
  rw [divPow, dif_pos h]
  exact (Classical.choose_spec h).symm
lemma width_divPow (i t) {x} {h} (hx : WidthLE x h) :
    WidthLE (P.divPow i t x) (h - t * (i * P.c - P.C)) := by
  by_cases hd : P.β i ^ t ∣ x
  · intro σ
    rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _), Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le (P.β_lower i σ) _) (norm_nonneg _)).trans ?_
    rw [← norm_pow, ← map_pow, ← norm_mul, ← map_mul, P.mul_divPow hd]
    exact hx σ
  · rw [divPow, dif_neg hd]
    exact WidthLE.zero
public def div (j : ℕ) (x : 𝓞 K) : 𝓞 K :=
  P.divPow j 1 x
lemma mul_div {j} {x} (h : P.β j ∣ x) :
    P.β j * P.div j x = x := by
  simpa [div] using P.mul_divPow (i := j) (t := 1) (x := x) (by simpa)
lemma div_mul {j} {x} (h : P.β j ∣ x) :
    P.div j x * P.β j = x := by rw [mul_comm, P.mul_div h]
lemma width_div (j) {x} {h} (hx : WidthLE x h) :
    WidthLE (P.div j x) (h - j * P.c + P.C) := by
  exact (P.width_divPow j 1 hx).mono (by push_cast; exact le_of_eq (by ring))
public def quotPow (j i t : ℕ) : 𝓞 K :=
  P.divPow i t (P.β j)
lemma mul_quotPow {i j t} (h : i * t ≤ j) :
    P.β i ^ t * P.quotPow j i t = P.β j :=
  P.mul_divPow (P.β_pow_dvd_β h)
lemma quotPow_mul {i j t} (h : i * t ≤ j) :
    P.quotPow j i t * P.β i ^ t = P.β j := by rw [mul_comm, P.mul_quotPow h]
lemma width_quotPow (j i t) :
    WidthLE (P.quotPow j i t) (j * P.c - t * (i * P.c) + (t + 1) * P.C) :=
  (P.width_divPow i t (P.width_β j)).mono (le_of_eq (by ring))
public def quot (j i : ℕ) : 𝓞 K :=
  P.div i (P.β j)
lemma mul_quot {i j} (h : i ≤ j) :
    P.β i * P.quot j i = P.β j :=
  P.mul_div (P.β_dvd_β h)
lemma quot_mul {i j} (h : i ≤ j) :
    P.quot j i * P.β i = P.β j := by rw [mul_comm, P.mul_quot h]
lemma width_quot (j i) : WidthLE (P.quot j i) (j * P.c - i * P.c + 2 * P.C) :=
  (P.width_div i (P.width_β j)).mono (le_of_eq (by ring))
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Parameters ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
variable {q : ℕ} {P : ScaleParams}
public def budget (s : Scale q P) : ℝ := (s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 60
public def height (s : Scale q P) (d : ℕ) (C : ℝ) : ℝ :=
  s.m * (log q / d) + C * √(log s.m)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Local ===
section
noncomputable section
open NumberField IsLocalRing WithZero
namespace OAI.NumberTheory.Transcendence.Arith.FinPlace
variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
public abbrev whole : ValuationSubring K := (v.valuation K).valuationSubring
lemma abv_whole_le_one (x : v.whole) : v.abv (x : K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr x.property
public def toWhole : 𝓞 K →+* v.whole :=
  (algebraMap (𝓞 K) K).codRestrict _ fun x => v.valuation_le_one x
@[simp] lemma coe_toWhole (x : 𝓞 K) : (v.toWhole x : K) = x := rfl
lemma residue_toWhole_eq_zero (x : 𝓞 K) :
    residue _ (v.toWhole x) = 0 ↔ x ∈ v.asIdeal := by
  rw [residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  exact v.valuation_lt_one_iff_mem (K := K) x
lemma resPrime_dvd_whole (he : v.e = 1) (x : v.whole) (hx : residue _ x = 0) :
    (v.resPrime.val : v.whole) ∣ x := by
  rw [residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, ← exp_zero] at hx
  apply (Valuation.valuationSubring.integers _).dvd_of_le
  rw [map_natCast, valuation_resPrime, he, Nat.cast_one]
  change v.valuation K (x : K) ≤ _
  generalize v.valuation K (x : K) = z at hx ⊢
  by_cases hz : z = 0
  · simp [hz]
  rw [← exp_log hz, exp_lt_exp] at hx
  rw [← exp_log hz, exp_le_exp]
  omega
end OAI.NumberTheory.Transcendence.Arith.FinPlace
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Product ===
section
section
noncomputable section
open NumberField
open scoped Classical BigOperators
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place
omit [NumberField K] in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj
lemma finprod_split {M : Type*} [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w : InfinitePlace K, f (inf w)) * ∏ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f, ← he, finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]
lemma finsum_split {M : Type*} [AddCommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteSupport f) :
    ∑ᶠ v, f v = (∑ w : InfinitePlace K, f (inf w)) + ∑ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ ⟨u, h⟩
    cases h
  rw [← finsum_mem_univ f, ← he, finsum_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finsum_mem_range inf_injective, finsum_mem_range fin_injective,
    finsum_eq_sum_of_fintype]
lemma finprod_abv_pow_deg {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, v.abv x ^ v.deg = 1 := by
  have h : Function.HasFiniteMulSupport (fun v : Place K => v.abv x ^ v.deg) := by
    refine (hasFiniteMulSupport hx).subset ?_
    exact fun v hv (e : v.abv x = 1) => hv (by change v.abv x ^ _ = _; rw [e, one_pow])
  have hf : (∏ᶠ v : FinPlace K, v.mathlib x) = ∏ᶠ v : FinitePlace K, v x :=
    finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x)
  rw [finprod_split h]
  simp_rw [abv_fin, deg_fin, FinPlace.abv_pow_deg]
  rw [hf]
  exact prod_abs_eq_one hx
lemma product_formula (x : K) :
    ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one, Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight, Real.log_pow]
          ring
    _ = 0 := by rw [h, zero_mul]
end Place
open Function
section
variable {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
variable (p : α → β) {f : α → M}
lemma finsum_fiber (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))
lemma hasFiniteSupport_fiber (hf : HasFiniteSupport f) :
    HasFiniteSupport fun b => ∑ᶠ a, if p a = b then f a else 0 := by
  refine (hf.image p).subset ?_
  intro b h
  by_contra! hb
  apply h
  refine finsum_eq_zero_of_forall_eq_zero ?_
  intro a
  split
  · exact not_not.mp fun h0 => hb ⟨a,h0,by assumption⟩
  · rfl
lemma hasSum_finsum [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ a, f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))
lemma hasSum_fiber [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum (fun b => ∑ᶠ a, if p a = b then f a else 0) (∑ᶠ a, f a) := by
  rw [← finsum_fiber p hf]
  exact hasSum_finsum (hasFiniteSupport_fiber p hf)
end
namespace Emb
noncomputable local instance _linst_56f5_primes_fact_1 : ∀ (p : Nat.Primes), Fact (Nat.Prime ↑p) := @_root_.OAI.NumberTheory.Transcendence.Arith.primes_fact
public def place : Emb K → Place K
  | ⟨none, σ⟩ => .inf (.mk σ)
  | ⟨some _, σ⟩ => (PPlace.ofEmb σ).place
lemma place_none (σ : K →+* ℂ) : place ⟨none, σ⟩ = .inf (.mk σ) := rfl
lemma place_some (p : Nat.Primes) (σ : K →+* PadicAlgCl p.val) :
    place ⟨some p, σ⟩ = (PPlace.ofEmb σ).place := rfl
@[simp] lemma base_place (σ : Emb K) : σ.place.base = σ.base := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact congrArg some (Subtype.ext (PPlace.ofEmb σ).property)
@[simp] lemma place_abv (σ : Emb K) : σ.place.abv = σ.abv := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact AbsoluteValue.ext (PPlace.abv_ofHom p.val σ)
lemma place_comap (f : K →+* L) (σ : Emb L) :
    (σ.comap f).place = σ.place.comap f :=
  Place.ext (by simp)
lemma card_place_fiber (v : Place K) :
    Nat.card {σ : K →+* closureAt v.base // place ⟨v.base,σ⟩ = v} = v.deg := by
  cases v with
  | inf w =>
    have h : Nat.card {σ : K →+* ℂ // InfinitePlace.mk σ = w} = w.mult := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u : PPlace K w.resPrime.val := ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff
lemma place_surjective : Surjective (place (K := K)) := by
  intro v
  have h := card_place_fiber v
  have : 0 < _ := h.symm ▸ v.deg_pos
  obtain ⟨σ⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨_, σ.property⟩
lemma expect_place (b : Option Nat.Primes) (f : Place K → ℝ) :
    (𝔼 σ : K →+* closureAt b, f (place ⟨b,σ⟩)) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (fun σ => place ⟨b,σ⟩), finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h := card_place_fiber v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, nsmul_eq_mul,
      Place.weight]
    · ring
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
  · rename_i h
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans
      (base_place _))).elim
variable {E : Type*} [Field E]
lemma light_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ : Emb E => f (σ.comap i).place := by
  have h : HasFiniteSupport fun v => |f v| :=
    hf.subset fun v hv h0 => hv (by simp [h0])
  refine ⟨_, (hasSum_fiber Place.base h).summable, fun σ => ?_⟩
  refine le_trans ?_ (single_le_finsum (σ.comap i).place ?_ ?_)
  · simp
  · exact hf.subset fun v hv h0 => hv (by simp [h0])
  · intro v
    split <;> simp
lemma light_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ => f σ.place :=
  light_comp_place (RingHom.id K) f hf
variable [CharZero E] [Algebra.IsAlgebraic ℚ E]
lemma contribution_comp_place (i : K →+* E) (f : Place K → ℝ) (b) :
    contribution b (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 :=
  (localMean_comp i (fun σ => f (place ⟨b,σ⟩))).trans (expect_place b f)
lemma mean_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean E (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, v.weight * f v := by
  apply mean_eq_of_hasSum
  simp_rw [contribution_comp_place]
  exact hasSum_fiber Place.base (hf.mul_right Place.weight)
lemma mean_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean K (fun σ => f σ.place) = ∑ᶠ v, v.weight * f v :=
  mean_comp_place (RingHom.id K) f hf
end Emb
namespace Place
lemma hasFiniteSupport_comap (i : K →+* L) {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun w : Place L => f (w.comap i)) :=
  hf.preimage' fun v _ => finite_comap i v
lemma weighted_comap (i : K →+* L) {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ w : Place L, w.weight * f (w.comap i)) = ∑ᶠ v, v.weight * f v := by
  rw [← Emb.mean_comp_place i f hf]
  simp_rw [Emb.place_comap]
  exact (Emb.mean_place _ (hasFiniteSupport_comap i hf)).symm
lemma sum_weight_comap [DecidableEq (Place K)] (i : K →+* L) (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have hf : HasFiniteSupport (fun u => if u = v then (1 : ℝ) else 0) :=
    (Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu (if_neg (show u ≠ v from h))
  have hh := weighted_comap i hf
  rw [finsum_eq_single (fun v' : Place K => _) v (by intros; simp_all)] at hh
  simpa [mul_ite] using hh
lemma comap_surjective (i : K →+* L) : Surjective (comap i) := by
  intro v
  by_contra! hv
  exact v.weight_pos.ne' (by simpa [hv] using (sum_weight_comap i v).symm)
lemma sum_weight_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _ : Place K => 1)).symm
lemma base_surjective : Surjective (base (K := K)) := by
  intro b
  by_contra! h
  simpa [h] using sum_weight_base K b
lemma hasFiniteSupport_base {M : Type*} [Zero M] {f : Option Nat.Primes → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun v : Place K => f v.base) :=
  hf.preimage' fun b _ => finite_base K b
lemma weighted_base (K : Type*) [Field K] [NumberField K]
    {f : Option Nat.Primes → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ v : Place K, v.weight * f v.base) = ∑ᶠ b, f b := by
  rw [← finsum_fiber (f := fun v : Place K => v.weight * f v.base) base
    ((hasFiniteSupport_base (K := K) hf).mul_right weight)]
  refine finsum_congr fun b => ?_
  calc _ = (∑ᶠ v : Place K, if v.base = b then v.weight else 0) * f b := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          change (if _ then v.weight * _ else _) = _
          split <;> simp_all
       _ = _ := by rw [sum_weight_base, one_mul]
lemma weight_le_one (v : Place K) : v.weight ≤ 1 := by
  rw [← sum_weight_base K v.base]
  refine le_trans ?_ (single_le_finsum v ?_ ?_)
  · simp
  · exact (finite_base K v.base).subset fun u hu => of_not_not fun h => hu (if_neg h)
  · intro u
    split
    · exact u.weight_pos.le
    · exact le_rfl
lemma inv_finrank_le_weight (v : Place K) : (Module.finrank ℚ K : ℝ)⁻¹ ≤ v.weight := by
  rw [weight, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast v.deg_pos) (by positivity)
lemma deg_le_finrank (v : Place K) : v.deg ≤ Module.finrank ℚ K := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one hd).mp v.weight_le_one
@[simp] lemma rat_deg (v : Place ℚ) : v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le_finrank) v.deg_pos
@[simp] lemma rat_weight (v : Place ℚ) : v.weight = 1 := by simp [weight]
lemma sum_weight_inf (K : Type*) [Field K] [NumberField K] :
    (∑ v : InfinitePlace K, (inf v).weight) = 1 := by
  have hf : HasFiniteSupport (fun w : Place K => if w.base = none then w.weight else 0) :=
    (finite_base K none).subset fun w hw => of_not_not fun h => hw (if_neg h)
  rw [← sum_weight_base K none, finsum_split hf]
  simp
end Place
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobAPI ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K]
lemma mem_pPlaces_iff {v : FinPlace K} {p : Nat.Primes} :
    v ∈ pPlaces K p.val ↔ v.resPrime = p :=
  mem_pPlaces.trans Subtype.ext_iff.symm
lemma finsum_pPlaces (p : Nat.Primes) (F : Place K → ℝ)
    (hF : ∀ v, F v ≠ 0 → v.base = some p) :
    ∑ᶠ v, F v = ∑ v ∈ pPlaces K p.val, F (.fin v) := by
  rw [finsum_eq_sum_of_support_subset F (s := (pPlaces K p.val).image Place.fin),
    Finset.sum_image]
  · exact fun _ _ _ _ => Place.fin.inj
  · rintro (v|v) hv
    · cases hF _ hv
    · exact Finset.mem_image.mpr
        ⟨v, mem_pPlaces_iff.mpr (Option.some.inj (hF _ hv)), rfl⟩
variable (K) in
lemma sum_weight_pPlaces (p : Nat.Primes) :
    ∑ v ∈ pPlaces K p.val, v.place.weight = 1 := by
  rw [← Place.sum_weight_base K (some p), finsum_pPlaces p]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [if_pos (by simp [mem_pPlaces_iff.mp hv])]
  · intro v h
    exact of_not_not fun h' => h (if_neg h')
lemma weight_fiber (i : k →+* K) {p : Nat.Primes}
    (u : FinPlace k) (hu : u ∈ pPlaces k p.val) :
    ∑ v ∈ (pPlaces K p.val).filter (fun v => v.comap i = u), v.place.weight =
      u.place.weight := by
  rw [← Place.sum_weight_comap i u.place, finsum_pPlaces p, Finset.sum_filter]
  · simp [Place.comap_fin]
  · intro v h
    split at h
    · rename_i he
      rw [← Place.base_comap i, he]
      simp [mem_pPlaces_iff.mp hu]
    · contradiction
lemma weight_push (i : k →+* K) (p : Nat.Primes) (F : FinPlace k → ℂ) :
    ∑ v ∈ pPlaces K p.val, (v.place.weight : ℂ) * F (v.comap i) =
    ∑ u ∈ pPlaces k p.val, (u.place.weight : ℂ) * F u := by
  have hm : ∀ v ∈ pPlaces K p.val, v.comap i ∈ pPlaces k p.val := by simp
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [← weight_fiber i u hu, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
lemma IsFrob.pow_smul_sub_mem {v : FinPlace K} {h : Gal(K/ℚ)}
    (hf : IsFrob v h⁻¹) (x : 𝓞 K) :
    (h • x) ^ v.resPrime.val - x ∈ v.asIdeal := by
  simpa using neg_mem (hf.2 (h • x))
lemma mass_nonneg (g : Gal(K/ℚ)) (p : Nat.Primes) : 0 ≤ mass g p :=
  Finset.sum_nonneg fun v _ => v.place.weight_pos.le
lemma mass_le_one (g : Gal(K/ℚ)) (p : Nat.Primes) : mass g p ≤ 1 := by
  rw [← sum_weight_pPlaces K p]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    fun v _ _ => v.place.weight_pos.le
lemma dLog_pos (p : Nat.Primes) : 0 < dLog p := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  exact mul_pos (div_pos (sub_pos.mpr hp) (by positivity)) (Real.log_pos hp)
lemma primeWeight_nonneg (g : Gal(K/ℚ)) (p : Nat.Primes) : 0 ≤ primeWeight g p :=
  mul_nonneg (mass_nonneg ..) (dLog_pos p).le
lemma primeWeight_le (g : Gal(K/ℚ)) (p : Nat.Primes) :
    primeWeight g p ≤ Real.log p.val / p.val := by
  refine (mul_le_of_le_one_left (dLog_pos p).le (mass_le_one g p)).trans ?_
  unfold dLog
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  field_simp
  nlinarith [Real.log_pos hp]
open Polynomial in
lemma pow_fixed_iff (v : FinPlace K) :
    (∀ x : 𝓞 K, x - x ^ v.resPrime.val ∈ v.asIdeal) ↔ v.f = 1 := by
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hc : Fintype.card (𝓞 K ⧸ v.asIdeal) = v.resPrime.val ^ v.f := by
    rw [← Nat.card_eq_fintype_card]
    exact v.absNorm_eq
  simp only [← Ideal.Quotient.eq, map_pow]
  constructor
  · intro h
    by_contra hf
    have hp := v.resPrime.property.one_lt
    have heq : (X : Polynomial (𝓞 K ⧸ v.asIdeal)) = X ^ v.resPrime.val := by
      refine eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id ?_ ?_
      · intro x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        simpa using h x
      · rw [hc, natDegree_X, natDegree_X_pow, max_eq_right hp.le]
        simpa using Nat.pow_lt_pow_right hp
          (lt_of_le_of_ne v.f_pos (Ne.symm hf) : 1 < v.f)
    exact hp.ne (by simpa using congrArg natDegree heq)
  · intro h x
    rw [h, pow_one] at hc
    rw [← hc, FiniteField.pow_card]
lemma isFrob_one_iff (v : FinPlace K) :
    IsFrob v 1 ↔ v.deg = 1 := by
  simp [IsFrob, pow_fixed_iff, FinPlace.deg]
lemma Splits.exists_map {p : Nat.Primes} (h : Splits K p) :
    Nonempty (𝓞 K →+* ZMod p.val) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨v, hv⟩ := pPlaces_nonempty K p.val
  have he := mem_pPlaces_iff.mp hv
  have hf : v.f = 1 := (mul_eq_one.mp (h v he)).2
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hc : Fintype.card (𝓞 K ⧸ v.asIdeal) = p.val := by
    rw [← Nat.card_eq_fintype_card]
    change Ideal.absNorm v.asIdeal = _
    rw [v.absNorm_eq, hf, pow_one, he]
  exact ⟨(ZMod.ringEquivOfPrime _ p.property hc).symm.toRingHom.comp (Ideal.Quotient.mk _)⟩
variable [IsGalois ℚ K]
lemma deg_eq_of_resPrime {v w : FinPlace K}
    (h : v.resPrime = w.resPrime) :
    v.deg = w.deg := by
  have h' : v.asIdeal.under ℤ = w.asIdeal.under ℤ := by
    rw [v.under_int, w.under_int, h]
  unfold FinPlace.deg FinPlace.e FinPlace.f
  have e := fun v : FinPlace K =>
    Ideal.ramificationIdxIn_eq_ramificationIdx (v.asIdeal.under ℤ) v.asIdeal Gal(K/ℚ)
  have f := fun v : FinPlace K =>
    Ideal.inertiaDegIn_eq_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal Gal(K/ℚ)
  rw [← e v, ← f v, h', e w, f w]
lemma splits_iff_deg {p : Nat.Primes} {v : FinPlace K} (hv : v.resPrime = p) :
    Splits K p ↔ v.deg = 1 :=
  ⟨fun h => h v hv, fun h _ hw => (deg_eq_of_resPrime (hw.trans hv.symm)).trans h⟩
variable (K)
lemma mass_one (p : Nat.Primes) :
    mass (1 : Gal(K/ℚ)) p = if Splits K p then 1 else 0 := by
  rw [mass, frobPlaces, Finset.sum_filter]
  rw [← sum_weight_pPlaces K p, Finset.ite_sum_zero]
  exact Finset.sum_congr rfl fun v hv => by
    simp only [isFrob_one_iff, splits_iff_deg (mem_pPlaces_iff.mp hv)]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.GaussianAbsolute ===
section
section
namespace OAI.NumberTheory.Transcendence
open MeasureTheory ProbabilityTheory Real Set
section
theorem normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring
end
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Cut ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open OAI.NumberTheory.Transcendence.Tensor Real
variable {A Y R K : Type} [Field K] [Fintype A]
section
public def HasCut (v : AbsoluteValue K ℝ) (T : A × Y → K)
    (U : (A × Y) × (R × R) → K) (d c : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (f g : A → R → B → K),
    (∀ i s k, v (f i s k) ≤ 1) ∧ (∀ j t k, v (g j t k) ≤ 1) ∧
    d * (log (Nat.card B) - log (Nat.card R)) ≤ c ∧
    ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)
public def flipWire {X : Type} (U : X × (R × R) → K) : X × (R × R) → K :=
  fun z => U (z.1,z.2.swap)
end
variable (v : AbsoluteValue K ℝ)
lemma v_create {Q b : ℕ} (i : Fin Q) (u : Level Q (b+1)) (s : Level Q b) :
    v (create K i u s) ≤ 1 := by
  unfold create
  split <;> simp [sign]
lemma v_contract {Q b : ℕ} (j : Fin Q) (u : Level Q b) (s : Level Q (b+1)) :
    v (contract K j u s) ≤ 1 := by
  unfold contract
  split <;> simp [sign]
theorem cut [Nonempty A] (T : A × Y → K) {d c : ℝ}
    (h : |c| < d * log (Nat.card A)) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R)
      (U V : (A × Y) × (R × R) → K),
      U + flipWire V = tmul T (wire R K) ∧
      HasCut v T U d c ∧ HasCut v T V d (-c) := by
  classical
  rw [Nat.card_eq_fintype_card] at h
  let Q := Fintype.card A
  let e := Fintype.equivFin A
  obtain ⟨b, hb, h₁, h₂⟩ := exists_level Q Fintype.card_pos h
  let R := Level Q (b+1)
  let U : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (contract (b:=b+1) K (e j) * create (b:=b+1) K (e i)) t s
  let V : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (create (b:=b) K (e i) * contract (b:=b) K (e j)) s t
  refine ⟨R, inferInstance, nonempty_Level (by omega), U, V, ?_, ?_, ?_⟩
  · funext ⟨⟨i,y⟩,s,t⟩
    dsimp [flipWire, U, V]
    simp only [← Finset.sum_add_distrib, ← mul_add]
    rw [Finset.sum_eq_single i]
    · rw [← Matrix.add_apply]; erw [anticommutator]
      simp [Matrix.one_apply, wire, eq_comm]
    · intro j _ hj
      rw [← Matrix.add_apply]; erw [anticommutator]
      simp [Ne.symm hj]
    · simp
  · refine ⟨Level Q (b+2), inferInstance, nonempty_Level hb,
      (fun i s k => create K (e i) k s), (fun j t k => contract K (e j) t k),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₁, ?_⟩
    intro i y s t
    refine Finset.sum_congr rfl fun j _ => congrArg (T (j,y) * ·) ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · exact ⟨Level Q b, inferInstance, nonempty_Level (by omega),
      (fun i s k => create K (e i) s k), (fun j t k => contract K (e j) k t),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₂, fun _ _ _ _ => rfl⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}
@[simp]
theorem rel_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (s : S) (x y : X) :
    (t.sup V).rel s x y ↔ ∀ j ∈ t, (V j).rel s x y := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t _ ih => simp [ih]
@[simp]
theorem join_le_iff [Finite I] {V : I → View S X} {W : View S X} :
    join V ≤ W ↔ ∀ i, V i ≤ W :=
  ⟨fun h i _ _ _ k => h k i, fun h _ _ _ k i => h i k⟩
theorem le_join [Finite I] (V : I → View S X) (i : I) : V i ≤ join V :=
  fun _ _ _ h => h i
theorem join_le [Finite I] {V : I → View S X} {W : View S X}
    (h : ∀ i, V i ≤ W) : join V ≤ W :=
  join_le_iff.mpr h
theorem join_mono [Finite I] {V W : I → View S X} (h : ∀ i, V i ≤ W i) :
    join V ≤ join W :=
  join_le fun i => (h i).trans (le_join _ i)
theorem join_eq_sup {J : Type*} [Fintype J] (V : J → View S X) :
    join V = Finset.univ.sup V := by
  apply ext; intro _ _ _; simp
@[simp]
theorem join_const [Finite I] [Nonempty I] (V : View S X) :
    join (fun _ : I => V) = V := by
  apply ext; intro _ _ _; simp
theorem join_surjective {J : Sort*} [Finite I] [Finite J] (V : I → View S X)
    (r : J → I) (hr : Function.Surjective r) :
    join (fun j => V (r j)) = join V := by
  apply ext; intro _ _ _
  simp only [rel_join, hr.forall]
theorem join_join_comm {J : Sort*} [Finite I] [Finite J] (V : I → J → View S X) :
    (join fun i => join (V i)) = join fun j => join fun i => V i j :=
  ext fun _ _ _ => forall_comm
theorem join_sup [Finite I] (V W : I → View S X) :
    (join fun i => V i ⊔ W i) = join V ⊔ join W :=
  ext fun _ _ _ => forall_and
variable {V W : View S X} {s : S} {f : X → A} {g : X → B}
@[simp]
theorem copy_le_iff :
    copy s f ≤ V ↔ V.Has s f :=
  ⟨fun h _ _ k => h k rfl, fun h _ _ _ k e => h (e ▸ k)⟩
@[simp]
theorem copies_le_iff {t : Finset S} :
    copies t f ≤ V ↔ ∀ s ∈ t, V.Has s f :=
  ⟨fun h _ hs _ _ k => h k hs, fun h _ _ _ k e => h _ e k⟩
@[simp]
theorem has_copy (s : S) (f : X → A) : (copy s f).Has s f :=
  copy_le_iff.mp le_rfl
theorem has_copies {t : Finset S} (hs : s ∈ t) (f : X → A) : (copies t f).Has s f :=
  copies_le_iff.mp le_rfl _ hs
@[simp]
theorem has_atom (s : S) (f : X → A) : (atom s X).Has s f :=
  fun _ _ h => congrArg f (h rfl)
@[simp]
theorem has_const (V : View S X) (s : S) (a : A) : V.Has s (fun _ => a) :=
  fun _ _ _ => rfl
theorem Has.copy_le (h : V.Has s f) : copy s f ≤ V :=
  copy_le_iff.mpr h
theorem Has.mono (h : V.Has s f) (he : V ≤ W) : W.Has s f :=
  fun _ _ k => h (he k)
theorem Has.sup_left (h : V.Has s f) : (V ⊔ W).Has s f :=
  h.mono le_sup_left
theorem Has.sup_right (h : W.Has s f) : (V ⊔ W).Has s f :=
  h.mono le_sup_right
theorem Has.comp (h : V.Has s f) (a : A → B) : V.Has s (fun x => a (f x)) :=
  fun _ _ k => congrArg a (h k)
theorem Has.pair (hf : V.Has s f) (hg : V.Has s g) : V.Has s (fun x => (f x, g x)) :=
  fun _ _ h => Prod.ext (hf h) (hg h)
theorem has_pi {I : Type*} {D : I → Type*} {f : X → ∀ i, D i}
    (h : ∀ i, V.Has s (fun x => f x i)) : V.Has s f :=
  fun _ _ k => funext fun i => h i k
theorem Has.comap (h : V.Has s f) (r : Y → X) : (V.comap r).Has s (fun y => f (r y)) :=
  fun _ _ k => h k
theorem Has.map (h : V.Has s f) (r : S → S') : (V.map r).Has (r s) f :=
  fun _ _ k => h (k s rfl)
theorem copies_mono {t u : Finset S} (htu : t ⊆ u) (f : X → A) :
    copies t f ≤ copies u f :=
  fun _ _ _ k hs => k (htu hs)
theorem copies_eq_sup (t : Finset S) (f : X → A) :
    copies t f = t.sup (copy · f) := by
  apply ext; intro s _ _
  simp only [rel_copies, rel_finset_sup, rel_copy]
  exact ⟨fun h _ hs e => h (e ▸ hs), fun h hs => h s hs rfl⟩
@[simp]
theorem copies_empty (f : X → A) : copies (∅ : Finset S) f = ⊥ := by
  apply ext; intro _ _ _; simp
@[simp]
theorem copies_singleton (s : S) (f : X → A) : copies {s} f = copy s f := by
  apply ext; intro _ _ _; simp
theorem copies_union [DecidableEq S] (t u : Finset S) (f : X → A) :
    copies (t ∪ u) f = copies t f ⊔ copies u f := by
  simp [copies_eq_sup, Finset.sup_union]
theorem copy_injective (s : S) (f : X → A) (hf : Function.Injective f) :
    copy s f = atom s X := by
  apply ext; intro _ _ _; simp [hf.eq_iff]
@[simp]
theorem copy_const (s : S) (a : A) : copy s (fun _ : X => a) = ⊥ := by
  apply ext; intro _ _ _; simp
theorem comap_mono (h : V ≤ W) (r : Y → X) : V.comap r ≤ W.comap r :=
  fun _ _ _ k => h k
@[simp]
theorem comap_id (V : View S X) : V.comap id = V := rfl
theorem comap_comap (V : View S X) (r : Y → X) (q : Z → Y) :
    (V.comap r).comap q = V.comap (r ∘ q) := rfl
@[simp]
theorem comap_bot (r : Y → X) : (⊥ : View S X).comap r = ⊥ := rfl
theorem comap_sup (V W : View S X) (r : Y → X) :
    (V ⊔ W).comap r = V.comap r ⊔ W.comap r := rfl
theorem comap_join [Finite I] (V : I → View S X) (r : Y → X) :
    (join V).comap r = join fun i => (V i).comap r := rfl
theorem comap_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (r : Y → X) :
    (t.sup V).comap r = t.sup fun j => (V j).comap r := by
  apply ext; intro _ _ _; simp
theorem comap_copy (s : S) (f : X → A) (r : Y → X) :
    (copy s f).comap r = copy s (f ∘ r) := rfl
theorem comap_copies (t : Finset S) (f : X → A) (r : Y → X) :
    (copies t f).comap r = copies t (f ∘ r) := rfl
theorem comap_atom (s : S) (r : Y → X) : (atom s X).comap r = copy s r := rfl
theorem comap_map (V : View S X) (p : S → S') (r : Y → X) :
    (V.map p).comap r = (V.comap r).map p := rfl
theorem map_mono (h : V ≤ W) (p : S → S') : V.map p ≤ W.map p :=
  fun _ _ _ k s e => h (k s e)
@[simp]
theorem map_id (V : View S X) : V.map id = V := by
  apply ext; intro _ _ _; simp
theorem map_map (V : View S X) (p : S → S') (q : S' → S'') :
    (V.map p).map q = V.map (q ∘ p) := by
  apply ext; intro t x y
  exact ⟨fun h s e => h (p s) e s rfl,
         fun h _ e s e' => h s ((congrArg q e').trans e)⟩
@[simp]
theorem map_bot (p : S → S') : (⊥ : View S X).map p = ⊥ := by
  apply ext; intro _ _ _; simp
theorem map_sup (V W : View S X) (p : S → S') :
    (V ⊔ W).map p = V.map p ⊔ W.map p := by
  apply ext; intro _ _ _; simp [forall_and]
theorem map_join [Finite I] (V : I → View S X) (p : S → S') :
    (join V).map p = join fun i => (V i).map p :=
  ext fun _ _ _ => ⟨fun h i s e => h s e i, fun h s e i => h i s e⟩
theorem map_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (p : S → S') :
    (t.sup V).map p = t.sup fun j => (V j).map p := by
  apply ext; intro _ _ _
  simp only [rel_map, rel_finset_sup]
  exact ⟨fun h _ hj s e => h s e _ hj, fun h s e _ hj => h _ hj s e⟩
theorem map_copy (s : S) (f : X → A) (p : S → S') :
    (copy s f).map p = copy (p s) f :=
  ext fun _ _ _ =>
    ⟨fun h e => h s e.symm rfl,
     fun h _ e es => h (e.symm.trans (congrArg p es))⟩
theorem map_copies [DecidableEq S'] (t : Finset S) (f : X → A) (p : S → S') :
    (copies t f).map p = copies (t.image p) f := by
  simp [copies_eq_sup, map_finset_sup, map_copy, Function.comp_def]
theorem map_atom (s : S) (X : Type) (p : S → S') :
    (atom s X).map p = atom (p s) X :=
  map_copy s _ p
theorem prod_mono (h : V ≤ W) {V' W' : View S Y} (h' : V' ≤ W') :
    V.prod V' ≤ W.prod W' :=
  sup_le_sup (comap_mono h _) (comap_mono h' _)
theorem map_prod (V : View S X) (W : View S Y) (p : S → S') :
    (V.prod W).map p = (V.map p).prod (W.map p) :=
  map_sup _ _ _
theorem comap_prod (V : View S X) (W : View S Y) (r : Z → X × Y) :
    (V.prod W).comap r = V.comap (Prod.fst ∘ r) ⊔ W.comap (Prod.snd ∘ r) := rfl
section
variable {J : Type} [Finite J] {D : J → Type}
theorem pi_mono {V W : ∀ j, View S (D j)} (h : ∀ j, V j ≤ W j) :
    pi V ≤ pi W :=
  join_mono fun j => comap_mono (h j) _
theorem map_pi (V : ∀ j, View S (D j)) (p : S → S') :
    (pi V).map p = pi fun j => (V j).map p :=
  map_join _ _
theorem comap_pi (V : ∀ j, View S (D j)) (r : X → ∀ j, D j) :
    (pi V).comap r = join fun j => (V j).comap (fun x => r x j) := rfl
end
theorem pow_mono (h : V ≤ W) (n : ℕ) : V.pow n ≤ W.pow n :=
  pi_mono fun _ => h
theorem map_pow (V : View S X) (n : ℕ) (p : S → S') :
    (V.pow n).map p = (V.map p).pow n :=
  map_pi _ _
theorem comap_pow (V : View S X) (n : ℕ) (r : Y → Fin n → X) :
    (V.pow n).comap r = join fun i => V.comap (fun y => r y i) := rfl
section
variable [Zero S]
theorem le_center (V : View S X) : V ≤ V.center := le_sup_left
theorem atom_le_center (V : View S X) : atom 0 X ≤ V.center := le_sup_right
@[simp]
theorem has_center_zero (V : View S X) (f : X → A) : V.center.Has 0 f :=
  (has_atom 0 f).mono V.atom_le_center
theorem Has.center (h : V.Has s f) : V.center.Has s f :=
  h.mono V.le_center
theorem center_mono (h : V ≤ W) : V.center ≤ W.center :=
  sup_le_sup_right h _
@[simp]
theorem center_bot : (⊥ : View S X).center = atom 0 X :=
  bot_sup_eq _
@[simp]
theorem center_center (V : View S X) : V.center.center = V.center :=
  sup_eq_left.mpr V.atom_le_center
theorem center_sup (V W : View S X) :
    (V ⊔ W).center = V.center ⊔ W.center := by
  simp only [center]
  rw [sup_sup_sup_comm V (atom 0 X) W, sup_idem]
theorem center_sup_left (V W : View S X) :
    (V ⊔ W).center = V.center ⊔ W :=
  sup_right_comm ..
theorem center_sup_right (V W : View S X) :
    (V ⊔ W).center = V ⊔ W.center :=
  sup_assoc ..
theorem comap_center_le (V : View S X) (r : Y → X) :
    V.center.comap r ≤ (V.comap r).center :=
  sup_le_sup le_rfl (has_atom 0 r).copy_le
theorem comap_center (V : View S X) (r : Y → X) (hr : Function.Injective r) :
    V.center.comap r = (V.comap r).center := by
  rw [center, comap_sup, comap_atom, copy_injective _ _ hr]; rfl
@[simp]
theorem center_comap_center (V : View S X) (r : Y → X) :
    (V.center.comap r).center = (V.comap r).center :=
  le_antisymm (sup_le (comap_center_le _ _) (atom_le_center _))
    (center_mono (comap_mono V.le_center r))
theorem map_center [Zero S'] (V : View S X) (p : S → S') (hp : p 0 = 0) :
    V.center.map p = (V.map p).center := by
  simp [center, map_sup, map_atom, hp]
theorem center_prod (V : View S X) (W : View S Y) :
    (V.prod W).center = V.center.prod W.center :=
  ext fun _ _ _ =>
    ⟨fun ⟨⟨l, r⟩, h⟩ =>
      ⟨⟨l, fun e => congrArg Prod.fst (h e)⟩, ⟨r, fun e => congrArg Prod.snd (h e)⟩⟩,
     fun ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ => ⟨⟨l, r⟩, fun e => Prod.ext (hl e) (hr e)⟩⟩
theorem center_pi {J : Type} [Finite J] {D : J → Type}
    (V : ∀ j, View S (D j)) :
    (pi V).center = pi fun j => (V j).center :=
  ext fun _ _ _ =>
    ⟨fun h j => ⟨h.1 j, fun e => congrFun (h.2 e) j⟩,
     fun h => ⟨fun j => (h j).1, fun e => funext fun j => (h j).2 e⟩⟩
theorem center_pow (V : View S X) (n : ℕ) :
    (V.pow n).center = V.center.pow n :=
  center_pi _
end
theorem Separates.mono (h : V.Separates) (he : V ≤ W) : W.Separates :=
  fun _ _ k => h fun s => he (k s)
@[simp]
theorem separates_atom (s : S) (X : Type) : (atom s X).Separates :=
  fun _ _ h => h s rfl
@[simp]
theorem separates_center [Zero S] (V : View S X) : V.center.Separates :=
  (separates_atom _ _).mono V.atom_le_center
@[simp]
theorem separates_map_iff (V : View S X) (p : S → S') :
    (V.map p).Separates ↔ V.Separates :=
  ⟨fun h _ _ k => h fun _ s _ => k s, fun h _ _ k => h fun s => k (p s) s rfl⟩
theorem Separates.map (h : V.Separates) (p : S → S') : (V.map p).Separates :=
  (separates_map_iff ..).mpr h
theorem Separates.comap (h : V.Separates) (r : Y → X) (hr : Function.Injective r) :
    (V.comap r).Separates :=
  fun _ _ k => hr (h k)
theorem Separates.prod (h : V.Separates) {W : View S Y} (h' : W.Separates) :
    (V.prod W).Separates :=
  fun _ _ k => Prod.ext (h fun s => (k s).1) (h' fun s => (k s).2)
theorem separates_pi {J : Type} [Finite J] {D : J → Type}
    {V : ∀ j, View S (D j)} (h : ∀ j, (V j).Separates) :
    (pi V).Separates :=
  fun _ _ k => funext fun j => h j fun s => k s j
theorem Separates.pow (h : V.Separates) (n : ℕ) : (V.pow n).Separates :=
  separates_pi fun _ => h
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S S' X Y : Type} {A : Type*}
@[simp]
theorem supp_bot : (⊥ : View S X).supp = ∅ := by
  simp [supp]
theorem supp_mono {V W : View S X} (h : V ≤ W) : V.supp ⊆ W.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨x, y, fun k => hn (h k)⟩
theorem supp_copy (s : S) (f : X → A) :
    (copy s f).supp ⊆ {s} := by
  rintro t ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1
theorem supp_copies (t : Finset S) (f : X → A) :
    (copies t f).supp ⊆ t := by
  rintro s ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1
theorem supp_atom (s : S) (X : Type) :
    (atom s X).supp ⊆ {s} :=
  supp_copy s _
@[simp]
theorem supp_sup (V W : View S X) : (V ⊔ W).supp = V.supp ∪ W.supp := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (supp_mono le_sup_left) (supp_mono le_sup_right))
  rintro s ⟨x, y, hn⟩
  rcases not_and_or.mp hn with hn | hn
  · exact Or.inl ⟨x, y, hn⟩
  · exact Or.inr ⟨x, y, hn⟩
@[simp]
theorem supp_join {I : Sort*} [Finite I] (V : I → View S X) :
    (join V).supp = ⋃ i, (V i).supp := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i => supp_mono (le_join V i))
  rintro s ⟨x, y, hn⟩
  obtain ⟨i, hn⟩ := not_forall.mp hn
  exact Set.mem_iUnion.mpr ⟨i, x, y, hn⟩
theorem supp_center [Zero S] (V : View S X) :
    V.center.supp ⊆ V.supp ∪ {0} := by
  rw [center, supp_sup]
  exact Set.union_subset_union (Set.Subset.refl _) (supp_atom ..)
theorem supp_comap (V : View S X) (r : Y → X) :
    (V.comap r).supp ⊆ V.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨r x, r y, hn⟩
@[simp]
theorem supp_map (V : View S X) (p : S → S') :
    (V.map p).supp = p '' V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, hn⟩
    obtain ⟨s, hn⟩ := not_forall.mp hn
    obtain ⟨e, hn⟩ := Classical.not_imp.mp hn
    exact ⟨s, ⟨x, y, hn⟩, e⟩
  · rintro ⟨s, ⟨x, y, hn⟩, rfl⟩
    exact ⟨x, y, fun h => hn (h s rfl)⟩
theorem supp_prod (V : View S X) (W : View S Y) :
    (V.prod W).supp ⊆ V.supp ∪ W.supp := by
  rw [prod, supp_sup]
  exact Set.union_subset_union (supp_comap ..) (supp_comap ..)
theorem supp_pi {J : Type} [Finite J] {D : J → Type} (V : ∀ j, View S (D j)) :
    (pi V).supp ⊆ ⋃ j, (V j).supp := by
  rw [pi, supp_join]
  exact Set.iUnion_mono fun _ => supp_comap ..
theorem supp_pow (V : View S X) (n : ℕ) :
    (V.pow n).supp ⊆ V.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.refl _)
theorem map_congr (V : View S X) {p q : S → S'} (h : Set.EqOn p q V.supp) :
    V.map p = V.map q := by
  apply ext; intro t x y
  constructor <;> intro k s e
  · by_cases hs : s ∈ V.supp
    · exact k s ((h hs).trans e)
    · exact V.rel_of_notMem hs _ _
  · by_cases hs : s ∈ V.supp
    · exact k s ((h hs).symm.trans e)
    · exact V.rel_of_notMem hs _ _
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S S' X Y : Type} [Finite X] [Finite Y]
@[simp]
theorem separates_view (L : Layout S X) : L.view.Separates := fun _ _ => L.separate
@[simp]
theorem supp_view (L : Layout S X) : L.view.supp = L.supp := rfl
theorem view_atom (s : S) (X : Type) [Finite X] :
    (atom s X).view = View.atom s X := rfl
theorem view_subsingle (S X : Type) [Subsingleton X] :
    (subsingle S X).view = ⊥ := rfl
theorem view_prod (L : Layout S X) (M : Layout S Y) :
    (L.prod M).view = L.view.prod M.view := rfl
theorem view_pi {I : Type} [Finite I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) :
    (pi L).view = View.pi (fun i => (L i).view) := rfl
theorem view_pow (L : Layout S X) (n : ℕ) :
    (L.pow n).view = L.view.pow n := rfl
theorem view_comap (L : Layout S X) (e : Y ≃ X) :
    (L.comap e).view = L.view.comap e := rfl
theorem view_map (L : Layout S X) (p : S → S') :
    (L.map p).view = L.view.map p := rfl
theorem has_view_iff (L : Layout S X) (s : S) {A : Type} (f : X → A) :
    L.view.Has s f ↔ L.At s f := Iff.rfl
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Push ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {X Y Z X' Y' K : Type}
section
variable [AddCommMonoid K]
theorem push_apply_filter [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x with f x = y, T x := by
  rw [push, finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype _ (by simp) T).symm
theorem push_apply [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x, if f x = y then T x else 0 := by
  rw [push_apply_filter, Finset.sum_filter]
@[simp]
theorem push_zero (f : X → Y) : push f (0 : X → K) = 0 := by
  funext y
  simp [push]
theorem push_add [Finite X] (f : X → Y) (T U : X → K) :
    push f (T + U) = push f T + push f U := by
  classical
  let := Fintype.ofFinite X
  funext y
  simp only [Pi.add_apply, push_apply_filter, Finset.sum_add_distrib]
theorem push_sum {I : Type*} [Finite X] (f : X → Y) (s : Finset I) (T : I → X → K) :
    push f (∑ i ∈ s, T i) = ∑ i ∈ s, push f (T i) :=
  map_sum (⟨⟨_, push_zero f⟩, push_add f⟩ : _ →+ _) T s
theorem push_hom {K' : Type} [AddCommMonoid K'] [Finite X]
    {F : Type*} [FunLike F K K'] [AddMonoidHomClass F K K'] (h : F)
    (f : X → Y) (T : X → K) :
    push f (h ∘ T) = h ∘ push f T := by
  classical
  let := Fintype.ofFinite X
  funext y
  simp only [push_apply_filter, Function.comp_apply, map_sum]
theorem push_injective (f : X → Y) (hf : Function.Injective f) (T : X → K) (x : X) :
    push f T (f x) = T x :=
  finsum_eq_single (fun z : {z // f z = f x} => T z) ⟨x, rfl⟩ fun z h => (h (Subtype.ext (hf z.2))).elim
theorem push_apply_ne_zero {f : X → Y} {T : X → K} {y : Y} (h : push f T y ≠ 0) :
    ∃ x, f x = y ∧ T x ≠ 0 := by
  by_contra! h'
  apply h
  simp [push, fun x : {x // f x = y} => h' x x.2]
theorem push_of_notMem (f : X → Y) (T : X → K) {y : Y} (h : y ∉ Set.range f) :
    push f T y = 0 := by
  by_contra hn
  obtain ⟨x, hx, _⟩ := push_apply_ne_zero hn
  exact h ⟨x, hx⟩
@[simp]
theorem push_id (T : X → K) : push id T = T :=
  funext (push_injective id Function.injective_id T)
theorem push_equiv (e : X ≃ Y) (T : X → K) :
    push e T = T ∘ e.symm := by
  funext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [push_injective e e.injective]
theorem push_push [Finite X] [Finite Y] (g : Y → Z) (f : X → Y) (T : X → K) :
    push g (push f T) = push (g ∘ f) T := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  funext z
  rw [push_apply_filter]
  simp_rw [push_apply]
  rw [Finset.sum_comm]
  simp
theorem push_fst [Finite X] [Fintype Y] (T : X × Y → K) (x : X) :
    push Prod.fst T x = ∑ y, T (x, y) := by
  classical
  let := Fintype.ofFinite X
  rw [push_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp
theorem push_snd [Fintype X] [Finite Y] (T : X × Y → K) (y : Y) :
    push Prod.snd T y = ∑ x, T (x, y) := by
  classical
  let := Fintype.ofFinite Y
  rw [push_apply, Fintype.sum_prod_type]
  simp
theorem push_prod_left [Finite X] [Finite Y] (f : X → X') (T : X × Y → K)
    (p : X' × Y) :
    push (Prod.map f id) T p = push f (fun x => T (x, p.2)) p.1 := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨a, b⟩ := p
  simp [push_apply, Fintype.sum_prod_type, ite_and]
end
section
variable [CommSemiring K]
theorem push_smul [Finite X] (f : X → Y) (c : K) (T : X → K) :
    push f (c • T) = c • push f T :=
  push_hom (AddMonoidHom.mulLeft c) f T
theorem sum_push_mul [Fintype X] [Fintype Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, push f T y * g y = ∑ x, T x * g (f x) := by
  classical
  simp_rw [push_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp
theorem push_tmul [Finite X] [Finite Y] (f : X → X') (g : Y → Y')
    (T : X → K) (U : Y → K) :
    push (Prod.map f g) (tmul T U) = tmul (push f T) (push g U) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  ext ⟨x, y⟩
  rw [push_apply, tmul_apply, push_apply, push_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y' _
  by_cases hx : f x' = x <;> by_cases hy : g y' = y <;> simp [hx, hy]
theorem push_tpi {I : Type} [Fintype I] {A B : I → Type} [∀ i, Finite (A i)]
    (f : ∀ i, A i → B i) (T : ∀ i, A i → K) :
    push (fun x i => f i (x i)) (tpi T) = tpi (fun i => push (f i) (T i)) := by
  classical
  let (i : I) := Fintype.ofFinite (A i)
  funext y
  simp only [push_apply, tpi_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ i, f i (x i) = y i
  · simp [h]
  · rw [if_neg (fun e => h (congrFun e))]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
end
variable {S : Type}
theorem Separates.injective {V : View S X} (h : V.Separates) : Function.Injective V.encode :=
  fun x y he => h fun s => (V.rel_layout_encode s x y).mp (congrFun he s)
@[simp]
theorem comap_encode [Finite X] (V : View S X) :
    V.layout.view.comap V.encode = V := by
  apply View.ext; intro _ _ _; simp
@[simp]
theorem supp_layout (V : View S X) : V.layout.supp = V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, h⟩
    change x s ≠ y s at h
    generalize x s = a at h
    generalize y s = b at h
    revert h
    exact Quotient.inductionOn₂ a b fun x y h => ⟨x, y, fun k => h (Quotient.sound k)⟩
  · rintro ⟨x, y, h⟩
    exact ⟨V.encode x, V.encode y, fun k => h ((V.rel_layout_encode ..).mp k)⟩
section
variable [AddCommMonoid K]
@[simp]
theorem expand_zero (V : View S X) : V.expand (0 : X → K) = 0 :=
  push_zero _
theorem Separates.expand_encode {V : View S X} (h : V.Separates) (T : X → K) (x : X) :
    V.expand T (V.encode x) = T x :=
  push_injective _ h.injective T x
theorem Separates.expand_eq_zero {V : View S X} (h : V.Separates) (T : X → K) :
    V.expand T = 0 ↔ T = 0 := by
  constructor
  · intro he
    funext x
    rw [← h.expand_encode T x, he]
    rfl
  · rintro rfl
    exact V.expand_zero
theorem expand_of_notMem (V : View S X) (T : X → K) {y : V.Space}
    (h : y ∉ Set.range V.encode) : V.expand T y = 0 :=
  push_of_notMem _ _ h
theorem expand_apply_ne_zero (V : View S X) {T : X → K} {y : V.Space}
    (h : V.expand T y ≠ 0) : ∃ x, V.encode x = y ∧ T x ≠ 0 :=
  push_apply_ne_zero h
variable [Finite X]
theorem expand_add (V : View S X) (T U : X → K) :
    V.expand (T + U) = V.expand T + V.expand U :=
  push_add ..
theorem expand_sum (V : View S X) {I : Type*} (s : Finset I) (T : I → X → K) :
    V.expand (∑ i ∈ s, T i) = ∑ i ∈ s, V.expand (T i) :=
  push_sum ..
theorem expand_hom (V : View S X) {K' : Type} [AddCommMonoid K']
    {F : Type*} [FunLike F K K'] [AddMonoidHomClass F K K'] (h : F) (T : X → K) :
    V.expand (h ∘ T) = h ∘ V.expand T :=
  push_hom ..
end
theorem expand_smul [CommSemiring K] [Finite X] (V : View S X) (c : K) (T : X → K) :
    V.expand (c • T) = c • V.expand T :=
  push_smul ..
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}
section Monoid
variable [CommMonoid K]
theorem Pure.congr (h : L.Pure T) (e : ∀ x, T x = T' x) : L.Pure T' :=
  funext e ▸ h
theorem pure_const (L : Layout S X) (c : K) : L.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ _ _ _ => rfl, by simp⟩
theorem At.pure {s : S} (h : L.At s T) : L.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h x y e
  · rfl
theorem Pure.mul (h : L.Pure T) (k : L.Pure T') : L.Pure (fun x => T x * T' x) := by
  classical
  obtain ⟨s,c,f,hf,he⟩ := h
  obtain ⟨t,d,g,hg,he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i x y e, hg i x y e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp
theorem pure_prod {J : Type*} {s : Finset J} {T : J → X → K}
    (h : ∀ i ∈ s, L.Pure (T i)) : L.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem Pure.pull {f : Y → X} (h : L.Pure T) (hf : M.Local L f) :
    M.Pure (fun y => T (f y)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s,c, fun i y => g i (f y), fun i => (hg i).pull hf, fun y => e (f y)⟩
theorem Pure.tmul (h : L.Pure T) (k : M.Pure U) :
    (L.prod M).Pure (tmul T U) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
theorem pure_tpi {A : I → Type} [Fintype I] {D : ∀ i, Layout S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (D i).Pure (T i)) : (pi D).Pure (tpi T) :=
  pure_prod (fun i _ => (h i).pull (local_eval D i))
theorem Pure.map (h : L.Pure T) (f : S → S') : (L.map f).Pure T := by
  obtain ⟨s,c,g,hg,e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map f).pure)
theorem Pure.hom [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : L.Pure T) (f : F) :
    L.Pure (fun x => f (T x)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).then_apply f,
    fun x => by simp only [e, map_mul, _root_.map_prod]⟩
theorem Pure.factor (h : L.Pure T) (s : Finset S) (hs : L.supp ⊆ s) :
    ∃ (c : K) (f : S → X → K),
      (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x := by
  classical
  obtain ⟨t,c,f,hf,e⟩ := h
  rcases isEmpty_or_nonempty X with hem | ⟨⟨a⟩⟩
  · exact ⟨c, f, hf, fun x => isEmptyElim x⟩
  let v := t \ (s ∩ t)
  refine ⟨c * ∏ i ∈ v, f i a, fun i x => if i ∈ t then f i x else 1, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    have hv : ∏ i ∈ v, f i a = ∏ i ∈ v, f i x := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hi, his⟩ := Finset.mem_sdiff.mp hi
      apply hf i
      exact L.rel_of_notMem (fun hj => his (Finset.mem_inter.mpr ⟨hs hj, hi⟩)) a x
    dsimp only
    rw [e, hv, Finset.prod_ite_mem, mul_assoc,
        Finset.prod_sdiff Finset.inter_subset_right]
theorem Pure.factor_nonempty (h : L.Pure T) (s : Finset S) (hne : s.Nonempty)
    (hs : L.supp ⊆ s) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i ∈ s, f i x := by
  classical
  obtain ⟨c,f,hf,e⟩ := h.factor s hs
  obtain ⟨a,ha⟩ := hne
  refine ⟨fun i x => (if i = a then c else 1) * f i x, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    simp only [e, Finset.prod_mul_distrib]
    simp [ha]
theorem Pure.factor_all [Fintype S] [Nonempty S] (h : L.Pure T) :
    ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i, f i x :=
  h.factor_nonempty _ Finset.univ_nonempty (by simp)
end Monoid
theorem pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g : X → Y} (hf : L.Local M f) (hg : L.Local M g) :
    L.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := M.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if M.coord i (f x) = M.coord i (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [(M.coord_eq_iff i ..).mpr (hf i e), (M.coord_eq_iff i ..).mpr (hg i e)]
  · intro x
    have he : (∀ i ∈ s, M.coord i (f x) = M.coord i (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply M.separate
        intro i
        by_cases hi : i ∈ M.supp
        · exact (M.coord_eq_iff i ..).mp (h i (by simpa [s]))
        · exact M.rel_of_notMem hi _ _
      · intro h i _
        rw [h]
    simp only [one_mul, Finset.prod_boole, he]
variable [CommSemiring K]
theorem sum_factor [Fintype X] [Nonempty X] (s : Finset S) (hs : L.supp ⊆ s)
    (f : S → X → K) (hf : ∀ i, L.At i (f i)) :
    ∑ x, ∏ i ∈ s, f i x = ∏ i ∈ s, ∑ᶠ y : L.Leg i, f i y.out := by
  classical
  let (i : S) := Fintype.ofFinite (L.Leg i)
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl), Fintype.prod_sum]
  apply Fintype.sum_equiv (L.legEquivOn s hs)
  intro x
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  apply Finset.prod_congr rfl
  intro i _
  exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)
theorem Pure.contract [Fintype Y] {T : X × Y → K} (h : (L.prod M).Pure T) :
    L.Pure (fun x => ∑ y, T (x,y)) := by
  classical
  rcases isEmpty_or_nonempty Y with hem | hn
  · simpa using L.pure_const (0 : K)
  obtain ⟨s,c,f,hf,e⟩ := h
  let s' := s ∪ M.finite_supp.toFinset
  let g (x : X) (i : S) (y : Y) := if i ∈ s then f i (x,y) else (1 : K)
  refine ⟨s', c, fun i x => ∑ᶠ z : M.Leg i, g x i z.out, ?_, ?_⟩
  · intro i x x' he
    apply finsum_congr
    intro z
    simp only [g, hf i (x,z.out) (x',z.out) ⟨he, M.refl ..⟩]
  · intro x
    have hs' : M.supp ⊆ s' := by
      intro i hi
      exact Finset.mem_union_right _ (by simpa)
    have hg : ∀ i, M.At i (g x i) := by
      intro i y y' he
      simp only [g, hf i (x,y) (x,y') ⟨L.refl .., he⟩]
    dsimp only
    rw [← M.sum_factor s' hs' (g x) hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [g, e, Finset.prod_ite_mem]
    simp [s']
theorem res_kernel [Fintype X] (T : X → K) {f : X × Y → K} (hf : (L.prod M).Pure f) :
    L.Res T M (fun y => ∑ x, T x * f (x,y)) :=
  (L.res_iff M ..).mpr ⟨f, hf, fun _ => rfl⟩
theorem Res.trans [Finite X] [Finite Y] (h : L.Res T M U) (k : M.Res U N V) :
    L.Res T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [res_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2,h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
theorem res_pull_contract [Finite X] [Fintype Z] (T : X → K)
    {f : Y × Z → X} {g : Y × Z → K}
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) :
    L.Res T M (fun y => ∑ z, T (f (y,z)) * g (y,z)) := by
  classical
  let := Fintype.ofFinite X
  rw [res_iff]
  let a (p : (X × Y) × Z) := p.1.1
  let b (p : (X × Y) × Z) := (p.1.2, p.2)
  have ha : ((L.prod M).prod N).Local L a := fun _ _ _ h => h.1.1
  have hb : ((L.prod M).prod N).Local (M.prod N) b := fun _ _ _ h => ⟨h.1.2,h.2⟩
  refine ⟨_, ((hg.pull hb).mul (pure_eq ha (hf.comp hb))).contract, ?_⟩
  intro y
  simp only [a, b, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x z => T x * _)]
  simp
theorem res_pull_mul [Finite X] (T : X → K) {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) :
    L.Res T M (fun y => T (f y) * g y) := by
  have h := M.local_fst (subsingle S Unit)
  simpa using res_pull_contract T (hf.comp h) (hg.pull h)
theorem res_pull [Finite X] (T : X → K) {f : Y → X} (hf : M.Local L f) :
    L.Res T M (fun y => T (f y)) := by
  simpa using res_pull_mul T hf (M.pure_const (1 : K))
theorem res_refl [Finite X] (L : Layout S X) (T : X → K) :
    L.Res T L T := res_pull T L.local_id
theorem res_contract [Finite X] [Fintype Y] (L : Layout S X) (M : Layout S Y)
    (T : X × Y → K) :
    (L.prod M).Res T L (fun x => ∑ y, T (x,y)) := by
  simpa using res_pull_contract T (L.prod M).local_id ((L.prod M).pure_const (1 : K))
theorem res_mul [Finite X] (T : X → K) (h : L.Pure T') :
    L.Res T L (fun x => T x * T' x) :=
  res_pull_mul T L.local_id h
theorem Res.map (h : L.Res T M U) (f : S → S') :
    (L.map f).Res T (M.map f) U := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g, by rw [← map_prod]; exact hg.map f, e⟩
theorem Res.hom [Finite X] [CommSemiring K'] {F : Type*}
    [FunLike F K K'] [RingHomClass F K K'] (h : L.Res T M U) (f : F) :
    L.Res (fun x => f (T x)) M (fun y => f (U y)) := by
  let := Fintype.ofFinite X
  rw [res_iff] at h ⊢
  obtain ⟨g,hg,e⟩ := h
  exact ⟨_, hg.hom f, fun y => by simp only [e, map_sum, map_mul]⟩
theorem Res.tmul [Finite X] [Finite X']
    {L' : Layout S X'} {M' : Layout S Y'} {T' : X' → K} {U' : Y' → K}
    (h : L.Res T M U) (h' : L'.Res T' M' U') :
    (L.prod L').Res (tmul T T') (M.prod M') (tmul U U') := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  rw [res_iff] at h h' ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := h'
  let D := (L.prod L').prod (M.prod M')
  let a (p : (X × X') × (Y × Y')) := (p.1.1, p.2.1)
  let b (p : (X × X') × (Y × Y')) := (p.1.2, p.2.2)
  have ha : D.Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have hb : D.Local (L'.prod M') b := fun _ _ _ h => ⟨h.1.2,h.2.2⟩
  refine ⟨_, (hf.pull ha).mul (hg.pull hb), ?_⟩
  intro y
  rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, tmul_apply, a, b]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
theorem res_tpi [Fintype I] {X Y : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {M : ∀ i, Layout S (Y i)}
    {T : ∀ i, X i → K} {U : ∀ i, Y i → K}
    (h : ∀ i, (L i).Res (T i) (M i) (U i)) :
    (pi L).Res (tpi T) (pi M) (tpi U) := by
  classical
  let (i : I) := Fintype.ofFinite (X i)
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (∀ j, X j) × (∀ j, Y j)) := (p.1 i, p.2 i)
  have ha (i : I) : ((pi L).prod (pi M)).Local ((L i).prod (M i)) (a i) :=
    fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro y
  simp only [tpi_apply, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a]
theorem Res.tpow [Finite X] (h : L.Res T M U) (n : ℕ) :
    (L.pow n).Res (tpow T n) (M.pow n) (tpow U n) :=
  res_tpi (fun _ => h)
theorem Pure.res [Finite X] (h : L.Pure T) (k : L.Res T M U) : M.Pure U := by
  let := Fintype.ofFinite X
  rw [res_iff] at k
  obtain ⟨f,hf,e⟩ := k
  rw [funext e]
  have hs : (M.prod L).Local (L.prod M) Prod.swap := fun _ _ _ h => ⟨h.2,h.1⟩
  exact ((h.pull (M.local_snd L)).mul (hf.pull hs)).contract
theorem sum_shared_mul [Nonempty I] [Fintype X] [Fintype (I → X)]
    (g : (I → X) → K) :
    ∑ x, Tensor.shared I X K x * g x = ∑ a, g (fun _ => a) := by
  classical
  let i := Classical.arbitrary I
  let f (a : X) (_ : I) := a
  have h (x : I → X) :
      Tensor.shared I X K x * g x = ∑ a, if x = f a then g x else 0 := by
    rw [Finset.sum_eq_single (x i)]
    · have hx : (∀ i j, x i = x j) ↔ x = f (x i) :=
        ⟨fun e => funext (fun _ => e _ _),
          fun e i j => (congrFun e i).trans (congrFun e j).symm⟩
      simp [Tensor.shared, hx]
    · intro b _ hb
      exact if_neg (fun e => hb (congrFun e i).symm)
    · simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [f]
theorem res_sum_shared [Finite X] [Fintype I] {U : I → Y → K} (s : Finset S)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s) (h : ∀ i, L.Res T M (U i)) :
    (L.prod (shared (fun a : s => (a:S)) I)).Res (tmul T (Tensor.shared s I K)) M
      (fun y => ∑ i, U i y) := by
  classical
  let := Fintype.ofFinite X
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  have hs : (L.prod M).supp ⊆ s :=
    (L.supp_prod M).trans (Set.union_subset hL hM)
  rcases s.eq_empty_or_nonempty with rfl | hne
  ·
    have hc (i : I) : ∃ c : K, ∀ p, f i p = c := by
      obtain ⟨c,g,_,e⟩ := (hf i).1.factor ∅ hs
      exact ⟨c, by simpa using e⟩
    obtain ⟨c,hc⟩ := Classical.axiomOfChoice hc
    refine ⟨_, pure_const _ (∑ i, c i), ?_⟩
    intro y
    simp [Fintype.sum_prod_type, fun i => (hf i).2, hc, Tensor.shared, Finset.mul_sum]
    rw [Finset.sum_comm]
  · have : Nonempty (↥s) := hne.to_subtype
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice fun i => (hf i).1.factor_nonempty s hne hs
    let k (a : s) (p : (X × (s → I)) × Y) := g (p.1.2 a) a (p.1.1,p.2)
    refine ⟨fun p => ∏ a, k a p, pure_prod (fun a _ => At.pure (s := a.val) ?_), ?_⟩
    · intro p q e
      dsimp only [k]
      rw [e.1.2 a rfl]
      exact (hg _).1 _ _ _ ⟨e.1.1,e.2⟩
    · intro y
      simp only [Fintype.sum_prod_type, tmul_apply, fun i => (hf i).2,
        mul_assoc, ← Finset.mul_sum, sum_shared_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hg i).2, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Momentum ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set Filter Topology
open scoped RealInnerProductSpace
public instance : T2Space Momentum := inferInstanceAs (T2Space ↥(closure (range evalMomentum)))
public instance : CompactSpace Momentum := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
@[simp] lemma of_zero : of 0 = 0 := rfl
@[simp] lemma of_coord (x u : Plane) : (of x).coord u = ↑⟪u, x⟫ := rfl
@[simp] lemma of_s (x : Plane) : (of x).s = (x 0 : EReal) := by
  simp [s, EuclideanSpace.inner_single_left]
@[simp] lemma of_r (x : Plane) : (of x).r = (x 1 : EReal) := by
  simp [r, EuclideanSpace.inner_single_left]
@[simp] lemma zero_coord (u : Plane) : (0 : Momentum).coord u = 0 := by
  rw [← of_zero, of_coord, inner_zero_right, EReal.coe_zero]
@[simp] lemma zero_s : (0 : Momentum).s = 0 := zero_coord _
@[simp] lemma zero_r : (0 : Momentum).r = 0 := zero_coord _
lemma ext {P Q : Momentum} (h : ∀ u, P.coord u = Q.coord u) : P = Q :=
  Subtype.ext (funext h)
lemma continuous_coord (u : Plane) : Continuous (fun P : Momentum => P.coord u) :=
  (continuous_apply u).comp continuous_subtype_val
lemma continuous_s : Continuous s := continuous_coord _
lemma continuous_r : Continuous r := continuous_coord _
lemma continuous_of : Continuous of :=
  (continuous_pi (fun _ => continuous_coe_real_ereal.comp
    (continuous_const.inner continuous_id))).subtype_mk _
lemma denseRange_of : DenseRange of := fun P => by
  apply closure_subtype.mpr
  change P.coord ∈ closure (coord '' range of)
  rw [← range_comp]
  exact P.2
lemma of_injective : Function.Injective of := by
  intro x y h
  have h0 := congrArg s h
  have h1 := congrArg r h
  simp only [of_s, of_r, EReal.coe_eq_coe_iff] at h0 h1
  ext i
  fin_cases i <;> assumption
@[simp] lemma coord_zero (P : Momentum) : P.coord 0 = 0 := by
  refine denseRange_of.induction_on P (isClosed_eq (continuous_coord _) continuous_const) ?_
  simp
lemma coord_neg (P : Momentum) (u : Plane) : P.coord (-u) = - P.coord u := by
  refine denseRange_of.induction_on P
    (isClosed_eq (continuous_coord _) (continuous_coord _).neg) ?_
  simp
lemma coord_smul (P : Momentum) (a : ℝ) (u : Plane) :
    P.coord (a • u) = a * P.coord u := by
  have c : Continuous fun Q : Momentum => (a : EReal) * Q.coord u :=
    continuous_iff_continuousAt.mpr fun _ =>
      EReal.Tendsto.const_mul ((continuous_coord u).tendsto _) (by simp) (by simp)
  refine denseRange_of.induction_on P (isClosed_eq (continuous_coord _) c) ?_
  simp [real_inner_smul_left]
lemma exists_separating_cut {P Q : Momentum} (h : P ≠ Q) :
    ∃ (u : Plane) (b : ℝ), 0 ≤ b ∧
      ((P.coord u < b ∧ (b : EReal) < Q.coord u) ∨
       (Q.coord u < b ∧ (b : EReal) < P.coord u)) := by
  obtain ⟨u, hu⟩ : ∃ u, P.coord u < Q.coord u := by
    by_contra! hf
    refine h (ext fun u => le_antisymm ?_ (hf u))
    simpa only [coord_neg, EReal.neg_le_neg_iff] using hf (-u)
  obtain ⟨b, hp, hq⟩ := EReal.exists_between_coe_real hu
  rcases le_total 0 b with hb | hb
  · exact ⟨u, b, hb, Or.inl ⟨hp, hq⟩⟩
  · refine ⟨-u, -b, neg_nonneg.mpr hb, Or.inr ?_⟩
    simpa only [coord_neg, EReal.coe_neg, EReal.neg_lt_neg_iff] using And.intro hq hp
lemma isClosed_sumsTo :
    IsClosed {q : Momentum × Momentum × Momentum | q.1.SumsTo q.2.1 q.2.2} :=
  isClosed_closure
lemma sumsTo_of (x y : Plane) : (of x).SumsTo (of y) (of (x + y)) :=
  subset_closure ⟨(x,y), rfl⟩
variable {X Y Z : Momentum}
lemma SumsTo.induction {p : Momentum → Momentum → Momentum → Prop} (h : X.SumsTo Y Z)
    (hc : IsClosed {v : Momentum × Momentum × Momentum | p v.1 v.2.1 v.2.2})
    (hf : ∀ x y, p (of x) (of y) (of (x + y))) : p X Y Z := by
  refine closure_minimal ?_ hc h
  rintro _ ⟨⟨x,y⟩, rfl⟩
  exact hf x y
lemma SumsTo.symm (h : X.SumsTo Y Z) : Y.SumsTo X Z := by
  refine h.induction (p := fun X Y Z => Y.SumsTo X Z) ?_ ?_
  · exact isClosed_sumsTo.preimage (by fun_prop :
      Continuous fun q : Momentum × Momentum × Momentum => (q.2.1, q.1, q.2.2))
  · exact fun x y => add_comm y x ▸ sumsTo_of y x
lemma SumsTo.coord_add (h : X.SumsTo Y Z) (u : Plane)
    (h₁ : X.coord u ≠ ⊤ ∨ Y.coord u ≠ ⊥) (h₂ : X.coord u ≠ ⊥ ∨ Y.coord u ≠ ⊤) :
    Z.coord u = X.coord u + Y.coord u := by
  have hc : ContinuousAt (fun z => z.1.coord u + z.2.1.coord u) (X, Y, Z) :=
    (EReal.continuousAt_add h₁ h₂).comp
      (((continuous_coord u).comp continuous_fst).prodMk
        ((continuous_coord u).comp (continuous_fst.comp continuous_snd))).continuousAt
  refine tendsto_nhds_unique_of_frequently_eq
    (((continuous_coord u).comp (continuous_snd.comp continuous_snd)).tendsto _)
    hc ((mem_closure_iff_frequently.mp h).mono ?_)
  rintro _ ⟨_, rfl⟩
  simp [inner_add_right]
@[simp] lemma sumsTo_zero_right : X.SumsTo 0 Z ↔ Z = X := by
  constructor
  · intro h
    apply ext; intro u
    simpa using h.coord_add u (by simp) (by simp)
  · rintro rfl
    refine denseRange_of.induction_on Z ?_ ?_
    · exact isClosed_sumsTo.preimage (by fun_prop :
        Continuous fun P : Momentum => (P, (0 : Momentum), P))
    · intro x
      simpa using sumsTo_of x 0
end OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Real MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace BoseMeasure
public def kernel (t r : ℝ) : ℝ :=
  cosh (r / (2 * t)) / (8 * π * t ^ 3 * r * sinh (r / (2 * t)) ^ 3)
public def density (t : ℝ) (p : Plane) : ENNReal :=
  ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(‖p‖ ^ 2 + z ^ 2)))
end BoseMeasure
public def bose (t : ℝ) : Measure Plane :=
  if 0 < t then volume.withDensity (BoseMeasure.density t) else 0
theorem BoseMeasure.bose_def {t : ℝ} (ht : 0 < t) :
    bose t = volume.withDensity (BoseMeasure.density t) :=
  if_pos ht
theorem bose_of_nonpos {t : ℝ} (ht : t ≤ 0) : bose t = 0 :=
  if_neg ht.not_gt
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Profile ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PL
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Momentum Filter
private lemma cont_add (c : ℝ) : Continuous (fun x : EReal => x + c) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (EReal.continuousAt_add (p := (x,c)) (by simp) (by simp)).tendsto.comp
    (continuousAt_id.prodMk_nhds tendsto_const_nhds)
private lemma exists_extension (f : PL) :
    ∃ g : Momentum → EReal, Continuous g ∧ ∀ x, g (of x) = f x := by
  induction f using PL.induction with
  | pair a =>
    refine ⟨fun P => P.coord a.site + a.b,
      (cont_add _).comp (continuous_coord _), fun x => ?_⟩
    simp [Pair.apply_def]
  | sup f g hf hg =>
    obtain ⟨F,cF,hF⟩ := hf
    obtain ⟨G,cG,hG⟩ := hg
    exact ⟨_, cF.sup cG, by simp [hF,hG, EReal.coe_strictMono.monotone.map_max]⟩
  | inf f g hf hg =>
    obtain ⟨F,cF,hF⟩ := hf
    obtain ⟨G,cG,hG⟩ := hg
    exact ⟨_, cF.inf cG, by simp [hF,hG, EReal.coe_strictMono.monotone.map_min]⟩
public def eval (f : PL) : Momentum → EReal := (exists_extension f).choose
lemma continuous_eval (f : PL) : Continuous f.eval :=
  (exists_extension f).choose_spec.1
@[simp] lemma eval_of (f : PL) (x : Plane) : f.eval (of x) = f x :=
  (exists_extension f).choose_spec.2 x
lemma eval_origin (f : PL) : f.eval 0 = f 0 := eval_of _ _
lemma eval_eq (f : PL) {g : Momentum → EReal} (cg : Continuous g) (h : ∀ x, (f x : EReal) = g (of x))
    (P : Momentum) : f.eval P = g P :=
  denseRange_of.induction_on P (isClosed_eq f.continuous_eval cg) fun x => (eval_of f x).trans (h x)
@[simp] lemma eval_pair (a : Pair) (P : Momentum) :
    a.pl.eval P = P.coord a.site + a.b :=
  eval_eq _ ((cont_add _).comp (continuous_coord _)) (by simp [Pair.apply_def]) P
@[simp] lemma eval_const (c : ℝ) (P : Momentum) : (PL.const c).eval P = c :=
  eval_eq _ continuous_const (by simp) P
@[simp] lemma eval_zero (P : Momentum) : (0 : PL).eval P = 0 := eval_const 0 P
lemma eval_mono {f g : PL} (h : f ≤ g) (P : Momentum) : f.eval P ≤ g.eval P := by
  refine denseRange_of.induction_on P (isClosed_le f.continuous_eval g.continuous_eval) ?_
  simpa only [eval_of, EReal.coe_le_coe_iff]
@[simp] lemma eval_sup (f g : PL) (P : Momentum) :
    (f ⊔ g).eval P = max (f.eval P) (g.eval P) :=
  eval_eq _ (f.continuous_eval.sup g.continuous_eval)
    (by simp [EReal.coe_strictMono.monotone.map_max]) P
@[simp] lemma eval_inf (f g : PL) (P : Momentum) :
    (f ⊓ g).eval P = min (f.eval P) (g.eval P) :=
  eval_eq _ (f.continuous_eval.inf g.continuous_eval)
    (by simp [EReal.coe_strictMono.monotone.map_min]) P
@[simp] lemma eval_neg (f : PL) (P : Momentum) : (-f).eval P = - f.eval P :=
  eval_eq _ f.continuous_eval.neg (by simp) P
@[simp] lemma eval_smul (f : PL) (c : ℝ) (P : Momentum) :
    (c • f).eval P = c * f.eval P := by
  have hc : Continuous fun X => (c : EReal) * f.eval X :=
    continuous_iff_continuousAt.mpr fun X =>
      EReal.Tendsto.const_mul (f.continuous_eval.tendsto X) (by simp) (by simp)
  exact eval_eq _ hc (by simp) P
lemma eval_add_const (f : PL) (c : ℝ) (P : Momentum) :
    (f + PL.const c).eval P = f.eval P + c :=
  eval_eq _ ((cont_add _).comp f.continuous_eval) (by simp) P
end OAI.NumberTheory.ExtendedRiemannHypothesis.PL
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.FinSup ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {α ι : Type*}
public def finSup [SemilatticeSup α] [Finite ι] [Nonempty ι] (f : ι → α) : α :=
  letI := Fintype.ofFinite ι
  Finset.univ.sup' Finset.univ_nonempty f
lemma finSup_eq_sup' [SemilatticeSup α] [Fintype ι] [Nonempty ι] (f : ι → α) :
    finSup f = Finset.univ.sup' Finset.univ_nonempty f := by
  exact congrArg (fun (inst : Fintype ι) => Finset.univ.sup' Finset.univ_nonempty f)
    (Subsingleton.elim (Fintype.ofFinite ι) ‹Fintype ι›)
section Semilattice
variable [SemilatticeSup α] [Finite ι] [Nonempty ι] {a : α} {f : ι → α}
@[simp]
lemma finSup_le_iff : finSup f ≤ a ↔ ∀ i, f i ≤ a := by
  let := Fintype.ofFinite ι
  simp [finSup_eq_sup']
lemma finSup_le (h : ∀ i, f i ≤ a) : finSup f ≤ a := finSup_le_iff.mpr h
lemma le_finSup (f : ι → α) (i : ι) : f i ≤ finSup f :=
  finSup_le_iff.mp le_rfl i
lemma le_finSup_of_le (i : ι) (h : a ≤ f i) : a ≤ finSup f :=
  h.trans (le_finSup f i)
lemma finSup_mono {g : ι → α} (h : ∀ i, f i ≤ g i) : finSup f ≤ finSup g :=
  finSup_le fun i => le_finSup_of_le i (h i)
@[simp]
lemma finSup_const (a : α) : (finSup fun _ : ι => a) = a :=
  le_antisymm (finSup_le fun _ => le_rfl) (le_finSup (fun _ => a) (Classical.arbitrary ι))
lemma finSup_induction {P : α → Prop}
    (hs : ∀ a b, P a → P b → P (a ⊔ b)) (hf : ∀ i, P (f i)) : P (finSup f) := by
  let := Fintype.ofFinite ι
  rw [finSup_eq_sup']
  exact Finset.sup'_induction _ f (fun a ha b hb => hs a b ha hb) (fun i _ => hf i)
lemma apply_finSup {β : Type*} [SemilatticeSup β]
    (g : α → β) (hg : ∀ a b, g (a ⊔ b) = g a ⊔ g b) :
    g (finSup f) = finSup (fun i => g (f i)) := by
  let := Fintype.ofFinite ι
  rw [finSup_eq_sup', finSup_eq_sup']
  exact Finset.apply_sup'_eq_sup'_comp _ _ hg
lemma finSup_equiv {κ : Type*} [Finite κ] [Nonempty κ]
    (e : ι ≃ κ) {g : κ → α} (h : ∀ i, f i = g (e i)) : finSup f = finSup g := by
  apply eq_of_forall_ge_iff
  intro a
  rw [finSup_le_iff, finSup_le_iff]
  simp_rw [h]
  exact ⟨fun H y => by simpa using H (e.symm y), fun H x => H (e x)⟩
end Semilattice
section LinearOrder
variable [LinearOrder α] [Finite ι] [Nonempty ι] {a : α} {f : ι → α}
lemma exists_eq_finSup (f : ι → α) : ∃ i, f i = finSup f :=
  finSup_induction (P := fun b => ∃ i, f i = b)
    (fun a b ha hb => (le_total a b).elim
      (fun h => (sup_of_le_right h).symm ▸ hb)
      (fun h => (sup_of_le_left h).symm ▸ ha))
    (fun i => ⟨i, rfl⟩)
lemma le_finSup_iff : a ≤ finSup f ↔ ∃ i, a ≤ f i := by
  constructor
  · obtain ⟨i, hi⟩ := exists_eq_finSup f
    exact fun h => ⟨i, hi.symm ▸ h⟩
  · rintro ⟨i, hi⟩
    exact le_finSup_of_le i hi
lemma lt_finSup_iff : a < finSup f ↔ ∃ i, a < f i := by
  rw [← not_le, finSup_le_iff]
  simp only [not_forall, not_le]
lemma finSup_lt_iff : finSup f < a ↔ ∀ i, f i < a := by
  rw [← not_le, le_finSup_iff]
  simp only [not_exists, not_le]
lemma monotone_finSup {β : Type*} [SemilatticeSup β] {g : α → β}
    (hg : Monotone g) : g (finSup f) = finSup (fun i => g (f i)) :=
  apply_finSup g hg.map_sup
end LinearOrder
public def finInf [SemilatticeInf α] [Finite ι] [Nonempty ι] (f : ι → α) : α :=
  letI := Fintype.ofFinite ι
  Finset.univ.inf' Finset.univ_nonempty f
lemma finInf_eq_inf' [SemilatticeInf α] [Fintype ι] [Nonempty ι] (f : ι → α) :
    finInf f = Finset.univ.inf' Finset.univ_nonempty f := by
  exact congrArg (fun (inst : Fintype ι) => Finset.univ.inf' Finset.univ_nonempty f)
    (Subsingleton.elim (Fintype.ofFinite ι) ‹Fintype ι›)
section SemilatticeInf
variable [SemilatticeInf α] [Finite ι] [Nonempty ι] {a : α} {f : ι → α}
@[simp]
lemma le_finInf_iff : a ≤ finInf f ↔ ∀ i, a ≤ f i := by
  let := Fintype.ofFinite ι
  simp [finInf_eq_inf']
lemma le_finInf (h : ∀ i, a ≤ f i) : a ≤ finInf f := le_finInf_iff.mpr h
lemma finInf_le (f : ι → α) (i : ι) : finInf f ≤ f i :=
  le_finInf_iff.mp le_rfl i
lemma finInf_le_of_le (i : ι) (h : f i ≤ a) : finInf f ≤ a :=
  (finInf_le f i).trans h
lemma finInf_mono {g : ι → α} (h : ∀ i, f i ≤ g i) : finInf f ≤ finInf g :=
  le_finInf fun i => finInf_le_of_le i (h i)
@[simp]
lemma finInf_const (a : α) : (finInf fun _ : ι => a) = a :=
  le_antisymm (finInf_le (fun _ => a) (Classical.arbitrary ι)) (le_finInf fun _ => le_rfl)
lemma finInf_induction {P : α → Prop}
    (hs : ∀ a b, P a → P b → P (a ⊓ b)) (hf : ∀ i, P (f i)) : P (finInf f) := by
  let := Fintype.ofFinite ι
  rw [finInf_eq_inf']
  exact Finset.inf'_induction _ f (fun a ha b hb => hs a b ha hb) (fun i _ => hf i)
lemma apply_finInf {β : Type*} [SemilatticeInf β]
    (g : α → β) (hg : ∀ a b, g (a ⊓ b) = g a ⊓ g b) :
    g (finInf f) = finInf (fun i => g (f i)) := by
  let := Fintype.ofFinite ι
  rw [finInf_eq_inf', finInf_eq_inf']
  exact Finset.apply_inf'_eq_inf'_comp _ _ hg
lemma finInf_equiv {κ : Type*} [Finite κ] [Nonempty κ]
    (e : ι ≃ κ) {g : κ → α} (h : ∀ i, f i = g (e i)) : finInf f = finInf g := by
  apply eq_of_forall_le_iff
  intro a
  rw [le_finInf_iff, le_finInf_iff]
  simp_rw [h]
  exact ⟨fun H y => by simpa using H (e.symm y), fun H x => H (e x)⟩
end SemilatticeInf
section LinearOrderInf
variable [LinearOrder α] [Finite ι] [Nonempty ι] {a : α} {f : ι → α}
lemma exists_eq_finInf (f : ι → α) : ∃ i, f i = finInf f :=
  finInf_induction (P := fun b => ∃ i, f i = b)
    (fun a b ha hb => (le_total a b).elim
      (fun h => (inf_of_le_left h).symm ▸ ha)
      (fun h => (inf_of_le_right h).symm ▸ hb))
    (fun i => ⟨i, rfl⟩)
lemma finInf_le_iff : finInf f ≤ a ↔ ∃ i, f i ≤ a := by
  constructor
  · obtain ⟨i, hi⟩ := exists_eq_finInf f
    exact fun h => ⟨i, hi.symm ▸ h⟩
  · rintro ⟨i, hi⟩
    exact finInf_le_of_le i hi
lemma finInf_lt_iff : finInf f < a ↔ ∃ i, f i < a := by
  rw [← not_le, le_finInf_iff]
  simp only [not_forall, not_le]
lemma lt_finInf_iff : a < finInf f ↔ ∀ i, a < f i := by
  rw [← not_le, finInf_le_iff]
  simp only [not_exists, not_le]
lemma monotone_finInf {β : Type*} [SemilatticeInf β] {g : α → β}
    (hg : Monotone g) : g (finInf f) = finInf (fun i => g (f i)) :=
  apply_finInf g hg.map_inf
end LinearOrderInf
open OAI.NumberTheory.Transcendence.Tensor
variable [Finite ι] [Nonempty ι]
@[simp] theorem PL.finSup_apply (f : ι → PL) (x : Plane) :
    finSup f x = finSup (fun i => f i x) :=
  apply_finSup (fun g : PL => g x) (fun _ _ => rfl)
@[simp] theorem PL.finInf_apply (f : ι → PL) (x : Plane) :
    finInf f x = finInf (fun i => f i x) :=
  apply_finInf (fun g : PL => g x) (fun _ _ => rfl)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public structure Mask where
  Y : Type
  I : Type
  J : Y → Type
  [fintypeY : Fintype Y]
  [finiteI : Finite I]
  [finiteJ : ∀ y, Finite (J y)]
  [nonemptyI : Nonempty I]
  row : Y → Pair
  head : I → Pair
  side : ∀ y, J y → Pair
  head_lt : ∀ i y, (head i).b < (row y).b
  side_lt : ∀ y j, (side y j).b < (row y).b
public noncomputable instance _inst_mask_fY (m : Mask) : Fintype m.Y := m.fintypeY
public noncomputable instance _inst_mask_fI (m : Mask) : Finite m.I := m.finiteI
public noncomputable instance _inst_mask_fJ (m : Mask) (y : m.Y) : Finite (m.J y) := m.finiteJ y
public noncomputable instance _inst_mask_neI (m : Mask) : Nonempty m.I := m.nonemptyI
namespace Mask
variable (M : Mask)
public def sideFacet (y : M.Y) : Option (M.J y) → Pair :=
  fun i => i.elim (M.row y) (M.side y)
@[simp] lemma sideFacet_none (y : M.Y) :
    M.sideFacet y none = M.row y := rfl
@[simp] lemma sideFacet_some (y : M.Y) (j : M.J y) :
    M.sideFacet y (some j) = M.side y j := rfl
public def headProfile : PL := finSup fun i => (M.head i).pl
public def sideProfile (y : M.Y) : PL := finSup fun j => (M.sideFacet y j).pl
public def clause : Option M.Y → PL :=
  fun i => i.elim M.headProfile M.sideProfile
@[simp] lemma clause_none : M.clause none = M.headProfile := rfl
@[simp] lemma clause_some (y : M.Y) :
    M.clause (some y) = M.sideProfile y := rfl
public def profile : PL := finInf M.clause
lemma profile_le_head : M.profile ≤ M.headProfile :=
  finInf_le M.clause none
lemma profile_le_side (y : M.Y) : M.profile ≤ M.sideProfile y :=
  finInf_le M.clause (some y)
lemma head_le (i : M.I) : (M.head i).pl ≤ M.headProfile :=
  le_finSup (fun i => (M.head i).pl) i
lemma side_le (y : M.Y) (j : M.J y) :
    (M.side y j).pl ≤ M.sideProfile y :=
  le_finSup (fun j => (M.sideFacet y j).pl) (some j)
lemma row_le (y : M.Y) : (M.row y).pl ≤ M.sideProfile y :=
  le_finSup (fun j => (M.sideFacet y j).pl) none
lemma headProfile_lt (y : M.Y) :
    M.headProfile 0 < (M.row y).b := by
  rw [headProfile, PL.finSup_apply, finSup_lt_iff]
  intro i
  simpa using M.head_lt i y
@[simp] lemma sideProfile_zero (y : M.Y) :
    M.sideProfile y 0 = (M.row y).b := by
  apply le_antisymm
  · rw [sideProfile, PL.finSup_apply]
    apply finSup_le
    rintro (_ | j)
    · simp
    · simpa using (M.side_lt y j).le
  · simpa using M.row_le y 0
@[simp] lemma profile_zero :
    M.profile 0 = M.headProfile 0 := by
  apply le_antisymm (M.profile_le_head 0)
  rw [profile, PL.finInf_apply]
  apply le_finInf
  rintro (_ | y)
  · exact le_rfl
  · simpa using (M.headProfile_lt y).le
public def dummyProfile : PL :=
  M.headProfile - M.profile + ∑ y, (M.sideProfile y - (M.row y).pl)
public abbrev Tap := M.I ⊕ (Σ y : M.Y, M.J y)
public def tapLoc : M.Tap → Pair :=
  Sum.elim M.head fun p => M.side p.1 p.2
public abbrev shift (c : ℝ) : Mask :=
  { M with
    row y := M.row y + ⟨0, c⟩
    head i := M.head i + ⟨0, c⟩
    side y j := M.side y j + ⟨0, c⟩
    head_lt i y := by simpa using M.head_lt i y
    side_lt y j := by simpa using M.side_lt y j }
public abbrev scale (r : ℝ) (hr : 0 < r) : Mask :=
  { M with
    row y := r • M.row y
    head i := r • M.head i
    side y j := r • M.side y j
    head_lt i y := by simpa using mul_lt_mul_of_pos_left (M.head_lt i y) hr
    side_lt y j := by simpa using mul_lt_mul_of_pos_left (M.side_lt y j) hr }
end Mask
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Mask ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.Transcendence.Tensor
public def Line.pair (l : Line) : Pair := ⟨l.a • axis, l.b⟩
@[simp] lemma Line.pair_apply (l : Line) (P : Plane) : l.pair P = l (P 0) := by
  simp [pair, apply, real_inner_smul_left]
@[simp] lemma Line.pair_site (l : Line) : l.pair.site = l.a • axis := rfl
@[simp] lemma Line.pair_b (l : Line) : l.pair.b = l.b := rfl
lemma Line.pair_lower (l : Line) (r : ℝ) :
    (l.lower r).pair = l.pair + ⟨0, -r⟩ := by
  apply Pair.ext <;> simp [sub_eq_add_neg]
namespace Tent
variable (t : Tent)
public abbrev mask : Mask where
  Y := Unit
  I := t.I
  J _ := t.J
  row _ := t.row.pair
  head i := (t.head i).pair
  side _ j := (t.side j).pair
  head_lt i _ := t.head_lt i
  side_lt _ j := t.side_lt j
@[simp] lemma mask_headProfile (P : Plane) :
    t.mask.headProfile P = t.f (P 0) := by
  simp [Mask.headProfile, mask, f, finSup_eq_sup']
@[simp] lemma mask_sideProfile (y) (P : Plane) :
    t.mask.sideProfile y P = t.g (P 0) := by
  apply eq_of_forall_ge_iff
  intro
  simp [Mask.sideProfile, Option.forall, g_le, mask, Mask.sideFacet]
@[simp] lemma mask_profile (P : Plane) :
    t.mask.profile P = t.W (P 0) := by
  apply eq_of_forall_le_iff
  intro
  simp [Mask.profile, Option.forall, W, Mask.clause]
lemma mask_neg : t.mask.profile 0 < 0 := by simpa using t.f_neg
lemma mask_lower (r : ℝ) : (t.lower r).mask = t.mask.shift (-max r 0) := by
  simp [Mask.shift, mask, lower, Line.pair_lower]
end Tent
namespace Sensors
variable {R L : Type} (S : Sensors R L)
public abbrev masks (i : S.I) : Mask := (S.tent i).mask
lemma neg (i : S.I) : (S.masks i).profile 0 < 0 :=
  (S.tent i).mask_neg
end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Pricing ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public structure Pricing (R K : Type) [CommRing R] [Field K] where
  v : AbsoluteValue K ℝ
  price : PlanePrice v
  map : R →+* K
  integral (r : R) : v (map r) ≤ 1
variable {R K : Type} [CommRing R] [Field K]
public def ColdPrice.pricing (P : ColdPrice K) : Pricing K K where
  v := trivAV K
  price := P.toPrice
  map := .id K
  integral r := by
    classical
    change (if r = 0 then 0 else (1 : ℝ)) ≤ 1
    split <;> simp
public def Pricing.comp {R' : Type} [CommRing R'] (P : Pricing R K) (f : R' →+* R) : Pricing R' K where
  v := P.v
  price := P.price
  map := P.map.comp f
  integral r := P.integral (f r)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Reduction ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
public def IsReduction {A R k : Type} [Field A] [CommRing R] [Field k]
    (P : Pricing R A) (ρ : R →+* k) (J : ColdPrice k) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → R),
    J.val L (ρ ∘ T) ≤ P.price.val L (P.map ∘ T)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Defs ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public structure Bose (R L X : Type) [CommRing R] where
  label : View Plane L
  row : X → Pair
  I : Type
  [fin : Finite I]
  loc : I → Pair
  tap : I → Signal R L X
public noncomputable instance _inst_bose_fin {R L X : Type} [CommRing R] (b : Bose R L X) : Finite b.I := b.fin
namespace Bose
variable {R S L L' X Y : Type} [CommRing R] [CommRing S]
public inductive Taps (T : Bose R L X) : Signal R L X → Pair → Prop
  | tap (i : T.I) : Taps T (T.tap i) (T.loc i)
  | row (x : X) : Taps T (Signal.var x) (T.row x)
  | has {z : L → R} {s : Plane} (h : T.label.center.Has s z) :
      Taps T (Signal.C z) ⟨s, 0⟩
  | zero (a : Pair) : Taps T 0 a
  | add {x y : Signal R L X} {a : Pair}
      (hx : Taps T x a) (hy : Taps T y a) : Taps T (x + y) a
  | mul {x y : Signal R L X} {s : Plane} {a b : ℝ}
      (hx : Taps T x ⟨s, a⟩) (hy : Taps T y ⟨s, b⟩) : Taps T (x * y) ⟨s, a + b⟩
  | convex {z : Signal R L X} {a b : Pair}
      (ha : Taps T z a) (hb : Taps T z b) {u v : ℝ}
      (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u + v = 1) :
      Taps T z (u • a + v • b)
  | lower {z : Signal R L X} {s : Plane} {a b : ℝ}
      (ha : Taps T z ⟨s, a⟩) (h : b ≤ a) : Taps T z ⟨s, b⟩
public inductive Read (T : Bose R L X) : Signal R L X → PL → Prop
  | tap {z : Signal R L X} {a : Pair} (h : T.Taps z a) : Read T z a.pl
  | add {x y : Signal R L X} {f g : PL} (hx : Read T x f) (hy : Read T y g) :
      Read T (x + y) (f ⊓ g)
  | sup {z : Signal R L X} {f g : PL} (hf : Read T z f) (hg : Read T z g) :
      Read T z (f ⊔ g)
  | mono {z : Signal R L X} {f g : PL} (hf : Read T z f) (h : g ≤ f) :
      Read T z g
public def Tapped (T : Bose R L X) (z : Signal R L X) (f : PL) : Prop :=
  f.Cvx ∧ ∀ a : Pair, a.pl ≤ f → T.Taps z a
public structure Embeds (T : Bose R L X) (U : Bose R L Y) (f : X → Y) : Prop where
  inj : Function.Injective f
  label : T.label.center ≤ U.label.center
  row (x : X) : U.row (f x) = T.row x
  tap (i : T.I) : U.Taps (Signal.rename f (T.tap i)) (T.loc i)
public abbrev empty (R : Type) [CommRing R] (V : View Plane L) : Bose R L Empty where
  label := V
  row := Empty.elim
  I := Empty
  loc := Empty.elim
  tap := Empty.elim
public abbrev addTaps (T : Bose R L X) {J : Type} [Finite J] (a : J → Pair) (z : J → Signal R L X) :
    Bose R L X where
  label := T.label
  row := T.row
  I := T.I ⊕ J
  loc := Sum.elim T.loc a
  tap := Sum.elim T.tap z
public abbrev addTap (T : Bose R L X) (a : Pair) (z : Signal R L X) : Bose R L X :=
  T.addTaps (fun _ : Unit => a) (fun _ => z)
public abbrev addRows (T : Bose R L X) (r : Y → Pair) : Bose R L (X ⊕ Y) where
  label := T.label
  row := Sum.elim T.row r
  I := T.I
  loc := T.loc
  tap i := Signal.rename Sum.inl (T.tap i)
public abbrev map (T : Bose R L X) (f : R →+* S) : Bose S L X where
  label := T.label
  row := T.row
  I := T.I
  loc := T.loc
  tap i := Signal.map f (T.tap i)
public abbrev comap (T : Bose R L X) (f : L' → L) : Bose R L' X where
  label := T.label.comap f
  row := T.row
  I := T.I
  loc := T.loc
  tap i := Signal.comap f (T.tap i)
public def setLabel (T : Bose R L X) (V : View Plane L) : Bose R L X :=
  { T with label := V }
public abbrev prod (T : Bose R L X) (U : Bose R L' Y) : Bose R (L × L') (X ⊕ Y) where
  label := T.label.prod U.label
  row := Sum.elim T.row U.row
  I := T.I ⊕ U.I
  loc := Sum.elim T.loc U.loc
  tap := Sum.elim
    (fun i => Signal.comap Prod.fst (Signal.rename Sum.inl (T.tap i)))
    (fun i => Signal.comap Prod.snd (Signal.rename Sum.inr (U.tap i)))
public abbrev place (T : Bose R L X) (r : X → Pair) (a : T.I → Pair) : Bose R L X :=
  { T with row := r, loc := a }
public abbrev model {I : Type} [Finite I] [Fintype X] (r : X → Pair) (a : I → Pair)
    (A : I → X → R) : Bose R Unit X where
  label := ⊥
  row := r
  I := I
  loc := a
  tap i := Signal.lin (A i) Signal.var
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor
variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]
  {T : Bose R L X} {U : Bose R L Y}
  {x y : Signal R L X} {a : Pair} {f g : PL}
section transport
variable {V : Bose S L' Y}
lemma Taps.transport (hx : T.Taps x a) (F : Signal R L X →+* Signal S L' Y)
    (ht : ∀ i, V.Taps (F (T.tap i)) (T.loc i))
    (hr : ∀ x, V.Taps (F (Signal.var x)) (T.row x))
    (hc : ∀ {z : L → R} {s}, T.label.center.Has s z → V.Taps (F (Signal.C z)) ⟨s, 0⟩) :
    V.Taps (F x) a := by
  induction hx with
  | tap i => exact ht i
  | row x => exact hr x
  | has hz => exact hc hz
  | zero => rw [map_zero]; exact .zero _
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | mul _ _ ix iy => rw [map_mul]; exact .mul ix iy
  | convex _ _ hu hv huv ia ib => exact .convex ia ib hu hv huv
  | lower _ h ix => exact .lower ix h
lemma Read.transport (hx : T.Read x f) (F : Signal R L X →+ Signal S L' Y)
    (ht : ∀ {x a}, T.Taps x a → V.Taps (F x) a) :
    V.Read (F x) f := by
  induction hx with
  | tap h => exact .tap (ht h)
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | sup _ _ ix iy => exact .sup ix iy
  | mono _ h ix => exact .mono ix h
end transport
lemma Embeds.taps {e : X → Y} (h : T.Embeds U e) (hx : T.Taps x a) :
    U.Taps (Signal.rename e x) a := by
  refine hx.transport (Signal.rename e).toRingHom h.tap (fun u => ?_) (fun hz => ?_)
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Signal.rename_var, ← h.row]
    exact .row _
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Signal.rename_C]
    exact .has fun _ _ hr => hz (h.label hr)
lemma Embeds.read {e : X → Y} (h : T.Embeds U e) (hx : T.Read x f) :
    U.Read (Signal.rename e x) f :=
  hx.transport (Signal.rename e).toAddMonoidHom h.taps
lemma Embeds.tapped {e : X → Y} (h : T.Embeds U e) (hx : T.Tapped x f) :
    U.Tapped (Signal.rename e x) f :=
  ⟨hx.1, fun _ ha => h.taps (hx.2 _ ha)⟩
lemma Taps.map (hx : T.Taps x a) (φ : R →+* S) :
    (T.map φ).Taps (Signal.map φ x) a := by
  refine hx.transport _ (fun i => Taps.tap (T := T.map φ) i) (fun u => ?_) (fun hz => ?_)
  · rw [Signal.map_var]
    exact Taps.row (T := T.map φ) u
  · rw [Signal.map_C]
    exact .has fun _ _ hr => congrArg φ (hz hr)
lemma Read.map (hx : T.Read x f) (φ : R →+* S) :
    (T.map φ).Read (Signal.map φ x) f :=
  hx.transport (Signal.map φ).toAddMonoidHom fun h => h.map φ
lemma Taps.comap (hx : T.Taps x a) (c : L' → L) :
    (T.comap c).Taps (Signal.comap c x) a := by
  refine hx.transport (Signal.comap c).toRingHom
    (fun i => Taps.tap (T := T.comap c) i) (fun u => Taps.row (T := T.comap c) u)
    (fun {z s} hz => ?_)
  change (T.comap c).Taps (Signal.C (z ∘ c)) _
  exact .has fun _ _ hr => hz ⟨hr.1, fun e => congrArg c (hr.2 e)⟩
lemma Read.comap (hx : T.Read x f) (c : L' → L) :
    (T.comap c).Read (Signal.comap c x) f :=
  hx.transport (Signal.comap c).toAddMonoidHom fun h => h.comap c
lemma embeds_id {T' : Bose R L X}
    (hl : T.label.center ≤ T'.label.center) (hr : T'.row = T.row)
    (ht : ∀ i, T'.Taps (T.tap i) (T.loc i)) :
    T.Embeds T' id where
  inj := Function.injective_id
  label := hl
  row u := congrFun hr u
  tap i := by simpa only [Signal.rename_id] using ht i
lemma Embeds.refl (T : Bose R L X) : T.Embeds T id := embeds_id le_rfl rfl Taps.tap
lemma Embeds.trans {V : Bose R L Z} {e : X → Y} {d : Y → Z}
    (h : T.Embeds U e) (h' : U.Embeds V d) : T.Embeds V (d ∘ e) where
  inj := h'.inj.comp h.inj
  label := h.label.trans h'.label
  row u := (h'.row _).trans (h.row _)
  tap i := by rw [← Signal.rename_rename]; exact h'.taps (h.tap i)
lemma embeds_addRows (T : Bose R L X) (r : Y → Pair) :
    T.Embeds (T.addRows r) Sum.inl where
  inj := Sum.inl_injective
  label := le_rfl
  row _ := rfl
  tap i := Taps.tap (T := T.addRows r) i
lemma Embeds.addRows {r : Z → Pair} {e : X ⊕ Z → Y}
    (h : T.Embeds U (e ∘ Sum.inl)) (hi : Function.Injective e)
    (hr : ∀ z, U.row (e (.inr z)) = r z) : (T.addRows r).Embeds U e where
  inj := hi
  label := h.label
  row := Sum.rec h.row hr
  tap i := by
    change U.Taps (Signal.rename e (Signal.rename Sum.inl (T.tap i))) (T.loc i)
    rw [Signal.rename_rename]
    exact h.tap i
section
variable {J : Type} [Finite J] (T : Bose R L X) (b : J → Pair) (z : J → Signal R L X)
lemma embeds_addTaps : T.Embeds (T.addTaps b z) id :=
  embeds_id le_rfl rfl fun i => Taps.tap (T := T.addTaps b z) (Sum.inl i)
lemma taps_addTaps (j : J) : (T.addTaps b z).Taps (z j) (b j) :=
  Taps.tap (T := T.addTaps b z) (Sum.inr j)
end
lemma Embeds.addTaps {J : Type} [Finite J] {b : J → Pair} {z : J → Signal R L X}
    {e : X → Y} (h : T.Embeds U e)
    (ht : ∀ j, U.Taps (Signal.rename e (z j)) (b j)) :
    (T.addTaps b z).Embeds U e where
  inj := h.inj
  label := h.label
  row := h.row
  tap := by
    rintro (i | j)
    · exact h.tap i
    · exact ht j
lemma embeds_setLabel {V : View Plane L} (h : T.label.center ≤ V.center) :
    T.Embeds (T.setLabel V) id :=
  embeds_id h rfl fun i => Taps.tap (T := T.setLabel V) i
lemma Taps.center (z : L → R) : T.Taps (Signal.C z) 0 :=
  .has fun _ _ hr => congrArg z (hr.2 rfl)
lemma Taps.smul (hx : T.Taps x a) (r : R) : T.Taps (r • x) a := by
  have h : T.Taps (algebraMap R (Signal R L X) r) ⟨a.site, 0⟩ :=
    Taps.has (z := fun _ => r) (fun _ _ _ => rfl)
  rw [Algebra.smul_def]
  simpa only [zero_add] using Taps.mul (b := a.b) h hx
lemma Taps.neg (hx : T.Taps x a) : T.Taps (-x) a := by
  simpa using hx.smul (-1 : R)
lemma Taps.sub (hx : T.Taps x a) (hy : T.Taps y a) : T.Taps (x - y) a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
lemma Taps.sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Taps (z i) a) : T.Taps (∑ i ∈ s, z i) a :=
  Finset.sum_induction _ (fun x => T.Taps x a) (fun _ _ => Taps.add) (.zero _) h
lemma Taps.lin {ι : Type} [Fintype ι] (c : ι → R) {z : ι → Signal R L X}
    (h : ∀ i, T.Taps (z i) a) : T.Taps (Signal.lin c z) a :=
  Taps.sum fun _ _ => (h _).smul _
lemma Read.smul (hx : T.Read x f) (r : R) : T.Read (r • x) f :=
  hx.transport (DistribSMul.toAddMonoidHom _ r) fun h => h.smul r
lemma Read.neg (hx : T.Read x f) : T.Read (-x) f := by
  simpa using hx.smul (-1 : R)
lemma Read.sub (hx : T.Read x f) (hy : T.Read y g) : T.Read (x - y) (f ⊓ g) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Shift ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X Y : Type} [CommRing R]
namespace Signal
public def shiftVar (z : Y → Signal R L X) : X ⊕ Y → Signal R L (X ⊕ Y) :=
  Sum.elim (fun x => var (.inl x)) (fun y => var (.inr y) + rename Sum.inl (z y))
public def shift (z : Y → Signal R L X) :
    Signal R L (X ⊕ Y) →ₐ[R] Signal R L (X ⊕ Y) :=
  AlgHom.pi fun l =>
    (MvPolynomial.aeval (fun i => shiftVar z i l)).comp (Pi.evalAlgHom R _ l)
end Signal
public abbrev Bose.shift (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X) :
    Bose R L (X ⊕ Y) :=
  { T with tap := fun i => Signal.shift z (T.tap i) }
public def BoseWeight.shift (z : Y → Signal R L X) (w : BoseWeight R L (X ⊕ Y)) :
    BoseWeight R L (X ⊕ Y) :=
  fun l => MvPowerSeries.subst
    (fun i => (↑(Signal.shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) (w l)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Apply ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X α : Type} [CommRing R]
namespace Mask
variable (M : Mask)
public def share (j : M.Y → X) (z : Signal R L X) :
    Option M.Y → Signal R L X :=
  fun c => c.elim (z - ∑ y, Signal.var (j y)) (fun y => Signal.var (j y))
@[simp]
lemma share_none (j : M.Y → X) (z : Signal R L X) :
    M.share j z none = z - ∑ y, Signal.var (j y) := rfl
@[simp]
lemma share_some (j : M.Y → X) (z : Signal R L X) (y : M.Y) :
    M.share j z (some y) = Signal.var (j y) := rfl
lemma sum_share (j : M.Y → X) (z : Signal R L X) :
    ∑ c, M.share j z c = z := by
  rw [Fintype.sum_option]
  simp
public def tapSig (j : M.Y → X) (z : Signal R L X) :
    M.Tap → Signal R L X :=
  Sum.elim (fun _ => M.share j z none) (fun p => Signal.var (j p.1))
end Mask
namespace Bose
variable (T : Bose R L X)
public def mask (M : Mask) (z : Signal R L X) : Bose R L (X ⊕ M.Y) :=
  (T.addRows M.row).addTaps M.tapLoc
    (M.tapSig Sum.inr (Signal.rename Sum.inl z))
public def masks [Finite α] (M : α → Mask) (z : α → Signal R L X) :
    Bose R L (X ⊕ (Σ i, (M i).Y)) :=
  (T.addRows (fun y => (M y.1).row y.2)).addTaps
    (fun t : Σ i, (M i).Tap => (M t.1).tapLoc t.2)
    (fun t => (M t.1).tapSig (fun y => Sum.inr ⟨t.1, y⟩) (Signal.rename Sum.inl (z t.1)) t.2)
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Path ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R L : Type} [CommRing R]
public inductive Path : {X Y : Type} → (T : Bose R L X) → (U : Bose R L Y) → (e : X → Y) → (ε : ℝ) → Prop
  | refl {X} (T : Bose R L X) {ε} (h : 0 ≤ ε) : Path T T id ε
  | mask {X} {T : Bose R L X} (M : Mask) {z : Signal R L X} {g : PL} {ε}
      (hr : T.Read z g) (h : M.profile 0 < g 0)
      (bound : ∀ t : ℝ, 0 < t → ∫ x, (M.profile x - g x)⁺ ∂bose t ≤ ε) :
      Path T (T.mask M z) Sum.inl ε
  | trans {X Y Z} {T : Bose R L X} {U : Bose R L Y} {V : Bose R L Z} {e d ε δ}
      (h : Path T U e ε) (h' : Path U V d δ) : Path T V (d ∘ e) (ε + δ)
variable {X Y : Type} {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {ε δ : ℝ}
lemma Path.mono (h : T.Path U e ε) (hle : ε ≤ δ) : T.Path U e δ := by
  simpa using h.trans (.refl _ (sub_nonneg.mpr hle))
lemma Path.embeds (h : T.Path U e ε) : T.Embeds U e := by
  induction h with
  | refl => exact .refl _
  | mask M => exact (embeds_addRows _ M.row).trans (embeds_addTaps _ _ _)
  | trans _ _ ih ih' => exact ih.trans ih'
lemma Path.finite [hx : Finite X] (h : T.Path U e ε) : Finite Y := by
  revert hx
  induction h with
  | refl => intro hx; infer_instance
  | mask => intro hx; infer_instance
  | trans _ _ ih ih' =>
    intro hx
    have := ih
    exact ih'
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Defs ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R L X : Type} [CommRing R]
public inductive Tag (T : Bose R L X) (p : ℕ) : ℕ → Signal R L X → PL → Prop
  | bottom {x f} : Tag T p 0 x f
  | read {n x f} (hx : T.Read x f) : Tag T p n x f
  | dvd {n x f} (hx : (p : Signal R L X) ∣ x) : Tag T p n x f
  | frob {x z} {f g : PL} (hz : T.Read z g) (h : (p : Signal R L X) ∣ x ^ p - z)
      (hfg : ∀ P, p * f P ≤ g (p • P)) :
      Tag T p 1 x f
  | add {n x y f g} (hx : Tag T p n x f) (hy : Tag T p n y g) :
      Tag T p n (x + y) (f ⊓ g)
  | sup {n x f g} (hf : Tag T p n x f) (hg : Tag T p n x g) :
      Tag T p n x (f ⊔ g)
  | mono {n x f g} (hx : Tag T p n x f) (h : g ≤ f) : Tag T p n x g
  | smul {n x f} (hx : Tag T p n x f) (r : R) : Tag T p n (r • x) f
  | mul {n x y c} (hx : Tag T p n x (.const c)) (hy : T.Taps y 0) :
      Tag T p n (x * y) (.const c)
  | mul_add {a b x y c} {u : Pair}
      (hx : Tag T p a x (.const c)) (hy : Tag T p b y (.const c))
      (xt : T.Taps x 0) (yt : T.Taps y 0) (hc : 0 < c)
      (hx0 : ∀ l, MvPolynomial.constantCoeff (x l) = 0)
      (hu : T.Taps x u) (huc : c ≤ u.b) :
      Tag T p (a + b) (x * y) (.const c)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.VTag ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R L X Y : Type} [CommRing R]
public def VTag (T : Bose R L X) (p n : ℕ) (z : L → R) (req : PL → Prop) : Prop :=
  ∀ {Y : Type} [Finite Y] {U : Bose R L Y} {e : X → Y}, T.Embeds U e →
    ∀ {ε : ℝ}, 0 < ε →
      ∃ (Z : Type) (V : Bose R L Z) (d : Y → Z),
        U.Path V d ε ∧ ∃ g, V.Tag p n (Signal.C z) g ∧ req g
variable {T : Bose R L X} {U : Bose R L Y} {p n : ℕ} {z : L → R} {req : PL → Prop}
lemma Embeds.vtag {e : X → Y} (he : T.Embeds U e) (hz : T.VTag p n z req) :
    U.VTag p n z req :=
  fun he' _ hε => hz (he.trans he') hε
lemma VTag.mono (hz : T.VTag p n z req) {req' : PL → Prop} (h : ∀ g, req g → req' g) :
    T.VTag p n z req' := by
  intro _ _ _ _ he _ hε
  obtain ⟨Z, V, d, hp, g, ht, hr⟩ := hz he hε
  exact ⟨Z, V, d, hp, g, ht, h g hr⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Statement ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
public def Theorem : Prop :=
  ∀ {R k L X : Type} [CommRing R] [Field k] [Finite X] (T : Bose R L X)
    (π : R →+* k) (_ : Function.Surjective π)
    {p m : ℕ} (_ : ∀ x : R, π x = 0 → (p : R) ∣ x)
    (z : L → R) {n : ℕ} (_ : n ≤ m)
    (D : Set Momentum) (_ : IsCompact D)
    (g : Momentum → ℝ) (_ : ContinuousOn g D) (_ : ∀ P ∈ D, 0 < g P),
    (∀ P ∈ D, ∀ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A),
      (∀ y i f, T.Tag p i (Signal.C y) f →
        ∀ Q, (g P : EReal) < f.eval Q → A.Pass i (φ (π ∘ y)) Q) →
      A.Pass n (φ (π ∘ z)) P) →
    T.VTag p n z (fun f => ∀ P ∈ D, (g P : EReal) < f.eval P)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Local ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
open OAI.NumberTheory.Transcendence.Tensor
variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}
public structure Admissible (D : LocalData R K p) (t : ℝ) (P H : Pricing R K) : Prop where
  pos : 0 < t
  hot_map : P.map = D.φ
  cold_map : H.map = D.φ
  trivial : H.v = trivAV K
  hot : Real.log (P.v p) = -(D.c * Real.log p) / t
  bound {X : Type} [Finite X] (l : Layout Plane X) {x : X → K} (h : ∀ i, P.v (x i) ≤ 1) :
    P.price.val l x ≤ H.price.val l x
public def phase [CharZero K] (D : LocalData R K p) (n : ℕ) (x : Signal R L X) :
    BoseWeight K L X :=
  fun l => PowerSeries.subst (↑(Signal.map D.φ x l) : MvPowerSeries X K) (D.exp n)
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ}
lemma trivAV_apply (x : K) : trivAV K x = if x = 0 then 0 else 1 := rfl
lemma trivAV_eq_one {x : K} (hx : x ≠ 0) : trivAV K x = 1 := if_neg hx
lemma trivAV_le_one (x : K) : trivAV K x ≤ 1 := by
  simp only [trivAV_apply]; split <;> simp
lemma trivAV_ultra (K : Type) [Field K] : IsNonarchimedean (trivAV K) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  exact (trivAV_le_one _).trans ((trivAV_eq_one hx).symm.le.trans (le_max_left ..))
namespace FlexPrice
variable (P : FlexPrice S v)
section
variable [Finite X] [Finite Y]
@[simp]
lemma val_zero (L : Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl
@[simp]
lemma real_zero (L : Layout S X) : P.real L 0 = 0 := by simp [real]
lemma val_eq_real (L : Layout S X) {T : X → K} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold real
  have h : P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
  cases e : P.val L T
  · exact (h e).elim
  · rfl
lemma val_le_real (L : Layout S X) (T) : P.val L T ≤ ↑(P.real L T) := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  rw [P.val_eq_real L h]
lemma val_le_of_pull_mul {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
    (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
  · intro ⟨x,y⟩
    by_cases hxy : x = f y <;> simp [hxy, hi]
  · intro y
    simp [h]
lemma val_le_of_pull {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X}
    (hf : M.Local L f)
    (h : ∀ y, U y = T (f y)) : P.val M U ≤ P.val L T :=
  P.val_le_of_pull_mul hf (M.pure_const 1) (by simp) (by simpa)
lemma val_pull_le {L : Layout S X} {M : Layout S Y} (T : X → K)
    {f : Y → X} (hf : M.Local L f) :
    P.val M (T ∘ f) ≤ P.val L T :=
  P.val_le_of_pull hf fun _ => rfl
lemma val_equiv {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} (e : X ≃ Y)
    (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    P.val L T = P.val M U :=
  le_antisymm (P.val_le_of_pull he h)
    (P.val_le_of_pull he.symm fun y => by rw [h, e.apply_symm_apply])
lemma val_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.val (L.comap e) (T ∘ e) = P.val L T :=
  P.val_equiv e (L.local_comap e) (fun _ => rfl)
lemma real_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.real (L.comap e) (T ∘ e) = P.real L T := by rw [real, val_comap]; rfl
lemma val_le_of_res (P : FlexPrice S (trivAV K)) {L : Layout S X} {M : Layout S Y}
    {T : X → K} {U : Y → K} (h : L.Res T M U) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at h
  obtain ⟨_,hf,h⟩ := h
  exact P.mono_kernel hf (fun _ => trivAV_le_one _) h
end
lemma val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} {f : X → Y}
    (hf : L.Local M f) (h : ∀ y, U y = ∑ x, if f x = y then T x else 0) :
    P.val M U ≤ P.val L T :=
  P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro; split <;> simp) (by simp [h])
lemma val_contract_le [Finite X] [Fintype Y]
    (L : Layout S X) (M : Layout S Y) (T : X × Y → K) :
    P.val L (fun x => ∑ y, T (x,y)) ≤ P.val (L.prod M) T := by
  let := Fintype.ofFinite X
  refine P.val_le_of_push (L.local_fst M) (fun x => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm
    (s := Finset.univ (α := X))]
  simp
lemma val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
    {L : Layout S X} {M : Layout S Y} (N : Layout S Z) {T : X → K} {U : Y → K}
    (f : Y × Z → X) (g : Y × Z → K)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) (hi : ∀ i, v (g i) ≤ 1)
    (h : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (P.val_contract_le M N (fun i => T (f i) * g i)).trans
    (P.val_le_of_pull_mul hf hg hi fun _ => rfl)
section
variable [Finite X]
lemma val_one (L : Layout S X) [Nonempty X] :
    P.val L (fun _ => 1) = 0 := by
  let T : X → K := fun _ => 1
  change P.val L T = 0
  have hT : T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h : P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (P.val_le_of_pull (L.local_fst L) fun _ => mul_one _)
      (P.val_le_of_pull (L.local_id.prod L.local_id) fun _ => (mul_one _).symm)
  rw [P.val_tmul, P.val_eq_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [P.val_eq_real L hT, add_eq_left.mp h]
  rfl
lemma val_const (L : Layout S X) (c : K) [Nonempty X] :
    P.val L (fun _ => c) = logBot (v c) := by
  rw [show (fun _ : X => c) = c • fun _ => (1:K) from funext fun _ => (mul_one _).symm,
    P.val_smul, P.val_one, add_zero]
lemma entry_le_val (L : Layout S X) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ P.val L T := by
  have : Nonempty X := ⟨x⟩
  rw [← P.val_const L]
  exact P.val_pull_le T (L.local_const L x)
lemma val_pure_le_zero {L : Layout S X} {T : X → K}
    (hT : L.Pure T) (hi : ∀ x, v (T x) ≤ 1) :
    P.val L T ≤ 0 := by
  rw [← P.val_one (.subsingle S Unit)]
  exact P.val_le_of_pull_mul (L.local_const _ ()) hT hi (by simp)
lemma val_pure {L : Layout S X} {T : X → K} (hT : L.Pure T)
    (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val L T = logBot (v (T x)) := by
  refine le_antisymm ?_ (P.entry_le_val ..)
  have : Nonempty X := ⟨x⟩
  by_cases hz : T x = 0
  · have he : T = 0 := funext fun y =>
      v.eq_zero.mp (le_antisymm (by simpa [hz] using hx y) (v.nonneg _))
    exact (P.val_eq_bot.mpr he).le.trans bot_le
  rw [← P.val_const L]
  refine P.val_le_of_pull_mul L.local_id ((L.pure_const (T x)⁻¹).mul hT) ?_ ?_
  · intro y
    rw [map_mul, map_inv₀]
    exact (inv_mul_le_iff₀ (v.pos hz)).mpr (by simpa using hx y)
  · intro y
    exact (mul_inv_cancel_left₀ hz _).symm
lemma val_delta [DecidableEq X] (L : Layout S X) (x : X) :
    P.val L (fun y => if y = x then 1 else 0) = 0 := by
  refine (P.val_pure (Layout.pure_eq L.local_id (L.local_const L x)) x ?_).trans ?_
  · intro y; by_cases h : y = x <;> simp [h]
  · simp [logBot]
lemma val_atom (a : S) (T : X → K) (x : X)
    (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val (Layout.atom a X) T = logBot (v (T x)) :=
  P.val_pure (Layout.at_atom a T).pure x hx
lemma val_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) {T}
    (hT : T ≠ 0) :
    0 ≤ P.val L T := by
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := Function.ne_iff.mp hT
  apply le_trans _ (P.entry_le_val L T x)
  simp [trivAV_eq_one hx, logBot]
lemma real_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) (T) :
    0 ≤ P.real L T := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  exact WithBot.coe_le_coe.mp (show ((0 : ℝ) : WithBot ℝ) ≤ _ from
    (P.val_nonneg L h).trans (P.val_le_real L T))
end
lemma val_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) (T) :
    P.val (Layout.pi L) (tpi T) = ∑ i, P.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty]
    rw [show tpi T = fun _ => 1 from funext (fun x => Fintype.prod_empty _)]
    exact P.val_one _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← P.val_tmul]
  refine P.val_equiv (Equiv.piSplitAt i A)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)
lemma val_tpow [Finite X] (L : Layout S X) (T) (n : ℕ) :
    P.val (L.pow n) (tpow T n) = n • P.val L T := by
  simp [Layout.pow, tpow, val_tpi]
end FlexPrice
lemma tmul_ne_zero {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    tmul T U ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hU
  exact Function.ne_iff.mpr ⟨(x,y), mul_ne_zero hx hy⟩
lemma tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → K}
    (h : ∀ i, T i ≠ 0) : tpi T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.mp (h i)
  exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)⟩
lemma tpow_ne_zero {T : X → K} (hT : T ≠ 0) (n : ℕ) : tpow T n ≠ 0 :=
  tpi_ne_zero (fun _ => hT)
namespace FlexPrice
variable (P : FlexPrice S v)
lemma real_tmul [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T U} (hT : T ≠ 0) (hU : U ≠ 0) :
    P.real (L.prod M) (tmul T U) = P.real L T + P.real M U := by
  have h := P.val_tmul L M T U
  rwa [P.val_eq_real _ (tmul_ne_zero hT hU), P.val_eq_real _ hT, P.val_eq_real _ hU,
    ← WithBot.coe_add, WithBot.coe_eq_coe] at h
lemma real_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) {T : ∀ i, A i → K} (hT : ∀ i, T i ≠ 0) :
    P.real (Layout.pi L) (tpi T) = ∑ i, P.real (L i) (T i) := by
  apply WithBot.coe_eq_coe.mp
  rw [← P.val_eq_real _ (tpi_ne_zero hT), P.val_tpi, WithBot.coe_sum]
  exact Finset.sum_congr rfl (fun i _ => P.val_eq_real _ (hT i))
end FlexPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField
variable {K : Type} [Field K] [NumberField K]
namespace Price
public def archEu {X : Type} (v : InfinitePlace K) (T : X → K) : ℝ :=
  Real.sqrt (∑ᶠ x, v (T x) ^ 2)
public def arch {X : Type} (T : X → K) : ℝ :=
  ∑ v, (Place.inf v).weight * Real.log (archEu v T)
end Price
variable {A : Type} [Field A]
namespace ColdPrice
public structure Sample (H : ColdPrice A) (i : K →+* A) (t : ℝ) (v : FinPlace K) where
  av : AbsoluteValue A ℝ
  price : PlanePrice av
  av_map (x : K) : av (i x) = v.abv x ^ t
  upper {X : Type} [Finite X] (L : Layout Plane X) {T : X → A} (h : ∀ x, av (T x) ≤ 1) :
    price.val L T ≤ H.val L T
public def ProductFormulaAt (H : ColdPrice A) (i : K →+* A) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) {t : ℝ}, 0 < t →
    ∃ P : ∀ v : s, Sample H i t v,
      0 ≤ (∑ v : s, v.val.place.weight * ((P v).price.real L (i ∘ T) - H.real L (i ∘ T))) +
        t * Price.arch T
public def ProductFormula (H : ColdPrice A) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (i : F →+* A), ProductFormulaAt H i
end ColdPrice
public def Price.LocalProductFormula : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F], Complex.I ∈ F →
    ∃ H : ColdPrice F, H.ProductFormulaAt (RingHom.id F)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sample ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
open NumberField OAI.NumberTheory.Transcendence.Arith
variable {A K : Type} [Field A] [Field K] [NumberField K]
public def global (H : ColdPrice A) (i : K →+* A) : Pricing (𝓞 K) A :=
  H.pricing.comp (i.comp (algebraMap (𝓞 K) K))
variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {v : FinPlace K}
public def Sample.atWhole (p : H.Sample i t v) (ht : 0 ≤ t) : Pricing v.whole A where
  v := p.av
  price := p.price
  map := i.comp v.whole.subtype
  integral x := by
    rw [RingHom.comp_apply, p.av_map]
    exact Real.rpow_le_one (v.abv.nonneg _) (v.abv_whole_le_one x) ht
public def Sample.pricing (p : H.Sample i t v) (ht : 0 ≤ t) : Pricing (𝓞 K) A :=
  (p.atWhole ht).comp v.toWhole
end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Spec ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Filter
public def ColdPrice.height
    {K : Type} [Field K] [NumberField K] (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) (a : s → ℝ) {δ : ℝ}, 0 < δ →
    (∃ᶠ n : ℕ in atTop,
      ∀ v : s, ∃ Z, H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - δ)) ∧
        ∀ x, v.val.abv ((tpow T n - Z) x) ≤ Real.exp (n * a v)) →
    0 ≤ (∑ v : s, v.val.place.weight * a v) + Price.arch T
public def ColdPrice.tpUpper {K : Subfield ℂ} (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] {L : Layout Plane X} {T : X → K} {p : ℝ},
    TP L (K.subtype ∘ T) p → H.val L T ≤ ↑(p * Real.log 2)
public def Price.HeightInput : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
    ∃ H : ColdPrice K, H.height ∧ H.tpUpper
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Restrict ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {S K A X : Type} [Field K] [Field A] {W : Finset S → ℝ}
    {v : AbsoluteValue A ℝ} {w : AbsoluteValue K ℝ}
public def Price.restrict (P : Price W v) (i : K →+* A)
    (h : ∀ x, v (i x) = w x) : Price W w where
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  val L T := P.val L (i ∘ T)
  ultra x y := by
    simp only [← h, map_add]
    exact P.ultra _ _
  val_eq_bot := by simp [P.val_eq_bot, funext_iff]
  val_tmul L M T U := by
    rw [show i ∘ tmul T U = tmul (i ∘ T) (i ∘ U) from funext fun _ => map_mul i _ _,
      P.val_tmul]
  val_smul L c T := by
    rw [show i ∘ (c • T) = i c • (i ∘ T) from funext fun _ => map_mul i _ _,
      P.val_smul, h]
  mono_kernel hf hi hTU :=
    P.mono_kernel (hf.hom i) (fun a => (h _).le.trans (hi a)) (by simp [hTU])
  direct := by
    intro X I _ _ s L T hs hL hT
    rw [show i ∘ (∑ j, T j) = ∑ j, i ∘ T j from funext (by simp)]
    apply P.direct hs hL
    intro a ha j k x y e hx hy
    exact hT a ha j k x y e (by simpa using hx) (by simpa using hy)
public def ColdPrice.restrict (P : ColdPrice A) (i : K →+* A) : ColdPrice K where
  toPrice := P.toPrice.restrict i (by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [trivAV_eq_one ((map_ne_zero_iff i i.injective).mpr hx), trivAV_eq_one hx])
  hom L T _ ha := P.hom L (i ∘ T) ha
variable [Finite X]
lemma Price.restrict_val (P : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x)
    (L : Layout S X) (T) :
    (P.restrict i h).val L T = P.val L (i ∘ T) := rfl
lemma Price.restrict_real (P : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x)
    (L : Layout S X) (T) :
    (P.restrict i h).real L T = P.real L (i ∘ T) := rfl
lemma ColdPrice.restrict_val (P : ColdPrice A) (i : K →+* A)
    (L : Layout Plane X) (T) :
    (P.restrict i).val L T = P.val L (i ∘ T) := rfl
lemma ColdPrice.restrict_real (P : ColdPrice A) (i : K →+* A)
    (L : Layout Plane X) (T) :
    (P.restrict i).real L T = P.real L (i ∘ T) := rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
open OAI.NumberTheory.Transcendence Tensor Arith
variable {K A X : Type} [Field K] [NumberField K] [Field A] [Finite X]
lemma ProductFormulaAt.sample_nonempty {H : ColdPrice A} {i : K →+* A}
    (h : H.ProductFormulaAt i) {t : ℝ} (ht : 0 < t) (v : FinPlace K) :
    Nonempty (H.Sample i t v) := by
  classical
  obtain ⟨P, _⟩ := h (Layout.atom 0 Unit) (T := fun _ => 1)
    (fun e => one_ne_zero (congrFun e ())) (fun _ => isIntegral_one) {v} ht
  exact ⟨P ⟨v, Finset.mem_singleton_self v⟩⟩
lemma ProductFormulaAt.query {H : ColdPrice A} {i : K →+* A}
    (h : H.ProductFormulaAt i) (L : Layout Plane X) {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {I : Type} [Fintype I]
    {v : I → FinPlace K} (hv : Function.Injective v) {t : ℝ} (ht : 0 < t) :
    ∃ P : ∀ j, Sample H i t (v j),
      0 ≤ (∑ j, (v j).place.weight * ((P j).price.real L (i ∘ T) - H.real L (i ∘ T))) +
        t * Price.arch T := by
  classical
  let s := Finset.univ.image v
  obtain ⟨P, hP⟩ := h L hn hi s ht
  let e : I ≃ s := .ofBijective (fun j => ⟨v j, by simp [s]⟩) ⟨
    fun _ _ h => hv (congrArg Subtype.val h),
    by
      rintro ⟨_, hx⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j, rfl⟩⟩
  rw [← e.sum_comp] at hP
  exact ⟨fun j => P (e j), hP⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Function
@[simp] lemma expBot_bot : expBot ⊥ = 0 := rfl
@[simp] lemma expBot_coe (x : ℝ) : expBot x = Real.exp x := rfl
@[simp] lemma expBot_zero : expBot 0 = 1 := Real.exp_zero
lemma expBot_add (x y : WithBot ℝ) : expBot (x + y) = expBot x * expBot y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, Real.exp_add]
lemma expBot_sum {ι : Type*} (s : Finset ι) (f : ι → WithBot ℝ) :
    expBot (∑ i ∈ s, f i) = ∏ i ∈ s, expBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [expBot_add]
lemma expBot_strictMono : StrictMono expBot := by
  intro x y
  induction x <;> induction y <;> simp [Real.exp_pos]
lemma expBot_injective : Injective expBot := expBot_strictMono.injective
variable {x y : WithBot ℝ}
@[simp] lemma expBot_le_expBot : expBot x ≤ expBot y ↔ x ≤ y := expBot_strictMono.le_iff_le
@[simp] lemma expBot_lt_expBot : expBot x < expBot y ↔ x < y := expBot_strictMono.lt_iff_lt
@[simp] lemma expBot_eq_expBot : expBot x = expBot y ↔ x = y := expBot_injective.eq_iff
@[simp] lemma expBot_nonneg (x) : 0 ≤ expBot x := expBot_le_expBot.mpr (show ⊥ ≤ x from bot_le)
@[simp] lemma expBot_pos : 0 < expBot x ↔ x ≠ ⊥ := by
  rw [← expBot_bot, expBot_lt_expBot, bot_lt_iff_ne_bot]
@[simp] lemma expBot_eq_zero : expBot x = 0 ↔ x = ⊥ := by rw [← expBot_bot, expBot_eq_expBot]
variable {a b : ℝ}
@[simp] lemma logBot_zero : logBot 0 = ⊥ := by simp [logBot]
lemma logBot_of_ne_zero (ha : a ≠ 0) : logBot a = Real.log a := if_neg ha
@[simp] lemma logBot_eq_bot : logBot a = ⊥ ↔ a = 0 := by simp [logBot]
@[simp] lemma logBot_one : logBot 1 = 0 := by simp [logBot]
@[simp] lemma logBot_exp (a : ℝ) : logBot (Real.exp a) = a := by simp [logBot]
@[simp] lemma logBot_expBot (x) : logBot (expBot x) = x := by induction x <;> simp
lemma expBot_logBot (ha : 0 ≤ a) : expBot (logBot a) = a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rw [logBot_of_ne_zero h.ne', expBot_coe, Real.exp_log h]
lemma logBot_le_logBot (ha : 0 ≤ a) (hb : 0 ≤ b) : logBot a ≤ logBot b ↔ a ≤ b := by
  rw [← expBot_le_expBot, expBot_logBot ha, expBot_logBot hb]
lemma logBot_mono (ha : 0 ≤ a) (hab : a ≤ b) : logBot a ≤ logBot b :=
  (logBot_le_logBot ha (ha.trans hab)).mpr hab
lemma logBot_mul (a b : ℝ) : logBot (a * b) = logBot a + logBot b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp [logBot, ha, hb, Real.log_mul ha hb]
lemma logBot_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    logBot (∏ i ∈ s, f i) = ∑ i ∈ s, logBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [logBot_mul]
@[simp] lemma scaleBot_bot (a) : scaleBot a ⊥ = ⊥ := rfl
@[local simp] lemma scaleBot_coe (a b : ℝ) : scaleBot a b = ↑(a * b) := rfl
@[simp] lemma scaleBot_eq_bot : scaleBot a x = ⊥ ↔ x = ⊥ := by
  induction x <;> simp [-WithBot.coe_mul]
@[simp] lemma scaleBot_one (x) : scaleBot 1 x = x := by induction x <;> simp
@[simp] lemma scaleBot_zero (a) : scaleBot a 0 = 0 := by simpa using scaleBot_coe a 0
lemma scaleBot_add (a x y) : scaleBot a (x + y) = scaleBot a x + scaleBot a y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, -WithBot.coe_mul, mul_add]
lemma scaleBot_scaleBot (a b x) : scaleBot a (scaleBot b x) = scaleBot (a * b) x := by
  induction x <;> simp [-WithBot.coe_mul, mul_assoc]
lemma scaleBot_sum {ι : Type*} (s : Finset ι) (a) (f : ι → WithBot ℝ) :
    scaleBot a (∑ i ∈ s, f i) = ∑ i ∈ s, scaleBot a (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [scaleBot_add]
lemma scaleBot_injective (ha : a ≠ 0) : Injective (scaleBot a) :=
  WithBot.map_injective (mul_right_injective₀ ha)
lemma scaleBot_mono (ha : 0 ≤ a) : Monotone (scaleBot a) := by
  intro x y
  induction x <;> induction y <;> simp [-WithBot.coe_mul]
  exact fun h => mul_le_mul_of_nonneg_left h ha
lemma scaleBot_strictMono (ha : 0 < a) : StrictMono (scaleBot a) :=
  (scaleBot_mono ha.le).strictMono_of_injective (scaleBot_injective ha.ne')
lemma scaleBot_le_scaleBot (ha : 0 < a) : scaleBot a x ≤ scaleBot a y ↔ x ≤ y :=
  (scaleBot_strictMono ha).le_iff_le
variable {I J : Type*} [Fintype I] [Fintype J] {w : ℝ}
lemma soft_zero (c : I → WithBot ℝ) : soft 0 c = Finset.univ.sup c := if_pos rfl
lemma expBot_soft (hw : w ≠ 0) (c : I → WithBot ℝ) :
    expBot (scaleBot w⁻¹ (soft w c)) = ∑ i, expBot (scaleBot w⁻¹ (c i)) := by
  rw [soft, if_neg hw, scaleBot_scaleBot, inv_mul_cancel₀ hw, scaleBot_one, expBot_logBot]
  exact Finset.sum_nonneg (fun _ _ => expBot_nonneg _)
@[simp] lemma soft_eq_bot {c : I → WithBot ℝ} : soft w c = ⊥ ↔ ∀ i, c i = ⊥ := by
  by_cases h : w = 0
  · simp [h, soft_zero, Finset.sup_eq_bot_iff]
  rw [soft, if_neg h, scaleBot_eq_bot, logBot_eq_bot,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => expBot_nonneg _)]
  simp
@[simp] lemma soft_bot (w : ℝ) : soft w (fun _ : I => ⊥) = ⊥ := by simp
@[simp] lemma soft_empty [IsEmpty I] (w : ℝ) (c : I → WithBot ℝ) : soft w c = ⊥ := by simp
lemma soft_equiv (w : ℝ) (e : I ≃ J) (c : J → WithBot ℝ) :
    soft w (fun i => c (e i)) = soft w c := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    simpa [Function.comp_def] using (Finset.sup_map Finset.univ e.toEmbedding c).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, expBot_soft h]
  exact e.sum_comp (fun i => expBot (scaleBot w⁻¹ (c i)))
lemma soft_add_const (w : ℝ) (c : I → WithBot ℝ) (x : WithBot ℝ) :
    soft w (fun i => c i + x) = soft w c + x := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    exact (Finset.apply_sup_eq_sup_comp (· + x)
      (show Monotone (· + x) from fun _ _ h => add_le_add_left h x).map_sup (by simp)).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, scaleBot_add, expBot_add, expBot_soft h]
  simp_rw [scaleBot_add, expBot_add, Finset.sum_mul]
lemma soft_const [Nonempty I] (w : ℝ) (x : WithBot ℝ) :
    soft w (fun _ : I => x) = x + ↑(w * Real.log (Fintype.card I)) := by
  by_cases h : w = 0
  · rw [h, soft_zero, Finset.sup_const Finset.univ_nonempty, zero_mul, WithBot.coe_zero, add_zero]
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, Finset.sum_const, Finset.card_univ, scaleBot_add, expBot_add,
      scaleBot_coe, inv_mul_cancel_left₀ h, expBot_coe, Real.exp_log (by positivity),
      nsmul_eq_mul, mul_comm]
lemma soft_mono (hw : 0 ≤ w) {c d : I → WithBot ℝ} (h : ∀ i, c i ≤ d i) :
    soft w c ≤ soft w d := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero, soft_zero]
    exact Finset.sup_mono_fun (fun i _ => h i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne',
      expBot_soft hp.ne']
  exact Finset.sum_le_sum (fun i _ =>
    expBot_le_expBot.mpr (scaleBot_mono (inv_nonneg.mpr hw) (h i)))
lemma le_soft (hw : 0 ≤ w) (c : I → WithBot ℝ) (i : I) : c i ≤ soft w c := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero]
    exact Finset.le_sup (Finset.mem_univ i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne']
  exact Finset.single_le_sum (f := fun j => expBot (scaleBot w⁻¹ (c j)))
    (fun j _ => expBot_nonneg _) (Finset.mem_univ i)
lemma soft_le_add_log_card (hw : 0 ≤ w) {c : I → WithBot ℝ} (h : ∀ i, c i ≤ x) :
    soft w c ≤ x + ↑(w * Real.log (Fintype.card I)) := by
  cases isEmpty_or_nonempty I
  · simp
  rw [← soft_const]
  exact soft_mono hw h
variable {K : I → Type*} [∀ i, Fintype (K i)]
lemma soft_sigma (w : ℝ) (c : (Σ i, K i) → WithBot ℝ) :
    soft w c = soft w (fun i => soft w (fun j => c ⟨i, j⟩)) := by
  by_cases h : w = 0
  · simp only [h, soft_zero]
    simpa using Finset.sup_sigma Finset.univ (fun _ => Finset.univ) c
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h]
  exact Fintype.sum_sigma _
lemma soft_fiberwise [DecidableEq J] (w : ℝ) (f : I → J) (c : I → WithBot ℝ) :
    soft w c = soft w (fun j => soft w (fun i : {i // f i = j} => c i)) := by
  rw [← soft_equiv w (Equiv.sigmaFiberEquiv f) c, soft_sigma]
  rfl
lemma sum_soft [DecidableEq I] (w : ℝ) (c : ∀ i : I, K i → WithBot ℝ) :
    ∑ i, soft w (c i) = soft w (fun f : ∀ i, K i => ∑ i, c i (f i)) := by
  by_cases h : w = 0
  ·
    simp only [h, soft_zero]
    apply le_antisymm
    · by_cases hn : ∀ i, Nonempty (K i)
      · choose f _ hf using fun i => Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (c i)
        simp_rw [hf]
        exact Finset.le_sup (f := fun f : ∀ i, K i => ∑ i, c i (f i)) (Finset.mem_univ f)
      · obtain ⟨i, hi⟩ := not_forall.mp hn
        have := not_nonempty_iff.mp hi
        exact le_trans (le_of_eq (WithBot.sum_eq_bot_iff.mpr ⟨i, Finset.mem_univ _, by simp⟩))
          bot_le
    · exact Finset.sup_le fun f _ =>
        Finset.sum_le_sum fun i _ => Finset.le_sup (Finset.mem_univ (f i))
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h, scaleBot_sum, expBot_sum, expBot_soft h]
  exact Fintype.prod_sum _
lemma nsmul_soft (n : ℕ) (w : ℝ) (c : I → WithBot ℝ) :
    n • soft w c = soft w (fun f : Fin n → I => ∑ i, c (f i)) := by
  simpa using sum_soft w (fun _ : Fin n => c)
private noncomputable def expIso : WithBot ℝ ≃o NNReal where
  toFun x := ⟨expBot x, expBot_nonneg x⟩
  invFun a := logBot a
  left_inv x := logBot_expBot x
  right_inv a := NNReal.eq (expBot_logBot a.2)
  map_rel_iff' := expBot_le_expBot
lemma continuous_expBot : Continuous expBot :=
  NNReal.continuous_coe.comp expIso.continuous
lemma continuous_logBot : Continuous logBot := by
  have habs : Continuous (fun x : ℝ => (⟨|x|, abs_nonneg _⟩ : NNReal)) :=
    continuous_id.abs.subtype_mk _
  refine (expIso.symm.continuous.comp habs).congr (fun x => ?_)
  change logBot |x| = logBot x
  simp [logBot]
lemma continuous_scaleBot (ha : 0 < a) : Continuous (scaleBot a) := by
  let e : WithBot ℝ ≃o WithBot ℝ :=
    { toFun := scaleBot a
      invFun := scaleBot a⁻¹
      left_inv := by
        intro x
        rw [scaleBot_scaleBot, inv_mul_cancel₀ ha.ne', scaleBot_one]
      right_inv := by
        intro x
        rw [scaleBot_scaleBot, mul_inv_cancel₀ ha.ne', scaleBot_one]
      map_rel_iff' := scaleBot_le_scaleBot ha }
  exact e.continuous
scoped instance : ContinuousAdd (WithBot ℝ) where
  continuous_add := by
    have h : Continuous (fun p : WithBot ℝ × WithBot ℝ => logBot (expBot p.1 * expBot p.2)) :=
      continuous_logBot.comp ((continuous_expBot.comp continuous_fst).mul (continuous_expBot.comp continuous_snd))
    simpa [← expBot_add] using h
lemma continuous_soft (hw : 0 ≤ w) : Continuous (soft (I := I) w) := by
  rcases hw.eq_or_lt with hz | hp
  · subst w
    unfold soft
    simp only [↓reduceIte]
    exact Continuous.finset_sup_apply fun i _ => continuous_apply i
  unfold soft
  simp only [if_neg hp.ne']
  exact (continuous_scaleBot hp).comp (continuous_logBot.comp (continuous_finsetSum _ fun i _ =>
    continuous_expBot.comp ((continuous_scaleBot (inv_pos.mpr hp)).comp (continuous_apply i))))
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Scale ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open MeasureTheory
open scoped Classical
lemma width_image_smul (s : Finset Plane) {a : ℝ} (ha : 0 ≤ a) :
    width (s.image (a • ·)) = a * width s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [width]
  rw [width, width, dif_pos hs, dif_pos (hs.image _), mul_left_comm a,
    ← integral_const_mul a]
  simp only [Finset.sup'_image, Finset.mul₀_sup' ha, Function.comp_def, real_inner_smul_right]
end OAI.NumberTheory.Transcendence.Tensor.Flat
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
lemma scaleBot_soft {I : Type*} [Fintype I] {a : ℝ} (ha : 0 < a)
    (w : ℝ) (c : I → WithBot ℝ) :
    scaleBot a (soft w c) = soft (a * w) (fun i => scaleBot a (c i)) := by
  by_cases hw : w = 0
  · rw [hw, mul_zero, soft_zero, soft_zero]
    exact Finset.apply_sup_eq_sup_comp _ (scaleBot_mono ha.le).map_sup (scaleBot_bot a)
  rw [soft, soft, if_neg hw, if_neg (mul_ne_zero ha.ne' hw), scaleBot_scaleBot]
  simp only [scaleBot_scaleBot, mul_inv_rev, inv_mul_cancel_right₀ ha.ne']
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {S K X Y I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Finite Y] [Fintype I] (P : Price W v)
    {L : Layout S X} {s : Finset S}
lemma direct_tags [DecidableEq Y] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {M : Layout S Y} (hM : M.supp ⊆ s)
    {f : I → Y} (hf : ∀ a ∈ s, ∀ i j, M.rel a (f i) (f j) → i = j)
    (T : I → X → K) :
    P.val (L.prod M) (∑ i, tmul (T i) (fun y => if y = f i then 1 else 0)) =
      soft (W s) (fun i => P.val L (T i)) := by
  rw [P.direct hs ((L.supp_prod M).trans (Set.union_subset hL hM))]
  · simp [P.val_tmul, P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rw [← hx.1, ← hy.1]
    exact h.2
lemma val_sum_le_soft (hs : s.Nonempty) (hL : L.supp ⊆ s) (T : I → X → K) :
    P.val L (∑ i, T i) ≤ soft (W s) (fun i => P.val L (T i)) := by
  let M := Layout.shared (Subtype.val : s → S) I
  let f (i : I) : s → I := fun _ => i
  have hM : M.supp ⊆ s :=
    (Layout.supp_pi _).trans (Set.iUnion_subset fun a =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr a.property))
  rw [← P.direct_tags hs hL hM (f := f) (fun a ha i j h => h ⟨a,ha⟩ rfl) T]
  refine (P.val_contract_le L M _).trans_eq' ?_
  congr 1
  funext x
  simp only [Finset.sum_apply, tmul_apply]
  rw [Finset.sum_comm]
  simp
lemma val_label_soft [DecidableEq X] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {f : I → X} (hf : ∀ a ∈ s, ∀ i j, L.rel a (f i) (f j) → i = j) :
    P.val L (∑ i, fun x => if x = f i then 1 else 0) =
      soft (W s) (fun _ : I => 0) := by
  rw [P.direct hs hL]
  · simp [P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rwa [← hx, ← hy]
lemma val_shared_soft [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Fintype X] :
    P.val (Layout.shared f X) (shared I X K) =
      soft (W (Finset.univ.image f)) (fun _ : X => 0) := by
  let g (x : X) : I → X := fun _ => x
  have hd : shared I X K = ∑ x, fun y => if y = g x then 1 else 0 := by
    funext y
    rw [Finset.sum_apply]
    let i : I := Classical.arbitrary I
    rw [Finset.sum_eq_single (y i)]
    · unfold shared
      have : (∀ i j, y i = y j) ↔ y = g (y i) :=
        ⟨fun h => funext (fun _ => h ..),
         fun h i j => (congrFun h i).trans (congrFun h j).symm⟩
      simp only [this]
    · exact fun x _ hx => if_neg (fun h => hx (congrFun h i).symm)
    · simp
  rw [hd]
  apply P.val_label_soft (Finset.univ_nonempty.image f)
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact fun _ _ h => h i rfl
lemma val_wire_soft [DecidableEq S] (a b : S) (X : Type) [Fintype X] :
    P.val (Layout.wire a b X) (wire X K) =
      soft (W {a,b}) (fun _ : X => 0) := by
  have hd : wire X K = ∑ x, fun y => if y = (x,x) then 1 else 0 := by
    funext ⟨y,z⟩
    simp [wire, ite_and, eq_comm]
  rw [hd]
  apply P.val_label_soft (by simp)
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp)))
  · intro c hc x y h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    exact hc.elim h.1 h.2
lemma val_shared [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.shared f X) (shared I X K) =
      ↑(W (Finset.univ.image f) * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_shared_soft, soft_const, zero_add, Nat.card_eq_fintype_card]
lemma val_wire [DecidableEq S] (a b : S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X K) =
      ↑(W {a,b} * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_wire_soft, soft_const, zero_add, Nat.card_eq_fintype_card]
lemma val_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, P.val L (T i) ≤ b) :
    P.val L (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) :=
  (P.val_sum_le_soft hs hL T).trans (soft_le_add_log_card (P.width_nonneg _ hs) h)
lemma exists_term [Nonempty I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → K) :
    ∃ i, P.val L (∑ j, T j) ≤ P.val L (T i) + ↑(W s * Real.log (Fintype.card I)) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => P.val L (T j)) Finset.univ_nonempty
  exact ⟨i,P.val_sum_le hs hL (fun j => hi j (Finset.mem_univ _))⟩
lemma exists_term_real (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : I → X → K} (hT : ∑ i, T i ≠ 0) :
    ∃ i, T i ≠ 0 ∧ P.real L (∑ j, T j) ≤ P.real L (T i) + W s * Real.log (Fintype.card I) := by
  have : Nonempty I := not_isEmpty_iff.mp fun _ => hT (by simp)
  obtain ⟨i, hi⟩ := P.exists_term hs hL T
  rw [P.val_eq_real _ hT] at hi
  have hn : T i ≠ 0 := fun h => by simp [h] at hi
  exact ⟨i, hn, by rwa [P.val_eq_real _ hn, ← WithBot.coe_add, WithBot.coe_le_coe] at hi⟩
lemma val_add_le (hs : s.Nonempty) (hL : L.supp ⊆ s) (T U : X → K) :
    P.val L (T + U) ≤ max (P.val L T) (P.val L U) + ↑(W s * Real.log 2) := by
  simpa [Fin.sum_univ_succ] using
    P.val_sum_le hs hL (T := ![T,U]) (b := max (P.val L T) (P.val L U))
      (by intro i; fin_cases i <;> simp)
lemma val_le_of_entry_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, logBot (v (T x)) ≤ b) :
    P.val L T ≤ b + ↑(W s * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  let E (x : X) := T x • fun y => if y = x then (1 : K) else 0
  have hsum : T = ∑ x, E x := funext fun y => by simp [E]
  rw [hsum, Nat.card_eq_fintype_card]
  refine P.val_sum_le hs hL (fun x => ?_)
  simpa [E, P.val_smul, P.val_delta] using h x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Restriction ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {S K A E : Type} [Field K] [Field A] {W : Finset S → ℝ}
    {v : AbsoluteValue A ℝ} {w : AbsoluteValue K ℝ} [Finite E]
lemma Price.restrict_cost (p : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x)
    (V : View S E) (T : E → K) :
    (p.restrict i h).cost V T = p.cost V (i ∘ T) := by
  simp only [cost, restrict_val, View.expand_hom]
lemma Price.restrict_center [Zero S] (p : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x)
    (V : View S E) :
    (p.restrict i h).center V = p.center V := by
  rw [center, center, restrict_cost, show i ∘ (1 : E → K) = 1 from funext fun _ => map_one i]
lemma ColdPrice.restrict_cost (p : ColdPrice A) (i : K →+* A)
    (V : View Plane E) (T : E → K) :
    (p.restrict i).cost V T = p.cost V (i ∘ T) := by
  simp only [ColdPrice.restrict, Price.restrict_cost]
lemma ColdPrice.restrict_center (p : ColdPrice A) (i : K →+* A)
    (V : View Plane E) :
    (p.restrict i).center V = p.center V := by
  simp only [ColdPrice.restrict, Price.restrict_center]
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor Graded
public structure Graded (K L X I : Type) where
  label : View Plane L
  row : X → Plane
  tap : I → Plane
  score : Deg X I →+ ℝ
  coeff : L → Deg X I → K
namespace Graded
theorem ext {K L X I : Type} {a b : Graded K L X I}
    (h1 : a.label = b.label) (h2 : a.row = b.row) (h3 : a.tap = b.tap)
    (h4 : a.score = b.score) (h5 : a.coeff = b.coeff) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact ⟨h1, h2, h3, h4, h5⟩
variable {K L X I : Type} (a : Graded K L X I)
public def sector [CommMonoid K] (n : ℕ) (d : Deg X I)
    (x : (Fin n → L) × Word n d) : K :=
  ∏ i, a.coeff (x.1 i) (x.2 i)
variable [Finite X] [Finite I]
public def degreeView : View Plane (Deg X I) :=
  let place (J : Type) [Finite J] (loc : J → Plane) : View Plane (J →₀ ℕ) :=
    (View.pi (fun j => View.atom (loc j) ℕ)).comap (fun f => f)
  (place X a.row).prod (place I a.tap)
@[simp] theorem degreeView_rel (s : Plane) (d e : Deg X I) :
    a.degreeView.rel s d e ↔
      (∀ x, s = a.row x → d.1 x = e.1 x) ∧
      (∀ i, s = a.tap i → d.2 i = e.2 i) := Iff.rfl
public def sectorView (n : ℕ) (d : Deg X I) : View Plane ((Fin n → L) × Word n d) :=
  (a.label.center.pow n).prod ((a.degreeView.pow n).comap Word.val)
variable [Finite L] [Field K] {v : AbsoluteValue K ℝ}
public def cost (p : PlanePrice v) (n : ℕ) (d : Deg X I) : WithBot ℝ :=
  p.cost (a.sectorView n d) (a.sector n d)
public def rate (p : PlanePrice v) (n : ℕ) (d : Deg X I) : ℝ :=
  ((a.cost p n d).unbotD 0 + a.score d) / n
public def pressure (p : PlanePrice v) : EReal :=
  ⨆ (n : ℕ) (_ : 0 < n) (d : Deg X I) (_ : a.sector n d ≠ 0), (a.rate p n d : EReal)
end Graded
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Press ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded
variable {R K L X : Type} [CommRing R] [Field K] (T : Bose R L X)
public def score (t : ℝ) : Deg X T.I →+ ℝ where
  toFun d :=
    (d.2.sum (fun i n => (n : ℝ) * (T.loc i).b) -
      d.1.sum (fun x n => (n : ℝ) * (T.row x).b)) / t
  map_zero' := by simp
  map_add' d e := by
    rw [Prod.fst_add, Prod.snd_add, Finsupp.sum_add_index', Finsupp.sum_add_index']
    · rw [← add_div]
      congr 1; abel
    all_goals simp [add_mul]
public def powers (d : T.I →₀ ℕ) : Signal R L X :=
  d.prod fun i n => T.tap i ^ n
public def graded (t : ℝ) (w : BoseWeight R L X) : Graded R L X T.I where
  label := T.label
  row x := (T.row x).site
  tap i := (T.loc i).site
  score := T.score t
  coeff l d := MvPowerSeries.coeff d.1 (w l * ↑(T.powers d.2 l))
public def press [Finite L] [Finite X] (P : Pricing R K) (t : ℝ)
    (w : BoseWeight K L X := 1) : EReal :=
  ((T.map P.map).graded t w).pressure P.price
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X : Type} [CommRing R]
public def Bose.paired (T : Bose R L X) (A J B : Pair) : Bose R L (X ⊕ Bool) :=
  (T.addRows (fun i => cond i B A)).addTap J (Signal.var (.inr false))
namespace LocalData
open Filter
variable {K : Type} [Field K] {p : ℕ}
public def Rel (D : LocalData R K p) (f g : Pricing R K → ℝ → EReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
    ∀ P H, D.Admissible t P H → f P t ≤ g H t + ε
public def Balanced [Finite X] [Finite L] (D : LocalData R K p)
    (T : Bose R L X) (w : BoseWeight K L X) : Prop :=
  D.Rel (fun P t => T.press P t w) (fun H t => T.press H t w)
public def pairedWeight [Finite X] [CharZero K] (D : LocalData R K p)
    (w : BoseWeight K L X) : BoseWeight K L (X ⊕ Bool) :=
  BoseWeight.rename Sum.inl w *
    D.phase 0 (-Signal.var (.inr false) * Signal.var (.inr true))
end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
public class PairedLaw : Prop where
  cancel {R K L X : Type} [CommRing R] [Field K] [CharZero K]
    [Finite X] [Finite L] {p : ℕ} [Fact p.Prime]
    {D : LocalData R K p} {T : Bose R L X} {w : BoseWeight K L X}
    {A J B : Pair} (hJ : J.b < A.b) (hB : -B.b < A.b) :
    D.Balanced (T.paired A J B) (D.pairedWeight w) → D.Balanced T w
namespace Rel
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} {D : LocalData R K p}
  {f g f' g' : Pricing R K → ℝ → EReal}
lemma of_le (h : ∀ t P H, D.Admissible t P H → f P t ≤ g H t) : D.Rel f g :=
  fun _ he => Filter.Eventually.of_forall fun t P H ha =>
    (h t P H ha).trans (le_add_of_nonneg_right (EReal.coe_nonneg.mpr he.le))
lemma mono (h : D.Rel f g)
    (hl : ∀ t P H, D.Admissible t P H → f' P t ≤ f P t)
    (hr : ∀ t P H, D.Admissible t P H → g H t ≤ g' H t) :
    D.Rel f' g' := by
  intro ε he
  filter_upwards [h ε he] with t ht P H ha
  exact (hl t P H ha).trans ((ht P H ha).trans (add_le_add_left (hr t P H ha) _))
lemma sub (h : D.Rel f g) (d : ℝ → ℝ) :
    D.Rel (fun P t => f P t - d t) (fun H t => g H t - d t) := by
  intro ε he
  filter_upwards [h ε he] with t ht P H ha
  simp only [sub_eq_add_neg]
  rw [add_right_comm]
  exact add_le_add_left (ht P H ha) _
end Rel
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public def Mask.dummy (M : Mask) (t : ℝ) : ℝ :=
  ∫ x, M.dummyProfile x ∂bose t
namespace Bose
variable {R K L X α : Type} [CommRing R] [Field K] [Finite L] [Finite X]
public def normPress [Finite α] (T : Bose R L X) (P : Pricing R K) (t : ℝ)
    (M : α → Mask) (z : α → Signal R L X)
    (w : BoseWeight K L X := 1) : EReal :=
  (T.masks M z).press P t (BoseWeight.rename Sum.inl w) -
    (↑(∑ᶠ i, (M i).dummy t) : EReal)
lemma normPress_eq [Fintype α] (T : Bose R L X) (P : Pricing R K) (t : ℝ)
    (M : α → Mask) (z : α → Signal R L X) (w : BoseWeight K L X) :
    T.normPress P t M z w =
      (T.masks M z).press P t (BoseWeight.rename Sum.inl w) -
        (↑(∑ i, (M i).dummy t) : EReal) := by
  rw [normPress, finsum_eq_sum_of_fintype]
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {R K L α : Type} [CommRing R] [Field K] [Finite α]
public abbrev View.maskBose (V : View Plane L) (M : α → Mask) (x : α → L → R) :=
  (Bose.empty R V).masks M (fun i => Signal.C (x i))
public def Pricing.maskPrice [Finite L] (P : Pricing R K) (t : ℝ) (V : View Plane L)
    (M : α → Mask) (x : α → L → R) : ℝ :=
  ((Bose.empty R V).normPress P t M (fun i => Signal.C (x i))).toReal
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open Filter
public abbrev barFilter : Filter ℝ := (Ultrafilter.of atTop : Ultrafilter ℝ)
lemma barFilter_le : barFilter ≤ atTop := Ultrafilter.of_le _
lemma barFilter_pos : ∀ᶠ t in barFilter, 0 < t :=
  (eventually_gt_atTop 0).filter_mono barFilter_le
namespace Sensors
open OAI.NumberTheory.Transcendence.Tensor
variable {R L A : Type} (S : Sensors R L)
public def dummy (t : ℝ) : ℝ := ∑ i, (S.masks i).dummy t
variable [CommRing R] (V : View Plane L)
public abbrev bose := V.maskBose S.masks S.z
variable [Finite L] [Field A] (P : Pricing R A)
public def price (t : ℝ) : ℝ := P.maskPrice t V S.masks S.z
public def bar : ℝ := limUnder barFilter (S.price V P)
end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Statement ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
open NumberField OAI.NumberTheory.Transcendence.Tensor
public class Law : Prop where
  extract (K : Type) [Field K] [NumberField K]
    (w C ε : ℝ) (hw : 0 ≤ w) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∀ {A : Type} [Field A] (H : ColdPrice A) (i : K →+* A)
        (Q : DigitPrime K) (J : ColdPrice (ZMod Q.q)),
      IsReduction (H.global i) Q.res J →
      ∀ (p : ℕ) [Fact p.Prime] (ρ : 𝓞 K →+* ZMod p) (J' : ColdPrice (ZMod p)),
      IsReduction (H.global i) ρ J' →
      (m : ℝ) ^ 2 ≤ Real.log p →
      ∀ {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {n : ℕ}
        (V : View Plane E) (lows : ι → Low Q E) (z : Fin n → E → 𝓞 K)
        (S : Sensors (𝓞 K) E),
      (∀ a, S.Covers (lows a).x Q.q (lows a).v) →
      (∀ j, S.CoversSmall (z j) p (1 / 100) C) →
      (∀ j e, WidthLE (z j e) (w * m)) →
      J.center (V.withFinal lows z) ≤ S.bar V (H.global i) + n * ε
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Eligible ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real NumberField Primes OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
variable {K L : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
public def Eligible (s : Scale q P) (g : Gal(K/ℚ)) (V : View Plane L)
    (S : Sensors (𝓞 K) L) (z : L → 𝓞 K) : Prop :=
  ∀ T : Sensors (𝓞 K) L, (∀ ⦃w t⦄, S.Has w t → T.Has w t) →
    ∃ ρ > 0, ∀ v : FinPlace K, IsFrob v g → s.m < v.resPrime.val →
      ∀ x > (0 : ℝ), x * v.resPrime.val ∈ s.core.carrier →
        ((T.map v.toWhole).bose V).VTag v.resPrime.val s.m (v.toWhole ∘ z)
          (fun f => ∀ y : Plane, 0 < y 0 → |log (y 0) - log x| ≤ ρ → 3 / 4 * y 0 ≤ f y)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Law ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
open Filter Topology OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith NumberField Real
public def Charged {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L]
    (S : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A)
    (U : ℝ) : Prop :=
  ∃ h R d : S.I → ℝ, (∀ j, 0 ≤ h j) ∧ (∀ j, 0 ≤ R j) ∧
    (∀ j l, WidthLE (S.z j l) (h j)) ∧
    (∀ j, (S.tent j).ValidCut (d j)) ∧
    ∀ (T : Sensors (𝓞 K) L) (a : ℝ), 0 ≤ a →
      (S ++ T).bar V P - (S.lower (fun j => a * (h j + R j)) ++ T).bar V P ≤
      a * (U - 4 * ∑ j, exp (-R j) / d j)
public class Law : Prop where
  tendsto {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
      (S : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    Tendsto (S.price V P) barFilter (𝓝 (S.bar V P))
  mono {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
      (V : View Plane L) (P : Pricing R A) {S T : Sensors R L}
      (h : ∀ j, (∀ x, (S.tent j).W x ≤ 0) ∨ ∃ t, T.Has (S.z j) t ∧
        ∀ x, (S.tent j).W x ≤ max (t.W x) 0) :
    S.bar V P ≤ T.bar V P
  convex {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
      (S T : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    ConvexOn ℝ (Set.Ici 0) (fun r => (S ++ T.lower (fun _ => r)).bar V P)
  exists_charged {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L] [Nonempty L]
      (S : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A) :
    ∃ U, 0 ≤ U ∧ S.Charged V P U
  pf {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L] [Nonempty L]
      {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
      {V : View Plane L} {S T : Sensors (𝓞 K) L} {U h R M c : ℝ}
      {d : T.I → ℝ} {D : Finset (FinPlace K)} {B : D → ℝ}
      (old : S.Charged V (H.global i) U)
      (hh : 0 ≤ h) (hR : 0 ≤ R)
      (hw : ∀ j l, WidthLE (T.z j l) h)
      (cut : ∀ j, (T.tent j).ValidCut (d j))
      (hm : M = ∑ v : D, v.val.place.weight)
      (hM : 0 < M) (hc : 0 < c)
      (hb : ∀ ε > 0, ∀ᶠ t in barFilter,
        ∀ (v : D) (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
          (S ++ T).price V (p.pricing ht) t ≤ B v + ε) :
    M * (S ++ T.lower (fun _ => c / M * (h + R))).bar V (H.global i) ≤
      (∑ v : D, v.val.place.weight * B v) + c * (U + 4 * ∑ j, exp (-R) / d j)
variable [Law] {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
  (S : Sensors R L)
lemma bar_append_mono (V : View Plane L) (P : Pricing R A) {T T' : Sensors R L}
    (h : ∀ j, (∀ x, (T.tent j).W x ≤ 0) ∨ ∃ t, T'.Has (T.z j) t ∧
      ∀ x, (T.tent j).W x ≤ max (t.W x) 0) :
    (S ++ T).bar V P ≤ (S ++ T').bar V P := by
  apply Law.mono
  rintro (j | j)
  · exact .inr ⟨_, (S.has j).inl _, fun _ => le_max_left ..⟩
  rcases h j with h | ⟨_, h, h'⟩
  · exact .inl h
  · exact .inr ⟨_, h.inr _, h'⟩
lemma bar_append_le (V : View Plane L) (P : Pricing R A) {T : Sensors R L}
    (h : ∀ j x, (T.tent j).W x ≤ 0) :
    (S ++ T).bar V P ≤ S.bar V P := by
  apply Law.mono
  rintro (j | j)
  · exact .inr ⟨_, S.has j, fun _ => le_max_left ..⟩
  · exact .inl (h j)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Statement ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes
public def Gains {K L : Type} [Field K] [NumberField K]
    (S : Sensors (𝓞 K) L) (V : View Plane L) (z : L → 𝓞 K) (t : Tent)
    (d u goal : ℝ) : Prop :=
  ∃ ρ, 0 < ρ ∧ ∃ δ, 0 < δ ∧
    ∀ s ∈ Set.Icc d u,
    ∃ (D : Finset (FinPlace K)) (n : FinPlace K → ℕ),
      goal ≤ (∑ v ∈ D, v.place.weight * (n v * dLog v.resPrime)) ∧
      ∀ v ∈ D, n v ≤ v.resPrime.val ∧
        ((S.map v.toWhole).bose V).VTag v.resPrime.val (n v) (v.toWhole ∘ z)
          (fun g => ∀ P : Plane, P 0 ∈ Set.Icc d u → |Real.log (P 0) - Real.log s| ≤ ρ →
            t.W (P 0) + δ ≤ g P)
public class Law : Prop where
  activation {K A L : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
      [Finite L] [Nonempty L] {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
      {V : View Plane L} {S T : Sensors (𝓞 K) L} {U h r peak : ℝ} {d u : T.I → ℝ}
      (old : S.Charged V (H.global i) U)
      (hU : 0 ≤ U) (hh : 0 ≤ h) (hr : 0 < r) (hp : 0 < peak)
      (hw : ∀ j l, WidthLE (T.z j l) h)
      (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
      (gain : ∀ j, Gains S V (T.z j) (T.tent j) (d j) (u j) (h + r)) :
    (r / 2) * ((S ++ T).bar V (H.global i) - S.bar V (H.global i)) ≤
      peak * (U + 4 * Real.exp (-(r / 2)) * ∑ j, 1 / d j)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Statement ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open Real NumberField Primes OAI.NumberTheory.Transcendence.Tensor
public def Law : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (_ : Chebotarev K)
    (q : ℕ) (P : ScaleParams) (C : ℝ),
  ∃ D > 0, ∀ᶠ s in Scale.large q P,
    ∀ h : Gal(K/ℚ), s.Excess h →
    ∀ ell : ℕ, 1 < ell → log ell ≤ 2 * (s.m : ℝ) ^ 2 →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A), H.ProductFormulaAt i →
    ∀ {L : Type} [Finite L] [Nonempty L] {n : ℕ} [NeZero n]
      (V : View Plane L) (z : Fin n → L → 𝓞 K) (S : Sensors (𝓞 K) L),
      0 ≤ height s (Module.finrank ℚ K) C →
      (∀ j l, WidthLE (z j l) (height s (Module.finrank ℚ K) C)) →
      S.Charged V (H.global i) (n * budget s) →
      (∀ j, Eligible s h⁻¹ V S (z j)) →
      ∃ T : Sensors (𝓞 K) L,
        (∀ ⦃w t⦄, S.Has w t → T.Has w t) ∧
        (∀ j, T.CoversSmall (z j) ell (1 / 100) D) ∧
        T.bar V (H.global i) ≤ S.bar V (H.global i) + 3 * n
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Statement ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
open Primes NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)
public def Law : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (sa : ScaleParams) (C : ℕ),
    ∀ᶠ s in Scale.large Q.q sa,
    ∀ {A : Type} [Field A] (P : Pricing (𝓞 K) A)
      {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {n : ℕ}
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ S : Sensors (𝓞 K) E,
        S.bar V P ≤ P.price.center V + charge lows + n ∧
        S.Charged V P (n * ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 60)) ∧
        (∀ i, S.Covers (lows i).x Q.q (lows i).v) ∧
        (∀ (h : Gal(K/ℚ)) (j : Fin n), High.Eligible s h⁻¹ V S (h • y j))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Law ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
public def TagCover {R K L X : Type} [CommRing R] [Field K] {p : ℕ}
    (D : LocalData R K p) (T : Bose R L X) (z : Signal R L X)
    (f g : PL) : Prop :=
  ∃ α : Type, Finite α ∧
    ∃ (n : α → ℕ) (l : α → PL) (δ : α → ℝ),
      (∀ a, n a ≤ p ∧ T.Tag p (n a) z (l a) ∧ 0 < δ a) ∧
      (∀ P, max 0 (g P) < f P → ∃ a,
        f P ≤ max 0 (g P) + n a * D.beta ∧ f P + δ a ≤ l a P)
public class EnvelopeLaw : Prop where
  compare {R K L X ι : Type} [CommRing R] [Field K] [CharZero K]
    [Finite L] [Finite X] [Finite ι] {p : ℕ} [Fact p.Prime]
    (D : LocalData R K p) (T : Bose R L X)
    (plus minus : ι → Mask) (z : ι → Signal R L X)
    (hz : ∀ i, T.Taps (z i) 0) (h0 : ∀ i, (plus i).profile 0 < 0)
    (hc : ∀ i, D.TagCover T (z i) (plus i).profile (minus i).profile) :
    D.Rel (fun P t => T.normPress P t plus z) (fun H t => T.normPress H t minus z)
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
variable {K L X I : Type} (a : Graded K L X I)
    {n : ℕ} {d : Deg X I}
theorem sector_apply [CommMonoid K] (z : (Fin n → L) × Word n d) :
    a.sector n d z = ∏ i, a.coeff (z.1 i) (z.2 i) := rfl
theorem sector_map {K' : Type} [CommMonoid K] [CommMonoid K']
    {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (b : Graded K' L X I) (φ : F)
    (h : ∀ l d, b.coeff l d = φ (a.coeff l d))
    (z : (Fin n → L) × Word n d) :
    b.sector n d z = φ (a.sector n d z) := by
  simp only [sector_apply, h, map_prod]
variable [Finite X] [Finite I]
theorem degreeView_separates : a.degreeView.Separates := by
  intro d e h
  exact Prod.ext (Finsupp.ext fun x => (h (a.row x)).1 x rfl)
    (Finsupp.ext fun i => (h (a.tap i)).2 i rfl)
theorem sectorView_separates (n : ℕ) (d : Deg X I) :
    (a.sectorView n d).Separates := by
  intro x y h
  exact Prod.ext
    (funext fun i => ((h 0).1 i).2 rfl)
    (Word.ext fun i => a.degreeView_separates (fun s => (h s).2 i))
variable [Field K] [Finite L] {v : AbsoluteValue K ℝ}
theorem pressure_le {p : PlanePrice v} {e : EReal}
    (h : ∀ n, 0 < n → ∀ d, a.sector n d ≠ 0 → (a.rate p n d : EReal) ≤ e) :
    a.pressure p ≤ e := by
  simpa only [pressure, iSup_le_iff] using h
theorem lt_pressure_iff {p : PlanePrice v} {e : EReal} :
    e < a.pressure p ↔
    ∃ n : ℕ, 0 < n ∧ ∃ d : Deg X I, a.sector n d ≠ 0 ∧ e < a.rate p n d := by
  simp only [pressure, lt_iSup_iff, exists_prop]
theorem rate_le_pressure (p : PlanePrice v) (hn : 0 < n) (h : a.sector n d ≠ 0) :
    (a.rate p n d : EReal) ≤ a.pressure p := by
  exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le d (le_iSup_of_le h le_rfl)))
theorem pressure_eq_bot (p : PlanePrice v) :
    a.pressure p = ⊥ ↔ a.coeff = 0 := by
  constructor
  · intro h
    funext l d
    have hs : a.sector 1 d = 0 := by
      by_contra hne
      have := a.rate_le_pressure p (by decide) hne
      rw [h, le_bot_iff] at this
      exact EReal.coe_ne_bot _ this
    simpa [sector_apply] using congrFun hs (fun _ => l, ⟨fun _ => d, by simp⟩)
  · intro h
    apply le_bot_iff.mp
    apply pressure_le
    intro n hn d hs
    exfalso
    apply hs
    funext z
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) (by rw [h]; rfl)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Law ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {K : Type}
public def split {X I Y J : Type} : Deg (X ⊕ Y) (I ⊕ J) ≃+ Deg X I × Deg Y J :=
  (AddEquiv.prodCongr Finsupp.sumFinsuppAddEquivProdFinsupp
    Finsupp.sumFinsuppAddEquivProdFinsupp).trans (.prodProdProdComm ..)
public def prod {L X I L' Y J : Type} [Mul K] (a : Graded K L X I) (b : Graded K L' Y J) :
    Graded K (L × L') (X ⊕ Y) (I ⊕ J) where
  label := a.label.prod b.label
  row := Sum.elim a.row b.row
  tap := Sum.elim a.tap b.tap
  score := (a.score.coprod b.score).comp split.toAddMonoidHom
  coeff l d := a.coeff l.1 (split d).1 * b.coeff l.2 (split d).2
variable [Field K] {v : AbsoluteValue K ℝ}
public structure Laws (p : PlanePrice v) : Prop where
  prod {L X I L' Y J} [Finite L] [Finite X] [Finite I] [Finite L'] [Finite Y] [Finite J]
    (a : Graded K L X I) (b : Graded K L' Y J) :
    (a.prod b).pressure p = a.pressure p + b.pressure p
  finite {L X I} [Finite L] [Finite X] [Finite I] [Subsingleton (Deg X I)]
      (a : Graded K L X I) (h : a.coeff ≠ 0) :
    a.pressure p = ((p.cost a.label.center (fun l => a.coeff l 0)).unbotD 0 : ℝ)
  reindex {L X I L' Y J} [Finite L] [Finite X] [Finite I] [Finite L'] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L' Y J)
      (f : L ≃ L') (g : Deg X I ≃+ Deg Y J)
      (hl : a.label.center = b.label.center.comap f)
      (hg : a.degreeView = b.degreeView.comap g)
      (hcoeff : ∀ l d, a.coeff l d = b.coeff (f l) (g d))
      (hscore : ∀ d, a.score d = b.score (g d)) :
    a.pressure p = b.pressure p
  label {L X I} [Finite L] [Finite X] [Finite I]
      (a : Graded K L X I) (B : View Plane L) (h : B.center ≤ a.label.center) :
    ({ a with label := B }).pressure p ≤ a.pressure p
  face {L X I} [Finite L] [Finite X] [Finite I]
      (a : Graded K L X I)
      (w : Deg X I →+ ℝ) (hw : ∀ l d, a.coeff l d ≠ 0 → 0 ≤ w d) :
    ({ a with coeff := fun l d => if w d = 0 then a.coeff l d else 0 }).pressure p
      ≤ a.pressure p
  diagonal {L X I Y J} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L Y J)
      (r : Deg Y J ≃+ Deg X I)
      (u : Deg X I → K)
      (hu : a.degreeView.Pure u)
      (hr : b.degreeView = a.degreeView.comap r)
      (hl : b.label.center ≤ a.label.center)
      (hcoeff : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
      {η : ℝ}
      (hscore : ∀ e, u (r e) ≠ 0 →
        b.score e + Real.log (v (u (r e))) ≤ a.score (r e) + η) :
    b.pressure p ≤ a.pressure p + η
  kernel {L X I Y J} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L Y J)
      {R : Type} [CommSemiring R] (φ : R →+* K) (hv : ∀ x, v (φ x) ≤ 1)
      (U : L → Deg X I → Deg Y J → R)
      (hl : b.label.center ≤ a.label.center)
      (hp : (a.label.center.prod (a.degreeView.prod b.degreeView)).Pure
        (fun z => U z.1 z.2.1 z.2.2))
      (hfin : ∀ l e, (Function.support (fun d => a.coeff l d * φ (U l d e))).Finite)
      (hcoeff : ∀ l e, b.coeff l e = ∑ᶠ d, a.coeff l d * φ (U l d e))
      {η : ℝ}
      (hscore : ∀ l d e, a.coeff l d * φ (U l d e) ≠ 0 → b.score e ≤ a.score d + η) :
    b.pressure p ≤ a.pressure p + η
  kernel_copy {L X I L' Y J} [Finite L] [Finite X] [Finite I] [Finite L'] [Finite Y] [Finite J]
      (a : Graded K L X I) (b : Graded K L' Y J)
      {R : Type} [CommSemiring R] (φ : R →+* K) (hv : ∀ x, v (φ x) ≤ 1)
      (f : L → L') (B : View Plane L')
      (hf : B.comap f ≤ a.label.center)
      {Q : Type} (s : Plane) (g : L' → Q)
      (hl : b.label.center ≤ B ⊔ View.copy s g)
      (U : L → Deg X I → Deg Y J → Q → R)
      (hp : (a.label.center.prod (a.degreeView.prod (b.degreeView.prod (View.atom s Q)))).Pure
        (fun z => U z.1 z.2.1 z.2.2.1 z.2.2.2))
      (hfin : ∀ l e j, (Function.support (fun d => a.coeff l d * φ (U l d e j))).Finite)
      (hcoeff : ∀ l' e j, (if g l' = j then b.coeff l' e else 0) =
        ∑ᶠ l : {l // f l = l'}, ∑ᶠ d, a.coeff l d * φ (U l d e j))
      {η : ℝ}
      (hscore : ∀ l d e j, a.coeff l d * φ (U l d e j) ≠ 0 → b.score e ≤ a.score d + η) :
    b.pressure p ≤ a.pressure p + η
  convex {L X I} [Finite L] [Finite X] [Finite I]
      (a b c : Graded K L X I)
      (hc₁ : c.coeff = a.coeff)
      (hc₂ : c.coeff = b.coeff)
      (hl₁ : c.label = a.label)
      (hl₂ : c.label = b.label)
      {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
      (hr : ∀ x, c.row x = s • a.row x + t • b.row x)
      (ha : ∀ i, c.tap i = s • a.tap i + t • b.tap i)
      (hscore : ∀ d, c.score d ≤ s * a.score d + t * b.score d) :
    c.pressure p ≤ s * a.pressure p + t * b.pressure p
  translate {L X I} [Finite L] [Finite X] [Finite I] [Subsingleton L]
      (a : Graded K L X I) (c : Plane) :
    ({ a with row := fun x => a.row x + c, tap := fun i => a.tap i + c }).pressure p =
      a.pressure p
  wire {L X I} [Finite L] [Finite X] [Finite I] [Subsingleton L] [Nonempty L]
      [Subsingleton X] [Subsingleton I]
      (a : Graded K L X I) (x : X) (i : I)
      (hcoeff : ∀ l d, a.coeff l d = if d.1 x = d.2 i then 1 else 0)
      {b : ℝ} (hb : b < 0)
      (hscore : ∀ d : Deg X I, d.1 x = d.2 i → a.score d = b * d.1 x) :
    a.pressure p =
      (‖a.tap i - a.row x‖ * Real.log (1 / (1 - Real.exp (b / ‖a.tap i - a.row x‖))) : ℝ)
public class Law : Prop where
  press {K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v) : Laws p
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Law ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor
public structure LawAt {R K : Type} [CommRing R] [Field K] (P : Pricing R K) (t : ℝ) : Prop where
  press_empty {L : Type} [Finite L] [Nonempty L] (V : View Plane L) :
    (empty R V).press P t = ↑(P.price.center V)
  press_comap {L L' X : Type} [Finite L] [Finite L'] [Finite X]
      (T : Bose R L X) (e : L' ≃ L) (w : BoseWeight K L X) :
    (T.comap e).press P t (BoseWeight.comap e w) = T.press P t w
  press_prod {L L' X Y : Type} [Finite L] [Finite L'] [Finite X] [Finite Y]
      (T : Bose R L X) (U : Bose R L' Y) (w : BoseWeight K L X) (u : BoseWeight K L' Y) :
    (T.prod U).press P t (BoseWeight.prod w u) = T.press P t w + U.press P t u
  press_addRows {L X Y : Type} [Finite L] [Finite X] [Finite Y]
      (T : Bose R L X) (r : Y → Pair) (w : BoseWeight K L X) :
    (T.addRows r).press P t (BoseWeight.rename Sum.inl w) = T.press P t w
  press_mono {L X Y : Type} [Finite L] [Finite X] [Finite Y]
      {T : Bose R L X} {U : Bose R L Y} {f : X → Y} (h : T.Embeds U f)
      (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t (BoseWeight.rename f w)
  press_convex {L X : Type} [Finite L] [Finite X]
      (T : Bose R L X) (r₁ r₂ : X → Pair) (a₁ a₂ : T.I → Pair)
      {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
      (w : BoseWeight K L X) :
    (T.place (u • r₁ + v • r₂) (u • a₁ + v • a₂)).press P t w ≤
      (u : EReal) * (T.place r₁ a₁).press P t w + (v : EReal) * (T.place r₂ a₂).press P t w
  shift_le {L X Y : Type} [Finite L] [Finite X] [Finite Y]
      (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)
      (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
      (hzero : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0)
      (w : BoseWeight K L (X ⊕ Y)) :
    (T.shift z).press P t (BoseWeight.shift (fun y => Signal.map P.map (z y)) w) ≤
      T.press P t w
  model_translate {X I : Type} [Fintype X] [Finite I]
      (r : X → Pair) (a : I → Pair) (A : I → X → R) (s : Pair) :
    (model (fun x => r x + s) (fun i => a i + s) A).press P t =
      (model r a A).press P t
  affine_lower {L X Y I : Type} [Finite L] [Finite X] [Fintype Y] [Finite I]
      (T : Bose R L X) (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
      (z : I → Signal R L X) (w : BoseWeight K L X) :
    T.press P t w + (model r a A).press P t ≤
      ((T.addRows r).addTaps a (fun i =>
        Signal.lin (A i) (fun y => Signal.var (.inr y)) +
        Signal.rename Sum.inl (z i))).press P t (BoseWeight.rename Sum.inl w)
  increment {L X Y I J : Type} [Finite L] [Finite X] [Fintype Y] [Finite I] [Finite J]
      (T : Bose R L X) (r : Y → Pair) (a : I → Pair) (b : J → Pair)
      (A : I → Y → R) (B : J → Y → R)
      (z : Y → Signal R L X) (hr : ∀ y, T.Taps (z y) (r y))
      (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i))
      (w : BoseWeight K L X) :
    (T.addTaps b (fun j => Signal.lin (B j) z)).press P t w + (model r a A).press P t ≤
      T.press P t w +
        ((model r a A).addTaps b (fun j => Signal.lin (B j) Signal.var)).press P t
  wire (r a : Pair) (h : a.b < r.b) :
    (model (fun _ : Unit => r) (fun _ : Unit => a) (fun _ _ => 1)).press P t =
      (‖a.site - r.site‖ *
        Real.log (1 / (1 - Real.exp ((a.b - r.b) / t / ‖a.site - r.site‖))) : ℝ)
public class Law : Prop extends Graded.Law where
  at_scale {R K : Type} [CommRing R] [Field K] (P : Pricing R K) {t : ℝ} (ht : 0 < t) :
    LawAt P t
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public class Mask.Law : Prop extends toBoseLaw : Bose.Law where
  lower {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
    (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (w : BoseWeight K L X) (M : Mask) (z : Signal R L X) :
    T.press P t w + (M.dummy t : EReal) ≤
      (T.mask M z).press P t (BoseWeight.rename Sum.inl w)
  upper {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
    (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (w : BoseWeight K L X) (M : Mask) {z : Signal R L X} {g : PL}
    (hr : T.Read z g) (hg : M.profile 0 < g 0) :
    (T.mask M z).press P t (BoseWeight.rename Sum.inl w) ≤
      T.press P t w + (M.dummy t : EReal) +
        (↑(∫ x, (M.profile x - g x)⁺ ∂bose t) : EReal)
  tap {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
    (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (w : BoseWeight K L X) (a : Pair) {z : Signal R L X} {g : PL}
    (hr : T.Read z g) (ha : a.b < g 0) :
    (T.addTap a z).press P t w ≤
      T.press P t w + (↑(∫ x, (a x - g x)⁺ ∂bose t) : EReal)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical
namespace Cap
public abbrev μ := stdGaussian Plane
lemma integ (x : Plane) : Integrable (fun g => ⟪x, g⟫) μ :=
  IsGaussian.integrable_dual μ (InnerProductSpace.toDual ℝ _ x)
lemma marginal (x : Plane) :
    μ.map (fun g => ⟪x, g⟫) = gaussianReal 0 (‖x‖^2).toNNReal := by
  simpa only [LinearIsometryEquiv.norm_map, variance_dual_stdGaussian, integral_strongDual_stdGaussian] using!
    (IsGaussian.map_eq_gaussianReal (μ := stdGaussian Plane)
      (InnerProductSpace.toDual ℝ _ x))
lemma abs_projection (x : Plane) :
    √(2 * Real.pi) * (∫ g, |⟪x, g⟫| ∂μ) = 2 * ‖x‖ := by
  have h : μ.map (fun g => ⟪x, g⟫) = (gaussianReal 0 1).map (fun t => ‖x‖ * t) := by
    rw [marginal, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rw [← integral_map (φ := fun g => ⟪x, g⟫) (f := fun t => |t|) (by fun_prop) (by fun_prop), h,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul, abs_norm, integral_const_mul]
  rw [mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]
lemma projection_ae {x : Plane} (hx : x ≠ 0) : ∀ᵐ g ∂μ, ⟪x, g⟫ ≠ 0 := by
  have h : (‖x‖^2).toNNReal ≠ 0 := by positivity
  have := nullSingletonClass_gaussianReal (μ := 0) h
  refine (ae_map_iff (f := fun g => ⟪x, g⟫) (p := (· ≠ 0))
    (by fun_prop) (measurableSet_singleton _).compl).mp ?_
  rw [marginal, ae_iff]
  simp
variable {s : Finset Plane}
public def support (s : Finset Plane) (g : Plane) :=
  if h : s.Nonempty then s.sup' h (fun x => ⟪x, g⟫) else 0
lemma width_eq (s : Finset Plane) :
    width s = √(2 * Real.pi) * ∫ g, support s g ∂μ := by
  by_cases h : s.Nonempty
  · simp only [width, support, dif_pos h]
    exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun g =>
      congrArg _ (funext (fun x => real_inner_comm ..))))
  · simp [width, support, h]
lemma support_one (x g : Plane) : support {x} g = ⟪x, g⟫ := by simp [support]
lemma ins (hs : s.Nonempty) (x g : Plane) :
    support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dif_pos (Finset.insert_nonempty ..), Finset.sup'_insert hs,
    support, dif_pos hs]
lemma le_support {x : Plane} (hx : x ∈ s) (g : Plane) : ⟪x, g⟫ ≤ support s g := by
  rw [support, dif_pos ⟨x, hx⟩]
  exact Finset.le_sup' (fun x => ⟪x, g⟫) hx
lemma integrable (s : Finset Plane) : Integrable (support s) μ := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [show support ∅ = (fun _ => 0) from funext (fun _ => by simp [support])]
    exact integrable_zero ..
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp_rw [show support {x} = _ from funext (support_one x)]; exact integ x
  | cons x s h hs ih =>
    rw [Finset.cons_eq_insert, funext (ins hs x)]
    exact (integ x).sup ih
lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|) / 2 := by
  grind [abs_eq_max_neg]
lemma width_triangle (a b c : Plane) :
    width {a, b, c} = perim3 a b c := by
  let s : Finset Plane := {a, b, c}
  have eq (g : Plane) : support s g + support s (-g) =
      (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2 := by
    simp [s, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
      support_one, inner_sub_left, range_three]
  have hμ : MeasurePreserving (fun g => -g) μ μ :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hi := (integrable s).aestronglyMeasurable
  have hn : Integrable (fun g => support s (-g)) μ :=
    (hμ.integrable_comp hi).mpr (integrable s)
  have hm : (∫ g, support s (-g) ∂μ) = ∫ g, support s g ∂μ := by
    rw [← integral_map hμ.measurable.aemeasurable (f := support s)
      (by rwa [hμ.map_eq]), hμ.map_eq]
  have heq := integral_congr_ae (μ := μ) (.of_forall eq)
  have hab : Integrable (fun g => |⟪a-b, g⟫| + |⟪b-c, g⟫|) μ :=
    (integ _).abs.add (integ _).abs
  rw [integral_add (integrable _) hn, hm, integral_div,
    integral_add hab (integ _).abs,
    integral_add (integ _).abs (integ _).abs] at heq
  have hlin := congrArg (√(2 * Real.pi) * ·) heq
  change width s = _
  rw [width_eq, perim3, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith only [hlin, abs_projection (a-b), abs_projection (b-c), abs_projection (c-a)]
lemma width_pair (a b : Plane) : width {a, b} = dist a b := by
  simpa [perim3, dist_comm b a] using width_triangle a b b
lemma far (hs : s.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ z : Plane, (∀ x ∈ s, ‖x‖ < ‖z‖) ∧
      width (insert (-z) (insert z s)) ≤ dist (-z) z + ε := by
  obtain ⟨u, hu⟩ := exists_ne (0 : Plane)
  let z (r : ℝ) := r • u
  let D (r : ℝ) (g : Plane) :=
    support (insert (-(z r)) (insert (z r) s)) g - support {-(z r), z r} g
  have hd (r : ℝ) (g : Plane) :
      D r g = max 0 (support s g - |r * ⟪u, g⟫|) := by
    unfold D
    rw [ins (Finset.insert_nonempty ..), ins hs, ins (Finset.singleton_nonempty _),
      support_one, inner_neg_left, real_inner_smul_left]
    grind [abs_eq_max_neg]
  have lim : Tendsto (fun r => ∫ g, D r g ∂μ) atTop (𝓝 0) := by
    rw [← show (∫ _g : Plane, (0:ℝ) ∂μ) = 0 from integral_zero ..]
    refine tendsto_integral_filter_of_dominated_convergence (fun g => |support s g|) ?_ ?_
      (integrable s).abs ?_
    · exact .of_forall (fun _ => ((integrable _).sub (integrable _)).aestronglyMeasurable)
    · refine .of_forall fun r => .of_forall fun g => ?_
      rw [hd, Real.norm_eq_abs, abs_of_nonneg (le_max_left ..)]
      exact max_le (abs_nonneg _) ((sub_le_self _ (abs_nonneg _)).trans (le_abs_self _))
    · filter_upwards [projection_ae hu] with g hg
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (support s g / |⟪u, g⟫|)] with r hr
      rw [hd, abs_mul, max_eq_left]
      exact sub_nonpos.mpr ((div_le_iff₀ (abs_pos.mpr hg)).mp (hr.trans (le_abs_self _)))
  have ev := lim.const_mul (√(2 * Real.pi))
  rw [mul_zero] at ev
  obtain ⟨r, hsmall, hr⟩ := ((ev.eventually (ge_mem_nhds he)).and
    (eventually_gt_atTop (s.sup' hs norm / ‖u‖))).exists
  refine ⟨z r, fun x hx => (Finset.le_sup' norm hx).trans_lt ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hu)).mp (hr.trans_le (le_abs_self _))
  rw [← width_pair, width_eq, width_eq, ← sub_le_iff_le_add', ← mul_sub,
    ← integral_sub (integrable _) (integrable _)]
  exact hsmall
public structure Frame (s : Finset Plane) where
  h : Plane → ℝ
  y : Plane → ℝ
  repr (g : Plane) : ∃ r q k : ℝ, ∀ v : Plane, ⟪v, g⟫ = r * h v + q * y v + k
  x : ℝ → Plane
  hx (t) : h (x t) = t
  yx (t) : y (x t) = 0
  start : ℝ
  contact : x start ∈ s
  above (v) : v ∈ s → 0 ≤ y v
  nearest (v) : v ∈ s → y v = 0 → h v ≤ start
public def orth (z : Plane) : Plane := !₂[-(z 1), z 0]
lemma projection (v g z : Plane) :
    ⟪v, g⟫ * ‖z‖^2 = ⟪z, g⟫ * ⟪v, z⟫ + ⟪orth z, g⟫ * ⟪v, orth z⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, orth, Fin.sum_univ_two, Real.inner_apply]
  simp
  ring
lemma frame {z : Plane} (hs : s.Nonempty) (hz : z ∉ s)
    (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) : ∃ k : Frame s, k.start < 0 ∧ k.x 0 = z := by
  let h (v : Plane) := ⟪v-z, z⟫
  let j (v : Plane) := ⟪v-z, orth z⟫
  have hn (v) (hv : v ∈ s) : h v < 0 := by
    have hne : v-z ≠ 0 := fun g => hz (sub_eq_zero.mp g ▸ hv)
    have hpos : 0 < ‖v-z‖^2 := by positivity
    unfold h
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [norm_sub_sq_real] at hpos
    linarith only [hpos, pow_le_pow_left₀ (norm_nonneg v) (hm _ hv) 2]
  obtain ⟨u, hu, hslope⟩ := Finset.exists_min_image s (fun v => j v / -h v) hs
  let m := j u / -h u
  let y (v) := j v - m * (-h v)
  have hu0 : y u = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (neg_ne_zero.mpr (hn u hu).ne)).symm
  obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image (s.filter (fun v => y v = 0)) h
    ⟨u, Finset.mem_filter.mpr ⟨hu, hu0⟩⟩
  obtain ⟨has, hya⟩ := Finset.mem_filter.mp ha
  have nz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro e; simpa [h, e] using hn a has)
  let x (t : ℝ) := (t / h a) • (a-z) + z
  have hx (t) : h (x t) = t := by
    unfold h x
    rw [add_sub_cancel_right, real_inner_smul_left]
    exact div_mul_cancel₀ _ (hn a has).ne
  have x0 : x 0 = z := by simp [x]
  refine ⟨⟨h, y, ?_, x, hx, ?_, h a, ?_, ?_, ?_⟩, hn a has, x0⟩
  · intro g
    refine ⟨(⟪z, g⟫ - m * ⟪orth z, g⟫) / ‖z‖^2, ⟪orth z, g⟫ / ‖z‖^2, ⟪z, g⟫, fun v => ?_⟩
    unfold y j h
    have e := projection (v-z) g z
    rw [inner_sub_left] at e
    field_simp
    linarith only [e]
  · intro t
    have eq : y (x t) = t / h a * y a := by
      unfold y j h x
      rw [add_sub_cancel_right, real_inner_smul_left, real_inner_smul_left]
      ring
    rw [eq, hya, mul_zero]
  · simpa [x, (hn a has).ne]
  · exact fun v hv => sub_nonneg.mpr ((le_div_iff₀ (neg_pos.mpr (hn _ hv))).mp (hslope _ hv))
  · exact fun v hv e => ha' v (Finset.mem_filter.mpr ⟨hv, e⟩)
namespace Frame
variable (k : Frame s)
public def slope (b : Plane) (t : ℝ) := (k.h b - t) / k.y b
public def win (b : Plane) : Set ℝ :=
  {t | ∀ c ∈ s, 0 < k.y c → 0 < k.y b ∧ k.slope c t ≤ k.slope b t}
lemma closed_win (b : Plane) : IsClosed (k.win b) := by
  unfold win
  simp only [Set.ofPred_forall]
  refine isClosed_iInter (fun c => isClosed_iInter (fun _ => isClosed_iInter (fun _ => ?_)))
  by_cases h : 0 < k.y b
  · simp only [h, true_and]
    unfold slope
    exact isClosed_le (by fun_prop) (by fun_prop)
  · simp [h]
lemma cover (t : ℝ) : ∃ b ∈ s, t ∈ k.win b := by
  by_cases h : (s.filter (fun b => 0 < k.y b)).Nonempty
  · obtain ⟨b, hb, hw⟩ := Finset.exists_max_image _ (fun b => k.slope b t) h
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hb
    exact ⟨b, hs, fun c hc hg => ⟨hp, hw _ (Finset.mem_filter.mpr ⟨hc, hg⟩)⟩⟩
  · exact ⟨_, k.contact, fun c hc hg => (h ⟨c, Finset.mem_filter.mpr ⟨hc, hg⟩⟩).elim⟩
lemma max_diff {a b c m : ℝ} (hm : b ≤ m) (hc : a ≤ max c m)
    (h : a < c → b < c → m ≤ max a b) :
    max c m - max a m = max a (max b c) - max a b := by grind
lemma increment {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) (g : Plane) :
    support (insert (k.x u) s) g - support (insert (k.x t) s) g =
      support {k.x t, b, k.x u} g - support {k.x t, b} g := by
  have hs : s.Nonempty := ⟨_, hb⟩
  obtain ⟨r, q, p, hg⟩ := k.repr g
  have he (z) : ⟪k.x z, g⟫ = r * z + p := by rw [hg, k.hx, k.yx, mul_zero, add_zero]
  simp only [ins hs, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
    support_one]
  refine max_diff (le_support hb g) ?_ ?_
  · rcases le_total 0 r with hr|hr
    · rw [he, he]
      exact le_max_of_le_left (by gcongr)
    · refine le_max_of_le_right (le_trans ?_ (le_support k.contact g))
      rw [he, he]
      linarith only [mul_le_mul_of_nonpos_left ht hr]
  intro htu hbu
  have hr : 0 ≤ r := by
    rw [he, he] at htu
    by_contra! hr
    linarith only [htu, mul_le_mul_of_nonpos_left hu.le hr.le]
  rw [support, dif_pos hs]
  refine Finset.sup'_le _ _ (fun c hc => ?_)
  rcases (k.above c hc).eq_or_lt with hz|hp
  · refine le_max_of_le_left ?_
    rw [he, hg, ← hz]
    linarith only [mul_le_mul_of_nonneg_left ((k.nearest _ hc hz.symm).trans ht) hr]
  have hb' := (htb _ hc hp).1
  have proj {z : ℝ} (hz : z ∈ k.win b) :
      (⟪c, g⟫ - ⟪k.x z, g⟫) * k.y b ≤ (⟪b, g⟫ - ⟪k.x z, g⟫) * k.y c := by
    rw [he, hg, hg]
    linarith only [mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ hp hb').mp (hz _ hc hp).2) hr]
  rcases le_total ⟪b, g⟫ ⟪k.x t, g⟫ with h|h
  · refine le_max_of_le_left ((mul_le_mul_iff_left₀ hb').mp ?_)
    linarith only [proj htb, mul_le_mul_of_nonneg_right h hp.le]
  · refine le_max_of_le_right ((mul_le_mul_iff_left₀ hb').mp ?_)
    rcases le_total (k.y b) (k.y c) with h'|h'
    · linarith only [proj hub, mul_le_mul_of_nonpos_left h' (sub_nonpos.mpr hbu.le)]
    · linarith only [proj htb, mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr h)]
end Frame
public structure Step (s t : Finset Plane) (a b c : Plane) : Prop where
  left : a ∈ s
  right : b ∈ s
  fresh : c ∉ s
  ne : t.Nonempty
  sub : t ⊆ insert c s
  exact_gain : width t - width s = perim3 a b c - dist a b
public inductive Chain : Finset Plane → Finset Plane → ℕ → Prop where
  | refl (s n) : Chain s s n
  | cons {s t u a b c n} : Step s t a b c → Chain t u n → Chain s u (n + 1)
namespace Frame
variable (k : Frame s)
public def stage (t : ℝ) := insert (k.x t) s
lemma step {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) :
    Step (k.stage t) (k.stage u) (k.x t) b (k.x u) where
  left := Finset.mem_insert_self ..
  right := Finset.mem_insert_of_mem hb
  fresh := by
    intro h
    rcases Finset.mem_insert.mp h with he|hm
    · exact hu.ne' (by simpa only [k.hx] using congrArg k.h he)
    · have hn := k.nearest _ hm (k.yx _)
      rw [k.hx] at hn
      exact hu.not_ge (hn.trans ht)
  ne := Finset.insert_nonempty ..
  sub := Finset.insert_subset_insert _ (Finset.subset_insert ..)
  exact_gain := by
    rw [← width_triangle, ← width_pair]
    simp only [width_eq, ← mul_sub, ← integral_sub (integrable _) (integrable _)]
    exact congrArg _ (integral_congr_ae (.of_forall (k.increment ht hu hb htb hub)))
lemma chain {t r : ℝ} (ht : k.start ≤ t) (hr : t ≤ r)
    {F : Finset Plane} (hf : F ⊆ s)
    (hc : ∀ z ∈ Set.Ioc t r, ∃ b ∈ F, z ∈ k.win b) :
    Chain (k.stage t) (k.stage r) F.card := by
  induction F using Finset.strongInductionOn generalizing t with
  | _ F ih =>
    rcases hr.eq_or_lt with rfl|hlt
    · exact .refl ..
    have hfreq : ∃ᶠ z in 𝓝[>] t, ∃ b : F, z ∈ k.win b :=
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt)).frequently.mono fun z hz => by
        obtain ⟨b, hb, hz⟩ := hc z hz
        exact ⟨⟨b, hb⟩, hz⟩
    obtain ⟨⟨b, hb⟩, hfreq'⟩ := frequently_exists.mp hfreq
    have htb : t ∈ k.win b :=
      (k.closed_win b).mem_of_frequently_of_tendsto (f := id) hfreq'
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    obtain ⟨u, ⟨hu, hub⟩, hmax⟩ := (isCompact_Icc.inter_right (k.closed_win b)).exists_isGreatest
      ⟨t, ⟨le_rfl, hr⟩, htb⟩
    obtain ⟨z, hz, hzr⟩ := (hfreq'.and_eventually
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt))).exists
    have htu := hzr.1.trans_le (hmax ⟨⟨hzr.1.le, hzr.2⟩, hz⟩)
    rw [← Finset.card_erase_add_one hb]
    refine .cons (k.step ht htu (hf hb) htb hub)
      (ih _ (Finset.erase_ssubset hb) (ht.trans hu.1) hu.2
        ((Finset.erase_subset ..).trans hf) ?_)
    rintro y ⟨hy, hy'⟩
    obtain ⟨c, hc, hcy⟩ := hc y ⟨htu.trans hy, hy'⟩
    refine ⟨c, Finset.mem_erase.mpr ⟨?_, hc⟩, hcy⟩
    rintro rfl
    exact hy.not_ge (hmax ⟨⟨(htu.trans hy).le, hy'⟩, hcy⟩)
end Frame
theorem chain {z : Plane} (hs : s.Nonempty) (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) :
    Chain s (insert z s) s.card := by
  by_cases hz : z ∈ s
  · rw [Finset.insert_eq_of_mem hz]
    exact .refl ..
  obtain ⟨k, hk, e⟩ := frame hs hz hm
  simpa only [Frame.stage, Finset.insert_eq_of_mem k.contact, e] using
    k.chain le_rfl hk.le (F := s) (by rfl) (fun u _ => k.cover u)
end Cap
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
lemma exists_split {S X : Type} [Finite X] [Nonempty X] (L : Layout S X) (i : S) :
    ∃ (A Y : Type) (_ : Finite A) (_ : Finite Y) (_ : Nonempty A)
      (R : Layout S Y) (e : X ≃ A × Y), Nat.card (L.Leg i) = Nat.card A ∧ i ∉ R.supp ∧
      L = ((atom i A).prod R).comap e := by
  classical
  let R := pi fun j : {j // j ≠ i} => atom j.val (L.Leg j)
  let e := L.legEquiv.trans (Equiv.piSplitAt i _)
  refine ⟨_, _, inferInstance, ?_, inferInstance, R, e, rfl, ?_, ?_⟩
  · exact Finite.of_surjective (Prod.snd ∘ e) (Prod.snd_surjective.comp e.surjective)
  · rintro ⟨x,y,h⟩
    exact h fun j hij => (j.property hij.symm).elim
  · apply (local_equiv_iff _).mp
    exact Local.prod (L.at_coord i).local_atom (local_pi fun j => (L.at_coord j).local_atom)
lemma sum_log_card_leg {S X : Type} [Finite X] (L : Layout S X) :
    ∑ i ∈ L.finite_supp.toFinset, Real.log (Nat.card (L.Leg i)) = Real.log (Nat.card X) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    have : L.finite_supp.toFinset = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      let ⟨x, _⟩ := L.finite_supp.mem_toFinset.mp hi; isEmptyElim x
    simp [this]
  | inr h =>
    let e := L.legEquivOn L.finite_supp.toFinset (by simp)
    rw [← Finset.sum_attach, Finset.attach_eq_univ, Nat.card_congr e,
      Nat.card_pi, Nat.cast_prod, Real.log_prod]
    · rfl
    intro i _
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
lemma map_const {S I X : Type} (L : Layout S X) (a : I) :
    L.map (fun _ => a) = atom a X := by
  apply Layout.ext; intro b x y
  exact ⟨fun h e => L.separate fun s => h s e.symm,
    fun h _ e => by rw [h e.symm]; exact L.refl ..⟩
end OAI.NumberTheory.Transcendence.Tensor.Layout
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor
open Layout (atom)
variable {S I K X Y : Type} [Field K] [Finite X] [Finite Y]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v)
private lemma via_wire (L : Layout S Y) (T : X × Y → K) (a b : S) :
    p.val ((atom b X).prod L) T ≤
      p.val ((atom a X).prod L) T + p.val (Layout.wire a b X) (wire X K) := by
  classical
  cases nonempty_fintype X
  rw [← p.val_tmul]
  exact p.val_le_of_pull_contract (atom a X)
    (fun q => ((q.2,q.1.2),(q.2,q.1.1))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.2,h.1.2⟩,h.2,h.1.1⟩) (Layout.pure_const ..) (by simp)
    (fun _ => by simp [wire])
lemma real_on_comap (L : Layout S X) (e : Y ≃ X) (T : Y → K) :
    p.real (L.comap e) T = p.real L (T ∘ e.symm) := by
  simpa [Function.comp_def] using p.real_comap L (T ∘ e.symm) e
private lemma log_card_nonneg (X : Type) : 0 ≤ Real.log (Nat.card X) := by
  by_cases h : Nat.card X = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
section general
variable [DecidableEq S]
lemma move_leg_left (L : Layout S Y) (T : X × Y → K) (a b : S) :
    |p.real ((atom a X).prod L) T - p.real ((atom b X).prod L) T| ≤
      W {a,b} * Real.log (Nat.card X) := by
  by_cases hT : T = 0
  · rw [hT, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose.1⟩
  have h (c d : S) :
      p.real ((atom d X).prod L) T - p.real ((atom c X).prod L) T ≤
      W {c,d} * Real.log (Nat.card X) := by
    rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hT,
      ← p.val_eq_real _ hT, ← p.val_wire]
    exact p.via_wire L T c d
  exact abs_sub_le_iff.mpr ⟨by rw [Finset.pair_comm]; exact h .., h ..⟩
lemma move_leg (L : Layout S X) (T : X × Y → K) (a b : S) :
    |p.real (L.prod (atom a Y)) T - p.real (L.prod (atom b Y)) T| ≤
      W {a,b} * Real.log (Nat.card Y) := by
  have h c : L.prod (atom c Y) = ((atom c Y).prod L).comap (Equiv.prodComm ..) := by
    apply Layout.ext; intro _ _ _; exact and_comm
  rw [h, p.real_on_comap, h, p.real_on_comap]
  exact p.move_leg_left ..
lemma move_one (L : Layout I X) (T : X → K) (f g : I → S) (i : I)
    (h : ∀ j ≠ i, f j = g j) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      W {f i,g i} * Real.log (Nat.card (L.Leg i)) := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
    rw [show T = 0 from funext fun x => isEmptyElim x, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
  | inr hX =>
    obtain ⟨A,Y,_,_,_,R,e,hA,hR,hL⟩ := L.exists_split i
    rw [hA, hL]
    have hfg : R.map f = R.map g :=
      R.map_congr fun j hj => h j (ne_of_mem_of_not_mem hj hR)
    simp only [Layout.map_comap, Layout.map_prod, Layout.map_atom, p.real_on_comap, hfg]
    exact p.move_leg_left ..
lemma move_on (L : Layout I X) (T : X → K) (f g : I → S) (s : Finset I)
    (h : ∀ i ∈ L.supp, i ∉ s → f i = g i) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ s, W {f i,g i} * Real.log (Nat.card (L.Leg i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [L.map_congr (fun i hi => h i hi (by simp)), sub_self, abs_zero, Finset.sum_empty]
  | @insert i s hi ih =>
    let k := Function.update f i (g i)
    have ki : k i = g i := Function.update_self ..
    have ko : ∀ j ≠ i, f j = k j := fun _ h => (Function.update_of_ne h ..).symm
    have h' : ∀ j ∈ L.supp, j ∉ s → k j = g j := by
      intro j hj hn
      obtain rfl|hne := eq_or_ne j i
      · exact ki
      rw [← ko _ hne]
      exact h _ hj (by simpa [hne])
    rw [Finset.sum_insert hi]
    refine (abs_sub_le _ (p.real (L.map k) T) _).trans (add_le_add ?_ ?_)
    · rw [← ki]; exact p.move_one L T f k i ko
    · exact (ih k h').trans_eq (Finset.sum_congr rfl fun j hj =>
        by rw [← ko _ (ne_of_mem_of_not_mem hj hi)])
lemma move (L : Layout I X) (T : X → K) (f g : I → S) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ L.finite_supp.toFinset, W {f i,g i} * Real.log (Nat.card (L.Leg i)) :=
  p.move_on L T f g _ fun _ hi hn =>
    (hn (L.finite_supp.mem_toFinset.mpr hi)).elim
lemma move_le (L : Layout I X) (T : X → K) (f g : I → S)
    {d : ℝ} (hd : ∀ i ∈ L.supp, W {f i,g i} ≤ d) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤ d * Real.log (Nat.card X) := by
  rw [← L.sum_log_card_leg, Finset.mul_sum]
  exact (p.move ..).trans <| Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hd i (by simpa using hi)) (log_card_nonneg _)
end general
lemma continuous_real_map (p : PlanePrice v) (L : Layout I X) (T : X → K) :
    Continuous fun f => p.real (L.map f) T := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro g
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun f => p.move L T f g) ?_
  simp only [Flat.Cap.width_pair]
  have h : Continuous fun f : I → Plane =>
      ∑ i ∈ L.finite_supp.toFinset, dist (f i) (g i) * Real.log (Nat.card (L.Leg i)) := by
    fun_prop
  simpa using h.tendsto g
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Split ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open OAI.NumberTheory.Transcendence.Tensor Real
open Layout (atom)
open scoped Classical
variable {S K A B R Y : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
  (p : Price W v)
variable [Fintype A] [Fintype B] [Finite R] [Finite Y]
  {T : A × Y → K} {U : (A × Y) × (R × R) → K}
lemma diagram (L : Layout S Y) (x z : S) {f g : A → R → B → K}
    (hf : ∀ i s k, v (f i s k) ≤ 1) (hg : ∀ j t k, v (g j t k) ≤ 1)
    (h : ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)) :
    p.val (((atom x A).prod L).prod (Layout.wire x z R)) U ≤
      p.val ((atom z A).prod L) T + p.val (Layout.wire x z B) (wire B K) := by
  rw [← p.val_tmul]
  refine p.val_le_of_pull_contract ((atom z A).prod (Layout.wire x z B))
    (fun q => ((q.2.1,q.1.1.2),q.2.2))
    (fun q => f q.1.1.1 q.1.2.1 q.2.2.1 * g q.2.1 q.1.2.2 q.2.2.2)
    (fun _ _ _ h => ⟨⟨h.2.1,h.1.1.2⟩,h.2.2⟩)
    (Layout.Pure.mul (Layout.At.pure (s := x) ?_) (Layout.At.pure (s := z) ?_)) ?_ ?_
  · intro q q' e; dsimp only
    rw [e.1.1.1 rfl, e.1.2.1 rfl, e.2.2.1 rfl]
  · intro q q' e; dsimp only
    rw [e.2.1 rfl, e.1.2.2 rfl, e.2.2.2 rfl]
  · intro q
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (hf ..)).trans (hg ..)
  · rintro ⟨⟨i,y⟩,s,t⟩
    simp [h, Fintype.sum_prod_type, wire, Finset.mul_sum]
variable {X : Type} [Finite X]
lemma val_flipWire (L : Layout S X) (a b : S) (V : X × R × R → K) :
    p.val (L.prod (Layout.wire a b R)) (flipWire V) =
      p.val (L.prod (Layout.wire b a R)) V :=
  p.val_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..))
    (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩) (fun _ => rfl)
lemma real_flipWire (L : Layout S X) (a b : S) (V : X × R × R → K) :
    p.real (L.prod (Layout.wire a b R)) (flipWire V) =
      p.real (L.prod (Layout.wire b a R)) V := by
  simp only [FlexPrice.real, val_flipWire]
variable [DecidableEq S]
include p in
private lemma self (a : S) : W {a,a} = 0 := by simpa using p.width_singleton a
lemma move_wire (L : Layout S X) (V : X × R × R → K) (a b x z : S) :
    p.real (L.prod (Layout.wire a b R)) V ≤
      p.real (L.prod (Layout.wire x z R)) V + (W {a,x} + W {z,b}) * log (Nat.card R) := by
  have h (x z b : S) (V : X × R × R → K) :
      p.real (L.prod (Layout.wire x b R)) V - p.real (L.prod (Layout.wire x z R)) V
      ≤ W {b,z} * log (Nat.card R) := by
    have ha c : L.prod (Layout.wire x c R) =
        ((L.prod (atom x R)).prod (atom c R)).comap (Equiv.prodAssoc ..).symm := by
      apply Layout.ext; intro _ _ _; exact and_assoc.symm
    rw [ha, ha, p.real_on_comap, p.real_on_comap]
    exact (le_abs_self _).trans (p.move_leg ..)
  have h' := h b x a (flipWire V)
  rw [real_flipWire, real_flipWire] at h'
  rw [Finset.pair_comm z b]
  linarith only [h', h x z b V]
variable {a b : S} {c : ℝ}
lemma HasCut.pull (L : Layout S Y) (hT : T ≠ 0) (hU : U ≠ 0)
    (hc : HasCut v T U (W {a,b}) c) {x : S} {t : ℝ} (ht : t ≤ 1)
    (hx : Between (fun a b => W {a,b}) a b x t) :
    let bill := p.real (((atom x A).prod L).prod (Layout.wire a b R)) U
      - W {a,b} * log (Nat.card R)
    bill ≤ p.real ((atom x A).prod L) T ∧
      bill ≤ p.real ((atom b A).prod L) T + (1-t) * c := by
  obtain ⟨B,_,_,f,g,hf,hg,hB,h⟩ := hc
  have key (z : S) :
      p.real (((atom x A).prod L).prod (Layout.wire a b R)) U ≤
        p.real ((atom z A).prod L) T + W {x,z} * log (Nat.card B)
          + (W {a,x} + W {z,b}) * log (Nat.card R) := by
    refine (move_wire p _ U a b x z).trans (add_le_add ?_ le_rfl)
    rw [← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hU,
      ← p.val_eq_real _ hT, ← p.val_wire]
    exact diagram p _ _ _ hf hg h
  dsimp only
  dsimp [Between] at hx
  constructor
  · have := key x
    rw [self p, hx.1, hx.2] at this
    linarith only [this]
  · have := key b
    rw [hx.1, hx.2, self p] at this
    linarith only [this, mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ht)]
variable {M : Type}
open Function
public noncomputable def placed (L : Layout (S ⊕ M) X) (z : M → S) :=
  L.map (Sum.elim id z)
public def Billable (f : (M → S) → ℝ) : Prop :=
  ∃ (X : Type) (_ : Finite X) (L : Layout (S ⊕ M) X) (T : X → K) (k r : ℝ),
    0 < k ∧ ∀ z, p.val (placed L z) T = ↑(k * f z + r)
variable {f : (M → S) → ℝ} {i : M} {L : Layout (S ⊕ M) Y}
  {k r ε : ℝ} {z₀ : M → S}
omit [DecidableEq S] [Finite Y] in
lemma placed_update (hi : Sum.inr i ∉ L.supp) (z : M → S) (b : S) :
    placed L (update z i b) = placed L z := by
  refine L.map_congr ?_
  rintro (x|j) hj
  · rfl
  · exact update_of_ne (fun (h : j = i) => hi (h ▸ hj)) ..
lemma HasCut.expensive (hk : 0 < k) (hT : T ≠ 0) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r)
    (hc : HasCut v T U (W {a,b}) (k*c))
    (he : ↑(k * (f z₀ - ε) + r + W {a,b} * log (Nat.card R)) ≤
      p.val (((atom (z₀ i) A).prod (placed L z₀)).prod (Layout.wire a b R)) U) :
    ∃ g, Billable p g ∧ f z₀ ≤ g z₀ + ε ∧ Pull (fun x y => W {x,y}) i a b c f g := by
  have hU : U ≠ 0 := fun h => (WithBot.bot_lt_coe _).not_ge
    (he.trans_eq (p.val_eq_bot.mpr h))
  let L' (z : M → S) := ((atom (z i) A).prod (placed L z)).prod (Layout.wire a b R)
  let r' := r + W {a,b} * log (Nat.card R)
  let g z := (p.real (L' z) U - r') / k
  have hg z : p.real (L' z) U = k * g z + r' :=
    (sub_eq_iff_eq_add).mp (mul_div_cancel₀ _ hk.ne').symm
  refine ⟨g, ?_, ?_, ?_⟩
  · refine ⟨_, inferInstance,
      ((atom (.inr i) A).prod L).prod (Layout.wire (.inl a) (.inl b) R),
      U, k, r', hk, fun z => ?_⟩
    simp only [placed, Layout.wire, Layout.map_prod, Layout.map_atom]
    change p.val (L' z) U = _
    rw [p.val_eq_real _ hU, hg]
  · rw [p.val_eq_real _ hU, WithBot.coe_le_coe] at he
    apply (mul_le_mul_iff_right₀ hk).mp
    have := hg z₀
    unfold L' r' at this
    linarith only [he, this]
  · intro z t ht hbt
    have h₁ := hc.pull p (placed L z) hT hU ht.2 hbt
    have h₂ := hf (update z i b)
    rw [placed_update hi, update_self] at h₂
    dsimp only at h₁
    rw [hf, h₂] at h₁
    have := hg z
    unfold L' r' at this
    constructor <;> apply (mul_le_mul_iff_right₀ hk).mp <;> linarith only [h₁.1,h₁.2,this]
lemma pull_self (hk : 0 < k) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r)
    (hc : W {a,b} * log (Nat.card A) ≤ k*c) :
    Pull (fun x y => W {x,y}) i a b c f f := by
  intro z t ht hx
  dsimp [Between] at hx
  refine ⟨le_rfl, (mul_le_mul_iff_right₀ hk).mp ?_⟩
  have h₁ := (abs_sub_le_iff.mp (p.move_leg_left (placed L z) T (z i) b)).1
  have h₂ := hf (update z i b)
  rw [placed_update hi, update_self] at h₂
  rw [hf, h₂, hx.2] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2)]
lemma split_step [Nonempty A]
    (hb : Billable p f) (hε : 0 < ε)
    (hk : 0 < k) (hi : Sum.inr i ∉ L.supp)
    (hf : ∀ z, p.val ((atom (z i) A).prod (placed L z)) T = ↑(k * f z + r))
    (s : Finset S) (ha : a ∈ s) (hb' : b ∈ s)
    (hs : ((atom (z₀ i) A).prod (placed L z₀)).supp ⊆ s)
    (hl : W s * log 2 ≤ k * ε) (c : ℝ) :
    ∃ g, Billable p g ∧ f z₀ ≤ g z₀ + ε ∧
      (Pull (fun x y => W {x,y}) i a b c f g ∨ Pull (fun x y => W {x,y}) i b a (-c) f g) := by
  have hT : T ≠ 0 := fun h => WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
  have hr z : p.real ((atom (z i) A).prod (placed L z)) T = k * f z + r := by
    rw [← WithBot.coe_eq_coe, ← p.val_eq_real _ hT, hf]
  rcases le_or_gt (W {a,b} * log (Nat.card A)) (k*c) with hc | hc
  · exact ⟨f, hb, le_add_of_nonneg_right hε.le, Or.inl (pull_self p hk hi hr hc)⟩
  rcases le_or_gt (W {b,a} * log (Nat.card A)) (k*(-c)) with hc' | hc'
  · exact ⟨f, hb, le_add_of_nonneg_right hε.le, Or.inr (pull_self p hk hi hr hc')⟩
  rw [Finset.pair_comm, mul_neg, neg_lt] at hc'
  obtain ⟨R,_,_,U,V,he,hU,hV⟩ := cut v T (abs_lt.mpr ⟨hc',hc⟩)
  have hw : (Layout.wire a b R).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb')))
  have h₁ := p.val_add_le ⟨a,ha⟩ ((Layout.supp_prod ..).trans (Set.union_subset hs hw))
      U (flipWire V)
  rw [he, p.val_tmul, hf, p.val_wire, ← WithBot.coe_add, val_flipWire] at h₁
  have h₂ := WithBot.coe_le_coe.mpr (show
      (k * (f z₀ - ε) + r + W {a,b} * log (Nat.card R)) + W s * log 2 ≤
      k * f z₀ + r + W {a,b} * log (Nat.card R) from by linarith only [hl])
  rw [WithBot.coe_add] at h₂
  rcases le_max_iff.mp (WithBot.le_of_add_le_add_right WithBot.coe_ne_bot (h₂.trans h₁))
    with h₃ | h₃
  · obtain ⟨g,hg,he,hp⟩ := hU.expensive p hk hT hi hr h₃
    exact ⟨_,hg,he,Or.inl hp⟩
  · rw [Finset.pair_comm a b] at h₃ hV
    rw [← mul_neg] at hV
    obtain ⟨g,hg,he,hp⟩ := hV.expensive p hk hT hi hr h₃
    exact ⟨_,hg,he,Or.inr hp⟩
theorem splits : Splits (fun a b => W {a,b}) (Billable (M := M) p) := by
  intro f hb i a b z₀ c ε hε
  obtain ⟨X,_,L,T,k,r,hk,hf⟩ := id hb
  have : Nonempty X := by
    have hT : T ≠ 0 := fun h => WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
    exact ⟨(Function.ne_iff.mp hT).choose⟩
  let s := insert a (insert b (placed L z₀).finite_supp.toFinset)
  have ha : a ∈ s := by simp [s]
  have hs := p.width_nonneg s ⟨a,ha⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (W s * log 2 / (k * ε))
  have hn₀ : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hl : W s * log 2 ≤ (n * k) * ε := by
    rw [mul_assoc]
    exact ((div_lt_iff₀ (by positivity)).mp hn).le
  obtain ⟨A,Y,_,_,_,L',e,_,hi,hL⟩ := (L.pow n).exists_split (.inr i)
  have he z : (placed L z).pow n =
      ((atom (z i) A).prod (placed L' z)).comap e := by
    calc
      _ = placed (L.pow n) z := (Layout.map_pi ..).symm
      _ = _ := by rw [hL]; simp [placed]
  cases nonempty_fintype A
  apply split_step p (T := tpow T n ∘ e.symm) (r := n*r) hb hε (mul_pos hn₀ hk) hi
    _ s ha (by simp [s]) _ hl
  · intro z
    rw [← p.val_comap _ _ e, ← he, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id, p.val_tpow, hf, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_add, ← mul_assoc]
  · rw [← Layout.supp_comap _ e, ← he]
    intro x hx
    have := (placed L z₀).supp_pow n hx
    simp [s, this]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor Joint
variable {S M K X : Type} [DecidableEq S] [Field K] [Finite X] {W : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} (p : Price W v)
theorem real_between (L : Layout M X) (T : X → K) (a b z : M → S)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ i ∈ L.supp, W {a i,z i} = t * W {a i,b i} ∧ W {z i,b i} = (1-t) * W {a i,b i}) :
    p.real (L.map z) T ≤ (1-t) * p.real (L.map a) T + t * p.real (L.map b) T := by
  classical
  by_cases hT : T = 0
  · simp [hT]
  have hb : Billable p (fun x => p.real (L.map x) T) := by
    refine ⟨X, inferInstance, L.map Sum.inr, T, 1, 0, one_pos, fun x => ?_⟩
    rw [one_mul, add_zero, placed, ← Layout.map_comp]
    exact p.val_eq_real _ hT
  let modify (x : M → S) (i : M) := if i ∈ L.supp then x i else z i
  have he x : L.map (modify x) = L.map x := L.map_congr (fun i hi => if_pos hi)
  rw [← he a, ← he b]
  refine (splits p).joint (self p) (fun _ _ => congrArg W (Finset.pair_comm ..))
    L.finite_supp.toFinset ht ?_ ?_ hb
  · intro i
    by_cases hi : i ∈ L.supp
    · simpa [Between, modify, hi] using h i hi
    · simp [Between, modify, hi, p.width_singleton]
  · intro i hi
    simp only [Set.Finite.mem_toFinset] at hi
    simp [modify, hi]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor Filter Topology
variable {K M X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
  (p : PlanePrice v)
theorem convexOn_real (L : Layout M X) (T : X → K) :
    ConvexOn ℝ Set.univ (fun z => p.real (L.map z) T) := by
  classical
  refine ⟨convex_univ, ?_⟩
  rintro h - k - a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  refine p.real_between L T h k _ ⟨hb, by linarith⟩ ?_
  intro i _
  simp only [Flat.Cap.width_pair, dist_eq_norm, Pi.add_apply, Pi.smul_apply]
  rw [show h i - ((1 - b) • h i + b • k i) = b • (h i - k i) by module,
    show (1 - b) • h i + b • k i - k i = (1 - b) • (h i - k i) by module,
    norm_smul, Real.norm_of_nonneg hb, norm_smul, Real.norm_of_nonneg ha]
  exact ⟨rfl,rfl⟩
lemma translation_le (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.real (L.map (· + z)) T ≤ p.real L T := by
  by_cases hT : T = 0
  · simp [hT]
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose⟩
  obtain ⟨x,hx⟩ := Finite.exists_max (v ∘ T)
  let f (t : ℝ) (i : Plane) := (1 - t) • i + z
  have hf : Continuous f := by unfold f; fun_prop
  have h := ((p.continuous_real_map L T).comp hf).tendsto 0
  simp only [Function.comp_def, show f 0 = (· + z) by ext; simp [f]] at h
  refine le_of_tendsto (h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have h₁ := (p.convexOn_real L T).2 (Set.mem_univ id) (Set.mem_univ (fun _ => t⁻¹ • z))
    (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel ..)
  dsimp only at h₁
  rw [show (1 - t) • id + t • (fun _ => t⁻¹ • z) = f t by ext; simp [f, ht.1.ne'],
    Layout.map_id, Layout.map_const, smul_eq_mul, smul_eq_mul] at h₁
  have h₂ : p.real (Layout.atom (t⁻¹ • z) X) T ≤ p.real L T := by
    rw [← WithBot.coe_le_coe, ← p.val_eq_real _ hT, ← p.val_eq_real _ hT, p.val_atom _ T x hx]
    exact p.entry_le_val ..
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ ht.1.le]
theorem translation (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.real (L.map (· + z)) T = p.real L T := by
  apply le_antisymm (p.translation_le L T z)
  have := p.translation_le (L.map (· + z)) T (-z)
  rwa [← Layout.map_comp, show (· + -z) ∘ (· + z) = id by ext; simp, Layout.map_id] at this
theorem val_translation (L : Layout Plane X) (T : X → K) (z : Plane) :
    p.val (L.map (· + z)) T = p.val L T := by
  by_cases h : T = 0
  · simp [h]
  rw [p.val_eq_real _ h, p.val_eq_real _ h, p.translation]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Tangent ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor Filter Topology
open scoped Classical
variable {R K F : Type} [CommRing R] [Field K] [Field F]
public structure Residue (R K F : Type) [CommRing R] [Field K] [Field F] where
  v : AbsoluteValue K ℝ
  p : PlanePrice v
  i : R →+* K
  j : R →+* F
  surj : Function.Surjective j
  integral (r : R) : v (i r) ≤ 1
  vanish (r : R) : v (i r) < 1 ↔ j r = 0
namespace Residue
variable (D : Residue R K F)
  {X Y : Type} [Finite X] [Finite Y] (L : Layout Plane X) (T : X → R)
lemma unit {r : R} (hr : D.j r ≠ 0) : D.v (D.i r) = 1 :=
  le_antisymm (D.integral r) (not_lt.mp ((D.vanish r).not.mpr hr))
public def rate (a : ℝ) :=
  scaleBot a⁻¹ (D.p.val (L.map (a • ·)) (D.i ∘ T))
lemma collapse : D.p.val (L.map (0 : Plane → Plane)) (D.i ∘ T) ≤ 0 := by
  change D.p.val (L.map (fun _ => 0)) _ ≤ _
  rw [L.map_const]
  exact D.p.val_pure_le_zero (Layout.at_atom _ _).pure (fun _ => D.integral _)
lemma rate_mono : MonotoneOn (D.rate L T) (Set.Ioi 0) := by
  intro a ha b hb hab
  by_cases hT : D.i ∘ T = 0
  · simp [rate, hT]
  change 0 < a at ha
  change 0 < b at hb
  have h₁ : 0 ≤ 1 - a / b := sub_nonneg.mpr ((div_le_one hb).mpr hab)
  have h₂ := (D.p.convexOn_real L (D.i ∘ T)).2 (Set.mem_univ (0 : Plane → Plane))
    (Set.mem_univ (b • ·)) h₁ (div_nonneg ha.le hb.le) (sub_add_cancel ..)
  dsimp only at h₂
  rw [smul_zero, zero_add,
    show (a / b) • (b • ·) = (a • · : Plane → Plane) from funext fun _ => by
      rw [Pi.smul_apply, smul_smul, div_mul_cancel₀ a hb.ne'],
    smul_eq_mul, smul_eq_mul] at h₂
  have hc := D.collapse L T
  rw [D.p.val_eq_real _ hT, ← WithBot.coe_zero, WithBot.coe_le_coe] at hc
  rw [rate, rate, D.p.val_eq_real _ hT, D.p.val_eq_real _ hT,
      scaleBot_coe, scaleBot_coe, WithBot.coe_le_coe, inv_mul_le_iff₀ ha]
  exact h₂.trans ((add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos h₁ hc)).trans_eq
    (by rw [div_eq_mul_inv, mul_assoc]))
public def tangent : WithBot ℝ :=
  sInf (D.rate L T '' Set.Ioi 0)
lemma tangent_le_rate {a : ℝ} (ha : 0 < a) : D.tangent L T ≤ D.rate L T a :=
  csInf_le ⟨⊥, fun _ _ => bot_le⟩ ⟨a,ha,rfl⟩
lemma tangent_le : D.tangent L T ≤ D.p.val L (D.i ∘ T) := by
  simpa only [rate, show ((1 : ℝ) • ·) = id (α := Plane) by ext; simp,
    Layout.map_id, inv_one, scaleBot_one] using D.tangent_le_rate L T zero_lt_one
lemma tendsto : Tendsto (D.rate L T) (𝓝[>] 0) (𝓝 (D.tangent L T)) := by
  apply tendsto_order.mpr
  constructor
  · exact fun r hr => eventually_mem_nhdsWithin.mono fun _ ha =>
      hr.trans_le (D.tangent_le_rate L T ha)
  · intro r hr
    unfold tangent at hr
    obtain ⟨_,⟨b,hb,rfl⟩,h⟩ :=
      (csInf_lt_iff ⟨⊥, fun _ _ => bot_le⟩ (Set.nonempty_Ioi.image _)).mp hr
    filter_upwards [Ioc_mem_nhdsGT (show 0 < b from hb)] with a ha
    exact (D.rate_mono L T ha.1 hb ha.2).trans_lt h
lemma tangent_nonneg (hT : D.j ∘ T ≠ 0) : 0 ≤ D.tangent L T := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  apply ge_of_tendsto (D.tendsto L T)
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h := D.p.entry_le_val (L.map (a • ·)) (D.i ∘ T) x
  rw [Function.comp_apply, D.unit hx, logBot_one] at h
  exact (scaleBot_zero _).symm.trans_le (scaleBot_mono (inv_pos.mpr ha).le h)
lemma tangent_eq_bot : D.tangent L T = ⊥ ↔ D.j ∘ T = 0 := by
  constructor
  · exact fun h => by_contradiction fun hT =>
      (WithBot.bot_lt_coe 0).not_ge ((D.tangent_nonneg L T hT).trans_eq h)
  intro hT
  cases he : D.tangent L T with
  | bot => rfl
  | coe r =>
    have hi : D.i ∘ T ≠ 0 := fun h => (WithBot.bot_lt_coe r).not_ge
      (he.symm.trans_le ((D.tangent_le L T).trans_eq (D.p.val_eq_bot.mpr h)))
    let g (a : ℝ) := D.p.real (L.map (a • ·)) (D.i ∘ T)
    have hg : Continuous g := (D.p.continuous_real_map L _).comp (by fun_prop)
    have hl : 0 ≤ g 0 := by
      have hl : Tendsto (fun a => a * r) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          (s := Set.Ioi 0) (continuous_id.tendsto (0 : ℝ))).mul_const r
      refine le_of_tendsto_of_tendsto hl ((hg.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with a ha
      have := D.tangent_le_rate L T ha
      rwa [he, rate, D.p.val_eq_real _ hi, scaleBot_coe, WithBot.coe_le_coe,
        le_inv_mul_iff₀ ha] at this
    have : Nonempty X := ⟨(Function.ne_iff.mp hi).choose⟩
    obtain ⟨x,hx⟩ := Finite.exists_max (D.v ∘ D.i ∘ T)
    have hc := WithBot.coe_le_coe.mpr hl
    simp only [g, zero_smul, Layout.map_const] at hc
    rw [← D.p.val_eq_real _ hi, D.p.val_atom _ _ x hx, WithBot.coe_zero, ← logBot_one,
        logBot_le_logBot zero_le_one (D.v.nonneg _)] at hc
    exact False.elim (((D.vanish _).mpr (congrFun hT x)).not_ge hc)
variable {I : Type} [Fintype I]
lemma tangent_sum {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → R) :
    let rhs := soft (Flat.width s) (fun i => D.tangent L (T i))
    D.tangent L (∑ i, T i) ≤ rhs ∧
    (IsBlock s L (fun i => D.i ∘ T i) → D.tangent L (∑ i, T i) = rhs) := by
  have step : ∀ a : ℝ, 0 < a →
      let rhs := soft (Flat.width s) (fun i => D.rate L (T i) a)
      D.rate L (∑ i, T i) a ≤ rhs ∧
      (IsBlock s L (fun i => D.i ∘ T i) → D.rate L (∑ i, T i) a = rhs) := by
    intro a ha
    have haL : (L.map (a • ·)).supp ⊆ (s.image (a • ·) : Finset Plane) := by
      simpa using Set.image_mono (f := (a • ·)) hL
    have hi : (D.i ∘ ∑ i, T i) = ∑ i, D.i ∘ T i := by ext; simp
    dsimp only [rate]
    have haW : Flat.width s = a⁻¹ * Flat.width (s.image (a • ·)) := by
      rw [Flat.width_image_smul s ha.le, inv_mul_cancel_left₀ ha.ne']
    rw [haW, ← scaleBot_soft (inv_pos.mpr ha), hi]
    constructor
    · exact scaleBot_mono (inv_pos.mpr ha).le (D.p.val_sum_le_soft (hs.image _) haL _)
    · intro h
      apply congrArg
      refine D.p.direct (hs.image _) haL ?_
      intro z hz i j x y he
      obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp hz
      exact h z hz' i j x y (he z rfl)
  intro rhs
  have hr : Tendsto (fun a => soft (Flat.width s) (fun i => D.rate L (T i) a))
      (𝓝[>] 0) (𝓝 rhs) :=
    ((continuous_soft (D.p.width_nonneg s hs)).tendsto _).comp
      (tendsto_pi_nhds.mpr (fun i => D.tendsto L (T i)))
  constructor
  · refine le_of_tendsto_of_tendsto (D.tendsto L _) hr ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (step a ha).1
  · intro h
    refine tendsto_nhds_unique_of_eventuallyEq (D.tendsto L _) hr ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (step a ha).2 h
private lemma soft_pair_bot (w : ℝ) (f : Fin 2 → WithBot ℝ) (hf : f 1 = ⊥) :
    soft w f = f 0 := by
  by_cases hw : w = 0
  · rw [hw, soft_zero, show Finset.univ = ({0,1} : Finset (Fin 2)) by decide]
    simp [hf]
  apply scaleBot_injective (inv_ne_zero hw)
  apply expBot_injective
  simp [expBot_soft hw, Fin.sum_univ_two, hf]
variable {T} in
lemma tangent_congr {T' : X → R} (h : D.j ∘ T = D.j ∘ T') :
    D.tangent L T = D.tangent L T' := by
  have step {T T' : X → R} (h : D.j ∘ T = D.j ∘ T') : D.tangent L T ≤ D.tangent L T' := by
    have hs := Finset.insert_nonempty 0 L.finite_supp.toFinset
    have hbot : D.tangent L (T - T') = ⊥ := (D.tangent_eq_bot ..).mpr (by
      funext x
      rw [Function.comp_apply, Pi.sub_apply, map_sub]
      exact sub_eq_zero.mpr (congrFun h x))
    have hl := (D.tangent_sum L hs (by simp) ![T', T - T']).1
    rw [Fin.sum_univ_two, soft_pair_bot _ _ hbot] at hl
    simpa using hl
  exact le_antisymm (step h) (step h.symm)
lemma tangent_scale {a : ℝ} (ha : 0 < a) :
    D.tangent (L.map (a • ·)) T = scaleBot a (D.tangent L T) := by
  have hm : Tendsto (fun b => b * a) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi 0) (continuous_id.tendsto (0 : ℝ))).mul_const a
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact mul_pos hb ha
  apply tendsto_nhds_unique_of_eventuallyEq (D.tendsto _ _)
    (((continuous_scaleBot ha).tendsto _).comp ((D.tendsto L T).comp hm))
  refine Eventually.of_forall fun b => ?_
  simp only [Function.comp_apply, rate, scaleBot_scaleBot, mul_inv_rev,
    mul_inv_cancel_left₀ ha.ne', ← Layout.map_comp, Function.comp_def, smul_smul]
public def lift (x : F) := if x = 0 then 0 else (D.surj x).choose
@[simp] lemma j_lift (x : F) : D.j (D.lift x) = x := by
  unfold lift
  split
  · simp_all
  · exact (D.surj x).choose_spec
omit [Finite X] in
lemma lift_pure {f : X → F} (hf : L.Pure f) :
    ∃ g : X → R, L.Pure g ∧ D.j ∘ g = f := by
  obtain ⟨s,c,h,hat,hf⟩ := hf
  refine ⟨fun x => D.lift c * ∏ i ∈ s, D.lift (h i x),
    ⟨s, D.lift c, (fun i x => D.lift (h i x)), (fun i => (hat i).then_apply _), (fun _ => rfl)⟩,
    by ext; simp [hf]⟩
public def val (f : X → F) := D.tangent L (D.lift ∘ f)
lemma val_of_lift {f : X → F} (h : D.j ∘ T = f) : D.val L f = D.tangent L T :=
  D.tangent_congr L (by ext; simp [← h])
lemma val_eq_bot {f : X → F} : D.val L f = ⊥ ↔ f = 0 := by
  simp [val, tangent_eq_bot, Function.comp_def]
lemma val_zero : D.val L 0 = ⊥ := D.val_eq_bot L |>.mpr rfl
lemma val_tmul (M : Layout Plane Y) (U V) :
    D.val (L.prod M) (tmul U V) = D.val L U + D.val M V := by
  rw [D.val_of_lift _ (tmul (D.lift ∘ U) (D.lift ∘ V)) (by ext; simp), val, val]
  apply tendsto_nhds_unique_of_eventuallyEq (D.tendsto _ _) ((D.tendsto L _).add (D.tendsto M _))
  refine Eventually.of_forall fun a => ?_
  have hi (T : X → R) (S : Y → R) : D.i ∘ tmul T S = tmul (D.i ∘ T) (D.i ∘ S) := by
    ext; simp
  simp only [rate, Layout.map_prod, hi, D.p.val_tmul, scaleBot_add]
lemma val_smul (c : F) (U) :
    D.val L (c • U) = logBot (trivAV F c) + D.val L U := by
  obtain rfl|hc := eq_or_ne c 0
  · simp [val_zero]
  rw [D.val_of_lift _ (D.lift c • (D.lift ∘ U)) (by ext; simp), trivAV_eq_one hc,
    logBot_one, zero_add, val]
  apply tendsto_nhds_unique_of_eventuallyEq (D.tendsto _ _) (D.tendsto _ _)
  refine Eventually.of_forall fun a => ?_
  have hi : D.i ∘ (D.lift c • (D.lift ∘ U)) = D.i (D.lift c) • (D.i ∘ (D.lift ∘ U)) := by
    ext; simp
  rw [rate, rate, hi, D.p.val_smul, D.unit (by simpa), logBot_one, zero_add]
lemma val_mono {X : Type} [Fintype X] {L : Layout Plane X} {M : Layout Plane Y} {U V}
    {f : X × Y → F} (hf : (L.prod M).Pure f)
    (h : ∀ y, V y = ∑ x, U x * f (x,y)) :
    D.val M V ≤ D.val L U := by
  obtain ⟨g,hg,rfl⟩ := D.lift_pure _ hf
  rw [D.val_of_lift _ (fun y => ∑ x, D.lift (U x) * g (x,y)) (by ext; simp [h]), val]
  apply le_of_tendsto_of_tendsto (D.tendsto _ _) (D.tendsto _ _)
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [rate, rate]
  have hp := (hg.map (a • ·)).hom D.i
  rw [Layout.map_prod] at hp
  exact scaleBot_mono (inv_pos.mpr ha).le (D.p.mono_kernel hp (fun _ => D.integral _) (by simp))
lemma val_direct {s : Finset Plane} {U : I → X → F}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hU : IsBlock s L U) :
    D.val L (∑ i, U i) = soft (Flat.width s) (fun i => D.val L (U i)) := by
  rw [D.val_of_lift _ (∑ i, D.lift ∘ U i) (by ext; simp)]
  refine (D.tangent_sum L hs hL _).2 ?_
  intro z hz i j x y he hx hy
  refine hU z hz i j x y he (fun h => hx ?_) (fun h => hy ?_) <;> simp [h, lift]
public def coldPrice : ColdPrice F where
  val L T := D.val L T
  ultra := trivAV_ultra F
  val_eq_bot := D.val_eq_bot _
  val_tmul L M T U := D.val_tmul L M T U
  val_smul L c T := D.val_smul L c T
  mono_kernel hf _ h := D.val_mono hf h
  width_nonneg := D.p.width_nonneg
  width_singleton := D.p.width_singleton
  direct hs hL hU := D.val_direct _ hs hL hU
  hom _ _ _ ha := D.tangent_scale _ _ ha
end Residue
theorem exists_residue {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (i : R →+* K) (j : R →+* F) (hj : Function.Surjective j)
    (hi : ∀ r, v (i r) ≤ 1) (h : ∀ r, v (i r) < 1 ↔ j r = 0) :
    ∃ J : ColdPrice F, ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → R),
      J.val L (j ∘ T) ≤ p.val L (i ∘ T) := by
  let D : Residue R K F := ⟨v,p,i,j,hj,hi,h⟩
  exact ⟨D.coldPrice, fun L T => (D.val_of_lift L T rfl).trans_le (D.tangent_le L T)⟩
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Residue ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
variable {A K F : Type} [Field A] [Field K] [NumberField K] [Field F]
theorem ProductFormulaAt.exists_reduction {H : ColdPrice A} {i : K →+* A} (h : H.ProductFormulaAt i)
    (ρ : 𝓞 K →+* F) (hρ : Function.Surjective ρ) :
    ∃ J : ColdPrice F, ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → 𝓞 K),
      J.val L (ρ ∘ T) ≤ H.val L (fun x => i (T x)) := by
  have hmax := RingHom.ker_isMaximal_of_surjective ρ hρ
  let v : FinPlace K :=
    ⟨RingHom.ker ρ, hmax.isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField hmax (RingOfIntegers.not_isField K)⟩
  obtain ⟨P⟩ := h.sample_nonempty zero_lt_one v
  let j := i.comp (algebraMap (𝓞 K) K)
  have hj r : P.av (j r) = v.abv r := (P.av_map r).trans (Real.rpow_one _)
  have hi r : P.av (j r) ≤ 1 := (hj r).trans_le (v.abv_le_one r)
  have hv r : P.av (j r) < 1 ↔ ρ r = 0 := by
    rw [hj, v.abv_lt_one_iff]; rfl
  obtain ⟨J,hJ⟩ := P.price.exists_residue j ρ hρ hi hv
  exact ⟨J, fun L T => (hJ L T).trans (P.upper L (fun _ => hi _))⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
end


namespace OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H3_R1

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

private lemma residue {K A : Type} [Field K] [NumberField K] [Field A]
    {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i) {p : ℕ} [Fact p.Prime]
    (ρ : NumberField.RingOfIntegers K →+* ZMod p) :
    ∃ J : ColdPrice (ZMod p), Extraction.IsReduction (H.global i) ρ J :=
  hPF.exists_reduction ρ (ZMod.ringHom_surjective ρ)

private lemma withFinal_conj {K E ι : Type} [Field K] [NumberField K] [Finite ι]
    (Q : DigitPrime K)
    (V : View OAI.NumberTheory.Transcendence.Tensor.Plane E)
    (lows : ι → Low Q E) {n : ℕ} (y : Fin n → E → NumberField.RingOfIntegers K)
    (g : Gal(K/ℚ)) :
    V.withFinal lows (g • y) = V.withFinal lows y := by
  apply View.ext
  intro s e e'
  simp only [View.withFinal, View.rel_sup, View.rel_copy,
    funext_iff, Pi.smul_apply, smul_left_cancel_iff]

private lemma height_bounds {K : Type} [Field K] [NumberField K]
    (Q : DigitPrime K) (sa : Primes.ScaleParams) (s : Primes.Scale Q.q sa) (C : ℕ) :
    let h := High.height s (Module.finrank ℚ K) C
    0 ≤ h ∧ h ≤ (Q.c + C) * s.m := by
  change _ ∧ s.m * Q.c + C * _ ≤ (Q.c + C) * s.m
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  constructor
  · change 0 ≤ s.m * Q.c + C * Real.sqrt (Real.log s.m)
    have := Q.c_pos
    positivity
  · rw [add_mul, mul_comm (s.m : ℝ)]
    gcongr
    exact (Real.sqrt_le_sqrt (Real.log_le_self (by linarith))).trans
      (Real.sqrt_le_self_iff.mpr (.inr hm))

private theorem estimate [Extraction.Law] (low : LowSensors.Law) (high : High.Law)
    {K A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
    (cheb : Primes.Chebotarev K) (Q : DigitPrime K)
    (H : ColdPrice A) (i : K →+* A) (hPF : H.ProductFormulaAt i)
    (J : ColdPrice (ZMod Q.q)) (hJ : Extraction.IsReduction (H.global i) Q.res J)
    (sa : Primes.ScaleParams) (g : Gal(K/ℚ)) (C : ℕ) :
    ∀ᶠ s in Primes.Scale.large Q.q sa, s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View OAI.NumberTheory.Transcendence.Tensor.Plane E}
      {lows : ι → Low Q E} {y : Fin n → E → NumberField.RingOfIntegers K},
      Admissible Q s C V lows y →
      gain (H.restrict i) J V lows y ≤ 5 := by
  obtain ⟨D, hD, stage⟩ := high K cheb Q.q sa C
  have ext := Extraction.Law.extract K (Q.c + C) D 1
    (add_nonneg Q.c_pos.le (Nat.cast_nonneg _)) hD.le zero_lt_one
  filter_upwards [low Q sa C, stage, Primes.Scale.tendsto_m_real.eventually cheb.auxPrime,
    Primes.Scale.tendsto_m.eventually ext] with s low' stage' aux ext'
  intro excess E _ _ ι _ n _ V lows y adm
  obtain ⟨p, hp, hp', hs⟩ := aux
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨ρ⟩ := hs.exists_map
  obtain ⟨J', hJ'⟩ := residue hPF ρ
  obtain ⟨S, hS, hc, cover, cert⟩ := low' (H.global i) adm
  have hz (j : Fin n) (e : E) :
      WidthLE ((g • y) j e) (High.height s (Module.finrank ℚ K) C) :=
    (adm.height j e).map (MulSemiringAction.toRingHom _ _ g)
  obtain ⟨h0, hw⟩ := height_bounds Q sa s C
  obtain ⟨T, hST, cover', hT⟩ := stage' g excess p.val p.property.one_lt hp'
    H i hPF V (g • y) S h0 hz hc (cert g)
  have bound := ext' H i Q J hJ p.val ρ J' hJ' hp V lows (g • y) T
    (fun a => (cover a).mono hST) cover' (fun j e => (hz j e).mono hw)
  rw [withFinal_conj] at bound
  rw [gain, H.restrict_center, div_le_iff₀ (by exact_mod_cast NeZero.pos n)]
  change _ ≤ H.center V + _ + _ at hS
  linarith only [hS, hT, bound]

def H1 : Prop :=
  Price.HeightInput

def H2 : Prop :=
  Mask.Law ∧ LocalData.EnvelopeLaw ∧
    (Price.HeightInput → ∀ (A : Type) [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A],
      ∃ H : ColdPrice A, H.ProductFormula)

def H3 : Prop :=
  Mask.Law → LocalData.EnvelopeLaw → Sensors.Law ∧ Gain.Law ∧ Transfer.Theorem

def H4 : Prop :=
  Mask.Law → Sensors.Law → Gain.Law → (Transfer.Theorem → LowSensors.Law) ∧ High.Law ∧ Extraction.Law

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2.H3 := by
  intro h1 ⟨hMask, hEnv, hGlobal⟩ h3 h4
  obtain ⟨hSens, hGain, hTr⟩ := h3 hMask hEnv
  obtain ⟨hLowOf, hHigh, hExt⟩ := h4 hMask hSens hGain
  haveI := hExt
  have low : LowSensors.Law := hLowOf hTr
  obtain ⟨H, hPF⟩ := @hGlobal h1 (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.isAlgebraic ℚ)
  intro K _ _ _ cheb Q
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  obtain ⟨J, hJ⟩ := residue (hPF i) Q.res
  exact ⟨H.restrict i, J, fun sa g C =>
    ⟨5, estimate low hHigh cheb Q H i (hPF i) J hJ sa g C⟩⟩

end OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H3_R1
