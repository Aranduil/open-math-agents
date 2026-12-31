import OMAStatements.S_target_discounted_sum_decidable

-- Reduction target-discounted-sum-decidable.R1
-- Credit: @winsid96
-- Source: https://arxiv.org/abs/2511.22979 (Boker, Henzinger and Otop)

/-!
# Positive witnesses for nonrepeating rational orbits

Normalize the two constant streams to 0 and 1. At a residual x, choose
the lower digit up to and including the midpoint, the upper digit above it.
For a discount of at least one half either choice at a tie works. For
smaller discounts, the two first-digit intervals are disjoint.

For a valid discount and distinct digits, a negative answer has an escape witness. A repetition certifies a
positive answer, since an orbit that leaves the interval cannot repeat.
Only bounded injective orbits need a separate positive witness. Under H1,
necessity follows by testing the original problem on weights 1-l and 0.
-/

namespace OMA.R_target_discounted_sum_decidable_R1

open OMA.S_target_discounted_sum_decidable Filter Topology Finset

/-- Computability of three operations for the rational coding used by Mathlib. -/
def H1 : Prop :=
  Computable₂ (fun a b : ℚ => a - b) ∧
  Computable₂ (fun a b : ℚ => a / b) ∧
  Computable₂ (fun a b : ℚ => decide (a ≤ b))

/-- A positive test, required only for injective orbits in the separated range.
On such inputs the test must succeed at some stage exactly when the orbit stays in [0,1]. -/
def H2 : Prop :=
  ∃ test : (ℚ × ℚ) → ℕ → Bool, Computable₂ test ∧
    ∀ l x : ℚ, 0 < l → l < 1/2 → 0 ≤ x → x ≤ 1 →
      let f := fun y : ℚ => if y ≤ 1/2 then y/l else 1 - (1-y)/l
      Function.Injective (fun n : ℕ => f^[n] x) →
        ((∃ n, test (l, x) n = true) ↔ ∀ n : ℕ, 0 ≤ f^[n] x ∧ f^[n] x ≤ 1)

lemma constant_sum (l b : ℚ) (hl : 0 < l) (hu : l < 1) :
    HasSum (fun i : ℕ => (b : ℝ) * (l : ℝ)^i) ((b / (1-l) : ℚ) : ℝ) := by
  have h₀ : 0 < (l : ℝ) := by exact_mod_cast hl
  have h₁ : (l : ℝ) < 1 := by exact_mod_cast hu
  push_cast
  simpa only [div_eq_mul_inv] using (hasSum_geometric_of_lt_one h₀.le h₁).mul_left (b : ℝ)

lemma digit_bounds (l x : ℚ) (hl : 0 < l) (hu : l < 1) (w : ℕ → Bool)
    (h : HasSum (fun i : ℕ => (if w i then 1-(l : ℝ) else 0) * (l : ℝ)^i) (x : ℝ)) :
    0 ≤ x ∧ x ≤ 1 := by
  have h₀ : 0 < (l : ℝ) := by exact_mod_cast hl
  have h₁ : (l : ℝ) < 1 := by exact_mod_cast hu
  have full := constant_sum l (1-l) hl hu
  rw [div_self (sub_pos.mpr hu).ne'] at full
  push_cast at full
  have lo : 0 ≤ (x : ℝ) := by
    refine hasSum_le (fun i => ?_) hasSum_zero h
    split
    · exact mul_nonneg (sub_nonneg.mpr h₁.le) (pow_nonneg h₀.le _)
    · simp
  have hi : (x : ℝ) ≤ 1 := by
    refine hasSum_le (fun i => ?_) h full
    exact mul_le_mul_of_nonneg_right (by split <;> linarith) (pow_nonneg h₀.le _)
  exact_mod_cast And.intro lo hi

lemma interval_step (l x : ℚ) (hl : 1/2 ≤ l) (hx : 0 ≤ x ∧ x ≤ 1) :
    let y := if x ≤ 1/2 then x/l else 1 - (1-x)/l
    0 ≤ y ∧ y ≤ 1 := by
  have pos : 0 < l := by linarith
  dsimp only
  split
  · exact ⟨div_nonneg hx.1 pos.le, (div_le_one pos).mpr (by linarith)⟩
  · have a := div_nonneg (sub_nonneg.mpr hx.2) pos.le
    have b : (1-x)/l ≤ 1 := (div_le_one pos).mpr (by linarith)
    constructor <;> linarith

/-- In the separated case the tail of any representation is forced. -/
lemma strip_digit (l x : ℚ) (hl : 0 < l) (hu : l < 1/2) (w : ℕ → Bool)
    (h : HasSum (fun i : ℕ => (if w i then 1-(l : ℝ) else 0) * (l : ℝ)^i) (x : ℝ)) :
    ∃ v : ℕ → Bool,
      HasSum (fun i : ℕ => (if v i then 1-(l : ℝ) else 0) * (l : ℝ)^i)
        ((if x ≤ 1/2 then x/l else 1 - (1-x)/l : ℚ) : ℝ) := by
  let y : ℚ := (x - (if w 0 then 1-l else 0))/l
  have h₀ : 0 < (l : ℝ) := by exact_mod_cast hl
  have tail : HasSum (fun i : ℕ => (if w (i+1) then 1-(l : ℝ) else 0) * (l : ℝ)^i)
      (y : ℝ) := by
    have a := ((hasSum_nat_add_iff' 1).mpr h).mul_left (l : ℝ)⁻¹
    rw [sum_range_one] at a
    convert a using 1 <;> try rfl
    · funext i
      rw [pow_succ]
      field_simp
    · cases hw : w 0 <;> simp [y, hw, div_eq_mul_inv, mul_comm]
  have b := digit_bounds l y hl (by linarith) (fun i => w (i+1)) tail
  have e : x = y*l + (if w 0 then 1-l else 0) := by
    unfold y
    rw [div_mul_cancel₀ _ hl.ne', sub_add_cancel]
  have idy : (if x ≤ 1/2 then x/l else 1 - (1-x)/l : ℚ) = y := by
    split at e
    · rw [if_neg (by nlinarith [b.1])]
      field_simp
      linarith
    · rw [if_pos (by nlinarith [b.2])]
      exact (div_eq_iff hl.ne').mpr (by linarith)
  rw [idy]
  exact ⟨fun i => w (i+1), tail⟩

/-- Reading digits from a bounded orbit gives a convergent series.
The error after n digits is exactly l^n times the next residual. -/
lemma read_orbit (l x : ℚ) (hl : 0 < l) (hu : l < 1) (f : ℚ → ℚ)
    (hf : ∀ y, f y = if y ≤ 1/2 then y/l else 1 - (1-y)/l)
    (safe : ∀ n : ℕ, 0 ≤ f^[n] x ∧ f^[n] x ≤ 1) :
    ∃ w : ℕ → Bool, HasSum
      (fun i : ℕ => (if w i then 1-(l : ℝ) else 0) * (l : ℝ)^i) (x : ℝ) := by
  have h₀ : 0 < (l : ℝ) := by exact_mod_cast hl
  have h₁ : (l : ℝ) < 1 := by exact_mod_cast hu
  let w (i : ℕ) := decide (¬ f^[i] x ≤ 1/2)
  let a (i : ℕ) := (if w i then 1-(l : ℝ) else 0) * (l : ℝ)^i
  let rem (n : ℕ) := (f^[n] x : ℝ) * (l : ℝ)^n
  have identity (i : ℕ) :
      (f^[i] x : ℝ) = (if w i then 1-(l : ℝ) else 0) + (f^[i+1] x : ℝ) * l := by
    rw [Function.iterate_succ_apply', hf]
    by_cases e : f^[i] x ≤ 1/2
    · rw [if_pos e]
      simp only [w, e, not_true_eq_false, decide_false, Bool.false_eq_true, if_false,
        zero_add, Rat.cast_div, div_mul_cancel₀ _ h₀.ne']
    · simp only [w, e, not_false_eq_true, decide_true, if_true, if_false]
      push_cast
      field_simp
      ring
  have partial_sum (n : ℕ) : ∑ i ∈ range n, a i = (x : ℝ) - rem n := by
    induction n with
    | zero => simp [rem]
    | succ n ih =>
      rw [sum_range_succ, ih]
      have telescopes : rem n = a n + rem (n+1) := by
        unfold a rem
        rw [identity n, pow_succ]
        ring
      rw [telescopes]
      ring
  have lim : Tendsto rem atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ)))
      (tendsto_pow_atTop_nhds_zero_of_lt_one h₀.le h₁) ?_ ?_
    · intro i
      have b : (0 : ℝ) ≤ (f^[i] x : ℝ) := by exact_mod_cast (safe i).1
      exact mul_nonneg b (pow_nonneg h₀.le _)
    · intro i
      have b : (f^[i] x : ℝ) ≤ 1 := by exact_mod_cast (safe i).2
      exact mul_le_of_le_one_left (pow_nonneg h₀.le _) b
  have nonneg (i) : 0 ≤ a i := by
    refine mul_nonneg ?_ (pow_nonneg h₀.le _)
    split <;> linarith
  refine ⟨w, (hasSum_iff_tendsto_nat_of_nonneg nonneg _).mpr ?_⟩
  simp_rw [partial_sum]
  simpa using (tendsto_const_nhds (x := (x : ℝ))).sub lim

lemma binary_iff (l x : ℚ) (hl : 0 < l) (hu : l < 1) (f : ℚ → ℚ)
    (hf : ∀ y, f y = if y ≤ 1/2 then y/l else 1 - (1-y)/l) :
    (∃ w : ℕ → Bool, HasSum
      (fun i : ℕ => (if w i then 1-(l : ℝ) else 0) * (l : ℝ)^i) (x : ℝ)) ↔
      ∀ n : ℕ, 0 ≤ f^[n] x ∧ f^[n] x ≤ 1 := by
  refine ⟨?_, read_orbit l x hl hu f hf⟩
  intro rep n
  rcases le_or_gt (1/2 : ℚ) l with dense | sparse
  · induction n with
    | zero =>
      obtain ⟨w, hw⟩ := rep
      exact digit_bounds l x hl hu w hw
    | succ n ih =>
      rw [Function.iterate_succ_apply', hf]
      exact interval_step l _ dense ih
  · have tail (i : ℕ) : ∃ w : ℕ → Bool, HasSum
        (fun j : ℕ => (if w j then 1-(l : ℝ) else 0) * (l : ℝ)^j) (f^[i] x : ℝ) := by
      induction i with
      | zero => exact rep
      | succ i ih =>
        obtain ⟨w, hw⟩ := ih
        rw [Function.iterate_succ_apply', hf]
        exact strip_digit l _ hl sparse w hw
    obtain ⟨w, hw⟩ := tail n
    exact digit_bounds l _ hl hu w hw

/-- Scale by the difference of the two constant sums. The order of a and b
is immaterial and either weight may be negative. -/
lemma normalize (l a b t : ℚ) (hl : 0 < l) (hu : l < 1) (ne : a ≠ b)
    (w : ℕ → Bool) :
    HasSum (fun i : ℕ => ((if w i then a else b : ℚ) : ℝ) * (l : ℝ)^i) (t : ℝ) ↔
    HasSum (fun i : ℕ => (if w i then 1-(l : ℝ) else 0) * (l : ℝ)^i)
      (((t-b/(1-l))/(a/(1-l)-b/(1-l)) : ℚ) : ℝ) := by
  let d := a/(1-l)-b/(1-l)
  have hd : d * (1-l) = a-b := by
    unfold d
    rw [sub_mul, div_mul_cancel₀ _ (sub_pos.mpr hu).ne', div_mul_cancel₀ _ (sub_pos.mpr hu).ne']
  have dne : (d : ℝ) ≠ 0 := by
    have : d ≠ 0 := fun h => (sub_ne_zero.mpr ne) (hd.symm.trans (by rw [h, zero_mul]))
    exact_mod_cast this
  have eq : (d : ℝ) * (1-(l : ℝ)) = (a : ℝ) - b := by exact_mod_cast hd
  let g (i : ℕ) := (if w i then 1-(l : ℝ) else 0) * (l : ℝ)^i
  let h (i : ℕ) := ((if w i then a else b : ℚ) : ℝ) * (l : ℝ)^i
  have digit (i) : h i - b * (l : ℝ)^i = d * g i := by
    cases e : w i <;> simp [h, g, e]
    rw [← mul_assoc, eq, sub_mul]
  have cb := constant_sum l b hl hu
  change HasSum h (t : ℝ) ↔ HasSum g (((t-b/(1-l))/d : ℚ) : ℝ)
  rw [Rat.cast_div, Rat.cast_sub]
  constructor
  · intro ht
    convert (ht.sub cb).mul_left (d : ℝ)⁻¹ using 1 <;> try rfl
    · funext i
      rw [digit, inv_mul_cancel_left₀ dne]
    · rw [div_eq_inv_mul]
  · intro hg
    convert (hg.mul_left (d : ℝ)).add cb using 1 <;> try rfl
    · funext i
      rw [← digit, sub_add_cancel]
    · rw [mul_div_cancel₀ _ dne, sub_add_cancel]

/-- Once outside the unit interval, an orbit moves strictly away from it.
A repeated value even before the escape would force a repetition afterwards. -/
lemma escape_injective (l x : ℚ) (hl : 0 < l) (hu : l < 1) (f : ℚ → ℚ)
    (hf : ∀ y, f y = if y ≤ 1/2 then y/l else 1 - (1-y)/l)
    (k : ℕ) (out : ¬ (0 ≤ f^[k] x ∧ f^[k] x ≤ 1)) :
    Function.Injective (fun n : ℕ => f^[n] x) := by
  have down (y : ℚ) (hy : y < 0) : f y < y := by
    rw [hf, if_pos (by linarith)]
    exact (div_lt_iff₀ hl).mpr (by nlinarith)
  have up (y : ℚ) (hy : 1 < y) : y < f y := by
    rw [hf, if_neg (by linarith), lt_sub_comm]
    exact (div_lt_iff₀ hl).mpr (by nlinarith)
  have inj : Function.Injective (fun n : ℕ => f^[n] (f^[k] x)) := by
    by_cases low : f^[k] x < 0
    · have neg (i : ℕ) : f^[i] (f^[k] x) < 0 := by
        induction i with
        | zero => exact low
        | succ i ih => rw [Function.iterate_succ_apply']; exact (down _ ih).trans ih
      apply StrictAnti.injective
      apply strictAnti_nat_of_succ_lt
      intro i
      rw [Function.iterate_succ_apply']
      exact down _ (neg i)
    · have pos (i : ℕ) : 1 < f^[i] (f^[k] x) := by
        induction i with
        | zero => exact lt_of_not_ge (fun h => out ⟨le_of_not_gt low, h⟩)
        | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (up _ ih)
      apply StrictMono.injective
      apply strictMono_nat_of_lt_succ
      intro i
      rw [Function.iterate_succ_apply']
      exact up _ (pos i)
  intro i j e
  apply inj
  change f^[i] (f^[k] x) = f^[j] (f^[k] x)
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm i k, add_comm j k,
    Function.iterate_add_apply, Function.iterate_add_apply]
  exact congrArg f^[k] e

section Tests

variable {A B : Type} [Primcodable A] [Primcodable B]
variable {p q : A → Prop}

lemma both (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a => p a ∧ q a := by
  classical
  apply Computable.computablePred
  exact (Primrec.and.to_comp.comp hp.decide hq.decide).of_eq fun a => by simp

lemma either (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a => p a ∨ q a := by
  classical
  apply Computable.computablePred
  exact (Primrec.or.to_comp.comp hp.decide hq.decide).of_eq fun a => by simp

lemma same {g h : A → B} (hg : Computable g) (hh : Computable h) :
    ComputablePred fun a => g a = h a := by
  classical
  exact (Primrec.eq.decide.to_comp.comp hg hh).computablePred

lemma le_test (ops : H1) {g h : A → ℚ} (hg : Computable g) (hh : Computable h) :
    ComputablePred fun a => g a ≤ h a :=
  (ops.2.2.comp hg hh).computablePred

lemma inside_test (ops : H1) {g : A → ℚ} (hg : Computable g) :
    ComputablePred fun a => 0 ≤ g a ∧ g a ≤ 1 :=
  both (le_test ops (.const 0) hg) (le_test ops hg (.const 1))

/-- Search in parallel for a finite positive or negative witness. -/
lemma search {accept reject : A → ℕ → Prop}
    (a : ComputablePred fun p : A × ℕ => accept p.1 p.2)
    (b : ComputablePred fun p : A × ℕ => reject p.1 p.2)
    (pos : ∀ x, p x ↔ ∃ n, accept x n)
    (neg : ∀ x, ¬p x ↔ ∃ n, reject x n) : ComputablePred p := by
  classical
  let P (x : A) (n : ℕ) := accept x n ∨ reject x n
  have total (x : A) : ∃ n, P x n := by
    by_cases h : p x
    · obtain ⟨n, hn⟩ := (pos x).mp h
      exact ⟨n, Or.inl hn⟩
    · obtain ⟨n, hn⟩ := (neg x).mp h
      exact ⟨n, Or.inr hn⟩
  have find := Computable.find (P := P) (either a b) total
  apply ComputablePred.of_eq (Computable.computablePred
    (a.decide.comp (Computable.id.pair find)))
  intro x
  change accept x (Nat.find (total x)) ↔ p x
  refine ⟨fun h => (pos x).mpr ⟨_, h⟩, fun h => ?_⟩
  exact (Nat.find_spec (total x)).resolve_right (fun e => (neg x).mpr ⟨_, e⟩ h)

end Tests

lemma iterate_test (ops : H1) (f : ℚ → ℚ → ℚ)
    (hf : ∀ l y, f l y = if y ≤ 1/2 then y/l else 1 - (1-y)/l) :
    Computable₂ fun p : ℚ × ℚ => fun n : ℕ => (f p.1)^[n] p.2 := by
  obtain ⟨sub, div, le⟩ := ops
  have step : Computable₂ f := by
    apply Computable₂.mk
    have a := le.comp (Computable.snd (α := ℚ)) (Computable.const (1/2))
    have b := div.comp (Computable.snd (α := ℚ)) Computable.fst
    have c := sub.comp (Computable.const 1)
      (div.comp (sub.comp (Computable.const 1) (Computable.snd (α := ℚ))) Computable.fst)
    exact (a.cond b c).of_eq fun p => by rw [hf]; simp [Bool.cond_decide]
  let h (a : (ℚ × ℚ) × ℕ) (r : ℕ × ℚ) := f a.1.1 r.2
  have ch : Computable₂ h :=
    Computable₂.mk (step.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (Computable.snd.comp Computable.snd))
  apply Computable₂.mk
  apply (Computable.nat_rec Computable.snd (Computable.snd.comp Computable.fst) ch).of_eq
  rintro ⟨p, n⟩
  change Nat.rec (motive := fun _ => ℚ) p.2 (fun _ y => f p.1 y) n = (f p.1)^[n] p.2
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact congrArg (f p.1) ih

/-- On the sparse range, enumerate positive certificates and all
pairs of distinct iteration indices while testing for an escape. -/
lemma sparse_test (ops : H1) (cert : H2) (f : ℚ → ℚ → ℚ)
    (hf : ∀ l y, f l y = if y ≤ 1/2 then y/l else 1 - (1-y)/l) :
    ComputablePred fun p : ℚ × ℚ =>
      0 < p.1 ∧ p.1 < 1/2 ∧ ∀ n : ℕ, 0 ≤ (f p.1)^[n] p.2 ∧ (f p.1)^[n] p.2 ≤ 1 := by
  obtain ⟨test, ct, spec⟩ := cert
  let r (p : ℚ × ℚ) (n : ℕ) := (f p.1)^[n] p.2
  let valid (p : ℚ × ℚ) := 0 < p.1 ∧ p.1 < 1/2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1
  let accept (p : ℚ × ℚ) (k : ℕ) := valid p ∧ (test p k = true ∨
    (Nat.unpair k).1 ≠ (Nat.unpair k).2 ∧ r p (Nat.unpair k).1 = r p (Nat.unpair k).2)
  let reject (p : ℚ × ℚ) (k : ℕ) := ¬valid p ∨ ¬ (0 ≤ r p k ∧ r p k ≤ 1)
  have cr : Computable₂ r := iterate_test ops f hf
  have cp : Computable (@Prod.fst (ℚ × ℚ) ℕ) := Computable.fst
  have ck : Computable (@Prod.snd (ℚ × ℚ) ℕ) := Computable.snd
  have cv : ComputablePred (fun a : (ℚ × ℚ) × ℕ => valid a.1) := by
    have cl := Computable.fst.comp cp
    exact both ((le_test ops cl (.const 0)).not.of_eq fun _ => not_le)
      (both ((le_test ops (.const (1/2)) cl).not.of_eq fun _ => not_le)
        (inside_test ops (Computable.snd.comp cp)))
  have ca : ComputablePred (fun a : (ℚ × ℚ) × ℕ => accept a.1 a.2) := by
    have i := Computable.fst.comp (Computable.unpair.comp ck)
    have j := Computable.snd.comp (Computable.unpair.comp ck)
    exact both cv (either (same (ct.comp cp ck) (.const true))
      (both (same i j).not (same (cr.comp cp i) (cr.comp cp j))))
  have cb : ComputablePred (fun a : (ℚ × ℚ) × ℕ => reject a.1 a.2) :=
    either cv.not (inside_test ops (cr.comp cp ck)).not
  apply search (accept := accept) (reject := reject) ca cb
  · intro p
    have sound (h : valid p) (inj : Function.Injective (r p)) :
        (∃ k, test p k = true) ↔ ∀ i, 0 ≤ r p i ∧ r p i ≤ 1 := by
      have eq : f p.1 = (fun y : ℚ => if y ≤ 1/2 then y/p.1 else 1-(1-y)/p.1) :=
        funext (hf p.1)
      unfold r at inj ⊢
      rw [eq] at inj ⊢
      exact spec p.1 p.2 h.1 h.2.1 h.2.2.1 h.2.2.2 inj
    constructor
    · rintro ⟨hl, hu, safe⟩
      have domain : valid p := ⟨hl, hu, safe 0⟩
      by_cases inj : Function.Injective (r p)
      · obtain ⟨k, hk⟩ := (sound domain inj).mpr safe
        exact ⟨k, domain, Or.inl hk⟩
      · unfold Function.Injective at inj
        push Not at inj
        obtain ⟨i, j, eq, ne⟩ := inj
        exact ⟨Nat.pair i j, domain, Or.inr (by rw [Nat.unpair_pair]; exact ⟨ne, eq⟩)⟩
    · rintro ⟨k, domain, hk⟩
      refine ⟨domain.1, domain.2.1, fun i => ?_⟩
      by_contra out
      have inj : Function.Injective (r p) :=
        escape_injective p.1 p.2 domain.1 (lt_trans domain.2.1 (by norm_num)) (f p.1) (hf p.1) i out
      rcases hk with yes | ⟨ne, eq⟩
      · exact out ((sound domain inj).mp ⟨k, yes⟩ i)
      · exact ne (inj eq)
  · intro p
    constructor
    · intro no
      by_cases h : valid p
      · have fail : ¬ ∀ i, 0 ≤ r p i ∧ r p i ≤ 1 := fun g => no ⟨h.1, h.2.1, g⟩
        obtain ⟨k, hk⟩ := not_forall.mp fail
        exact ⟨k, Or.inr hk⟩
      · exact ⟨0, Or.inl h⟩
    · rintro ⟨k, hk⟩ ⟨hl, hu, safe⟩
      exact hk.elim (fun h => h ⟨hl, hu, safe 0⟩) (fun h => h (safe k))

lemma binary_test (ops : H1) (cert : H2) :
    ComputablePred fun p : ℚ × ℚ => 0 < p.1 ∧ p.1 < 1 ∧
      ∃ w : ℕ → Bool, HasSum
        (fun i : ℕ => (if w i then 1-(p.1 : ℝ) else 0) * (p.1 : ℝ)^i) (p.2 : ℝ) := by
  let f (l y : ℚ) := if y ≤ 1/2 then y/l else 1 - (1-y)/l
  have cl : Computable (@Prod.fst ℚ ℚ) := Computable.fst
  have dense : ComputablePred fun p : ℚ × ℚ =>
      1/2 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 :=
    both (le_test ops (.const (1/2)) cl)
      (both ((le_test ops (.const 1) cl).not.of_eq fun _ => not_le) (inside_test ops .snd))
  apply (either (sparse_test ops cert f (fun _ _ => rfl)) dense).of_eq
  rintro ⟨l, x⟩
  constructor
  · rintro (⟨hl, small, safe⟩ | ⟨large, hu, hx⟩)
    · have hu : l < 1 := lt_trans small (by norm_num)
      exact ⟨hl, hu, read_orbit l x hl hu (f l) (fun _ => rfl) safe⟩
    · have hl : 0 < l := lt_of_lt_of_le (by norm_num) large
      refine ⟨hl, hu, read_orbit l x hl hu (f l) (fun _ => rfl) ?_⟩
      intro i
      induction i with
      | zero => exact hx
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact interval_step l _ large ih
  · rintro ⟨hl, hu, w, hw⟩
    rcases lt_or_ge l (1/2) with small | large
    · exact Or.inl ⟨hl, small, (binary_iff l x hl hu (f l) (fun _ => rfl)).mp ⟨w, hw⟩⟩
    · exact Or.inr ⟨large, hu, digit_bounds l x hl hu w hw⟩

/-- A decider also supplies the positive tests, by choosing weights
1-l and 0. Thus H2 is necessary given the coding hypothesis. -/
lemma necessary (ops : H1) (dec : ComputablePred TDS) : H2 := by
  classical
  let embed (p : ℚ × ℚ) := (p.1, 1 - p.1, (0 : ℚ), p.2)
  have ce : Computable embed :=
    Computable.fst.pair ((ops.1.comp (Computable.const 1) Computable.fst).pair
      ((Computable.const 0).pair Computable.snd))
  refine ⟨fun p _ => decide (TDS (embed p)), Computable₂.mk
    (dec.decide.comp (ce.comp Computable.fst)), ?_⟩
  intro l x hl small _ _
  let f (y : ℚ) := if y ≤ 1/2 then y/l else 1 - (1-y)/l
  intro _
  have hu : l < 1 := lt_trans small (by norm_num)
  rw [← binary_iff l x hl hu f (fun _ => rfl)]
  simp [embed, TDS, hl, hu, apply_ite Rat.cast]

lemma classify (l a b t : ℚ) :
    TDS (l, a, b, t) ↔ 0 < l ∧ l < 1 ∧
      ((a = b ∧ t = b/(1-l)) ∨
       (a ≠ b ∧ 0 < l ∧ l < 1 ∧ ∃ w : ℕ → Bool,
         HasSum (fun i : ℕ => (if w i then 1-(l : ℝ) else 0) * (l : ℝ)^i)
           (((t-b/(1-l))/(a/(1-l)-b/(1-l)) : ℚ) : ℝ))) := by
  constructor
  · rintro ⟨hl, hu, w, hw⟩
    refine ⟨hl, hu, ?_⟩
    by_cases h : a = b
    · subst a
      have sum : HasSum (fun i : ℕ => (b : ℝ) * (l : ℝ)^i) (t : ℝ) := by simpa using hw
      have eq := sum.unique (constant_sum l b hl hu)
      exact Or.inl ⟨rfl, by exact_mod_cast eq⟩
    · exact Or.inr ⟨h, hl, hu, w, (normalize l a b t hl hu h w).mp hw⟩
  · rintro ⟨hl, hu, h⟩
    refine ⟨hl, hu, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨ne, _, _, w, hw⟩
    · exact ⟨fun _ => false, by simpa using constant_sum l a hl hu⟩
    · exact ⟨w, (normalize l a b t hl hu ne w).mpr hw⟩

theorem main : H1 → H2 → type_of% @OMA.S_target_discounted_sum_decidable.main := by
  classical
  intro ops cert
  have l : Computable (@Prod.fst ℚ (ℚ × ℚ × ℚ)) := Computable.fst
  have rest : Computable (@Prod.snd ℚ (ℚ × ℚ × ℚ)) := Computable.snd
  have a := Computable.fst.comp rest
  have b := Computable.fst.comp (Computable.snd.comp rest)
  have t := Computable.snd.comp (Computable.snd.comp rest)
  have d := ops.1.comp (Computable.const 1) l
  have B := ops.2.1.comp b d
  have A := ops.2.1.comp a d
  have x := ops.2.1.comp (ops.1.comp t B) (ops.1.comp A B)
  have nonzero := (le_test ops l (.const 0)).not
  have below := (le_test ops (.const 1) l).not
  have binary := (binary_test ops cert).decide.comp (l.pair x)
  have total := both nonzero (both below
    (either (both (same a b) (same t B)) (both (same a b).not binary.computablePred)))
  apply total.of_eq
  rintro ⟨l, a, b, t⟩
  rw [classify]
  simp only [not_le, ne_eq]

end OMA.R_target_discounted_sum_decidable_R1
