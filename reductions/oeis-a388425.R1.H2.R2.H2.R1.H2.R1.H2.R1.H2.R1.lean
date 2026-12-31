import OMAReductions.R_oeis_a388425_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Credit: @planet-poler-egion, using OpenAI Codex (GPT-6.3 Astra Persistent Standard).
-- Problem: https://oeis.org/A388425 (Jason Yuen), with https://oeis.org/A368558.
-- Statement by @max-otc. Ancestor reductions include @jh005479-sudo and @MBimrose.
-- Related work: @vavo's rectangle and antiperiod methods (LTS notes 2607711,
-- 2607988, 2608457), @wzwzwz9394's note on full factors (2398807), and
-- @Cameron-Lyons's finite ranges and translated intervals in the sibling proofs.

/-!
# Cantor grid counts from interleaved antiperiods with a congruence constraint

For a,d odd, b twice an odd number, and gcd(a,b) = 1, put
n = (3^(a*d)+1)*(3^(b*d)+1)/10. The unconditional formula is

    5*A368558(n) = 10 + (2^a + 2^b)^d + 4*(2^a - 1)^d.

Four orbit values sum to two at each interior grid point. On each residue
class modulo d the digit signs therefore have antiperiod a or b. Conversely,
the two masked sign streams recover the real orbit. Division by five imposes
one congruence across the b-rows, counted with an integral two-valued weight.

This removes an unbounded family in EACH parity class of the step t > 1200.
The theorem unbounded_new_values proves separation from the earlier family
and from the intervals [2^r, 2^r + 33554432]. Both residual goals remain open.
-/

namespace Striped388425

/-- A pair of signs, with ratio 2 or 3, hits every nonzero residue modulo five once. -/
theorem two_sign_filter (K : ZMod 5 → ℤ)
    (hK : ∀ z, K z = if z = 0 then 4 else -1)
    (R u x : ZMod 5) (hR : R = 3 ∨ R = 2) (hu : u ≠ 0) :
    (∑ i : Bool, ∑ j : Bool, K (x + u *
      (R * (if i then 1 else -1) + (if j then 1 else -1)))) = -K x := by
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, hK]
  revert hu hR x u R
  decide

/-- Character sum for any even word length. A zero residue is weighted by 4,
and each nonzero residue by -1, so the recurrence is integral. -/
theorem all_sign_filter (K : ZMod 5 → ℤ)
    (hK : ∀ z, K z = if z = 0 then 4 else -1)
    (R : ZMod 5) (hR : R = 3 ∨ R = 2)
    (u : ZMod 5) (hu : u ≠ 0) (x : ZMod 5) (h : ℕ) :
    (∑ w : Fin (h+h) → Bool, K (x + u * ∑ i : Fin (h+h),
      R ^ (h+h-1-i.val) * (if w i then 1 else -1))) = (-1)^h * K x := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction h generalizing x with
  | zero => simp
  | succ h ih =>
    rw [show h.succ + h.succ = (h+h+1)+1 by omega,
        ← (Fin.consEquiv (fun _ : Fin (h+h+1+1) => Bool)).sum_comp,
        Fintype.sum_prod_type]
    have hne : R ≠ 0 := by rcases hR with rfl|rfl <;> decide
    have hu' : u * R ^ (h+h) ≠ 0 := mul_ne_zero hu (pow_ne_zero _ hne)
    calc
      _ = ∑ i : Bool, ∑ j : Bool, (-1)^h * K (x + (u * R ^ (h+h)) *
            (R * (if i then 1 else -1) + (if j then 1 else -1))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← (Fin.consEquiv (fun _ : Fin (h+h+1) => Bool)).sum_comp,
            Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← ih]
        refine Finset.sum_congr rfl fun w _ => congrArg K ?_
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
                   Fin.val_zero, Fin.val_succ, tsub_zero,
                   Nat.succ_sub_succ_eq_sub, Nat.sub_sub, Nat.add_comm 1]
        rw [pow_succ]
        ring
      _ = _ := by
        simp only [← Finset.mul_sum]
        rw [two_sign_filter K hK R _ x hR hu', pow_succ]
        ring

/-- Tensorise a single-row weight formula. The scale may change independently on each row. -/
theorem stripe_filter {C : Type} [Fintype C] (K : ZMod 5 → ℤ) (g : C → ZMod 5)
    (eig : ℤ) (hg : ∀ x u : ZMod 5, u ≠ 0 → (∑ w, K (x + u * g w)) = eig * K x)
    (d : ℕ) (u : Fin d → ZMod 5) (hu : ∀ i, u i ≠ 0) (x : ZMod 5) :
    (∑ w : Fin d → C, K (x + ∑ i : Fin d, u i * g (w i))) = eig^d * K x := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (d+1) => C)).sum_comp, Fintype.sum_prod_type]
    calc
      _ = ∑ i : C, eig^d * K (x + u 0 * g i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← ih (fun k => u k.succ) (fun k => hu k.succ)]
        refine Finset.sum_congr rfl fun w _ => congrArg K ?_
        rw [Fin.sum_univ_succ]
        simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, add_assoc]
      _ = _ := by rw [← Finset.mul_sum, hg x (u 0) (hu 0), pow_succ, mul_assoc]

theorem zero_trace {C : Type} [Fintype C] (f : C → ZMod 5) :
    (∑ c : C, if f c = 0 then (4 : ℤ) else -1) =
      5 * (Nat.card {c : C // f c = 0} : ℤ) - Fintype.card C := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    _ = ∑ c : C, ((if f c = 0 then (5 : ℤ) else 0) - 1) := by
      apply Finset.sum_congr rfl
      intro c _
      split <;> norm_num
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
      ring

theorem odd_base (d : ℕ) (hd : Odd d) : (3 : ZMod 5) ^ d = 3 ∨ (3 : ZMod 5) ^ d = 2 := by
  obtain ⟨j, rfl⟩ := hd
  obtain h|h := Nat.even_or_odd j
  · obtain ⟨k,rfl⟩ := h
    left
    rw [show 2 * (k+k) + 1 = 4*k+1 by omega, pow_succ, pow_mul,
      show (3 : ZMod 5)^4 = 1 by decide, one_pow, one_mul]
  · obtain ⟨k,rfl⟩ := h
    right
    rw [show 2 * (2*k+1) + 1 = 4*k+3 by omega, pow_add, pow_mul,
      show (3 : ZMod 5)^4 = 1 by decide, one_pow, one_mul]
    decide

/-- Passing the modulus-five test on a collection of independent rows. -/
theorem selected_count (a b d : ℕ) (hd : Odd d) (hb : ∃ h : ℕ, Odd h ∧ b = h + h)
    (g : ((Fin a → Bool) ⊕ (Fin b → Bool)) → ZMod 5)
    (ga : ∀ v, g (.inl v) = 0)
    (gb : ∀ v, g (.inr v) = ∑ i : Fin b, ((3 : ZMod 5)^d) ^ (b-1-i.val) *
                              (if v i then 1 else -1)) :
    5 * Nat.card {w : Fin d → ((Fin a → Bool) ⊕ (Fin b → Bool)) //
      (∑ j : Fin d, (3 : ZMod 5) ^ (d-1-j.val) * g (w j)) = 0} =
      (2^a + 2^b)^d + 4 * (2^a-1)^d := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let K : ZMod 5 → ℤ := fun z => if z = 0 then 4 else -1
  let u : Fin d → ZMod 5 := fun j => 3 ^ (d-1-j.val)
  have hu : ∀ i, u i ≠ 0 := fun i => pow_ne_zero _ (by decide : (3 : ZMod 5) ≠ 0)
  have hg : ∀ x y : ZMod 5, y ≠ 0 → (∑ w, K (x + y * g w)) = ((2:ℤ)^a-1)*K x := by
    intro x y hy
    obtain ⟨h,ho,rfl⟩ := hb
    rw [Fintype.sum_sum_type]
    simp only [ga, gb, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Int.natCast_pow]
    rw [all_sign_filter K (fun _ => rfl) _ (odd_base d hd) y hy x h, ho.neg_one_pow]
    ring
  have he := stripe_filter K g _ hg d u hu 0
  simp only [zero_add] at he
  rw [show K 0 = 4 by simp [K]] at he
  have ht := zero_trace (fun w : Fin d → ((Fin a → Bool) ⊕ (Fin b → Bool)) =>
    ∑ j, u j * g (w j))
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_sum, Int.natCast_pow, Int.natCast_add] at ht
  change 5 * Nat.card {w : Fin d → ((Fin a → Bool) ⊕ (Fin b → Bool)) //
    (∑ j : Fin d, u j * g (w j)) = 0} = _
  zify [show 1 ≤ (2:ℕ)^a from Nat.one_le_pow _ _ (by decide)]
  dsimp [K] at he
  linear_combination he - ht

theorem periodic_predicate (p : ℕ → Prop) (d : ℕ)
    (h : ∀ k, p k ↔ p (k+d)) {i j : ℕ} (e : i ≡ j [MOD d]) :
    p i ↔ p j := by
  have same (x n : ℕ) : p x ↔ p (x+d*n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, ← add_assoc]; exact ih.trans (h _)
  have red (x : ℕ) : p (x%d) ↔ p x := by
    simpa only [Nat.mod_add_div] using same (x%d) (x/d)
  rw [← red i, ← red j, show i % d = j % d from e]

/-- If a rectangle of signs sums to zero, each opposite edge pair is
simultaneously constant or nonconstant. Constant adjacent edges are impossible. -/
theorem four_signs :
    ∀ u v w z : Bool, (if u then (1:ℤ) else -1) + (if v then 1 else -1) +
        (if w then 1 else -1) + (if z then 1 else -1) = 0 →
      (v = u ↔ z = w) ∧ (w = u ↔ z = v) ∧ (v = u → w = u → False) := by
  decide

theorem classify_stripe {a b : ℕ} (hc : Nat.Coprime a b) (f : ℕ → Bool)
    (h : ∀ i, (if f i then (1:ℤ) else -1) + (if f (i+a) then 1 else -1) +
        (if f (i+b) then 1 else -1) + (if f (i+a+b) then 1 else -1) = 0) :
    (∀ i, f (i+a) = !(f i)) ∨ (∀ i, f (i+b) = !(f i)) := by
  have key (i : ℕ) :
      (f (i+a) = f i ↔ f (i+b+a) = f (i+b)) ∧
      (f (i+b) = f i ↔ f (i+a+b) = f (i+a)) ∧
      (f (i+a) = f i → f (i+b) = f i → False) := by
    rw [show i+b+a = i+a+b by omega]
    exact four_signs _ _ _ _ (h i)
  have flip : ∀ x y : Bool, x ≠ (!y) ↔ x = y := by decide
  by_cases ha : ∀ i, f (i+a) = !(f i)
  · exact Or.inl ha
  right
  obtain ⟨i,hi⟩ := not_forall.mp ha
  intro j
  by_contra hj
  obtain ⟨k,ka,kb⟩ := Nat.chineseRemainder hc j i
  apply (key k).2.2
  · exact (periodic_predicate (fun t => f (t+a) = f t) b
      (fun t => (key t).1) kb).mpr ((flip _ _).mp hi)
  · exact (periodic_predicate (fun t => f (t+b) = f t) a
      (fun t => (key t).2.1) ka).mpr ((flip _ _).mp hj)

theorem flip_iterate (n : ℕ) (f : ℕ → Bool) (h : ∀ i, f (i+n) = !(f i)) (j : ℕ) :
    f (n*j) = if Even j then f 0 else !(f 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [Nat.mul_succ, h, ih, Nat.even_add_one]
    by_cases he : Even j <;> simp [he]

theorem incompatible_flips {a b : ℕ} (ha : Odd a) (hb : Even b) (f : ℕ → Bool)
    (h : ∀ i, f (i+a) = !(f i)) (k : ∀ i, f (i+b) = !(f i)) : False := by
  have hn : ¬ Even a := Nat.not_even_iff_odd.mpr ha
  have t := flip_iterate a f h b
  rw [if_pos hb, mul_comm, flip_iterate b f k a, if_neg hn] at t
  cases e : f 0 <;> simp [e] at t

/-- An antiperiodic sequence is freely specified on its first block. -/
theorem anti_extension {n : ℕ} (hn : 0 < n) :
    ∃ e : (Fin n → Bool) ≃ {f : ℕ → Bool // ∀ i, f (i+n) = !(f i)},
      ∀ (v : Fin n → Bool) (i : Fin n), (e v).val i.val = v i := by
  let res : {f : ℕ → Bool // ∀ i, f (i+n) = !(f i)} → (Fin n → Bool) :=
    fun f i => f.val i.val
  have hinj : Function.Injective res := by
    intro f g eq
    apply Subtype.ext
    funext i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < n
      · exact congrFun eq ⟨i,hi⟩
      conv_lhs => rw [← Nat.sub_add_cancel (le_of_not_gt hi), f.prop]
      conv_rhs => rw [← Nat.sub_add_cancel (le_of_not_gt hi), g.prop]
      rw [ih (i-n) (by omega)]
  have hsur : Function.Surjective res := by
    intro v
    let F : ℕ → Bool := fun i =>
      let t := v ⟨i%n,Nat.mod_lt i hn⟩
      if Even (i/n) then t else !t
    have hf (i : ℕ) : F (i+n) = !(F i) := by
      simp only [F, Nat.add_mod_right, Nat.add_div_right _ hn, Nat.even_add_one]
      by_cases he : Even (i/n) <;> simp [he]
    refine ⟨⟨F,hf⟩, ?_⟩
    funext i
    change F i.val = v i
    simp [F, Nat.mod_eq_of_lt i.isLt, Nat.div_eq_of_lt i.isLt]
  let E := Equiv.ofBijective res ⟨hinj,hsur⟩
  exact ⟨E.symm, fun v i => congrFun (E.apply_symm_apply v) i⟩

/-- Disjoint classification of one residue class, keeping track of the
initial digits on the second summand for the modulus-five test. -/
theorem one_stripe {a b : ℕ} (ha : Odd a) (hb : Even b) (hbp : 0 < b) :
    ∃ e : ((Fin a → Bool) ⊕ (Fin b → Bool)) ≃
        {f : ℕ → Bool // (∀ i, f (i+a) = !(f i)) ∨ (∀ i, f (i+b) = !(f i))},
      (∀ v i, (e (.inl v)).val (i+a) = !((e (.inl v)).val i)) ∧
      (∀ v i, (e (.inr v)).val (i+b) = !((e (.inr v)).val i)) ∧
      (∀ v (i : Fin b), (e (.inr v)).val i.val = v i) := by
  obtain ⟨A,_⟩ := anti_extension (n:=a) (by obtain ⟨k,rfl⟩ := ha; omega)
  obtain ⟨B,hB⟩ := anti_extension hbp
  let E : ((Fin a → Bool) ⊕ (Fin b → Bool)) →
      {f : ℕ → Bool // (∀ i, f (i+a) = !(f i)) ∨ (∀ i, f (i+b) = !(f i))} :=
    Sum.elim (fun v => ⟨(A v).val, Or.inl (A v).prop⟩)
      (fun v => ⟨(B v).val, Or.inr (B v).prop⟩)
  have dis (v w) : (A v).val ≠ (B w).val := by
    intro h
    apply incompatible_flips ha hb _ (A v).prop
    rw [h]
    exact (B w).prop
  have hin : Function.Injective E := by
    intro u v h
    cases u with
    | inl x =>
      cases v with
      | inl y =>
        have hv := congrArg Subtype.val h
        exact congrArg Sum.inl (A.injective (Subtype.ext hv))
      | inr y => exact False.elim (dis x y (congrArg Subtype.val h))
    | inr x =>
      cases v with
      | inl y => exact False.elim (dis y x (congrArg Subtype.val h.symm))
      | inr y =>
        have hv := congrArg Subtype.val h
        exact congrArg Sum.inr (B.injective (Subtype.ext hv))
  have hsur : Function.Surjective E := by
    rintro ⟨f,h|h⟩
    · refine ⟨.inl (A.symm ⟨f,h⟩), Subtype.ext ?_⟩
      have hv := congrArg Subtype.val (A.apply_symm_apply ⟨f,h⟩)
      exact hv
    · refine ⟨.inr (B.symm ⟨f,h⟩), Subtype.ext ?_⟩
      have hv := congrArg Subtype.val (B.apply_symm_apply ⟨f,h⟩)
      exact hv
  exact ⟨Equiv.ofBijective E ⟨hin,hsur⟩, fun v => (A v).prop, fun v => (B v).prop, hB⟩

theorem interleave_rows {a b d : ℕ} (hd : 0 < d) (hc : Nat.Coprime a b)
    (E : ((Fin a → Bool) ⊕ (Fin b → Bool)) ≃
        {f : ℕ → Bool // (∀ i, f (i+a) = !(f i)) ∨ (∀ i, f (i+b) = !(f i))}) :
    ∃ encode : (Fin d → ((Fin a → Bool) ⊕ (Fin b → Bool))) → (ℕ → Bool),
      Function.Injective encode ∧
      (∀ w (j : Fin d) k, encode w (j.val + d*k) = (E (w j)).val k) ∧
      (∀ f : ℕ → Bool, (∀ i,
          (if f i then (1 : ℤ) else -1) +
          (if f (i+a*d) then 1 else -1) +
          (if f (i+b*d) then 1 else -1) +
          (if f (i+a*d+b*d) then 1 else -1) = 0) →
        ∃ w, encode w = f) := by
  let enc (w : Fin d → ((Fin a → Bool) ⊕ (Fin b → Bool))) (i : ℕ) :=
    (E (w ⟨i % d, Nat.mod_lt _ hd⟩)).val (i / d)
  have get (w) (j : Fin d) (k : ℕ) : enc w (j.val + d*k) = (E (w j)).val k := by
    simp [enc, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hd,
        Nat.mod_eq_of_lt j.isLt, Nat.div_eq_of_lt j.isLt]
  refine ⟨enc, ?_, get, ?_⟩
  · intro x y h
    funext j
    apply E.injective
    apply Subtype.ext
    funext i
    rw [← get, ← get, h]
  · intro f h
    have row (j : Fin d) :
        (∀ i, f (j.val + d*(i+a)) = !(f (j.val + d*i))) ∨
        (∀ i, f (j.val + d*(i+b)) = !(f (j.val + d*i))) := by
      refine classify_stripe hc (fun i => f (j.val + d*i)) ?_
      intro i
      simp only [mul_add, ← add_assoc, mul_comm d a, mul_comm d b]
      exact h _
    let w := fun j : Fin d => E.symm ⟨fun i => f (j.val + d*i), row j⟩
    refine ⟨w, ?_⟩
    funext k
    let j : Fin d := ⟨k % d, Nat.mod_lt k hd⟩
    have idk : j.val + d * (k/d) = k := Nat.mod_add_div _ _
    calc
      enc w k = enc w (j.val + d*(k/d)) := by rw [idk]
      _ = f (j.val + d*(k/d)) := by rw [get]; simp [w]
      _ = f k := by rw [idk]

/-- Mathlib's Cantor equivalence reads exactly the two branches of the orbit. -/
theorem orbit_eq (x : cantorSet) (i : ℕ) :
    (cantorSequence x.val).get (i+1) = 3 * (cantorSequence x.val).get i -
      (if cantorSetEquivNatToBool x i then 2 else 0) := by
  change (cantorSequence x.val).get (i+1) = 3 * (cantorSequence x.val).get i -
    (if (cantorToBinary x.val).get i then 2 else 0)
  simp only [cantorToBinary, cantorSequence, Stream'.get_map, Stream'.get_succ_iterate', cantorStep]
  split_ifs <;> simp_all

theorem strict_integer_orbit {n : ℕ} (hn : 0 < n) (h3 : ¬ 3 ∣ n)
    (f : ℕ → ℝ) (w : ℕ → Bool)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hs : ∀ i, f (i+1) = 3*f i - (if w i then 2 else 0))
    (hl : 0 < f 0) (hu : f 0 < 1)
    (h0 : ∃ j : ℤ, (n:ℝ) * f 0 = j) (i : ℕ) :
    ∃ j : ℤ, (n:ℝ) * f i = j ∧ 0 < j ∧ j < n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h3' : ¬ (3:ℤ) ∣ n := by exact_mod_cast h3
  induction i with
  | zero =>
    obtain ⟨j,hj⟩ := h0
    have h1 : (0:ℝ) < (j:ℝ) := by rw [← hj]; exact mul_pos hn' hl
    have h2 : (j:ℝ) < n := by rw [← hj]; exact mul_lt_of_lt_one_right hn' hu
    exact ⟨j,hj,by exact_mod_cast h1,by exact_mod_cast h2⟩
  | succ i ih =>
    obtain ⟨j,hj,hjl,hju⟩ := ih
    have h1 : (0:ℝ) ≤ n * f (i+1) := mul_nonneg hn'.le (hf _).1
    have h2 : (n:ℝ) * f (i+1) ≤ n := mul_le_of_le_one_right hn'.le (hf _).2
    rcases h : w i with _|_
    · have hx : (n:ℝ) * f (i+1) = ((3*j:ℤ):ℝ) := by
        rw [hs,h]; simp; linarith
      rw [hx] at h2
      have h2' : 3*j ≤ (n:ℤ) := by exact_mod_cast h2
      exact ⟨3*j,hx,by omega,by omega⟩
    · have hx : (n:ℝ) * f (i+1) = ((3*j-2*(n:ℤ):ℤ):ℝ) := by
        rw [hs,h]; simp; linarith
      rw [hx] at h1
      have h1' : 0 ≤ 3*j-2*(n:ℤ) := by exact_mod_cast h1
      exact ⟨3*j-2*(n:ℤ),hx,by omega,by omega⟩

theorem orbit_prefix_even (f : ℕ → ℝ) (w : ℕ → Bool)
    (hs : ∀ i, f (i+1) = 3*f i - (if w i then 2 else 0)) (i k : ℕ) :
    ∃ j : ℤ, f (i+k) = 3^k * f i - 2*j := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨3*j + (if w (i+k) then 1 else 0), ?_⟩
    rw [← add_assoc, hs, hj, pow_succ]
    cases h : w (i+k) <;> simp <;> ring

/-- Strict interior grid points give a sum of four orbit entries in (0,4).
It is an even integer, hence exactly two. -/
theorem interior_rectangle {n r s : ℕ} (hn : 0 < n) (h3 : ¬ 3 ∣ n)
    (hns : 10*n = (3^r+1)*(3^s+1))
    (f : ℕ → ℝ) (w : ℕ → Bool)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hs : ∀ i, f (i+1) = 3*f i - (if w i then 2 else 0))
    (hl : 0 < f 0) (hu : f 0 < 1)
    (h0 : ∃ j : ℤ, (n:ℝ) * f 0 = j) (i : ℕ) :
    f i + f (i+r) + f (i+s) + f (i+r+s) = 2 := by
  have hns' : (10:ℝ)*n = (3^r+1)*(3^s+1) := by exact_mod_cast hns
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨j,hj,hjl,hju⟩ := strict_integer_orbit hn h3 f w hf hs hl hu h0 i
  obtain ⟨u,pu⟩ := orbit_prefix_even f w hs i r
  obtain ⟨v,pv⟩ := orbit_prefix_even f w hs i s
  obtain ⟨z,pz⟩ := orbit_prefix_even f w hs i (r+s)
  rw [← add_assoc, pow_add] at pz
  let t : ℤ := 5*j-u-v-z
  have hp : f i + f (i+r) + f (i+s) + f (i+r+s) = 2*t := by
    rw [pu,pv,pz]
    dsimp [t]
    push_cast
    linear_combination 10 * hj - f i * hns'
  have fi : 0 < f i ∧ f i < 1 := by
    have hjr : (0:ℝ) < j := by exact_mod_cast hjl
    have hjs : (j:ℝ) < n := by exact_mod_cast hju
    constructor
    · exact pos_of_mul_pos_right (hj.symm ▸ hjr) hn'.le
    · exact (mul_lt_mul_iff_right₀ hn').mp (by rw [mul_one,hj]; exact hjs)
  have ht : (0:ℝ) < t ∧ (t:ℝ) < 2 := by
    constructor <;> linarith [hf (i+r),hf (i+s),hf (i+r+s)]
  have ht' : (0:ℤ) < t ∧ t < 2 := by exact_mod_cast ht
  rw [hp, show t = 1 by omega]
  norm_num

theorem digits_of_rectangle {r s : ℕ} (f : ℕ → ℝ) (w : ℕ → Bool)
    (hs : ∀ i, f (i+1) = 3*f i - (if w i then 2 else 0))
    (h : ∀ i, f i + f (i+r) + f (i+s) + f (i+r+s) = 2) (i : ℕ) :
    (if w i then (1:ℤ) else -1) + (if w (i+r) then 1 else -1) +
    (if w (i+s) then 1 else -1) + (if w (i+r+s) then 1 else -1) = 0 := by
  have ht := h (i+1)
  rw [show i+1+r+s = i+r+s+1 by omega, show i+1+r = i+r+1 by omega,
    show i+1+s = i+s+1 by omega, hs,hs,hs,hs] at ht
  have hp (x : Bool) : (((if x then 1 else -1) : ℤ) : ℝ) = (if x then 2 else 0)-1 := by
    cases x <;> norm_num
  apply Int.cast_injective (α:=ℝ)
  simp only [Int.cast_add, hp, Int.cast_zero]
  linarith [h i]

/-- Integer numerator for a signed antiperiodic component, with no
restrictions on the digits beyond the sign reversal. -/
theorem anti_numerator {r : ℕ} (u : ℕ → ℤ) (hu : ∀ i, u (i+r) = -u i) :
    ∃ U : ℕ → ℤ,
      U 0 = (∑ k ∈ Finset.range r, (3:ℤ)^(r-1-k)*u k) ∧
      (∀ i, U (i+r) = -U i) ∧
      (∀ i, U (i+1) = 3*U i - (3^r+1)*u i) := by
  let U (i : ℕ) := ∑ k ∈ Finset.range r, (3:ℤ)^(r-1-k)*u (i+k)
  refine ⟨U, by simp [U], ?_, ?_⟩
  · intro i
    dsimp [U]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show i+r+k = i+k+r by omega, hu, mul_neg]
  intro i
  let t (k : ℕ) := (3:ℤ)^(r-k)*u (i+k)
  have h1 : ∑ k ∈ Finset.range (r+1), t k = 3*U i + u (i+r) := by
    rw [Finset.sum_range_succ]
    dsimp [U,t]
    rw [Finset.mul_sum, tsub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [show r-k = r-1-k+1 by omega, pow_succ',mul_assoc]
  have h2 : ∑ k ∈ Finset.range (r+1), t k = U (i+1) + 3^r*u i := by
    rw [Finset.sum_range_succ']
    dsimp [U,t]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show r-(k+1) = r-1-k by omega, show i+(k+1)=i+1+k by omega]
  rw [h1,hu] at h2
  linarith

theorem anti_abs_bound {r : ℕ} (hr : 0 < r) (u : ℕ → ℝ) (hu : ∀ i, u (i+r) = -u i) :
    ∃ M : ℝ, ∀ i, |u i| ≤ M := by
  refine ⟨∑ k ∈ Finset.range r, |u k|, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < r
    · exact Finset.single_le_sum (f:=fun j => |u j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr hi)
    rw [← Nat.sub_add_cancel (le_of_not_gt hi), hu, abs_neg]
    exact ih _ (by omega)

theorem bounded_geometric_zero (L : ℕ → ℝ) (M : ℝ)
    (hl : ∀ i, |L i| ≤ M) (he : ∀ i, L (i+1) = 3*L i) : L 0 = 0 := by
  have hm (i : ℕ) : L i = 3^i * L 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [he,ih,pow_succ',mul_assoc]
  by_contra h
  have hp := abs_pos.mpr h
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (M / |L 0|) (by norm_num : (1:ℝ) < 3)
  have ht := hl i
  rw [hm, abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 3)] at ht
  exact (not_lt_of_ge ht) ((div_lt_iff₀ hp).mp hi)

/-- A direct lift of the two interleaved components to the actual real orbit.
No convergence assumption or preselected ternary expansion is needed. -/
theorem stripe_lift {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (f : ℕ → ℝ) (w : ℕ → Bool) (u v : ℕ → ℤ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hst : ∀ i, f (i+1) = 3*f i - (if w i then 2 else 0))
    (hu : ∀ i, u (i+r) = -u i) (hv : ∀ i, v (i+s) = -v i)
    (hw : ∀ i, u i + v i = (if w i then 1 else -1)) :
    ∃ m : ℤ, (3^r+1)*(3^s+1)*(f 0-1/2) =
      (3^s+1)*m + (3^r+1) * ((∑ k ∈ Finset.range s, (3:ℤ)^(s-1-k)*v k : ℤ) : ℝ) := by
  obtain ⟨U,_,hU,tU⟩ := anti_numerator u hu
  obtain ⟨V,hV0,hV,tV⟩ := anti_numerator v hv
  let A : ℝ := 3^r+1
  let B : ℝ := 3^s+1
  let L (i : ℕ) := A*B*(f i-1/2)-B*U i-A*V i
  have step (i : ℕ) : L (i+1) = 3*L i := by
    have hi : (if w i then (2:ℝ) else 0) = (u i : ℝ) + v i + 1 := by
      rw [← Int.cast_add, hw]
      cases w i <;> norm_num
    dsimp [L,A,B]
    rw [tU,tV,hst,hi]
    push_cast
    ring
  obtain ⟨M,hM⟩ := anti_abs_bound hr (fun i => B * U i) (by intro i; simp [hU])
  obtain ⟨N,hN⟩ := anti_abs_bound hs (fun i => A * V i) (by intro i; simp [hV])
  have bound (i : ℕ) : |L i| ≤ A*B + M + N := by
    have h : |f i - 1/2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hf i]
    have hab : 0 ≤ A*B := by dsimp [A,B]; positivity
    have ha : |A*B*(f i-1/2)| ≤ A*B := by
      rw [abs_mul, abs_of_nonneg hab]; exact mul_le_of_le_one_right hab h
    rw [abs_le]
    dsimp [L]
    constructor <;> linarith [abs_le.mp ha, abs_le.mp (hM i), abs_le.mp (hN i)]
  have hz := bounded_geometric_zero L _ bound step
  refine ⟨U 0, ?_⟩
  rw [← hV0]
  dsimp [L,A,B] at hz
  linarith

theorem mixed_interior (f : ℕ → ℝ) (w : ℕ → Bool)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hst : ∀ i, f (i+1) = 3*f i - (if w i then 2 else 0))
    (h : ∃ k, w k = !(w 0)) : 0 < f 0 ∧ f 0 < 1 := by
  by_contra hn
  obtain ⟨k,hk⟩ := h
  have hbd : f 0 = 0 ∨ f 0 = 1 := by
    rcases (hf 0).1.eq_or_lt with h|h
    · exact Or.inl h.symm
    · exact Or.inr ((hf 0).2.eq_or_lt.elim id (fun t => False.elim (hn ⟨h,t⟩)))
  have hs (i : ℕ) (hi : f i = f 0) : w i = decide (f 0 = 1) ∧ f (i+1) = f 0 := by
    have hz := hf (i+1)
    rw [hst,hi] at hz ⊢
    rcases hbd with h|h <;> cases e : w i <;> simp [e,h] at hz ⊢ <;> linarith
  have h0 (i : ℕ) : f i = f 0 := by
    induction i with
    | zero => rfl
    | succ i hi => exact (hs i hi).2
  rw [(hs k (h0 k)).1,(hs 0 rfl).1] at hk
  cases e : decide (f 0 = 1) <;> simp [e] at hk

theorem criterion_five {A B n : ℕ} (hn : 10*n = A*B)
    (ha : 2 ∣ A) (hb : 2 ∣ B) (h5a : (A : ZMod 5) ≠ 0) (h5b : (B : ZMod 5) = 0)
    (x : ℝ) (u v : ℤ)
    (hx : (A:ℝ)*B*(x-1/2) = B*u + A*v) :
    (∃ j : ℤ, (n:ℝ)*x = j) ↔ (v : ZMod 5) = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let t : ℤ := 5*n + B*u + A*v
  have ht : 10*((n:ℝ)*x) = t := by
    have he : 10*(n:ℝ) = A*B := by exact_mod_cast hn
    dsimp [t]
    push_cast
    linear_combination hx + (x-1/2)*he
  have h2 : (2:ℤ) ∣ t := by
    have h4 : 4 ∣ 10*n := by rw [hn]; exact Nat.mul_dvd_mul ha hb
    have he : (2:ℤ) ∣ n := by exact_mod_cast (show 2 ∣ n by omega)
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right he _)
      (dvd_mul_of_dvd_left (by exact_mod_cast hb) _)) (dvd_mul_of_dvd_left (by exact_mod_cast ha) _)
  have five : (5:ℤ) ∣ t ↔ (v:ZMod 5) = 0 := by
    have hh : (t:ZMod 5) = A * (v:ZMod 5) := by
      dsimp [t]
      push_cast
      rw [h5b, show (5:ZMod 5) = 0 by decide]
      ring
    have he := ZMod.intCast_zmod_eq_zero_iff_dvd t 5
    norm_num only [Nat.cast_ofNat] at he
    rw [← he, hh, mul_eq_zero, or_iff_right h5a]
  rw [← five]
  constructor
  · rintro ⟨j,hj⟩
    have hj' : t = 10*j := by
      apply Int.cast_injective (α:=ℝ)
      push_cast
      rw [← ht,hj]
    omega
  · intro h
    obtain ⟨j,hj⟩ := (show (10:ℤ) ∣ t by omega)
    rw [hj] at ht
    push_cast at ht
    exact ⟨j,by linarith⟩

theorem rectangular_sum (b d : ℕ) (f : ℕ → ZMod 5) :
    (∑ k ∈ Finset.range (b*d), f k) =
      ∑ i : Fin b, ∑ j : Fin d, f (j.val + d*i.val) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun k => f (b*d + k)) d]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm,add_comm]

theorem weighted_rectangle (b d : ℕ) (v : ℕ → ℤ) :
    (((∑ k ∈ Finset.range (b*d), (3:ℤ)^(b*d-1-k)*v k : ℤ) : ZMod 5)) =
      ∑ j : Fin d, (3:ZMod 5)^(d-1-j.val) *
        ∑ i : Fin b, ((3:ZMod 5)^d)^(b-1-i.val) * v (j.val + d*i.val) := by
  push_cast
  rw [rectangular_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← pow_mul, ← pow_add]
  have he : b*d-1-(j.val + d*i.val) = d-1-j.val+d*(b-1-i.val) := by
    have hj := j.isLt
    have hi := i.isLt
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, mul_comm d b]
    have hm := Nat.mul_le_mul_right d hi
    rw [Nat.succ_mul, mul_comm i.val d] at hm
    omega
  rw [he]

/-- Separate the two antiperiodic components. Only the second contributes
to the residue, and its first block is explicitly known. -/
theorem split_signs {a b d : ℕ} (hd : 0 < d)
    (E : ((Fin a → Bool) ⊕ (Fin b → Bool)) ≃
        {f : ℕ → Bool // (∀ i, f (i+a) = !(f i)) ∨ (∀ i, f (i+b) = !(f i))})
    (hA : ∀ v i, (E (.inl v)).val (i+a) = !((E (.inl v)).val i))
    (hB : ∀ v i, (E (.inr v)).val (i+b) = !((E (.inr v)).val i))
    (hB0 : ∀ v (i : Fin b), (E (.inr v)).val i.val = v i)
    (g : ((Fin a → Bool) ⊕ (Fin b → Bool)) → ZMod 5)
    (ga : ∀ v, g (.inl v) = 0)
    (gb : ∀ v, g (.inr v) = ∑ i : Fin b, ((3 : ZMod 5)^d) ^ (b-1-i.val) *
                              (if v i then 1 else -1))
    (z : Fin d → ((Fin a → Bool) ⊕ (Fin b → Bool))) (w : ℕ → Bool)
    (hw : ∀ (j : Fin d) k, w (j.val+d*k) = (E (z j)).val k) :
    (∃ k, w k = !(w 0)) ∧ ∃ u v : ℕ → ℤ,
      (∀ i, u (i+a*d) = -u i) ∧ (∀ i, v (i+b*d) = -v i) ∧
      (∀ i, u i + v i = (if w i then 1 else -1)) ∧
      (((∑ k ∈ Finset.range (b*d), (3:ℤ)^(b*d-1-k)*v k : ℤ) : ZMod 5)) =
        ∑ j : Fin d, (3:ZMod 5)^(d-1-j.val) * g (z j) := by
  constructor
  · let j : Fin d := ⟨0,hd⟩
    have hh (k : ℕ) : w (d*k) = (E (z j)).val k := by simpa [j] using hw j k
    have h0 : w 0 = (E (z j)).val 0 := by simpa using hh 0
    cases he : z j with
    | inl x => exact ⟨d*a,by rw [hh,h0,he]; simpa using hA x 0⟩
    | inr x => exact ⟨d*b,by rw [hh,h0,he]; simpa using hB x 0⟩
  let tag (i : ℕ) := (z ⟨i%d,Nat.mod_lt i hd⟩).isRight
  let D (i : ℕ) : ℤ := if w i then 1 else -1
  let u (i : ℕ) : ℤ := if tag i then 0 else D i
  let v (i : ℕ) : ℤ := if tag i then D i else 0
  have tagged (j : Fin d) (k : ℕ) : tag (j.val+d*k) = (z j).isRight := by
    simp [tag,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  have reach (P : ℕ → Prop) (h : ∀ j : Fin d, ∀ k : ℕ, P (j.val+d*k)) : ∀ i, P i := by
    intro i
    have hi := h ⟨i%d,Nat.mod_lt i hd⟩ (i/d)
    simpa only [Nat.mod_add_div] using hi
  have minus : ∀ x : Bool, (if !x then (1:ℤ) else -1) = -(if x then 1 else -1) := by decide
  refine ⟨u,v,reach _ ?_,reach _ ?_,?_,?_⟩
  · intro j k
    rw [show j.val+d*k+a*d = j.val+d*(k+a) by ring]
    cases he : z j <;> simp only [u, D, tagged, hw, he, hA, minus] <;> simp
  · intro j k
    rw [show j.val+d*k+b*d = j.val+d*(k+b) by ring]
    cases he : z j <;> simp only [v, D, tagged, hw, he, hB, minus] <;> simp
  · intro i
    cases ht : tag i <;> simp [u,v,D,ht]
  rw [weighted_rectangle]
  refine Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  cases he : z j with
  | inl y => simp [ga,v,tagged,he]
  | inr y =>
    rw [gb]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [v,D,tagged,hw,he,hB0]
    cases y k <;> simp

/-- Count the interior using an injective coding of Cantor points, then restore
the two endpoints. All indices are counted, without a coprimality filter. -/
theorem grid_cardinality {W : Type} {n : ℕ} (hn : 0 < n)
    (E : W → cantorSet) (hin : Function.Injective E) (P : W → Prop)
    (hint : ∀ w, 0 < (E w).val ∧ (E w).val < 1)
    (he : ∀ w, (∃ j : ℤ, (n:ℝ)*(E w).val = j) ↔ P w)
    (hs : ∀ x : cantorSet, 0 < x.val → x.val < 1 →
      (∃ j : ℤ, (n:ℝ)*x.val = j) → ∃ w, E w = x) :
    {i : ℕ | i ≤ n ∧ ((i:ℝ) / (n:ℝ)) ∈ cantorSet}.ncard =
        Nat.card {w : W // P w} + 2 := by
  classical
  let S := {x : cantorSet | 0 < x.val ∧ x.val < 1 ∧
      ∃ j : ℤ, (n:ℝ)*x.val = j}
  let I := {i : ℕ | 0 < i ∧ i < n ∧ ((i:ℝ)/(n:ℝ)) ∈ cantorSet}
  have cs : {w : W | P w}.ncard = S.ncard := by
    apply Set.ncard_congr (fun w _ => E w)
    · intro w hw
      exact ⟨(hint w).1, (hint w).2, (he w).mpr hw⟩
    · exact fun _ _ _ _ h => hin h
    · intro x hx
      obtain ⟨w,hw⟩ := hs x hx.1 hx.2.1 hx.2.2
      exact ⟨w, (he w).mp (hw.symm ▸ hx.2.2), hw⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ci : I.ncard = S.ncard := by
    refine Set.ncard_congr (fun i hi => (⟨(i:ℝ)/(n:ℝ),hi.2.2⟩ : cantorSet)) ?_ ?_ ?_
    · intro i hi
      have hl := hi.1
      have hu := hi.2.1
      refine ⟨div_pos (by exact_mod_cast hl) hn', (div_lt_one hn').mpr (by exact_mod_cast hu),
        (i : ℤ), ?_⟩
      simp only [Int.cast_natCast]
      exact mul_div_cancel₀ _ hn'.ne'
    · intro i j _ _ h
      have hx : (i:ℝ)/(n:ℝ) = (j:ℝ)/(n:ℝ) := congrArg Subtype.val h
      exact_mod_cast (div_left_inj' hn'.ne').mp hx
    · rintro x ⟨h0,h1,j,hj⟩
      have hpos : (0:ℝ) < (j:ℝ) := by rw [← hj]; exact mul_pos hn' h0
      have hlt : (j:ℝ) < n := by rw [← hj]; exact mul_lt_of_lt_one_right hn' h1
      have hp : (0:ℤ) < j := by exact_mod_cast hpos
      have hq : j < (n:ℤ) := by exact_mod_cast hlt
      have heq : (j.toNat:ℝ)/n = x.val := by
        apply (div_eq_iff hn'.ne').mpr
        rw [mul_comm, hj]
        exact_mod_cast Int.toNat_of_nonneg hp.le
      have hm : j.toNat ∈ I := ⟨by omega,by omega,heq.symm ▸ x.prop⟩
      exact ⟨j.toNat,hm,Subtype.ext heq⟩
  have one_mem : (1:ℝ) ∈ cantorSet := by
    apply Set.mem_iInter.mpr
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact Or.inr ⟨1,ih,by norm_num⟩
  have unions : {i : ℕ | i ≤ n ∧ ((i:ℝ)/(n:ℝ)) ∈ cantorSet} = insert 0 (insert n I) := by
    ext i
    by_cases h0 : i = 0
    · subst i; simp [zero_mem_cantorSet]
    by_cases h1 : i = n
    · subst i; simp [div_self hn'.ne',one_mem]
    simp only [I,Set.mem_insert_iff,Set.mem_ofPred_eq]
    have ht : i ≤ n ↔ i < n := by omega
    simp [ht,h0,h1,Nat.pos_of_ne_zero h0]
  have hfin : I.Finite := (Set.finite_Iio n).subset (fun i hi => hi.2.1)
  have hz : 0 ∉ insert n I := by simp [I, hn.ne]
  have ht : n ∉ I := by simp [I]
  rw [unions, Set.ncard_insert_of_notMem hz (hfin.insert n),
      Set.ncard_insert_of_notMem ht hfin, ci, ← cs]
  change _ = Nat.card ↥{w : W | P w} + 2
  rw [Nat.card_coe_set_eq]

theorem denominator_data {a b d : ℕ} (ha : Odd a) (hd : Odd d)
    (hb : ∃ h : ℕ, Odd h ∧ b = h+h) :
    let A : ℕ := 3^(a*d)+1
    let B : ℕ := 3^(b*d)+1
    let n := (A*B)/10
    0 < n ∧ ¬ 3 ∣ n ∧ 10*n = A*B ∧ 2 ∣ A ∧ 2 ∣ B ∧
      (A : ZMod 5) ≠ 0 ∧ (B : ZMod 5) = 0 := by
  intro A B n
  have hA : (A:ZMod 5) ≠ 0 := by
    dsimp [A]
    push_cast
    rcases odd_base _ (ha.mul hd) with h|h <;> rw [h] <;> decide
  obtain ⟨h,hh,he⟩ := hb
  have hB : (B:ZMod 5) = 0 := by
    dsimp [B]
    push_cast
    rw [he,add_mul,pow_add]
    rcases odd_base _ (hh.mul hd) with h|h <;> rw [h] <;> decide
  have h2 (k : ℕ) : 2 ∣ 3^k + 1 := by
    have hh3 : Odd ((3:ℕ)^k) := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow
    obtain ⟨j,hj⟩ := hh3
    omega
  have ha2 : 2 ∣ A := h2 _
  have hb2 : 2 ∣ B := h2 _
  have hb5 : 5 ∣ B := (ZMod.natCast_eq_zero_iff B 5).mp hB
  have h10 : 10*n = A*B := Nat.mul_div_cancel' (Nat.mul_dvd_mul ha2 hb5)
  have hp : 0 < A*B := by dsimp [A,B]; positivity
  have hs (j : ℕ) (hj : 0 < j) : ¬ 3 ∣ 3^j+1 := by
    have := dvd_pow_self 3 hj.ne'
    omega
  have ha' : 0 < a := by obtain ⟨l,hl⟩ := ha; omega
  have hd' : 0 < d := by obtain ⟨l,hl⟩ := hd; omega
  have hb' : 0 < b := by obtain ⟨l,hl⟩ := hh; omega
  refine ⟨by omega,?_,h10,ha2,hb2,hA,hB⟩
  intro h3
  have h3' : 3 ∣ A*B := h10 ▸ dvd_mul_of_dvd_right h3 10
  exact (Nat.prime_three.dvd_mul.mp h3').elim
    (hs _ (Nat.mul_pos ha' hd')) (hs _ (Nat.mul_pos hb' hd'))

/-- Exact mixed-stripe formula. The division by five couples all the
interleaved antiperiodic components, even when their common spacing is large. -/
theorem striped_count {a b d : ℕ} (ha : Odd a) (hd : Odd d)
    (hb : ∃ h : ℕ, Odd h ∧ b = h+h) (hc : Nat.Coprime a b) :
    let n : ℕ := (3^(a*d)+1)*(3^(b*d)+1)/10
    5 * {i : ℕ | i ≤ n ∧ (i:ℝ)/n ∈ cantorSet}.ncard =
      10 + (2^a + 2^b)^d + 4 * (2^a-1)^d := by
  classical
  intro n
  have hap : 0 < a := by obtain ⟨j,hj⟩ := ha; omega
  have hdp : 0 < d := by obtain ⟨j,hj⟩ := hd; omega
  have hbp : 0 < b := by obtain ⟨h,⟨k,hk⟩,h'⟩ := hb; omega
  have hbe : Even b := by obtain ⟨h,_,h'⟩ := hb; exact ⟨h,h'⟩
  obtain ⟨hn,h3,hns,h2a,h2b,h5a,h5b⟩ := denominator_data ha hd hb
  obtain ⟨E,hA,hB,hB0⟩ := one_stripe ha hbe hbp
  obtain ⟨encode,hin,get,sur⟩ := interleave_rows hdp hc E
  let C := (Fin a → Bool) ⊕ (Fin b → Bool)
  let g : C → ZMod 5 := Sum.elim (fun _ => 0) (fun y =>
    ∑ i : Fin b, ((3 : ZMod 5)^d) ^ (b-1-i.val) * (if y i then 1 else -1))
  let P (z : Fin d → C) := (∑ j : Fin d, (3:ZMod 5)^(d-1-j.val) * g (z j)) = 0
  let F := fun z => cantorSetEquivNatToBool.symm (encode z)
  have inject : Function.Injective F := cantorSetEquivNatToBool.symm.injective.comp hin
  have property (z : Fin d → C) :
      (0 < (F z).val ∧ (F z).val < 1) ∧
        ((∃ j : ℤ, (n:ℝ)*(F z).val = j) ↔ P z) := by
    let f := (cantorSequence (F z).val).get
    have hf (i : ℕ) : 0 ≤ f i ∧ f i ≤ 1 :=
      cantorSet_subset_unitInterval (cantorSequence_mem_cantorSet (F z).prop i)
    have hstep (i : ℕ) : f (i+1) = 3*f i - (if encode z i then 2 else 0) := by
      have hh := orbit_eq (F z) i
      rw [show cantorSetEquivNatToBool (F z) = encode z from
        cantorSetEquivNatToBool.apply_symm_apply _] at hh
      exact hh
    obtain ⟨nonconst,u,v,hu,hv,hw,ht⟩ :=
      split_signs hdp E hA hB hB0 g (fun _ => rfl) (fun _ => rfl) z (encode z) (get z)
    refine ⟨mixed_interior f (encode z) hf hstep nonconst, ?_⟩
    obtain ⟨m,hm⟩ := stripe_lift (Nat.mul_pos hap hdp) (Nat.mul_pos hbp hdp)
        f (encode z) u v hf hstep hu hv hw
    have he := criterion_five hns h2a h2b h5a h5b (f 0) m
      (∑ k ∈ Finset.range (b*d), (3:ℤ)^(b*d-1-k)*v k)
      (by push_cast; push_cast at hm; exact hm)
    rw [ht] at he
    exact he
  have cover (x : cantorSet) (hl : 0 < x.val) (hu : x.val < 1)
      (hj : ∃ j : ℤ, (n:ℝ)*x.val = j) : ∃ w, F w = x := by
    let f := (cantorSequence x.val).get
    have hf (i : ℕ) : 0 ≤ f i ∧ f i ≤ 1 :=
      cantorSet_subset_unitInterval (cantorSequence_mem_cantorSet x.prop i)
    have hrect := interior_rectangle hn h3 hns f _ hf (orbit_eq x) hl hu hj
    obtain ⟨w,hw⟩ := sur _ (digits_of_rectangle f _ (orbit_eq x) hrect)
    exact ⟨w, cantorSetEquivNatToBool.symm_apply_eq.mpr hw⟩
  have hcard := grid_cardinality hn F inject P (fun z => (property z).1)
    (fun z => (property z).2) cover
  have hm := selected_count a b d hd hb g (fun _ => rfl) (fun _ => rfl)
  change 5 * Nat.card {z : Fin d → C // P z} = _ at hm
  rw [hcard, mul_add, hm]
  ring

/-- The infinite subfamilies below miss even the unrestricted windows of
width 2^25 above a power of two. This separates their values from the known
finite ranges and the displayed power-of-two translations. -/
theorem outside_windows {a b d F : ℕ} (hab : (a = 1 ∧ d = 5) ∨ (a = 3 ∧ d = 3))
    (hb : 10 ≤ b)
    (hF : 5*F = 10 + (2^a + 2^b)^d + 4*(2^a-1)^d) (r : ℕ) :
    F < 2^r ∨ 2^r + 33554432 < F := by
  have hs : 30 ≤ b*d := by rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have low : 2^(b*d) ≤ 5*F := by
    rw [hF,pow_mul]
    have he : ((2:ℕ)^b)^d ≤ (2^a+2^b)^d := Nat.pow_le_pow_left (Nat.le_add_left _ _) _
    omega
  by_cases hr : r+3 ≤ b*d
  · right
    have hl : 2^30 ≤ 2^(b*d) := Nat.pow_le_pow_right (by decide) hs
    have ht : 2^r * 8 ≤ 2^(b*d) := by
      rw [show 8 = (2:ℕ)^3 by decide, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) hr
    omega
  left
  have top : 2^(b*d) ≤ 2^r * 4 := by
    rw [show 4 = (2:ℕ)^2 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 1024 ≤ (2:ℕ)^b := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hb
  have hu : 4*(5*F) < 5*2^(b*d) := by
    rw [hF,pow_mul]
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hp
    rw [hy]
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;>
      linarith only [Nat.zero_le y, Nat.zero_le (y^2), Nat.zero_le (y^3), Nat.zero_le (y^4), Nat.zero_le (y^5)]
  omega

theorem prior_residue (j : ℕ) (hj : 1 ≤ j) :
    (32^(2*j) - 1)/11 + 1 ≡ 30 [MOD 32] := by
  have h : (32:ℕ)^(2*j) ≡ 1 [MOD 11] := by
    rw [pow_mul]
    simpa using (show (32:ℕ)^2 ≡ 1 [MOD 11] by decide).pow j
  have hp : 1 ≤ (32:ℕ)^(2*j) := Nat.one_le_pow _ _ (by decide)
  have hd := (Nat.modEq_iff_dvd' hp).mp h.symm
  have ht := Nat.div_mul_cancel hd
  have hm := dvd_pow_self (32:ℕ) (show 2*j ≠ 0 by omega)
  change ((32^(2*j) - 1)/11 + 1) % 32 = 30 % 32
  omega

theorem family_residue {a b d F : ℕ} (hab : (a = 1 ∧ d = 5) ∨ (a = 3 ∧ d = 3))
    (hb : 10 ≤ b) (hF : 5*F = 10 + (2^a + 2^b)^d + 4*(2^a-1)^d) :
    F % 32 = if a = 1 then 22 else 14 := by
  have hz : 2^b ≡ 0 [MOD 32] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (show 5 ≤ b by omega))
  have he : (2^a + 2^b)^d ≡ (2^a + 0)^d [MOD 32] := (Nat.ModEq.refl _ |>.add hz).pow d
  change (2^a + 2^b)^d % 32 = (2^a+0)^d % 32 at he
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at he hF ⊢ <;> omega

/-- Each of the two parity classes of the current open step contains
arbitrarily large values removed by this formula. The two residues here are
22 and 14 modulo 32, while the older excluded family has residue 30. -/
theorem unbounded_new_values (L a d : ℕ) (ha : (a = 1 ∧ d = 5) ∨ (a = 3 ∧ d = 3)) :
    ∃ b t : ℕ, 1200 < t ∧ L < t ∧ (Odd t ↔ a = 3) ∧
      (∀ j : ℕ, 1 ≤ j → 2*(4*t+3) ≠ (32^(2*j)-1)/11 + 1) ∧
      (∀ r : ℕ, 2*(4*t+3) < 2^r ∨ 2^r+33554432 < 2*(4*t+3)) ∧
      Odd a ∧ Odd d ∧ (∃ h : ℕ, Odd h ∧ b = h+h) ∧ Nat.Coprime a b ∧
      5 * (2*(4*t+3)) = 10 + (2^a + 2^b)^d + 4*(2^a-1)^d := by
  let b := 12*(4*L+5000)+10
  have hb : 10 ≤ b := by dsimp [b]; omega
  have hbo : ∃ h : ℕ, Odd h ∧ b = h+h :=
    ⟨6*(4*L+5000)+5, ⟨3*(4*L+5000)+2,by omega⟩, by dsimp [b]; omega⟩
  have hp : Odd a ∧ Odd d ∧ Nat.Coprime a b := by
    rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨by decide,by decide,Nat.coprime_one_left _⟩
    · exact ⟨by decide,by decide,Nat.prime_three.coprime_iff_not_dvd.mpr (by dsimp [b]; omega)⟩
  let q : ℕ := (3^(a*d)+1)*(3^(b*d)+1)/10
  let F := {i : ℕ | i ≤ q ∧ (i:ℝ)/q ∈ cantorSet}.ncard
  have hF : 5*F = 10 + (2^a + 2^b)^d + 4*(2^a-1)^d :=
    striped_count hp.1 hp.2.1 hbo hp.2.2
  have hg : b < 5*F := by
    have hd : 1 ≤ d := by omega
    have ht : (2:ℕ)^b ≤ (2^a+2^b)^d := by
      calc
        _ ≤ (2:ℕ)^a+2^b := Nat.le_add_left _ _
        _ = ((2:ℕ)^a+2^b)^1 := by simp
        _ ≤ _ := Nat.pow_le_pow_right (by positivity) hd
    have := Nat.lt_two_pow_self (n:=b)
    omega
  have hc := family_residue ha hb hF
  have hi : ∃ t, F = 2*(4*t+3) ∧ (Odd t ↔ a = 3) := by
    refine ⟨F/8, ?_⟩
    rw [Nat.odd_iff]
    rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at hc ⊢ <;> omega
  obtain ⟨t,ht,hto⟩ := hi
  have hlarge : 1200 < t ∧ L < t := by dsimp [b] at hg; omega
  refine ⟨b,t,hlarge.1,hlarge.2,hto,?_,?_,hp.1,hp.2.1,hbo,hp.2.2,ht ▸ hF⟩
  · intro j hj
    have he := prior_residue j hj
    change ((32^(2*j)-1)/11+1) % 32 = 30 % 32 at he
    split at hc <;> omega
  · intro r
    rw [← ht]
    exact outside_windows ha hb hF r

end Striped388425

namespace OMA.R_oeis_a388425_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a388425 Striped388425

/-- Remaining odd indices after the mixed-stripe construction. -/
def H1 : Prop :=
  ∀ t : ℕ, 1200 < t → Odd t →
    (∀ j : ℕ, 1 ≤ j → 2*(4*t+3) ≠ (32^(2*j)-1)/11+1) →
    (∀ a b d : ℕ, Odd a → Odd d → (∃ h : ℕ, Odd h ∧ b = h+h) → Nat.Coprime a b →
      5*(2*(4*t+3)) ≠ 10 + (2^a+2^b)^d + 4*(2^a-1)^d) →
    ∃ q : ℕ, 0 < q ∧ ¬ 3 ∣ q ∧ A368558 q = 2*(4*t+3)

/-- Remaining even indices after the mixed-stripe construction. -/
def H2 : Prop :=
  ∀ t : ℕ, 1200 < t → Even t →
    (∀ j : ℕ, 1 ≤ j → 2*(4*t+3) ≠ (32^(2*j)-1)/11+1) →
    (∀ a b d : ℕ, Odd a → Odd d → (∃ h : ℕ, Odd h ∧ b = h+h) → Nat.Coprime a b →
      5*(2*(4*t+3)) ≠ 10 + (2^a+2^b)^d + 4*(2^a-1)^d) →
    ∃ q : ℕ, 0 < q ∧ ¬ 3 ∣ q ∧ A368558 q = 2*(4*t+3)

/-- The formula as an unconditional theorem directly about the catalogue count. -/
theorem mixed_grid {a b d : ℕ} (ha : Odd a) (hd : Odd d)
    (hb : ∃ h : ℕ, Odd h ∧ b = h+h) (hc : Nat.Coprime a b) :
    5*A368558 ((3^(a*d)+1)*(3^(b*d)+1)/10) =
      10 + (2^a+2^b)^d + 4*(2^a-1)^d :=
  striped_count ha hd hb hc

theorem supply_period {q : ℕ} (hq : 0 < q) (h3 : ¬ 3 ∣ q) :
    ∃ k s : ℕ, 0 < k ∧ q*s+1 = 3^k := by
  have hcop := Nat.prime_three.coprime_iff_not_dvd.mpr h3
  have hp := Nat.ModEq.pow_totient hcop
  have hl : 1 ≤ 3^q.totient := Nat.one_le_pow _ _ (by decide)
  obtain ⟨s,hs⟩ := (Nat.modEq_iff_dvd' hl).mp hp.symm
  exact ⟨q.totient,s,Nat.totient_pos.mpr hq,by omega⟩

theorem witness {a b d t : ℕ} (ha : Odd a) (hd : Odd d)
    (hb : ∃ h : ℕ, Odd h ∧ b = h+h) (hc : Nat.Coprime a b)
    (ht : 5*(2*(4*t+3)) = 10 + (2^a+2^b)^d + 4*(2^a-1)^d) :
    ∃ k q s : ℕ, 0 < k ∧ 0 < q ∧ ¬ 3 ∣ q ∧ q*s+1=3^k ∧ A368558 q = 2*(4*t+3) := by
  let q : ℕ := (3^(a*d)+1)*(3^(b*d)+1)/10
  obtain ⟨hq,h3,_⟩ := denominator_data ha hd hb
  obtain ⟨k,s,hk,hs⟩ := supply_period hq h3
  exact ⟨k,q,s,hk,hq,h3,hs,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
    ((mixed_grid ha hd hb hc).trans ht.symm)⟩

theorem main : H1 → H2 → OMA.R_oeis_a388425_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 t hl hold
  by_cases hf : ∀ a b d : ℕ, Odd a → Odd d → (∃ h : ℕ, Odd h ∧ b = h+h) → Nat.Coprime a b →
      5*(2*(4*t+3)) ≠ 10 + (2^a+2^b)^d + 4*(2^a-1)^d
  · have he : ∃ q : ℕ, 0 < q ∧ ¬ 3 ∣ q ∧ A368558 q = 2*(4*t+3) :=
      (Nat.even_or_odd t).elim (fun h => h2 t hl h hold hf) (fun h => h1 t hl h hold hf)
    obtain ⟨q,hq,h3,hF⟩ := he
    obtain ⟨k,s,hk,hs⟩ := supply_period hq h3
    exact ⟨k,q,s,hk,hq,h3,hs,hF⟩
  · by_contra no
    apply hf
    intro a b d ha hd hb hc he
    exact no (witness ha hd hb hc he)

end OMA.R_oeis_a388425_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
