import OMAReductions.R_oeis_a014120_R1_H2_R1

-- Reduction oeis-a014120.R1.H2.R1.H2.R1 of step oeis-a014120.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a014120_R1_H2_R1_H2_R1

open OMA.S_oeis_a014120

/-- Products with no factor 5. At the last admissible weight, the
    numbers of sevens and eights determine the strict cutoff. -/
def H1 : Prop :=
  ∀ a b d : ℕ, (2*a + 3*b + 6*d ≤ 140718 ∨
    (2*a + 3*b + 6*d = 140719 ∧ (822 < d ∨ (822 = d ∧ 89 < a)))) →
    let z := f^[11] (2^a * 3^b * 7^d)
    179830784 ≤ z →
    let y := f z
    y ≠ 4478976 ∧ y ≠ 44789760 ∧ (179830784 ≤ y → ¬ HasPersistence y 8)

/-- Products with a factor 5 after all trailing zeros are removed. -/
def H2 : Prop :=
  ∀ b c d : ℕ, 0 < c → 3*b + 6*c + 6*d ≤ 140718 →
    let z := f^[11] (3^b * 5^c * 7^d)
    179830784 ≤ z →
    let y := f z
    y ≠ 4478976 ∧ y ≠ 44789760 ∧ (179830784 ≤ y → ¬ HasPersistence y 8)

lemma trailing (n : ℕ) (hn : 0 < n) : f (10 * n) = f n := by
  unfold f
  rw [Nat.digits_base_mul (by decide : 1 < 10) hn]
  simp

lemma remove_zeros (k n : ℕ) (hn : 0 < n) : f (10 ^ k * n) = f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, trailing _ (by positivity), ih]

lemma strip {p : ℕ} (hp' : 1 < p) (k n : ℕ) (hn : 0 < n)
    (hp : HasPersistence (10 ^ k * n) p) : HasPersistence n p := by
  have eq := remove_zeros k n hn
  have he (i : ℕ) : f^[i + 1] (10 ^ k * n) = f^[i + 1] n := by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, eq]
  refine ⟨?_, ?_⟩
  · have heq : f^[p] (10 ^ k * n) = f^[p] n := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ p by omega)] using he (p-1)
    rw [← heq]
    exact hp.1
  rintro (_ | j) hj
  · change 10 ≤ n
    by_contra! h
    have hfix : f n = n := by
      unfold f
      rw [Nat.digits_of_lt 10 n (by omega) h]
      simp [hn.ne']
    have hb := hp.2 1 hp'
    rw [he 0] at hb
    change 10 ≤ f n at hb
    omega
  · rw [← he j]
    exact hp.2 _ hj

/- The certificate checks only triples of total weight below 72.
   The two-adic branch has one exception below the threshold. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma small_two (a b d : ℕ) (h : 2*a + 3*b + 6*d < 72) :
    179830784 ≤ (2^a * 3^b * 7^d : ℕ) ∨ 2^a * 3^b * 7^d = (4478976 : ℕ) ∨
    f^[7] (2^a * 3^b * 7^d) < 10 := by
  have cert :
      (List.range 12).all (fun z => (List.range ((71-6*z)/3+1)).all fun y =>
        (List.range ((71-6*z-3*y)/2+1)).all fun x =>
          let n := 2^x * 3^y * 7^z
          decide (179830784 ≤ n ∨ n = 4478976 ∨ f^[7] n < 10)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at cert
  exact cert d (by omega) b (by omega) a (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma small_five (b c d : ℕ) (h : 3*b + 6*c + 6*d < 72) :
    179830784 ≤ (3^b * 5^c * 7^d : ℕ) ∨ f^[7] (3^b * 5^c * 7^d) < 10 := by
  have cert :
      (List.range 12).all (fun z => (List.range (12-z)).all fun y =>
        (List.range ((71-6*z-6*y)/3+1)).all fun x =>
          let n := 3^x * 5^y * 7^z
          decide (179830784 ≤ n ∨ f^[7] n < 10)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at cert
  exact cert d (by omega) c (by omega) b (by omega)

/-- One digit costs at most six units. Two and six are the only
    tight possibilities at their respective positions in the prefix. -/
lemma one_digit (x : ℕ) (hx : x < 10) :
    ∃ i j k l : ℕ, (if x = 0 then 1 else x) = 2^i * 3^j * 5^k * 7^l ∧
      2*i + 3*j + 6*k + 6*l ≤ 6 ∧
      (2*i + 3*j + 6*k + 6*l = 6 → k = 0 →
        7 ≤ x ∧ i = (if x = 8 then 3 else 0) ∧ l = (if x = 7 then 1 else 0)) ∧
      (x ≤ 2 → (i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0) ∨
        (x = 2 ∧ i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 0)) ∧
      (x ≤ 6 → k = 0 → 2*i + 3*j + 6*l ≤ 4 ∨
        (x = 6 ∧ i = 1 ∧ j = 1 ∧ l = 0)) := by
  interval_cases x
  · exact ⟨0,0,0,0,by decide⟩
  · exact ⟨0,0,0,0,by decide⟩
  · exact ⟨1,0,0,0,by decide⟩
  · exact ⟨0,1,0,0,by decide⟩
  · exact ⟨2,0,0,0,by decide⟩
  · exact ⟨0,0,1,0,by decide⟩
  · exact ⟨1,1,0,0,by decide⟩
  · exact ⟨0,0,0,1,by decide⟩
  · exact ⟨3,0,0,0,by decide⟩
  · exact ⟨0,2,0,0,by decide⟩

lemma extend_product (x i j k l a b c d : ℕ) (s : List ℕ)
    (hx : (if x = 0 then 1 else x) = 2^i * 3^j * 5^k * 7^l)
    (hs : (s.filter (fun z => z ≠ 0)).prod = 2^a * 3^b * 5^c * 7^d) :
    ((x :: s).filter (fun z => z ≠ 0)).prod =
      2^(i+a) * 3^(j+b) * 5^(k+c) * 7^(l+d) := by
  have he : ((x :: s).filter (fun z => z ≠ 0)).prod =
      (if x = 0 then 1 else x) * (s.filter (fun z => z ≠ 0)).prod := by
    by_cases h : x = 0 <;> simp [h]
  rw [he, hx, hs, pow_add, pow_add, pow_add, pow_add]
  ac_rfl

/-- In the absence of a factor five, full weight forces every digit
    to belong to the alphabet 7,8,9. -/
lemma packed (s : List ℕ) (h : ∀ x ∈ s, x < 10) :
    ∃ a b c d : ℕ, (s.filter (fun z => z ≠ 0)).prod = 2^a * 3^b * 5^c * 7^d ∧
      2*a + 3*b + 6*c + 6*d ≤ 6*s.length ∧
      (2*a + 3*b + 6*c + 6*d = 6*s.length → c = 0 →
        (∀ x ∈ s, 7 ≤ x) ∧ a = 3 * s.count 8 ∧ d = s.count 7) := by
  induction s with
  | nil => exact ⟨0,0,0,0,by simp⟩
  | cons x s ih =>
    obtain ⟨i,j,k,l,he,hw,ht,-,-⟩ := one_digit x (h x List.mem_cons_self)
    obtain ⟨a,b,c,d,eq,bound,tight⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨i+a,j+b,k+c,l+d,extend_product _ _ _ _ _ _ _ _ _ _ he eq, ?_, ?_⟩
    · rw [List.length_cons]
      omega
    · rw [List.length_cons]
      intro full nofive
      obtain ⟨h₁,h₂,h₃⟩ := ht (by omega) (by omega)
      obtain ⟨h₄,h₅,h₆⟩ := tight (by omega) (by omega)
      refine ⟨by simp [h₁]; exact h₄, ?_, ?_⟩
      · simp only [List.count_cons, beq_iff_eq]
        split_ifs at h₂ ⊢ <;> omega
      · simp only [List.count_cons, beq_iff_eq]
        split_ifs at h₃ ⊢ <;> omega

lemma compare_head {x y : ℕ} {s t : List ℕ} (hlen : s.length = t.length)
    (ht : ∀ z ∈ t, z < 10)
    (hlt : Nat.ofDigits 10 (x :: s).reverse < Nat.ofDigits 10 (y :: t).reverse) :
    x < y ∨ (x = y ∧ Nat.ofDigits 10 s.reverse < Nat.ofDigits 10 t.reverse) := by
  simp only [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton,
    List.length_reverse, hlen] at hlt
  have hb : Nat.ofDigits 10 t.reverse < 10 ^ t.length := by
    simpa using Nat.ofDigits_lt_base_pow_length (l := t.reverse) (by decide : 1 < 10)
      (fun z hz => ht z (List.mem_reverse.mp hz))
  rcases lt_trichotomy x y with h | rfl | h
  · exact .inl h
  · exact .inr ⟨rfl, by omega⟩
  · have he := Nat.mul_le_mul_left (10 ^ t.length) (show y + 1 ≤ x from h)
    rw [Nat.mul_add, Nat.mul_one] at he
    omega

lemma block_bound (r s t : ℕ) :
    ∀ z ∈ List.replicate r 7 ++ List.replicate s 8 ++ List.replicate t 9, z < (10 : ℕ) := by
  simp only [List.mem_append, List.mem_replicate]
  intro z h
  omega

/-- Lexicographic comparison with a sorted suffix of sevens, eights and nines. -/
lemma compare_blocks (xs : List ℕ) (r s t : ℕ) (lo : ∀ z ∈ xs, 7 ≤ z)
    (len : xs.length = r + s + t)
    (lt : Nat.ofDigits 10 xs.reverse <
      Nat.ofDigits 10 (List.replicate r 7 ++ List.replicate s 8 ++ List.replicate t 9).reverse) :
    r < xs.count 7 ∨ (r = xs.count 7 ∧ s < xs.count 8) := by
  induction xs generalizing r s t with
  | nil =>
    simp only [List.length_nil] at len
    have : r = 0 := by omega
    have : s = 0 := by omega
    have : t = 0 := by omega
    subst r s t
    simp at lt
  | cons x xs ih =>
    have hx := lo x List.mem_cons_self
    have ll : ∀ z ∈ xs, 7 ≤ z := fun z hz => lo z (List.mem_cons_of_mem _ hz)
    rw [List.length_cons] at len
    cases r with
    | succ r =>
      rw [List.replicate_succ, List.cons_append, List.cons_append] at lt
      have hl : xs.length = r + s + t := by omega
      obtain h | ⟨rfl, ht⟩ := compare_head (by simp [hl, Nat.add_assoc]) (block_bound r s t) lt
      · omega
      simpa [List.count_cons] using ih r s t ll hl ht
    | zero =>
      cases s with
      | succ s =>
        simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
          List.cons_append] at lt
        have hl : xs.length = 0 + s + t := by omega
        have hb := block_bound 0 s t
        simp only [List.replicate_zero, List.nil_append] at hb
        obtain h | ⟨rfl, ht⟩ := compare_head (by simp [hl]) hb lt
        · have : x = 7 := by omega
          simp [this]
        have hi := ih 0 s t ll hl (by simpa using ht)
        simp only [List.count_cons, beq_iff_eq, if_true]
        omega
      | zero =>
        cases t with
        | zero => omega
        | succ t =>
          simp only [List.replicate_zero, List.nil_append, List.replicate_succ] at lt
          have hl : xs.length = 0 + 0 + t := by omega
          have hb := block_bound 0 0 t
          simp only [List.replicate_zero, List.nil_append] at hb
          obtain h | ⟨rfl, ht⟩ := compare_head (by simp [hl]) hb lt
          · rcases (show x = 7 ∨ x = 8 by omega) with rfl | rfl <;>
              simp only [List.count_cons, beq_iff_eq, if_true] <;> omega
          have hi := ih 0 0 t ll hl (by simpa using ht)
          simp only [List.count_cons, beq_iff_eq]
          omega

/-- A list with as many digits as the proposed minimum. The raw budget
    is enough when both 2 and 5 occur, since a pair will be removed. -/
lemma full_budget (x y : ℕ) (xs : List ℕ) (r s t : ℕ)
    (h : ∀ z ∈ x :: y :: xs, z < 10) (len : xs.length = r + s + t)
    (lt : Nat.ofDigits 10 (x :: y :: xs).reverse <
      Nat.ofDigits 10 (2 :: 6 :: (List.replicate r 7 ++ List.replicate s 8 ++
        List.replicate t 9)).reverse) :
    ∃ a b c d : ℕ, ((x :: y :: xs).filter (fun z => z ≠ 0)).prod =
      2^a * 3^b * 5^c * 7^d ∧
      2*a + 3*b + 6*c + 6*d ≤ 6*(xs.length + 2) ∧
      (a = 0 ∨ c = 0 →
        2*a + 3*b + 6*c + 6*d ≤ 6*(xs.length + 1) ∨
        (c = 0 ∧ 2*a + 3*b + 6*d = 6*xs.length + 7 ∧
          (r < d ∨ (r = d ∧ 2 + 3*s < a)))) := by
  obtain ⟨i,j,k,l,hx,bx,-,fx,-⟩ := one_digit x (h x (by simp))
  obtain ⟨u,v,w,z,hy,by',-,-,fy⟩ := one_digit y (h y (by simp))
  obtain ⟨a,b,c,d,eq,bound,tight⟩ := packed xs (by
    intro q hq
    exact h q (by simp [hq]))
  have e := extend_product _ _ _ _ _ _ _ _ _ _ hy eq
  refine ⟨i+(u+a),j+(v+b),k+(w+c),l+(z+d),
    extend_product _ _ _ _ _ _ _ _ _ _ hx e, by omega, ?_⟩
  intro pure
  have hb := block_bound r s t
  have htop := compare_head (by simp [len, Nat.add_assoc])
    (show ∀ q ∈ (6 :: (List.replicate r 7 ++ List.replicate s 8 ++
      List.replicate t 9)), q < (10 : ℕ) by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · decide
      · exact hb q hq) lt
  rcases fx (by omega) with h₀ | ⟨rfl,rfl,rfl,rfl,rfl⟩
  · left
    omega
  have hw : w = 0 := by omega
  have hc : c = 0 := by omega
  obtain ⟨-, hnext⟩ := htop.resolve_left (by decide)
  have hsec := compare_head (by simp [len, Nat.add_assoc]) hb hnext
  rcases fy (by omega) hw with hd | ⟨rfl,rfl,rfl,rfl⟩
  · left
    omega
  obtain ⟨-, htail⟩ := hsec.resolve_left (by decide)
  rcases lt_or_eq_of_le bound with less | full
  · left
    omega
  obtain ⟨lo, ha, hd⟩ := tight full hc
  have ht := compare_blocks xs r s t lo len htail
  right
  omega

lemma digit_budget (m : ℕ) (hm : m < N21) :
    ∃ a b c d : ℕ, f m = 2^a * 3^b * 5^c * 7^d ∧
      2*a + 3*b + 6*c + 6*d ≤ 140724 ∧
      (a = 0 ∨ c = 0 →
        2*a + 3*b + 6*c + 6*d ≤ 140718 ∨
        (c = 0 ∧ 2*a + 3*b + 6*d = 140719 ∧
          (822 < d ∨ (822 = d ∧ 89 < a)))) := by
  let tail := List.replicate 822 7 ++ List.replicate 29 8 ++ List.replicate 22601 (9 : ℕ)
  have hN : N21 = Nat.ofDigits 10 (2 :: 6 :: tail).reverse := by
    unfold N21 tail
    rw [List.append_assoc [2, 6], List.append_assoc [2, 6]]
    rfl
  have ht : ∀ z ∈ (2 :: 6 :: tail), z < 10 := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · decide
    rcases List.mem_cons.mp hq with rfl | hq
    · decide
    exact block_bound 822 29 22601 q hq
  have hpow : N21 < 10 ^ 23454 := by
    rw [hN]
    have h := Nat.ofDigits_lt_base_pow_length (l := (2 :: 6 :: tail).reverse)
      (by decide : 1 < 10) (fun z hz => ht z (List.mem_reverse.mp hz))
    simp only [List.length_reverse, List.length_cons, tail, List.length_append,
      List.length_replicate] at h
    rw [show 822+29+22601+1+1 = (23454 : ℕ) from rfl] at h
    exact h
  let ds := (Nat.digits 10 m).reverse
  have small : ∀ x ∈ ds, x < 10 := fun _ h =>
    Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp h)
  have size : ds.length ≤ 23454 := by
    rw [show ds = (Nat.digits 10 m).reverse from rfl, List.length_reverse]
    exact (Nat.digits_length_le_iff (by decide : 1 < 10) m).mpr (hm.trans hpow)
  have hds : f m = (ds.filter (fun z => z ≠ 0)).prod := by
    simp only [ds, f, List.filter_reverse, List.prod_reverse]
  rw [hds]
  rcases lt_or_eq_of_le size with short | full
  · obtain ⟨a,b,c,d,e,bound,-⟩ := packed ds small
    exact ⟨a,b,c,d,e,by omega,fun _ => Or.inl (by omega)⟩
  have lt : Nat.ofDigits 10 ds.reverse < Nat.ofDigits 10 (2 :: 6 :: tail).reverse := by
    rw [← hN, show ds.reverse = Nat.digits 10 m by simp only [ds, List.reverse_reverse],
      Nat.ofDigits_digits]
    exact hm
  clear hds size
  generalize ds = xs at full small lt ⊢
  obtain _ | ⟨x, _ | ⟨y, ys⟩⟩ := xs
  · simp at full
  · simp at full
  simp only [List.length_cons] at full
  have hh := full_budget x y ys 822 29 22601 small (by omega) lt
  rw [show ys.length = 23452 by omega] at hh
  exact hh

lemma normalize_product (a b c d : ℕ) :
    ∃ t u v : ℕ, a = t+u ∧ c = t+v ∧ (u = 0 ∨ v = 0) ∧
      2^a * 3^b * 5^c * 7^d = 10^t * (2^u * 3^b * 5^v * 7^d) := by
  let t := min a c
  have ha : a = t + (a-t) := by omega
  have hc : c = t + (c-t) := by omega
  refine ⟨t, a-t, c-t, ha, hc, by omega, ?_⟩
  calc
    _ = (2^t * 2^(a-t)) * 3^b * (5^t * 5^(c-t)) * 7^d := by
      rw [← pow_add, ← pow_add, ← ha, ← hc]
    _ = _ := by
      rw [show (10 : ℕ) = 2*5 by decide, mul_pow]
      ring

lemma weight_lower (a b c d : ℕ) :
    5^(2*a + 3*b + 6*c + 6*d) ≤ (2^a * 3^b * 5^c * 7^d : ℕ)^6 := by
  rw [pow_add, pow_add, pow_add, mul_pow, mul_pow, mul_pow]
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul
    · apply Nat.mul_le_mul
      · rw [← pow_mul, Nat.mul_comm a, pow_mul, pow_mul]
        exact Nat.pow_le_pow_left (by decide : (5:ℕ)^2 ≤ 2^6) _
      · rw [← pow_mul, Nat.mul_comm b, pow_mul, pow_mul]
        exact Nat.pow_le_pow_left (by decide : (5:ℕ)^3 ≤ 3^6) _
    · rw [← pow_mul, Nat.mul_comm c]
  · rw [← pow_mul, Nat.mul_comm d]
    exact Nat.pow_le_pow_left (by decide : (5:ℕ) ≤ 7) _

/-- Among digit products below 179830784, only two numbers can
    remain multidigit after seven steps. The larger is obtained by appending a zero. -/
lemma eight (m : ℕ) (hp : 10 ≤ f^[7] (f m)) :
    f m = 4478976 ∨ f m = 44789760 ∨ 179830784 ≤ f m := by
  by_cases h : 179830784 ≤ f m
  · exact Or.inr (Or.inr h)
  obtain ⟨a,b,c,d,eq,-,-⟩ := packed (Nat.digits 10 m)
    (fun _ hz => Nat.digits_lt_base (by decide : 1 < 10) hz)
  obtain ⟨t,u,v,-,-,pure,he⟩ := normalize_product a b c d
  have hm : f m = 10^t * (2^u * 3^b * 5^v * 7^d) := eq.trans he
  rw [hm, Function.iterate_succ_apply, remove_zeros _ _ (by positivity),
    ← Function.iterate_succ_apply] at hp
  have hn : 2^u * 3^b * 5^v * 7^d < (179830784 : ℕ) := by
    refine lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (show 0 < (10 : ℕ)^t by positivity)) ?_
    rw [← hm]
    omega
  have hw : 2*u + 3*b + 6*v + 6*d < 72 := by
    by_contra! hw
    have hh : (5:ℕ)^72 ≤ 179830784^6 :=
      (Nat.pow_le_pow_right (by decide : 0 < 5) hw).trans
        ((weight_lower u b v d).trans (Nat.pow_le_pow_left hn.le 6))
    exact (by decide : ¬ (5:ℕ)^72 ≤ 179830784^6) hh
  have hi : 10 ≤ f^[7] (2^u * 3^b * 5^v * 7^d) := hp
  rcases pure with rfl | rfl
  · simp only [pow_zero, one_mul] at hi hn
    rcases small_five b v d (by omega) with hf | hf <;> omega
  · simp only [pow_zero, mul_one] at hi hn hm
    have ex := small_two u b d (by omega)
    have hh : 2^u * 3^b * 7^d = (4478976 : ℕ) := by omega
    rw [hh] at hm
    have ht : t < 2 := by
      by_contra! ht
      have hb := Nat.mul_le_mul_right 4478976
        (Nat.pow_le_pow_right (by decide : 0 < 10) ht)
      omega
    interval_cases t <;> norm_num at hm <;> omega

lemma nine_bound (m : ℕ) (h₇ : 10 ≤ f^[7] (f m)) (h₈ : 10 ≤ f^[8] (f m)) :
    179830784 ≤ f m := by
  rcases eight m h₇ with hn | hn | hn
  · rw [hn] at h₈
    exact False.elim ((by decide +kernel : f^[8] 4478976 < 10).not_ge h₈)
  · rw [hn] at h₈
    exact False.elim ((by decide +kernel : f^[8] 44789760 < 10).not_ge h₈)
  · exact hn

lemma last_eight (n : ℕ) (hp : HasPersistence n 20) :
    HasPersistence (f^[12] n) 8 := by
  constructor
  · rw [← Function.iterate_add_apply]
    exact hp.1
  · intro i hi
    rw [← Function.iterate_add_apply]
    exact hp.2 _ (by omega)

lemma eliminate (n : ℕ) (hp : HasPersistence n 20)
    (test : let z := f^[11] n
            179830784 ≤ z →
            let y := f z
            y ≠ 4478976 ∧ y ≠ 44789760 ∧ (179830784 ≤ y → ¬ HasPersistence y 8)) :
    False := by
  have hlarge : 179830784 ≤ f^[11] n := by
    rw [Function.iterate_succ_apply']
    apply nine_bound
    · rw [← Function.iterate_succ_apply' f 10 n, ← Function.iterate_add_apply]
      exact hp.2 _ (by decide)
    · rw [← Function.iterate_succ_apply' f 10 n, ← Function.iterate_add_apply]
      exact hp.2 _ (by decide)
  have hl := last_eight n hp
  rw [Function.iterate_succ_apply'] at hl
  have hu := eight (f^[11] n) (hl.2 7 (by decide))
  obtain ⟨h₁,h₂,h₃⟩ := test hlarge
  exact h₃ ((hu.resolve_left h₁).resolve_left h₂) hl

theorem main : H1 → H2 → OMA.R_oeis_a014120_R1_H2_R1.H2 := by
  intro h₁ h₂ m _ hm hp
  obtain ⟨a,b,c,d,eq,cap,top⟩ := digit_budget m hm
  obtain ⟨t,u,v,ha,hc,choice,he⟩ := normalize_product a b c d
  rw [eq, he] at hp
  have hs := strip (by decide : 1 < 20) t _ (by positivity) hp
  have budget : 2*u + 3*b + 6*v + 6*d ≤ 140718 ∨
      (v = 0 ∧ 2*u + 3*b + 6*d = 140719 ∧ (822 < d ∨ (822 = d ∧ 89 < u))) := by
    by_cases ht : t = 0
    · have h := top (by omega)
      omega
    · left
      omega
  by_cases hv : v = 0
  · subst v
    simp only [pow_zero, mul_one] at hs
    exact eliminate _ hs (h₁ u b d (by omega))
  · have hu := choice.resolve_right hv
    subst u
    simp only [pow_zero, one_mul] at hs
    exact eliminate _ hs (h₂ b v d (by omega) (by omega))

end OMA.R_oeis_a014120_R1_H2_R1_H2_R1
