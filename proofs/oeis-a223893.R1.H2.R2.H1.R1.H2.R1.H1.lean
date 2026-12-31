import OMAReductions.R_oeis_a223893_R1_H2_R2_H1_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: A223893, formalized by @Interne52105110. Weighted pair reduction by @MonMothma1ABY.

namespace OMA.P_oeis_a223893_R1_H2_R2_H1_R1_H2_R1_H1
open Finset

/-!
Count ordered pairs by integer convolution. Each digit in base 2^20
counts a fibre of the sum map. Even the whole product of the two sets
has fewer than 2^20 elements, so carries are impossible. The diagonal
is removed before reading the two coefficients at N and N - 2.
-/

private def B : ℕ := 1048576

private def powB (k : ℕ) := 1 <<< (20*k)

private theorem powB_eq (k : ℕ) : powB k = B^k := by
  rw [powB, Nat.shiftLeft_eq, one_mul, pow_mul]
  rfl

private def trial (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k+1 => if n % (k+2) = 0 then min (k+2) (trial n k) else trial n k

private def ok (x : ℕ) : Bool :=
  decide (2 < x ∧ x%2 = 1 ∧ x^2 < (trial x 27)^5)

private def pack (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => pack d k + if ok k then powB (d*k) else 0

private def series : ℕ → ℕ
  | 0 => 0
  | k+1 => series k + powB k

private def wt (c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    if n ≤ 1 then 1 else
    let p := trial n 27
    let m := n / p
    (if p = 2 ∨ m % p = 0 then 1 else p-c) * wt c k m

private def digit (v k : ℕ) := v / powB k % B

private def row (r t n : ℕ) : Bool :=
  let x := (digit r (n-1))^2 * (wt 1 10 n * wt 2 10 (n-2) + wt 1 10 (n-2) * wt 2 10 n)
  let y := n * wt 2 10 n * wt 2 10 (n-2) * (digit t n + digit t (n-2))
  decide (0 < x ∧ (if n = 420 then 95200*x = 87079*y else 95200*x < 87079*y))

private def block (r t : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => block r t k && row r t (402+2*k)

private def check : Bool :=
  let v := pack 1 800
  block (v * series 800) (v*v - pack 2 800) 200


private theorem trial_eq {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 800) :
    trial n 27 = n.minFac := by
  have aux (k : ℕ) : n.minFac ≤ trial n k ∧ trial n k ≤ n ∧
      ∀ j, 2 ≤ j → j ≤ k+1 → j ∣ n → trial n k ≤ j := by
    induction k with
    | zero =>
      rw [trial]
      exact ⟨Nat.minFac_le (by omega), le_rfl, fun j hj h _ => by omega⟩
    | succ k ih =>
      obtain ⟨ha, hb, hc⟩ := ih
      rw [trial]
      split
      next h =>
        have hd := Nat.minFac_le_of_dvd (show 2 ≤ k+2 by omega) (Nat.dvd_iff_mod_eq_zero.mpr h)
        refine ⟨by omega, by omega, ?_⟩
        intro j hj hk hdiv
        by_cases j = k+2
        · omega
        · have := hc j hj (by omega) hdiv
          omega
      next h =>
        refine ⟨ha, hb, ?_⟩
        intro j hj hk hdiv
        have : j ≠ k+2 := fun e => h (e ▸ Nat.dvd_iff_mod_eq_zero.mp hdiv)
        exact hc j hj (by omega) hdiv
  obtain ⟨ha,hb,hc⟩ := aux 27
  refine le_antisymm ?_ ha
  by_cases hp : n.Prime
  · rw [hp.minFac_eq]; exact hb
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hp
  apply hc _ (Nat.minFac_prime (by omega : n ≠ 1)).two_le _ (Nat.minFac_dvd n)
  by_contra! hg
  nlinarith

private def weight (c n : ℕ) := ∏ p ∈ n.primeFactors.erase 2, (p-c)

private theorem wt_eq (c k n : ℕ) (hu : n ≤ 800) (hk : n < 2^(k+1)) :
    wt c k n = weight c n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp [wt, weight]
  | succ k ih =>
    by_cases h : n ≤ 1
    · interval_cases n <;> simp [wt, weight]
    rw [wt, if_neg h, trial_eq (by omega) hu]
    let p := n.minFac
    let m := n / p
    have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
    have he : p*m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hm : m ≠ 0 := by intro hm; rw [hm, mul_zero] at he; omega
    have hm2 : 2*m ≤ n := (Nat.mul_le_mul_right m hp.two_le).trans_eq he
    have hi := ih m (by omega) (by rw [pow_succ] at hk; omega)
    have hf : n.primeFactors = insert p m.primeFactors := by
      calc
        _ = (p*m).primeFactors := congrArg Nat.primeFactors he.symm
        _ = _ := by rw [Nat.primeFactors_mul hp.ne_zero hm, hp.primeFactors, singleton_union]
    change (if p = 2 ∨ m % p = 0 then 1 else p-c) * wt c k m = _
    rw [hi]
    unfold weight
    rw [hf]
    by_cases h2 : p = 2
    · simp [h2]
    rw [erase_insert_of_ne h2]
    by_cases hd : p ∣ m
    · have hmem : p ∈ m.primeFactors.erase 2 :=
        mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp,hd,hm⟩⟩
      rw [insert_eq_of_mem hmem, if_pos (Or.inr (Nat.dvd_iff_mod_eq_zero.mp hd)), one_mul]
    · have hmem : p ∉ m.primeFactors.erase 2 := fun h' =>
        hd (Nat.dvd_of_mem_primeFactors (mem_erase.mp h').2)
      rw [if_neg (by simp [h2, ← Nat.dvd_iff_mod_eq_zero, hd]), prod_insert hmem]


private theorem read_coeff {α : Type} (s : Finset α) (f : α → ℕ) (hs : s.card < B)
    (k : ℕ) : digit (∑ x ∈ s, B ^ f x) k = (s.filter fun x => f x = k).card := by
  let l := s.filter fun x => f x < k
  let m := s.filter fun x => f x = k
  let h := s.filter fun x => k < f x
  have hB : 0 < B := by decide
  have low : ∑ x ∈ l, B ^ f x < B ^ k := by
    cases k with
    | zero => simp [l]
    | succ k =>
      calc
        _ ≤ ∑ _x ∈ l, B ^ k := sum_le_sum fun x hx =>
          Nat.pow_le_pow_right hB (Nat.le_of_lt_succ (mem_filter.mp hx).2)
        _ = l.card * B^k := by simp
        _ < B * B^k := Nat.mul_lt_mul_of_pos_right
          (lt_of_le_of_lt (card_filter_le _ _) hs) (pow_pos hB _)
        _ = _ := (pow_succ' _ _).symm
  have mid : ∑ x ∈ m, B ^ f x = m.card * B^k := by
    calc
      _ = ∑ _x ∈ m, B^k := sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
      _ = _ := by simp
  have high : B^(k+1) ∣ ∑ x ∈ h, B ^ f x :=
    Finset.dvd_sum fun x hx => pow_dvd_pow B (mem_filter.mp hx).2
  obtain ⟨q,hq⟩ := high
  have partition : ∑ x ∈ s, B ^ f x =
      (∑ x ∈ l, B ^ f x) + (∑ x ∈ m, B ^ f x) + ∑ x ∈ h, B ^ f x := by
    simp only [l,m,h,sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    split_ifs <;> omega
  have hm : m.card < B := lt_of_le_of_lt (card_filter_le _ _) hs
  rw [digit, powB_eq, partition, mid, hq, pow_succ, mul_assoc, mul_comm m.card,
    add_assoc, ← mul_add, Nat.add_mul_div_left _ _ (pow_pos hB _),
    Nat.div_eq_of_lt low, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]



private def S (L : ℕ) := (range L).filter fun x => 2 < x ∧ x%2 = 1 ∧ x^2 < x.minFac^5

private lemma packed (d L : ℕ) (hL : L ≤ 800) : pack d L = ∑ x ∈ S L, B^(d*x) := by
  have aux (n : ℕ) (hu : n ≤ 800) :
      pack d n = ∑ x ∈ range n, if 2 < x ∧ x%2 = 1 ∧ x^2 < x.minFac^5 then B^(d*x) else 0 := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [pack, ih (by omega), sum_range_succ, powB_eq]
      by_cases h : 2 < n
      · simp [ok, trial_eq (show 2 ≤ n by omega) (by omega : n ≤ 800)]
      · simp [ok, h]
  rw [S, sum_filter]
  exact aux L hL

private lemma geometric (n : ℕ) : series n = ∑ x ∈ range n, B^x := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series, ih, powB_eq, sum_range_succ]

private def total (z : ℕ × ℕ) := z.1 + z.2

private theorem conv (s t : Finset ℕ) :
    (∑ x ∈ s, B^x) * (∑ y ∈ t, B^y) = ∑ z ∈ s ×ˢ t, B^(total z) := by
  rw [sum_product, sum_mul]
  simp only [mul_sum, total, pow_add]

private lemma size {L : ℕ} (hL : L ≤ 800) : (S L).card ≤ 800 :=
  (card_filter_le _ _).trans ((card_range _).le.trans hL)

-- Convolving with the all-ones polynomial gives prefix counts.
private theorem prefCount (n L : ℕ) (hn : 0 < n) (hu : n ≤ L) (hL : L ≤ 800) :
    digit (pack 1 L * series L) (n-1) =
      ((range n).filter fun x => 2 < x ∧ x%2 = 1 ∧ x^2 < x.minFac^5).card := by
  rw [packed 1 L hL, geometric]
  simp only [one_mul]
  have hs : (S L ×ˢ range L).card < B := by
    rw [card_product, card_range]
    exact lt_of_le_of_lt (Nat.mul_le_mul (size hL) hL) (by decide)
  rw [conv, read_coeff _ _ hs]
  refine card_bij (fun z _ => z.1) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    have hxy : x+y = n-1 := (mem_filter.mp h).2
    have hx : x ∈ S L := (mem_product.mp (mem_filter.mp h).1).1
    exact mem_filter.mpr ⟨mem_range.mpr (show x < n by omega), (mem_filter.mp hx).2⟩
  · rintro ⟨x,y⟩ h ⟨a,b⟩ g he
    change x = a at he
    have hxy : x+y = n-1 := (mem_filter.mp h).2
    have hab : a+b = n-1 := (mem_filter.mp g).2
    exact Prod.ext he (show y=b by omega)
  · intro x h
    simp only [mem_filter, mem_range] at h
    refine ⟨(x,n-1-x), ?_, rfl⟩
    have hx : x ∈ S L := mem_filter.mpr ⟨mem_range.mpr (by omega),h.2⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_range.mpr (show n-1-x < L by omega)⟩,
      show x+(n-1-x) = n-1 by omega⟩

private def off (L : ℕ) := (S L ×ˢ S L).filter fun z => z.1 ≠ z.2

private lemma remove_diag (L : ℕ) (hL : L ≤ 800) :
    pack 1 L * pack 1 L - pack 2 L = ∑ z ∈ off L, B^(total z) := by
  have hd : ∑ z ∈ (S L ×ˢ S L).filter (fun z => z.1 = z.2), B^(total z) =
      ∑ x ∈ S L, B^(2*x) := by
    symm
    refine sum_bij (fun x _ => (x,x)) ?_ ?_ ?_ ?_
    · intro x hx
      simp [hx]
    · intro x _ y _ h
      exact congrArg Prod.fst h
    · rintro ⟨x,y⟩ h
      simp only [mem_filter, mem_product] at h
      exact ⟨x,h.1.1,Prod.ext rfl h.2⟩
    · intro i _
      simp [total,two_mul]
  rw [packed 1 L hL, packed 2 L hL, ← hd]
  simp only [one_mul]
  rw [conv, ← sum_filter_add_sum_filter_not (s := S L ×ˢ S L) (fun z => z.1 = z.2),
    Nat.add_sub_cancel_left]
  rfl

private def pairs (n : ℕ) :=
  ((range n) ×ˢ (range n)).filter fun z =>
    (2 < z.1 ∧ 2 < z.2 ∧ z.1%2 = 1 ∧ z.2%2 = 1 ∧ z.1 ≠ z.2 ∧
      (z.1+z.2 = n ∨ z.1+z.2+2 = n)) ∧ z.1^2 < z.1.minFac^5 ∧ z.2^2 < z.2.minFac^5

private lemma both (n L : ℕ) (hn : 2 ≤ n) (hu : n ≤ L) (hL : L ≤ 800) :
    let t := pack 1 L * pack 1 L - pack 2 L
    digit t n + digit t (n-2) = (pairs n).card := by
  have hs : (off L).card < B := by
    apply lt_of_le_of_lt (card_filter_le (S L ×ˢ S L) _)
    rw [card_product]
    exact lt_of_le_of_lt (Nat.mul_le_mul (size hL) (size hL)) (by decide)
  have hdis : Disjoint ((off L).filter (fun z => total z = n))
      ((off L).filter (fun z => total z = n-2)) := by
    apply disjoint_left.mpr
    intro x hx hy
    have ha : total x = n := (mem_filter.mp hx).2
    have hb : total x = n-2 := (mem_filter.mp hy).2
    omega
  dsimp only
  rw [remove_diag L hL, read_coeff _ _ hs, read_coeff _ _ hs, ← card_union_of_disjoint hdis]
  apply congrArg Finset.card
  ext ⟨x,y⟩
  rw [mem_union, mem_filter, mem_filter]
  simp only [pairs, off, S, mem_filter, mem_product, mem_range, total]
  omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
private theorem verified : check = true := by decide +kernel


private theorem extract (r t k : ℕ) (h : block r t k = true) (i : ℕ) (hi : i < k) :
    row r t (402+2*i) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [block, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact h.2
    · exact ih h.1 hl

/-- The least ratio of the right side to the left side on these even
arguments is 95200/87079. It is attained only at N = 420. -/
theorem sharp (n : ℕ) (hn : 400 < n) (hu : n ≤ 800) (he : n%2 = 0) :
    let x := ((range n).filter fun x => 2 < x ∧ x%2 = 1 ∧ x^2 < x.minFac^5).card^2 *
      (weight 1 n * weight 2 (n-2) + weight 1 (n-2) * weight 2 n)
    let y := n * weight 2 n * weight 2 (n-2) * (pairs n).card
    0 < x ∧ (if n = 420 then 95200*x = 87079*y else 95200*x < 87079*y) := by
  have h := extract (pack 1 800 * series 800) (pack 1 800 * pack 1 800 - pack 2 800) 200 verified ((n-402)/2) (by omega)
  rw [show 402+2*((n-402)/2) = n by omega] at h
  simp only [row, decide_eq_true_eq] at h
  rw [prefCount n 800 (by omega) hu le_rfl, both n 800 (by omega) hu le_rfl, wt_eq 1 10 n hu (by omega),
    wt_eq 2 10 n hu (by omega), wt_eq 1 10 (n-2) (by omega) (by omega),
    wt_eq 2 10 (n-2) (by omega) (by omega)] at h
  exact h

theorem interval (n : ℕ) (hn : 400 < n) (hu : n ≤ 800) (he : n%2 = 0) :
    ((range n).filter fun x => 2 < x ∧ x%2 = 1 ∧ x^2 < x.minFac^5).card^2 *
      (weight 1 n * weight 2 (n-2) + weight 1 (n-2) * weight 2 n) <
    n * weight 2 n * weight 2 (n-2) * (pairs n).card := by
  have h := sharp n hn hu he
  dsimp only at h
  split at h <;> omega

end OMA.P_oeis_a223893_R1_H2_R2_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a223893_R1_H2_R2_H1_R1_H2_R1.H1 :=
  OMA.P_oeis_a223893_R1_H2_R2_H1_R1_H2_R1_H1.interval
