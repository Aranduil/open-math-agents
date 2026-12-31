import OMAStatements.S_oeis_a076449

-- Reduction oeis-a076449.R1 of A076449: Least number whose digits can be used to form exactly n different primes (not necessarily using all digits).
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A076449
-- Source: https://oeis.org/A039993
-- The row with a = 2 and b = 3 was proposed by @neoport-coder on 27 Dec.

/-!
A multiset with two nonzero digits a, b and k zeros gives exactly
the primes in {a,b} and the two rows b + a*10^t, a + b*10^t for
1 ≤ t ≤ k+1. Thus at a first crossing the only possible missed
count occurs when two distinct reversals are prime at the same
exponent. Necessarily the unordered pair is one of
{1,3}, {1,7}, {1,9}, {3,7}, {7,9}.

A second family repeats the same digit a before a final b.
When a cannot end a multidigit prime or a = b, adding one more
copy of a gives at most one new prime. It includes repunits.

Both interval results and the initial segment through 13 are
unconditional. In particular oneOrientation and blockPrimes each
give a separate sufficient condition without any reversal assumption.
No infinitude of primes of these shapes is assumed in the combinatorics.
-/

namespace OMA.R_oeis_a076449_R1

open OMA.S_oeis_a076449 Finset

lemma zeroValue (l : List ℕ) (k : ℕ) (h : (l : Multiset ℕ) ≤ Multiset.replicate k 0) :
    Nat.ofDigits 10 l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change x ::ₘ (l : Multiset ℕ) ≤ _ at h
    have hx := (Multiset.mem_replicate.mp (Multiset.mem_of_le h (Multiset.mem_cons_self _ _))).2
    rw [Nat.ofDigits_cons, hx, ih ((Multiset.le_cons_self _ x).trans h)]

lemma oneDigit (a k : ℕ) (l : List ℕ)
    (h : (l : Multiset ℕ) ≤ a ::ₘ Multiset.replicate k 0) :
    Nat.ofDigits 10 l = 0 ∨ ∃ t ≤ k, Nat.ofDigits 10 l = 10^t * a := by
  induction l generalizing k with
  | nil => exact .inl rfl
  | cons x l ih =>
    change x ::ₘ (l : Multiset ℕ) ≤ _ at h
    have hx := Multiset.mem_cons.mp (Multiset.mem_of_le h (Multiset.mem_cons_self _ _))
    rw [Nat.ofDigits_cons]
    rcases hx with rfl | hx
    · right
      refine ⟨0, Nat.zero_le _, ?_⟩
      rw [zeroValue l k ((Multiset.cons_le_cons_iff _).mp h)]
      simp
    obtain ⟨hk, rfl⟩ := Multiset.mem_replicate.mp hx
    cases k with
    | zero => contradiction
    | succ k =>
      rw [Multiset.replicate_succ, Multiset.cons_swap, Multiset.cons_le_cons_iff] at h
      rcases ih k h with hn | ⟨t, ht, he⟩
      · left
        simp [hn]
      · right
        exact ⟨t+1, by omega, by rw [he, pow_succ]; ring⟩

lemma classify {p a b k : ℕ} (hp : p.Prime)
    (h : (Nat.digits 10 p : Multiset ℕ) ≤ b ::ₘ a ::ₘ Multiset.replicate k 0) :
    p = a ∨ p = b ∨ (∃ t ≤ k, p = b + 10^(t+1)*a) ∨ ∃ t ≤ k, p = a + 10^(t+1)*b := by
  have hn : p % 10 ≠ 0 := by
    intro hz
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with he | he
    · omega
    · rw [← he] at hp
      exact (by decide : ¬ Nat.Prime 10) hp
  rw [Nat.digits_def' (by decide : 1 < 10) hp.pos] at h
  change p % 10 ::ₘ (Nat.digits 10 (p / 10) : Multiset ℕ) ≤ _ at h
  have hx := Multiset.mem_cons.mp (Multiset.mem_of_le h (Multiset.mem_cons_self _ _))
  have he := Nat.mod_add_div p 10
  rcases hx with hb | hx
  · rw [hb, Multiset.cons_le_cons_iff] at h
    have ht := oneDigit _ _ _ h
    rw [Nat.ofDigits_digits] at ht
    rcases ht with ht | ⟨t, ht, hq⟩
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inl ⟨t, ht, by rw [hb, hq] at he; rw [pow_succ]; linear_combination -he⟩))
  rcases Multiset.mem_cons.mp hx with ha | hx
  · rw [ha, Multiset.cons_swap b a, Multiset.cons_le_cons_iff] at h
    have ht := oneDigit _ _ _ h
    rw [Nat.ofDigits_digits] at ht
    rcases ht with ht | ⟨t, ht, hq⟩
    · exact .inl (by omega)
    · exact .inr (.inr (.inr ⟨t, ht, by rw [ha, hq] at he; rw [pow_succ]; linear_combination -he⟩))
  exact (hn (Multiset.mem_replicate.mp hx).2).elim

lemma rowDigits {a b : ℕ} (ha : a ∈ Icc 1 9) (hb : b ∈ Icc 1 9) (k : ℕ) :
    (Nat.digits 10 (b + 10^(k+1)*a) : Multiset ℕ) = b ::ₘ a ::ₘ Multiset.replicate k 0 := by
  rw [Finset.mem_Icc] at ha hb
  have he := Nat.digits_append_zeroes_append_digits (b := 10) (k := k) (n := b)
    (by decide) (show 0 < a by omega)
  rw [Nat.digits_of_lt _ _ (by omega) (by omega), Nat.digits_of_lt 10 a (by omega) (by omega),
    List.length_singleton, add_comm 1 k] at he
  rw [← he, ← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_replicate]
  simp [add_comm, add_left_comm]
  rw [add_comm, Multiset.singleton_add, Multiset.cons_swap a b]

lemma countRow {a b : ℕ} (ha : a ∈ Icc 1 9) (hb : b ∈ Icc 1 9) (k : ℕ) :
    A039993 (b + 10^(k+1)*a) =
    ((insert a (insert b (((range (k+1)).image fun t => b + 10^(t+1)*a) ∪
      ((range (k+1)).image fun t => a + 10^(t+1)*b)))).filter Nat.Prime).card := by
  unfold A039993
  apply congrArg Finset.card
  ext p
  simp only [mem_filter, mem_range, mem_insert, mem_union, mem_image]
  constructor
  · rintro ⟨_, hp, hd⟩
    rw [rowDigits ha hb] at hd
    refine ⟨?_, hp⟩
    rcases classify hp hd with h | h | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨t, by omega, rfl⟩))
    · exact .inr (.inr (.inr ⟨t, by omega, rfl⟩))
  · rintro ⟨hm, hp⟩
    have hd : (Nat.digits 10 p : Multiset ℕ) ≤ (Nat.digits 10 (b + 10^(k+1)*a) : Multiset ℕ) := by
      rw [rowDigits ha hb]
      rcases hm with rfl | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · rw [Nat.digits_of_lt _ _ hp.ne_zero (show p < 10 by have := mem_Icc.mp ha; omega)]
        exact (Multiset.cons_le_cons _ (Multiset.zero_le _)).trans (Multiset.le_cons_self _ _)
      · rw [Nat.digits_of_lt _ _ hp.ne_zero (show p < 10 by have := mem_Icc.mp hb; omega)]
        exact Multiset.cons_le_cons _ (Multiset.zero_le _)
      · rw [rowDigits ha hb]
        exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.replicate_mono _ (by omega)))
      · rw [rowDigits hb ha, Multiset.cons_swap b a]
        exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.replicate_mono _ (by omega)))
    have hl := Multiset.card_le_card hd
    rw [Multiset.coe_card, Multiset.coe_card] at hl
    exact ⟨(Nat.lt_base_pow_length_digits (m := p) (by decide : 1 < 10)).trans_le
      (Nat.pow_le_pow_right (by decide) hl), hp, hd⟩

lemma small (n : ℕ) (hn : n ≤ 3) : ∃ m : ℕ, 0 < m ∧ A039993 m = n := by
  interval_cases n
  · exact ⟨1, by decide, by decide +kernel⟩
  · exact ⟨2, by decide, by decide +kernel⟩
  · exact ⟨25, by decide, by decide +kernel⟩
  · exact ⟨13, by decide, by decide +kernel⟩

/-- A missed level forces two different new primes, and fixes the preceding count. -/
lemma doubleJump (S : Finset ℕ) (x y n : ℕ)
    (hl : (S.filter Nat.Prime).card < n)
    (hr : n < ((insert x (insert y S)).filter Nat.Prime).card) :
    x.Prime ∧ y.Prime ∧ x ≠ y ∧ n = (S.filter Nat.Prime).card + 1 := by
  have he := card_insert_le x (insert y (S.filter Nat.Prime))
  have hf := card_insert_le y (S.filter Nat.Prime)
  rw [filter_insert, filter_insert] at hr
  split at hr <;> rename_i hx
  · split at hr <;> rename_i hy
    · refine ⟨hx, hy, ?_, by omega⟩
      rintro rfl
      rw [insert_idem] at hr
      omega
    · have := card_insert_le x (S.filter Nat.Prime)
      omega
  · split at hr <;> omega

lemma firstCrossing (a b : ℕ) (n : ℕ) (hn : 4 ≤ n)
    (F : ℕ → Finset ℕ) (hF : ∀ k, F k = insert a (insert b
      (((range (k+1)).image fun t => b + 10^(t+1)*a) ∪
        ((range (k+1)).image fun t => a + 10^(t+1)*b))))
    (reach : ∃ k, n ≤ ((F k).filter Nat.Prime).card) :
    (∃ k, ((F k).filter Nat.Prime).card = n) ∨
    (∃ k, (b + 10^(k+2)*a).Prime ∧ (a + 10^(k+2)*b).Prime ∧ a ≠ b ∧
      n = ((F k).filter Nat.Prime).card + 1) := by
  let j := Nat.find reach
  have hj : n ≤ ((F j).filter Nat.Prime).card := Nat.find_spec reach
  rcases hj.eq_or_lt with he | hs
  · exact .inl ⟨j, he.symm⟩
  cases he : j with
  | zero =>
    have hc : (F 0).card ≤ 4 := by
      rw [hF]
      simp only [zero_add, range_one, image_singleton, singleton_union]
      exact (card_insert_le _ _).trans (by
        have hx := card_insert_le b ({b + 10^(1)*a, a + 10^(1)*b} : Finset ℕ)
        have hy := card_insert_le (b + 10^(1)*a) ({a + 10^(1)*b} : Finset ℕ)
        rw [card_singleton] at hy
        omega)
    rw [he] at hs
    exact ((not_lt.mpr ((card_filter_le _ _).trans (hc.trans hn))) hs).elim
  | succ k =>
    have hl : ((F k).filter Nat.Prime).card < n :=
      lt_of_not_ge (Nat.find_min reach (show k < j by omega))
    have hu : F (k+1) = insert (b + 10^(k+2)*a) (insert (a + 10^(k+2)*b) (F k)) := by
      rw [hF, hF k, range_add_one, image_insert, image_insert]
      ext x
      simp only [mem_union, mem_insert]
      tauto
    rw [he, hu] at hs
    obtain ⟨hx, hy, hd, heq⟩ := doubleJump _ _ _ _ hl hs
    exact .inr ⟨k, hx, hy, fun h => hd (by rw [h]), heq⟩

lemma reaches {a b : ℕ} (ha : a ∈ Icc 1 9) (n : ℕ)
    (hg : {t : ℕ | (b + 10^(t+1)*a).Prime}.Infinite)
    (F : ℕ → Finset ℕ) (hF : ∀ k, F k = insert a (insert b
      (((range (k+1)).image fun t => b + 10^(t+1)*a) ∪
        ((range (k+1)).image fun t => a + 10^(t+1)*b)))) :
    ∃ k, n ≤ ((F k).filter Nat.Prime).card := by
  obtain ⟨s, hs, hn⟩ := hg.exists_subset_card_eq n
  let f := fun t : ℕ => b + 10^(t+1)*a
  have hf : StrictMono f := by
    intro t u h
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide) (Nat.add_lt_add_right h 1)) (mem_Icc.mp ha).1) _
  refine ⟨s.sup id, ?_⟩
  rw [← hn, ← card_image_of_injective s hf.injective]
  apply card_le_card
  intro x hx
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
  refine mem_filter.mpr ⟨?_, hs ht⟩
  rw [hF]
  exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _
    (mem_image.mpr ⟨t, mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) ht)), rfl⟩)))

lemma unitDigit {a b k : ℕ} (hp : (b + 10^(k+2)*a).Prime) (ha : 0 < a)
    (hb : b ∈ Icc 1 9) : b ∈ ({1,3,7,9} : Finset ℕ) := by
  have hlarge : 10 < b + 10^(k+2)*a := by
    have h : 10^1 ≤ (10:ℕ)^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.le_mul_of_pos_right (10^(k+2)) ha
    have := (mem_Icc.mp hb).1
    omega
  have hno (d : ℕ) (hd : d = 2 ∨ d = 5) (h : d ∣ b) : False := by
    have hd' : d ∣ 10 := by rcases hd with rfl | rfl <;> decide
    have hs := (Nat.dvd_prime hp).mp (dvd_add h (dvd_mul_of_dvd_left
      (dvd_pow hd' (show k+2 ≠ 0 by omega)) a))
    omega
  have hx : ¬ 2 ∣ b := hno 2 (.inl rfl)
  have hy : ¬ 5 ∣ b := hno 5 (.inr rfl)
  have hz := mem_Icc.mp hb
  simp only [mem_insert, mem_singleton]
  omega

lemma excludesThree {a b k : ℕ} (hp : (b + 10^(k+2)*a).Prime) (ha : 0 < a) :
    ¬ 3 ∣ b + a := by
  intro h
  have ht : (10:ℕ) ≡ 1 [MOD 3] := by decide
  have he := (Nat.ModEq.refl b (n := 3)).add ((ht.pow (k+2)).mul_right a)
  rw [one_pow, one_mul] at he
  have hd := (Nat.dvd_prime hp).mp ((he.dvd_iff (dvd_refl 3)).mpr h)
  have h₁ : (10:ℕ)^1 ≤ 10^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ := Nat.le_mul_of_pos_right (10^(k+2)) ha
  omega

/-- A row with a nonunit digit or identical endpoints fills its entire initial
interval. This assertion has no infinitude hypothesis. -/
lemma rowInterval {a b : ℕ} (ha : a ∈ Icc 1 9) (hb : b ∈ Icc 1 9)
    (hgood : a ∉ ({1,3,7,9} : Finset ℕ) ∨ b ∉ ({1,3,7,9} : Finset ℕ) ∨ a = b)
    {n : ℕ} (reach : ∃ k : ℕ, n ≤ A039993 (b + 10^(k+1)*a)) :
    ∃ m : ℕ, 0 < m ∧ A039993 m = n := by
  by_cases hl : n ≤ 3
  · exact small n hl
  simp_rw [countRow ha hb] at reach
  rcases firstCrossing a b n (by omega) _ (fun k => rfl) reach with
    ⟨k, he⟩ | ⟨k, hx, hy, hd, _⟩
  · exact ⟨_, Nat.add_pos_left (mem_Icc.mp hb).1 _, (countRow ha hb k).trans he⟩
  have hu := unitDigit hx (mem_Icc.mp ha).1 hb
  have hv := unitDigit hy (mem_Icc.mp hb).1 ha
  tauto

lemma oneOrientation {a b : ℕ} (ha : a ∈ Icc 1 9) (hb : b ∈ Icc 1 9)
    (hgood : a ∉ ({1,3,7,9} : Finset ℕ) ∨ b ∉ ({1,3,7,9} : Finset ℕ) ∨ a = b)
    (hg : {t : ℕ | (b + 10^(t+1)*a).Prime}.Infinite) :
    ∀ n : ℕ, ∃ m : ℕ, 0 < m ∧ A039993 m = n := by
  intro n
  refine rowInterval ha hb hgood ?_
  simp_rw [countRow ha hb]
  exact reaches ha n hg _ (fun k => rfl)

lemma blockDigits {a b : ℕ} (ha : a ∈ Icc 1 9) (hb : b ∈ Icc 1 9) (t : ℕ) :
    Nat.digits 10 (Nat.ofDigits 10 (b :: List.replicate t a)) = b :: List.replicate t a := by
  have h₁ := mem_Icc.mp ha
  have h₂ := mem_Icc.mp hb
  have good (x : ℕ) (hx : x ∈ b :: List.replicate t a) : x ∈ Icc 1 9 := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    rw [(List.mem_replicate.mp hx).2]
    exact ha
  apply Nat.digits_ofDigits 10 (by decide)
  · intro x hx
    have := mem_Icc.mp (good x hx)
    omega
  · intro h
    have := mem_Icc.mp (good _ (List.getLast_mem h))
    omega

lemma lastDigit {p a b k : ℕ} (hp : p.Prime)
    (hd : (Nat.digits 10 p : Multiset ℕ) ≤ b ::ₘ Multiset.replicate k a)
    (ha : a ∈ Icc 1 9) (hgood : a ∉ ({1,3,7,9} : Finset ℕ) ∨ a = b) :
    p = a ∨ ∃ t ≤ k, Nat.digits 10 p = b :: List.replicate t a := by
  rw [Nat.digits_def' (by decide : 1 < 10) hp.pos] at hd ⊢
  change p % 10 ::ₘ (Nat.digits 10 (p / 10) : Multiset ℕ) ≤ _ at hd
  by_cases hh : p % 10 = b
  · rw [hh, Multiset.cons_le_cons_iff] at hd
    obtain ⟨t, ht, he⟩ := Multiset.le_replicate_iff.mp hd
    rw [Multiset.eq_replicate, Multiset.coe_card] at he
    right
    exact ⟨t, ht, by rw [hh, List.eq_replicate_iff.mpr ⟨he.1, fun x hx =>
      he.2 x (Multiset.mem_coe.mpr hx)⟩]⟩
  have hx := Multiset.mem_cons.mp (Multiset.mem_of_le hd (Multiset.mem_cons_self _ _))
  have hlast := (Multiset.mem_replicate.mp (hx.resolve_left hh)).2
  have hnu := hgood.resolve_right (by omega)
  have he := Nat.mod_add_div p 10
  have hdv : 2 ∣ a ∨ 5 ∣ a := by
    simp only [mem_insert, mem_singleton] at hnu
    have := mem_Icc.mp ha
    omega
  have forced (d : ℕ) (h : d ∣ a) (h10 : d ∣ 10) (hne : d ≠ 1) : p = a := by
    have hdp : d ∣ p := by
      rw [← he, hlast]
      exact dvd_add h (dvd_mul_of_dvd_left h10 _)
    have hdp' := ((Nat.dvd_prime hp).mp hdp).resolve_left hne
    have := Nat.le_of_dvd (by decide : 0 < 10) h10
    have h₁ := mem_Icc.mp ha
    omega
  exact .inl (hdv.elim (fun h => forced 2 h (by decide) (by decide))
    (fun h => forced 5 h (by decide) (by decide)))

lemma blockCount {a b : ℕ} (ha : a ∈ Icc 1 9) (hb : b ∈ Icc 1 9)
    (hgood : a ∉ ({1,3,7,9} : Finset ℕ) ∨ a = b) (k : ℕ) :
    A039993 (Nat.ofDigits 10 (b :: List.replicate (k+1) a)) =
    ((insert a ((range (k+2)).image fun t =>
      Nat.ofDigits 10 (b :: List.replicate t a))).filter Nat.Prime).card := by
  unfold A039993
  rw [blockDigits ha hb]
  apply congrArg Finset.card
  ext p
  simp only [mem_filter, mem_range, mem_insert, mem_image]
  change (_ ∧ _ ∧ (_ : Multiset ℕ) ≤ b ::ₘ (List.replicate (k+1) a : Multiset ℕ)) ↔ _
  rw [Multiset.coe_replicate]
  constructor
  · rintro ⟨_, hp, hd⟩
    refine ⟨?_, hp⟩
    rcases lastDigit hp hd ha hgood with h | ⟨t, ht, he⟩
    · exact .inl h
    · exact .inr ⟨t, by omega, by rw [← he, Nat.ofDigits_digits]⟩
  · rintro ⟨hm, hp⟩
    have hd : (Nat.digits 10 p : Multiset ℕ) ≤ b ::ₘ Multiset.replicate (k+1) a := by
      rcases hm with rfl | ⟨t, ht, rfl⟩
      · have := mem_Icc.mp ha
        rw [Nat.digits_of_lt _ _ hp.ne_zero (by omega), Multiset.replicate_succ]
        exact (Multiset.cons_le_cons _ (Multiset.zero_le _)).trans (Multiset.le_cons_self _ _)
      · rw [blockDigits ha hb]
        change b ::ₘ (List.replicate t a : Multiset ℕ) ≤ _
        rw [Multiset.coe_replicate]
        exact Multiset.cons_le_cons b (Multiset.replicate_mono _ (by omega))
    have hl := Multiset.card_le_card hd
    simp only [Multiset.coe_card, Multiset.card_cons, Multiset.card_replicate] at hl
    rw [List.length_cons, List.length_replicate]
    exact ⟨(Nat.lt_base_pow_length_digits (m := p) (by decide : 1 < 10)).trans_le
      (Nat.pow_le_pow_right (by decide) hl), hp, hd⟩

lemma blockInterval {a b : ℕ} (ha : a ∈ Icc 1 9) (hb : b ∈ Icc 1 9)
    (hgood : a ∉ ({1,3,7,9} : Finset ℕ) ∨ a = b)
    {n : ℕ} (reach : ∃ k : ℕ, n ≤ A039993 (Nat.ofDigits 10 (b :: List.replicate (k+1) a))) :
    ∃ m : ℕ, 0 < m ∧ A039993 m = n := by
  by_cases hl : n ≤ 3
  · exact small n hl
  let f := fun t => Nat.ofDigits 10 (b :: List.replicate t a)
  let F := fun k => insert a ((range (k+2)).image f)
  simp_rw [blockCount ha hb hgood] at reach
  change ∃ k : ℕ, n ≤ ((F k).filter Nat.Prime).card at reach
  let j := Nat.find reach
  have hj : n ≤ ((F j).filter Nat.Prime).card := Nat.find_spec reach
  rcases hj.eq_or_lt with he | hs
  · refine ⟨_, ?_, (blockCount ha hb hgood j).trans he.symm⟩
    rw [Nat.ofDigits_cons]
    exact Nat.add_pos_left (mem_Icc.mp hb).1 _
  cases he : j with
  | zero =>
    have hc : (F 0).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (card_range 2).le) 1)
    rw [he] at hs
    have hu := (card_filter_le (s := F 0) Nat.Prime).trans hc
    omega
  | succ k =>
    have hlt : ((F k).filter Nat.Prime).card < n :=
      lt_of_not_ge (Nat.find_min reach (show k < j by omega))
    have hu : F (k+1) = insert (f (k+2)) (F k) := by
      unfold F
      rw [range_add_one, image_insert, insert_comm]
    rw [he, hu, filter_insert] at hs
    have := card_insert_le (f (k+2)) ((F k).filter Nat.Prime)
    split at hs <;> omega

/-- This covers repunits when a = b = 1, and also each of the shapes
22...2b, 44...4b, 55...5b, 66...6b and 88...8b. -/
lemma blockPrimes {a b : ℕ} (ha : a ∈ Icc 1 9) (hb : b ∈ Icc 1 9)
    (hgood : a ∉ ({1,3,7,9} : Finset ℕ) ∨ a = b)
    (hg : {t : ℕ | (Nat.ofDigits 10 (b :: List.replicate t a)).Prime}.Infinite) :
    ∀ n : ℕ, ∃ m : ℕ, 0 < m ∧ A039993 m = n := by
  intro n
  refine blockInterval ha hb hgood ?_
  obtain ⟨s, hs, hn⟩ := hg.exists_subset_card_eq n
  let f := fun t => Nat.ofDigits 10 (b :: List.replicate t a)
  have hf : Function.Injective f := by
    intro t u he
    have eq := congrArg (Nat.digits 10) he
    unfold f at eq
    rw [blockDigits ha hb, blockDigits ha hb] at eq
    simpa using congrArg List.length eq
  refine ⟨s.sup id, ?_⟩
  rw [blockCount ha hb hgood, ← hn, ← card_image_of_injective s hf]
  apply card_le_card
  intro x hx
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
  refine mem_filter.mpr ⟨?_, hs ht⟩
  have hl : t ≤ s.sup id := le_sup (f := id) ht
  exact mem_insert_of_mem (mem_image.mpr ⟨t, mem_range.mpr (by omega), rfl⟩)

-- The first 13 levels, using the row proposed by @neoport-coder.
-- Lucas certificates adapted from our A355971 proof, PR 405366.
private lemma findFactor (L : List ℕ) (q : ℕ) (pq : q.Prime)
    (pl : ∀ p ∈ L, Nat.Prime p) (d : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => simp at d; have := pq.two_le; omega
  | cons p L ih =>
    rw [List.prod_cons,pq.dvd_mul] at d
    rcases d with d|d
    · have := (pl p (by simp)).eq_one_or_self_of_dvd q d
      exact List.mem_cons.mpr (Or.inl (this.resolve_left pq.ne_one))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => pl r (List.mem_cons_of_mem p hr)) d))

private lemma certify (p a : ℕ) (L : List ℕ) (hp : 2 ≤ p) (sz : p < 2^128)
    (pl : ∀ q ∈ L, Nat.Prime q) (pr : L.prod = p-1)
    (test :
      let g := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f e =>
        (f (e/2) ^ 2 * (if e % 2 = 0 then 1 else a)) % p) 128
      g (p-1) = 1 ∧ (L.all fun q => g ((p-1)/q) != 1) = true) : Nat.Prime p := by
  have : NeZero p := ⟨by omega⟩
  let F : ℕ → ℕ → ℕ := fun r : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f e =>
      (f (e/2) ^ 2 * (if e % 2 = 0 then 1 else a)) % p) r
  have eq (r e : ℕ) (lt : e < 2^r) : (Nat.cast (F r e) : ZMod p) = (↑a : ZMod p)^e := by
    induction r generalizing e with
    | zero =>
      have : e = 0 := by simpa using lt
      subst e
      change (↑(1 : ℕ) : ZMod p) = _
      simp
    | succ r ih =>
      change (Nat.cast ((F r (e/2) ^ 2 * (if e % 2 = 0 then 1 else a)) % p) : ZMod p) = _
      rw [pow_succ] at lt
      rw [ZMod.natCast_mod, Nat.cast_mul,Nat.cast_pow,ih _ (by omega), ← pow_mul]
      split
      · rw [Nat.cast_one,mul_one,show e/2*2 = e by omega]
      · rw [← pow_succ,show e/2*2+1 = e by omega]
  have bound (r e : ℕ) : F r e < p := by
    cases r
    · exact hp
    · exact Nat.mod_lt _ (by omega)
  change F 128 (p-1) = 1 ∧ (L.all fun q => F 128 ((p-1)/q) != 1) = true at test
  apply lucas_primality p (↑a : ZMod p)
  · rw [← eq 128 (p-1) (by omega),test.1,Nat.cast_one]
  intro q hq d
  rw [← eq 128 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  have mem := findFactor L q hq pl (pr ▸ d)
  have ne := (List.all_eq_true.mp test.2) q mem
  intro e
  have ev := congrArg ZMod.val e
  have : Fact (1 < p) := ⟨hp⟩
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (bound _ _),ZMod.val_one] at ev
  simp [ev] at ne
private lemma consP {p : ℕ} {L : List ℕ} (a : p.Prime) (b : ∀ q ∈ L, Nat.Prime q) :
    ∀ q ∈ p::L, Nat.Prime q := by
  intro q h
  rcases List.mem_cons.mp h with rfl|h
  · exact a
  · exact b q h

private lemma nilP : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp


private lemma prime2 : Nat.Prime 2 := by norm_num
private lemma prime3 : Nat.Prime 3 := by norm_num
private lemma prime23 : Nat.Prime 23 := by norm_num
private lemma prime7 : Nat.Prime 7 := by norm_num
private lemma prime11 : Nat.Prime 11 := by norm_num
private lemma prime13 : Nat.Prime 13 := by norm_num
private lemma prime2003 : Nat.Prime 2003 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime11 (consP prime13 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime5 : Nat.Prime 5 := by norm_num
private lemma prime101 : Nat.Prime 101 := by norm_num
private lemma prime9091 : Nat.Prime 9091 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime101 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime200003 : Nat.Prime 200003 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime11 (consP prime9091 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime9901 : Nat.Prime 9901 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime5 (consP prime11 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime2000003 : Nat.Prime 2000003 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime101 (consP prime9901 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime37 : Nat.Prime 37 := by norm_num
private lemma prime909091 : Nat.Prime 909091 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime5 (consP prime7 (consP prime13 (consP prime37 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime20000003 : Nat.Prime 20000003 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime11 (consP prime909091 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime73 : Nat.Prime 73 := by norm_num
private lemma prime137 : Nat.Prime 137 := by norm_num
private lemma prime99990001 : Nat.Prime 99990001 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime5 (consP prime5 (consP prime5 (consP prime11 (consP prime101 nilP)))))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime2000000000003 : Nat.Prime 2000000000003 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime73 (consP prime137 (consP prime99990001 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime353 : Nat.Prime 353 := by norm_num
private lemma prime449 : Nat.Prime 449 := by norm_num
private lemma prime641 : Nat.Prime 641 := by norm_num
private lemma prime1409 : Nat.Prime 1409 := by norm_num
private lemma prime59 : Nat.Prime 59 := by norm_num
private lemma prime69857 : Nat.Prime 69857 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime37 (consP prime59 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime20000000000000003 : Nat.Prime 20000000000000003 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime353 (consP prime449 (consP prime641 (consP prime1409 (consP prime69857 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime103 : Nat.Prime 103 := by norm_num
private lemma prime17 : Nat.Prime 17 := by norm_num
private lemma prime4013 : Nat.Prime 4013 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime17 (consP prime59 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime239 : Nat.Prime 239 := by norm_num
private lemma prime347 : Nat.Prime 347 := by norm_num
private lemma prime12439951 : Nat.Prime 12439951 := by
  exact certify _ 12 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime5 (consP prime239 (consP prime347 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime21993833369 : Nat.Prime 21993833369 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime13 (consP prime17 (consP prime12439951 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime200000000000000003 : Nat.Prime 200000000000000003 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime11 (consP prime103 (consP prime4013 (consP prime21993833369 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime89 : Nat.Prime 89 := by norm_num
private lemma prime43 : Nat.Prime 43 := by norm_num
private lemma prime31649 : Nat.Prime 31649 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime23 (consP prime43 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime63299 : Nat.Prime 63299 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime31649 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime1052788969 : Nat.Prime 1052788969 := by
  exact certify _ 23 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime7 (consP prime11 (consP prime63299 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime281 : Nat.Prime 281 := by norm_num
private lemma prime4273 : Nat.Prime 4273 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime89 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime17093 : Nat.Prime 17093 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime4273 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime1056689261 : Nat.Prime 1056689261 := by
  exact certify _ 17 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime11 (consP prime281 (consP prime17093 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime20000000000000000000003 : Nat.Prime 20000000000000000000003 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime89 (consP prime101 (consP prime1052788969 (consP prime1056689261 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime41 : Nat.Prime 41 := by norm_num
private lemma prime61 : Nat.Prime 61 := by norm_num
private lemma prime5882353 : Nat.Prime 5882353 := by
  exact certify _ 15 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime7 (consP prime7 (consP prime41 (consP prime61 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime9999999900000001 : Nat.Prime 9999999900000001 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime5 (consP prime5 (consP prime5 (consP prime5 (consP prime5 (consP prime5 (consP prime5 (consP prime11 (consP prime73 (consP prime101 (consP prime137 nilP)))))))))))))))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime2000000000000000000000003 : Nat.Prime 2000000000000000000000003 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime17 (consP prime5882353 (consP prime9999999900000001 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime193 : Nat.Prime 193 := by norm_num
private lemma prime307 : Nat.Prime 307 := by norm_num
private lemma prime4147571 : Nat.Prime 4147571 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime7 (consP prime193 (consP prime307 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime1201 : Nat.Prime 1201 := by norm_num
private lemma prime33629 : Nat.Prime 33629 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime7 (consP prime1201 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime151 : Nat.Prime 151 := by norm_num
private lemma prime167 : Nat.Prime 167 := by norm_num
private lemma prime47 : Nat.Prime 47 := by norm_num
private lemma prime5171 : Nat.Prime 5171 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime11 (consP prime47 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime558469 : Nat.Prime 558469 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime5171 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime28165825547 : Nat.Prime 28165825547 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime151 (consP prime167 (consP prime558469 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime265212793249617641 : Nat.Prime 265212793249617641 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime7 (consP prime33629 (consP prime28165825547 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime200000000000000000000000000000000003 : Nat.Prime 200000000000000000000000000000000003 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime11 (consP prime9091 (consP prime909091 (consP prime4147571 (consP prime265212793249617641 nilP)))))) (by decide +kernel) (by decide +kernel)

lemma initialThirteen (n : ℕ) (hn : n ≤ 13) : ∃ m : ℕ, 0 < m ∧ A039993 m = n := by
  have ha : 2 ∈ Icc (1:ℕ) 9 := by decide
  have hb : 3 ∈ Icc (1:ℕ) 9 := by decide
  refine rowInterval ha hb (.inl (by decide)) ⟨34, hn.trans ?_⟩
  rw [countRow ha hb]
  let T : Finset ℕ := {2, 3, 23, 2003, 200003, 2000003, 20000003, 2000000000003, 20000000000000003, 200000000000000003, 20000000000000000000003, 2000000000000000000000003, 200000000000000000000000000000000003}
  have hc : T.card = 13 := by decide +kernel
  rw [← hc]
  apply card_le_card
  intro p hp
  have hm : T ⊆ insert 2 (insert 3
      (((range 35).image fun t => 3 + 10^(t+1)*2) ∪
       ((range 35).image fun t => 2 + 10^(t+1)*3))) := by decide +kernel
  refine mem_filter.mpr ⟨hm hp, ?_⟩
  simp only [T, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime2
  · exact prime3
  · exact prime23
  · exact prime2003
  · exact prime200003
  · exact prime2000003
  · exact prime20000003
  · exact prime2000000000003
  · exact prime20000000000000003
  · exact prime200000000000000003
  · exact prime20000000000000000000003
  · exact prime2000000000000000000000003
  · exact prime200000000000000000000000000000000003

/-- An infinite family of primes of either simple shape suffices for reach.
The first consists of two nonzero digits separated by zeros. The second
has copies of a followed by a final b, with a nonunit or a = b. -/
def H1 : Prop :=
  ∃ a ∈ Icc (1:ℕ) 9, ∃ b ∈ Icc (1:ℕ) 9,
    {t : ℕ | (b + 10^(t+1)*a).Prime}.Infinite ∨
    ((a ∉ ({1,3,7,9} : Finset ℕ) ∨ a = b) ∧
     {t : ℕ | (Nat.ofDigits 10 (b :: List.replicate t a)).Prime}.Infinite)

/-- Only paired reversals from five unordered endpoint pairs need repair.
The required count is the preceding rank plus one. No repair is needed
if any single-orientation row or any block already reaches the rank. -/
def H2 : Prop :=
  ∀ a ∈ ({1,3,7,9} : Finset ℕ), ∀ b ∈ ({1,3,7,9} : Finset ℕ), a ≠ b → ¬ 3 ∣ b + a →
    ∀ k : ℕ, (b + 10^(k+2)*a).Prime → (a + 10^(k+2)*b).Prime →
    let n := A039993 (b + 10^(k+1)*a) + 1
    13 < n →
    (∀ c ∈ Icc (1:ℕ) 9, ∀ d ∈ Icc (1:ℕ) 9,
      (c ∉ ({1,3,7,9} : Finset ℕ) ∨ d ∉ ({1,3,7,9} : Finset ℕ) ∨ c = d) →
      ∀ j : ℕ, A039993 (d + 10^(j+1)*c) < n) →
    (∀ c ∈ Icc (1:ℕ) 9, ∀ d ∈ Icc (1:ℕ) 9,
      (c ∉ ({1,3,7,9} : Finset ℕ) ∨ c = d) →
      ∀ j : ℕ, A039993 (Nat.ofDigits 10 (d :: List.replicate (j+1) c)) < n) →
    ∃ m : ℕ, 0 < m ∧ A039993 m = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a076449.main := by
  rintro ⟨a, ha, b, hb, h⟩ repair n
  by_cases hs : n ≤ 13
  · exact initialThirteen n hs
  rcases h with hg | ⟨hgood, hg⟩
  · let F := fun k : ℕ => insert a (insert b
      (((range (k+1)).image fun t => b + 10^(t+1)*a) ∪
        ((range (k+1)).image fun t => a + 10^(t+1)*b)))
    have hr := reaches ha n hg F (fun _ => rfl)
    rcases firstCrossing a b n (by omega) F (fun _ => rfl) hr with
      ⟨k, he⟩ | ⟨k, hx, hy, hd, he⟩
    · exact ⟨_, Nat.add_pos_left (mem_Icc.mp hb).1 _, (countRow ha hb k).trans he⟩
    have hu := unitDigit hx (mem_Icc.mp ha).1 hb
    have hv := unitDigit hy (mem_Icc.mp hb).1 ha
    have hm := excludesThree hx (mem_Icc.mp ha).1
    have hcount : n = A039993 (b + 10^(k+1)*a) + 1 := by rw [countRow ha hb]; exact he
    by_contra hn
    apply hn
    have hfix := repair a hv b hu hd hm k hx hy
    dsimp only at hfix
    rw [← hcount] at hfix
    apply hfix (by omega)
    · intro c hc d hD hgood j
      exact lt_of_not_ge (fun hh => hn (rowInterval hc hD hgood ⟨j, hh⟩))
    · intro c hc d hD hgood j
      exact lt_of_not_ge (fun hh => hn (blockInterval hc hD hgood ⟨j, hh⟩))
  · exact blockPrimes ha hb hgood hg n

end OMA.R_oeis_a076449_R1
