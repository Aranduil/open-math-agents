import OMAReductions.R_oeis_a270072_R1

-- Step oeis-a270072.R1.H1: hypothesis H1 of reduction oeis-a270072.R1
-- Credit: @PythonProgrammer77

open OMA.S_oeis_a270072

namespace RowCertificate

/- The binary digits of a generation are the row states, starting at
the low bit. The exclusive-or of three aligned copies tests for odd
weight. Toggling the triple intersection removes the weight-three case. -/
private def tick (x : ℕ) : ℕ :=
  let y := x <<< 1
  let z := x <<< 2
  (x ^^^ y ^^^ z) ^^^ (x &&& y &&& z)

private def fresh : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, d, m =>
    let g := Nat.gcd d m
    if g = 1 then decide (1 < d) else fresh k (d / g) g

private def encode (w : List Bool) : ℕ :=
  Nat.ofDigits 2 (w.map fun b => if b then 1 else 0)

private theorem bit (w : List Bool) (i : ℕ) :
    (encode w).testBit i = w.getD i false := by
  induction w generalizing i with
  | nil => simp [encode]
  | cons b w ih =>
    change ((if b then 1 else 0) + 2 * encode w).testBit i = _
    cases i with
    | zero =>
      rw [Nat.testBit_zero, Nat.add_mul_mod_self_left, List.getD_cons_zero]
      cases b <;> decide
    | succ i =>
      rw [Nat.testBit_succ, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by cases b <;> decide), zero_add, ih, List.getD_cons_succ]

private theorem pad (w : List Bool) (i : ℕ) :
    (w ++ [false,false]).getD i false = w.getD i false := by
  by_cases h : i < w.length
  · exact List.getD_append w _ false i h
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_default w _ (by omega)]
    generalize i - w.length = j
    rcases j with _|_|j <;> rfl

private theorem cell (w : List Bool) (i : ℕ) :
    let z := [false,false] ++ w ++ [false,false]
    (step w).getD i false =
      ([z.getD i false, z.getD (i+1) false, z.getD (i+2) false].count true == 1) := by
  by_cases hi : i < w.length + 2
  · simp only [step, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
  · let t := [false,false] ++ w
    have ht : t.length ≤ i := by simp [t]; omega
    rw [List.getD_eq_default (step w) _ (by simp [step]; omega)]
    change false = ([ (t ++ [false,false]).getD i false,
      (t ++ [false,false]).getD (i+1) false, (t ++ [false,false]).getD (i+2) false].count true == 1)
    rw [pad, pad, pad, List.getD_eq_default t _ ht, List.getD_eq_default t _ (by omega),
      List.getD_eq_default t _ (by omega)]
    rfl

private theorem truth (x y z : Bool) :
    ([z,y,x].count true == 1) = ((x ^^ y ^^ z) ^^ (x && y && z)) := by
  cases x <;> cases y <;> cases z <;> decide

private theorem translate (w : List Bool) :
    encode (step w) = tick (encode w) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bit, cell]
  simp only [tick, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, bit,
    pad, List.cons_append, List.nil_append, List.getD_cons_succ, truth]
  rcases i with _|_|i
  · simp
  · simp only [List.getD_cons_succ, pad]
    simp
  · simp only [List.getD_cons_succ, pad]
    simp

theorem evolution (n : ℕ) : a (n+1) = tick (a n) := by
  change encode (rows (n+1)) = tick (encode (rows n))
  rw [rows,translate]

/-- Removing a common factor from d does not lose the ability to use a
prime that survives the removal. After removal only the gcd matters. -/
private theorem fresh_sound (k d m : ℕ) (h : fresh k d m = true) :
    ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ ¬p ∣ m := by
  induction k generalizing d m with
  | zero => simp [fresh] at h
  | succ k ih =>
    by_cases hg : d.gcd m = 1
    · have hd : 1 < d := by simpa [fresh, hg] using h
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd.ne'
      exact ⟨p,hp,hpd,fun hpm =>
        Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpd hpm hg⟩
    · have h' : fresh k (d / d.gcd m) (d.gcd m) = true := by simpa [fresh,hg] using h
      obtain ⟨p,hp,hp',hne⟩ := ih _ _ h'
      have hpd := hp'.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d m))
      exact ⟨p,hp,hpd,fun hpm => hne (Nat.dvd_gcd hpd hpm)⟩

/- Each block returns the next word, the product of its words and a
test taking an earlier product as input. Only the residue of the input
modulo the block product matters for primes dividing a word of the block.
This keeps large integers near the top of the tree. -/
private def block : ℕ → ℕ → ℕ × ℕ × (ℕ → Bool)
  | 0, x => (tick x, x, fun m => fresh 128 x m)
  | k+1, x =>
    let l := block k x
    let r := block k l.1
    (r.1, l.2.1 * r.2.1, fun m => l.2.2 (m % l.2.1) && r.2.2 ((m * l.2.1) % r.2.1))

private theorem block_data (k n : ℕ) :
    (block k (a n)).1 = a (n + 2^k) ∧
    ∀ j, n ≤ j → j < n + 2^k → a j ∣ (block k (a n)).2.1 := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, block, evolution]
    refine ⟨trivial, ?_⟩
    intro j hj hu
    rw [show j = n by omega]
  | succ k ih =>
    obtain ⟨he,hl⟩ := ih n
    obtain ⟨he',hr⟩ := ih (n+2^k)
    simp only [block, he, he', pow_succ]
    constructor
    · congr 1; omega
    · intro j hj hu
      by_cases h : j < n+2^k
      · exact dvd_mul_of_dvd_left (hl j hj h) _
      · exact dvd_mul_of_dvd_right (hr j (by omega) (by omega)) _

private theorem block_sound (k n m : ℕ)
    (ok : (block k (a n)).2.2 m = true) :
    ∀ j, n ≤ j → j < n + 2^k →
    ∃ p : ℕ, p.Prime ∧ p ∣ a j ∧ ¬p ∣ m ∧ ∀ i, n ≤ i → i < j → ¬p ∣ a i := by
  induction k generalizing n m with
  | zero =>
    obtain ⟨p,hp,hd,hn⟩ := fresh_sound 128 (a n) m ok
    intro j hj hu
    rw [pow_zero] at hu
    have h : j = n := by omega
    subst j
    exact ⟨p,hp,hd,hn,fun i hi hu => by omega⟩
  | succ k ih =>
    obtain ⟨he,hl⟩ := block_data k n
    have hr := (block_data k (n+2^k)).2
    simp only [block, he, Bool.and_eq_true] at ok
    intro j hj hu
    rw [pow_succ] at hu
    by_cases h : j < n+2^k
    · obtain ⟨p,hp,hd,hn,hi⟩ := ih n _ ok.1 j hj h
      have hpl := hd.trans (hl j hj h)
      exact ⟨p,hp,hd,fun hh => hn ((Nat.dvd_mod_iff hpl).mpr hh),hi⟩
    · have h0 : n+2^k ≤ j := by omega
      have h1 : j < n + 2^k + 2^k := by omega
      obtain ⟨p,hp,hd,hn,hi⟩ := ih (n+2^k) _ ok.2 j h0 h1
      have hpr := hd.trans (hr j h0 h1)
      have hnp : ¬ p ∣ m * (block k (a n)).2.1 :=
        fun hh => hn ((Nat.dvd_mod_iff hpr).mpr hh)
      refine ⟨p,hp,hd,fun hh => hnp (dvd_mul_of_dvd_left hh _),?_⟩
      intro i hi0 hu'
      by_cases hi' : i < n+2^k
      · exact fun hh => hnp (dvd_mul_of_dvd_right (hh.trans (hl i hi0 hi')) _)
      · exact hi i (by omega) hu'

theorem fresh_range {k : ℕ} (h : (block k 15).2.2 1 = true) (n : ℕ) (hn : n < 2^k) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a n ∧ ∀ m < n, ¬p ∣ a m := by
  obtain ⟨p,hp,hd,_,hl⟩ := block_sound k 0 1 h n (by omega) (by omega)
  exact ⟨p,hp,hd,fun i hi => hl i (Nat.zero_le i) hi⟩

/- This extends the target range. The earlier desk notes by @LDJAI
reported Lean checks through generation 1023 and a separate GMP computation
through 49152. Here the product and remainder tree itself is checked in Lean. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem first16384 (n : ℕ) (hn : n < 16384) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a n ∧ ∀ m < n, ¬p ∣ a m :=
  fresh_range (k := 14) (by decide +kernel) n hn

end RowCertificate

theorem OMA.solution : OMA.R_oeis_a270072_R1.H1 := by
  intro n hn
  exact RowCertificate.first16384 n (by omega)
