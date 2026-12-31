import OMAReductions.R_oeis_a231557_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a231557.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a231557.R1.H2.R1.H1.R1.H2.R1
-- Credit: @s618392

/-!
A finite check by the kernel. For each odd m with 465 < m ≤ 930, either m or m + 4 is prime
(trial division), or a table gives j with m + 2 (4 ^ j - (j + 1)) prime. Primes below 4 · 10⁶
are checked by trial division. Larger ones carry Pratt certificates: a witness `a` of order
p - 1 modulo p, checked with `lucas_primality`, and the full list of prime factors of p - 1,
each certified earlier in the list or by trial division.
-/

namespace OMA.P_oeis_a231557_R1_H2_R1_H1_R1_H2_R1_H1

/-! ### Trial division -/

def ndA (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 => if n < d * d then true else if n % d = 0 then false else ndA n (d + 1) f

def pr (n : ℕ) : Bool := decide (2 ≤ n) && ndA n 2 2000

lemma ndA_spec (n : ℕ) : ∀ f d : ℕ, ndA n d f = true ↔
    ∀ e, d ≤ e → e < d + f → e * e ≤ n → n % e ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro d
    simp only [ndA, true_iff]
    intro e h1 h2
    omega
  | succ f ih =>
    intro d
    simp only [ndA]
    by_cases h1 : n < d * d
    · simp only [h1, if_true, true_iff]
      intro e he _ hee
      have : d * d ≤ e * e := Nat.mul_le_mul he he
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        constructor
        · intro h; exact absurd h (by decide)
        · intro h
          exact absurd h2 (h d le_rfl (by omega) (by omega))
      · simp only [h2, if_false, ih]
        constructor
        · intro h e he1 he2 hee
          rcases Nat.eq_or_lt_of_le he1 with h' | h'
          · subst h'; exact h2
          · exact h e (by omega) (by omega) hee
        · intro h e he1 he2 hee
          exact h e (by omega) (by omega) hee

lemma pr_prime (n : ℕ) (hn : n < 4000000) (h : pr n = true) : n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [pr, Bool.and_eq_true, decide_eq_true_eq, ndA_spec] at h
  obtain ⟨h2, h⟩ := h
  refine ⟨h2, fun m hm hms hdvd => ?_⟩
  have hmm : m * m ≤ n := Nat.le_sqrt.mp hms
  have h2000 : m < 2002 := by nlinarith
  exact h m hm (by omega) hmm (Nat.mod_eq_zero_of_dvd hdvd)

/-! ### Modular powers -/

def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, b, e, m =>
    if e = 0 then 1 % m else
      if e % 2 = 1 then pm f (b * b % m) (e / 2) m * b % m else pm f (b * b % m) (e / 2) m

lemma pm_spec : ∀ f b e m, e < 2 ^ f → pm f b e m = b ^ e % m := by
  intro f
  induction f with
  | zero => intro b e m h; simp at h; subst h; simp [pm]
  | succ f ih =>
    intro b e m h
    rw [pow_succ] at h
    simp only [pm]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih _ _ _ (by omega), ← Nat.pow_mod, Nat.mod_mul_mod]
      conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega, pow_succ, pow_mul, sq]
    · rw [ih _ _ _ (by omega), ← Nat.pow_mod]
      conv_rhs => rw [show e = 2 * (e / 2) by omega, pow_mul, sq]

/-! ### Pratt certificates -/

def strip1 : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | f + 1, n, q => if 2 ≤ q ∧ 0 < n ∧ n % q = 0 then strip1 f (n / q) q else n

def strip (f : ℕ) : ℕ → List ℕ → ℕ
  | n, [] => n
  | n, q :: qs => strip f (strip1 f n q) qs

lemma strip1_dvd (r : ℕ) (hr : r.Prime) :
    ∀ f n q, q.Prime → r ≠ q → r ∣ n → r ∣ strip1 f n q := by
  intro f
  induction f with
  | zero => intro n q _ _ h; simpa [strip1] using h
  | succ f ih =>
    intro n q hq hrq h
    simp only [strip1]
    split_ifs with hc
    · apply ih _ q hq hrq
      obtain ⟨_, _, hm⟩ := hc
      obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hm
      rw [Nat.mul_div_cancel_left _ hq.pos]
      rcases (Nat.Prime.dvd_mul hr).mp h with h' | h'
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hq).mp h') hrq
      · exact h'
    · exact h

lemma strip_dvd (r : ℕ) (hr : r.Prime) (f : ℕ) :
    ∀ qs n, (∀ q ∈ qs, q.Prime) → r ∉ qs → r ∣ n → r ∣ strip f n qs := by
  intro qs
  induction qs with
  | nil => intro n _ _ h; simpa [strip] using h
  | cons q qs ih =>
    intro n hp hm h
    simp only [strip]
    apply ih
    · intro x hx; exact hp x (by simp [hx])
    · intro hx; exact hm (by simp [hx])
    · exact strip1_dvd r hr f n q (hp q (by simp)) (fun e => hm (by simp [e])) h

def okQ (known : List ℕ) (q : ℕ) : Bool := known.contains q || (decide (q < 4000000) && pr q)

def checkEntry (known : List ℕ) (p a : ℕ) (fs : List ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 2 ^ 256) && fs.all (okQ known) && (strip 256 (p - 1) fs == 1) &&
    (pm 256 a (p - 1) p == 1) && fs.all (fun q => pm 256 a ((p - 1) / q) p != 1)

def checkAll : List (ℕ × ℕ × List ℕ) → List ℕ → Bool
  | [], _ => true
  | (p, a, fs) :: rest, known => checkEntry known p a fs && checkAll rest (p :: known)

lemma entry_prime (known : List ℕ) (p a : ℕ) (fs : List ℕ) (hk : ∀ q ∈ known, q.Prime)
    (h : checkEntry known p a fs = true) : p.Prime := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨h2, hlt⟩, hall⟩, hstrip⟩, hpow⟩, hne⟩ := h
  have fsP : ∀ q ∈ fs, q.Prime := by
    intro q hq
    have := hall q hq
    simp only [okQ, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true,
      decide_eq_true_eq] at this
    rcases this with h' | ⟨h1, h2'⟩
    · exact hk q h'
    · exact pr_prime q h1 h2'
  have hfact : Fact (1 < p) := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← pm_spec 256 a (p - 1) p (by omega), hpow]
    simp
  · intro q hq hdvd hcontra
    have hmem : q ∈ fs := by
      by_contra hn
      have := strip_dvd q hq 256 fs (p - 1) fsP hn hdvd
      rw [hstrip] at this
      exact hq.one_lt.ne' (Nat.dvd_one.mp this)
    apply hne q hmem
    rw [pm_spec _ _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    have := congrArg ZMod.val hcontra
    rwa [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at this

lemma checkAll_prime : ∀ (l : List (ℕ × ℕ × List ℕ)) (known : List ℕ),
    (∀ q ∈ known, q.Prime) → checkAll l known = true → ∀ e ∈ l, e.1.Prime := by
  intro l
  induction l with
  | nil => intro _ _ _ e he; simp at he
  | cons x rest ih =>
    obtain ⟨p, a, fs⟩ := x
    intro known hk h e he
    simp only [checkAll, Bool.and_eq_true] at h
    have hp := entry_prime known p a fs hk h.1
    rcases List.mem_cons.mp he with rfl | he'
    · exact hp
    · exact ih (p :: known) (by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp
        · exact hk q hq') h.2 e he'

/-! ### The data -/

def cert : List (ℕ × ℕ × List ℕ) := [(2199023256011, 2, [2, 5, 7, 20921, 1501583]),
  (1073741839, 3, [2, 3, 13, 461, 2297]),
  (4294967357, 2, [2, 1073741839]),
  (34359738857, 3, [2, 4294967357]),
  (536871527, 5, [2, 17, 97, 162787]),
  (536871563, 2, [2, 19, 59, 239461]),
  (134218459, 7, [2, 3, 11, 109, 691]),
  (140582017, 5, [2, 3, 122033]),
  (382945414309, 2, [2, 3, 227, 140582017]),
  (576460752303424207, 3, [2, 3, 250889, 382945414309]),
  (8589935399, 11, [2, 11, 2339, 166931]),
  (549755814757, 5, [2, 3, 67, 73, 79, 139, 853])]

lemma cert_ok : checkAll cert [] = true := by decide +kernel

def isP (v : ℕ) : Bool := (decide (v < 4000000) && pr v) || (cert.map Prod.fst).contains v

lemma isP_prime (v : ℕ) (h : isP v = true) : v.Prime := by
  simp only [isP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, List.mem_map] at h
  rcases h with ⟨h1, h2⟩ | ⟨e, he, rfl⟩
  · exact pr_prime v h1 h2
  · exact checkAll_prime cert [] (by simp) cert_ok e he

def JJ : List ℕ := [0, 0, 0, 4, 0, 7, 0, 2, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 5, 0, 0, 0, 4, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 20, 0, 0, 0, 0, 0, 4, 0, 0, 0, 3, 0, 5, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 3, 0, 4, 0, 2, 0, 3, 0, 6, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 2, 0, 0, 0, 5, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 7, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 6, 0, 0, 0, 6, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 2, 0, 3, 0, 0, 0, 5, 0, 0, 0, 2, 0, 0, 0, 0, 0, 14, 0, 0, 0, 4, 0, 0, 0, 3, 0, 0, 0, 2, 0, 5, 0, 0, 0, 4, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 4, 0, 2, 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 5, 0, 0, 0, 6, 0, 0, 0, 9, 0, 0, 0, 0, 0, 5, 0, 0, 0, 13, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 4, 0, 4, 0, 29, 0, 4, 0, 0, 0, 2, 0, 0, 0, 4, 0, 3, 0, 0, 0, 2, 0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 16, 0, 5, 0, 8, 0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0, 5, 0, 9, 0, 3, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 5, 0, 2, 0, 7, 0, 4, 0, 3, 0, 3, 0, 0, 0, 8, 0, 0, 0, 19, 0, 0, 0, 3, 0, 0, 0, 5, 0, 0, 0, 2, 0, 9, 0, 0, 0, 2, 0, 0, 0]

def jj (m : ℕ) : ℕ := JJ.getD (m - 466) 0

lemma table : ∀ i : Fin 465, (466 + i.val) % 2 = 1 →
    (decide (466 + i.val + 4 < 4000000) && pr (466 + i.val)) = true ∨
    pr (466 + i.val + 4) = true ∨
    (2 ≤ jj (466 + i.val) ∧ 2 * jj (466 + i.val) + 2 < 466 + i.val ∧
      isP (466 + i.val + 2 * (4 ^ jj (466 + i.val) - (jj (466 + i.val) + 1))) = true) := by
  decide +kernel

end OMA.P_oeis_a231557_R1_H2_R1_H1_R1_H2_R1_H1

open OMA.P_oeis_a231557_R1_H2_R1_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a231557_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi hodd hnp hnp4
  have h := table ⟨m - 466, by omega⟩
  simp only at h
  rw [show 466 + (m - 466) = m by omega] at h
  rcases h hodd with h | h | ⟨h1, h2, h3⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact absurd (pr_prime m (by omega) h.2) hnp
  · exact absurd (pr_prime (m + 4) (by omega) h) hnp4
  · exact ⟨jj m, h1, h2, isP_prime _ h3⟩
