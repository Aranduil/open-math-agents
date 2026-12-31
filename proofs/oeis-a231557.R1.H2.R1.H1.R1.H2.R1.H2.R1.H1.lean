import OMAReductions.R_oeis_a231557_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
For the even inputs n = m - 1 in this interval the sharp uniform bound on
the odd exponent k = 2j + 1 is 99. The lower bound comes from n = 1268.
The witness table is indexed by (n - 930) / 2; j = 0 and 1 account for
the two prime cases excluded by the hypothesis.
-/

namespace OMA.P_oeis_a231557_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

-- Trial division and the Pratt certificate checker adapted from the preceding interval.
-- Credit: @s618392
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8892b855eeffcf0cb13049e9fe08a43edf3e7305/proofs/oeis-a231557.R1.H2.R1.H1.R1.H2.R1.H1.lean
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

def cert : List (ℕ × ℕ × List ℕ) := [
  (4194761, 3, [2, 5, 104869]),
  (8389523, 2, [2, 4194761]),
  (7049149, 2, [2, 3, 587429]),
  (11518261, 6, [2, 3, 5, 13, 14767]),
  (37778931862957161710503, 3, [2, 3, 41, 1891433, 7049149, 11518261]),
  (33555527, 5, [2, 521, 32203]),
  (4194863, 5, [2, 7, 97, 3089]),
  (8389727, 5, [2, 4194863]),
  (671662067, 2, [2, 293, 881, 1301]),
  (8872697, 3, [2, 7, 19, 31, 269]),
  (692070367, 3, [2, 3, 13, 8872697]),
  (12495759341875429009499, 2, [2, 13441, 671662067, 692070367]),
  (174940630786256006132987, 2, [2, 7, 12495759341875429009499]),
  (633825300114114700748351603857, 10, [2, 3, 7, 41, 263, 174940630786256006132987]),
  (33555799, 6, [2, 3, 197, 9463]),
  (146830973767, 7, [2, 3, 112583, 217367]),
  (562949953422679, 3, [2, 3, 71, 146830973767]),
  (137438954963, 2, [2, 67, 6451, 158993]),
  (8390233, 5, [2, 3, 116531]),
  (562949953422937, 5, [2, 3, 23, 1307, 18097, 43117]),
  (35184372090499, 2, [2, 3, 199, 15263, 643553]),
  (8390323, 2, [2, 3, 41, 11369]),
  (33556231, 3, [2, 3, 5, 372847])]

lemma cert_ok : checkAll cert [] = true := by decide +kernel

def isP (v : ℕ) : Bool := (decide (v < 4000000) && pr v) || (cert.map Prod.fst).contains v

lemma isP_prime (v : ℕ) (h : isP v = true) : v.Prime := by
  simp only [isP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, List.mem_map] at h
  rcases h with ⟨h1, h2⟩ | ⟨e, he, rfl⟩
  · exact pr_prime v h1 h2
  · exact checkAll_prime cert [] (by simp) cert_ok e he

def shifted (m j : ℕ) := m + 2 * (4 ^ j - (j + 1))

def witness : List ℕ := [
  3, 1, 5, 0, 11, 0, 1, 2, 0, 1, 2, 0, 6, 2, 6, 7, 1, 2, 0, 4, 0, 1, 5, 0, 1, 4, 0, 4, 1, 3,
  0, 1, 2, 0, 7, 5, 3, 1, 2, 0, 37, 0, 1, 1, 0, 0, 2, 2, 1, 1, 0, 0, 1, 2, 0, 4, 2, 1, 1, 0,
  0, 5, 8, 1, 1, 0, 0, 1, 2, 0, 2, 3, 7, 2, 6, 3, 1, 5, 0, 1, 0, 0, 4, 0, 1, 5, 0, 1, 4, 0,
  3, 1, 6, 0, 1, 12, 0, 1, 2, 0, 5, 5, 4, 2, 3, 6, 11, 2, 1, 1, 0, 0, 2, 3, 1, 2, 0, 4, 1, 3,
  0, 5, 2, 1, 7, 0, 1, 5, 0, 1, 2, 0, 4, 1, 3, 0, 2, 2, 3, 1, 2, 0, 5, 0, 1, 4, 0, 1, 1, 0,
  0, 1, 5, 0, 4, 3, 6, 1, 3, 0, 2, 2, 1, 2, 0, 3, 2, 2, 7, 49, 2, 1, 1, 0, 0, 2, 0, 1, 1, 0,
  0, 1, 2, 0, 1, 0, 0, 7, 0, 3, 5, 3, 1, 1, 0, 0, 1, 5, 0, 4, 3, 3, 2, 5, 3, 2, 6, 4, 2, 8,
  3, 5, 2, 1, 4, 0, 1, 4, 0, 1, 4, 0, 4, 1, 3, 0, 2, 8, 4, 7, 3, 12, 1, 2, 0, 2, 2, 1, 2, 0,
  3, 2, 8, 24, 1, 2, 0, 1, 0, 0, 4, 0, 1, 8, 0, 6, 1, 2, 0, 1, 0, 0, 1, 2, 0, 2, 2, 6, 1, 8,
  0, 2, 5, 1, 1, 0, 0, 1, 0, 0, 4, 0, 1, 2, 0, 3, 5, 2, 1, 4, 0, 9, 4, 2, 1, 5, 0, 4, 1, 18,
  0, 2, 5, 3, 1, 2, 0, 1, 3, 0, 4, 0, 1, 2, 0, 4, 1, 6, 0, 8, 0, 3, 1, 3, 0, 2, 0, 4, 2, 3,
  6, 1, 2, 0, 7, 0, 1, 1, 0, 0, 2, 0, 1, 1, 0, 0, 1, 6, 0, 4, 2, 1, 4, 0, 3, 2, 2, 9, 8, 11,
  4, 1, 5, 0, 1, 5, 0, 1, 0, 0, 2, 2, 24, 4, 6, 3, 2, 8, 7, 1, 3, 0, 1, 0, 0, 4, 3, 1, 2, 0,
  3, 22, 2, 1, 1, 0, 0, 5, 2, 1, 5, 0, 4, 1, 11, 0, 1, 6, 0, 1, 2, 0, 1, 2, 0, 2, 2, 4, 4, 3,
  4, 1, 2, 0, 1, 3, 0, 1, 0, 0, 4, 3, 4, 1, 9, 0, 8, 2, 1, 4, 0, 3, 5, 5, 1, 2, 0, 12, 1, 3,
  0, 8, 2, 4, 4, 2, 1, 2, 0, 4, 2, 2, 4, 1, 3]

def upper (B : ℕ) : Prop :=
  ∀ m : ℕ, 930 < m → m ≤ 1860 → m % 2 = 1 →
    ∃ j : ℕ, j ≤ B ∧ (shifted m j).Prime

def ds : List ℕ := [3, 19, 5, 3, 7, 5, 3, 13, 113, 3, 607, 859, 3, 4363, 19, 3, 11, 11, 3, 29, 6553, 3, 5, 7, 3, 5, 59, 3, 83, 41, 3, 43, 5, 3, 397, 5, 3, 11596381, 15000509, 3, 41, 197, 3, 11, 7, 3, 7, 21377, 3]

theorem sharp : IsLeast {B | upper B} 49 := by
  constructor
  · intro m lo hi parity
    have table : ∀ i : Fin 465, let j := witness.getD i.val 0
        j ≤ 49 ∧ isP (shifted (931 + 2 * i.val) j) = true := by decide +kernel
    let i : Fin 465 := ⟨(m - 931) / 2, by omega⟩
    let j := witness.getD i.val 0
    have h : j ≤ 49 ∧ isP (shifted (931 + 2 * i.val) j) = true := table i
    have he : 931 + 2 * i.val = m := by dsimp [i]; omega
    rw [he] at h
    exact ⟨_, h.1, isP_prime _ h.2⟩
  · intro B hB
    change upper B at hB
    obtain ⟨j, hj, hp⟩ := hB 1269 (by decide) (by decide) (by decide)
    by_contra! h
    have checks : ∀ i : Fin 49, let d := ds.getD i.val 0
        1 < d ∧ d < shifted 1269 i.val ∧ d ∣ shifted 1269 i.val := by decide +kernel
    obtain ⟨hd, hs, hv⟩ := checks ⟨j, by omega⟩
    exact hs.ne ((hp.eq_one_or_self_of_dvd _ hv).resolve_left hd.ne')

end OMA.P_oeis_a231557_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

open OMA.P_oeis_a231557_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a231557_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi odd hm hm4
  have bound : upper 49 := sharp.1
  obtain ⟨j, hj, hp⟩ := bound m lo hi odd
  have low : 2 ≤ j := by
    by_contra! h
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact hm hp
    · exact hm4 hp
  exact ⟨j, low, by omega, hp⟩
