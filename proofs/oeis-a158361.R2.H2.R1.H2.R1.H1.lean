import OMAReductions.R_oeis_a158361_R2_H2_R1_H2_R1

-- Credit: @vavo

-- Certificate checker and sieve argument adapted from @para1lel, PR #370081.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/370081
-- New witnesses and certificates for X = 600.
namespace A158361Interval600

private def powMod (a n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | f + 1, e =>
    if e = 0 then 1 % n
    else if e % 2 = 0 then
      let r := powMod a n f (e / 2)
      r * r % n
    else
      let r := powMod a n f (e / 2)
      r * r * a % n

private theorem powMod_eq (a n : ℕ) : ∀ f e, e < 2 ^ f → powMod a n f e = a ^ e % n := by
  intro f
  induction f with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst this
    simp [powMod]
  | succ f ih =>
    intro e he
    by_cases h0 : e = 0
    · subst h0; simp [powMod]
    rw [powMod, if_neg h0]
    have hlt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    have hs : a ^ e = a ^ (e / 2) * a ^ (e / 2) * a ^ (e % 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    split_ifs with h2
    · dsimp only
      rw [ih (e / 2) hlt, hs, h2, pow_zero, mul_one]
      exact (Nat.mul_mod _ _ _).symm
    · dsimp only
      rw [ih (e / 2) hlt, hs, show e % 2 = 1 by omega, pow_one,
        Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2)), Nat.mul_mod (a ^ (e / 2)),
        Nat.mul_mod (a ^ (e / 2) % n * (a ^ (e / 2) % n))]

private theorem cast_pow_mod (a e N : ℕ) :
    (a : ZMod N) ^ e = ((a ^ e % N : ℕ) : ZMod N) := by
  rw [ZMod.natCast_mod, Nat.cast_pow]

private def tp (v : ℕ) : Bool :=
  decide (2 ≤ v) && (List.range 1000).all fun d =>
    decide (d < 2) || decide (v ≤ d) || v % d != 0

private theorem tp_sound {v : ℕ} (hv : v < 1000000) (h : tp v = true) : v.Prime := by
  simp only [tp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < v) hn
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  have hlt : v.minFac < 1000 := by
    by_contra hc
    have := Nat.pow_le_pow_left (show 1000 ≤ v.minFac by omega) 2
    omega
  have hlv := (Nat.not_prime_iff_minFac_lt h2).mp hn
  rcases h _ hlt with (h | h) | h
  · exact absurd hp.two_le (by omega)
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd v))

private def known (l : List ℕ) (f : ℕ) : Bool :=
  l.contains f || (decide (f < 1000000) && tp f)

private def okE (l : List ℕ) (q a : ℕ) (fs : List ℕ) : Bool :=
  decide (2 ≤ q ∧ q < 2 ^ 40) && fs.all (known l) && decide (fs.prod = q - 1) &&
    (powMod a q 40 (q - 1) == 1) && fs.all fun f => powMod a q 40 ((q - 1) / f) != 1

private def okPratt : List ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | l, (q, a, fs) :: cs => okE l q a fs && okPratt (q :: l) cs

private theorem known_sound {l : List ℕ} (hl : ∀ x ∈ l, x.Prime) {f : ℕ}
    (h : known l f = true) : f.Prime := by
  simp only [known, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at h
  rcases h with h | ⟨h1, h2⟩
  · exact hl f h
  · exact tp_sound h1 h2

private theorem mem_of_dvd_prod {r : ℕ} (hr : r.Prime) : ∀ fs : List ℕ,
    (∀ f ∈ fs, f.Prime) → r ∣ fs.prod → r ∈ fs := by
  intro fs
  induction fs with
  | nil => intro _ h; simp at h; exact absurd h hr.one_lt.ne'
  | cons f fs ih =>
    intro hf h
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hr (hf f (by simp))).mp h]; simp
    · exact List.mem_cons_of_mem _ (ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) h)

private theorem okE_sound {l : List ℕ} (hl : ∀ x ∈ l, x.Prime) {q a : ℕ} {fs : List ℕ}
    (h : okE l q a fs = true) : q.Prime := by
  simp only [okE, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hq2, hq⟩, hk⟩, hprod⟩, hpow⟩, hne⟩ := h
  have hfs : ∀ f ∈ fs, f.Prime := fun f hf => known_sound hl (hk f hf)
  apply lucas_primality q (a : ZMod q)
  · rw [powMod_eq a q 40 (q - 1) (by omega)] at hpow
    rw [cast_pow_mod, hpow, Nat.cast_one]
  · intro r hr hrd
    have hrm := mem_of_dvd_prod hr fs hfs (hprod ▸ hrd)
    have hne' := hne r hrm
    rw [powMod_eq _ _ 40 ((q - 1) / r) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at hne'
    rw [cast_pow_mod]
    intro hc
    have : ((a ^ ((q - 1) / r) % q : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      rw [hc, Nat.cast_one]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < q)] at this
    exact hne' this

private theorem okPratt_sound : ∀ (cs : List (ℕ × ℕ × List ℕ)) (l : List ℕ),
    (∀ x ∈ l, x.Prime) → okPratt l cs = true → ∀ c ∈ cs, c.1.Prime := by
  intro cs
  induction cs with
  | nil => intro _ _ _ _ hc; simp at hc
  | cons c cs ih =>
    intro l hl h x hx
    obtain ⟨q, a, fs⟩ := c
    rw [okPratt, Bool.and_eq_true] at h
    have hq := okE_sound hl h.1
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hq
    · exact ih (q :: l) (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'; exact hq; exact hl y hy') h.2 x hmem

private def prattCerts : List (ℕ × ℕ × List ℕ) :=
  [ (144924114737, 3, [2, 2, 2, 2, 293, 4159, 7433]),
    (2293942999, 3, [2, 3, 19, 3361, 5987]),
    (146812351937, 3, [2, 2, 2, 2, 2, 2, 2293942999]),
    (3592553, 3, [2, 2, 2, 37, 53, 229]),
    (50295743, 5, [2, 7, 3592553]),
    (158532181937, 3, [2, 2, 2, 2, 197, 50295743]),
    (129687473, 3, [2, 2, 2, 2, 191, 42437]),
    (190899960257, 3, [2, 2, 2, 2, 2, 2, 23, 129687473]),
    (217611987137, 3, [2, 2, 2, 2, 2, 2, 46861, 72559]),
    (103901393, 3, [2, 2, 2, 2, 7, 83, 11177]),
    (252688187777, 3, [2, 2, 2, 2, 2, 2, 2, 19, 103901393]),
    (1723583, 5, [2, 7, 123113]),
    (9021233423, 5, [2, 2617, 1723583]),
    (288679469537, 3, [2, 2, 2, 2, 2, 9021233423]),
    (432596913857, 3, [2, 2, 2, 2, 2, 2, 19, 23, 1051, 14717]),
    (7098926089, 7, [2, 2, 2, 3, 2633, 112339]),
    (454331269697, 3, [2, 2, 2, 2, 2, 2, 7098926089]) ]

private theorem prattCerts_ok : okPratt [] prattCerts = true := by
  decide +kernel

private theorem pratt_prime {q : ℕ} (hq : (prattCerts.any fun c => c.1 == q) = true) :
    q.Prime := by
  rw [List.any_eq_true] at hq
  obtain ⟨c, hc, heq⟩ := hq
  simp only [beq_iff_eq] at heq
  rw [← heq]
  exact okPratt_sound prattCerts [] (fun _ h => by simp at h) prattCerts_ok c hc

private def witList : List ℕ := [617, 619, 631, 661, 683, 709, 733, 811, 821]

private def witFinset : Finset ℕ := witList.toFinset

private theorem wit_check :
    witList.all (fun p =>
      decide (600 < p ∧ p ≤ 1200 ∧ p % 2 = 1) && tp p &&
      (prattCerts.any fun c => c.1 == p ^ 4 + 16)) = true := by
  decide +kernel

private theorem wit_subset :
    witFinset ⊆ (Finset.Ioc 600 1200).filter (fun p =>
      p.Prime ∧ p % 2 = 1 ∧
      ∀ a ∈ (p ^ 4 + 16).divisors, 1 < a → a ≤ p ^ 2 →
        (p ^ 2 - a) ^ 2 + 16 ≤ 16 * 1 * a) := by
  intro p hp
  have hp_mem : p ∈ witList := List.mem_toFinset.mp hp
  have hchk := List.all_eq_true.mp wit_check p hp_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hlo, hhi, hodd⟩, htp⟩, hq⟩ := hchk
  have hprime_p : p.Prime := tp_sound (by omega) htp
  have hprime_q : (p ^ 4 + 16).Prime := pratt_prime hq
  rw [Finset.mem_filter, Finset.mem_Ioc]
  refine ⟨⟨hlo, hhi⟩, hprime_p, hodd, fun a ha ha1 ha2 => ?_⟩
  have hdvd : a ∣ p ^ 4 + 16 := Nat.dvd_of_mem_divisors ha
  rcases hprime_q.eq_one_or_self_of_dvd a hdvd with h1 | hself
  · omega
  · have hlt : p ^ 2 < p ^ 4 + 16 := by nlinarith
    omega

theorem solution_aux : OMA.R_oeis_a158361_R2_H2_R1_H2_R1.H1 := by
  intro N _ hN
  refine ⟨600, 1, hN, le_rfl, by norm_num, ?_⟩
  have hsqrt : (2 * 1 + 1).sqrt = 1 := by
    have h1 : 1 ≤ (2 * 1 + 1).sqrt := Nat.le_sqrt.mpr (by norm_num)
    have h2 : (2 * 1 + 1).sqrt < 2 := Nat.sqrt_lt'.mpr (by norm_num)
    omega
  have hlhs : 4 * (((1 : ℕ) : ℝ) * (∑ j ∈ Finset.Icc (1 : ℕ) (2 * 1 + 1).sqrt, (1 : ℝ) / (j : ℝ)) ^ 2 +
      (((2 * 1 + 1).sqrt : ℕ) : ℝ) ^ 2) = 8 := by
    rw [hsqrt]
    norm_num
  rw [hlhs]
  have hcard : 9 ≤ ((Finset.Ioc 600 (2 * 600)).filter fun p =>
      p.Prime ∧ p % 2 = 1 ∧
      ∀ a ∈ (p ^ 4 + 16).divisors, 1 < a → a ≤ p ^ 2 →
        (p ^ 2 - a) ^ 2 + 16 ≤ 16 * 1 * a).card := by
    have h9 : witFinset.card = 9 := by decide
    rw [← h9]
    exact Finset.card_le_card wit_subset
  exact_mod_cast (show (8 : ℕ) < _ by omega)

end A158361Interval600

theorem OMA.solution : OMA.R_oeis_a158361_R2_H2_R1_H2_R1.H1 :=
  A158361Interval600.solution_aux
