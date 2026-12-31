import OMAStatements.S_oeis_a236480

-- Credit: @dchaplinsky

/-!
Seven affine prime patterns for Zhi-Wei Sun's A236480.
The local test is for q, r, p only. No local or independence claim is
made for the further prime values at the two iterated ranks.
Take k = A*q and n-k = B*r. The odd primes q and r make the
totients linear. H2 is a uniform conjecture on seven fixed shapes
under an ordinary admissibility test. It contains no variable totients.
The theorem supplies the local solutions, including at 2, 3 and 7.
-/
namespace OMA.R_oeis_a236480_R2
open OMA.S_oeis_a236480

/-- Finite part. A separate numerical check is not used as a Lean proof. -/
def H1 : Prop := ∀ n : ℕ, 640 ≤ n → n ≤ 100000000 → ∃ k, Counted n k

/-- Affine prime triples with two indexed twin conditions. -/
def H2 : Prop :=
  ∀ n A B : ℕ, 100000000 < n →
    ((A = 1 ∧ (B = 4 ∨ B = 16)) ∨
     (A = 2 ∧ (B = 2 ∨ B = 4 ∨ B = 8)) ∨
     (A = 4 ∧ (B = 4 ∨ B = 8))) →
    (∀ l : ℕ, l.Prime → ∃ q r p : ℕ, n = A*q + B*r ∧
      2*p + 4*((A+1)/2) + B/2 = 4*((A+1)/2)*q + (B/2)*r + 2 ∧
      ¬ l ∣ q ∧ ¬ l ∣ r ∧ ¬ l ∣ p) →
    ∃ q r p : ℕ, n = A*q + B*r ∧
      2*p + 4*((A+1)/2) + B/2 = 4*((A+1)/2)*q + (B/2)*r + 2 ∧
      q.Prime ∧ 2 < q ∧ r.Prime ∧ 2 < r ∧
      p.Prime ∧ (prime p + 2).Prime ∧ (prime (prime p) + 2).Prime

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca212424f98dedda7f19b0b4937fa8f9a608f3ca/proofs/oeis-a063719.lean#L108-L112 (via LTS Wiki)
theorem tot2 (a q : ℕ) (ha : 1 ≤ a) (hq : q.Prime) (hq2 : q ≠ 2) :
    Nat.totient (2 ^ a * q) = 2 ^ (a - 1) * (q - 1) := by
  rw [Nat.totient_mul (Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hq).2 hq2.symm)),
    Nat.totient_prime_pow Nat.prime_two ha, Nat.totient_prime hq]
  simp

lemma avoid_three (P Q R : ℕ → Prop)
    (hp : ∀ i j, 3 ≤ i → i < j → j ≤ 6 → P i → P j → False)
    (hq : ∀ i j, 3 ≤ i → i < j → j ≤ 6 → Q i → Q j → False)
    (hr : ∀ i j, 3 ≤ i → i < j → j ≤ 6 → R i → R j → False) :
    ∃ i, 3 ≤ i ∧ i ≤ 6 ∧ ¬ P i ∧ ¬ Q i ∧ ¬ R i := by
  by_contra! h
  have bad (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ 6) : P i ∨ Q i ∨ R i := by
    by_cases p : P i
    · exact .inl p
    by_cases q : Q i
    · exact .inr (.inl q)
    exact .inr (.inr (h i lo hi p q))
  have b3 := bad 3 (by decide) (by decide)
  have b4 := bad 4 (by decide) (by decide)
  have b5 := bad 5 (by decide) (by decide)
  have b6 := bad 6 (by decide) (by decide)
  clear h bad
  grind

lemma unique_slope (l a : ℕ) (hl : l.Prime) (hg : 5 ≤ l) (ha : ¬ l ∣ a)
    (i j : ℕ) (h : 3 ≤ i) (hij : i < j) (hj : j ≤ 6)
    (hd : l ∣ a*(j-i)) : False := by
  exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < j-i) (by omega : j-i < l))
    ((hl.dvd_mul.mp hd).resolve_left ha)

lemma avoid_large (N a b c M d : ℕ)
    (hN : 6*a ≤ N) (hM : 6*d ≤ M)
    (l : ℕ) (hl : l.Prime) (hg : 5 ≤ l)
    (ha : ¬ l ∣ a) (hb : ¬ l ∣ b)
    (hd : l ∣ d → ¬ l ∣ M) :
    ∃ t, 3 ≤ t ∧ t ≤ 6 ∧ ¬ l ∣ N-a*t ∧ ¬ l ∣ b*t+c ∧ ¬ l ∣ M-d*t := by
  apply avoid_three (fun t => l ∣ N-a*t) (fun t => l ∣ b*t+c) (fun t => l ∣ M-d*t)
  · intro i j hi hij hj u v
    apply unique_slope l a hl hg ha i j hi hij hj
    have e : a*j ≤ N := (Nat.mul_le_mul_left a hj).trans (by omega)
    rw [Nat.mul_sub, show a*j - a*i = (N-a*i) - (N-a*j) by omega]
    exact Nat.dvd_sub u v
  · intro i j hi hij hj u v
    apply unique_slope l b hl hg hb i j hi hij hj
    rw [Nat.mul_sub, show b*j - b*i = (b*j+c) - (b*i+c) by omega]
    exact Nat.dvd_sub v u
  · intro i j hi hij hj u v
    have e : d*j ≤ M := (Nat.mul_le_mul_left d hj).trans (by omega)
    by_cases eq : l ∣ d
    · exact hd eq (by simpa [Nat.sub_add_cancel e] using Nat.dvd_add v (dvd_mul_of_dvd_left eq j))
    apply unique_slope l d hl hg eq i j hi hij hj
    rw [Nat.mul_sub, show d*j - d*i = (M-d*i) - (M-d*j) by omega]
    exact Nat.dvd_sub u v

lemma small_slope (l : ℕ) (hl : l.Prime) (hg : 5 ≤ l) : ¬ l ∣ 16 ∧ ¬ l ∣ 4 ∧
    (l ∣ 84 → l = 7) := by
  have two : ¬ l ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have three : ¬ l ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have four : ¬ l ∣ 4 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  refine ⟨?_,four,?_⟩
  · rw [show 16 = 4*4 by decide, hl.dvd_mul]
    exact not_or.mpr ⟨four,four⟩
  · rw [show 84 = 4*(3*7) by decide, hl.dvd_mul, hl.dvd_mul]
    intro h
    exact (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 7)).mp
      ((h.resolve_left four).resolve_left three)

lemma affine_test (n A B N a b c M d : ℕ)
    (bounds : 6*a ≤ N ∧ 6*d ≤ M)
    (slopes : a ∣ 16 ∧ b ∣ 4 ∧ d ∣ 84)
    (seven : 7 ∣ d → ¬ 7 ∣ M)
    (forms : ∀ t : ℕ, 3 ≤ t → t ≤ 6 →
      n = A*(N-a*t) + B*(b*t+c) ∧
      2*(M-d*t) + 4*((A+1)/2) + B/2 = 4*((A+1)/2)*(N-a*t) + (B/2)*(b*t+c) + 2)
    (two : ¬ 2 ∣ N-a*3 ∧ ¬ 2 ∣ b*3+c ∧ ¬ 2 ∣ M-d*3)
    (three : (¬ 3 ∣ N-a*3 ∧ ¬ 3 ∣ b*3+c ∧ ¬ 3 ∣ M-d*3) ∨
      (¬ 3 ∣ N-a*4 ∧ ¬ 3 ∣ b*4+c ∧ ¬ 3 ∣ M-d*4) ∨
      (¬ 3 ∣ N-a*5 ∧ ¬ 3 ∣ b*5+c ∧ ¬ 3 ∣ M-d*5)) :
    ∀ l : ℕ, l.Prime → ∃ q r p : ℕ, n = A*q + B*r ∧
      2*p + 4*((A+1)/2) + B/2 = 4*((A+1)/2)*q + (B/2)*r + 2 ∧
      ¬ l ∣ q ∧ ¬ l ∣ r ∧ ¬ l ∣ p := by
  intro l hl
  have aux : ∃ t, 3 ≤ t ∧ t ≤ 6 ∧ ¬ l ∣ N-a*t ∧ ¬ l ∣ b*t+c ∧ ¬ l ∣ M-d*t := by
    by_cases h2 : l = 2
    · subst l; exact ⟨3,le_rfl,by decide,two⟩
    by_cases h3 : l = 3
    · subst l
      rcases three with h|h|h
      · exact ⟨3,le_rfl,by decide,h⟩
      · exact ⟨4,by decide,by decide,h⟩
      · exact ⟨5,by decide,by decide,h⟩
    have hg : 5 ≤ l := by
      have := hl.two_le
      have : l ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hl)
      omega
    obtain ⟨ha,hb,hd⟩ := small_slope l hl hg
    apply avoid_large N a b c M d bounds.1 bounds.2 l hl hg
      (fun e => ha (dvd_trans e slopes.1)) (fun e => hb (dvd_trans e slopes.2.1))
    intro e
    have : l = 7 := hd (dvd_trans e slopes.2.2)
    subst l
    exact seven e
  obtain ⟨t,ht,ht',h⟩ := aux
  exact ⟨N-a*t,b*t+c,M-d*t,(forms t ht ht').1,(forms t ht ht').2,h⟩

/-- A fixed list covers every row. The cases remove the possible local
    obstructions at 2, 3 and 7 before asking for the prime values. -/
theorem admissible (n : ℕ) (hn : 640 ≤ n) :
    ∃ A B : ℕ,
    ((A = 1 ∧ (B = 4 ∨ B = 16)) ∨
     (A = 2 ∧ (B = 2 ∨ B = 4 ∨ B = 8)) ∨
     (A = 4 ∧ (B = 4 ∨ B = 8))) ∧
    ∀ l : ℕ, l.Prime → ∃ q r p : ℕ, n = A*q + B*r ∧
      2*p + 4*((A+1)/2) + B/2 = 4*((A+1)/2)*q + (B/2)*r + 2 ∧
      ¬ l ∣ q ∧ ¬ l ∣ r ∧ ¬ l ∣ p := by
  by_cases odd : n % 2 = 1
  · by_cases s : 7 ∣ 2*n-2
    · refine ⟨1,16,by decide,affine_test n 1 16 n 16 1 0 (2*n-5) 28
        (by omega) (by decide) (by omega) ?_ ?_ ?_⟩
      · intro t h h'; omega
      · omega
      · omega
    · refine ⟨1,4,by decide,affine_test n 1 4 n 4 1 0 (2*n-2) 7
        (by omega) (by decide) (by omega) ?_ ?_ ?_⟩
      · intro t h h'; omega
      · omega
      · omega
  by_cases half : n % 4 = 2
  · by_cases h3 : 3 ∣ n
    · refine ⟨2,4,by decide,affine_test n 2 4 (n/2) 2 1 0 (n-2) 3
        (by omega) (by decide) (by omega) ?_ ?_ ?_⟩
      · intro t h h'; omega
      · omega
      · omega
    · refine ⟨2,8,by decide,affine_test n 2 8 (n/2) 4 1 0 (n-3) 6
        (by omega) (by decide) (by omega) ?_ ?_ ?_⟩
      · intro t h h'; omega
      · omega
      · omega
  by_cases h3 : 3 ∣ n
  · by_cases fourth : n % 8 = 4
    · refine ⟨4,8,by decide,affine_test n 4 8 (n/4) 2 1 0 (n-5) 6
        (by omega) (by decide) (by omega) ?_ ?_ ?_⟩
      · intro t h h'; omega
      · omega
      · omega
    · refine ⟨4,4,by decide,affine_test n 4 4 (n/4) 1 1 0 (n-4) 3
        (by omega) (by decide) (by omega) ?_ ?_ ?_⟩
      · intro t h h'; omega
      · omega
      · omega
  · refine ⟨2,2,by decide,affine_test n 2 2 (n/2-1) 4 4 1 (n-3) 6
      (by omega) (by decide) (by omega) ?_ ?_ ?_⟩
    · intro t h h'; omega
    · omega
    · omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236480.main := by
  intro small triples n hn
  by_cases hs : n ≤ 100000000
  · exact small n hn hs
  obtain ⟨A,B,shapes,local_ok⟩ := admissible n hn
  obtain ⟨q,r,p,e,eq,hq,oq,hr,or',hp,hp',hp''⟩ :=
    triples n A B (by omega) shapes local_ok
  have ha : 0 < A ∧ 0 < B := by omega
  have qa : 0 < A*q := Nat.mul_pos ha.1 hq.pos
  have rb : 3 ≤ B*r :=
    (show 3 ≤ r by omega).trans (Nat.le_mul_of_pos_left r ha.2)
  have f : n-A*q = B*r := by omega
  have tq := Nat.totient_prime hq
  have tq2 := tot2 1 q le_rfl hq (by omega)
  have tq4 := tot2 2 q (by decide) hq (by omega)
  have tr2 := tot2 1 r le_rfl hr (by omega)
  have tr4 := tot2 2 r (by decide) hr (by omega)
  have tr8 := tot2 3 r (by decide) hr (by omega)
  have tr16 := tot2 4 r (by decide) hr (by omega)
  norm_num at tq2 tq4 tr2 tr4 tr8 tr16
  have value : 2 * Nat.totient (A*q) + Nat.totient (n-A*q)/2 + 1 = p := by
    rw [f]
    rcases shapes with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;>
      norm_num at eq ⊢ <;> omega
  refine ⟨A*q,qa,by omega,?_⟩
  rw [value]
  exact ⟨hp,hp',hp''⟩

end OMA.R_oeis_a236480_R2

