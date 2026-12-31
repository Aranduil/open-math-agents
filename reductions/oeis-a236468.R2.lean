import OMAStatements.S_oeis_a236468

-- Credit: @dchaplinsky

/-!
Sun's A236468. Eleven fixed choices of multipliers in the split
n = A*q + B*r suffice for the local conditions on q,r,p,p+2.
Taking A=B=12 or 36 handles multiples of 24. The extra condition
at the p-th prime is an explicit hypothesis, not a local test.
Adapted from my A236480 affine argument in PR #405648.
-/
namespace OMA.R_oeis_a236468_R2
open OMA.S_oeis_a236468

/-- External finite checks are not assumed as Lean proofs. -/
def H1 : Prop := ∀ n : ℕ, 250 ≤ n → n ≤ 100000000 → ∃ k m, Counted n k m

/-- A local-to-global conjecture for a fixed family of linear prime
    quadruples with an additional indexed-prime condition. -/
def H2 : Prop :=
  ∀ n A B : ℕ, 100000000 < n →
    ((A = 1 ∧ (B = 4 ∨ B = 6 ∨ B = 8 ∨ B = 12)) ∨
     (A = 2 ∧ (B = 4 ∨ B = 8)) ∨ (A = 4 ∧ (B = 4 ∨ B = 8 ∨ B = 16)) ∨
     (A = 12 ∧ B = 12) ∨ (A = 36 ∧ B = 36)) →
    (∀ l : ℕ, l.Prime → ∃ q r p : ℕ, n = A*q + B*r ∧
      2*p + 2*A.totient + B.totient + 2 = 2*A.totient*q + B.totient*r ∧
      ¬ l ∣ q ∧ ¬ l ∣ r ∧ ¬ l ∣ p ∧ ¬ l ∣ p+2) →
    ∃ q r p : ℕ, n = A*q + B*r ∧
      2*p + 2*A.totient + B.totient + 2 = 2*A.totient*q + B.totient*r ∧
      q.Prime ∧ 3 < q ∧ r.Prime ∧ 3 < r ∧
      p.Prime ∧ (p+2).Prime ∧ (prime p-2).Prime

lemma scaled (A q : ℕ) (hA : A ∣ 144) (hq : q.Prime) (ho : 3 < q) :
    Nat.totient (A*q) = A.totient * (q-1) := by
  have two : ¬ q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have three : ¬ q ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h : ¬ q ∣ A := by
    intro hn
    have tmp := dvd_trans hn hA
    rw [show 144 = 2^4 * 3^2 by decide, hq.dvd_mul] at tmp
    rcases tmp with h|h
    · exact two (hq.dvd_of_dvd_pow h)
    · exact three (hq.dvd_of_dvd_pow h)
  rw [Nat.totient_mul (hq.coprime_iff_not_dvd.mpr h).symm, Nat.totient_prime hq]

lemma avoid_four (P Q R S : ℕ → Prop)
    (hp : ∀ i j, 1 ≤ i → i < j → j ≤ 5 → P i → P j → False)
    (hq : ∀ i j, 1 ≤ i → i < j → j ≤ 5 → Q i → Q j → False)
    (hr : ∀ i j, 1 ≤ i → i < j → j ≤ 5 → R i → R j → False)
    (hs : ∀ i j, 1 ≤ i → i < j → j ≤ 5 → S i → S j → False) :
    ∃ i, 1 ≤ i ∧ i ≤ 5 ∧ ¬ P i ∧ ¬ Q i ∧ ¬ R i ∧ ¬ S i := by
  by_contra! h
  have bad (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 5) : P i ∨ Q i ∨ R i ∨ S i := by
    by_cases p : P i
    · exact .inl p
    by_cases q : Q i
    · exact .inr (.inl q)
    by_cases r : R i
    · exact .inr (.inr (.inl r))
    exact .inr (.inr (.inr (h i lo hi p q r)))
  have b1 := bad 1 (by decide) (by decide)
  have b2 := bad 2 (by decide) (by decide)
  have b3 := bad 3 (by decide) (by decide)
  have b4 := bad 4 (by decide) (by decide)
  have b5 := bad 5 (by decide) (by decide)
  clear h bad
  grind

lemma unique_slope (l a : ℕ) (hl : l.Prime) (hg : 5 ≤ l) (ha : ¬ l ∣ a)
    (i j : ℕ) (h : 1 ≤ i) (hij : i < j) (hj : j ≤ 5)
    (hd : l ∣ a*(j-i)) : False := by
  exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < j-i) (by omega : j-i < l))
    ((hl.dvd_mul.mp hd).resolve_left ha)

lemma neg_slope (l a N : ℕ) (hl : l.Prime) (hg : 5 ≤ l) (hN : 5*a ≤ N)
    (ha : l ∣ a → ¬ l ∣ N) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ 5) (u : l ∣ N-a*i) (v : l ∣ N-a*j) : False := by
  have e : a*j ≤ N := (Nat.mul_le_mul_left a hj).trans (by omega)
  by_cases eq : l ∣ a
  · exact ha eq (by simpa [Nat.sub_add_cancel e] using Nat.dvd_add v (dvd_mul_of_dvd_left eq j))
  apply unique_slope l a hl hg eq i j hi hij hj
  rw [Nat.mul_sub, show a*j - a*i = (N-a*i) - (N-a*j) by omega]
  exact Nat.dvd_sub u v

lemma small_slope (l : ℕ) (hl : l.Prime) (hg : 5 ≤ l) : ¬ l ∣ 24 ∧
    (l ∣ 60 → l = 5) := by
  have two : ¬ l ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have three : ¬ l ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have four : ¬ l ∣ 4 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  constructor
  · rw [show 24 = 4*(2*3) by decide, hl.dvd_mul, hl.dvd_mul]
    exact not_or.mpr ⟨four,not_or.mpr ⟨two,three⟩⟩
  · rw [show 60 = 4*(3*5) by decide, hl.dvd_mul, hl.dvd_mul]
    intro h
    exact (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 5)).mp
      ((h.resolve_left four).resolve_left three)

lemma affine_test (n A B u v N a M d : ℕ)
    (phi : A.totient = u ∧ B.totient = v)
    (bounds : 5*a ≤ N ∧ 5*d ≤ M)
    (slopes : a ∣ 24 ∧ d ∣ 60)
    (five : 5 ∣ d → ¬ 5 ∣ M ∧ ¬ 5 ∣ M+2)
    (forms : ∀ t : ℕ, 1 ≤ t → t ≤ 5 →
      n = A*(N-a*t) + B*t ∧
      2*(M-d*t) + 2*u + v + 2 = 2*u*(N-a*t) + v*t)
    (two : ¬ 2 ∣ N-a*1 ∧ ¬ 2 ∣ M-d*1)
    (three : (¬ 3 ∣ N-a*1 ∧ ¬ 3 ∣ M-d*1 ∧ ¬ 3 ∣ M-d*1+2) ∨
      (¬ 3 ∣ N-a*2 ∧ ¬ 3 ∣ M-d*2 ∧ ¬ 3 ∣ M-d*2+2)) :
    ∀ l : ℕ, l.Prime → ∃ q r p : ℕ, n = A*q + B*r ∧
      2*p + 2*A.totient + B.totient + 2 = 2*A.totient*q + B.totient*r ∧
      ¬ l ∣ q ∧ ¬ l ∣ r ∧ ¬ l ∣ p ∧ ¬ l ∣ p+2 := by
  intro l hl
  have aux : ∃ t, 1 ≤ t ∧ t ≤ 5 ∧ ¬ l ∣ N-a*t ∧ ¬ l ∣ t ∧
      ¬ l ∣ M-d*t ∧ ¬ l ∣ M+2-d*t := by
    by_cases h2 : l = 2
    · subst l; exact ⟨1,le_rfl,by decide,by omega⟩
    by_cases h3 : l = 3
    · subst l
      rcases three with h|h
      · exact ⟨1,le_rfl,by decide,by omega⟩
      · exact ⟨2,by decide,by decide,by omega⟩
    have hg : 5 ≤ l := by
      have := hl.two_le
      have : l ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hl)
      omega
    obtain ⟨ha,hd⟩ := small_slope l hl hg
    apply avoid_four (fun i => l ∣ N-a*i) (fun i => l ∣ i)
      (fun i => l ∣ M-d*i) (fun i => l ∣ M+2-d*i)
    · exact neg_slope l a N hl hg bounds.1 (fun e => (ha (dvd_trans e slopes.1)).elim)
    · intro i j hi hij hj x _
      exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < i) (by omega : i < l) x
    · apply neg_slope l d M hl hg bounds.2
      intro e
      have : l = 5 := hd (dvd_trans e slopes.2)
      subst l
      exact (five e).1
    · apply neg_slope l d (M+2) hl hg (by omega)
      intro e
      have : l = 5 := hd (dvd_trans e slopes.2)
      subst l
      exact (five e).2
  obtain ⟨t,ht,ht',h⟩ := aux
  have e : d*t ≤ M := (Nat.mul_le_mul_left d ht').trans (by omega)
  rw [show M+2-d*t = M-d*t+2 by omega] at h
  rw [phi.1,phi.2]
  exact ⟨N-a*t,t,M-d*t,(forms t ht ht').1,(forms t ht ht').2,h⟩

/-- The extra +2 requires two simultaneous residue tests. Below, slope
    multiples of five are handled by switching between 6 and 12. -/
theorem admissible (n : ℕ) (hn : 250 ≤ n) :
    ∃ A B : ℕ, ((A = 1 ∧ (B = 4 ∨ B = 6 ∨ B = 8 ∨ B = 12)) ∨
     (A = 2 ∧ (B = 4 ∨ B = 8)) ∨ (A = 4 ∧ (B = 4 ∨ B = 8 ∨ B = 16)) ∨
     (A = 12 ∧ B = 12) ∨ (A = 36 ∧ B = 36)) ∧
    ∀ l : ℕ, l.Prime → ∃ q r p : ℕ, n = A*q + B*r ∧
      2*p + 2*A.totient + B.totient + 2 = 2*A.totient*q + B.totient*r ∧
      ¬ l ∣ q ∧ ¬ l ∣ r ∧ ¬ l ∣ p ∧ ¬ l ∣ p+2 := by
  by_cases odd : n % 2 = 1
  · by_cases s : n % 3 = 1
    · by_cases f : n % 5 = 1 ∨ n % 5 = 3
      · refine ⟨1,12,by decide,affine_test n 1 12 1 4 n 12 (n-4) 10
          (by decide) (by omega) (by decide) (by omega) ?_ ?_ ?_⟩
        · intro t h h'; omega
        · omega
        · omega
      · refine ⟨1,6,by decide,affine_test n 1 6 1 2 n 6 (n-3) 5
          (by decide) (by omega) (by decide) (by omega) ?_ ?_ ?_⟩
        · intro t h h'; omega
        · omega
        · omega
    · by_cases h3 : 3 ∣ n
      · refine ⟨1,8,by decide,affine_test n 1 8 1 4 n 8 (n-4) 6
          (by decide) (by omega) (by decide) (by omega) ?_ ?_ ?_⟩
        · intro t h h'; omega
        · omega
        · omega
      · refine ⟨1,4,by decide,affine_test n 1 4 1 2 n 4 (n-3) 3
          (by decide) (by omega) (by decide) (by omega) ?_ ?_ ?_⟩
        · intro t h h'; omega
        · omega
        · omega
  by_cases half : n % 4 = 2
  · by_cases h3 : 3 ∣ n
    · refine ⟨2,4,by decide,affine_test n 2 4 1 2 (n/2) 2 ((n/2)-3) 1
        (by decide) (by omega) (by decide) (by omega) ?_ ?_ ?_⟩
      · intro t h h'; omega
      · omega
      · omega
    · refine ⟨2,8,by decide,affine_test n 2 8 1 4 (n/2) 4 ((n/2)-4) 2
        (by decide) (by omega) (by decide) (by omega) ?_ ?_ ?_⟩
      · intro t h h'; omega
      · omega
      · omega
  by_cases fourth : n % 8 = 4
  · by_cases h3 : 3 ∣ n
    · refine ⟨4,8,by decide,affine_test n 4 8 2 4 (n/4) 2 (2*(n/4)-5) 2
        (by decide) (by omega) (by decide) (by omega) ?_ ?_ ?_⟩
      · intro t h h'; omega
      · omega
      · omega
    · refine ⟨4,16,by decide,affine_test n 4 16 2 8 (n/4) 4 (2*(n/4)-7) 4
        (by decide) (by omega) (by decide) (by omega) ?_ ?_ ?_⟩
      · intro t h h'; omega
      · omega
      · omega
  by_cases third : 3 ∣ n
  · by_cases ninth : 9 ∣ n
    · refine ⟨36,36,by decide,affine_test n 36 36 12 12 (n/36) 1 (12*(n/36)-19) 6
        (by decide) (by omega) (by decide) (by omega) ?_ ?_ ?_⟩
      · intro t h h'; omega
      · omega
      · omega
    · refine ⟨12,12,by decide,affine_test n 12 12 4 4 (n/12) 1 (4*(n/12)-7) 2
        (by decide) (by omega) (by decide) (by omega) ?_ ?_ ?_⟩
      · intro t h h'; omega
      · omega
      · omega
  · refine ⟨4,4,by decide,affine_test n 4 4 2 2 (n/4) 1 (2*(n/4)-4) 1
      (by decide) (by omega) (by decide) (by omega) ?_ ?_ ?_⟩
    · intro t h h'; omega
    · omega
    · omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236468.main := by
  intro small quads n hn
  by_cases hs : n ≤ 100000000
  · exact small n hn hs
  obtain ⟨A,B,shapes,local_ok⟩ := admissible n hn
  obtain ⟨q,r,p,e,eq,hq,oq,hr,or',hp,hp',hp''⟩ :=
    quads n A B (by omega) shapes local_ok
  have ha : 0 < A ∧ 0 < B := by omega
  have factors : A ∣ 144 ∧ B ∣ 144 := by
    rcases shapes with ⟨rfl,rfl|rfl|rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have plus : 2*p + 2 = 2*Nat.totient (A*q) + Nat.totient (B*r) := by
    rw [scaled A q factors.1 hq oq, scaled B r factors.2 hr or']
    rw [Nat.mul_sub, Nat.mul_sub B.totient, mul_one, mul_one, Nat.mul_sub]
    rw [← mul_assoc 2 A.totient q]
    have left := Nat.le_mul_of_pos_right (2*A.totient) hq.pos
    have right := Nat.le_mul_of_pos_right B.totient hr.pos
    omega
  have value : Nat.totient (A*q) + Nat.totient (B*r)/2 - 1 = p := by omega
  refine ⟨A*q,B*r,Nat.mul_pos ha.1 hq.pos,Nat.mul_pos ha.2 hr.pos,e,by omega,?_⟩
  rw [value]
  exact ⟨hp,hp',hp''⟩

end OMA.R_oeis_a236468_R2

