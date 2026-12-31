import OMAReductions.R_oeis_a287299_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
A bit sieve for prime squares and prime cubes.

Bit b in the remainder mask certifies a proper divisor and excludes every prime
square at most b. Doubling the width of a periodic mask takes just one shift and
one union. Shifting the surviving bits by prime powers then certifies a whole
interval at once, with no table of witnesses supplied to the kernel.
-/

namespace PrimePowerSieve

open OMA.S_oeis_a287299

def cap : ℕ := 2097151

/-- The first 2^k nonnegative multiples of d, including zero. -/
def grid (d k : ℕ) : ℕ :=
  Nat.rec 1 (fun i v => Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft d i))) k

def mult (d : ℕ) : ℕ :=
  grid d (Nat.add (Nat.log2 (Nat.div cap d)) 1)

/-- Discard many composite moduli cheaply. For a prime d the gcd always
equals 1 or d. The second argument here is the product of primes up to 23. -/
def keep (d : ℕ) : Bool :=
  let g := Nat.gcd d 223092870
  Nat.beq g 1 || Nat.beq g d

/-- Mark multiples of d² for the retained d in [2, m+1]. -/
def forbidden (m : ℕ) : ℕ :=
  Nat.rec 0 (fun i v =>
    let d := Nat.add i 2
    cond (keep d) (Nat.lor v (mult (Nat.mul d d))) v) m

/-- For each d in [2, m+1], start the mask at 2d to ensure a proper divisor. -/
def composite (m : ℕ) : ℕ :=
  Nat.rec 0 (fun i v =>
    let d := Nat.add i 2
    Nat.lor v (Nat.shiftLeft (mult d) (Nat.add d d))) m

/-- One proper factor at most 79 suffices. All potential prime square
divisors are tested, since 1449² exceeds the cap. -/
def good : ℕ :=
  composite 78 &&& (forbidden 1447 ^^^ (2 ^ (cap + 1) - 1))

def squareBases : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,109]

def cubeBases : List ℕ := [3,7,11,19,23,31,43,47]

/-- Union of the translates of a mask by the offsets in the list. -/
def osh (x : ℕ) (l : List ℕ) : ℕ :=
  List.rec 0 (fun v _ ih => Nat.lor (Nat.shiftLeft x v) ih) l

/-- At each position below width take y if z is set, and x otherwise. -/
def selectBits (width x y z : ℕ) : ℕ :=
  (x &&& (z ^^^ (2 ^ width - 1))) ||| (y &&& z)

def answers : ℕ :=
  selectBits (cap + 1) (osh good (squareBases.map (fun p => p ^ 2)))
    (osh good (cubeBases.map (fun p => p ^ 3))) (mult 4 <<< 1)

def full (x s b : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.shiftRight x s) (Nat.pow 2 b)) (Nat.sub (Nat.pow 2 b) 1)

theorem checked : full answers 5001 2092151 = true := by decide +kernel

theorem grid_spec (d k t : ℕ) :
    (grid d k).testBit t = true ↔ ∃ j < 2 ^ k, t = j * d := by
  induction k generalizing t with
  | zero =>
    change (1 : ℕ).testBit t = true ↔ _
    have e := Nat.testBit_two_pow_sub_one 1 t
    change (1 : ℕ).testBit t = _ at e
    rw [e, decide_eq_true_eq, pow_zero]
    constructor
    · intro ht
      exact ⟨0, by decide, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      have : j = 0 := by omega
      simp [this]
  | succ k ih =>
    have e : grid d (k+1) = grid d k ||| (grid d k <<< (d <<< k)) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, Nat.shiftLeft_eq, Nat.mul_comm d, ih, ih, pow_succ]
    constructor
    · rintro (⟨j,hj,ht⟩ | ⟨hle,j,hj,ht⟩)
      · exact ⟨j, by omega, ht⟩
      · exact ⟨2^k + j, by omega, by rw [Nat.add_mul]; omega⟩
    · rintro ⟨j,hj,rfl⟩
      by_cases h : j < 2^k
      · exact Or.inl ⟨j,h,rfl⟩
      · exact Or.inr ⟨Nat.mul_le_mul_right _ (by omega : 2^k ≤ j),
          j - 2^k, by omega, (Nat.sub_mul j (2^k) d).symm⟩

theorem mult_spec (d t : ℕ) (hd : 0 < d) (ht : t ≤ cap) :
    (mult d).testBit t = true ↔ d ∣ t := by
  unfold mult
  rw [grid_spec]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact dvd_mul_left _ _
  · rintro ⟨j,rfl⟩
    have h : j ≤ cap / d := (Nat.le_div_iff_mul_le hd).2 (by rwa [Nat.mul_comm])
    exact ⟨j, lt_of_le_of_lt h Nat.lt_log2_self, Nat.mul_comm _ _⟩

theorem keep_prime {p : ℕ} (hp : p.Prime) : keep p = true := by
  rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p 223092870) with h | h <;>
    simp [keep, h]

theorem forbidden_hit {p : ℕ} (hp : p.Prime) (b : ℕ) (hb : b ≤ cap) (h : p * p ∣ b) :
    ∀ m : ℕ, p < m + 2 → (forbidden m).testBit b = true := by
  have hp2 := hp.two_le
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    intro hlt
    have e : forbidden (m+1) =
        cond (keep (m+2)) (forbidden m ||| mult ((m+2)*(m+2))) (forbidden m) := rfl
    rw [e]
    by_cases he : p = m + 2
    · subst p
      rw [keep_prime hp, cond_true, Nat.testBit_or, Bool.or_eq_true]
      exact Or.inr ((mult_spec _ _ (Nat.mul_pos hp.pos hp.pos) hb).mpr h)
    · have hit := ih (by omega)
      cases keep (m+2) <;> simp [Nat.testBit_or,hit]

theorem composite_sound (m b : ℕ) (hb : b ≤ cap) (h : (composite m).testBit b = true) :
    0 < b ∧ ¬ b.Prime := by
  induction m with
  | zero => simp [composite] at h
  | succ m ih =>
    have e : composite (m+1) =
        composite m ||| (mult (m+2) <<< ((m+2)+(m+2))) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      mult_spec _ _ (by omega) (by omega)] at h
    refine ⟨by omega, fun hp => ?_⟩
    have hd : m+2 ∣ b := by
      have he := dvd_add h.2 (dvd_add (dvd_refl (m+2)) (dvd_refl _))
      rwa [Nat.sub_add_cancel h.1] at he
    have := hp.eq_one_or_self_of_dvd (m+2) hd
    omega

theorem good_bits (x y b w : ℕ) (hw : b < w)
    (h : (x &&& (y ^^^ (2^w-1))).testBit b = true) :
    x.testBit b = true ∧ y.testBit b = false := by
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    decide_eq_true hw] at h
  exact ⟨h.1, by simpa using h.2⟩

theorem good_sound (b : ℕ) (hb : b ≤ cap) (h : good.testBit b = true) :
    IsNonprimeSquarefree b := by
  have ok := good_bits (composite 78) (forbidden 1447) b (cap+1) (by omega) h
  obtain ⟨hpos, hnp⟩ := composite_sound _ _ hb ok.1
  refine ⟨hpos, ?_, hnp⟩
  intro d hd
  rw [Nat.isUnit_iff]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hdv := (mul_dvd_mul hpd hpd).trans hd
  have hle := Nat.le_of_dvd hpos hdv
  have hp' : p < 1447 + 2 := by
    by_contra! hge
    have hsq := Nat.mul_le_mul hge hge
    unfold cap at hb
    omega
  have hit := forbidden_hit hp b hb hdv 1447 hp'
  exact Bool.noConfusion (hit.symm.trans ok.2)

theorem osh_sound (x : ℕ) : ∀ (l : List ℕ) (n : ℕ), (osh x l).testBit n = true →
    ∃ v ∈ l, v ≤ n ∧ x.testBit (n - v) = true := by
  intro l
  induction l with
  | nil => intro n h; simp [osh] at h
  | cons v l ih =>
    intro n h
    have e : osh x (v :: l) = (x <<< v) ||| osh x l := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨v, List.mem_cons_self, h.1, h.2⟩
    · obtain ⟨u, hu, h'⟩ := ih n h
      exact ⟨u, List.mem_cons_of_mem _ hu, h'⟩

theorem bit_of_mask (x s b : ℕ) (h : full x s b = true)
    (j : ℕ) (hj : j < b) : x.testBit (s + j) = true := by
  have h' : (x >>> s) % 2 ^ b = 2 ^ b - 1 := Nat.eq_of_beq_eq_true h
  have h3 := congrArg (fun y => Nat.testBit y j) h'
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight] at h3
  simpa [hj] using h3

theorem select_sound (w x y z n : ℕ) (hn : n < w)
    (h : (selectBits w x y z).testBit n = true) :
    (x.testBit n = true ∧ z.testBit n = false) ∨
      (y.testBit n = true ∧ z.testBit n = true) := by
  rw [selectBits, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl (good_bits _ _ _ _ hn h)
  · rw [Nat.testBit_and, Bool.and_eq_true] at h
    exact Or.inr h

theorem lift_hit (bases : List ℕ) (k n : ℕ) (hn : n ≤ cap)
    (h : (osh good (bases.map (fun p => p ^ k))).testBit n = true) :
    ∃ p ∈ bases, ∃ b, IsNonprimeSquarefree b ∧ n = p ^ k + b := by
  obtain ⟨v,hv,hle,hb⟩ := osh_sound _ _ _ h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  exact ⟨p,hp,_,good_sound _ (by omega) hb, (Nat.add_sub_of_le hle).symm⟩

/-- The square witnesses extend past the requested interval. In the remaining
residue class we obtain cubes of primes congruent to 3 modulo 4. -/
theorem interval (n : ℕ) (lo : 5000 < n) (hi : n ≤ 2097151) :
    (n % 4 ≠ 1 ∧ ∃ p b : ℕ, p.Prime ∧ IsNonprimeSquarefree b ∧ n = p^2 + b) ∨
    (n % 4 = 1 ∧ ∃ p b : ℕ, p.Prime ∧ p % 4 = 3 ∧ IsNonprimeSquarefree b ∧ n = p^3 + b) := by
  have hn : n ≤ cap := hi
  have mask := bit_of_mask _ _ _ checked (n - 5001) (by omega)
  rw [Nat.add_sub_of_le (by omega : 5001 ≤ n)] at mask
  have hm : (mult 4 <<< 1).testBit n = true ↔ n % 4 = 1 := by
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        mult_spec _ _ (by decide) (by omega), Nat.dvd_iff_mod_eq_zero]
    omega
  unfold answers at mask
  rcases select_sound (cap+1) _ _ _ n (Nat.lt_succ_of_le hn) mask with ⟨h,hr⟩ | ⟨h,hr⟩
  · obtain ⟨p,hp,b,hb,he⟩ := lift_hit squareBases 2 n hn h
    have primes : ∀ q ∈ squareBases, Nat.Prime q := by decide +kernel
    exact Or.inl ⟨fun heq => Bool.noConfusion (hr.symm.trans (hm.mpr heq)),
      p,b,primes p hp,hb,he⟩
  · obtain ⟨p,hp,b,hb,he⟩ := lift_hit cubeBases 3 n hn h
    have primes : ∀ q ∈ cubeBases, Nat.Prime q ∧ q % 4 = 3 := by decide +kernel
    exact Or.inr ⟨hm.mp hr,p,b,(primes p hp).1,(primes p hp).2,hb,he⟩

/-- Consequence for the counting function in the original question. -/
theorem positivity (n : ℕ) (lo : 5000 < n) (hi : n ≤ 2097151) : 0 < a n := by
  apply (OMA.R_oeis_a287299_R1_H2_R1.positive_iff n).mpr
  rcases interval n lo hi with ⟨_,p,b,hp,hb,he⟩ | ⟨_,p,b,hp,_,hb,he⟩
  · exact ⟨p,2,b,hp,le_rfl,hb,he⟩
  · exact ⟨p,3,b,hp,by decide,hb,he⟩

end PrimePowerSieve

theorem OMA.solution : OMA.R_oeis_a287299_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod
  rcases PrimePowerSieve.interval n (by omega) (by omega) with h | h
  · exact h.2
  · exact (hmod h.1).elim
