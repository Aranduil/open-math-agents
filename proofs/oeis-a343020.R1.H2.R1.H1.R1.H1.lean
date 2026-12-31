import OMAReductions.R_oeis_a343020_R1_H2_R1_H1_R1

-- Source: proofs/oeis-a343020.R1.H1.R1.H1.R1.H1.lean, quadratic algebra and divisor bounds
-- Source: https://oeis.org/A343020 (minimum conjecture of Jaroslav Krizek)
-- Source: https://lefttosolve.com/p/oeis-a343020.R1.H1.R1.H1.R1.H1 (our parallel proof for odd n)
-- Credit: @Aranduil
-- Step oeis-a343020.R1.H2.R1.H1.R1.H1, credit @Aranduil
/-!
We exhibit a prime q for every even n between 8 and 150 with exactly
2^n divisors of q+1, and prove that q ≤ m whenever τ(m+1) ≥ 4^n.
No condition on the parity or factorization of m is needed.

For every prime p ≥ 32 and exponent e, (1+e)^5 ≤ p^e. Multiplying
the eleven exceptional loss factors below 32 gives τ(x)^5 ≤ 147700800x.
For our q, the reverse inequality 147700800(q+1) ≤ (4^n)^5 suffices.

The witnesses were found by taking the product of the first n−1 primes
and varying the last prime. Lean checks the factors, their disjointness
and the Lucas N+1 tests. Each generator lives in a quadratic algebra
with w² = bw−1. For a hypothetical divisor d in [2,√q], its order q+1
would exceed the number d² of elements in that algebra modulo d.
-/
namespace DivisorInterval8

/-- Leaves hold prime factors. Branches allow reuse of the powers at the
common ancestors of two order tests. -/
inductive Tree where
  | leaf (p : ℕ)
  | fork (s t : Tree)

def amount : Tree → ℕ
  | .leaf p => p
  | .fork s t => amount s * amount t

def size : Tree → ℕ
  | .leaf _ => 1
  | .fork s t => size s + size t

def smallPrime (q : ℕ) : Bool :=
  if q ≤ 45 then decide q.Prime else
    (q < 2025) && (q.gcd (Nat.factorial 45) == 1)

def proper : Tree → Bool
  | .leaf p => smallPrime p && (p < 65536)
  | .fork s t => proper s && proper t && (Nat.gcd (amount s) (amount t) == 1)

/-- Coordinates in the algebra with generator w satisfying
w² = (N−1) + bw.  Every operation reduces modulo N. -/
def mul (N b : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + (N-1) * x.2 * y.2) % N,
   (x.1 * y.2 + x.2 * y.1 + b * x.2 * y.2) % N)

def power (N b : ℕ) : ℕ → ℕ × ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, _, a => a
  | f+1, x, e, a =>
    match e == 0 with
    | true => a
    | false => power N b f (mul N b x x) (e / 2)
        (match e%2 == 1 with | true => mul N b a x | false => a)

def action (N b : ℕ) : Tree → ℕ × ℕ → ℕ × ℕ
  | .leaf q, x => power N b 16 x q (1,0)
  | .fork s t, x => action N b t (action N b s x)

/-- If the root holds x, a leaf q receives x^((N+1)/q). -/
def marks (N b : ℕ) : Tree → ℕ × ℕ → Bool
  | .leaf _, x => Nat.gcd (x.1+(N-1)) N == 1
  | .fork s t, x =>
      marks N b s (action N b t x) && marks N b t (action N b s x)

def test (n b : ℕ) (t : Tree) : Bool :=
  let N := amount t - 1
  (2 ≤ N) && (size t == n) && (147700800 * amount t ≤ (4^n) ^ 5) &&
    proper t && (action N b t (0,1) == (1,0)) && marks N b t (0,1)

structure Checked (P : Prop) : Type where
  witness : P
open OMA.S_oeis_a343020

/-- Prime-power factors of the divisor count admit a uniform bound above 31. -/
def loss (p : ℕ) : ℕ :=
  if p = 2 then 263 else if p = 3 then 39 else if p = 5 then 10 else
  if p = 7 then 5 else if p = 11 ∨ p = 13 then 3 else
  if p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 then 2 else 1

theorem loss_pos (p : ℕ) : 1 ≤ loss p := by
  unfold loss
  split_ifs <;> decide

theorem local_bound (p e : ℕ) (hp : p.Prime) : (e+1)^5 ≤ loss p * p^e := by
  by_cases h : 32 ≤ p
  · have a : e+1 ≤ 2^e := Nat.lt_two_pow_self
    calc
      (e+1)^5 ≤ (2^e)^5 := Nat.pow_le_pow_left a _
      _ = 32^e := by rw [← pow_mul, Nat.mul_comm e 5, pow_mul]; rfl
      _ ≤ p^e := Nat.pow_le_pow_left h _
      _ ≤ loss p * p^e := Nat.le_mul_of_pos_left _ (loss_pos p)
  induction e with
  | zero => simpa using loss_pos p
  | succ e ih =>
    by_cases small : e < 7
    · have pre : ∀ q : Fin 32, ∀ k : Fin 7, q.val.Prime →
          (k.val+1+1)^5 ≤ loss q.val * q.val^(k.val+1) := by decide +kernel
      exact pre ⟨p,by omega⟩ ⟨e,small⟩ hp
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
      have hs : (7+d+1+1)^5 ≤ (7+d+1)^5 * 2 := by
        have hprod : 0 ≤ d^5 + 35*d^4 + 470*d^3 + 2950*d^2 + 8155*d := Nat.zero_le _
        nlinarith
      rw [pow_succ p, ← mul_assoc]
      exact hs.trans (Nat.mul_le_mul ih hp.two_le)

theorem divisor_bound (x : ℕ) (hx : x ≠ 0) : tau x ^ 5 ≤ 147700800 * x := by
  have hc : x.primeFactors.prod loss ≤ 147700800 := by
    have hu : (Finset.range 32).prod loss = 147700800 := by decide +kernel
    calc
      x.primeFactors.prod loss = (x.primeFactors ∩ Finset.range 32).prod loss := by
        symm
        apply Finset.prod_subset Finset.inter_subset_left
        intro p hp hx'
        have : 32 ≤ p := by
          by_contra! h
          exact hx' (Finset.mem_inter.mpr ⟨hp,Finset.mem_range.mpr h⟩)
        unfold loss
        split_ifs <;> omega
      _ ≤ (Finset.range 32).prod loss :=
        Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_right
          (fun p _ _ => loss_pos p)
      _ = _ := hu
  unfold tau
  rw [Nat.card_divisors hx, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ x.primeFactors, loss p * p ^ x.factorization p :=
      Finset.prod_le_prod' fun p hp => local_bound p _ (Nat.prime_of_mem_primeFactors hp)
    _ = x.primeFactors.prod loss * x := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hx]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

theorem smallPrime_sound {q : ℕ} (h : smallPrime q = true) : q.Prime := by
  by_cases le : q ≤ 45
  · simpa only [smallPrime, if_pos le, decide_eq_true_eq] using h
  simp only [smallPrime, if_neg le, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  by_contra hp
  have hs := Nat.minFac_sq_le_self (by omega : 0 < q) hp
  have hb : q.minFac ≤ 45 := by
    by_contra! h'
    have hsq := Nat.pow_le_pow_left (show 46 ≤ q.minFac by omega) 2
    omega
  have h2 := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
  have hd := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial (by omega) hb)
  rw [h.2, Nat.dvd_one] at hd
  omega

/-- The factor list is squarefree, so each leaf contributes exactly a factor
of two to the divisor count. The coprime product identity is also used in
the parent reduction by @tarnhold. -/
theorem tau_amount (t : Tree) (h : proper t = true) :
    tau (amount t) = 2 ^ size t := by
  induction t with
  | leaf p =>
    simp only [proper, Bool.and_eq_true, decide_eq_true_eq] at h
    have hh := Nat.divisors_prime_pow (smallPrime_sound h.1) 1
    rw [pow_one] at hh
    simp [tau, amount, size, hh]
  | fork s t hs ht =>
    simp only [proper, Bool.and_eq_true, beq_iff_eq] at h
    have cop : Nat.Coprime (amount s) (amount t) := h.2
    rw [amount, size, pow_add, ← hs h.1.1, ← ht h.1.2]
    unfold tau
    exact cop.card_divisors_mul

abbrev Quad (N b d : ℕ) := QuadraticAlgebra (ZMod d) ((N-1 : ℕ) : ZMod d) (b : ZMod d)
def readQ (N b d : ℕ) (x : ℕ × ℕ) : Quad N b d := ⟨x.1, x.2⟩

theorem read_one (N b d : ℕ) : readQ N b d (1,0) = 1 := by
  simp [readQ]
  rfl

theorem read_mul (N b d : ℕ) (hd : d ∣ N) (x y : ℕ × ℕ) :
    readQ N b d (mul N b x y) = readQ N b d x * readQ N b d y := by
  have step (z : ℕ) : ((z%N : ℕ) : ZMod d) = (z : ZMod d) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq z N).of_dvd hd)
  simp only [readQ, mul, QuadraticAlgebra.mk_mul_mk, step, Nat.cast_add, Nat.cast_mul]

theorem read_power (N b d : ℕ) (hd : d ∣ N) (f : ℕ) (x : ℕ × ℕ)
    (e : ℕ) (a : ℕ × ℕ) (h : e < 2 ^ f) :
    readQ N b d (power N b f x e a) = readQ N b d a * readQ N b d x ^ e := by
  induction f generalizing x e a with
  | zero =>
    have : e = 0 := by simpa using h
    subst e
    simp [power]
  | succ f ih =>
    by_cases hz : e = 0
    · subst e; simp [power]
    have hn : (e == 0) = false := beq_false_of_ne hz
    simp only [power, hn]
    rw [ih _ _ _ (by rw [pow_succ] at h; omega), read_mul N b d hd, ← pow_two, ← pow_mul]
    by_cases he : e % 2 = 1
    · simp only [he, beq_self_eq_true, read_mul N b d hd, mul_assoc, ← pow_succ']
      rw [show 2 * (e / 2) + 1 = e by omega]
    · have h0 : e % 2 = 0 := by omega
      simp only [h0, show (0 == 1) = false from rfl, show 2 * (e / 2) = e by omega]

theorem read_action (N b d : ℕ) (hd : d ∣ N) (t : Tree)
    (ht : proper t = true) (x : ℕ × ℕ) :
    readQ N b d (action N b t x) = readQ N b d x ^ amount t := by
  induction t generalizing x with
  | leaf q =>
    simp only [proper, Bool.and_eq_true, decide_eq_true_eq] at ht
    rw [amount, action, read_power N b d hd _ _ _ _ ht.2, read_one, one_mul]
  | fork s t hs ht' =>
    simp only [proper, Bool.and_eq_true] at ht
    rw [amount, action, ht' ht.1.2, hs ht.1.1, pow_mul]

theorem read_marks (N b d : ℕ) (hd : d ∣ N) (hd2 : 2 ≤ d) (t : Tree)
    (ht : proper t = true) (x : ℕ × ℕ) (hm : marks N b t x = true)
    (q : ℕ) (hq : q.Prime) (hq' : q ∣ amount t) (hn : 2 ≤ N) :
    readQ N b d x ^ (amount t / q) ≠ 1 := by
  induction t generalizing x with
  | leaf p =>
    simp only [proper, Bool.and_eq_true, decide_eq_true_eq] at ht
    have eq : q = p := (Nat.prime_dvd_prime_iff_eq hq (smallPrime_sound ht.1)).mp hq'
    subst p
    rw [amount, Nat.div_self hq.pos, pow_one]
    intro he
    have hx : (x.1 : ZMod d) = 1 := congrArg QuadraticAlgebra.re he
    have hx' : d ∣ x.1+(N-1) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, hx, ← Nat.cast_one, ← Nat.cast_add,
        show 1+(N-1)=N by omega, ZMod.natCast_eq_zero_iff]
      exact hd
    have hh := Nat.dvd_gcd hx' hd
    simp only [marks, beq_iff_eq] at hm
    rw [hm, Nat.dvd_one] at hh
    omega
  | fork s t hs ht' =>
    simp only [proper, Bool.and_eq_true] at ht
    simp only [marks, Bool.and_eq_true] at hm
    rw [amount] at hq' ⊢
    rcases hq.dvd_mul.mp hq' with h|h
    · have hh := hs ht.1.1 _ hm.1 h
      rw [read_action N b d hd t ht.1.2, ← pow_mul, ← Nat.mul_div_assoc _ h, mul_comm (amount t)] at hh
      exact hh
    · have hh := ht' ht.1.2 _ hm.2 h
      rw [read_action N b d hd s ht.1.1, ← pow_mul, ← Nat.mul_div_assoc _ h] at hh
      exact hh

/-- The Lucas N+1 criterion used here only needs the size of the
quadratic algebra. If N has a divisor d in [2,√N], then an element
of order N+1 in the algebra modulo d is impossible. -/
theorem lucas (N b : ℕ) (t : Tree) (hn : 2 ≤ N) (hs : amount t = N+1)
    (ht : proper t = true) (ha : action N b t (0,1) = (1,0))
    (hm : marks N b t (0,1) = true) : N.Prime := by
  by_contra hp
  let d := N.minFac
  have hd : d ∣ N := Nat.minFac_dvd _
  have hd2 : 2 ≤ d := (Nat.minFac_prime (by omega : N ≠ 1)).two_le
  have hd3 : d ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hp
  let : NeZero d := ⟨by omega⟩
  let : Fintype (Quad N b d) := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd _ _).symm
  have a := read_action N b d hd t ht (0,1)
  rw [ha, read_one] at a
  have g : orderOf (readQ N b d (0,1)) = amount t := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by omega) a.symm (fun q hq h => ?_)
    exact read_marks N b d hd hd2 t ht _ hm q hq h hn
  have bad : amount t ≤ d ^ 2 := by
    calc
      amount t = orderOf (readQ N b d (0,1)) := g.symm
      _ ≤ Fintype.card (Quad N b d) := orderOf_le_card_univ
      _ = Fintype.card (ZMod d × ZMod d) := Fintype.card_congr (QuadraticAlgebra.equivProd _ _)
      _ = d ^ 2 := by rw [Fintype.card_prod, ZMod.card, sq]
  omega

def Sufficient (n : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ tau (q+1) = 2^n ∧ 147700800 * (q+1) ≤ (4^n)^5

theorem enough (n b : ℕ) (t : Tree) (hw : Checked (test n b t = true)) : Sufficient n := by
  have h := hw.witness
  simp only [test, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hn,hc⟩,hl⟩,ht⟩,ha⟩,hm⟩ := h
  have eq : amount t - 1 + 1 = amount t := by omega
  refine ⟨amount t - 1, lucas _ b t hn eq.symm ht ha hm, ?_⟩
  rw [eq, tau_amount t ht, hc]
  exact ⟨rfl,hl⟩



noncomputable def branch8 : Tree :=
  (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 23))))

def check8 : Checked (test 8 36 branch8 = true) := ⟨by decide +kernel⟩

noncomputable def branch10 : Tree :=
  (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.leaf 17)) (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 59)))))

def check10 : Checked (test 10 10 branch10 = true) := ⟨by decide +kernel⟩

noncomputable def branch12 : Tree :=
  (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.leaf 29) (.fork (.leaf 31) (.leaf 47)))))

def check12 : Checked (test 12 6 branch12 = true) := ⟨by decide +kernel⟩

noncomputable def branch14 : Tree :=
  (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))) (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.leaf 127)))))

def check14 : Checked (test 14 6 branch14 = true) := ⟨by decide +kernel⟩

noncomputable def branch16 : Tree :=
  (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.leaf 61)))))

def check16 : Checked (test 16 12 branch16 = true) := ⟨by decide +kernel⟩

noncomputable def branch18 : Tree :=
  (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))) (.fork (.fork (.leaf 43) (.leaf 47)) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 79))))))

def check18 : Checked (test 18 10 branch18 = true) := ⟨by decide +kernel⟩

noncomputable def branch20 : Tree :=
  (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.leaf 17)) (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))))) (.fork (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47)))) (.fork (.fork (.leaf 53) (.leaf 59)) (.fork (.leaf 61) (.fork (.leaf 67) (.leaf 101))))))

def check20 : Checked (test 20 12 branch20 = true) := ⟨by decide +kernel⟩

noncomputable def branch22 : Tree :=
  (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.fork (.leaf 17) (.leaf 19))) (.fork (.leaf 23) (.fork (.leaf 29) (.leaf 31))))) (.fork (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53)))) (.fork (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67))) (.fork (.leaf 71) (.fork (.leaf 73) (.leaf 83))))))

def check22 : Checked (test 22 4 branch22 = true) := ⟨by decide +kernel⟩

noncomputable def branch24 : Tree :=
  (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.leaf 29) (.fork (.leaf 31) (.leaf 37))))) (.fork (.fork (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47))) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))) (.fork (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73))) (.fork (.leaf 79) (.fork (.leaf 83) (.leaf 89))))))

def check24 : Checked (test 24 38 branch24 = true) := ⟨by decide +kernel⟩

noncomputable def branch26 : Tree :=
  (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))))) (.fork (.fork (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53))) (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67)))) (.fork (.fork (.leaf 71) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.leaf 167))))))

def check26 : Checked (test 26 12 branch26 = true) := ⟨by decide +kernel⟩

noncomputable def branch28 : Tree :=
  (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))) (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.leaf 43))))) (.fork (.fork (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59))) (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73)))) (.fork (.fork (.leaf 79) (.fork (.leaf 83) (.leaf 89))) (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 149))))))

def check28 : Checked (test 28 4 branch28 = true) := ⟨by decide +kernel⟩

noncomputable def branch30 : Tree :=
  (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.fork (.leaf 19) (.leaf 23)) (.fork (.leaf 29) (.leaf 31))) (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.leaf 47))))) (.fork (.fork (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61))) (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79)))) (.fork (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.leaf 101))) (.fork (.fork (.leaf 103) (.leaf 107)) (.fork (.leaf 109) (.leaf 139))))))

def check30 : Checked (test 30 12 branch30 = true) := ⟨by decide +kernel⟩

noncomputable def branch32 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.leaf 53))))) (.fork (.fork (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71))) (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.leaf 89)))) (.fork (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107))) (.fork (.fork (.leaf 109) (.leaf 113)) (.fork (.leaf 127) (.leaf 157))))))

def check32 : Checked (test 32 4 branch32 = true) := ⟨by decide +kernel⟩

noncomputable def branch34 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))))) (.fork (.fork (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97)))) (.fork (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.leaf 109))) (.fork (.fork (.leaf 113) (.leaf 127)) (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 257)))))))

def check34 : Checked (test 34 32 branch34 = true) := ⟨by decide +kernel⟩

noncomputable def branch36 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))) (.fork (.fork (.leaf 43) (.leaf 47)) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))))) (.fork (.fork (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))))) (.fork (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.leaf 127))) (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 199)))))))

def check36 : Checked (test 36 6 branch36 = true) := ⟨by decide +kernel⟩

noncomputable def branch38 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.fork (.leaf 41) (.leaf 43)))) (.fork (.fork (.leaf 47) (.leaf 53)) (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67)))))) (.fork (.fork (.fork (.fork (.leaf 71) (.leaf 73)) (.fork (.leaf 79) (.leaf 83))) (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.fork (.leaf 103) (.leaf 107))))) (.fork (.fork (.fork (.leaf 109) (.leaf 113)) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137)))) (.fork (.fork (.leaf 139) (.leaf 149)) (.fork (.leaf 151) (.fork (.leaf 157) (.leaf 179)))))))

def check38 : Checked (test 38 12 branch38 = true) := ⟨by decide +kernel⟩

noncomputable def branch40 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.leaf 17)) (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))))) (.fork (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47)))) (.fork (.fork (.leaf 53) (.leaf 59)) (.fork (.leaf 61) (.fork (.leaf 67) (.leaf 71)))))) (.fork (.fork (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.fork (.leaf 89) (.leaf 97)))) (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113))))) (.fork (.fork (.fork (.leaf 127) (.leaf 131)) (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149)))) (.fork (.fork (.leaf 151) (.leaf 157)) (.fork (.leaf 163) (.fork (.leaf 167) (.leaf 383)))))))

def check40 : Checked (test 40 20 branch40 = true) := ⟨by decide +kernel⟩

noncomputable def branch42 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.leaf 17)) (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))))) (.fork (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47)))) (.fork (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61))) (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73)))))) (.fork (.fork (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.fork (.leaf 97) (.leaf 101)))) (.fork (.fork (.leaf 103) (.leaf 107)) (.fork (.leaf 109) (.fork (.leaf 113) (.leaf 127))))) (.fork (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151)))) (.fork (.fork (.leaf 157) (.fork (.leaf 163) (.leaf 167))) (.fork (.leaf 173) (.fork (.leaf 179) (.leaf 433)))))))

def check42 : Checked (test 42 20 branch42 = true) := ⟨by decide +kernel⟩

noncomputable def branch44 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.fork (.leaf 17) (.leaf 19))) (.fork (.leaf 23) (.fork (.leaf 29) (.leaf 31))))) (.fork (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53)))) (.fork (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67))) (.fork (.leaf 71) (.fork (.leaf 73) (.leaf 79)))))) (.fork (.fork (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103)))) (.fork (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113))) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))))) (.fork (.fork (.fork (.leaf 139) (.leaf 149)) (.fork (.leaf 151) (.fork (.leaf 157) (.leaf 163)))) (.fork (.fork (.leaf 167) (.fork (.leaf 173) (.leaf 179))) (.fork (.leaf 181) (.fork (.leaf 191) (.leaf 197)))))))

def check44 : Checked (test 44 8 branch44 = true) := ⟨by decide +kernel⟩

noncomputable def branch46 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.fork (.leaf 17) (.leaf 19))) (.fork (.leaf 23) (.fork (.leaf 29) (.leaf 31))))) (.fork (.fork (.fork (.leaf 37) (.fork (.leaf 41) (.leaf 43))) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))) (.fork (.fork (.leaf 61) (.fork (.leaf 67) (.leaf 71))) (.fork (.leaf 73) (.fork (.leaf 79) (.leaf 83)))))) (.fork (.fork (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.fork (.leaf 103) (.leaf 107)))) (.fork (.fork (.leaf 109) (.fork (.leaf 113) (.leaf 127))) (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139))))) (.fork (.fork (.fork (.leaf 149) (.fork (.leaf 151) (.leaf 157))) (.fork (.leaf 163) (.fork (.leaf 167) (.leaf 173)))) (.fork (.fork (.leaf 179) (.fork (.leaf 181) (.leaf 191))) (.fork (.leaf 193) (.fork (.leaf 197) (.leaf 439)))))))

def check46 : Checked (test 46 28 branch46 = true) := ⟨by decide +kernel⟩

noncomputable def branch48 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.leaf 29) (.fork (.leaf 31) (.leaf 37))))) (.fork (.fork (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47))) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))) (.fork (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73))) (.fork (.leaf 79) (.fork (.leaf 83) (.leaf 89)))))) (.fork (.fork (.fork (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))) (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113)))) (.fork (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))) (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151))))) (.fork (.fork (.fork (.leaf 157) (.fork (.leaf 163) (.leaf 167))) (.fork (.leaf 173) (.fork (.leaf 179) (.leaf 181)))) (.fork (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))) (.fork (.leaf 199) (.fork (.leaf 211) (.leaf 239)))))))

def check48 : Checked (test 48 12 branch48 = true) := ⟨by decide +kernel⟩

noncomputable def branch50 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.leaf 29) (.fork (.leaf 31) (.leaf 37))))) (.fork (.fork (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47))) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))) (.fork (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97)))))) (.fork (.fork (.fork (.fork (.leaf 101) (.fork (.leaf 103) (.leaf 107))) (.fork (.leaf 109) (.fork (.leaf 113) (.leaf 127)))) (.fork (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139))) (.fork (.leaf 149) (.fork (.leaf 151) (.leaf 157))))) (.fork (.fork (.fork (.leaf 163) (.fork (.leaf 167) (.leaf 173))) (.fork (.leaf 179) (.fork (.leaf 181) (.leaf 191)))) (.fork (.fork (.leaf 193) (.fork (.leaf 197) (.leaf 199))) (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.leaf 313)))))))

def check50 : Checked (test 50 16 branch50 = true) := ⟨by decide +kernel⟩

noncomputable def branch52 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))))) (.fork (.fork (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53))) (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67)))) (.fork (.fork (.leaf 71) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.leaf 101)))))) (.fork (.fork (.fork (.fork (.leaf 103) (.fork (.leaf 107) (.leaf 109))) (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131)))) (.fork (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149))) (.fork (.fork (.leaf 151) (.leaf 157)) (.fork (.leaf 163) (.leaf 167))))) (.fork (.fork (.fork (.leaf 173) (.fork (.leaf 179) (.leaf 181))) (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197)))) (.fork (.fork (.leaf 199) (.fork (.leaf 211) (.leaf 223))) (.fork (.fork (.leaf 227) (.leaf 229)) (.fork (.leaf 233) (.leaf 311)))))))

def check52 : Checked (test 52 22 branch52 = true) := ⟨by decide +kernel⟩

noncomputable def branch54 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))))) (.fork (.fork (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53))) (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71)))) (.fork (.fork (.leaf 73) (.fork (.leaf 79) (.leaf 83))) (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.leaf 103)))))) (.fork (.fork (.fork (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113))) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137)))) (.fork (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151))) (.fork (.fork (.leaf 157) (.leaf 163)) (.fork (.leaf 167) (.leaf 173))))) (.fork (.fork (.fork (.leaf 179) (.fork (.leaf 181) (.leaf 191))) (.fork (.fork (.leaf 193) (.leaf 197)) (.fork (.leaf 199) (.leaf 211)))) (.fork (.fork (.leaf 223) (.fork (.leaf 227) (.leaf 229))) (.fork (.fork (.leaf 233) (.leaf 239)) (.fork (.leaf 241) (.leaf 683)))))))

def check54 : Checked (test 54 8 branch54 = true) := ⟨by decide +kernel⟩

noncomputable def branch56 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))) (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.leaf 43))))) (.fork (.fork (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59))) (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73)))) (.fork (.fork (.leaf 79) (.fork (.leaf 83) (.leaf 89))) (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107)))))) (.fork (.fork (.fork (.fork (.leaf 109) (.fork (.leaf 113) (.leaf 127))) (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.leaf 149)))) (.fork (.fork (.leaf 151) (.fork (.leaf 157) (.leaf 163))) (.fork (.fork (.leaf 167) (.leaf 173)) (.fork (.leaf 179) (.leaf 181))))) (.fork (.fork (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))) (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227)))) (.fork (.fork (.leaf 229) (.fork (.leaf 233) (.leaf 239))) (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.leaf 269)))))))

def check56 : Checked (test 56 38 branch56 = true) := ⟨by decide +kernel⟩

noncomputable def branch58 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))) (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.leaf 43))))) (.fork (.fork (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59))) (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73)))) (.fork (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97))) (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.leaf 109)))))) (.fork (.fork (.fork (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131))) (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.leaf 151)))) (.fork (.fork (.leaf 157) (.fork (.leaf 163) (.leaf 167))) (.fork (.fork (.leaf 173) (.leaf 179)) (.fork (.leaf 181) (.leaf 191))))) (.fork (.fork (.fork (.leaf 193) (.fork (.leaf 197) (.leaf 199))) (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.leaf 229)))) (.fork (.fork (.fork (.leaf 233) (.leaf 239)) (.fork (.leaf 241) (.leaf 251))) (.fork (.fork (.leaf 257) (.leaf 263)) (.fork (.leaf 269) (.leaf 359)))))))

def check58 : Checked (test 58 32 branch58 = true) := ⟨by decide +kernel⟩

noncomputable def branch60 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.fork (.leaf 19) (.leaf 23)) (.fork (.leaf 29) (.leaf 31))) (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.leaf 47))))) (.fork (.fork (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61))) (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79)))) (.fork (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.leaf 101))) (.fork (.fork (.leaf 103) (.leaf 107)) (.fork (.leaf 109) (.leaf 113)))))) (.fork (.fork (.fork (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))) (.fork (.fork (.leaf 139) (.leaf 149)) (.fork (.leaf 151) (.leaf 157)))) (.fork (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179))) (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.leaf 197))))) (.fork (.fork (.fork (.leaf 199) (.fork (.leaf 211) (.leaf 223))) (.fork (.fork (.leaf 227) (.leaf 229)) (.fork (.leaf 233) (.leaf 239)))) (.fork (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.leaf 263))) (.fork (.fork (.leaf 269) (.leaf 271)) (.fork (.leaf 277) (.leaf 521)))))))

def check60 : Checked (test 60 6 branch60 = true) := ⟨by decide +kernel⟩

noncomputable def branch62 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.fork (.leaf 19) (.leaf 23)) (.fork (.leaf 29) (.leaf 31))) (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.leaf 47))))) (.fork (.fork (.fork (.fork (.leaf 53) (.leaf 59)) (.fork (.leaf 61) (.leaf 67))) (.fork (.fork (.leaf 71) (.leaf 73)) (.fork (.leaf 79) (.leaf 83)))) (.fork (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.leaf 103))) (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.leaf 127)))))) (.fork (.fork (.fork (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139))) (.fork (.fork (.leaf 149) (.leaf 151)) (.fork (.leaf 157) (.leaf 163)))) (.fork (.fork (.fork (.leaf 167) (.leaf 173)) (.fork (.leaf 179) (.leaf 181))) (.fork (.fork (.leaf 191) (.leaf 193)) (.fork (.leaf 197) (.leaf 199))))) (.fork (.fork (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.leaf 229))) (.fork (.fork (.leaf 233) (.leaf 239)) (.fork (.leaf 241) (.leaf 251)))) (.fork (.fork (.fork (.leaf 257) (.leaf 263)) (.fork (.leaf 269) (.leaf 271))) (.fork (.fork (.leaf 277) (.leaf 281)) (.fork (.leaf 283) (.leaf 571)))))))

def check62 : Checked (test 62 38 branch62 = true) := ⟨by decide +kernel⟩

noncomputable def branch64 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.leaf 53))))) (.fork (.fork (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71))) (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.leaf 89)))) (.fork (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107))) (.fork (.fork (.leaf 109) (.leaf 113)) (.fork (.leaf 127) (.leaf 131)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.leaf 151))) (.fork (.fork (.leaf 157) (.leaf 163)) (.fork (.leaf 167) (.leaf 173)))) (.fork (.fork (.fork (.leaf 179) (.leaf 181)) (.fork (.leaf 191) (.leaf 193))) (.fork (.fork (.leaf 197) (.leaf 199)) (.fork (.leaf 211) (.leaf 223))))) (.fork (.fork (.fork (.fork (.leaf 227) (.leaf 229)) (.fork (.leaf 233) (.leaf 239))) (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.leaf 263)))) (.fork (.fork (.fork (.leaf 269) (.leaf 271)) (.fork (.leaf 277) (.leaf 281))) (.fork (.fork (.leaf 283) (.leaf 293)) (.fork (.leaf 307) (.leaf 353)))))))

def check64 : Checked (test 64 26 branch64 = true) := ⟨by decide +kernel⟩

noncomputable def branch66 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.leaf 53))))) (.fork (.fork (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71))) (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.leaf 89)))) (.fork (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107))) (.fork (.fork (.leaf 109) (.leaf 113)) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 139) (.leaf 149)) (.fork (.leaf 151) (.leaf 157))) (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179)))) (.fork (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.leaf 197))) (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227))))) (.fork (.fork (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.leaf 241))) (.fork (.fork (.leaf 251) (.leaf 257)) (.fork (.leaf 263) (.leaf 269)))) (.fork (.fork (.fork (.leaf 271) (.leaf 277)) (.fork (.leaf 281) (.leaf 283))) (.fork (.fork (.leaf 293) (.leaf 307)) (.fork (.leaf 311) (.fork (.leaf 313) (.leaf 317))))))))

def check66 : Checked (test 66 12 branch66 = true) := ⟨by decide +kernel⟩

noncomputable def branch68 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))))) (.fork (.fork (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97)))) (.fork (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.leaf 109))) (.fork (.fork (.leaf 113) (.leaf 127)) (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 149) (.leaf 151)) (.fork (.leaf 157) (.leaf 163))) (.fork (.fork (.leaf 167) (.leaf 173)) (.fork (.leaf 179) (.leaf 181)))) (.fork (.fork (.fork (.leaf 191) (.leaf 193)) (.fork (.leaf 197) (.leaf 199))) (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.fork (.leaf 229) (.leaf 233)))))) (.fork (.fork (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.leaf 257))) (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.leaf 277)))) (.fork (.fork (.fork (.leaf 281) (.leaf 283)) (.fork (.leaf 293) (.leaf 307))) (.fork (.fork (.leaf 311) (.leaf 313)) (.fork (.leaf 317) (.fork (.leaf 331) (.leaf 337))))))))

def check68 : Checked (test 68 6 branch68 = true) := ⟨by decide +kernel⟩

noncomputable def branch70 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))))) (.fork (.fork (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.fork (.leaf 97) (.leaf 101))))) (.fork (.fork (.fork (.leaf 103) (.leaf 107)) (.fork (.leaf 109) (.leaf 113))) (.fork (.fork (.leaf 127) (.leaf 131)) (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 151) (.leaf 157)) (.fork (.leaf 163) (.leaf 167))) (.fork (.fork (.leaf 173) (.leaf 179)) (.fork (.leaf 181) (.leaf 191)))) (.fork (.fork (.fork (.leaf 193) (.leaf 197)) (.fork (.leaf 199) (.leaf 211))) (.fork (.fork (.leaf 223) (.leaf 227)) (.fork (.leaf 229) (.fork (.leaf 233) (.leaf 239)))))) (.fork (.fork (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.leaf 263))) (.fork (.fork (.leaf 269) (.leaf 271)) (.fork (.leaf 277) (.fork (.leaf 281) (.leaf 283))))) (.fork (.fork (.fork (.leaf 293) (.leaf 307)) (.fork (.leaf 311) (.leaf 313))) (.fork (.fork (.leaf 317) (.leaf 331)) (.fork (.leaf 337) (.fork (.leaf 347) (.leaf 401))))))))

def check70 : Checked (test 70 44 branch70 = true) := ⟨by decide +kernel⟩

noncomputable def branch72 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))) (.fork (.fork (.leaf 43) (.leaf 47)) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))))) (.fork (.fork (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))))) (.fork (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.leaf 127))) (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 157) (.leaf 163)) (.fork (.leaf 167) (.leaf 173))) (.fork (.fork (.leaf 179) (.leaf 181)) (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))))) (.fork (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227))) (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.fork (.leaf 241) (.leaf 251)))))) (.fork (.fork (.fork (.fork (.leaf 257) (.leaf 263)) (.fork (.leaf 269) (.leaf 271))) (.fork (.fork (.leaf 277) (.leaf 281)) (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307))))) (.fork (.fork (.fork (.leaf 311) (.leaf 313)) (.fork (.leaf 317) (.leaf 331))) (.fork (.fork (.leaf 337) (.leaf 347)) (.fork (.leaf 349) (.fork (.leaf 353) (.leaf 487))))))))

def check72 : Checked (test 72 38 branch72 = true) := ⟨by decide +kernel⟩

noncomputable def branch74 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))) (.fork (.fork (.leaf 43) (.leaf 47)) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))))) (.fork (.fork (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))))) (.fork (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131)))) (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.fork (.leaf 151) (.leaf 157))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179))) (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.fork (.leaf 197) (.leaf 199))))) (.fork (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.leaf 229))) (.fork (.fork (.leaf 233) (.leaf 239)) (.fork (.leaf 241) (.fork (.leaf 251) (.leaf 257)))))) (.fork (.fork (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.leaf 277))) (.fork (.fork (.leaf 281) (.leaf 283)) (.fork (.leaf 293) (.fork (.leaf 307) (.leaf 311))))) (.fork (.fork (.fork (.leaf 313) (.leaf 317)) (.fork (.leaf 331) (.fork (.leaf 337) (.leaf 347)))) (.fork (.fork (.leaf 349) (.leaf 353)) (.fork (.leaf 359) (.fork (.leaf 367) (.leaf 431))))))))

def check74 : Checked (test 74 24 branch74 = true) := ⟨by decide +kernel⟩

noncomputable def branch76 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.fork (.leaf 41) (.leaf 43)))) (.fork (.fork (.leaf 47) (.leaf 53)) (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67)))))) (.fork (.fork (.fork (.fork (.leaf 71) (.leaf 73)) (.fork (.leaf 79) (.leaf 83))) (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.fork (.leaf 103) (.leaf 107))))) (.fork (.fork (.fork (.leaf 109) (.leaf 113)) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137)))) (.fork (.fork (.leaf 139) (.leaf 149)) (.fork (.leaf 151) (.fork (.leaf 157) (.leaf 163))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 167) (.leaf 173)) (.fork (.leaf 179) (.leaf 181))) (.fork (.fork (.leaf 191) (.leaf 193)) (.fork (.leaf 197) (.fork (.leaf 199) (.leaf 211))))) (.fork (.fork (.fork (.leaf 223) (.leaf 227)) (.fork (.leaf 229) (.fork (.leaf 233) (.leaf 239)))) (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.fork (.leaf 263) (.leaf 269)))))) (.fork (.fork (.fork (.fork (.leaf 271) (.leaf 277)) (.fork (.leaf 281) (.leaf 283))) (.fork (.fork (.leaf 293) (.leaf 307)) (.fork (.leaf 311) (.fork (.leaf 313) (.leaf 317))))) (.fork (.fork (.fork (.leaf 331) (.leaf 337)) (.fork (.leaf 347) (.fork (.leaf 349) (.leaf 353)))) (.fork (.fork (.leaf 359) (.leaf 367)) (.fork (.leaf 373) (.fork (.leaf 379) (.leaf 653))))))))

def check76 : Checked (test 76 38 branch76 = true) := ⟨by decide +kernel⟩

noncomputable def branch78 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.fork (.leaf 41) (.leaf 43)))) (.fork (.fork (.leaf 47) (.leaf 53)) (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67)))))) (.fork (.fork (.fork (.fork (.leaf 71) (.leaf 73)) (.fork (.leaf 79) (.fork (.leaf 83) (.leaf 89)))) (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.fork (.leaf 107) (.leaf 109))))) (.fork (.fork (.fork (.leaf 113) (.leaf 127)) (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139)))) (.fork (.fork (.leaf 149) (.leaf 151)) (.fork (.leaf 157) (.fork (.leaf 163) (.leaf 167))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 173) (.leaf 179)) (.fork (.leaf 181) (.leaf 191))) (.fork (.fork (.leaf 193) (.leaf 197)) (.fork (.leaf 199) (.fork (.leaf 211) (.leaf 223))))) (.fork (.fork (.fork (.leaf 227) (.leaf 229)) (.fork (.leaf 233) (.fork (.leaf 239) (.leaf 241)))) (.fork (.fork (.leaf 251) (.leaf 257)) (.fork (.leaf 263) (.fork (.leaf 269) (.leaf 271)))))) (.fork (.fork (.fork (.fork (.leaf 277) (.leaf 281)) (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307)))) (.fork (.fork (.leaf 311) (.leaf 313)) (.fork (.leaf 317) (.fork (.leaf 331) (.leaf 337))))) (.fork (.fork (.fork (.leaf 347) (.leaf 349)) (.fork (.leaf 353) (.fork (.leaf 359) (.leaf 367)))) (.fork (.fork (.leaf 373) (.leaf 379)) (.fork (.leaf 383) (.fork (.leaf 389) (.leaf 449))))))))

def check78 : Checked (test 78 4 branch78 = true) := ⟨by decide +kernel⟩

noncomputable def branch80 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.leaf 17)) (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))))) (.fork (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47)))) (.fork (.fork (.leaf 53) (.leaf 59)) (.fork (.leaf 61) (.fork (.leaf 67) (.leaf 71)))))) (.fork (.fork (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.fork (.leaf 89) (.leaf 97)))) (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113))))) (.fork (.fork (.fork (.leaf 127) (.leaf 131)) (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149)))) (.fork (.fork (.leaf 151) (.leaf 157)) (.fork (.leaf 163) (.fork (.leaf 167) (.leaf 173))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 179) (.leaf 181)) (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197)))) (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.fork (.leaf 227) (.leaf 229))))) (.fork (.fork (.fork (.leaf 233) (.leaf 239)) (.fork (.leaf 241) (.fork (.leaf 251) (.leaf 257)))) (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281)))))) (.fork (.fork (.fork (.fork (.leaf 283) (.leaf 293)) (.fork (.leaf 307) (.fork (.leaf 311) (.leaf 313)))) (.fork (.fork (.leaf 317) (.leaf 331)) (.fork (.leaf 337) (.fork (.leaf 347) (.leaf 349))))) (.fork (.fork (.fork (.leaf 353) (.leaf 359)) (.fork (.leaf 367) (.fork (.leaf 373) (.leaf 379)))) (.fork (.fork (.leaf 383) (.leaf 389)) (.fork (.leaf 397) (.fork (.leaf 401) (.leaf 467))))))))

def check80 : Checked (test 80 16 branch80 = true) := ⟨by decide +kernel⟩

noncomputable def branch82 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.leaf 17)) (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))))) (.fork (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47)))) (.fork (.fork (.leaf 53) (.leaf 59)) (.fork (.leaf 61) (.fork (.leaf 67) (.leaf 71)))))) (.fork (.fork (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.fork (.leaf 89) (.leaf 97)))) (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113))))) (.fork (.fork (.fork (.leaf 127) (.leaf 131)) (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149)))) (.fork (.fork (.leaf 151) (.fork (.leaf 157) (.leaf 163))) (.fork (.leaf 167) (.fork (.leaf 173) (.leaf 179))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.fork (.leaf 197) (.leaf 199)))) (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.fork (.leaf 229) (.leaf 233))))) (.fork (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.fork (.leaf 257) (.leaf 263)))) (.fork (.fork (.leaf 269) (.leaf 271)) (.fork (.leaf 277) (.fork (.leaf 281) (.leaf 283)))))) (.fork (.fork (.fork (.fork (.leaf 293) (.leaf 307)) (.fork (.leaf 311) (.fork (.leaf 313) (.leaf 317)))) (.fork (.fork (.leaf 331) (.leaf 337)) (.fork (.leaf 347) (.fork (.leaf 349) (.leaf 353))))) (.fork (.fork (.fork (.leaf 359) (.leaf 367)) (.fork (.leaf 373) (.fork (.leaf 379) (.leaf 383)))) (.fork (.fork (.leaf 389) (.fork (.leaf 397) (.leaf 401))) (.fork (.leaf 409) (.fork (.leaf 419) (.leaf 503))))))))

def check82 : Checked (test 82 10 branch82 = true) := ⟨by decide +kernel⟩

noncomputable def branch84 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.leaf 17)) (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))))) (.fork (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47)))) (.fork (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61))) (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73)))))) (.fork (.fork (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.fork (.leaf 97) (.leaf 101)))) (.fork (.fork (.leaf 103) (.leaf 107)) (.fork (.leaf 109) (.fork (.leaf 113) (.leaf 127))))) (.fork (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151)))) (.fork (.fork (.leaf 157) (.fork (.leaf 163) (.leaf 167))) (.fork (.leaf 173) (.fork (.leaf 179) (.leaf 181))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 191) (.leaf 193)) (.fork (.leaf 197) (.fork (.leaf 199) (.leaf 211)))) (.fork (.fork (.leaf 223) (.leaf 227)) (.fork (.leaf 229) (.fork (.leaf 233) (.leaf 239))))) (.fork (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.fork (.leaf 263) (.leaf 269)))) (.fork (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281))) (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307)))))) (.fork (.fork (.fork (.fork (.leaf 311) (.leaf 313)) (.fork (.leaf 317) (.fork (.leaf 331) (.leaf 337)))) (.fork (.fork (.leaf 347) (.leaf 349)) (.fork (.leaf 353) (.fork (.leaf 359) (.leaf 367))))) (.fork (.fork (.fork (.leaf 373) (.leaf 379)) (.fork (.leaf 383) (.fork (.leaf 389) (.leaf 397)))) (.fork (.fork (.leaf 401) (.fork (.leaf 409) (.leaf 419))) (.fork (.leaf 421) (.fork (.leaf 431) (.leaf 877))))))))

def check84 : Checked (test 84 4 branch84 = true) := ⟨by decide +kernel⟩

noncomputable def branch86 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.leaf 17)) (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))))) (.fork (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47)))) (.fork (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61))) (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73)))))) (.fork (.fork (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.fork (.leaf 97) (.leaf 101)))) (.fork (.fork (.leaf 103) (.fork (.leaf 107) (.leaf 109))) (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131))))) (.fork (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.fork (.leaf 151) (.leaf 157)))) (.fork (.fork (.leaf 163) (.fork (.leaf 167) (.leaf 173))) (.fork (.leaf 179) (.fork (.leaf 181) (.leaf 191))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 193) (.leaf 197)) (.fork (.leaf 199) (.fork (.leaf 211) (.leaf 223)))) (.fork (.fork (.leaf 227) (.leaf 229)) (.fork (.leaf 233) (.fork (.leaf 239) (.leaf 241))))) (.fork (.fork (.fork (.leaf 251) (.leaf 257)) (.fork (.leaf 263) (.fork (.leaf 269) (.leaf 271)))) (.fork (.fork (.leaf 277) (.fork (.leaf 281) (.leaf 283))) (.fork (.leaf 293) (.fork (.leaf 307) (.leaf 311)))))) (.fork (.fork (.fork (.fork (.leaf 313) (.leaf 317)) (.fork (.leaf 331) (.fork (.leaf 337) (.leaf 347)))) (.fork (.fork (.leaf 349) (.fork (.leaf 353) (.leaf 359))) (.fork (.leaf 367) (.fork (.leaf 373) (.leaf 379))))) (.fork (.fork (.fork (.leaf 383) (.leaf 389)) (.fork (.leaf 397) (.fork (.leaf 401) (.leaf 409)))) (.fork (.fork (.leaf 419) (.fork (.leaf 421) (.leaf 431))) (.fork (.leaf 433) (.fork (.leaf 439) (.leaf 877))))))))

def check86 : Checked (test 86 6 branch86 = true) := ⟨by decide +kernel⟩

noncomputable def branch88 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.fork (.leaf 17) (.leaf 19))) (.fork (.leaf 23) (.fork (.leaf 29) (.leaf 31))))) (.fork (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53)))) (.fork (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67))) (.fork (.leaf 71) (.fork (.leaf 73) (.leaf 79)))))) (.fork (.fork (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103)))) (.fork (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113))) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))))) (.fork (.fork (.fork (.leaf 139) (.leaf 149)) (.fork (.leaf 151) (.fork (.leaf 157) (.leaf 163)))) (.fork (.fork (.leaf 167) (.fork (.leaf 173) (.leaf 179))) (.fork (.leaf 181) (.fork (.leaf 191) (.leaf 193))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 197) (.leaf 199)) (.fork (.leaf 211) (.fork (.leaf 223) (.leaf 227)))) (.fork (.fork (.leaf 229) (.fork (.leaf 233) (.leaf 239))) (.fork (.leaf 241) (.fork (.leaf 251) (.leaf 257))))) (.fork (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281)))) (.fork (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307))) (.fork (.leaf 311) (.fork (.leaf 313) (.leaf 317)))))) (.fork (.fork (.fork (.fork (.leaf 331) (.leaf 337)) (.fork (.leaf 347) (.fork (.leaf 349) (.leaf 353)))) (.fork (.fork (.leaf 359) (.fork (.leaf 367) (.leaf 373))) (.fork (.leaf 379) (.fork (.leaf 383) (.leaf 389))))) (.fork (.fork (.fork (.leaf 397) (.leaf 401)) (.fork (.leaf 409) (.fork (.leaf 419) (.leaf 421)))) (.fork (.fork (.leaf 431) (.fork (.leaf 433) (.leaf 439))) (.fork (.leaf 443) (.fork (.leaf 449) (.leaf 587))))))))

def check88 : Checked (test 88 80 branch88 = true) := ⟨by decide +kernel⟩

noncomputable def branch90 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.fork (.leaf 17) (.leaf 19))) (.fork (.leaf 23) (.fork (.leaf 29) (.leaf 31))))) (.fork (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53)))) (.fork (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67))) (.fork (.leaf 71) (.fork (.leaf 73) (.leaf 79)))))) (.fork (.fork (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103)))) (.fork (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113))) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))))) (.fork (.fork (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151))) (.fork (.leaf 157) (.fork (.leaf 163) (.leaf 167)))) (.fork (.fork (.leaf 173) (.fork (.leaf 179) (.leaf 181))) (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.fork (.leaf 227) (.leaf 229)))) (.fork (.fork (.leaf 233) (.fork (.leaf 239) (.leaf 241))) (.fork (.leaf 251) (.fork (.leaf 257) (.leaf 263))))) (.fork (.fork (.fork (.leaf 269) (.leaf 271)) (.fork (.leaf 277) (.fork (.leaf 281) (.leaf 283)))) (.fork (.fork (.leaf 293) (.fork (.leaf 307) (.leaf 311))) (.fork (.leaf 313) (.fork (.leaf 317) (.leaf 331)))))) (.fork (.fork (.fork (.fork (.leaf 337) (.leaf 347)) (.fork (.leaf 349) (.fork (.leaf 353) (.leaf 359)))) (.fork (.fork (.leaf 367) (.fork (.leaf 373) (.leaf 379))) (.fork (.leaf 383) (.fork (.leaf 389) (.leaf 397))))) (.fork (.fork (.fork (.leaf 401) (.fork (.leaf 409) (.leaf 419))) (.fork (.leaf 421) (.fork (.leaf 431) (.leaf 433)))) (.fork (.fork (.leaf 439) (.fork (.leaf 443) (.leaf 449))) (.fork (.leaf 457) (.fork (.leaf 461) (.leaf 769))))))))

def check90 : Checked (test 90 4 branch90 = true) := ⟨by decide +kernel⟩

noncomputable def branch92 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.fork (.leaf 17) (.leaf 19))) (.fork (.leaf 23) (.fork (.leaf 29) (.leaf 31))))) (.fork (.fork (.fork (.leaf 37) (.fork (.leaf 41) (.leaf 43))) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))) (.fork (.fork (.leaf 61) (.fork (.leaf 67) (.leaf 71))) (.fork (.leaf 73) (.fork (.leaf 79) (.leaf 83)))))) (.fork (.fork (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.fork (.leaf 103) (.leaf 107)))) (.fork (.fork (.leaf 109) (.fork (.leaf 113) (.leaf 127))) (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139))))) (.fork (.fork (.fork (.leaf 149) (.fork (.leaf 151) (.leaf 157))) (.fork (.leaf 163) (.fork (.leaf 167) (.leaf 173)))) (.fork (.fork (.leaf 179) (.fork (.leaf 181) (.leaf 191))) (.fork (.leaf 193) (.fork (.leaf 197) (.leaf 199))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.fork (.leaf 229) (.leaf 233)))) (.fork (.fork (.leaf 239) (.fork (.leaf 241) (.leaf 251))) (.fork (.leaf 257) (.fork (.leaf 263) (.leaf 269))))) (.fork (.fork (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281))) (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307)))) (.fork (.fork (.leaf 311) (.fork (.leaf 313) (.leaf 317))) (.fork (.leaf 331) (.fork (.leaf 337) (.leaf 347)))))) (.fork (.fork (.fork (.fork (.leaf 349) (.leaf 353)) (.fork (.leaf 359) (.fork (.leaf 367) (.leaf 373)))) (.fork (.fork (.leaf 379) (.fork (.leaf 383) (.leaf 389))) (.fork (.leaf 397) (.fork (.leaf 401) (.leaf 409))))) (.fork (.fork (.fork (.leaf 419) (.fork (.leaf 421) (.leaf 431))) (.fork (.leaf 433) (.fork (.leaf 439) (.leaf 443)))) (.fork (.fork (.leaf 449) (.fork (.leaf 457) (.leaf 461))) (.fork (.leaf 463) (.fork (.leaf 467) (.leaf 659))))))))

def check92 : Checked (test 92 24 branch92 = true) := ⟨by decide +kernel⟩

noncomputable def branch94 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.fork (.leaf 17) (.leaf 19))) (.fork (.leaf 23) (.fork (.leaf 29) (.leaf 31))))) (.fork (.fork (.fork (.leaf 37) (.fork (.leaf 41) (.leaf 43))) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))) (.fork (.fork (.leaf 61) (.fork (.leaf 67) (.leaf 71))) (.fork (.leaf 73) (.fork (.leaf 79) (.leaf 83)))))) (.fork (.fork (.fork (.fork (.leaf 89) (.fork (.leaf 97) (.leaf 101))) (.fork (.leaf 103) (.fork (.leaf 107) (.leaf 109)))) (.fork (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131))) (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149))))) (.fork (.fork (.fork (.leaf 151) (.fork (.leaf 157) (.leaf 163))) (.fork (.leaf 167) (.fork (.leaf 173) (.leaf 179)))) (.fork (.fork (.leaf 181) (.fork (.leaf 191) (.leaf 193))) (.fork (.leaf 197) (.fork (.leaf 199) (.leaf 211))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 223) (.leaf 227)) (.fork (.leaf 229) (.fork (.leaf 233) (.leaf 239)))) (.fork (.fork (.leaf 241) (.fork (.leaf 251) (.leaf 257))) (.fork (.leaf 263) (.fork (.leaf 269) (.leaf 271))))) (.fork (.fork (.fork (.leaf 277) (.fork (.leaf 281) (.leaf 283))) (.fork (.leaf 293) (.fork (.leaf 307) (.leaf 311)))) (.fork (.fork (.leaf 313) (.fork (.leaf 317) (.leaf 331))) (.fork (.leaf 337) (.fork (.leaf 347) (.leaf 349)))))) (.fork (.fork (.fork (.fork (.leaf 353) (.fork (.leaf 359) (.leaf 367))) (.fork (.leaf 373) (.fork (.leaf 379) (.leaf 383)))) (.fork (.fork (.leaf 389) (.fork (.leaf 397) (.leaf 401))) (.fork (.leaf 409) (.fork (.leaf 419) (.leaf 421))))) (.fork (.fork (.fork (.leaf 431) (.fork (.leaf 433) (.leaf 439))) (.fork (.leaf 443) (.fork (.leaf 449) (.leaf 457)))) (.fork (.fork (.leaf 461) (.fork (.leaf 463) (.leaf 467))) (.fork (.leaf 479) (.fork (.leaf 487) (.leaf 503))))))))

def check94 : Checked (test 94 6 branch94 = true) := ⟨by decide +kernel⟩

noncomputable def branch96 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.leaf 29) (.fork (.leaf 31) (.leaf 37))))) (.fork (.fork (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47))) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))) (.fork (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73))) (.fork (.leaf 79) (.fork (.leaf 83) (.leaf 89)))))) (.fork (.fork (.fork (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))) (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113)))) (.fork (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))) (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151))))) (.fork (.fork (.fork (.leaf 157) (.fork (.leaf 163) (.leaf 167))) (.fork (.leaf 173) (.fork (.leaf 179) (.leaf 181)))) (.fork (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))) (.fork (.leaf 199) (.fork (.leaf 211) (.leaf 223))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 227) (.fork (.leaf 229) (.leaf 233))) (.fork (.leaf 239) (.fork (.leaf 241) (.leaf 251)))) (.fork (.fork (.leaf 257) (.fork (.leaf 263) (.leaf 269))) (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281))))) (.fork (.fork (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307))) (.fork (.leaf 311) (.fork (.leaf 313) (.leaf 317)))) (.fork (.fork (.leaf 331) (.fork (.leaf 337) (.leaf 347))) (.fork (.leaf 349) (.fork (.leaf 353) (.leaf 359)))))) (.fork (.fork (.fork (.fork (.leaf 367) (.fork (.leaf 373) (.leaf 379))) (.fork (.leaf 383) (.fork (.leaf 389) (.leaf 397)))) (.fork (.fork (.leaf 401) (.fork (.leaf 409) (.leaf 419))) (.fork (.leaf 421) (.fork (.leaf 431) (.leaf 433))))) (.fork (.fork (.fork (.leaf 439) (.fork (.leaf 443) (.leaf 449))) (.fork (.leaf 457) (.fork (.leaf 461) (.leaf 463)))) (.fork (.fork (.leaf 467) (.fork (.leaf 479) (.leaf 487))) (.fork (.leaf 491) (.fork (.leaf 499) (.leaf 509))))))))

def check96 : Checked (test 96 10 branch96 = true) := ⟨by decide +kernel⟩

noncomputable def branch98 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.leaf 29) (.fork (.leaf 31) (.leaf 37))))) (.fork (.fork (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47))) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))) (.fork (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73))) (.fork (.leaf 79) (.fork (.leaf 83) (.leaf 89)))))) (.fork (.fork (.fork (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))) (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113)))) (.fork (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))) (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151))))) (.fork (.fork (.fork (.leaf 157) (.fork (.leaf 163) (.leaf 167))) (.fork (.leaf 173) (.fork (.leaf 179) (.leaf 181)))) (.fork (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))) (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 229) (.fork (.leaf 233) (.leaf 239))) (.fork (.leaf 241) (.fork (.leaf 251) (.leaf 257)))) (.fork (.fork (.leaf 263) (.fork (.leaf 269) (.leaf 271))) (.fork (.leaf 277) (.fork (.leaf 281) (.leaf 283))))) (.fork (.fork (.fork (.leaf 293) (.fork (.leaf 307) (.leaf 311))) (.fork (.leaf 313) (.fork (.leaf 317) (.leaf 331)))) (.fork (.fork (.leaf 337) (.fork (.leaf 347) (.leaf 349))) (.fork (.leaf 353) (.fork (.leaf 359) (.leaf 367)))))) (.fork (.fork (.fork (.fork (.leaf 373) (.fork (.leaf 379) (.leaf 383))) (.fork (.leaf 389) (.fork (.leaf 397) (.leaf 401)))) (.fork (.fork (.leaf 409) (.fork (.leaf 419) (.leaf 421))) (.fork (.leaf 431) (.fork (.leaf 433) (.leaf 439))))) (.fork (.fork (.fork (.leaf 443) (.fork (.leaf 449) (.leaf 457))) (.fork (.leaf 461) (.fork (.leaf 463) (.leaf 467)))) (.fork (.fork (.leaf 479) (.fork (.leaf 487) (.leaf 491))) (.fork (.fork (.leaf 499) (.leaf 503)) (.fork (.leaf 509) (.leaf 673))))))))

def check98 : Checked (test 98 8 branch98 = true) := ⟨by decide +kernel⟩

noncomputable def branch100 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.leaf 29) (.fork (.leaf 31) (.leaf 37))))) (.fork (.fork (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47))) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))) (.fork (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97)))))) (.fork (.fork (.fork (.fork (.leaf 101) (.fork (.leaf 103) (.leaf 107))) (.fork (.leaf 109) (.fork (.leaf 113) (.leaf 127)))) (.fork (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139))) (.fork (.leaf 149) (.fork (.leaf 151) (.leaf 157))))) (.fork (.fork (.fork (.leaf 163) (.fork (.leaf 167) (.leaf 173))) (.fork (.leaf 179) (.fork (.leaf 181) (.leaf 191)))) (.fork (.fork (.leaf 193) (.fork (.leaf 197) (.leaf 199))) (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.leaf 229))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 233) (.fork (.leaf 239) (.leaf 241))) (.fork (.leaf 251) (.fork (.leaf 257) (.leaf 263)))) (.fork (.fork (.leaf 269) (.fork (.leaf 271) (.leaf 277))) (.fork (.leaf 281) (.fork (.leaf 283) (.leaf 293))))) (.fork (.fork (.fork (.leaf 307) (.fork (.leaf 311) (.leaf 313))) (.fork (.leaf 317) (.fork (.leaf 331) (.leaf 337)))) (.fork (.fork (.leaf 347) (.fork (.leaf 349) (.leaf 353))) (.fork (.fork (.leaf 359) (.leaf 367)) (.fork (.leaf 373) (.leaf 379)))))) (.fork (.fork (.fork (.fork (.leaf 383) (.fork (.leaf 389) (.leaf 397))) (.fork (.leaf 401) (.fork (.leaf 409) (.leaf 419)))) (.fork (.fork (.leaf 421) (.fork (.leaf 431) (.leaf 433))) (.fork (.leaf 439) (.fork (.leaf 443) (.leaf 449))))) (.fork (.fork (.fork (.leaf 457) (.fork (.leaf 461) (.leaf 463))) (.fork (.leaf 467) (.fork (.leaf 479) (.leaf 487)))) (.fork (.fork (.leaf 491) (.fork (.leaf 499) (.leaf 503))) (.fork (.fork (.leaf 509) (.leaf 521)) (.fork (.leaf 523) (.leaf 887))))))))

def check100 : Checked (test 100 70 branch100 = true) := ⟨by decide +kernel⟩

noncomputable def branch102 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.leaf 29) (.fork (.leaf 31) (.leaf 37))))) (.fork (.fork (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47))) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))) (.fork (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97)))))) (.fork (.fork (.fork (.fork (.leaf 101) (.fork (.leaf 103) (.leaf 107))) (.fork (.leaf 109) (.fork (.leaf 113) (.leaf 127)))) (.fork (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139))) (.fork (.fork (.leaf 149) (.leaf 151)) (.fork (.leaf 157) (.leaf 163))))) (.fork (.fork (.fork (.leaf 167) (.fork (.leaf 173) (.leaf 179))) (.fork (.leaf 181) (.fork (.leaf 191) (.leaf 193)))) (.fork (.fork (.leaf 197) (.fork (.leaf 199) (.leaf 211))) (.fork (.fork (.leaf 223) (.leaf 227)) (.fork (.leaf 229) (.leaf 233))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 239) (.fork (.leaf 241) (.leaf 251))) (.fork (.leaf 257) (.fork (.leaf 263) (.leaf 269)))) (.fork (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281))) (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307))))) (.fork (.fork (.fork (.leaf 311) (.fork (.leaf 313) (.leaf 317))) (.fork (.leaf 331) (.fork (.leaf 337) (.leaf 347)))) (.fork (.fork (.leaf 349) (.fork (.leaf 353) (.leaf 359))) (.fork (.fork (.leaf 367) (.leaf 373)) (.fork (.leaf 379) (.leaf 383)))))) (.fork (.fork (.fork (.fork (.leaf 389) (.fork (.leaf 397) (.leaf 401))) (.fork (.leaf 409) (.fork (.leaf 419) (.leaf 421)))) (.fork (.fork (.leaf 431) (.fork (.leaf 433) (.leaf 439))) (.fork (.fork (.leaf 443) (.leaf 449)) (.fork (.leaf 457) (.leaf 461))))) (.fork (.fork (.fork (.leaf 463) (.fork (.leaf 467) (.leaf 479))) (.fork (.leaf 487) (.fork (.leaf 491) (.leaf 499)))) (.fork (.fork (.leaf 503) (.fork (.leaf 509) (.leaf 521))) (.fork (.fork (.leaf 523) (.leaf 541)) (.fork (.leaf 547) (.leaf 821))))))))

def check102 : Checked (test 102 26 branch102 = true) := ⟨by decide +kernel⟩

noncomputable def branch104 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))))) (.fork (.fork (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53))) (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67)))) (.fork (.fork (.leaf 71) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.leaf 101)))))) (.fork (.fork (.fork (.fork (.leaf 103) (.fork (.leaf 107) (.leaf 109))) (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131)))) (.fork (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149))) (.fork (.fork (.leaf 151) (.leaf 157)) (.fork (.leaf 163) (.leaf 167))))) (.fork (.fork (.fork (.leaf 173) (.fork (.leaf 179) (.leaf 181))) (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197)))) (.fork (.fork (.leaf 199) (.fork (.leaf 211) (.leaf 223))) (.fork (.fork (.leaf 227) (.leaf 229)) (.fork (.leaf 233) (.leaf 239))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 241) (.fork (.leaf 251) (.leaf 257))) (.fork (.leaf 263) (.fork (.leaf 269) (.leaf 271)))) (.fork (.fork (.leaf 277) (.fork (.leaf 281) (.leaf 283))) (.fork (.fork (.leaf 293) (.leaf 307)) (.fork (.leaf 311) (.leaf 313))))) (.fork (.fork (.fork (.leaf 317) (.fork (.leaf 331) (.leaf 337))) (.fork (.leaf 347) (.fork (.leaf 349) (.leaf 353)))) (.fork (.fork (.leaf 359) (.fork (.leaf 367) (.leaf 373))) (.fork (.fork (.leaf 379) (.leaf 383)) (.fork (.leaf 389) (.leaf 397)))))) (.fork (.fork (.fork (.fork (.leaf 401) (.fork (.leaf 409) (.leaf 419))) (.fork (.leaf 421) (.fork (.leaf 431) (.leaf 433)))) (.fork (.fork (.leaf 439) (.fork (.leaf 443) (.leaf 449))) (.fork (.fork (.leaf 457) (.leaf 461)) (.fork (.leaf 463) (.leaf 467))))) (.fork (.fork (.fork (.leaf 479) (.fork (.leaf 487) (.leaf 491))) (.fork (.leaf 499) (.fork (.leaf 503) (.leaf 509)))) (.fork (.fork (.leaf 521) (.fork (.leaf 523) (.leaf 541))) (.fork (.fork (.leaf 547) (.leaf 557)) (.fork (.leaf 563) (.leaf 577))))))))

def check104 : Checked (test 104 124 branch104 = true) := ⟨by decide +kernel⟩

noncomputable def branch106 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))))) (.fork (.fork (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53))) (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67)))) (.fork (.fork (.leaf 71) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.leaf 101)))))) (.fork (.fork (.fork (.fork (.leaf 103) (.fork (.leaf 107) (.leaf 109))) (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131)))) (.fork (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149))) (.fork (.fork (.leaf 151) (.leaf 157)) (.fork (.leaf 163) (.leaf 167))))) (.fork (.fork (.fork (.leaf 173) (.fork (.leaf 179) (.leaf 181))) (.fork (.fork (.leaf 191) (.leaf 193)) (.fork (.leaf 197) (.leaf 199)))) (.fork (.fork (.leaf 211) (.fork (.leaf 223) (.leaf 227))) (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.leaf 241))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 251) (.fork (.leaf 257) (.leaf 263))) (.fork (.leaf 269) (.fork (.leaf 271) (.leaf 277)))) (.fork (.fork (.leaf 281) (.fork (.leaf 283) (.leaf 293))) (.fork (.fork (.leaf 307) (.leaf 311)) (.fork (.leaf 313) (.leaf 317))))) (.fork (.fork (.fork (.leaf 331) (.fork (.leaf 337) (.leaf 347))) (.fork (.leaf 349) (.fork (.leaf 353) (.leaf 359)))) (.fork (.fork (.leaf 367) (.fork (.leaf 373) (.leaf 379))) (.fork (.fork (.leaf 383) (.leaf 389)) (.fork (.leaf 397) (.leaf 401)))))) (.fork (.fork (.fork (.fork (.leaf 409) (.fork (.leaf 419) (.leaf 421))) (.fork (.leaf 431) (.fork (.leaf 433) (.leaf 439)))) (.fork (.fork (.leaf 443) (.fork (.leaf 449) (.leaf 457))) (.fork (.fork (.leaf 461) (.leaf 463)) (.fork (.leaf 467) (.leaf 479))))) (.fork (.fork (.fork (.leaf 487) (.fork (.leaf 491) (.leaf 499))) (.fork (.fork (.leaf 503) (.leaf 509)) (.fork (.leaf 521) (.leaf 523)))) (.fork (.fork (.leaf 541) (.fork (.leaf 547) (.leaf 557))) (.fork (.fork (.leaf 563) (.leaf 569)) (.fork (.leaf 571) (.leaf 797))))))))

def check106 : Checked (test 106 56 branch106 = true) := ⟨by decide +kernel⟩

noncomputable def branch108 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))))) (.fork (.fork (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53))) (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71)))) (.fork (.fork (.leaf 73) (.fork (.leaf 79) (.leaf 83))) (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.leaf 103)))))) (.fork (.fork (.fork (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113))) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137)))) (.fork (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151))) (.fork (.fork (.leaf 157) (.leaf 163)) (.fork (.leaf 167) (.leaf 173))))) (.fork (.fork (.fork (.leaf 179) (.fork (.leaf 181) (.leaf 191))) (.fork (.fork (.leaf 193) (.leaf 197)) (.fork (.leaf 199) (.leaf 211)))) (.fork (.fork (.leaf 223) (.fork (.leaf 227) (.leaf 229))) (.fork (.fork (.leaf 233) (.leaf 239)) (.fork (.leaf 241) (.leaf 251))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 257) (.fork (.leaf 263) (.leaf 269))) (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281)))) (.fork (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307))) (.fork (.fork (.leaf 311) (.leaf 313)) (.fork (.leaf 317) (.leaf 331))))) (.fork (.fork (.fork (.leaf 337) (.fork (.leaf 347) (.leaf 349))) (.fork (.fork (.leaf 353) (.leaf 359)) (.fork (.leaf 367) (.leaf 373)))) (.fork (.fork (.leaf 379) (.fork (.leaf 383) (.leaf 389))) (.fork (.fork (.leaf 397) (.leaf 401)) (.fork (.leaf 409) (.leaf 419)))))) (.fork (.fork (.fork (.fork (.leaf 421) (.fork (.leaf 431) (.leaf 433))) (.fork (.leaf 439) (.fork (.leaf 443) (.leaf 449)))) (.fork (.fork (.leaf 457) (.fork (.leaf 461) (.leaf 463))) (.fork (.fork (.leaf 467) (.leaf 479)) (.fork (.leaf 487) (.leaf 491))))) (.fork (.fork (.fork (.leaf 499) (.fork (.leaf 503) (.leaf 509))) (.fork (.fork (.leaf 521) (.leaf 523)) (.fork (.leaf 541) (.leaf 547)))) (.fork (.fork (.leaf 557) (.fork (.leaf 563) (.leaf 569))) (.fork (.fork (.leaf 571) (.leaf 577)) (.fork (.leaf 587) (.leaf 919))))))))

def check108 : Checked (test 108 24 branch108 = true) := ⟨by decide +kernel⟩

noncomputable def branch110 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))))) (.fork (.fork (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53))) (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71)))) (.fork (.fork (.leaf 73) (.fork (.leaf 79) (.leaf 83))) (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.leaf 103)))))) (.fork (.fork (.fork (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113))) (.fork (.fork (.leaf 127) (.leaf 131)) (.fork (.leaf 137) (.leaf 139)))) (.fork (.fork (.leaf 149) (.fork (.leaf 151) (.leaf 157))) (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179))))) (.fork (.fork (.fork (.leaf 181) (.fork (.leaf 191) (.leaf 193))) (.fork (.fork (.leaf 197) (.leaf 199)) (.fork (.leaf 211) (.leaf 223)))) (.fork (.fork (.leaf 227) (.fork (.leaf 229) (.leaf 233))) (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.leaf 257))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 263) (.fork (.leaf 269) (.leaf 271))) (.fork (.leaf 277) (.fork (.leaf 281) (.leaf 283)))) (.fork (.fork (.leaf 293) (.fork (.leaf 307) (.leaf 311))) (.fork (.fork (.leaf 313) (.leaf 317)) (.fork (.leaf 331) (.leaf 337))))) (.fork (.fork (.fork (.leaf 347) (.fork (.leaf 349) (.leaf 353))) (.fork (.fork (.leaf 359) (.leaf 367)) (.fork (.leaf 373) (.leaf 379)))) (.fork (.fork (.leaf 383) (.fork (.leaf 389) (.leaf 397))) (.fork (.fork (.leaf 401) (.leaf 409)) (.fork (.leaf 419) (.leaf 421)))))) (.fork (.fork (.fork (.fork (.leaf 431) (.fork (.leaf 433) (.leaf 439))) (.fork (.fork (.leaf 443) (.leaf 449)) (.fork (.leaf 457) (.leaf 461)))) (.fork (.fork (.leaf 463) (.fork (.leaf 467) (.leaf 479))) (.fork (.fork (.leaf 487) (.leaf 491)) (.fork (.leaf 499) (.leaf 503))))) (.fork (.fork (.fork (.leaf 509) (.fork (.leaf 521) (.leaf 523))) (.fork (.fork (.leaf 541) (.leaf 547)) (.fork (.leaf 557) (.leaf 563)))) (.fork (.fork (.leaf 569) (.fork (.leaf 571) (.leaf 577))) (.fork (.fork (.leaf 587) (.leaf 593)) (.fork (.leaf 599) (.leaf 857))))))))

def check110 : Checked (test 110 6 branch110 = true) := ⟨by decide +kernel⟩

noncomputable def branch112 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))) (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.leaf 43))))) (.fork (.fork (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59))) (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73)))) (.fork (.fork (.leaf 79) (.fork (.leaf 83) (.leaf 89))) (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107)))))) (.fork (.fork (.fork (.fork (.leaf 109) (.fork (.leaf 113) (.leaf 127))) (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.leaf 149)))) (.fork (.fork (.leaf 151) (.fork (.leaf 157) (.leaf 163))) (.fork (.fork (.leaf 167) (.leaf 173)) (.fork (.leaf 179) (.leaf 181))))) (.fork (.fork (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))) (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227)))) (.fork (.fork (.leaf 229) (.fork (.leaf 233) (.leaf 239))) (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.leaf 263))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 269) (.fork (.leaf 271) (.leaf 277))) (.fork (.fork (.leaf 281) (.leaf 283)) (.fork (.leaf 293) (.leaf 307)))) (.fork (.fork (.leaf 311) (.fork (.leaf 313) (.leaf 317))) (.fork (.fork (.leaf 331) (.leaf 337)) (.fork (.leaf 347) (.leaf 349))))) (.fork (.fork (.fork (.leaf 353) (.fork (.leaf 359) (.leaf 367))) (.fork (.fork (.leaf 373) (.leaf 379)) (.fork (.leaf 383) (.leaf 389)))) (.fork (.fork (.leaf 397) (.fork (.leaf 401) (.leaf 409))) (.fork (.fork (.leaf 419) (.leaf 421)) (.fork (.leaf 431) (.leaf 433)))))) (.fork (.fork (.fork (.fork (.leaf 439) (.fork (.leaf 443) (.leaf 449))) (.fork (.fork (.leaf 457) (.leaf 461)) (.fork (.leaf 463) (.leaf 467)))) (.fork (.fork (.leaf 479) (.fork (.leaf 487) (.leaf 491))) (.fork (.fork (.leaf 499) (.leaf 503)) (.fork (.leaf 509) (.leaf 521))))) (.fork (.fork (.fork (.leaf 523) (.fork (.leaf 541) (.leaf 547))) (.fork (.fork (.leaf 557) (.leaf 563)) (.fork (.leaf 569) (.leaf 571)))) (.fork (.fork (.leaf 577) (.fork (.leaf 587) (.leaf 593))) (.fork (.fork (.leaf 599) (.leaf 601)) (.fork (.leaf 607) (.leaf 797))))))))

def check112 : Checked (test 112 54 branch112 = true) := ⟨by decide +kernel⟩

noncomputable def branch114 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))) (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.leaf 43))))) (.fork (.fork (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59))) (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73)))) (.fork (.fork (.leaf 79) (.fork (.leaf 83) (.leaf 89))) (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107)))))) (.fork (.fork (.fork (.fork (.leaf 109) (.fork (.leaf 113) (.leaf 127))) (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.leaf 149)))) (.fork (.fork (.leaf 151) (.fork (.leaf 157) (.leaf 163))) (.fork (.fork (.leaf 167) (.leaf 173)) (.fork (.leaf 179) (.leaf 181))))) (.fork (.fork (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))) (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227)))) (.fork (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.leaf 241))) (.fork (.fork (.leaf 251) (.leaf 257)) (.fork (.leaf 263) (.leaf 269))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281))) (.fork (.fork (.leaf 283) (.leaf 293)) (.fork (.leaf 307) (.leaf 311)))) (.fork (.fork (.leaf 313) (.fork (.leaf 317) (.leaf 331))) (.fork (.fork (.leaf 337) (.leaf 347)) (.fork (.leaf 349) (.leaf 353))))) (.fork (.fork (.fork (.leaf 359) (.fork (.leaf 367) (.leaf 373))) (.fork (.fork (.leaf 379) (.leaf 383)) (.fork (.leaf 389) (.leaf 397)))) (.fork (.fork (.leaf 401) (.fork (.leaf 409) (.leaf 419))) (.fork (.fork (.leaf 421) (.leaf 431)) (.fork (.leaf 433) (.leaf 439)))))) (.fork (.fork (.fork (.fork (.leaf 443) (.fork (.leaf 449) (.leaf 457))) (.fork (.fork (.leaf 461) (.leaf 463)) (.fork (.leaf 467) (.leaf 479)))) (.fork (.fork (.leaf 487) (.fork (.leaf 491) (.leaf 499))) (.fork (.fork (.leaf 503) (.leaf 509)) (.fork (.leaf 521) (.leaf 523))))) (.fork (.fork (.fork (.leaf 541) (.fork (.leaf 547) (.leaf 557))) (.fork (.fork (.leaf 563) (.leaf 569)) (.fork (.leaf 571) (.leaf 577)))) (.fork (.fork (.fork (.leaf 587) (.leaf 593)) (.fork (.leaf 599) (.leaf 601))) (.fork (.fork (.leaf 607) (.leaf 613)) (.fork (.leaf 617) (.leaf 761))))))))

def check114 : Checked (test 114 22 branch114 = true) := ⟨by decide +kernel⟩

noncomputable def branch116 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))) (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.leaf 43))))) (.fork (.fork (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59))) (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73)))) (.fork (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97))) (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.leaf 109)))))) (.fork (.fork (.fork (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131))) (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.leaf 151)))) (.fork (.fork (.leaf 157) (.fork (.leaf 163) (.leaf 167))) (.fork (.fork (.leaf 173) (.leaf 179)) (.fork (.leaf 181) (.leaf 191))))) (.fork (.fork (.fork (.leaf 193) (.fork (.leaf 197) (.leaf 199))) (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.leaf 229)))) (.fork (.fork (.fork (.leaf 233) (.leaf 239)) (.fork (.leaf 241) (.leaf 251))) (.fork (.fork (.leaf 257) (.leaf 263)) (.fork (.leaf 269) (.leaf 271))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 277) (.fork (.leaf 281) (.leaf 283))) (.fork (.fork (.leaf 293) (.leaf 307)) (.fork (.leaf 311) (.leaf 313)))) (.fork (.fork (.leaf 317) (.fork (.leaf 331) (.leaf 337))) (.fork (.fork (.leaf 347) (.leaf 349)) (.fork (.leaf 353) (.leaf 359))))) (.fork (.fork (.fork (.leaf 367) (.fork (.leaf 373) (.leaf 379))) (.fork (.fork (.leaf 383) (.leaf 389)) (.fork (.leaf 397) (.leaf 401)))) (.fork (.fork (.fork (.leaf 409) (.leaf 419)) (.fork (.leaf 421) (.leaf 431))) (.fork (.fork (.leaf 433) (.leaf 439)) (.fork (.leaf 443) (.leaf 449)))))) (.fork (.fork (.fork (.fork (.leaf 457) (.fork (.leaf 461) (.leaf 463))) (.fork (.fork (.leaf 467) (.leaf 479)) (.fork (.leaf 487) (.leaf 491)))) (.fork (.fork (.leaf 499) (.fork (.leaf 503) (.leaf 509))) (.fork (.fork (.leaf 521) (.leaf 523)) (.fork (.leaf 541) (.leaf 547))))) (.fork (.fork (.fork (.leaf 557) (.fork (.leaf 563) (.leaf 569))) (.fork (.fork (.leaf 571) (.leaf 577)) (.fork (.leaf 587) (.leaf 593)))) (.fork (.fork (.fork (.leaf 599) (.leaf 601)) (.fork (.leaf 607) (.leaf 613))) (.fork (.fork (.leaf 617) (.leaf 619)) (.fork (.leaf 631) (.leaf 907))))))))

def check116 : Checked (test 116 6 branch116 = true) := ⟨by decide +kernel⟩

noncomputable def branch118 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))) (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.leaf 43))))) (.fork (.fork (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59))) (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73)))) (.fork (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97))) (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.leaf 109)))))) (.fork (.fork (.fork (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131))) (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.leaf 151)))) (.fork (.fork (.fork (.leaf 157) (.leaf 163)) (.fork (.leaf 167) (.leaf 173))) (.fork (.fork (.leaf 179) (.leaf 181)) (.fork (.leaf 191) (.leaf 193))))) (.fork (.fork (.fork (.leaf 197) (.fork (.leaf 199) (.leaf 211))) (.fork (.fork (.leaf 223) (.leaf 227)) (.fork (.leaf 229) (.leaf 233)))) (.fork (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.leaf 257))) (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.leaf 277))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 281) (.fork (.leaf 283) (.leaf 293))) (.fork (.fork (.leaf 307) (.leaf 311)) (.fork (.leaf 313) (.leaf 317)))) (.fork (.fork (.leaf 331) (.fork (.leaf 337) (.leaf 347))) (.fork (.fork (.leaf 349) (.leaf 353)) (.fork (.leaf 359) (.leaf 367))))) (.fork (.fork (.fork (.leaf 373) (.fork (.leaf 379) (.leaf 383))) (.fork (.fork (.leaf 389) (.leaf 397)) (.fork (.leaf 401) (.leaf 409)))) (.fork (.fork (.fork (.leaf 419) (.leaf 421)) (.fork (.leaf 431) (.leaf 433))) (.fork (.fork (.leaf 439) (.leaf 443)) (.fork (.leaf 449) (.leaf 457)))))) (.fork (.fork (.fork (.fork (.leaf 461) (.fork (.leaf 463) (.leaf 467))) (.fork (.fork (.leaf 479) (.leaf 487)) (.fork (.leaf 491) (.leaf 499)))) (.fork (.fork (.fork (.leaf 503) (.leaf 509)) (.fork (.leaf 521) (.leaf 523))) (.fork (.fork (.leaf 541) (.leaf 547)) (.fork (.leaf 557) (.leaf 563))))) (.fork (.fork (.fork (.leaf 569) (.fork (.leaf 571) (.leaf 577))) (.fork (.fork (.leaf 587) (.leaf 593)) (.fork (.leaf 599) (.leaf 601)))) (.fork (.fork (.fork (.leaf 607) (.leaf 613)) (.fork (.leaf 617) (.leaf 619))) (.fork (.fork (.leaf 631) (.leaf 641)) (.fork (.leaf 643) (.leaf 1109))))))))

def check118 : Checked (test 118 58 branch118 = true) := ⟨by decide +kernel⟩

noncomputable def branch120 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.fork (.leaf 19) (.leaf 23)) (.fork (.leaf 29) (.leaf 31))) (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.leaf 47))))) (.fork (.fork (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61))) (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79)))) (.fork (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.leaf 101))) (.fork (.fork (.leaf 103) (.leaf 107)) (.fork (.leaf 109) (.leaf 113)))))) (.fork (.fork (.fork (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))) (.fork (.fork (.leaf 139) (.leaf 149)) (.fork (.leaf 151) (.leaf 157)))) (.fork (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179))) (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.leaf 197))))) (.fork (.fork (.fork (.leaf 199) (.fork (.leaf 211) (.leaf 223))) (.fork (.fork (.leaf 227) (.leaf 229)) (.fork (.leaf 233) (.leaf 239)))) (.fork (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.leaf 263))) (.fork (.fork (.leaf 269) (.leaf 271)) (.fork (.leaf 277) (.leaf 281))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307))) (.fork (.fork (.leaf 311) (.leaf 313)) (.fork (.leaf 317) (.leaf 331)))) (.fork (.fork (.fork (.leaf 337) (.leaf 347)) (.fork (.leaf 349) (.leaf 353))) (.fork (.fork (.leaf 359) (.leaf 367)) (.fork (.leaf 373) (.leaf 379))))) (.fork (.fork (.fork (.leaf 383) (.fork (.leaf 389) (.leaf 397))) (.fork (.fork (.leaf 401) (.leaf 409)) (.fork (.leaf 419) (.leaf 421)))) (.fork (.fork (.fork (.leaf 431) (.leaf 433)) (.fork (.leaf 439) (.leaf 443))) (.fork (.fork (.leaf 449) (.leaf 457)) (.fork (.leaf 461) (.leaf 463)))))) (.fork (.fork (.fork (.fork (.leaf 467) (.fork (.leaf 479) (.leaf 487))) (.fork (.fork (.leaf 491) (.leaf 499)) (.fork (.leaf 503) (.leaf 509)))) (.fork (.fork (.fork (.leaf 521) (.leaf 523)) (.fork (.leaf 541) (.leaf 547))) (.fork (.fork (.leaf 557) (.leaf 563)) (.fork (.leaf 569) (.leaf 571))))) (.fork (.fork (.fork (.leaf 577) (.fork (.leaf 587) (.leaf 593))) (.fork (.fork (.leaf 599) (.leaf 601)) (.fork (.leaf 607) (.leaf 613)))) (.fork (.fork (.fork (.leaf 617) (.leaf 619)) (.fork (.leaf 631) (.leaf 641))) (.fork (.fork (.leaf 643) (.leaf 647)) (.fork (.leaf 653) (.leaf 1901))))))))

def check120 : Checked (test 120 76 branch120 = true) := ⟨by decide +kernel⟩

noncomputable def branch122 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.fork (.leaf 19) (.leaf 23)) (.fork (.leaf 29) (.leaf 31))) (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.leaf 47))))) (.fork (.fork (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61))) (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79)))) (.fork (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.leaf 101))) (.fork (.fork (.leaf 103) (.leaf 107)) (.fork (.leaf 109) (.leaf 113)))))) (.fork (.fork (.fork (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))) (.fork (.fork (.leaf 139) (.leaf 149)) (.fork (.leaf 151) (.leaf 157)))) (.fork (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179))) (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.leaf 197))))) (.fork (.fork (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227))) (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.leaf 241)))) (.fork (.fork (.fork (.leaf 251) (.leaf 257)) (.fork (.leaf 263) (.leaf 269))) (.fork (.fork (.leaf 271) (.leaf 277)) (.fork (.leaf 281) (.leaf 283))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 293) (.fork (.leaf 307) (.leaf 311))) (.fork (.fork (.leaf 313) (.leaf 317)) (.fork (.leaf 331) (.leaf 337)))) (.fork (.fork (.fork (.leaf 347) (.leaf 349)) (.fork (.leaf 353) (.leaf 359))) (.fork (.fork (.leaf 367) (.leaf 373)) (.fork (.leaf 379) (.leaf 383))))) (.fork (.fork (.fork (.leaf 389) (.fork (.leaf 397) (.leaf 401))) (.fork (.fork (.leaf 409) (.leaf 419)) (.fork (.leaf 421) (.leaf 431)))) (.fork (.fork (.fork (.leaf 433) (.leaf 439)) (.fork (.leaf 443) (.leaf 449))) (.fork (.fork (.leaf 457) (.leaf 461)) (.fork (.leaf 463) (.leaf 467)))))) (.fork (.fork (.fork (.fork (.leaf 479) (.fork (.leaf 487) (.leaf 491))) (.fork (.fork (.leaf 499) (.leaf 503)) (.fork (.leaf 509) (.leaf 521)))) (.fork (.fork (.fork (.leaf 523) (.leaf 541)) (.fork (.leaf 547) (.leaf 557))) (.fork (.fork (.leaf 563) (.leaf 569)) (.fork (.leaf 571) (.leaf 577))))) (.fork (.fork (.fork (.fork (.leaf 587) (.leaf 593)) (.fork (.leaf 599) (.leaf 601))) (.fork (.fork (.leaf 607) (.leaf 613)) (.fork (.leaf 617) (.leaf 619)))) (.fork (.fork (.fork (.leaf 631) (.leaf 641)) (.fork (.leaf 643) (.leaf 647))) (.fork (.fork (.leaf 653) (.leaf 659)) (.fork (.leaf 661) (.leaf 941))))))))

def check122 : Checked (test 122 8 branch122 = true) := ⟨by decide +kernel⟩

noncomputable def branch124 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.fork (.leaf 19) (.leaf 23)) (.fork (.leaf 29) (.leaf 31))) (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.leaf 47))))) (.fork (.fork (.fork (.fork (.leaf 53) (.leaf 59)) (.fork (.leaf 61) (.leaf 67))) (.fork (.fork (.leaf 71) (.leaf 73)) (.fork (.leaf 79) (.leaf 83)))) (.fork (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.leaf 103))) (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.leaf 127)))))) (.fork (.fork (.fork (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139))) (.fork (.fork (.leaf 149) (.leaf 151)) (.fork (.leaf 157) (.leaf 163)))) (.fork (.fork (.fork (.leaf 167) (.leaf 173)) (.fork (.leaf 179) (.leaf 181))) (.fork (.fork (.leaf 191) (.leaf 193)) (.fork (.leaf 197) (.leaf 199))))) (.fork (.fork (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.leaf 229))) (.fork (.fork (.leaf 233) (.leaf 239)) (.fork (.leaf 241) (.leaf 251)))) (.fork (.fork (.fork (.leaf 257) (.leaf 263)) (.fork (.leaf 269) (.leaf 271))) (.fork (.fork (.leaf 277) (.leaf 281)) (.fork (.leaf 283) (.leaf 293))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 307) (.fork (.leaf 311) (.leaf 313))) (.fork (.fork (.leaf 317) (.leaf 331)) (.fork (.leaf 337) (.leaf 347)))) (.fork (.fork (.fork (.leaf 349) (.leaf 353)) (.fork (.leaf 359) (.leaf 367))) (.fork (.fork (.leaf 373) (.leaf 379)) (.fork (.leaf 383) (.leaf 389))))) (.fork (.fork (.fork (.fork (.leaf 397) (.leaf 401)) (.fork (.leaf 409) (.leaf 419))) (.fork (.fork (.leaf 421) (.leaf 431)) (.fork (.leaf 433) (.leaf 439)))) (.fork (.fork (.fork (.leaf 443) (.leaf 449)) (.fork (.leaf 457) (.leaf 461))) (.fork (.fork (.leaf 463) (.leaf 467)) (.fork (.leaf 479) (.leaf 487)))))) (.fork (.fork (.fork (.fork (.leaf 491) (.fork (.leaf 499) (.leaf 503))) (.fork (.fork (.leaf 509) (.leaf 521)) (.fork (.leaf 523) (.leaf 541)))) (.fork (.fork (.fork (.leaf 547) (.leaf 557)) (.fork (.leaf 563) (.leaf 569))) (.fork (.fork (.leaf 571) (.leaf 577)) (.fork (.leaf 587) (.leaf 593))))) (.fork (.fork (.fork (.fork (.leaf 599) (.leaf 601)) (.fork (.leaf 607) (.leaf 613))) (.fork (.fork (.leaf 617) (.leaf 619)) (.fork (.leaf 631) (.leaf 641)))) (.fork (.fork (.fork (.leaf 643) (.leaf 647)) (.fork (.leaf 653) (.leaf 659))) (.fork (.fork (.leaf 661) (.leaf 673)) (.fork (.leaf 677) (.leaf 787))))))))

def check124 : Checked (test 124 12 branch124 = true) := ⟨by decide +kernel⟩

noncomputable def branch126 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.fork (.leaf 19) (.leaf 23)) (.fork (.leaf 29) (.leaf 31))) (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.leaf 47))))) (.fork (.fork (.fork (.fork (.leaf 53) (.leaf 59)) (.fork (.leaf 61) (.leaf 67))) (.fork (.fork (.leaf 71) (.leaf 73)) (.fork (.leaf 79) (.leaf 83)))) (.fork (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.leaf 103))) (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.leaf 127)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.leaf 149))) (.fork (.fork (.leaf 151) (.leaf 157)) (.fork (.leaf 163) (.leaf 167)))) (.fork (.fork (.fork (.leaf 173) (.leaf 179)) (.fork (.leaf 181) (.leaf 191))) (.fork (.fork (.leaf 193) (.leaf 197)) (.fork (.leaf 199) (.leaf 211))))) (.fork (.fork (.fork (.fork (.leaf 223) (.leaf 227)) (.fork (.leaf 229) (.leaf 233))) (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.leaf 257)))) (.fork (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.leaf 277))) (.fork (.fork (.leaf 281) (.leaf 283)) (.fork (.leaf 293) (.leaf 307))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 311) (.fork (.leaf 313) (.leaf 317))) (.fork (.fork (.leaf 331) (.leaf 337)) (.fork (.leaf 347) (.leaf 349)))) (.fork (.fork (.fork (.leaf 353) (.leaf 359)) (.fork (.leaf 367) (.leaf 373))) (.fork (.fork (.leaf 379) (.leaf 383)) (.fork (.leaf 389) (.leaf 397))))) (.fork (.fork (.fork (.fork (.leaf 401) (.leaf 409)) (.fork (.leaf 419) (.leaf 421))) (.fork (.fork (.leaf 431) (.leaf 433)) (.fork (.leaf 439) (.leaf 443)))) (.fork (.fork (.fork (.leaf 449) (.leaf 457)) (.fork (.leaf 461) (.leaf 463))) (.fork (.fork (.leaf 467) (.leaf 479)) (.fork (.leaf 487) (.leaf 491)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 499) (.leaf 503)) (.fork (.leaf 509) (.leaf 521))) (.fork (.fork (.leaf 523) (.leaf 541)) (.fork (.leaf 547) (.leaf 557)))) (.fork (.fork (.fork (.leaf 563) (.leaf 569)) (.fork (.leaf 571) (.leaf 577))) (.fork (.fork (.leaf 587) (.leaf 593)) (.fork (.leaf 599) (.leaf 601))))) (.fork (.fork (.fork (.fork (.leaf 607) (.leaf 613)) (.fork (.leaf 617) (.leaf 619))) (.fork (.fork (.leaf 631) (.leaf 641)) (.fork (.leaf 643) (.leaf 647)))) (.fork (.fork (.fork (.leaf 653) (.leaf 659)) (.fork (.leaf 661) (.leaf 673))) (.fork (.fork (.leaf 677) (.leaf 683)) (.fork (.leaf 691) (.leaf 773))))))))

def check126 : Checked (test 126 8 branch126 = true) := ⟨by decide +kernel⟩

noncomputable def branch128 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.leaf 53))))) (.fork (.fork (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71))) (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.leaf 89)))) (.fork (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107))) (.fork (.fork (.leaf 109) (.leaf 113)) (.fork (.leaf 127) (.leaf 131)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.leaf 151))) (.fork (.fork (.leaf 157) (.leaf 163)) (.fork (.leaf 167) (.leaf 173)))) (.fork (.fork (.fork (.leaf 179) (.leaf 181)) (.fork (.leaf 191) (.leaf 193))) (.fork (.fork (.leaf 197) (.leaf 199)) (.fork (.leaf 211) (.leaf 223))))) (.fork (.fork (.fork (.fork (.leaf 227) (.leaf 229)) (.fork (.leaf 233) (.leaf 239))) (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.leaf 263)))) (.fork (.fork (.fork (.leaf 269) (.leaf 271)) (.fork (.leaf 277) (.leaf 281))) (.fork (.fork (.leaf 283) (.leaf 293)) (.fork (.leaf 307) (.leaf 311))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 313) (.leaf 317)) (.fork (.leaf 331) (.leaf 337))) (.fork (.fork (.leaf 347) (.leaf 349)) (.fork (.leaf 353) (.leaf 359)))) (.fork (.fork (.fork (.leaf 367) (.leaf 373)) (.fork (.leaf 379) (.leaf 383))) (.fork (.fork (.leaf 389) (.leaf 397)) (.fork (.leaf 401) (.leaf 409))))) (.fork (.fork (.fork (.fork (.leaf 419) (.leaf 421)) (.fork (.leaf 431) (.leaf 433))) (.fork (.fork (.leaf 439) (.leaf 443)) (.fork (.leaf 449) (.leaf 457)))) (.fork (.fork (.fork (.leaf 461) (.leaf 463)) (.fork (.leaf 467) (.leaf 479))) (.fork (.fork (.leaf 487) (.leaf 491)) (.fork (.leaf 499) (.leaf 503)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 509) (.leaf 521)) (.fork (.leaf 523) (.leaf 541))) (.fork (.fork (.leaf 547) (.leaf 557)) (.fork (.leaf 563) (.leaf 569)))) (.fork (.fork (.fork (.leaf 571) (.leaf 577)) (.fork (.leaf 587) (.leaf 593))) (.fork (.fork (.leaf 599) (.leaf 601)) (.fork (.leaf 607) (.leaf 613))))) (.fork (.fork (.fork (.fork (.leaf 617) (.leaf 619)) (.fork (.leaf 631) (.leaf 641))) (.fork (.fork (.leaf 643) (.leaf 647)) (.fork (.leaf 653) (.leaf 659)))) (.fork (.fork (.fork (.leaf 661) (.leaf 673)) (.fork (.leaf 677) (.leaf 683))) (.fork (.fork (.leaf 691) (.leaf 701)) (.fork (.leaf 709) (.leaf 1087))))))))

def check128 : Checked (test 128 12 branch128 = true) := ⟨by decide +kernel⟩

noncomputable def branch130 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.leaf 53))))) (.fork (.fork (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71))) (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.leaf 89)))) (.fork (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107))) (.fork (.fork (.leaf 109) (.leaf 113)) (.fork (.leaf 127) (.leaf 131)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.leaf 151))) (.fork (.fork (.leaf 157) (.leaf 163)) (.fork (.leaf 167) (.leaf 173)))) (.fork (.fork (.fork (.leaf 179) (.leaf 181)) (.fork (.leaf 191) (.leaf 193))) (.fork (.fork (.leaf 197) (.leaf 199)) (.fork (.leaf 211) (.leaf 223))))) (.fork (.fork (.fork (.fork (.leaf 227) (.leaf 229)) (.fork (.leaf 233) (.leaf 239))) (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.leaf 263)))) (.fork (.fork (.fork (.leaf 269) (.leaf 271)) (.fork (.leaf 277) (.leaf 281))) (.fork (.fork (.leaf 283) (.leaf 293)) (.fork (.leaf 307) (.fork (.leaf 311) (.leaf 313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 317) (.leaf 331)) (.fork (.leaf 337) (.leaf 347))) (.fork (.fork (.leaf 349) (.leaf 353)) (.fork (.leaf 359) (.leaf 367)))) (.fork (.fork (.fork (.leaf 373) (.leaf 379)) (.fork (.leaf 383) (.leaf 389))) (.fork (.fork (.leaf 397) (.leaf 401)) (.fork (.leaf 409) (.leaf 419))))) (.fork (.fork (.fork (.fork (.leaf 421) (.leaf 431)) (.fork (.leaf 433) (.leaf 439))) (.fork (.fork (.leaf 443) (.leaf 449)) (.fork (.leaf 457) (.leaf 461)))) (.fork (.fork (.fork (.leaf 463) (.leaf 467)) (.fork (.leaf 479) (.leaf 487))) (.fork (.fork (.leaf 491) (.leaf 499)) (.fork (.leaf 503) (.leaf 509)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 521) (.leaf 523)) (.fork (.leaf 541) (.leaf 547))) (.fork (.fork (.leaf 557) (.leaf 563)) (.fork (.leaf 569) (.leaf 571)))) (.fork (.fork (.fork (.leaf 577) (.leaf 587)) (.fork (.leaf 593) (.leaf 599))) (.fork (.fork (.leaf 601) (.leaf 607)) (.fork (.leaf 613) (.leaf 617))))) (.fork (.fork (.fork (.fork (.leaf 619) (.leaf 631)) (.fork (.leaf 641) (.leaf 643))) (.fork (.fork (.leaf 647) (.leaf 653)) (.fork (.leaf 659) (.leaf 661)))) (.fork (.fork (.fork (.leaf 673) (.leaf 677)) (.fork (.leaf 683) (.leaf 691))) (.fork (.fork (.leaf 701) (.leaf 709)) (.fork (.leaf 719) (.fork (.leaf 727) (.leaf 761)))))))))

def check130 : Checked (test 130 16 branch130 = true) := ⟨by decide +kernel⟩

noncomputable def branch132 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.leaf 53))))) (.fork (.fork (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71))) (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.leaf 89)))) (.fork (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107))) (.fork (.fork (.leaf 109) (.leaf 113)) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 139) (.leaf 149)) (.fork (.leaf 151) (.leaf 157))) (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179)))) (.fork (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.leaf 197))) (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227))))) (.fork (.fork (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.leaf 241))) (.fork (.fork (.leaf 251) (.leaf 257)) (.fork (.leaf 263) (.leaf 269)))) (.fork (.fork (.fork (.leaf 271) (.leaf 277)) (.fork (.leaf 281) (.leaf 283))) (.fork (.fork (.leaf 293) (.leaf 307)) (.fork (.leaf 311) (.fork (.leaf 313) (.leaf 317)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 331) (.leaf 337)) (.fork (.leaf 347) (.leaf 349))) (.fork (.fork (.leaf 353) (.leaf 359)) (.fork (.leaf 367) (.leaf 373)))) (.fork (.fork (.fork (.leaf 379) (.leaf 383)) (.fork (.leaf 389) (.leaf 397))) (.fork (.fork (.leaf 401) (.leaf 409)) (.fork (.leaf 419) (.leaf 421))))) (.fork (.fork (.fork (.fork (.leaf 431) (.leaf 433)) (.fork (.leaf 439) (.leaf 443))) (.fork (.fork (.leaf 449) (.leaf 457)) (.fork (.leaf 461) (.leaf 463)))) (.fork (.fork (.fork (.leaf 467) (.leaf 479)) (.fork (.leaf 487) (.leaf 491))) (.fork (.fork (.leaf 499) (.leaf 503)) (.fork (.leaf 509) (.fork (.leaf 521) (.leaf 523))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 541) (.leaf 547)) (.fork (.leaf 557) (.leaf 563))) (.fork (.fork (.leaf 569) (.leaf 571)) (.fork (.leaf 577) (.leaf 587)))) (.fork (.fork (.fork (.leaf 593) (.leaf 599)) (.fork (.leaf 601) (.leaf 607))) (.fork (.fork (.leaf 613) (.leaf 617)) (.fork (.leaf 619) (.leaf 631))))) (.fork (.fork (.fork (.fork (.leaf 641) (.leaf 643)) (.fork (.leaf 647) (.leaf 653))) (.fork (.fork (.leaf 659) (.leaf 661)) (.fork (.leaf 673) (.leaf 677)))) (.fork (.fork (.fork (.leaf 683) (.leaf 691)) (.fork (.leaf 701) (.leaf 709))) (.fork (.fork (.leaf 719) (.leaf 727)) (.fork (.leaf 733) (.fork (.leaf 739) (.leaf 877)))))))))

def check132 : Checked (test 132 4 branch132 = true) := ⟨by decide +kernel⟩

noncomputable def branch134 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.leaf 53))))) (.fork (.fork (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71))) (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.leaf 89)))) (.fork (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107))) (.fork (.fork (.leaf 109) (.leaf 113)) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 139) (.leaf 149)) (.fork (.leaf 151) (.leaf 157))) (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179)))) (.fork (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.leaf 197))) (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.fork (.leaf 227) (.leaf 229)))))) (.fork (.fork (.fork (.fork (.leaf 233) (.leaf 239)) (.fork (.leaf 241) (.leaf 251))) (.fork (.fork (.leaf 257) (.leaf 263)) (.fork (.leaf 269) (.leaf 271)))) (.fork (.fork (.fork (.leaf 277) (.leaf 281)) (.fork (.leaf 283) (.leaf 293))) (.fork (.fork (.leaf 307) (.leaf 311)) (.fork (.leaf 313) (.fork (.leaf 317) (.leaf 331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 337) (.leaf 347)) (.fork (.leaf 349) (.leaf 353))) (.fork (.fork (.leaf 359) (.leaf 367)) (.fork (.leaf 373) (.leaf 379)))) (.fork (.fork (.fork (.leaf 383) (.leaf 389)) (.fork (.leaf 397) (.leaf 401))) (.fork (.fork (.leaf 409) (.leaf 419)) (.fork (.leaf 421) (.leaf 431))))) (.fork (.fork (.fork (.fork (.leaf 433) (.leaf 439)) (.fork (.leaf 443) (.leaf 449))) (.fork (.fork (.leaf 457) (.leaf 461)) (.fork (.leaf 463) (.leaf 467)))) (.fork (.fork (.fork (.leaf 479) (.leaf 487)) (.fork (.leaf 491) (.leaf 499))) (.fork (.fork (.leaf 503) (.leaf 509)) (.fork (.leaf 521) (.fork (.leaf 523) (.leaf 541))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 547) (.leaf 557)) (.fork (.leaf 563) (.leaf 569))) (.fork (.fork (.leaf 571) (.leaf 577)) (.fork (.leaf 587) (.leaf 593)))) (.fork (.fork (.fork (.leaf 599) (.leaf 601)) (.fork (.leaf 607) (.leaf 613))) (.fork (.fork (.leaf 617) (.leaf 619)) (.fork (.leaf 631) (.fork (.leaf 641) (.leaf 643)))))) (.fork (.fork (.fork (.fork (.leaf 647) (.leaf 653)) (.fork (.leaf 659) (.leaf 661))) (.fork (.fork (.leaf 673) (.leaf 677)) (.fork (.leaf 683) (.leaf 691)))) (.fork (.fork (.fork (.leaf 701) (.leaf 709)) (.fork (.leaf 719) (.leaf 727))) (.fork (.fork (.leaf 733) (.leaf 739)) (.fork (.leaf 743) (.fork (.leaf 751) (.leaf 1559)))))))))

def check134 : Checked (test 134 16 branch134 = true) := ⟨by decide +kernel⟩

noncomputable def branch136 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))))) (.fork (.fork (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97)))) (.fork (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.leaf 109))) (.fork (.fork (.leaf 113) (.leaf 127)) (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 149) (.leaf 151)) (.fork (.leaf 157) (.leaf 163))) (.fork (.fork (.leaf 167) (.leaf 173)) (.fork (.leaf 179) (.leaf 181)))) (.fork (.fork (.fork (.leaf 191) (.leaf 193)) (.fork (.leaf 197) (.leaf 199))) (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.fork (.leaf 229) (.leaf 233)))))) (.fork (.fork (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.leaf 257))) (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.leaf 277)))) (.fork (.fork (.fork (.leaf 281) (.leaf 283)) (.fork (.leaf 293) (.leaf 307))) (.fork (.fork (.leaf 311) (.leaf 313)) (.fork (.leaf 317) (.fork (.leaf 331) (.leaf 337)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 347) (.leaf 349)) (.fork (.leaf 353) (.leaf 359))) (.fork (.fork (.leaf 367) (.leaf 373)) (.fork (.leaf 379) (.leaf 383)))) (.fork (.fork (.fork (.leaf 389) (.leaf 397)) (.fork (.leaf 401) (.leaf 409))) (.fork (.fork (.leaf 419) (.leaf 421)) (.fork (.leaf 431) (.fork (.leaf 433) (.leaf 439)))))) (.fork (.fork (.fork (.fork (.leaf 443) (.leaf 449)) (.fork (.leaf 457) (.leaf 461))) (.fork (.fork (.leaf 463) (.leaf 467)) (.fork (.leaf 479) (.leaf 487)))) (.fork (.fork (.fork (.leaf 491) (.leaf 499)) (.fork (.leaf 503) (.leaf 509))) (.fork (.fork (.leaf 521) (.leaf 523)) (.fork (.leaf 541) (.fork (.leaf 547) (.leaf 557))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 563) (.leaf 569)) (.fork (.leaf 571) (.leaf 577))) (.fork (.fork (.leaf 587) (.leaf 593)) (.fork (.leaf 599) (.leaf 601)))) (.fork (.fork (.fork (.leaf 607) (.leaf 613)) (.fork (.leaf 617) (.leaf 619))) (.fork (.fork (.leaf 631) (.leaf 641)) (.fork (.leaf 643) (.fork (.leaf 647) (.leaf 653)))))) (.fork (.fork (.fork (.fork (.leaf 659) (.leaf 661)) (.fork (.leaf 673) (.leaf 677))) (.fork (.fork (.leaf 683) (.leaf 691)) (.fork (.leaf 701) (.leaf 709)))) (.fork (.fork (.fork (.leaf 719) (.leaf 727)) (.fork (.leaf 733) (.leaf 739))) (.fork (.fork (.leaf 743) (.leaf 751)) (.fork (.leaf 757) (.fork (.leaf 761) (.leaf 1699)))))))))

def check136 : Checked (test 136 6 branch136 = true) := ⟨by decide +kernel⟩

noncomputable def branch138 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))))) (.fork (.fork (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97)))) (.fork (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.leaf 109))) (.fork (.fork (.leaf 113) (.leaf 127)) (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 149) (.leaf 151)) (.fork (.leaf 157) (.leaf 163))) (.fork (.fork (.leaf 167) (.leaf 173)) (.fork (.leaf 179) (.leaf 181)))) (.fork (.fork (.fork (.leaf 191) (.leaf 193)) (.fork (.leaf 197) (.leaf 199))) (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.fork (.leaf 229) (.leaf 233)))))) (.fork (.fork (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.leaf 257))) (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281))))) (.fork (.fork (.fork (.leaf 283) (.leaf 293)) (.fork (.leaf 307) (.leaf 311))) (.fork (.fork (.leaf 313) (.leaf 317)) (.fork (.leaf 331) (.fork (.leaf 337) (.leaf 347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 349) (.leaf 353)) (.fork (.leaf 359) (.leaf 367))) (.fork (.fork (.leaf 373) (.leaf 379)) (.fork (.leaf 383) (.leaf 389)))) (.fork (.fork (.fork (.leaf 397) (.leaf 401)) (.fork (.leaf 409) (.leaf 419))) (.fork (.fork (.leaf 421) (.leaf 431)) (.fork (.leaf 433) (.fork (.leaf 439) (.leaf 443)))))) (.fork (.fork (.fork (.fork (.leaf 449) (.leaf 457)) (.fork (.leaf 461) (.leaf 463))) (.fork (.fork (.leaf 467) (.leaf 479)) (.fork (.leaf 487) (.leaf 491)))) (.fork (.fork (.fork (.leaf 499) (.leaf 503)) (.fork (.leaf 509) (.leaf 521))) (.fork (.fork (.leaf 523) (.leaf 541)) (.fork (.leaf 547) (.fork (.leaf 557) (.leaf 563))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 569) (.leaf 571)) (.fork (.leaf 577) (.leaf 587))) (.fork (.fork (.leaf 593) (.leaf 599)) (.fork (.leaf 601) (.leaf 607)))) (.fork (.fork (.fork (.leaf 613) (.leaf 617)) (.fork (.leaf 619) (.leaf 631))) (.fork (.fork (.leaf 641) (.leaf 643)) (.fork (.leaf 647) (.fork (.leaf 653) (.leaf 659)))))) (.fork (.fork (.fork (.fork (.leaf 661) (.leaf 673)) (.fork (.leaf 677) (.leaf 683))) (.fork (.fork (.leaf 691) (.leaf 701)) (.fork (.leaf 709) (.fork (.leaf 719) (.leaf 727))))) (.fork (.fork (.fork (.leaf 733) (.leaf 739)) (.fork (.leaf 743) (.leaf 751))) (.fork (.fork (.leaf 757) (.leaf 761)) (.fork (.leaf 769) (.fork (.leaf 773) (.leaf 1831)))))))))

def check138 : Checked (test 138 24 branch138 = true) := ⟨by decide +kernel⟩

noncomputable def branch140 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))))) (.fork (.fork (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.fork (.leaf 97) (.leaf 101))))) (.fork (.fork (.fork (.leaf 103) (.leaf 107)) (.fork (.leaf 109) (.leaf 113))) (.fork (.fork (.leaf 127) (.leaf 131)) (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 151) (.leaf 157)) (.fork (.leaf 163) (.leaf 167))) (.fork (.fork (.leaf 173) (.leaf 179)) (.fork (.leaf 181) (.leaf 191)))) (.fork (.fork (.fork (.leaf 193) (.leaf 197)) (.fork (.leaf 199) (.leaf 211))) (.fork (.fork (.leaf 223) (.leaf 227)) (.fork (.leaf 229) (.fork (.leaf 233) (.leaf 239)))))) (.fork (.fork (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.leaf 263))) (.fork (.fork (.leaf 269) (.leaf 271)) (.fork (.leaf 277) (.fork (.leaf 281) (.leaf 283))))) (.fork (.fork (.fork (.leaf 293) (.leaf 307)) (.fork (.leaf 311) (.leaf 313))) (.fork (.fork (.leaf 317) (.leaf 331)) (.fork (.leaf 337) (.fork (.leaf 347) (.leaf 349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 353) (.leaf 359)) (.fork (.leaf 367) (.leaf 373))) (.fork (.fork (.leaf 379) (.leaf 383)) (.fork (.leaf 389) (.leaf 397)))) (.fork (.fork (.fork (.leaf 401) (.leaf 409)) (.fork (.leaf 419) (.leaf 421))) (.fork (.fork (.leaf 431) (.leaf 433)) (.fork (.leaf 439) (.fork (.leaf 443) (.leaf 449)))))) (.fork (.fork (.fork (.fork (.leaf 457) (.leaf 461)) (.fork (.leaf 463) (.leaf 467))) (.fork (.fork (.leaf 479) (.leaf 487)) (.fork (.leaf 491) (.fork (.leaf 499) (.leaf 503))))) (.fork (.fork (.fork (.leaf 509) (.leaf 521)) (.fork (.leaf 523) (.leaf 541))) (.fork (.fork (.leaf 547) (.leaf 557)) (.fork (.leaf 563) (.fork (.leaf 569) (.leaf 571))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 577) (.leaf 587)) (.fork (.leaf 593) (.leaf 599))) (.fork (.fork (.leaf 601) (.leaf 607)) (.fork (.leaf 613) (.leaf 617)))) (.fork (.fork (.fork (.leaf 619) (.leaf 631)) (.fork (.leaf 641) (.leaf 643))) (.fork (.fork (.leaf 647) (.leaf 653)) (.fork (.leaf 659) (.fork (.leaf 661) (.leaf 673)))))) (.fork (.fork (.fork (.fork (.leaf 677) (.leaf 683)) (.fork (.leaf 691) (.leaf 701))) (.fork (.fork (.leaf 709) (.leaf 719)) (.fork (.leaf 727) (.fork (.leaf 733) (.leaf 739))))) (.fork (.fork (.fork (.leaf 743) (.leaf 751)) (.fork (.leaf 757) (.leaf 761))) (.fork (.fork (.leaf 769) (.leaf 773)) (.fork (.leaf 787) (.fork (.leaf 797) (.leaf 1151)))))))))

def check140 : Checked (test 140 84 branch140 = true) := ⟨by decide +kernel⟩

noncomputable def branch142 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))))) (.fork (.fork (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.fork (.leaf 97) (.leaf 101))))) (.fork (.fork (.fork (.leaf 103) (.leaf 107)) (.fork (.leaf 109) (.leaf 113))) (.fork (.fork (.leaf 127) (.leaf 131)) (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 151) (.leaf 157)) (.fork (.leaf 163) (.leaf 167))) (.fork (.fork (.leaf 173) (.leaf 179)) (.fork (.leaf 181) (.fork (.leaf 191) (.leaf 193))))) (.fork (.fork (.fork (.leaf 197) (.leaf 199)) (.fork (.leaf 211) (.leaf 223))) (.fork (.fork (.leaf 227) (.leaf 229)) (.fork (.leaf 233) (.fork (.leaf 239) (.leaf 241)))))) (.fork (.fork (.fork (.fork (.leaf 251) (.leaf 257)) (.fork (.leaf 263) (.leaf 269))) (.fork (.fork (.leaf 271) (.leaf 277)) (.fork (.leaf 281) (.fork (.leaf 283) (.leaf 293))))) (.fork (.fork (.fork (.leaf 307) (.leaf 311)) (.fork (.leaf 313) (.leaf 317))) (.fork (.fork (.leaf 331) (.leaf 337)) (.fork (.leaf 347) (.fork (.leaf 349) (.leaf 353)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 359) (.leaf 367)) (.fork (.leaf 373) (.leaf 379))) (.fork (.fork (.leaf 383) (.leaf 389)) (.fork (.leaf 397) (.leaf 401)))) (.fork (.fork (.fork (.leaf 409) (.leaf 419)) (.fork (.leaf 421) (.leaf 431))) (.fork (.fork (.leaf 433) (.leaf 439)) (.fork (.leaf 443) (.fork (.leaf 449) (.leaf 457)))))) (.fork (.fork (.fork (.fork (.leaf 461) (.leaf 463)) (.fork (.leaf 467) (.leaf 479))) (.fork (.fork (.leaf 487) (.leaf 491)) (.fork (.leaf 499) (.fork (.leaf 503) (.leaf 509))))) (.fork (.fork (.fork (.leaf 521) (.leaf 523)) (.fork (.leaf 541) (.leaf 547))) (.fork (.fork (.leaf 557) (.leaf 563)) (.fork (.leaf 569) (.fork (.leaf 571) (.leaf 577))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 587) (.leaf 593)) (.fork (.leaf 599) (.leaf 601))) (.fork (.fork (.leaf 607) (.leaf 613)) (.fork (.leaf 617) (.fork (.leaf 619) (.leaf 631))))) (.fork (.fork (.fork (.leaf 641) (.leaf 643)) (.fork (.leaf 647) (.leaf 653))) (.fork (.fork (.leaf 659) (.leaf 661)) (.fork (.leaf 673) (.fork (.leaf 677) (.leaf 683)))))) (.fork (.fork (.fork (.fork (.leaf 691) (.leaf 701)) (.fork (.leaf 709) (.leaf 719))) (.fork (.fork (.leaf 727) (.leaf 733)) (.fork (.leaf 739) (.fork (.leaf 743) (.leaf 751))))) (.fork (.fork (.fork (.leaf 757) (.leaf 761)) (.fork (.leaf 769) (.leaf 773))) (.fork (.fork (.leaf 787) (.leaf 797)) (.fork (.leaf 809) (.fork (.leaf 811) (.leaf 1979)))))))))

def check142 : Checked (test 142 128 branch142 = true) := ⟨by decide +kernel⟩

noncomputable def branch144 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))) (.fork (.fork (.leaf 43) (.leaf 47)) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))))) (.fork (.fork (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))))) (.fork (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.leaf 127))) (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 157) (.leaf 163)) (.fork (.leaf 167) (.leaf 173))) (.fork (.fork (.leaf 179) (.leaf 181)) (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))))) (.fork (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227))) (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.fork (.leaf 241) (.leaf 251)))))) (.fork (.fork (.fork (.fork (.leaf 257) (.leaf 263)) (.fork (.leaf 269) (.leaf 271))) (.fork (.fork (.leaf 277) (.leaf 281)) (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307))))) (.fork (.fork (.fork (.leaf 311) (.leaf 313)) (.fork (.leaf 317) (.leaf 331))) (.fork (.fork (.leaf 337) (.leaf 347)) (.fork (.leaf 349) (.fork (.leaf 353) (.leaf 359)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 367) (.leaf 373)) (.fork (.leaf 379) (.leaf 383))) (.fork (.fork (.leaf 389) (.leaf 397)) (.fork (.leaf 401) (.fork (.leaf 409) (.leaf 419))))) (.fork (.fork (.fork (.leaf 421) (.leaf 431)) (.fork (.leaf 433) (.leaf 439))) (.fork (.fork (.leaf 443) (.leaf 449)) (.fork (.leaf 457) (.fork (.leaf 461) (.leaf 463)))))) (.fork (.fork (.fork (.fork (.leaf 467) (.leaf 479)) (.fork (.leaf 487) (.leaf 491))) (.fork (.fork (.leaf 499) (.leaf 503)) (.fork (.leaf 509) (.fork (.leaf 521) (.leaf 523))))) (.fork (.fork (.fork (.leaf 541) (.leaf 547)) (.fork (.leaf 557) (.leaf 563))) (.fork (.fork (.leaf 569) (.leaf 571)) (.fork (.leaf 577) (.fork (.leaf 587) (.leaf 593))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 599) (.leaf 601)) (.fork (.leaf 607) (.leaf 613))) (.fork (.fork (.leaf 617) (.leaf 619)) (.fork (.leaf 631) (.fork (.leaf 641) (.leaf 643))))) (.fork (.fork (.fork (.leaf 647) (.leaf 653)) (.fork (.leaf 659) (.leaf 661))) (.fork (.fork (.leaf 673) (.leaf 677)) (.fork (.leaf 683) (.fork (.leaf 691) (.leaf 701)))))) (.fork (.fork (.fork (.fork (.leaf 709) (.leaf 719)) (.fork (.leaf 727) (.leaf 733))) (.fork (.fork (.leaf 739) (.leaf 743)) (.fork (.leaf 751) (.fork (.leaf 757) (.leaf 761))))) (.fork (.fork (.fork (.leaf 769) (.leaf 773)) (.fork (.leaf 787) (.leaf 797))) (.fork (.fork (.leaf 809) (.leaf 811)) (.fork (.leaf 821) (.fork (.leaf 823) (.leaf 997)))))))))

def check144 : Checked (test 144 38 branch144 = true) := ⟨by decide +kernel⟩

noncomputable def branch146 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))) (.fork (.fork (.leaf 43) (.leaf 47)) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))))) (.fork (.fork (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))))) (.fork (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.leaf 127))) (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 157) (.leaf 163)) (.fork (.leaf 167) (.leaf 173))) (.fork (.fork (.leaf 179) (.leaf 181)) (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))))) (.fork (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227))) (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.fork (.leaf 241) (.leaf 251)))))) (.fork (.fork (.fork (.fork (.leaf 257) (.leaf 263)) (.fork (.leaf 269) (.leaf 271))) (.fork (.fork (.leaf 277) (.leaf 281)) (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307))))) (.fork (.fork (.fork (.leaf 311) (.leaf 313)) (.fork (.leaf 317) (.fork (.leaf 331) (.leaf 337)))) (.fork (.fork (.leaf 347) (.leaf 349)) (.fork (.leaf 353) (.fork (.leaf 359) (.leaf 367)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 373) (.leaf 379)) (.fork (.leaf 383) (.leaf 389))) (.fork (.fork (.leaf 397) (.leaf 401)) (.fork (.leaf 409) (.fork (.leaf 419) (.leaf 421))))) (.fork (.fork (.fork (.leaf 431) (.leaf 433)) (.fork (.leaf 439) (.leaf 443))) (.fork (.fork (.leaf 449) (.leaf 457)) (.fork (.leaf 461) (.fork (.leaf 463) (.leaf 467)))))) (.fork (.fork (.fork (.fork (.leaf 479) (.leaf 487)) (.fork (.leaf 491) (.leaf 499))) (.fork (.fork (.leaf 503) (.leaf 509)) (.fork (.leaf 521) (.fork (.leaf 523) (.leaf 541))))) (.fork (.fork (.fork (.leaf 547) (.leaf 557)) (.fork (.leaf 563) (.leaf 569))) (.fork (.fork (.leaf 571) (.leaf 577)) (.fork (.leaf 587) (.fork (.leaf 593) (.leaf 599))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 601) (.leaf 607)) (.fork (.leaf 613) (.leaf 617))) (.fork (.fork (.leaf 619) (.leaf 631)) (.fork (.leaf 641) (.fork (.leaf 643) (.leaf 647))))) (.fork (.fork (.fork (.leaf 653) (.leaf 659)) (.fork (.leaf 661) (.leaf 673))) (.fork (.fork (.leaf 677) (.leaf 683)) (.fork (.leaf 691) (.fork (.leaf 701) (.leaf 709)))))) (.fork (.fork (.fork (.fork (.leaf 719) (.leaf 727)) (.fork (.leaf 733) (.leaf 739))) (.fork (.fork (.leaf 743) (.leaf 751)) (.fork (.leaf 757) (.fork (.leaf 761) (.leaf 769))))) (.fork (.fork (.fork (.leaf 773) (.leaf 787)) (.fork (.leaf 797) (.fork (.leaf 809) (.leaf 811)))) (.fork (.fork (.leaf 821) (.leaf 823)) (.fork (.leaf 827) (.fork (.leaf 829) (.leaf 1051)))))))))

def check146 : Checked (test 146 16 branch146 = true) := ⟨by decide +kernel⟩

noncomputable def branch148 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))) (.fork (.fork (.leaf 43) (.leaf 47)) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))))) (.fork (.fork (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))))) (.fork (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131)))) (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.fork (.leaf 151) (.leaf 157))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179))) (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.fork (.leaf 197) (.leaf 199))))) (.fork (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.leaf 229))) (.fork (.fork (.leaf 233) (.leaf 239)) (.fork (.leaf 241) (.fork (.leaf 251) (.leaf 257)))))) (.fork (.fork (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.leaf 277))) (.fork (.fork (.leaf 281) (.leaf 283)) (.fork (.leaf 293) (.fork (.leaf 307) (.leaf 311))))) (.fork (.fork (.fork (.leaf 313) (.leaf 317)) (.fork (.leaf 331) (.fork (.leaf 337) (.leaf 347)))) (.fork (.fork (.leaf 349) (.leaf 353)) (.fork (.leaf 359) (.fork (.leaf 367) (.leaf 373)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 379) (.leaf 383)) (.fork (.leaf 389) (.leaf 397))) (.fork (.fork (.leaf 401) (.leaf 409)) (.fork (.leaf 419) (.fork (.leaf 421) (.leaf 431))))) (.fork (.fork (.fork (.leaf 433) (.leaf 439)) (.fork (.leaf 443) (.leaf 449))) (.fork (.fork (.leaf 457) (.leaf 461)) (.fork (.leaf 463) (.fork (.leaf 467) (.leaf 479)))))) (.fork (.fork (.fork (.fork (.leaf 487) (.leaf 491)) (.fork (.leaf 499) (.leaf 503))) (.fork (.fork (.leaf 509) (.leaf 521)) (.fork (.leaf 523) (.fork (.leaf 541) (.leaf 547))))) (.fork (.fork (.fork (.leaf 557) (.leaf 563)) (.fork (.leaf 569) (.fork (.leaf 571) (.leaf 577)))) (.fork (.fork (.leaf 587) (.leaf 593)) (.fork (.leaf 599) (.fork (.leaf 601) (.leaf 607))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 613) (.leaf 617)) (.fork (.leaf 619) (.leaf 631))) (.fork (.fork (.leaf 641) (.leaf 643)) (.fork (.leaf 647) (.fork (.leaf 653) (.leaf 659))))) (.fork (.fork (.fork (.leaf 661) (.leaf 673)) (.fork (.leaf 677) (.leaf 683))) (.fork (.fork (.leaf 691) (.leaf 701)) (.fork (.leaf 709) (.fork (.leaf 719) (.leaf 727)))))) (.fork (.fork (.fork (.fork (.leaf 733) (.leaf 739)) (.fork (.leaf 743) (.leaf 751))) (.fork (.fork (.leaf 757) (.leaf 761)) (.fork (.leaf 769) (.fork (.leaf 773) (.leaf 787))))) (.fork (.fork (.fork (.leaf 797) (.leaf 809)) (.fork (.leaf 811) (.fork (.leaf 821) (.leaf 823)))) (.fork (.fork (.leaf 827) (.leaf 829)) (.fork (.leaf 839) (.fork (.leaf 853) (.leaf 929)))))))))

def check148 : Checked (test 148 6 branch148 = true) := ⟨by decide +kernel⟩

noncomputable def branch150 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))) (.fork (.fork (.leaf 43) (.leaf 47)) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))))) (.fork (.fork (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))))) (.fork (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131)))) (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.fork (.leaf 151) (.leaf 157))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179))) (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.fork (.leaf 197) (.leaf 199))))) (.fork (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.fork (.leaf 229) (.leaf 233)))) (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.fork (.leaf 257) (.leaf 263)))))) (.fork (.fork (.fork (.fork (.leaf 269) (.leaf 271)) (.fork (.leaf 277) (.leaf 281))) (.fork (.fork (.leaf 283) (.leaf 293)) (.fork (.leaf 307) (.fork (.leaf 311) (.leaf 313))))) (.fork (.fork (.fork (.leaf 317) (.leaf 331)) (.fork (.leaf 337) (.fork (.leaf 347) (.leaf 349)))) (.fork (.fork (.leaf 353) (.leaf 359)) (.fork (.leaf 367) (.fork (.leaf 373) (.leaf 379)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 383) (.leaf 389)) (.fork (.leaf 397) (.leaf 401))) (.fork (.fork (.leaf 409) (.leaf 419)) (.fork (.leaf 421) (.fork (.leaf 431) (.leaf 433))))) (.fork (.fork (.fork (.leaf 439) (.leaf 443)) (.fork (.leaf 449) (.leaf 457))) (.fork (.fork (.leaf 461) (.leaf 463)) (.fork (.leaf 467) (.fork (.leaf 479) (.leaf 487)))))) (.fork (.fork (.fork (.fork (.leaf 491) (.leaf 499)) (.fork (.leaf 503) (.leaf 509))) (.fork (.fork (.leaf 521) (.leaf 523)) (.fork (.leaf 541) (.fork (.leaf 547) (.leaf 557))))) (.fork (.fork (.fork (.leaf 563) (.leaf 569)) (.fork (.leaf 571) (.fork (.leaf 577) (.leaf 587)))) (.fork (.fork (.leaf 593) (.leaf 599)) (.fork (.leaf 601) (.fork (.leaf 607) (.leaf 613))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 617) (.leaf 619)) (.fork (.leaf 631) (.leaf 641))) (.fork (.fork (.leaf 643) (.leaf 647)) (.fork (.leaf 653) (.fork (.leaf 659) (.leaf 661))))) (.fork (.fork (.fork (.leaf 673) (.leaf 677)) (.fork (.leaf 683) (.fork (.leaf 691) (.leaf 701)))) (.fork (.fork (.leaf 709) (.leaf 719)) (.fork (.leaf 727) (.fork (.leaf 733) (.leaf 739)))))) (.fork (.fork (.fork (.fork (.leaf 743) (.leaf 751)) (.fork (.leaf 757) (.leaf 761))) (.fork (.fork (.leaf 769) (.leaf 773)) (.fork (.leaf 787) (.fork (.leaf 797) (.leaf 809))))) (.fork (.fork (.fork (.leaf 811) (.leaf 821)) (.fork (.leaf 823) (.fork (.leaf 827) (.leaf 829)))) (.fork (.fork (.leaf 839) (.leaf 853)) (.fork (.leaf 857) (.fork (.leaf 859) (.leaf 1823)))))))))

def check150 : Checked (test 150 38 branch150 = true) := ⟨by decide +kernel⟩

def rows : List {n // Sufficient n} := [
  ⟨8, enough 8 36 branch8 check8⟩,
  ⟨10, enough 10 10 branch10 check10⟩,
  ⟨12, enough 12 6 branch12 check12⟩,
  ⟨14, enough 14 6 branch14 check14⟩,
  ⟨16, enough 16 12 branch16 check16⟩,
  ⟨18, enough 18 10 branch18 check18⟩,
  ⟨20, enough 20 12 branch20 check20⟩,
  ⟨22, enough 22 4 branch22 check22⟩,
  ⟨24, enough 24 38 branch24 check24⟩,
  ⟨26, enough 26 12 branch26 check26⟩,
  ⟨28, enough 28 4 branch28 check28⟩,
  ⟨30, enough 30 12 branch30 check30⟩,
  ⟨32, enough 32 4 branch32 check32⟩,
  ⟨34, enough 34 32 branch34 check34⟩,
  ⟨36, enough 36 6 branch36 check36⟩,
  ⟨38, enough 38 12 branch38 check38⟩,
  ⟨40, enough 40 20 branch40 check40⟩,
  ⟨42, enough 42 20 branch42 check42⟩,
  ⟨44, enough 44 8 branch44 check44⟩,
  ⟨46, enough 46 28 branch46 check46⟩,
  ⟨48, enough 48 12 branch48 check48⟩,
  ⟨50, enough 50 16 branch50 check50⟩,
  ⟨52, enough 52 22 branch52 check52⟩,
  ⟨54, enough 54 8 branch54 check54⟩,
  ⟨56, enough 56 38 branch56 check56⟩,
  ⟨58, enough 58 32 branch58 check58⟩,
  ⟨60, enough 60 6 branch60 check60⟩,
  ⟨62, enough 62 38 branch62 check62⟩,
  ⟨64, enough 64 26 branch64 check64⟩,
  ⟨66, enough 66 12 branch66 check66⟩,
  ⟨68, enough 68 6 branch68 check68⟩,
  ⟨70, enough 70 44 branch70 check70⟩,
  ⟨72, enough 72 38 branch72 check72⟩,
  ⟨74, enough 74 24 branch74 check74⟩,
  ⟨76, enough 76 38 branch76 check76⟩,
  ⟨78, enough 78 4 branch78 check78⟩,
  ⟨80, enough 80 16 branch80 check80⟩,
  ⟨82, enough 82 10 branch82 check82⟩,
  ⟨84, enough 84 4 branch84 check84⟩,
  ⟨86, enough 86 6 branch86 check86⟩,
  ⟨88, enough 88 80 branch88 check88⟩,
  ⟨90, enough 90 4 branch90 check90⟩,
  ⟨92, enough 92 24 branch92 check92⟩,
  ⟨94, enough 94 6 branch94 check94⟩,
  ⟨96, enough 96 10 branch96 check96⟩,
  ⟨98, enough 98 8 branch98 check98⟩,
  ⟨100, enough 100 70 branch100 check100⟩,
  ⟨102, enough 102 26 branch102 check102⟩,
  ⟨104, enough 104 124 branch104 check104⟩,
  ⟨106, enough 106 56 branch106 check106⟩,
  ⟨108, enough 108 24 branch108 check108⟩,
  ⟨110, enough 110 6 branch110 check110⟩,
  ⟨112, enough 112 54 branch112 check112⟩,
  ⟨114, enough 114 22 branch114 check114⟩,
  ⟨116, enough 116 6 branch116 check116⟩,
  ⟨118, enough 118 58 branch118 check118⟩,
  ⟨120, enough 120 76 branch120 check120⟩,
  ⟨122, enough 122 8 branch122 check122⟩,
  ⟨124, enough 124 12 branch124 check124⟩,
  ⟨126, enough 126 8 branch126 check126⟩,
  ⟨128, enough 128 12 branch128 check128⟩,
  ⟨130, enough 130 16 branch130 check130⟩,
  ⟨132, enough 132 4 branch132 check132⟩,
  ⟨134, enough 134 16 branch134 check134⟩,
  ⟨136, enough 136 6 branch136 check136⟩,
  ⟨138, enough 138 24 branch138 check138⟩,
  ⟨140, enough 140 84 branch140 check140⟩,
  ⟨142, enough 142 128 branch142 check142⟩,
  ⟨144, enough 144 38 branch144 check144⟩,
  ⟨146, enough 146 16 branch146 check146⟩,
  ⟨148, enough 148 6 branch148 check148⟩,
  ⟨150, enough 150 38 branch150 check150⟩]
theorem cover (n : ℕ) (lo : 8 ≤ n) (hi : n ≤ 150) (even : n%2 = 0) :
    Sufficient n := by
  have full : ∀ i : Fin 151, 8 ≤ i.val → i.val % 2 = 0 →
      i.val ∈ rows.map Subtype.val := by decide +kernel
  obtain ⟨q, _, hq⟩ := List.mem_map.mp (full ⟨n,by omega⟩ lo even)
  change q.val = n at hq
  rw [← hq]
  exact q.property

theorem compare (n p : ℕ) (lo : 8 ≤ n) (hi : n ≤ 150) (even : n%2 = 0)
    (hp : IsLeast {q : ℕ | q.Prime ∧ tau (q+1) = 2^n} p)
    (m : ℕ) (h : 4^n ≤ tau (m+1)) : p ≤ m := by
  obtain ⟨q, hq, ht, hq'⟩ := cover n lo hi even
  have hz : 147700800 * (q+1) ≤ 147700800 * (m+1) :=
    hq'.trans ((Nat.pow_le_pow_left h 5).trans (divisor_bound (m+1) (by omega)))
  exact (hp.2 (show q ∈ {r : ℕ | r.Prime ∧ tau (r+1) = 2^n} from ⟨hq,ht⟩)).trans
    (by omega)

end DivisorInterval8

theorem OMA.solution : OMA.R_oeis_a343020_R1_H2_R1_H1_R1.H1 := by
  intro n p hi lo ho hp m _ _ hm _ heq
  apply DivisorInterval8.compare n p lo hi ho hp m
  rw [heq]
  exact Nat.pow_le_pow_left hm _


