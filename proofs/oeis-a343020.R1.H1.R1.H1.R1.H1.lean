import OMAReductions.R_oeis_a343020_R1_H1_R1_H1_R1

-- Step oeis-a343020.R1.H1.R1.H1.R1.H1, credit @Aranduil
/-!
We exhibit a prime q for every odd n between 7 and 149 with exactly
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
namespace DivisorInterval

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
  if q ≤ 43 then decide q.Prime else
    (q < 1849) && (q.gcd (Nat.factorial 43) == 1)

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
  by_cases le : q ≤ 43
  · simpa only [smallPrime, if_pos le, decide_eq_true_eq] using h
  simp only [smallPrime, if_neg le, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  by_contra hp
  have hs := Nat.minFac_sq_le_self (by omega : 0 < q) hp
  have hb : q.minFac ≤ 43 := by
    by_contra! h'
    have hsq := Nat.pow_le_pow_left (show 44 ≤ q.minFac by omega) 2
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

noncomputable def branch7 : Tree :=
  (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 19))))

def check7 : Checked (test 7 10 branch7 = true) := ⟨by decide +kernel⟩

noncomputable def branch9 : Tree :=
  (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 31)))))

def check9 : Checked (test 9 8 branch9 = true) := ⟨by decide +kernel⟩

noncomputable def branch11 : Tree :=
  (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.fork (.leaf 17) (.leaf 19))) (.fork (.leaf 23) (.fork (.leaf 29) (.leaf 37)))))

def check11 : Checked (test 11 6 branch11 = true) := ⟨by decide +kernel⟩

noncomputable def branch13 : Tree :=
  (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41)))))

def check13 : Checked (test 13 10 branch13 = true) := ⟨by decide +kernel⟩

noncomputable def branch15 : Tree :=
  (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.fork (.leaf 19) (.leaf 23)) (.fork (.leaf 29) (.leaf 31))) (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.leaf 53)))))

def check15 : Checked (test 15 24 branch15 = true) := ⟨by decide +kernel⟩

noncomputable def branch17 : Tree :=
  (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 101))))))

def check17 : Checked (test 17 36 branch17 = true) := ⟨by decide +kernel⟩

noncomputable def branch19 : Tree :=
  (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.fork (.leaf 41) (.leaf 43)))) (.fork (.fork (.leaf 47) (.leaf 53)) (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 71))))))

def check19 : Checked (test 19 12 branch19 = true) := ⟨by decide +kernel⟩

noncomputable def branch21 : Tree :=
  (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.leaf 17)) (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))))) (.fork (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47)))) (.fork (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61))) (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 101))))))

def check21 : Checked (test 21 6 branch21 = true) := ⟨by decide +kernel⟩

noncomputable def branch23 : Tree :=
  (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.fork (.leaf 17) (.leaf 19))) (.fork (.leaf 23) (.fork (.leaf 29) (.leaf 31))))) (.fork (.fork (.fork (.leaf 37) (.fork (.leaf 41) (.leaf 43))) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))) (.fork (.fork (.leaf 61) (.fork (.leaf 67) (.leaf 71))) (.fork (.leaf 73) (.fork (.leaf 79) (.leaf 139))))))

def check23 : Checked (test 23 8 branch23 = true) := ⟨by decide +kernel⟩

noncomputable def branch25 : Tree :=
  (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.leaf 29) (.fork (.leaf 31) (.leaf 37))))) (.fork (.fork (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47))) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))) (.fork (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 101))))))

def check25 : Checked (test 25 8 branch25 = true) := ⟨by decide +kernel⟩

noncomputable def branch27 : Tree :=
  (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))))) (.fork (.fork (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53))) (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71)))) (.fork (.fork (.leaf 73) (.fork (.leaf 79) (.leaf 83))) (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.leaf 131))))))

def check27 : Checked (test 27 4 branch27 = true) := ⟨by decide +kernel⟩

noncomputable def branch29 : Tree :=
  (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))) (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.leaf 43))))) (.fork (.fork (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59))) (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73)))) (.fork (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97))) (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.leaf 193))))))

def check29 : Checked (test 29 8 branch29 = true) := ⟨by decide +kernel⟩

noncomputable def branch31 : Tree :=
  (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.fork (.leaf 19) (.leaf 23)) (.fork (.leaf 29) (.leaf 31))) (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.leaf 47))))) (.fork (.fork (.fork (.fork (.leaf 53) (.leaf 59)) (.fork (.leaf 61) (.leaf 67))) (.fork (.fork (.leaf 71) (.leaf 73)) (.fork (.leaf 79) (.leaf 83)))) (.fork (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.leaf 103))) (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.leaf 197))))))

def check31 : Checked (test 31 24 branch31 = true) := ⟨by decide +kernel⟩

noncomputable def branch33 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.leaf 53))))) (.fork (.fork (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71))) (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.leaf 89)))) (.fork (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107))) (.fork (.fork (.leaf 109) (.leaf 113)) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 157)))))))

def check33 : Checked (test 33 24 branch33 = true) := ⟨by decide +kernel⟩

noncomputable def branch35 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))))) (.fork (.fork (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.fork (.leaf 97) (.leaf 101))))) (.fork (.fork (.fork (.leaf 103) (.leaf 107)) (.fork (.leaf 109) (.leaf 113))) (.fork (.fork (.leaf 127) (.leaf 131)) (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 257)))))))

def check35 : Checked (test 35 12 branch35 = true) := ⟨by decide +kernel⟩

noncomputable def branch37 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))) (.fork (.fork (.leaf 43) (.leaf 47)) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))))) (.fork (.fork (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))))) (.fork (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131)))) (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.fork (.leaf 151) (.leaf 193)))))))

def check37 : Checked (test 37 6 branch37 = true) := ⟨by decide +kernel⟩

noncomputable def branch39 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.fork (.leaf 41) (.leaf 43)))) (.fork (.fork (.leaf 47) (.leaf 53)) (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67)))))) (.fork (.fork (.fork (.fork (.leaf 71) (.leaf 73)) (.fork (.leaf 79) (.fork (.leaf 83) (.leaf 89)))) (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.fork (.leaf 107) (.leaf 109))))) (.fork (.fork (.fork (.leaf 113) (.leaf 127)) (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139)))) (.fork (.fork (.leaf 149) (.leaf 151)) (.fork (.leaf 157) (.fork (.leaf 163) (.leaf 347)))))))

def check39 : Checked (test 39 32 branch39 = true) := ⟨by decide +kernel⟩

noncomputable def branch41 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.leaf 17)) (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))))) (.fork (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47)))) (.fork (.fork (.leaf 53) (.leaf 59)) (.fork (.leaf 61) (.fork (.leaf 67) (.leaf 71)))))) (.fork (.fork (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.fork (.leaf 89) (.leaf 97)))) (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113))))) (.fork (.fork (.fork (.leaf 127) (.leaf 131)) (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149)))) (.fork (.fork (.leaf 151) (.fork (.leaf 157) (.leaf 163))) (.fork (.leaf 167) (.fork (.leaf 173) (.leaf 223)))))))

def check41 : Checked (test 41 36 branch41 = true) := ⟨by decide +kernel⟩

noncomputable def branch43 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.leaf 17)) (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))))) (.fork (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47)))) (.fork (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61))) (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73)))))) (.fork (.fork (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.fork (.leaf 97) (.leaf 101)))) (.fork (.fork (.leaf 103) (.fork (.leaf 107) (.leaf 109))) (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131))))) (.fork (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.fork (.leaf 151) (.leaf 157)))) (.fork (.fork (.leaf 163) (.fork (.leaf 167) (.leaf 173))) (.fork (.leaf 179) (.fork (.leaf 181) (.leaf 193)))))))

def check43 : Checked (test 43 20 branch43 = true) := ⟨by decide +kernel⟩

noncomputable def branch45 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.fork (.leaf 17) (.leaf 19))) (.fork (.leaf 23) (.fork (.leaf 29) (.leaf 31))))) (.fork (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53)))) (.fork (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67))) (.fork (.leaf 71) (.fork (.leaf 73) (.leaf 79)))))) (.fork (.fork (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103)))) (.fork (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113))) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))))) (.fork (.fork (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151))) (.fork (.leaf 157) (.fork (.leaf 163) (.leaf 167)))) (.fork (.fork (.leaf 173) (.fork (.leaf 179) (.leaf 181))) (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 229)))))))

def check45 : Checked (test 45 6 branch45 = true) := ⟨by decide +kernel⟩

noncomputable def branch47 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.fork (.leaf 17) (.leaf 19))) (.fork (.leaf 23) (.fork (.leaf 29) (.leaf 31))))) (.fork (.fork (.fork (.leaf 37) (.fork (.leaf 41) (.leaf 43))) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))) (.fork (.fork (.leaf 61) (.fork (.leaf 67) (.leaf 71))) (.fork (.leaf 73) (.fork (.leaf 79) (.leaf 83)))))) (.fork (.fork (.fork (.fork (.leaf 89) (.fork (.leaf 97) (.leaf 101))) (.fork (.leaf 103) (.fork (.leaf 107) (.leaf 109)))) (.fork (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131))) (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149))))) (.fork (.fork (.fork (.leaf 151) (.fork (.leaf 157) (.leaf 163))) (.fork (.leaf 167) (.fork (.leaf 173) (.leaf 179)))) (.fork (.fork (.leaf 181) (.fork (.leaf 191) (.leaf 193))) (.fork (.leaf 197) (.fork (.leaf 199) (.leaf 227)))))))

def check47 : Checked (test 47 8 branch47 = true) := ⟨by decide +kernel⟩

noncomputable def branch49 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.leaf 29) (.fork (.leaf 31) (.leaf 37))))) (.fork (.fork (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47))) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))) (.fork (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73))) (.fork (.leaf 79) (.fork (.leaf 83) (.leaf 89)))))) (.fork (.fork (.fork (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))) (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113)))) (.fork (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))) (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151))))) (.fork (.fork (.fork (.leaf 157) (.fork (.leaf 163) (.leaf 167))) (.fork (.leaf 173) (.fork (.leaf 179) (.leaf 181)))) (.fork (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))) (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 233)))))))

def check49 : Checked (test 49 36 branch49 = true) := ⟨by decide +kernel⟩

noncomputable def branch51 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.leaf 29) (.fork (.leaf 31) (.leaf 37))))) (.fork (.fork (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47))) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))) (.fork (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97)))))) (.fork (.fork (.fork (.fork (.leaf 101) (.fork (.leaf 103) (.leaf 107))) (.fork (.leaf 109) (.fork (.leaf 113) (.leaf 127)))) (.fork (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139))) (.fork (.fork (.leaf 149) (.leaf 151)) (.fork (.leaf 157) (.leaf 163))))) (.fork (.fork (.fork (.leaf 167) (.fork (.leaf 173) (.leaf 179))) (.fork (.leaf 181) (.fork (.leaf 191) (.leaf 193)))) (.fork (.fork (.leaf 197) (.fork (.leaf 199) (.leaf 211))) (.fork (.fork (.leaf 223) (.leaf 227)) (.fork (.leaf 229) (.leaf 263)))))))

def check51 : Checked (test 51 10 branch51 = true) := ⟨by decide +kernel⟩

noncomputable def branch53 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))))) (.fork (.fork (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53))) (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67)))) (.fork (.fork (.leaf 71) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.leaf 101)))))) (.fork (.fork (.fork (.fork (.leaf 103) (.fork (.leaf 107) (.leaf 109))) (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131)))) (.fork (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149))) (.fork (.fork (.leaf 151) (.leaf 157)) (.fork (.leaf 163) (.leaf 167))))) (.fork (.fork (.fork (.leaf 173) (.fork (.leaf 179) (.leaf 181))) (.fork (.fork (.leaf 191) (.leaf 193)) (.fork (.leaf 197) (.leaf 199)))) (.fork (.fork (.leaf 211) (.fork (.leaf 223) (.leaf 227))) (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.leaf 281)))))))

def check53 : Checked (test 53 10 branch53 = true) := ⟨by decide +kernel⟩

noncomputable def branch55 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))))) (.fork (.fork (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53))) (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71)))) (.fork (.fork (.leaf 73) (.fork (.leaf 79) (.leaf 83))) (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.leaf 103)))))) (.fork (.fork (.fork (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113))) (.fork (.fork (.leaf 127) (.leaf 131)) (.fork (.leaf 137) (.leaf 139)))) (.fork (.fork (.leaf 149) (.fork (.leaf 151) (.leaf 157))) (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179))))) (.fork (.fork (.fork (.leaf 181) (.fork (.leaf 191) (.leaf 193))) (.fork (.fork (.leaf 197) (.leaf 199)) (.fork (.leaf 211) (.leaf 223)))) (.fork (.fork (.leaf 227) (.fork (.leaf 229) (.leaf 233))) (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.leaf 367)))))))

def check55 : Checked (test 55 22 branch55 = true) := ⟨by decide +kernel⟩

noncomputable def branch57 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))) (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.leaf 43))))) (.fork (.fork (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59))) (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73)))) (.fork (.fork (.leaf 79) (.fork (.leaf 83) (.leaf 89))) (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107)))))) (.fork (.fork (.fork (.fork (.leaf 109) (.fork (.leaf 113) (.leaf 127))) (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.leaf 149)))) (.fork (.fork (.leaf 151) (.fork (.leaf 157) (.leaf 163))) (.fork (.fork (.leaf 167) (.leaf 173)) (.fork (.leaf 179) (.leaf 181))))) (.fork (.fork (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))) (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227)))) (.fork (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.leaf 241))) (.fork (.fork (.leaf 251) (.leaf 257)) (.fork (.leaf 263) (.leaf 359)))))))

def check57 : Checked (test 57 32 branch57 = true) := ⟨by decide +kernel⟩

noncomputable def branch59 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))) (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.leaf 43))))) (.fork (.fork (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59))) (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73)))) (.fork (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97))) (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.leaf 109)))))) (.fork (.fork (.fork (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131))) (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.leaf 151)))) (.fork (.fork (.fork (.leaf 157) (.leaf 163)) (.fork (.leaf 167) (.leaf 173))) (.fork (.fork (.leaf 179) (.leaf 181)) (.fork (.leaf 191) (.leaf 193))))) (.fork (.fork (.fork (.leaf 197) (.fork (.leaf 199) (.leaf 211))) (.fork (.fork (.leaf 223) (.leaf 227)) (.fork (.leaf 229) (.leaf 233)))) (.fork (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.leaf 257))) (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.leaf 347)))))))

def check59 : Checked (test 59 22 branch59 = true) := ⟨by decide +kernel⟩

noncomputable def branch61 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.fork (.leaf 19) (.leaf 23)) (.fork (.leaf 29) (.leaf 31))) (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.leaf 47))))) (.fork (.fork (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61))) (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79)))) (.fork (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.leaf 101))) (.fork (.fork (.leaf 103) (.leaf 107)) (.fork (.leaf 109) (.leaf 113)))))) (.fork (.fork (.fork (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))) (.fork (.fork (.leaf 139) (.leaf 149)) (.fork (.leaf 151) (.leaf 157)))) (.fork (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179))) (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.leaf 197))))) (.fork (.fork (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227))) (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.leaf 241)))) (.fork (.fork (.fork (.leaf 251) (.leaf 257)) (.fork (.leaf 263) (.leaf 269))) (.fork (.fork (.leaf 271) (.leaf 277)) (.fork (.leaf 281) (.leaf 359)))))))

def check61 : Checked (test 61 22 branch61 = true) := ⟨by decide +kernel⟩

noncomputable def branch63 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.fork (.leaf 19) (.leaf 23)) (.fork (.leaf 29) (.leaf 31))) (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.leaf 47))))) (.fork (.fork (.fork (.fork (.leaf 53) (.leaf 59)) (.fork (.leaf 61) (.leaf 67))) (.fork (.fork (.leaf 71) (.leaf 73)) (.fork (.leaf 79) (.leaf 83)))) (.fork (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.leaf 103))) (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.leaf 127)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.leaf 149))) (.fork (.fork (.leaf 151) (.leaf 157)) (.fork (.leaf 163) (.leaf 167)))) (.fork (.fork (.fork (.leaf 173) (.leaf 179)) (.fork (.leaf 181) (.leaf 191))) (.fork (.fork (.leaf 193) (.leaf 197)) (.fork (.leaf 199) (.leaf 211))))) (.fork (.fork (.fork (.fork (.leaf 223) (.leaf 227)) (.fork (.leaf 229) (.leaf 233))) (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.leaf 257)))) (.fork (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.leaf 277))) (.fork (.fork (.leaf 281) (.leaf 283)) (.fork (.leaf 293) (.leaf 433)))))))

def check63 : Checked (test 63 22 branch63 = true) := ⟨by decide +kernel⟩

noncomputable def branch65 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.leaf 53))))) (.fork (.fork (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71))) (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.leaf 89)))) (.fork (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107))) (.fork (.fork (.leaf 109) (.leaf 113)) (.fork (.leaf 127) (.leaf 131)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.leaf 151))) (.fork (.fork (.leaf 157) (.leaf 163)) (.fork (.leaf 167) (.leaf 173)))) (.fork (.fork (.fork (.leaf 179) (.leaf 181)) (.fork (.leaf 191) (.leaf 193))) (.fork (.fork (.leaf 197) (.leaf 199)) (.fork (.leaf 211) (.leaf 223))))) (.fork (.fork (.fork (.fork (.leaf 227) (.leaf 229)) (.fork (.leaf 233) (.leaf 239))) (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.leaf 263)))) (.fork (.fork (.fork (.leaf 269) (.leaf 271)) (.fork (.leaf 277) (.leaf 281))) (.fork (.fork (.leaf 283) (.leaf 293)) (.fork (.leaf 307) (.fork (.leaf 311) (.leaf 479))))))))

def check65 : Checked (test 65 56 branch65 = true) := ⟨by decide +kernel⟩

noncomputable def branch67 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.leaf 53))))) (.fork (.fork (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71))) (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.leaf 89)))) (.fork (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107))) (.fork (.fork (.leaf 109) (.leaf 113)) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 139) (.leaf 149)) (.fork (.leaf 151) (.leaf 157))) (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179)))) (.fork (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.leaf 197))) (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.fork (.leaf 227) (.leaf 229)))))) (.fork (.fork (.fork (.fork (.leaf 233) (.leaf 239)) (.fork (.leaf 241) (.leaf 251))) (.fork (.fork (.leaf 257) (.leaf 263)) (.fork (.leaf 269) (.leaf 271)))) (.fork (.fork (.fork (.leaf 277) (.leaf 281)) (.fork (.leaf 283) (.leaf 293))) (.fork (.fork (.leaf 307) (.leaf 311)) (.fork (.leaf 313) (.fork (.leaf 317) (.leaf 383))))))))

def check67 : Checked (test 67 8 branch67 = true) := ⟨by decide +kernel⟩

noncomputable def branch69 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))))) (.fork (.fork (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97)))) (.fork (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.leaf 109))) (.fork (.fork (.leaf 113) (.leaf 127)) (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 149) (.leaf 151)) (.fork (.leaf 157) (.leaf 163))) (.fork (.fork (.leaf 167) (.leaf 173)) (.fork (.leaf 179) (.leaf 181)))) (.fork (.fork (.fork (.leaf 191) (.leaf 193)) (.fork (.leaf 197) (.leaf 199))) (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.fork (.leaf 229) (.leaf 233)))))) (.fork (.fork (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.leaf 257))) (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281))))) (.fork (.fork (.fork (.leaf 283) (.leaf 293)) (.fork (.leaf 307) (.leaf 311))) (.fork (.fork (.leaf 313) (.leaf 317)) (.fork (.leaf 331) (.fork (.leaf 337) (.leaf 349))))))))

def check69 : Checked (test 69 64 branch69 = true) := ⟨by decide +kernel⟩

noncomputable def branch71 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))))) (.fork (.fork (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.fork (.leaf 97) (.leaf 101))))) (.fork (.fork (.fork (.leaf 103) (.leaf 107)) (.fork (.leaf 109) (.leaf 113))) (.fork (.fork (.leaf 127) (.leaf 131)) (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 151) (.leaf 157)) (.fork (.leaf 163) (.leaf 167))) (.fork (.fork (.leaf 173) (.leaf 179)) (.fork (.leaf 181) (.fork (.leaf 191) (.leaf 193))))) (.fork (.fork (.fork (.leaf 197) (.leaf 199)) (.fork (.leaf 211) (.leaf 223))) (.fork (.fork (.leaf 227) (.leaf 229)) (.fork (.leaf 233) (.fork (.leaf 239) (.leaf 241)))))) (.fork (.fork (.fork (.fork (.leaf 251) (.leaf 257)) (.fork (.leaf 263) (.leaf 269))) (.fork (.fork (.leaf 271) (.leaf 277)) (.fork (.leaf 281) (.fork (.leaf 283) (.leaf 293))))) (.fork (.fork (.fork (.leaf 307) (.leaf 311)) (.fork (.leaf 313) (.leaf 317))) (.fork (.fork (.leaf 331) (.leaf 337)) (.fork (.leaf 347) (.fork (.leaf 349) (.leaf 433))))))))

def check71 : Checked (test 71 10 branch71 = true) := ⟨by decide +kernel⟩

noncomputable def branch73 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))) (.fork (.fork (.leaf 43) (.leaf 47)) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))))) (.fork (.fork (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))))) (.fork (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.leaf 127))) (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 157) (.leaf 163)) (.fork (.leaf 167) (.leaf 173))) (.fork (.fork (.leaf 179) (.leaf 181)) (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))))) (.fork (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227))) (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.fork (.leaf 241) (.leaf 251)))))) (.fork (.fork (.fork (.fork (.leaf 257) (.leaf 263)) (.fork (.leaf 269) (.leaf 271))) (.fork (.fork (.leaf 277) (.leaf 281)) (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307))))) (.fork (.fork (.fork (.leaf 311) (.leaf 313)) (.fork (.leaf 317) (.fork (.leaf 331) (.leaf 337)))) (.fork (.fork (.leaf 347) (.leaf 349)) (.fork (.leaf 353) (.fork (.leaf 359) (.leaf 821))))))))

def check73 : Checked (test 73 8 branch73 = true) := ⟨by decide +kernel⟩

noncomputable def branch75 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))) (.fork (.fork (.leaf 43) (.leaf 47)) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))))) (.fork (.fork (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))))) (.fork (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131)))) (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.fork (.leaf 151) (.leaf 157))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179))) (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.fork (.leaf 197) (.leaf 199))))) (.fork (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.fork (.leaf 229) (.leaf 233)))) (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.fork (.leaf 257) (.leaf 263)))))) (.fork (.fork (.fork (.fork (.leaf 269) (.leaf 271)) (.fork (.leaf 277) (.leaf 281))) (.fork (.fork (.leaf 283) (.leaf 293)) (.fork (.leaf 307) (.fork (.leaf 311) (.leaf 313))))) (.fork (.fork (.fork (.leaf 317) (.leaf 331)) (.fork (.leaf 337) (.fork (.leaf 347) (.leaf 349)))) (.fork (.fork (.leaf 353) (.leaf 359)) (.fork (.leaf 367) (.fork (.leaf 373) (.leaf 401))))))))

def check75 : Checked (test 75 20 branch75 = true) := ⟨by decide +kernel⟩

noncomputable def branch77 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.fork (.leaf 41) (.leaf 43)))) (.fork (.fork (.leaf 47) (.leaf 53)) (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67)))))) (.fork (.fork (.fork (.fork (.leaf 71) (.leaf 73)) (.fork (.leaf 79) (.leaf 83))) (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.fork (.leaf 103) (.leaf 107))))) (.fork (.fork (.fork (.leaf 109) (.leaf 113)) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137)))) (.fork (.fork (.leaf 139) (.leaf 149)) (.fork (.leaf 151) (.fork (.leaf 157) (.leaf 163))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 167) (.leaf 173)) (.fork (.leaf 179) (.leaf 181))) (.fork (.fork (.leaf 191) (.leaf 193)) (.fork (.leaf 197) (.fork (.leaf 199) (.leaf 211))))) (.fork (.fork (.fork (.leaf 223) (.leaf 227)) (.fork (.leaf 229) (.fork (.leaf 233) (.leaf 239)))) (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.fork (.leaf 263) (.leaf 269)))))) (.fork (.fork (.fork (.fork (.leaf 271) (.leaf 277)) (.fork (.leaf 281) (.fork (.leaf 283) (.leaf 293)))) (.fork (.fork (.leaf 307) (.leaf 311)) (.fork (.leaf 313) (.fork (.leaf 317) (.leaf 331))))) (.fork (.fork (.fork (.leaf 337) (.leaf 347)) (.fork (.leaf 349) (.fork (.leaf 353) (.leaf 359)))) (.fork (.fork (.leaf 367) (.leaf 373)) (.fork (.leaf 379) (.fork (.leaf 383) (.leaf 557))))))))

def check77 : Checked (test 77 10 branch77 = true) := ⟨by decide +kernel⟩

noncomputable def branch79 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.fork (.leaf 41) (.leaf 43)))) (.fork (.fork (.leaf 47) (.leaf 53)) (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67)))))) (.fork (.fork (.fork (.fork (.leaf 71) (.leaf 73)) (.fork (.leaf 79) (.fork (.leaf 83) (.leaf 89)))) (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.fork (.leaf 107) (.leaf 109))))) (.fork (.fork (.fork (.leaf 113) (.leaf 127)) (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139)))) (.fork (.fork (.leaf 149) (.leaf 151)) (.fork (.leaf 157) (.fork (.leaf 163) (.leaf 167))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 173) (.leaf 179)) (.fork (.leaf 181) (.fork (.leaf 191) (.leaf 193)))) (.fork (.fork (.leaf 197) (.leaf 199)) (.fork (.leaf 211) (.fork (.leaf 223) (.leaf 227))))) (.fork (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.fork (.leaf 241) (.leaf 251)))) (.fork (.fork (.leaf 257) (.leaf 263)) (.fork (.leaf 269) (.fork (.leaf 271) (.leaf 277)))))) (.fork (.fork (.fork (.fork (.leaf 281) (.leaf 283)) (.fork (.leaf 293) (.fork (.leaf 307) (.leaf 311)))) (.fork (.fork (.leaf 313) (.leaf 317)) (.fork (.leaf 331) (.fork (.leaf 337) (.leaf 347))))) (.fork (.fork (.fork (.leaf 349) (.leaf 353)) (.fork (.leaf 359) (.fork (.leaf 367) (.leaf 373)))) (.fork (.fork (.leaf 379) (.leaf 383)) (.fork (.leaf 389) (.fork (.leaf 397) (.leaf 487))))))))

def check79 : Checked (test 79 8 branch79 = true) := ⟨by decide +kernel⟩

noncomputable def branch81 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.leaf 17)) (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))))) (.fork (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47)))) (.fork (.fork (.leaf 53) (.leaf 59)) (.fork (.leaf 61) (.fork (.leaf 67) (.leaf 71)))))) (.fork (.fork (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.fork (.leaf 89) (.leaf 97)))) (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113))))) (.fork (.fork (.fork (.leaf 127) (.leaf 131)) (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149)))) (.fork (.fork (.leaf 151) (.leaf 157)) (.fork (.leaf 163) (.fork (.leaf 167) (.leaf 173))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 179) (.leaf 181)) (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197)))) (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.fork (.leaf 227) (.leaf 229))))) (.fork (.fork (.fork (.leaf 233) (.leaf 239)) (.fork (.leaf 241) (.fork (.leaf 251) (.leaf 257)))) (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281)))))) (.fork (.fork (.fork (.fork (.leaf 283) (.leaf 293)) (.fork (.leaf 307) (.fork (.leaf 311) (.leaf 313)))) (.fork (.fork (.leaf 317) (.leaf 331)) (.fork (.leaf 337) (.fork (.leaf 347) (.leaf 349))))) (.fork (.fork (.fork (.leaf 353) (.leaf 359)) (.fork (.leaf 367) (.fork (.leaf 373) (.leaf 379)))) (.fork (.fork (.leaf 383) (.fork (.leaf 389) (.leaf 397))) (.fork (.leaf 401) (.fork (.leaf 409) (.leaf 1117))))))))

def check81 : Checked (test 81 4 branch81 = true) := ⟨by decide +kernel⟩

noncomputable def branch83 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.leaf 17)) (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))))) (.fork (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47)))) (.fork (.fork (.leaf 53) (.leaf 59)) (.fork (.leaf 61) (.fork (.leaf 67) (.leaf 71)))))) (.fork (.fork (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.fork (.leaf 89) (.leaf 97)))) (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113))))) (.fork (.fork (.fork (.leaf 127) (.leaf 131)) (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149)))) (.fork (.fork (.leaf 151) (.fork (.leaf 157) (.leaf 163))) (.fork (.leaf 167) (.fork (.leaf 173) (.leaf 179))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.fork (.leaf 197) (.leaf 199)))) (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.fork (.leaf 229) (.leaf 233))))) (.fork (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.fork (.leaf 257) (.leaf 263)))) (.fork (.fork (.leaf 269) (.fork (.leaf 271) (.leaf 277))) (.fork (.leaf 281) (.fork (.leaf 283) (.leaf 293)))))) (.fork (.fork (.fork (.fork (.leaf 307) (.leaf 311)) (.fork (.leaf 313) (.fork (.leaf 317) (.leaf 331)))) (.fork (.fork (.leaf 337) (.leaf 347)) (.fork (.leaf 349) (.fork (.leaf 353) (.leaf 359))))) (.fork (.fork (.fork (.leaf 367) (.leaf 373)) (.fork (.leaf 379) (.fork (.leaf 383) (.leaf 389)))) (.fork (.fork (.leaf 397) (.fork (.leaf 401) (.leaf 409))) (.fork (.leaf 419) (.fork (.leaf 421) (.leaf 719))))))))

def check83 : Checked (test 83 10 branch83 = true) := ⟨by decide +kernel⟩

noncomputable def branch85 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.leaf 17)) (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))))) (.fork (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47)))) (.fork (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61))) (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73)))))) (.fork (.fork (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.fork (.leaf 97) (.leaf 101)))) (.fork (.fork (.leaf 103) (.leaf 107)) (.fork (.leaf 109) (.fork (.leaf 113) (.leaf 127))))) (.fork (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151)))) (.fork (.fork (.leaf 157) (.fork (.leaf 163) (.leaf 167))) (.fork (.leaf 173) (.fork (.leaf 179) (.leaf 181))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 191) (.leaf 193)) (.fork (.leaf 197) (.fork (.leaf 199) (.leaf 211)))) (.fork (.fork (.leaf 223) (.leaf 227)) (.fork (.leaf 229) (.fork (.leaf 233) (.leaf 239))))) (.fork (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.fork (.leaf 263) (.leaf 269)))) (.fork (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281))) (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307)))))) (.fork (.fork (.fork (.fork (.leaf 311) (.leaf 313)) (.fork (.leaf 317) (.fork (.leaf 331) (.leaf 337)))) (.fork (.fork (.leaf 347) (.fork (.leaf 349) (.leaf 353))) (.fork (.leaf 359) (.fork (.leaf 367) (.leaf 373))))) (.fork (.fork (.fork (.leaf 379) (.leaf 383)) (.fork (.leaf 389) (.fork (.leaf 397) (.leaf 401)))) (.fork (.fork (.leaf 409) (.fork (.leaf 419) (.leaf 421))) (.fork (.leaf 431) (.fork (.leaf 433) (.leaf 743))))))))

def check85 : Checked (test 85 6 branch85 = true) := ⟨by decide +kernel⟩

noncomputable def branch87 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.leaf 17)) (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))))) (.fork (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47)))) (.fork (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61))) (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73)))))) (.fork (.fork (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.fork (.leaf 97) (.leaf 101)))) (.fork (.fork (.leaf 103) (.fork (.leaf 107) (.leaf 109))) (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131))))) (.fork (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.fork (.leaf 151) (.leaf 157)))) (.fork (.fork (.leaf 163) (.fork (.leaf 167) (.leaf 173))) (.fork (.leaf 179) (.fork (.leaf 181) (.leaf 191))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 193) (.leaf 197)) (.fork (.leaf 199) (.fork (.leaf 211) (.leaf 223)))) (.fork (.fork (.leaf 227) (.fork (.leaf 229) (.leaf 233))) (.fork (.leaf 239) (.fork (.leaf 241) (.leaf 251))))) (.fork (.fork (.fork (.leaf 257) (.leaf 263)) (.fork (.leaf 269) (.fork (.leaf 271) (.leaf 277)))) (.fork (.fork (.leaf 281) (.fork (.leaf 283) (.leaf 293))) (.fork (.leaf 307) (.fork (.leaf 311) (.leaf 313)))))) (.fork (.fork (.fork (.fork (.leaf 317) (.leaf 331)) (.fork (.leaf 337) (.fork (.leaf 347) (.leaf 349)))) (.fork (.fork (.leaf 353) (.fork (.leaf 359) (.leaf 367))) (.fork (.leaf 373) (.fork (.leaf 379) (.leaf 383))))) (.fork (.fork (.fork (.leaf 389) (.leaf 397)) (.fork (.leaf 401) (.fork (.leaf 409) (.leaf 419)))) (.fork (.fork (.leaf 421) (.fork (.leaf 431) (.leaf 433))) (.fork (.leaf 439) (.fork (.leaf 443) (.leaf 457))))))))

def check87 : Checked (test 87 20 branch87 = true) := ⟨by decide +kernel⟩

noncomputable def branch89 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.fork (.leaf 17) (.leaf 19))) (.fork (.leaf 23) (.fork (.leaf 29) (.leaf 31))))) (.fork (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53)))) (.fork (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67))) (.fork (.leaf 71) (.fork (.leaf 73) (.leaf 79)))))) (.fork (.fork (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103)))) (.fork (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113))) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))))) (.fork (.fork (.fork (.leaf 139) (.leaf 149)) (.fork (.leaf 151) (.fork (.leaf 157) (.leaf 163)))) (.fork (.fork (.leaf 167) (.fork (.leaf 173) (.leaf 179))) (.fork (.leaf 181) (.fork (.leaf 191) (.leaf 193))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 197) (.leaf 199)) (.fork (.leaf 211) (.fork (.leaf 223) (.leaf 227)))) (.fork (.fork (.leaf 229) (.fork (.leaf 233) (.leaf 239))) (.fork (.leaf 241) (.fork (.leaf 251) (.leaf 257))))) (.fork (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281)))) (.fork (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307))) (.fork (.leaf 311) (.fork (.leaf 313) (.leaf 317)))))) (.fork (.fork (.fork (.fork (.leaf 331) (.leaf 337)) (.fork (.leaf 347) (.fork (.leaf 349) (.leaf 353)))) (.fork (.fork (.leaf 359) (.fork (.leaf 367) (.leaf 373))) (.fork (.leaf 379) (.fork (.leaf 383) (.leaf 389))))) (.fork (.fork (.fork (.leaf 397) (.fork (.leaf 401) (.leaf 409))) (.fork (.leaf 419) (.fork (.leaf 421) (.leaf 431)))) (.fork (.fork (.leaf 433) (.fork (.leaf 439) (.leaf 443))) (.fork (.leaf 449) (.fork (.leaf 457) (.leaf 719))))))))

def check89 : Checked (test 89 72 branch89 = true) := ⟨by decide +kernel⟩

noncomputable def branch91 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.fork (.leaf 17) (.leaf 19))) (.fork (.leaf 23) (.fork (.leaf 29) (.leaf 31))))) (.fork (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53)))) (.fork (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67))) (.fork (.leaf 71) (.fork (.leaf 73) (.leaf 79)))))) (.fork (.fork (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103)))) (.fork (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113))) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))))) (.fork (.fork (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151))) (.fork (.leaf 157) (.fork (.leaf 163) (.leaf 167)))) (.fork (.fork (.leaf 173) (.fork (.leaf 179) (.leaf 181))) (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.fork (.leaf 227) (.leaf 229)))) (.fork (.fork (.leaf 233) (.fork (.leaf 239) (.leaf 241))) (.fork (.leaf 251) (.fork (.leaf 257) (.leaf 263))))) (.fork (.fork (.fork (.leaf 269) (.fork (.leaf 271) (.leaf 277))) (.fork (.leaf 281) (.fork (.leaf 283) (.leaf 293)))) (.fork (.fork (.leaf 307) (.fork (.leaf 311) (.leaf 313))) (.fork (.leaf 317) (.fork (.leaf 331) (.leaf 337)))))) (.fork (.fork (.fork (.fork (.leaf 347) (.leaf 349)) (.fork (.leaf 353) (.fork (.leaf 359) (.leaf 367)))) (.fork (.fork (.leaf 373) (.fork (.leaf 379) (.leaf 383))) (.fork (.leaf 389) (.fork (.leaf 397) (.leaf 401))))) (.fork (.fork (.fork (.leaf 409) (.fork (.leaf 419) (.leaf 421))) (.fork (.leaf 431) (.fork (.leaf 433) (.leaf 439)))) (.fork (.fork (.leaf 443) (.fork (.leaf 449) (.leaf 457))) (.fork (.leaf 461) (.fork (.leaf 463) (.leaf 503))))))))

def check91 : Checked (test 91 4 branch91 = true) := ⟨by decide +kernel⟩

noncomputable def branch93 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.fork (.leaf 17) (.leaf 19))) (.fork (.leaf 23) (.fork (.leaf 29) (.leaf 31))))) (.fork (.fork (.fork (.leaf 37) (.fork (.leaf 41) (.leaf 43))) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))) (.fork (.fork (.leaf 61) (.fork (.leaf 67) (.leaf 71))) (.fork (.leaf 73) (.fork (.leaf 79) (.leaf 83)))))) (.fork (.fork (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.fork (.leaf 103) (.leaf 107)))) (.fork (.fork (.leaf 109) (.fork (.leaf 113) (.leaf 127))) (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139))))) (.fork (.fork (.fork (.leaf 149) (.fork (.leaf 151) (.leaf 157))) (.fork (.leaf 163) (.fork (.leaf 167) (.leaf 173)))) (.fork (.fork (.leaf 179) (.fork (.leaf 181) (.leaf 191))) (.fork (.leaf 193) (.fork (.leaf 197) (.leaf 199))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.fork (.leaf 229) (.leaf 233)))) (.fork (.fork (.leaf 239) (.fork (.leaf 241) (.leaf 251))) (.fork (.leaf 257) (.fork (.leaf 263) (.leaf 269))))) (.fork (.fork (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281))) (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307)))) (.fork (.fork (.leaf 311) (.fork (.leaf 313) (.leaf 317))) (.fork (.leaf 331) (.fork (.leaf 337) (.leaf 347)))))) (.fork (.fork (.fork (.fork (.leaf 349) (.fork (.leaf 353) (.leaf 359))) (.fork (.leaf 367) (.fork (.leaf 373) (.leaf 379)))) (.fork (.fork (.leaf 383) (.fork (.leaf 389) (.leaf 397))) (.fork (.leaf 401) (.fork (.leaf 409) (.leaf 419))))) (.fork (.fork (.fork (.leaf 421) (.fork (.leaf 431) (.leaf 433))) (.fork (.leaf 439) (.fork (.leaf 443) (.leaf 449)))) (.fork (.fork (.leaf 457) (.fork (.leaf 461) (.leaf 463))) (.fork (.leaf 467) (.fork (.leaf 479) (.leaf 773))))))))

def check93 : Checked (test 93 56 branch93 = true) := ⟨by decide +kernel⟩

noncomputable def branch95 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.fork (.leaf 7) (.leaf 11)))) (.fork (.fork (.leaf 13) (.fork (.leaf 17) (.leaf 19))) (.fork (.leaf 23) (.fork (.leaf 29) (.leaf 31))))) (.fork (.fork (.fork (.leaf 37) (.fork (.leaf 41) (.leaf 43))) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))) (.fork (.fork (.leaf 61) (.fork (.leaf 67) (.leaf 71))) (.fork (.leaf 73) (.fork (.leaf 79) (.leaf 83)))))) (.fork (.fork (.fork (.fork (.leaf 89) (.fork (.leaf 97) (.leaf 101))) (.fork (.leaf 103) (.fork (.leaf 107) (.leaf 109)))) (.fork (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131))) (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149))))) (.fork (.fork (.fork (.leaf 151) (.fork (.leaf 157) (.leaf 163))) (.fork (.leaf 167) (.fork (.leaf 173) (.leaf 179)))) (.fork (.fork (.leaf 181) (.fork (.leaf 191) (.leaf 193))) (.fork (.leaf 197) (.fork (.leaf 199) (.leaf 211))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 223) (.fork (.leaf 227) (.leaf 229))) (.fork (.leaf 233) (.fork (.leaf 239) (.leaf 241)))) (.fork (.fork (.leaf 251) (.fork (.leaf 257) (.leaf 263))) (.fork (.leaf 269) (.fork (.leaf 271) (.leaf 277))))) (.fork (.fork (.fork (.leaf 281) (.fork (.leaf 283) (.leaf 293))) (.fork (.leaf 307) (.fork (.leaf 311) (.leaf 313)))) (.fork (.fork (.leaf 317) (.fork (.leaf 331) (.leaf 337))) (.fork (.leaf 347) (.fork (.leaf 349) (.leaf 353)))))) (.fork (.fork (.fork (.fork (.leaf 359) (.fork (.leaf 367) (.leaf 373))) (.fork (.leaf 379) (.fork (.leaf 383) (.leaf 389)))) (.fork (.fork (.leaf 397) (.fork (.leaf 401) (.leaf 409))) (.fork (.leaf 419) (.fork (.leaf 421) (.leaf 431))))) (.fork (.fork (.fork (.leaf 433) (.fork (.leaf 439) (.leaf 443))) (.fork (.leaf 449) (.fork (.leaf 457) (.leaf 461)))) (.fork (.fork (.leaf 463) (.fork (.leaf 467) (.leaf 479))) (.fork (.leaf 487) (.fork (.leaf 491) (.leaf 761))))))))

def check95 : Checked (test 95 24 branch95 = true) := ⟨by decide +kernel⟩

noncomputable def branch97 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.leaf 29) (.fork (.leaf 31) (.leaf 37))))) (.fork (.fork (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47))) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))) (.fork (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73))) (.fork (.leaf 79) (.fork (.leaf 83) (.leaf 89)))))) (.fork (.fork (.fork (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))) (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113)))) (.fork (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))) (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151))))) (.fork (.fork (.fork (.leaf 157) (.fork (.leaf 163) (.leaf 167))) (.fork (.leaf 173) (.fork (.leaf 179) (.leaf 181)))) (.fork (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))) (.fork (.leaf 199) (.fork (.leaf 211) (.leaf 223))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 227) (.fork (.leaf 229) (.leaf 233))) (.fork (.leaf 239) (.fork (.leaf 241) (.leaf 251)))) (.fork (.fork (.leaf 257) (.fork (.leaf 263) (.leaf 269))) (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281))))) (.fork (.fork (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307))) (.fork (.leaf 311) (.fork (.leaf 313) (.leaf 317)))) (.fork (.fork (.leaf 331) (.fork (.leaf 337) (.leaf 347))) (.fork (.leaf 349) (.fork (.leaf 353) (.leaf 359)))))) (.fork (.fork (.fork (.fork (.leaf 367) (.fork (.leaf 373) (.leaf 379))) (.fork (.leaf 383) (.fork (.leaf 389) (.leaf 397)))) (.fork (.fork (.leaf 401) (.fork (.leaf 409) (.leaf 419))) (.fork (.leaf 421) (.fork (.leaf 431) (.leaf 433))))) (.fork (.fork (.fork (.leaf 439) (.fork (.leaf 443) (.leaf 449))) (.fork (.leaf 457) (.fork (.leaf 461) (.leaf 463)))) (.fork (.fork (.leaf 467) (.fork (.leaf 479) (.leaf 487))) (.fork (.fork (.leaf 491) (.leaf 499)) (.fork (.leaf 503) (.leaf 739))))))))

def check97 : Checked (test 97 20 branch97 = true) := ⟨by decide +kernel⟩

noncomputable def branch99 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.leaf 29) (.fork (.leaf 31) (.leaf 37))))) (.fork (.fork (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47))) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))) (.fork (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73))) (.fork (.leaf 79) (.fork (.leaf 83) (.leaf 89)))))) (.fork (.fork (.fork (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))) (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113)))) (.fork (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))) (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151))))) (.fork (.fork (.fork (.leaf 157) (.fork (.leaf 163) (.leaf 167))) (.fork (.leaf 173) (.fork (.leaf 179) (.leaf 181)))) (.fork (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))) (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 229) (.fork (.leaf 233) (.leaf 239))) (.fork (.leaf 241) (.fork (.leaf 251) (.leaf 257)))) (.fork (.fork (.leaf 263) (.fork (.leaf 269) (.leaf 271))) (.fork (.leaf 277) (.fork (.leaf 281) (.leaf 283))))) (.fork (.fork (.fork (.leaf 293) (.fork (.leaf 307) (.leaf 311))) (.fork (.leaf 313) (.fork (.leaf 317) (.leaf 331)))) (.fork (.fork (.leaf 337) (.fork (.leaf 347) (.leaf 349))) (.fork (.fork (.leaf 353) (.leaf 359)) (.fork (.leaf 367) (.leaf 373)))))) (.fork (.fork (.fork (.fork (.leaf 379) (.fork (.leaf 383) (.leaf 389))) (.fork (.leaf 397) (.fork (.leaf 401) (.leaf 409)))) (.fork (.fork (.leaf 419) (.fork (.leaf 421) (.leaf 431))) (.fork (.leaf 433) (.fork (.leaf 439) (.leaf 443))))) (.fork (.fork (.fork (.leaf 449) (.fork (.leaf 457) (.leaf 461))) (.fork (.leaf 463) (.fork (.leaf 467) (.leaf 479)))) (.fork (.fork (.leaf 487) (.fork (.leaf 491) (.leaf 499))) (.fork (.fork (.leaf 503) (.leaf 509)) (.fork (.leaf 521) (.leaf 701))))))))

def check99 : Checked (test 99 26 branch99 = true) := ⟨by decide +kernel⟩

noncomputable def branch101 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.leaf 29) (.fork (.leaf 31) (.leaf 37))))) (.fork (.fork (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47))) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))) (.fork (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97)))))) (.fork (.fork (.fork (.fork (.leaf 101) (.fork (.leaf 103) (.leaf 107))) (.fork (.leaf 109) (.fork (.leaf 113) (.leaf 127)))) (.fork (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139))) (.fork (.leaf 149) (.fork (.leaf 151) (.leaf 157))))) (.fork (.fork (.fork (.leaf 163) (.fork (.leaf 167) (.leaf 173))) (.fork (.leaf 179) (.fork (.leaf 181) (.leaf 191)))) (.fork (.fork (.leaf 193) (.fork (.leaf 197) (.leaf 199))) (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.leaf 229))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 233) (.fork (.leaf 239) (.leaf 241))) (.fork (.leaf 251) (.fork (.leaf 257) (.leaf 263)))) (.fork (.fork (.leaf 269) (.fork (.leaf 271) (.leaf 277))) (.fork (.leaf 281) (.fork (.leaf 283) (.leaf 293))))) (.fork (.fork (.fork (.leaf 307) (.fork (.leaf 311) (.leaf 313))) (.fork (.leaf 317) (.fork (.leaf 331) (.leaf 337)))) (.fork (.fork (.leaf 347) (.fork (.leaf 349) (.leaf 353))) (.fork (.fork (.leaf 359) (.leaf 367)) (.fork (.leaf 373) (.leaf 379)))))) (.fork (.fork (.fork (.fork (.leaf 383) (.fork (.leaf 389) (.leaf 397))) (.fork (.leaf 401) (.fork (.leaf 409) (.leaf 419)))) (.fork (.fork (.leaf 421) (.fork (.leaf 431) (.leaf 433))) (.fork (.fork (.leaf 439) (.leaf 443)) (.fork (.leaf 449) (.leaf 457))))) (.fork (.fork (.fork (.leaf 461) (.fork (.leaf 463) (.leaf 467))) (.fork (.leaf 479) (.fork (.leaf 487) (.leaf 491)))) (.fork (.fork (.leaf 499) (.fork (.leaf 503) (.leaf 509))) (.fork (.fork (.leaf 521) (.leaf 523)) (.fork (.leaf 541) (.leaf 811))))))))

def check101 : Checked (test 101 6 branch101 = true) := ⟨by decide +kernel⟩

noncomputable def branch103 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.leaf 29) (.fork (.leaf 31) (.leaf 37))))) (.fork (.fork (.fork (.leaf 41) (.fork (.leaf 43) (.leaf 47))) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))) (.fork (.fork (.leaf 67) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97)))))) (.fork (.fork (.fork (.fork (.leaf 101) (.fork (.leaf 103) (.leaf 107))) (.fork (.leaf 109) (.fork (.leaf 113) (.leaf 127)))) (.fork (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139))) (.fork (.fork (.leaf 149) (.leaf 151)) (.fork (.leaf 157) (.leaf 163))))) (.fork (.fork (.fork (.leaf 167) (.fork (.leaf 173) (.leaf 179))) (.fork (.leaf 181) (.fork (.leaf 191) (.leaf 193)))) (.fork (.fork (.leaf 197) (.fork (.leaf 199) (.leaf 211))) (.fork (.fork (.leaf 223) (.leaf 227)) (.fork (.leaf 229) (.leaf 233))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 239) (.fork (.leaf 241) (.leaf 251))) (.fork (.leaf 257) (.fork (.leaf 263) (.leaf 269)))) (.fork (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281))) (.fork (.fork (.leaf 283) (.leaf 293)) (.fork (.leaf 307) (.leaf 311))))) (.fork (.fork (.fork (.leaf 313) (.fork (.leaf 317) (.leaf 331))) (.fork (.leaf 337) (.fork (.leaf 347) (.leaf 349)))) (.fork (.fork (.leaf 353) (.fork (.leaf 359) (.leaf 367))) (.fork (.fork (.leaf 373) (.leaf 379)) (.fork (.leaf 383) (.leaf 389)))))) (.fork (.fork (.fork (.fork (.leaf 397) (.fork (.leaf 401) (.leaf 409))) (.fork (.leaf 419) (.fork (.leaf 421) (.leaf 431)))) (.fork (.fork (.leaf 433) (.fork (.leaf 439) (.leaf 443))) (.fork (.fork (.leaf 449) (.leaf 457)) (.fork (.leaf 461) (.leaf 463))))) (.fork (.fork (.fork (.leaf 467) (.fork (.leaf 479) (.leaf 487))) (.fork (.leaf 491) (.fork (.leaf 499) (.leaf 503)))) (.fork (.fork (.leaf 509) (.fork (.leaf 521) (.leaf 523))) (.fork (.fork (.leaf 541) (.leaf 547)) (.fork (.leaf 557) (.leaf 719))))))))

def check103 : Checked (test 103 20 branch103 = true) := ⟨by decide +kernel⟩

noncomputable def branch105 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))))) (.fork (.fork (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53))) (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67)))) (.fork (.fork (.leaf 71) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.leaf 101)))))) (.fork (.fork (.fork (.fork (.leaf 103) (.fork (.leaf 107) (.leaf 109))) (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131)))) (.fork (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149))) (.fork (.fork (.leaf 151) (.leaf 157)) (.fork (.leaf 163) (.leaf 167))))) (.fork (.fork (.fork (.leaf 173) (.fork (.leaf 179) (.leaf 181))) (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197)))) (.fork (.fork (.leaf 199) (.fork (.leaf 211) (.leaf 223))) (.fork (.fork (.leaf 227) (.leaf 229)) (.fork (.leaf 233) (.leaf 239))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 241) (.fork (.leaf 251) (.leaf 257))) (.fork (.leaf 263) (.fork (.leaf 269) (.leaf 271)))) (.fork (.fork (.leaf 277) (.fork (.leaf 281) (.leaf 283))) (.fork (.fork (.leaf 293) (.leaf 307)) (.fork (.leaf 311) (.leaf 313))))) (.fork (.fork (.fork (.leaf 317) (.fork (.leaf 331) (.leaf 337))) (.fork (.leaf 347) (.fork (.leaf 349) (.leaf 353)))) (.fork (.fork (.leaf 359) (.fork (.leaf 367) (.leaf 373))) (.fork (.fork (.leaf 379) (.leaf 383)) (.fork (.leaf 389) (.leaf 397)))))) (.fork (.fork (.fork (.fork (.leaf 401) (.fork (.leaf 409) (.leaf 419))) (.fork (.leaf 421) (.fork (.leaf 431) (.leaf 433)))) (.fork (.fork (.leaf 439) (.fork (.leaf 443) (.leaf 449))) (.fork (.fork (.leaf 457) (.leaf 461)) (.fork (.leaf 463) (.leaf 467))))) (.fork (.fork (.fork (.leaf 479) (.fork (.leaf 487) (.leaf 491))) (.fork (.fork (.leaf 499) (.leaf 503)) (.fork (.leaf 509) (.leaf 521)))) (.fork (.fork (.leaf 523) (.fork (.leaf 541) (.leaf 547))) (.fork (.fork (.leaf 557) (.leaf 563)) (.fork (.leaf 569) (.leaf 709))))))))

def check105 : Checked (test 105 42 branch105 = true) := ⟨by decide +kernel⟩

noncomputable def branch107 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))))) (.fork (.fork (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53))) (.fork (.leaf 59) (.fork (.leaf 61) (.leaf 67)))) (.fork (.fork (.leaf 71) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.leaf 101)))))) (.fork (.fork (.fork (.fork (.leaf 103) (.fork (.leaf 107) (.leaf 109))) (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131)))) (.fork (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149))) (.fork (.fork (.leaf 151) (.leaf 157)) (.fork (.leaf 163) (.leaf 167))))) (.fork (.fork (.fork (.leaf 173) (.fork (.leaf 179) (.leaf 181))) (.fork (.fork (.leaf 191) (.leaf 193)) (.fork (.leaf 197) (.leaf 199)))) (.fork (.fork (.leaf 211) (.fork (.leaf 223) (.leaf 227))) (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.leaf 241))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 251) (.fork (.leaf 257) (.leaf 263))) (.fork (.leaf 269) (.fork (.leaf 271) (.leaf 277)))) (.fork (.fork (.leaf 281) (.fork (.leaf 283) (.leaf 293))) (.fork (.fork (.leaf 307) (.leaf 311)) (.fork (.leaf 313) (.leaf 317))))) (.fork (.fork (.fork (.leaf 331) (.fork (.leaf 337) (.leaf 347))) (.fork (.fork (.leaf 349) (.leaf 353)) (.fork (.leaf 359) (.leaf 367)))) (.fork (.fork (.leaf 373) (.fork (.leaf 379) (.leaf 383))) (.fork (.fork (.leaf 389) (.leaf 397)) (.fork (.leaf 401) (.leaf 409)))))) (.fork (.fork (.fork (.fork (.leaf 419) (.fork (.leaf 421) (.leaf 431))) (.fork (.leaf 433) (.fork (.leaf 439) (.leaf 443)))) (.fork (.fork (.leaf 449) (.fork (.leaf 457) (.leaf 461))) (.fork (.fork (.leaf 463) (.leaf 467)) (.fork (.leaf 479) (.leaf 487))))) (.fork (.fork (.fork (.leaf 491) (.fork (.leaf 499) (.leaf 503))) (.fork (.fork (.leaf 509) (.leaf 521)) (.fork (.leaf 523) (.leaf 541)))) (.fork (.fork (.leaf 547) (.fork (.leaf 557) (.leaf 563))) (.fork (.fork (.leaf 569) (.leaf 571)) (.fork (.leaf 577) (.leaf 641))))))))

def check107 : Checked (test 107 26 branch107 = true) := ⟨by decide +kernel⟩

noncomputable def branch109 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))))) (.fork (.fork (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53))) (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71)))) (.fork (.fork (.leaf 73) (.fork (.leaf 79) (.leaf 83))) (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.leaf 103)))))) (.fork (.fork (.fork (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113))) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137)))) (.fork (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151))) (.fork (.fork (.leaf 157) (.leaf 163)) (.fork (.leaf 167) (.leaf 173))))) (.fork (.fork (.fork (.leaf 179) (.fork (.leaf 181) (.leaf 191))) (.fork (.fork (.leaf 193) (.leaf 197)) (.fork (.leaf 199) (.leaf 211)))) (.fork (.fork (.leaf 223) (.fork (.leaf 227) (.leaf 229))) (.fork (.fork (.leaf 233) (.leaf 239)) (.fork (.leaf 241) (.leaf 251))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 257) (.fork (.leaf 263) (.leaf 269))) (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281)))) (.fork (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307))) (.fork (.fork (.leaf 311) (.leaf 313)) (.fork (.leaf 317) (.leaf 331))))) (.fork (.fork (.fork (.leaf 337) (.fork (.leaf 347) (.leaf 349))) (.fork (.fork (.leaf 353) (.leaf 359)) (.fork (.leaf 367) (.leaf 373)))) (.fork (.fork (.leaf 379) (.fork (.leaf 383) (.leaf 389))) (.fork (.fork (.leaf 397) (.leaf 401)) (.fork (.leaf 409) (.leaf 419)))))) (.fork (.fork (.fork (.fork (.leaf 421) (.fork (.leaf 431) (.leaf 433))) (.fork (.fork (.leaf 439) (.leaf 443)) (.fork (.leaf 449) (.leaf 457)))) (.fork (.fork (.leaf 461) (.fork (.leaf 463) (.leaf 467))) (.fork (.fork (.leaf 479) (.leaf 487)) (.fork (.leaf 491) (.leaf 499))))) (.fork (.fork (.fork (.leaf 503) (.fork (.leaf 509) (.leaf 521))) (.fork (.fork (.leaf 523) (.leaf 541)) (.fork (.leaf 547) (.leaf 557)))) (.fork (.fork (.leaf 563) (.fork (.leaf 569) (.leaf 571))) (.fork (.fork (.leaf 577) (.leaf 587)) (.fork (.leaf 593) (.leaf 1231))))))))

def check109 : Checked (test 109 64 branch109 = true) := ⟨by decide +kernel⟩

noncomputable def branch111 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.leaf 7) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))) (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))))) (.fork (.fork (.fork (.leaf 43) (.fork (.leaf 47) (.leaf 53))) (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71)))) (.fork (.fork (.leaf 73) (.fork (.leaf 79) (.leaf 83))) (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.leaf 103)))))) (.fork (.fork (.fork (.fork (.leaf 107) (.fork (.leaf 109) (.leaf 113))) (.fork (.fork (.leaf 127) (.leaf 131)) (.fork (.leaf 137) (.leaf 139)))) (.fork (.fork (.leaf 149) (.fork (.leaf 151) (.leaf 157))) (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179))))) (.fork (.fork (.fork (.leaf 181) (.fork (.leaf 191) (.leaf 193))) (.fork (.fork (.leaf 197) (.leaf 199)) (.fork (.leaf 211) (.leaf 223)))) (.fork (.fork (.leaf 227) (.fork (.leaf 229) (.leaf 233))) (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.leaf 257))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 263) (.fork (.leaf 269) (.leaf 271))) (.fork (.fork (.leaf 277) (.leaf 281)) (.fork (.leaf 283) (.leaf 293)))) (.fork (.fork (.leaf 307) (.fork (.leaf 311) (.leaf 313))) (.fork (.fork (.leaf 317) (.leaf 331)) (.fork (.leaf 337) (.leaf 347))))) (.fork (.fork (.fork (.leaf 349) (.fork (.leaf 353) (.leaf 359))) (.fork (.fork (.leaf 367) (.leaf 373)) (.fork (.leaf 379) (.leaf 383)))) (.fork (.fork (.leaf 389) (.fork (.leaf 397) (.leaf 401))) (.fork (.fork (.leaf 409) (.leaf 419)) (.fork (.leaf 421) (.leaf 431)))))) (.fork (.fork (.fork (.fork (.leaf 433) (.fork (.leaf 439) (.leaf 443))) (.fork (.fork (.leaf 449) (.leaf 457)) (.fork (.leaf 461) (.leaf 463)))) (.fork (.fork (.leaf 467) (.fork (.leaf 479) (.leaf 487))) (.fork (.fork (.leaf 491) (.leaf 499)) (.fork (.leaf 503) (.leaf 509))))) (.fork (.fork (.fork (.leaf 521) (.fork (.leaf 523) (.leaf 541))) (.fork (.fork (.leaf 547) (.leaf 557)) (.fork (.leaf 563) (.leaf 569)))) (.fork (.fork (.leaf 571) (.fork (.leaf 577) (.leaf 587))) (.fork (.fork (.leaf 593) (.leaf 599)) (.fork (.leaf 601) (.leaf 751))))))))

def check111 : Checked (test 111 4 branch111 = true) := ⟨by decide +kernel⟩

noncomputable def branch113 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))) (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.leaf 43))))) (.fork (.fork (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59))) (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73)))) (.fork (.fork (.leaf 79) (.fork (.leaf 83) (.leaf 89))) (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107)))))) (.fork (.fork (.fork (.fork (.leaf 109) (.fork (.leaf 113) (.leaf 127))) (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.leaf 149)))) (.fork (.fork (.leaf 151) (.fork (.leaf 157) (.leaf 163))) (.fork (.fork (.leaf 167) (.leaf 173)) (.fork (.leaf 179) (.leaf 181))))) (.fork (.fork (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))) (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227)))) (.fork (.fork (.leaf 229) (.fork (.leaf 233) (.leaf 239))) (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.leaf 263))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 269) (.fork (.leaf 271) (.leaf 277))) (.fork (.fork (.leaf 281) (.leaf 283)) (.fork (.leaf 293) (.leaf 307)))) (.fork (.fork (.leaf 311) (.fork (.leaf 313) (.leaf 317))) (.fork (.fork (.leaf 331) (.leaf 337)) (.fork (.leaf 347) (.leaf 349))))) (.fork (.fork (.fork (.leaf 353) (.fork (.leaf 359) (.leaf 367))) (.fork (.fork (.leaf 373) (.leaf 379)) (.fork (.leaf 383) (.leaf 389)))) (.fork (.fork (.leaf 397) (.fork (.leaf 401) (.leaf 409))) (.fork (.fork (.leaf 419) (.leaf 421)) (.fork (.leaf 431) (.leaf 433)))))) (.fork (.fork (.fork (.fork (.leaf 439) (.fork (.leaf 443) (.leaf 449))) (.fork (.fork (.leaf 457) (.leaf 461)) (.fork (.leaf 463) (.leaf 467)))) (.fork (.fork (.leaf 479) (.fork (.leaf 487) (.leaf 491))) (.fork (.fork (.leaf 499) (.leaf 503)) (.fork (.leaf 509) (.leaf 521))))) (.fork (.fork (.fork (.leaf 523) (.fork (.leaf 541) (.leaf 547))) (.fork (.fork (.leaf 557) (.leaf 563)) (.fork (.leaf 569) (.leaf 571)))) (.fork (.fork (.fork (.leaf 577) (.leaf 587)) (.fork (.leaf 593) (.leaf 599))) (.fork (.fork (.leaf 601) (.leaf 607)) (.fork (.leaf 613) (.leaf 971))))))))

def check113 : Checked (test 113 6 branch113 = true) := ⟨by decide +kernel⟩

noncomputable def branch115 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))) (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.leaf 43))))) (.fork (.fork (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59))) (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73)))) (.fork (.fork (.leaf 79) (.fork (.leaf 83) (.leaf 89))) (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107)))))) (.fork (.fork (.fork (.fork (.leaf 109) (.fork (.leaf 113) (.leaf 127))) (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.leaf 149)))) (.fork (.fork (.leaf 151) (.fork (.leaf 157) (.leaf 163))) (.fork (.fork (.leaf 167) (.leaf 173)) (.fork (.leaf 179) (.leaf 181))))) (.fork (.fork (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))) (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227)))) (.fork (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.leaf 241))) (.fork (.fork (.leaf 251) (.leaf 257)) (.fork (.leaf 263) (.leaf 269))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281))) (.fork (.fork (.leaf 283) (.leaf 293)) (.fork (.leaf 307) (.leaf 311)))) (.fork (.fork (.leaf 313) (.fork (.leaf 317) (.leaf 331))) (.fork (.fork (.leaf 337) (.leaf 347)) (.fork (.leaf 349) (.leaf 353))))) (.fork (.fork (.fork (.leaf 359) (.fork (.leaf 367) (.leaf 373))) (.fork (.fork (.leaf 379) (.leaf 383)) (.fork (.leaf 389) (.leaf 397)))) (.fork (.fork (.fork (.leaf 401) (.leaf 409)) (.fork (.leaf 419) (.leaf 421))) (.fork (.fork (.leaf 431) (.leaf 433)) (.fork (.leaf 439) (.leaf 443)))))) (.fork (.fork (.fork (.fork (.leaf 449) (.fork (.leaf 457) (.leaf 461))) (.fork (.fork (.leaf 463) (.leaf 467)) (.fork (.leaf 479) (.leaf 487)))) (.fork (.fork (.leaf 491) (.fork (.leaf 499) (.leaf 503))) (.fork (.fork (.leaf 509) (.leaf 521)) (.fork (.leaf 523) (.leaf 541))))) (.fork (.fork (.fork (.leaf 547) (.fork (.leaf 557) (.leaf 563))) (.fork (.fork (.leaf 569) (.leaf 571)) (.fork (.leaf 577) (.leaf 587)))) (.fork (.fork (.fork (.leaf 593) (.leaf 599)) (.fork (.leaf 601) (.leaf 607))) (.fork (.fork (.leaf 613) (.leaf 617)) (.fork (.leaf 619) (.leaf 683))))))))

def check115 : Checked (test 115 36 branch115 = true) := ⟨by decide +kernel⟩

noncomputable def branch117 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))) (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.leaf 43))))) (.fork (.fork (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59))) (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73)))) (.fork (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97))) (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.leaf 109)))))) (.fork (.fork (.fork (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131))) (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.leaf 151)))) (.fork (.fork (.leaf 157) (.fork (.leaf 163) (.leaf 167))) (.fork (.fork (.leaf 173) (.leaf 179)) (.fork (.leaf 181) (.leaf 191))))) (.fork (.fork (.fork (.leaf 193) (.fork (.leaf 197) (.leaf 199))) (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.leaf 229)))) (.fork (.fork (.fork (.leaf 233) (.leaf 239)) (.fork (.leaf 241) (.leaf 251))) (.fork (.fork (.leaf 257) (.leaf 263)) (.fork (.leaf 269) (.leaf 271))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 277) (.fork (.leaf 281) (.leaf 283))) (.fork (.fork (.leaf 293) (.leaf 307)) (.fork (.leaf 311) (.leaf 313)))) (.fork (.fork (.leaf 317) (.fork (.leaf 331) (.leaf 337))) (.fork (.fork (.leaf 347) (.leaf 349)) (.fork (.leaf 353) (.leaf 359))))) (.fork (.fork (.fork (.leaf 367) (.fork (.leaf 373) (.leaf 379))) (.fork (.fork (.leaf 383) (.leaf 389)) (.fork (.leaf 397) (.leaf 401)))) (.fork (.fork (.fork (.leaf 409) (.leaf 419)) (.fork (.leaf 421) (.leaf 431))) (.fork (.fork (.leaf 433) (.leaf 439)) (.fork (.leaf 443) (.leaf 449)))))) (.fork (.fork (.fork (.fork (.leaf 457) (.fork (.leaf 461) (.leaf 463))) (.fork (.fork (.leaf 467) (.leaf 479)) (.fork (.leaf 487) (.leaf 491)))) (.fork (.fork (.fork (.leaf 499) (.leaf 503)) (.fork (.leaf 509) (.leaf 521))) (.fork (.fork (.leaf 523) (.leaf 541)) (.fork (.leaf 547) (.leaf 557))))) (.fork (.fork (.fork (.leaf 563) (.fork (.leaf 569) (.leaf 571))) (.fork (.fork (.leaf 577) (.leaf 587)) (.fork (.leaf 593) (.leaf 599)))) (.fork (.fork (.fork (.leaf 601) (.leaf 607)) (.fork (.leaf 613) (.leaf 617))) (.fork (.fork (.leaf 619) (.leaf 631)) (.fork (.leaf 641) (.leaf 661))))))))

def check117 : Checked (test 117 28 branch117 = true) := ⟨by decide +kernel⟩

noncomputable def branch119 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 29))) (.fork (.fork (.leaf 31) (.leaf 37)) (.fork (.leaf 41) (.leaf 43))))) (.fork (.fork (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59))) (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73)))) (.fork (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97))) (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.leaf 109)))))) (.fork (.fork (.fork (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131))) (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.leaf 151)))) (.fork (.fork (.fork (.leaf 157) (.leaf 163)) (.fork (.leaf 167) (.leaf 173))) (.fork (.fork (.leaf 179) (.leaf 181)) (.fork (.leaf 191) (.leaf 193))))) (.fork (.fork (.fork (.leaf 197) (.fork (.leaf 199) (.leaf 211))) (.fork (.fork (.leaf 223) (.leaf 227)) (.fork (.leaf 229) (.leaf 233)))) (.fork (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.leaf 257))) (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.leaf 277))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 281) (.fork (.leaf 283) (.leaf 293))) (.fork (.fork (.leaf 307) (.leaf 311)) (.fork (.leaf 313) (.leaf 317)))) (.fork (.fork (.fork (.leaf 331) (.leaf 337)) (.fork (.leaf 347) (.leaf 349))) (.fork (.fork (.leaf 353) (.leaf 359)) (.fork (.leaf 367) (.leaf 373))))) (.fork (.fork (.fork (.leaf 379) (.fork (.leaf 383) (.leaf 389))) (.fork (.fork (.leaf 397) (.leaf 401)) (.fork (.leaf 409) (.leaf 419)))) (.fork (.fork (.fork (.leaf 421) (.leaf 431)) (.fork (.leaf 433) (.leaf 439))) (.fork (.fork (.leaf 443) (.leaf 449)) (.fork (.leaf 457) (.leaf 461)))))) (.fork (.fork (.fork (.fork (.leaf 463) (.fork (.leaf 467) (.leaf 479))) (.fork (.fork (.leaf 487) (.leaf 491)) (.fork (.leaf 499) (.leaf 503)))) (.fork (.fork (.fork (.leaf 509) (.leaf 521)) (.fork (.leaf 523) (.leaf 541))) (.fork (.fork (.leaf 547) (.leaf 557)) (.fork (.leaf 563) (.leaf 569))))) (.fork (.fork (.fork (.leaf 571) (.fork (.leaf 577) (.leaf 587))) (.fork (.fork (.leaf 593) (.leaf 599)) (.fork (.leaf 601) (.leaf 607)))) (.fork (.fork (.fork (.leaf 613) (.leaf 617)) (.fork (.leaf 619) (.leaf 631))) (.fork (.fork (.leaf 641) (.leaf 643)) (.fork (.leaf 647) (.leaf 683))))))))

def check119 : Checked (test 119 24 branch119 = true) := ⟨by decide +kernel⟩

noncomputable def branch121 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.fork (.leaf 19) (.leaf 23)) (.fork (.leaf 29) (.leaf 31))) (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.leaf 47))))) (.fork (.fork (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61))) (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79)))) (.fork (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.leaf 101))) (.fork (.fork (.leaf 103) (.leaf 107)) (.fork (.leaf 109) (.leaf 113)))))) (.fork (.fork (.fork (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))) (.fork (.fork (.leaf 139) (.leaf 149)) (.fork (.leaf 151) (.leaf 157)))) (.fork (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179))) (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.leaf 197))))) (.fork (.fork (.fork (.leaf 199) (.fork (.leaf 211) (.leaf 223))) (.fork (.fork (.leaf 227) (.leaf 229)) (.fork (.leaf 233) (.leaf 239)))) (.fork (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.leaf 263))) (.fork (.fork (.leaf 269) (.leaf 271)) (.fork (.leaf 277) (.leaf 281))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307))) (.fork (.fork (.leaf 311) (.leaf 313)) (.fork (.leaf 317) (.leaf 331)))) (.fork (.fork (.fork (.leaf 337) (.leaf 347)) (.fork (.leaf 349) (.leaf 353))) (.fork (.fork (.leaf 359) (.leaf 367)) (.fork (.leaf 373) (.leaf 379))))) (.fork (.fork (.fork (.leaf 383) (.fork (.leaf 389) (.leaf 397))) (.fork (.fork (.leaf 401) (.leaf 409)) (.fork (.leaf 419) (.leaf 421)))) (.fork (.fork (.fork (.leaf 431) (.leaf 433)) (.fork (.leaf 439) (.leaf 443))) (.fork (.fork (.leaf 449) (.leaf 457)) (.fork (.leaf 461) (.leaf 463)))))) (.fork (.fork (.fork (.fork (.leaf 467) (.fork (.leaf 479) (.leaf 487))) (.fork (.fork (.leaf 491) (.leaf 499)) (.fork (.leaf 503) (.leaf 509)))) (.fork (.fork (.fork (.leaf 521) (.leaf 523)) (.fork (.leaf 541) (.leaf 547))) (.fork (.fork (.leaf 557) (.leaf 563)) (.fork (.leaf 569) (.leaf 571))))) (.fork (.fork (.fork (.fork (.leaf 577) (.leaf 587)) (.fork (.leaf 593) (.leaf 599))) (.fork (.fork (.leaf 601) (.leaf 607)) (.fork (.leaf 613) (.leaf 617)))) (.fork (.fork (.fork (.leaf 619) (.leaf 631)) (.fork (.leaf 641) (.leaf 643))) (.fork (.fork (.leaf 647) (.leaf 653)) (.fork (.leaf 659) (.leaf 1777))))))))

def check121 : Checked (test 121 16 branch121 = true) := ⟨by decide +kernel⟩

noncomputable def branch123 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.fork (.leaf 19) (.leaf 23)) (.fork (.leaf 29) (.leaf 31))) (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.leaf 47))))) (.fork (.fork (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61))) (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79)))) (.fork (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.leaf 101))) (.fork (.fork (.leaf 103) (.leaf 107)) (.fork (.leaf 109) (.leaf 113)))))) (.fork (.fork (.fork (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))) (.fork (.fork (.leaf 139) (.leaf 149)) (.fork (.leaf 151) (.leaf 157)))) (.fork (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179))) (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.leaf 197))))) (.fork (.fork (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227))) (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.leaf 241)))) (.fork (.fork (.fork (.leaf 251) (.leaf 257)) (.fork (.leaf 263) (.leaf 269))) (.fork (.fork (.leaf 271) (.leaf 277)) (.fork (.leaf 281) (.leaf 283))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 293) (.fork (.leaf 307) (.leaf 311))) (.fork (.fork (.leaf 313) (.leaf 317)) (.fork (.leaf 331) (.leaf 337)))) (.fork (.fork (.fork (.leaf 347) (.leaf 349)) (.fork (.leaf 353) (.leaf 359))) (.fork (.fork (.leaf 367) (.leaf 373)) (.fork (.leaf 379) (.leaf 383))))) (.fork (.fork (.fork (.fork (.leaf 389) (.leaf 397)) (.fork (.leaf 401) (.leaf 409))) (.fork (.fork (.leaf 419) (.leaf 421)) (.fork (.leaf 431) (.leaf 433)))) (.fork (.fork (.fork (.leaf 439) (.leaf 443)) (.fork (.leaf 449) (.leaf 457))) (.fork (.fork (.leaf 461) (.leaf 463)) (.fork (.leaf 467) (.leaf 479)))))) (.fork (.fork (.fork (.fork (.leaf 487) (.fork (.leaf 491) (.leaf 499))) (.fork (.fork (.leaf 503) (.leaf 509)) (.fork (.leaf 521) (.leaf 523)))) (.fork (.fork (.fork (.leaf 541) (.leaf 547)) (.fork (.leaf 557) (.leaf 563))) (.fork (.fork (.leaf 569) (.leaf 571)) (.fork (.leaf 577) (.leaf 587))))) (.fork (.fork (.fork (.fork (.leaf 593) (.leaf 599)) (.fork (.leaf 601) (.leaf 607))) (.fork (.fork (.leaf 613) (.leaf 617)) (.fork (.leaf 619) (.leaf 631)))) (.fork (.fork (.fork (.leaf 641) (.leaf 643)) (.fork (.leaf 647) (.leaf 653))) (.fork (.fork (.leaf 659) (.leaf 661)) (.fork (.leaf 673) (.leaf 701))))))))

def check123 : Checked (test 123 38 branch123 = true) := ⟨by decide +kernel⟩

noncomputable def branch125 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.fork (.leaf 19) (.leaf 23)) (.fork (.leaf 29) (.leaf 31))) (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.leaf 47))))) (.fork (.fork (.fork (.fork (.leaf 53) (.leaf 59)) (.fork (.leaf 61) (.leaf 67))) (.fork (.fork (.leaf 71) (.leaf 73)) (.fork (.leaf 79) (.leaf 83)))) (.fork (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.leaf 103))) (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.leaf 127)))))) (.fork (.fork (.fork (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139))) (.fork (.fork (.leaf 149) (.leaf 151)) (.fork (.leaf 157) (.leaf 163)))) (.fork (.fork (.fork (.leaf 167) (.leaf 173)) (.fork (.leaf 179) (.leaf 181))) (.fork (.fork (.leaf 191) (.leaf 193)) (.fork (.leaf 197) (.leaf 199))))) (.fork (.fork (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.leaf 229))) (.fork (.fork (.leaf 233) (.leaf 239)) (.fork (.leaf 241) (.leaf 251)))) (.fork (.fork (.fork (.leaf 257) (.leaf 263)) (.fork (.leaf 269) (.leaf 271))) (.fork (.fork (.leaf 277) (.leaf 281)) (.fork (.leaf 283) (.leaf 293))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 307) (.fork (.leaf 311) (.leaf 313))) (.fork (.fork (.leaf 317) (.leaf 331)) (.fork (.leaf 337) (.leaf 347)))) (.fork (.fork (.fork (.leaf 349) (.leaf 353)) (.fork (.leaf 359) (.leaf 367))) (.fork (.fork (.leaf 373) (.leaf 379)) (.fork (.leaf 383) (.leaf 389))))) (.fork (.fork (.fork (.fork (.leaf 397) (.leaf 401)) (.fork (.leaf 409) (.leaf 419))) (.fork (.fork (.leaf 421) (.leaf 431)) (.fork (.leaf 433) (.leaf 439)))) (.fork (.fork (.fork (.leaf 443) (.leaf 449)) (.fork (.leaf 457) (.leaf 461))) (.fork (.fork (.leaf 463) (.leaf 467)) (.fork (.leaf 479) (.leaf 487)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 491) (.leaf 499)) (.fork (.leaf 503) (.leaf 509))) (.fork (.fork (.leaf 521) (.leaf 523)) (.fork (.leaf 541) (.leaf 547)))) (.fork (.fork (.fork (.leaf 557) (.leaf 563)) (.fork (.leaf 569) (.leaf 571))) (.fork (.fork (.leaf 577) (.leaf 587)) (.fork (.leaf 593) (.leaf 599))))) (.fork (.fork (.fork (.fork (.leaf 601) (.leaf 607)) (.fork (.leaf 613) (.leaf 617))) (.fork (.fork (.leaf 619) (.leaf 631)) (.fork (.leaf 641) (.leaf 643)))) (.fork (.fork (.fork (.leaf 647) (.leaf 653)) (.fork (.leaf 659) (.leaf 661))) (.fork (.fork (.leaf 673) (.leaf 677)) (.fork (.leaf 683) (.leaf 787))))))))

def check125 : Checked (test 125 16 branch125 = true) := ⟨by decide +kernel⟩

noncomputable def branch127 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 5))) (.fork (.fork (.leaf 7) (.leaf 11)) (.fork (.leaf 13) (.leaf 17)))) (.fork (.fork (.fork (.leaf 19) (.leaf 23)) (.fork (.leaf 29) (.leaf 31))) (.fork (.fork (.leaf 37) (.leaf 41)) (.fork (.leaf 43) (.leaf 47))))) (.fork (.fork (.fork (.fork (.leaf 53) (.leaf 59)) (.fork (.leaf 61) (.leaf 67))) (.fork (.fork (.leaf 71) (.leaf 73)) (.fork (.leaf 79) (.leaf 83)))) (.fork (.fork (.fork (.leaf 89) (.leaf 97)) (.fork (.leaf 101) (.leaf 103))) (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.leaf 127)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.leaf 149))) (.fork (.fork (.leaf 151) (.leaf 157)) (.fork (.leaf 163) (.leaf 167)))) (.fork (.fork (.fork (.leaf 173) (.leaf 179)) (.fork (.leaf 181) (.leaf 191))) (.fork (.fork (.leaf 193) (.leaf 197)) (.fork (.leaf 199) (.leaf 211))))) (.fork (.fork (.fork (.fork (.leaf 223) (.leaf 227)) (.fork (.leaf 229) (.leaf 233))) (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.leaf 257)))) (.fork (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.leaf 277))) (.fork (.fork (.leaf 281) (.leaf 283)) (.fork (.leaf 293) (.leaf 307))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 311) (.leaf 313)) (.fork (.leaf 317) (.leaf 331))) (.fork (.fork (.leaf 337) (.leaf 347)) (.fork (.leaf 349) (.leaf 353)))) (.fork (.fork (.fork (.leaf 359) (.leaf 367)) (.fork (.leaf 373) (.leaf 379))) (.fork (.fork (.leaf 383) (.leaf 389)) (.fork (.leaf 397) (.leaf 401))))) (.fork (.fork (.fork (.fork (.leaf 409) (.leaf 419)) (.fork (.leaf 421) (.leaf 431))) (.fork (.fork (.leaf 433) (.leaf 439)) (.fork (.leaf 443) (.leaf 449)))) (.fork (.fork (.fork (.leaf 457) (.leaf 461)) (.fork (.leaf 463) (.leaf 467))) (.fork (.fork (.leaf 479) (.leaf 487)) (.fork (.leaf 491) (.leaf 499)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 503) (.leaf 509)) (.fork (.leaf 521) (.leaf 523))) (.fork (.fork (.leaf 541) (.leaf 547)) (.fork (.leaf 557) (.leaf 563)))) (.fork (.fork (.fork (.leaf 569) (.leaf 571)) (.fork (.leaf 577) (.leaf 587))) (.fork (.fork (.leaf 593) (.leaf 599)) (.fork (.leaf 601) (.leaf 607))))) (.fork (.fork (.fork (.fork (.leaf 613) (.leaf 617)) (.fork (.leaf 619) (.leaf 631))) (.fork (.fork (.leaf 641) (.leaf 643)) (.fork (.leaf 647) (.leaf 653)))) (.fork (.fork (.fork (.leaf 659) (.leaf 661)) (.fork (.leaf 673) (.leaf 677))) (.fork (.fork (.leaf 683) (.leaf 691)) (.fork (.leaf 701) (.leaf 811))))))))

def check127 : Checked (test 127 54 branch127 = true) := ⟨by decide +kernel⟩

noncomputable def branch129 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.leaf 53))))) (.fork (.fork (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71))) (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.leaf 89)))) (.fork (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107))) (.fork (.fork (.leaf 109) (.leaf 113)) (.fork (.leaf 127) (.leaf 131)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.leaf 151))) (.fork (.fork (.leaf 157) (.leaf 163)) (.fork (.leaf 167) (.leaf 173)))) (.fork (.fork (.fork (.leaf 179) (.leaf 181)) (.fork (.leaf 191) (.leaf 193))) (.fork (.fork (.leaf 197) (.leaf 199)) (.fork (.leaf 211) (.leaf 223))))) (.fork (.fork (.fork (.fork (.leaf 227) (.leaf 229)) (.fork (.leaf 233) (.leaf 239))) (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.leaf 263)))) (.fork (.fork (.fork (.leaf 269) (.leaf 271)) (.fork (.leaf 277) (.leaf 281))) (.fork (.fork (.leaf 283) (.leaf 293)) (.fork (.leaf 307) (.leaf 311))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 313) (.leaf 317)) (.fork (.leaf 331) (.leaf 337))) (.fork (.fork (.leaf 347) (.leaf 349)) (.fork (.leaf 353) (.leaf 359)))) (.fork (.fork (.fork (.leaf 367) (.leaf 373)) (.fork (.leaf 379) (.leaf 383))) (.fork (.fork (.leaf 389) (.leaf 397)) (.fork (.leaf 401) (.leaf 409))))) (.fork (.fork (.fork (.fork (.leaf 419) (.leaf 421)) (.fork (.leaf 431) (.leaf 433))) (.fork (.fork (.leaf 439) (.leaf 443)) (.fork (.leaf 449) (.leaf 457)))) (.fork (.fork (.fork (.leaf 461) (.leaf 463)) (.fork (.leaf 467) (.leaf 479))) (.fork (.fork (.leaf 487) (.leaf 491)) (.fork (.leaf 499) (.leaf 503)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 509) (.leaf 521)) (.fork (.leaf 523) (.leaf 541))) (.fork (.fork (.leaf 547) (.leaf 557)) (.fork (.leaf 563) (.leaf 569)))) (.fork (.fork (.fork (.leaf 571) (.leaf 577)) (.fork (.leaf 587) (.leaf 593))) (.fork (.fork (.leaf 599) (.leaf 601)) (.fork (.leaf 607) (.leaf 613))))) (.fork (.fork (.fork (.fork (.leaf 617) (.leaf 619)) (.fork (.leaf 631) (.leaf 641))) (.fork (.fork (.leaf 643) (.leaf 647)) (.fork (.leaf 653) (.leaf 659)))) (.fork (.fork (.fork (.leaf 661) (.leaf 673)) (.fork (.leaf 677) (.leaf 683))) (.fork (.fork (.leaf 691) (.leaf 701)) (.fork (.leaf 709) (.fork (.leaf 719) (.leaf 1033)))))))))

def check129 : Checked (test 129 10 branch129 = true) := ⟨by decide +kernel⟩

noncomputable def branch131 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.leaf 53))))) (.fork (.fork (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71))) (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.leaf 89)))) (.fork (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107))) (.fork (.fork (.leaf 109) (.leaf 113)) (.fork (.leaf 127) (.leaf 131)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.leaf 151))) (.fork (.fork (.leaf 157) (.leaf 163)) (.fork (.leaf 167) (.leaf 173)))) (.fork (.fork (.fork (.leaf 179) (.leaf 181)) (.fork (.leaf 191) (.leaf 193))) (.fork (.fork (.leaf 197) (.leaf 199)) (.fork (.leaf 211) (.leaf 223))))) (.fork (.fork (.fork (.fork (.leaf 227) (.leaf 229)) (.fork (.leaf 233) (.leaf 239))) (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.leaf 263)))) (.fork (.fork (.fork (.leaf 269) (.leaf 271)) (.fork (.leaf 277) (.leaf 281))) (.fork (.fork (.leaf 283) (.leaf 293)) (.fork (.leaf 307) (.fork (.leaf 311) (.leaf 313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 317) (.leaf 331)) (.fork (.leaf 337) (.leaf 347))) (.fork (.fork (.leaf 349) (.leaf 353)) (.fork (.leaf 359) (.leaf 367)))) (.fork (.fork (.fork (.leaf 373) (.leaf 379)) (.fork (.leaf 383) (.leaf 389))) (.fork (.fork (.leaf 397) (.leaf 401)) (.fork (.leaf 409) (.leaf 419))))) (.fork (.fork (.fork (.fork (.leaf 421) (.leaf 431)) (.fork (.leaf 433) (.leaf 439))) (.fork (.fork (.leaf 443) (.leaf 449)) (.fork (.leaf 457) (.leaf 461)))) (.fork (.fork (.fork (.leaf 463) (.leaf 467)) (.fork (.leaf 479) (.leaf 487))) (.fork (.fork (.leaf 491) (.leaf 499)) (.fork (.leaf 503) (.fork (.leaf 509) (.leaf 521))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 523) (.leaf 541)) (.fork (.leaf 547) (.leaf 557))) (.fork (.fork (.leaf 563) (.leaf 569)) (.fork (.leaf 571) (.leaf 577)))) (.fork (.fork (.fork (.leaf 587) (.leaf 593)) (.fork (.leaf 599) (.leaf 601))) (.fork (.fork (.leaf 607) (.leaf 613)) (.fork (.leaf 617) (.leaf 619))))) (.fork (.fork (.fork (.fork (.leaf 631) (.leaf 641)) (.fork (.leaf 643) (.leaf 647))) (.fork (.fork (.leaf 653) (.leaf 659)) (.fork (.leaf 661) (.leaf 673)))) (.fork (.fork (.fork (.leaf 677) (.leaf 683)) (.fork (.leaf 691) (.leaf 701))) (.fork (.fork (.leaf 709) (.leaf 719)) (.fork (.leaf 727) (.fork (.leaf 733) (.leaf 1427)))))))))

def check131 : Checked (test 131 36 branch131 = true) := ⟨by decide +kernel⟩

noncomputable def branch133 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.leaf 53))))) (.fork (.fork (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71))) (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.leaf 89)))) (.fork (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107))) (.fork (.fork (.leaf 109) (.leaf 113)) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 139) (.leaf 149)) (.fork (.leaf 151) (.leaf 157))) (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179)))) (.fork (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.leaf 197))) (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227))))) (.fork (.fork (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.leaf 241))) (.fork (.fork (.leaf 251) (.leaf 257)) (.fork (.leaf 263) (.leaf 269)))) (.fork (.fork (.fork (.leaf 271) (.leaf 277)) (.fork (.leaf 281) (.leaf 283))) (.fork (.fork (.leaf 293) (.leaf 307)) (.fork (.leaf 311) (.fork (.leaf 313) (.leaf 317)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 331) (.leaf 337)) (.fork (.leaf 347) (.leaf 349))) (.fork (.fork (.leaf 353) (.leaf 359)) (.fork (.leaf 367) (.leaf 373)))) (.fork (.fork (.fork (.leaf 379) (.leaf 383)) (.fork (.leaf 389) (.leaf 397))) (.fork (.fork (.leaf 401) (.leaf 409)) (.fork (.leaf 419) (.leaf 421))))) (.fork (.fork (.fork (.fork (.leaf 431) (.leaf 433)) (.fork (.leaf 439) (.leaf 443))) (.fork (.fork (.leaf 449) (.leaf 457)) (.fork (.leaf 461) (.leaf 463)))) (.fork (.fork (.fork (.leaf 467) (.leaf 479)) (.fork (.leaf 487) (.leaf 491))) (.fork (.fork (.leaf 499) (.leaf 503)) (.fork (.leaf 509) (.fork (.leaf 521) (.leaf 523))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 541) (.leaf 547)) (.fork (.leaf 557) (.leaf 563))) (.fork (.fork (.leaf 569) (.leaf 571)) (.fork (.leaf 577) (.leaf 587)))) (.fork (.fork (.fork (.leaf 593) (.leaf 599)) (.fork (.leaf 601) (.leaf 607))) (.fork (.fork (.leaf 613) (.leaf 617)) (.fork (.leaf 619) (.fork (.leaf 631) (.leaf 641)))))) (.fork (.fork (.fork (.fork (.leaf 643) (.leaf 647)) (.fork (.leaf 653) (.leaf 659))) (.fork (.fork (.leaf 661) (.leaf 673)) (.fork (.leaf 677) (.leaf 683)))) (.fork (.fork (.fork (.leaf 691) (.leaf 701)) (.fork (.leaf 709) (.leaf 719))) (.fork (.fork (.leaf 727) (.leaf 733)) (.fork (.leaf 739) (.fork (.leaf 743) (.leaf 1567)))))))))

def check133 : Checked (test 133 4 branch133 = true) := ⟨by decide +kernel⟩

noncomputable def branch135 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.leaf 53))))) (.fork (.fork (.fork (.fork (.leaf 59) (.leaf 61)) (.fork (.leaf 67) (.leaf 71))) (.fork (.fork (.leaf 73) (.leaf 79)) (.fork (.leaf 83) (.leaf 89)))) (.fork (.fork (.fork (.leaf 97) (.leaf 101)) (.fork (.leaf 103) (.leaf 107))) (.fork (.fork (.leaf 109) (.leaf 113)) (.fork (.leaf 127) (.fork (.leaf 131) (.leaf 137))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 139) (.leaf 149)) (.fork (.leaf 151) (.leaf 157))) (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179)))) (.fork (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.leaf 197))) (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.fork (.leaf 227) (.leaf 229)))))) (.fork (.fork (.fork (.fork (.leaf 233) (.leaf 239)) (.fork (.leaf 241) (.leaf 251))) (.fork (.fork (.leaf 257) (.leaf 263)) (.fork (.leaf 269) (.leaf 271)))) (.fork (.fork (.fork (.leaf 277) (.leaf 281)) (.fork (.leaf 283) (.leaf 293))) (.fork (.fork (.leaf 307) (.leaf 311)) (.fork (.leaf 313) (.fork (.leaf 317) (.leaf 331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 337) (.leaf 347)) (.fork (.leaf 349) (.leaf 353))) (.fork (.fork (.leaf 359) (.leaf 367)) (.fork (.leaf 373) (.leaf 379)))) (.fork (.fork (.fork (.leaf 383) (.leaf 389)) (.fork (.leaf 397) (.leaf 401))) (.fork (.fork (.leaf 409) (.leaf 419)) (.fork (.leaf 421) (.fork (.leaf 431) (.leaf 433)))))) (.fork (.fork (.fork (.fork (.leaf 439) (.leaf 443)) (.fork (.leaf 449) (.leaf 457))) (.fork (.fork (.leaf 461) (.leaf 463)) (.fork (.leaf 467) (.leaf 479)))) (.fork (.fork (.fork (.leaf 487) (.leaf 491)) (.fork (.leaf 499) (.leaf 503))) (.fork (.fork (.leaf 509) (.leaf 521)) (.fork (.leaf 523) (.fork (.leaf 541) (.leaf 547))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 557) (.leaf 563)) (.fork (.leaf 569) (.leaf 571))) (.fork (.fork (.leaf 577) (.leaf 587)) (.fork (.leaf 593) (.leaf 599)))) (.fork (.fork (.fork (.leaf 601) (.leaf 607)) (.fork (.leaf 613) (.leaf 617))) (.fork (.fork (.leaf 619) (.leaf 631)) (.fork (.leaf 641) (.fork (.leaf 643) (.leaf 647)))))) (.fork (.fork (.fork (.fork (.leaf 653) (.leaf 659)) (.fork (.leaf 661) (.leaf 673))) (.fork (.fork (.leaf 677) (.leaf 683)) (.fork (.leaf 691) (.leaf 701)))) (.fork (.fork (.fork (.leaf 709) (.leaf 719)) (.fork (.leaf 727) (.leaf 733))) (.fork (.fork (.leaf 739) (.leaf 743)) (.fork (.leaf 751) (.fork (.leaf 757) (.leaf 983)))))))))

def check135 : Checked (test 135 8 branch135 = true) := ⟨by decide +kernel⟩

noncomputable def branch137 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))))) (.fork (.fork (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97)))) (.fork (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.leaf 109))) (.fork (.fork (.leaf 113) (.leaf 127)) (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 149) (.leaf 151)) (.fork (.leaf 157) (.leaf 163))) (.fork (.fork (.leaf 167) (.leaf 173)) (.fork (.leaf 179) (.leaf 181)))) (.fork (.fork (.fork (.leaf 191) (.leaf 193)) (.fork (.leaf 197) (.leaf 199))) (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.fork (.leaf 229) (.leaf 233)))))) (.fork (.fork (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.leaf 257))) (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.leaf 277)))) (.fork (.fork (.fork (.leaf 281) (.leaf 283)) (.fork (.leaf 293) (.leaf 307))) (.fork (.fork (.leaf 311) (.leaf 313)) (.fork (.leaf 317) (.fork (.leaf 331) (.leaf 337)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 347) (.leaf 349)) (.fork (.leaf 353) (.leaf 359))) (.fork (.fork (.leaf 367) (.leaf 373)) (.fork (.leaf 379) (.leaf 383)))) (.fork (.fork (.fork (.leaf 389) (.leaf 397)) (.fork (.leaf 401) (.leaf 409))) (.fork (.fork (.leaf 419) (.leaf 421)) (.fork (.leaf 431) (.fork (.leaf 433) (.leaf 439)))))) (.fork (.fork (.fork (.fork (.leaf 443) (.leaf 449)) (.fork (.leaf 457) (.leaf 461))) (.fork (.fork (.leaf 463) (.leaf 467)) (.fork (.leaf 479) (.leaf 487)))) (.fork (.fork (.fork (.leaf 491) (.leaf 499)) (.fork (.leaf 503) (.leaf 509))) (.fork (.fork (.leaf 521) (.leaf 523)) (.fork (.leaf 541) (.fork (.leaf 547) (.leaf 557))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 563) (.leaf 569)) (.fork (.leaf 571) (.leaf 577))) (.fork (.fork (.leaf 587) (.leaf 593)) (.fork (.leaf 599) (.leaf 601)))) (.fork (.fork (.fork (.leaf 607) (.leaf 613)) (.fork (.leaf 617) (.leaf 619))) (.fork (.fork (.leaf 631) (.leaf 641)) (.fork (.leaf 643) (.fork (.leaf 647) (.leaf 653)))))) (.fork (.fork (.fork (.fork (.leaf 659) (.leaf 661)) (.fork (.leaf 673) (.leaf 677))) (.fork (.fork (.leaf 683) (.leaf 691)) (.fork (.leaf 701) (.fork (.leaf 709) (.leaf 719))))) (.fork (.fork (.fork (.leaf 727) (.leaf 733)) (.fork (.leaf 739) (.leaf 743))) (.fork (.fork (.leaf 751) (.leaf 757)) (.fork (.leaf 761) (.fork (.leaf 769) (.leaf 929)))))))))

def check137 : Checked (test 137 20 branch137 = true) := ⟨by decide +kernel⟩

noncomputable def branch139 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))))) (.fork (.fork (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.leaf 97)))) (.fork (.fork (.fork (.leaf 101) (.leaf 103)) (.fork (.leaf 107) (.leaf 109))) (.fork (.fork (.leaf 113) (.leaf 127)) (.fork (.leaf 131) (.fork (.leaf 137) (.leaf 139))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 149) (.leaf 151)) (.fork (.leaf 157) (.leaf 163))) (.fork (.fork (.leaf 167) (.leaf 173)) (.fork (.leaf 179) (.leaf 181)))) (.fork (.fork (.fork (.leaf 191) (.leaf 193)) (.fork (.leaf 197) (.leaf 199))) (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.fork (.leaf 229) (.leaf 233)))))) (.fork (.fork (.fork (.fork (.leaf 239) (.leaf 241)) (.fork (.leaf 251) (.leaf 257))) (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.fork (.leaf 277) (.leaf 281))))) (.fork (.fork (.fork (.leaf 283) (.leaf 293)) (.fork (.leaf 307) (.leaf 311))) (.fork (.fork (.leaf 313) (.leaf 317)) (.fork (.leaf 331) (.fork (.leaf 337) (.leaf 347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 349) (.leaf 353)) (.fork (.leaf 359) (.leaf 367))) (.fork (.fork (.leaf 373) (.leaf 379)) (.fork (.leaf 383) (.leaf 389)))) (.fork (.fork (.fork (.leaf 397) (.leaf 401)) (.fork (.leaf 409) (.leaf 419))) (.fork (.fork (.leaf 421) (.leaf 431)) (.fork (.leaf 433) (.fork (.leaf 439) (.leaf 443)))))) (.fork (.fork (.fork (.fork (.leaf 449) (.leaf 457)) (.fork (.leaf 461) (.leaf 463))) (.fork (.fork (.leaf 467) (.leaf 479)) (.fork (.leaf 487) (.fork (.leaf 491) (.leaf 499))))) (.fork (.fork (.fork (.leaf 503) (.leaf 509)) (.fork (.leaf 521) (.leaf 523))) (.fork (.fork (.leaf 541) (.leaf 547)) (.fork (.leaf 557) (.fork (.leaf 563) (.leaf 569))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 571) (.leaf 577)) (.fork (.leaf 587) (.leaf 593))) (.fork (.fork (.leaf 599) (.leaf 601)) (.fork (.leaf 607) (.leaf 613)))) (.fork (.fork (.fork (.leaf 617) (.leaf 619)) (.fork (.leaf 631) (.leaf 641))) (.fork (.fork (.leaf 643) (.leaf 647)) (.fork (.leaf 653) (.fork (.leaf 659) (.leaf 661)))))) (.fork (.fork (.fork (.fork (.leaf 673) (.leaf 677)) (.fork (.leaf 683) (.leaf 691))) (.fork (.fork (.leaf 701) (.leaf 709)) (.fork (.leaf 719) (.fork (.leaf 727) (.leaf 733))))) (.fork (.fork (.fork (.leaf 739) (.leaf 743)) (.fork (.leaf 751) (.leaf 757))) (.fork (.fork (.leaf 761) (.leaf 769)) (.fork (.leaf 773) (.fork (.leaf 787) (.leaf 859)))))))))

def check139 : Checked (test 139 42 branch139 = true) := ⟨by decide +kernel⟩

noncomputable def branch141 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))))) (.fork (.fork (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.fork (.leaf 97) (.leaf 101))))) (.fork (.fork (.fork (.leaf 103) (.leaf 107)) (.fork (.leaf 109) (.leaf 113))) (.fork (.fork (.leaf 127) (.leaf 131)) (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 151) (.leaf 157)) (.fork (.leaf 163) (.leaf 167))) (.fork (.fork (.leaf 173) (.leaf 179)) (.fork (.leaf 181) (.leaf 191)))) (.fork (.fork (.fork (.leaf 193) (.leaf 197)) (.fork (.leaf 199) (.leaf 211))) (.fork (.fork (.leaf 223) (.leaf 227)) (.fork (.leaf 229) (.fork (.leaf 233) (.leaf 239)))))) (.fork (.fork (.fork (.fork (.leaf 241) (.leaf 251)) (.fork (.leaf 257) (.leaf 263))) (.fork (.fork (.leaf 269) (.leaf 271)) (.fork (.leaf 277) (.fork (.leaf 281) (.leaf 283))))) (.fork (.fork (.fork (.leaf 293) (.leaf 307)) (.fork (.leaf 311) (.leaf 313))) (.fork (.fork (.leaf 317) (.leaf 331)) (.fork (.leaf 337) (.fork (.leaf 347) (.leaf 349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 353) (.leaf 359)) (.fork (.leaf 367) (.leaf 373))) (.fork (.fork (.leaf 379) (.leaf 383)) (.fork (.leaf 389) (.leaf 397)))) (.fork (.fork (.fork (.leaf 401) (.leaf 409)) (.fork (.leaf 419) (.leaf 421))) (.fork (.fork (.leaf 431) (.leaf 433)) (.fork (.leaf 439) (.fork (.leaf 443) (.leaf 449)))))) (.fork (.fork (.fork (.fork (.leaf 457) (.leaf 461)) (.fork (.leaf 463) (.leaf 467))) (.fork (.fork (.leaf 479) (.leaf 487)) (.fork (.leaf 491) (.fork (.leaf 499) (.leaf 503))))) (.fork (.fork (.fork (.leaf 509) (.leaf 521)) (.fork (.leaf 523) (.leaf 541))) (.fork (.fork (.leaf 547) (.leaf 557)) (.fork (.leaf 563) (.fork (.leaf 569) (.leaf 571))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 577) (.leaf 587)) (.fork (.leaf 593) (.leaf 599))) (.fork (.fork (.leaf 601) (.leaf 607)) (.fork (.leaf 613) (.fork (.leaf 617) (.leaf 619))))) (.fork (.fork (.fork (.leaf 631) (.leaf 641)) (.fork (.leaf 643) (.leaf 647))) (.fork (.fork (.leaf 653) (.leaf 659)) (.fork (.leaf 661) (.fork (.leaf 673) (.leaf 677)))))) (.fork (.fork (.fork (.fork (.leaf 683) (.leaf 691)) (.fork (.leaf 701) (.leaf 709))) (.fork (.fork (.leaf 719) (.leaf 727)) (.fork (.leaf 733) (.fork (.leaf 739) (.leaf 743))))) (.fork (.fork (.fork (.leaf 751) (.leaf 757)) (.fork (.leaf 761) (.leaf 769))) (.fork (.fork (.leaf 773) (.leaf 787)) (.fork (.leaf 797) (.fork (.leaf 809) (.leaf 907)))))))))

def check141 : Checked (test 141 4 branch141 = true) := ⟨by decide +kernel⟩

noncomputable def branch143 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.leaf 19)))) (.fork (.fork (.fork (.leaf 23) (.leaf 29)) (.fork (.leaf 31) (.leaf 37))) (.fork (.fork (.leaf 41) (.leaf 43)) (.fork (.leaf 47) (.fork (.leaf 53) (.leaf 59)))))) (.fork (.fork (.fork (.fork (.leaf 61) (.leaf 67)) (.fork (.leaf 71) (.leaf 73))) (.fork (.fork (.leaf 79) (.leaf 83)) (.fork (.leaf 89) (.fork (.leaf 97) (.leaf 101))))) (.fork (.fork (.fork (.leaf 103) (.leaf 107)) (.fork (.leaf 109) (.leaf 113))) (.fork (.fork (.leaf 127) (.leaf 131)) (.fork (.leaf 137) (.fork (.leaf 139) (.leaf 149))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 151) (.leaf 157)) (.fork (.leaf 163) (.leaf 167))) (.fork (.fork (.leaf 173) (.leaf 179)) (.fork (.leaf 181) (.fork (.leaf 191) (.leaf 193))))) (.fork (.fork (.fork (.leaf 197) (.leaf 199)) (.fork (.leaf 211) (.leaf 223))) (.fork (.fork (.leaf 227) (.leaf 229)) (.fork (.leaf 233) (.fork (.leaf 239) (.leaf 241)))))) (.fork (.fork (.fork (.fork (.leaf 251) (.leaf 257)) (.fork (.leaf 263) (.leaf 269))) (.fork (.fork (.leaf 271) (.leaf 277)) (.fork (.leaf 281) (.fork (.leaf 283) (.leaf 293))))) (.fork (.fork (.fork (.leaf 307) (.leaf 311)) (.fork (.leaf 313) (.leaf 317))) (.fork (.fork (.leaf 331) (.leaf 337)) (.fork (.leaf 347) (.fork (.leaf 349) (.leaf 353)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 359) (.leaf 367)) (.fork (.leaf 373) (.leaf 379))) (.fork (.fork (.leaf 383) (.leaf 389)) (.fork (.leaf 397) (.fork (.leaf 401) (.leaf 409))))) (.fork (.fork (.fork (.leaf 419) (.leaf 421)) (.fork (.leaf 431) (.leaf 433))) (.fork (.fork (.leaf 439) (.leaf 443)) (.fork (.leaf 449) (.fork (.leaf 457) (.leaf 461)))))) (.fork (.fork (.fork (.fork (.leaf 463) (.leaf 467)) (.fork (.leaf 479) (.leaf 487))) (.fork (.fork (.leaf 491) (.leaf 499)) (.fork (.leaf 503) (.fork (.leaf 509) (.leaf 521))))) (.fork (.fork (.fork (.leaf 523) (.leaf 541)) (.fork (.leaf 547) (.leaf 557))) (.fork (.fork (.leaf 563) (.leaf 569)) (.fork (.leaf 571) (.fork (.leaf 577) (.leaf 587))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 593) (.leaf 599)) (.fork (.leaf 601) (.leaf 607))) (.fork (.fork (.leaf 613) (.leaf 617)) (.fork (.leaf 619) (.fork (.leaf 631) (.leaf 641))))) (.fork (.fork (.fork (.leaf 643) (.leaf 647)) (.fork (.leaf 653) (.leaf 659))) (.fork (.fork (.leaf 661) (.leaf 673)) (.fork (.leaf 677) (.fork (.leaf 683) (.leaf 691)))))) (.fork (.fork (.fork (.fork (.leaf 701) (.leaf 709)) (.fork (.leaf 719) (.leaf 727))) (.fork (.fork (.leaf 733) (.leaf 739)) (.fork (.leaf 743) (.fork (.leaf 751) (.leaf 757))))) (.fork (.fork (.fork (.leaf 761) (.leaf 769)) (.fork (.leaf 773) (.leaf 787))) (.fork (.fork (.leaf 797) (.leaf 809)) (.fork (.leaf 811) (.fork (.leaf 821) (.leaf 1063)))))))))

def check143 : Checked (test 143 16 branch143 = true) := ⟨by decide +kernel⟩

noncomputable def branch145 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))) (.fork (.fork (.leaf 43) (.leaf 47)) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))))) (.fork (.fork (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))))) (.fork (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.leaf 127))) (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 157) (.leaf 163)) (.fork (.leaf 167) (.leaf 173))) (.fork (.fork (.leaf 179) (.leaf 181)) (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))))) (.fork (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227))) (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.fork (.leaf 241) (.leaf 251)))))) (.fork (.fork (.fork (.fork (.leaf 257) (.leaf 263)) (.fork (.leaf 269) (.leaf 271))) (.fork (.fork (.leaf 277) (.leaf 281)) (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307))))) (.fork (.fork (.fork (.leaf 311) (.leaf 313)) (.fork (.leaf 317) (.leaf 331))) (.fork (.fork (.leaf 337) (.leaf 347)) (.fork (.leaf 349) (.fork (.leaf 353) (.leaf 359)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 367) (.leaf 373)) (.fork (.leaf 379) (.leaf 383))) (.fork (.fork (.leaf 389) (.leaf 397)) (.fork (.leaf 401) (.fork (.leaf 409) (.leaf 419))))) (.fork (.fork (.fork (.leaf 421) (.leaf 431)) (.fork (.leaf 433) (.leaf 439))) (.fork (.fork (.leaf 443) (.leaf 449)) (.fork (.leaf 457) (.fork (.leaf 461) (.leaf 463)))))) (.fork (.fork (.fork (.fork (.leaf 467) (.leaf 479)) (.fork (.leaf 487) (.leaf 491))) (.fork (.fork (.leaf 499) (.leaf 503)) (.fork (.leaf 509) (.fork (.leaf 521) (.leaf 523))))) (.fork (.fork (.fork (.leaf 541) (.leaf 547)) (.fork (.leaf 557) (.leaf 563))) (.fork (.fork (.leaf 569) (.leaf 571)) (.fork (.leaf 577) (.fork (.leaf 587) (.leaf 593))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 599) (.leaf 601)) (.fork (.leaf 607) (.leaf 613))) (.fork (.fork (.leaf 617) (.leaf 619)) (.fork (.leaf 631) (.fork (.leaf 641) (.leaf 643))))) (.fork (.fork (.fork (.leaf 647) (.leaf 653)) (.fork (.leaf 659) (.leaf 661))) (.fork (.fork (.leaf 673) (.leaf 677)) (.fork (.leaf 683) (.fork (.leaf 691) (.leaf 701)))))) (.fork (.fork (.fork (.fork (.leaf 709) (.leaf 719)) (.fork (.leaf 727) (.leaf 733))) (.fork (.fork (.leaf 739) (.leaf 743)) (.fork (.leaf 751) (.fork (.leaf 757) (.leaf 761))))) (.fork (.fork (.fork (.leaf 769) (.leaf 773)) (.fork (.leaf 787) (.fork (.leaf 797) (.leaf 809)))) (.fork (.fork (.leaf 811) (.leaf 821)) (.fork (.leaf 823) (.fork (.leaf 827) (.leaf 1049)))))))))

def check145 : Checked (test 145 36 branch145 = true) := ⟨by decide +kernel⟩

noncomputable def branch147 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))) (.fork (.fork (.leaf 43) (.leaf 47)) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))))) (.fork (.fork (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))))) (.fork (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.leaf 127))) (.fork (.fork (.leaf 131) (.leaf 137)) (.fork (.leaf 139) (.fork (.leaf 149) (.leaf 151))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 157) (.leaf 163)) (.fork (.leaf 167) (.leaf 173))) (.fork (.fork (.leaf 179) (.leaf 181)) (.fork (.leaf 191) (.fork (.leaf 193) (.leaf 197))))) (.fork (.fork (.fork (.leaf 199) (.leaf 211)) (.fork (.leaf 223) (.leaf 227))) (.fork (.fork (.leaf 229) (.leaf 233)) (.fork (.leaf 239) (.fork (.leaf 241) (.leaf 251)))))) (.fork (.fork (.fork (.fork (.leaf 257) (.leaf 263)) (.fork (.leaf 269) (.leaf 271))) (.fork (.fork (.leaf 277) (.leaf 281)) (.fork (.leaf 283) (.fork (.leaf 293) (.leaf 307))))) (.fork (.fork (.fork (.leaf 311) (.leaf 313)) (.fork (.leaf 317) (.fork (.leaf 331) (.leaf 337)))) (.fork (.fork (.leaf 347) (.leaf 349)) (.fork (.leaf 353) (.fork (.leaf 359) (.leaf 367)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 373) (.leaf 379)) (.fork (.leaf 383) (.leaf 389))) (.fork (.fork (.leaf 397) (.leaf 401)) (.fork (.leaf 409) (.fork (.leaf 419) (.leaf 421))))) (.fork (.fork (.fork (.leaf 431) (.leaf 433)) (.fork (.leaf 439) (.leaf 443))) (.fork (.fork (.leaf 449) (.leaf 457)) (.fork (.leaf 461) (.fork (.leaf 463) (.leaf 467)))))) (.fork (.fork (.fork (.fork (.leaf 479) (.leaf 487)) (.fork (.leaf 491) (.leaf 499))) (.fork (.fork (.leaf 503) (.leaf 509)) (.fork (.leaf 521) (.fork (.leaf 523) (.leaf 541))))) (.fork (.fork (.fork (.leaf 547) (.leaf 557)) (.fork (.leaf 563) (.fork (.leaf 569) (.leaf 571)))) (.fork (.fork (.leaf 577) (.leaf 587)) (.fork (.leaf 593) (.fork (.leaf 599) (.leaf 601))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 607) (.leaf 613)) (.fork (.leaf 617) (.leaf 619))) (.fork (.fork (.leaf 631) (.leaf 641)) (.fork (.leaf 643) (.fork (.leaf 647) (.leaf 653))))) (.fork (.fork (.fork (.leaf 659) (.leaf 661)) (.fork (.leaf 673) (.leaf 677))) (.fork (.fork (.leaf 683) (.leaf 691)) (.fork (.leaf 701) (.fork (.leaf 709) (.leaf 719)))))) (.fork (.fork (.fork (.fork (.leaf 727) (.leaf 733)) (.fork (.leaf 739) (.leaf 743))) (.fork (.fork (.leaf 751) (.leaf 757)) (.fork (.leaf 761) (.fork (.leaf 769) (.leaf 773))))) (.fork (.fork (.fork (.leaf 787) (.leaf 797)) (.fork (.leaf 809) (.fork (.leaf 811) (.leaf 821)))) (.fork (.fork (.leaf 823) (.leaf 827)) (.fork (.leaf 829) (.fork (.leaf 839) (.leaf 997)))))))))

def check147 : Checked (test 147 32 branch147 = true) := ⟨by decide +kernel⟩

noncomputable def branch149 : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 2) (.leaf 3)) (.fork (.leaf 5) (.leaf 7))) (.fork (.fork (.leaf 11) (.leaf 13)) (.fork (.leaf 17) (.fork (.leaf 19) (.leaf 23))))) (.fork (.fork (.fork (.leaf 29) (.leaf 31)) (.fork (.leaf 37) (.leaf 41))) (.fork (.fork (.leaf 43) (.leaf 47)) (.fork (.leaf 53) (.fork (.leaf 59) (.leaf 61)))))) (.fork (.fork (.fork (.fork (.leaf 67) (.leaf 71)) (.fork (.leaf 73) (.leaf 79))) (.fork (.fork (.leaf 83) (.leaf 89)) (.fork (.leaf 97) (.fork (.leaf 101) (.leaf 103))))) (.fork (.fork (.fork (.leaf 107) (.leaf 109)) (.fork (.leaf 113) (.fork (.leaf 127) (.leaf 131)))) (.fork (.fork (.leaf 137) (.leaf 139)) (.fork (.leaf 149) (.fork (.leaf 151) (.leaf 157))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 163) (.leaf 167)) (.fork (.leaf 173) (.leaf 179))) (.fork (.fork (.leaf 181) (.leaf 191)) (.fork (.leaf 193) (.fork (.leaf 197) (.leaf 199))))) (.fork (.fork (.fork (.leaf 211) (.leaf 223)) (.fork (.leaf 227) (.leaf 229))) (.fork (.fork (.leaf 233) (.leaf 239)) (.fork (.leaf 241) (.fork (.leaf 251) (.leaf 257)))))) (.fork (.fork (.fork (.fork (.leaf 263) (.leaf 269)) (.fork (.leaf 271) (.leaf 277))) (.fork (.fork (.leaf 281) (.leaf 283)) (.fork (.leaf 293) (.fork (.leaf 307) (.leaf 311))))) (.fork (.fork (.fork (.leaf 313) (.leaf 317)) (.fork (.leaf 331) (.fork (.leaf 337) (.leaf 347)))) (.fork (.fork (.leaf 349) (.leaf 353)) (.fork (.leaf 359) (.fork (.leaf 367) (.leaf 373)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 379) (.leaf 383)) (.fork (.leaf 389) (.leaf 397))) (.fork (.fork (.leaf 401) (.leaf 409)) (.fork (.leaf 419) (.fork (.leaf 421) (.leaf 431))))) (.fork (.fork (.fork (.leaf 433) (.leaf 439)) (.fork (.leaf 443) (.leaf 449))) (.fork (.fork (.leaf 457) (.leaf 461)) (.fork (.leaf 463) (.fork (.leaf 467) (.leaf 479)))))) (.fork (.fork (.fork (.fork (.leaf 487) (.leaf 491)) (.fork (.leaf 499) (.leaf 503))) (.fork (.fork (.leaf 509) (.leaf 521)) (.fork (.leaf 523) (.fork (.leaf 541) (.leaf 547))))) (.fork (.fork (.fork (.leaf 557) (.leaf 563)) (.fork (.leaf 569) (.fork (.leaf 571) (.leaf 577)))) (.fork (.fork (.leaf 587) (.leaf 593)) (.fork (.leaf 599) (.fork (.leaf 601) (.leaf 607))))))) (.fork (.fork (.fork (.fork (.fork (.leaf 613) (.leaf 617)) (.fork (.leaf 619) (.leaf 631))) (.fork (.fork (.leaf 641) (.leaf 643)) (.fork (.leaf 647) (.fork (.leaf 653) (.leaf 659))))) (.fork (.fork (.fork (.leaf 661) (.leaf 673)) (.fork (.leaf 677) (.fork (.leaf 683) (.leaf 691)))) (.fork (.fork (.leaf 701) (.leaf 709)) (.fork (.leaf 719) (.fork (.leaf 727) (.leaf 733)))))) (.fork (.fork (.fork (.fork (.leaf 739) (.leaf 743)) (.fork (.leaf 751) (.leaf 757))) (.fork (.fork (.leaf 761) (.leaf 769)) (.fork (.leaf 773) (.fork (.leaf 787) (.leaf 797))))) (.fork (.fork (.fork (.leaf 809) (.leaf 811)) (.fork (.leaf 821) (.fork (.leaf 823) (.leaf 827)))) (.fork (.fork (.leaf 829) (.leaf 839)) (.fork (.leaf 853) (.fork (.leaf 857) (.leaf 1367)))))))))

def check149 : Checked (test 149 22 branch149 = true) := ⟨by decide +kernel⟩

def rows : List {n // Sufficient n} := [
  ⟨7, enough 7 10 branch7 check7⟩,
  ⟨9, enough 9 8 branch9 check9⟩,
  ⟨11, enough 11 6 branch11 check11⟩,
  ⟨13, enough 13 10 branch13 check13⟩,
  ⟨15, enough 15 24 branch15 check15⟩,
  ⟨17, enough 17 36 branch17 check17⟩,
  ⟨19, enough 19 12 branch19 check19⟩,
  ⟨21, enough 21 6 branch21 check21⟩,
  ⟨23, enough 23 8 branch23 check23⟩,
  ⟨25, enough 25 8 branch25 check25⟩,
  ⟨27, enough 27 4 branch27 check27⟩,
  ⟨29, enough 29 8 branch29 check29⟩,
  ⟨31, enough 31 24 branch31 check31⟩,
  ⟨33, enough 33 24 branch33 check33⟩,
  ⟨35, enough 35 12 branch35 check35⟩,
  ⟨37, enough 37 6 branch37 check37⟩,
  ⟨39, enough 39 32 branch39 check39⟩,
  ⟨41, enough 41 36 branch41 check41⟩,
  ⟨43, enough 43 20 branch43 check43⟩,
  ⟨45, enough 45 6 branch45 check45⟩,
  ⟨47, enough 47 8 branch47 check47⟩,
  ⟨49, enough 49 36 branch49 check49⟩,
  ⟨51, enough 51 10 branch51 check51⟩,
  ⟨53, enough 53 10 branch53 check53⟩,
  ⟨55, enough 55 22 branch55 check55⟩,
  ⟨57, enough 57 32 branch57 check57⟩,
  ⟨59, enough 59 22 branch59 check59⟩,
  ⟨61, enough 61 22 branch61 check61⟩,
  ⟨63, enough 63 22 branch63 check63⟩,
  ⟨65, enough 65 56 branch65 check65⟩,
  ⟨67, enough 67 8 branch67 check67⟩,
  ⟨69, enough 69 64 branch69 check69⟩,
  ⟨71, enough 71 10 branch71 check71⟩,
  ⟨73, enough 73 8 branch73 check73⟩,
  ⟨75, enough 75 20 branch75 check75⟩,
  ⟨77, enough 77 10 branch77 check77⟩,
  ⟨79, enough 79 8 branch79 check79⟩,
  ⟨81, enough 81 4 branch81 check81⟩,
  ⟨83, enough 83 10 branch83 check83⟩,
  ⟨85, enough 85 6 branch85 check85⟩,
  ⟨87, enough 87 20 branch87 check87⟩,
  ⟨89, enough 89 72 branch89 check89⟩,
  ⟨91, enough 91 4 branch91 check91⟩,
  ⟨93, enough 93 56 branch93 check93⟩,
  ⟨95, enough 95 24 branch95 check95⟩,
  ⟨97, enough 97 20 branch97 check97⟩,
  ⟨99, enough 99 26 branch99 check99⟩,
  ⟨101, enough 101 6 branch101 check101⟩,
  ⟨103, enough 103 20 branch103 check103⟩,
  ⟨105, enough 105 42 branch105 check105⟩,
  ⟨107, enough 107 26 branch107 check107⟩,
  ⟨109, enough 109 64 branch109 check109⟩,
  ⟨111, enough 111 4 branch111 check111⟩,
  ⟨113, enough 113 6 branch113 check113⟩,
  ⟨115, enough 115 36 branch115 check115⟩,
  ⟨117, enough 117 28 branch117 check117⟩,
  ⟨119, enough 119 24 branch119 check119⟩,
  ⟨121, enough 121 16 branch121 check121⟩,
  ⟨123, enough 123 38 branch123 check123⟩,
  ⟨125, enough 125 16 branch125 check125⟩,
  ⟨127, enough 127 54 branch127 check127⟩,
  ⟨129, enough 129 10 branch129 check129⟩,
  ⟨131, enough 131 36 branch131 check131⟩,
  ⟨133, enough 133 4 branch133 check133⟩,
  ⟨135, enough 135 8 branch135 check135⟩,
  ⟨137, enough 137 20 branch137 check137⟩,
  ⟨139, enough 139 42 branch139 check139⟩,
  ⟨141, enough 141 4 branch141 check141⟩,
  ⟨143, enough 143 16 branch143 check143⟩,
  ⟨145, enough 145 36 branch145 check145⟩,
  ⟨147, enough 147 32 branch147 check147⟩,
  ⟨149, enough 149 22 branch149 check149⟩]

theorem cover (n : ℕ) (lo : 7 ≤ n) (hi : n ≤ 150) (odd : n%2 = 1) :
    Sufficient n := by
  have full : ∀ i : Fin 151, 7 ≤ i.val → i.val % 2 = 1 →
      i.val ∈ rows.map Subtype.val := by decide +kernel
  obtain ⟨q, _, hq⟩ := List.mem_map.mp (full ⟨n,by omega⟩ lo odd)
  change q.val = n at hq
  rw [← hq]
  exact q.property

theorem compare (n p : ℕ) (lo : 7 ≤ n) (hi : n ≤ 150) (odd : n%2 = 1)
    (hp : IsLeast {q : ℕ | q.Prime ∧ tau (q+1) = 2^n} p)
    (m : ℕ) (h : 4^n ≤ tau (m+1)) : p ≤ m := by
  obtain ⟨q, hq, ht, hq'⟩ := cover n lo hi odd
  have hz : 147700800 * (q+1) ≤ 147700800 * (m+1) :=
    hq'.trans ((Nat.pow_le_pow_left h 5).trans (divisor_bound (m+1) (by omega)))
  exact (hp.2 (show q ∈ {r : ℕ | r.Prime ∧ tau (r+1) = 2^n} from ⟨hq,ht⟩)).trans
    (by omega)

end DivisorInterval

theorem OMA.solution : OMA.R_oeis_a343020_R1_H1_R1_H1_R1.H1 := by
  intro n p hi lo ho hp m _ _ hm _ heq
  apply DivisorInterval.compare n p lo hi ho hp m
  rw [heq]
  exact Nat.pow_le_pow_left hm _

