import OMAReductions.R_oeis_a262922_R3_H1_R2_H2_R1_H3_R1

-- Credit: @Takagi-Masao
/-!
# All-true period-three tails with odd additions

Index an odd addition and the subsequent even step by k. Write X k
for the input, D k for the even gcd, and c for the odd increment.
For even R, a value at most c would force a repeating progression of
three additions. Powers of two and twice powers of three exclude both
phases. In the upper range all recurring triples would end in halvings,
contradicting coprimality modulo three. Only pure alternation remains.

For odd R, every tail contains an even addition. A value at most c
forces a fixed phase and infinitely many divisors at least eight.
Otherwise only three words can separate consecutive even additions.
-/
namespace OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H3_R1_H2_R2
open OMA.S_oeis_a262922

/-- Pure alternation with unboundedly late non-halvings. -/
def H1 : Prop :=
  ∀ R u L : ℕ, 4 ≤ R → 2 ∣ R → 0 < u →
    (∀ k ≥ L, (sequence R u (2*k+1)).gcd (2*k+3) = 1) →
    (∀ k ≥ L, (sequence R u (2*k)).gcd (2*k+2) ≠ 1) →
    (∀ l ≥ L, ∃ k ≥ l, 3 ≤ (sequence R u (2*k)).gcd (2*k+2)) →
    False

def H2 : Prop :=
  ∀ R u N M : ℕ, 4 ≤ R → ¬ 2 ∣ R → 0 < u → N ≤ M →
    (∀ n ≥ N, (sequence R u n).gcd (n+2) ≠ 1 ∨
      sequence R u (n+4) ≤ sequence R u (n+1)) →
    (∀ k ≥ M, (sequence R u (2*k+1)).gcd (2*k+3) = 1) →
    (∀ l ≥ M, ∃ k ≥ l, 3 ≤ (sequence R u (2*k)).gcd (2*k+2)) →
    let X := fun k => sequence R u (2*k+1)
    let D := fun k => (sequence R u (2*k+2)).gcd (2*k+4)
    (∃ K ≥ M, K%2 = 1 ∧
        (∀ i ≥ K, i%2 = 1 →
          X i ≤ 2*i+3+R ∧ D i = 1 ∧ 4 ≤ D (i+1) ∧ 2 ∣ D (i+1) ∧ ¬ 3 ∣ D (i+1)) ∧
        (∀ l ≥ K, ∃ i ≥ l, i%2 = 1 ∧ 8 ≤ D (i+1))) → False

def H3 : Prop :=
  ∀ R u N M : ℕ, 4 ≤ R → ¬ 2 ∣ R → 0 < u → N ≤ M →
    (∀ n ≥ N, (sequence R u n).gcd (n+2) ≠ 1 ∨
      sequence R u (n+4) ≤ sequence R u (n+1)) →
    (∀ k ≥ M, (sequence R u (2*k+1)).gcd (2*k+3) = 1) →
    (∀ l ≥ M, ∃ k ≥ l, 3 ≤ (sequence R u (2*k)).gcd (2*k+2)) →
    let X := fun k => sequence R u (2*k+1)
    let D := fun k => (sequence R u (2*k+2)).gcd (2*k+4)
    (∃ K ≥ M, D K = 1 ∧
        (∀ i ≥ K, 2*i+3+R < X i ∧ D i ≤ 4 ∧ (D i = 1 → ((D (i+1) = 2 ∧ D (i+2) = 1) ∨
      (D (i+1) = 4 ∧ D (i+2) = 1) ∨
      (D (i+1) = 2 ∧ D (i+2) = 3 ∧ D (i+3) = 1)))) ∧
        (∀ l ≥ K, ∃ i ≥ l, D i = 1 ∧ D (i+1) = 2 ∧ D (i+2) = 1)) → False

namespace EvenTail

namespace Walk
variable {R M : ℕ} {X D : ℕ → ℕ} (p :
    (2 ∣ R) ∧
    (4 ≤ R) ∧
    (∀ k ≥ M, (X k).gcd (2*k+3) = 1) ∧
    (∀ k ≥ M, D k = (X k + (2*k+3+R)).gcd (2*k+4)) ∧
    (∀ k ≥ M, D k = 1 → X (k+1) = X k + 2*(2*k+3+R)+1) ∧
    (∀ k ≥ M, D k ≠ 1 → D k * X (k+1) = X k + (2*k+3+R)) ∧
    (∀ k ≥ M, D (k+1) = 1 → X (k+1) + (2*k+3+R)+5 ≤ X k) ∧
    (∀ k ≥ M, D k = 1 → X (k+2) ≤ X k + (2*k+3+R)) ∧
    (∀ l ≥ M, ∃ k ≥ l, D k = 1))
include p

lemma par : 2 ∣ R :=
  p.1

lemma range : 4 ≤ R :=
  p.2.1

lemma odd : ∀ k ≥ M, (X k).gcd (2*k+3) = 1 :=
  p.2.2.1

lemma gcd : ∀ k ≥ M, D k = (X k + (2*k+3+R)).gcd (2*k+4) :=
  p.2.2.2.1

lemma plus : ∀ k ≥ M, D k = 1 → X (k+1) = X k + 2*(2*k+3+R)+1 :=
  p.2.2.2.2.1

lemma div : ∀ k ≥ M, D k ≠ 1 → D k * X (k+1) = X k + (2*k+3+R) :=
  p.2.2.2.2.2.1

lemma high : ∀ k ≥ M, D (k+1) = 1 → X (k+1) + (2*k+3+R)+5 ≤ X k :=
  p.2.2.2.2.2.2.1

lemma low : ∀ k ≥ M, D k = 1 → X (k+2) ≤ X k + (2*k+3+R) :=
  p.2.2.2.2.2.2.2.1

lemma often : ∀ l ≥ M, ∃ k ≥ l, D k = 1 :=
  p.2.2.2.2.2.2.2.2

lemma apart (k : ℕ) (hk : M ≤ k) (a : D k = 1) : D (k+1) ≠ 1 := by
  intro b
  have := high p k hk b
  have := plus p k hk a
  omega

lemma divisor (k : ℕ) (hk : M ≤ k) : D k ∣ 2*k+4 := by
  rw [gcd p k hk]
  exact Nat.gcd_dvd_right _ _

lemma two (k : ℕ) (hk : M ≤ k) (a : D k ≠ 1) : 2 ≤ D k := by
  have := Nat.pos_of_dvd_of_pos (divisor p k hk) (by omega)
  omega

lemma half (k : ℕ) (hk : M ≤ k) (a : D k ≠ 1) :
    2*X (k+1) ≤ X k + (2*k+3+R) := by
  rw [← div p k hk a]
  exact Nat.mul_le_mul_right _ (two p k hk a)

lemma evenX (k : ℕ) (hk : M ≤ k) (a : D k = 1) : 2 ∣ X k := by
  have := par p
  by_contra h
  have t : 2 ∣ D k := by
    rw [gcd p k hk]
    exact Nat.dvd_gcd (by omega) (by omega)
  omega

lemma after (k : ℕ) (hk : M ≤ k) (a : D k = 1) : 2 ∣ D (k+1) := by
  rw [gcd p (k+1) (by omega)]
  have := par p
  have := evenX p k hk a
  have := plus p k hk a
  exact Nat.dvd_gcd (by omega) (by omega)

lemma absorb (k : ℕ) (hk : M ≤ k) (a : D (k+1) = 1)
    (e : ℕ) (he : 2^e ∣ 2*k+4) : 2^e ∣ D k := by
  have ne : D k ≠ 1 := fun b => apart p k hk b a
  obtain ⟨s, hs⟩ := evenX p (k+1) (by omega) a
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ] at he ⊢
    obtain ⟨t, ht⟩ := ih (dvd_trans (dvd_mul_right _ _) he)
    have eq := div p k hk ne
    rw [gcd p k hk, ← eq]
    apply Nat.dvd_gcd _ he
    rw [ht, hs]
    exact ⟨t*s, by ring⟩

lemma block (k : ℕ) (hk : M ≤ k) (a : D k = 1) :
    D (k+1) * X (k+2) = X k + 3*(2*k+3+R)+3 := by
  have eq : D (k+1) * X (k+2) = X (k+1) + (2*(k+1)+3+R) :=
    div p (k+1) (by omega) (apart p k hk a)
  have := plus p k hk a
  omega

lemma bound (k : ℕ) (hk : M ≤ k) :
    X (k+1) ≤ 5*(2*k+3+R) + (X M - (k-M)) ∧
    (D k ≠ 1 → X (k+1) ≤ 3*(2*k+3+R) + (X M - (k-M))) := by
  induction k, hk using Nat.le_induction with
  | base =>
    by_cases a : D M = 1
    · have := plus p M le_rfl a
      exact ⟨by omega, fun h => (h a).elim⟩
    · have := half p M le_rfl a
      exact ⟨by omega, fun _ => by omega⟩
  | succ k hk ih =>
    by_cases a : D (k+1) = 1
    · have := plus p (k+1) (by omega) a
      have := ih.2 (fun b => apart p k hk b a)
      exact ⟨by omega, fun h => (h a).elim⟩
    · have := half p (k+1) (by omega) a
      have := ih.1
      exact ⟨by omega, fun _ => by omega⟩

lemma ceiling (k : ℕ) (hk : M + X M + 1 ≤ k) (a : D k = 1) :
    X k + 6 ≤ 3*(2*k+3+R) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i+1 := ⟨k-1, by omega⟩
  have := (bound p i (by omega)).2 (fun b => apart p i (by omega) b a)
  omega

/-- Below the increment, a missing even addition would persist forever. -/
lemma forced (k : ℕ) (hk : M ≤ k) (h : X k ≤ 2*k+3+R) : D k = 1 := by
  by_contra b
  have all : ∀ j ≥ k, D j ≠ 1 ∧ X j ≤ 2*j+3+R := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact ⟨b,h⟩
    | succ j hj ih =>
      have := half p j (by omega) ih.1
      refine ⟨fun a => ?_, by omega⟩
      have := high p j (by omega) a
      omega
  obtain ⟨i, hi, a⟩ := often p k hk
  exact (all i hi).1 a

lemma small (k : ℕ) (hk : M ≤ k) (h : X k ≤ 2*k+3+R) :
    4 ≤ D (k+1) ∧ X (k+2) ≤ 2*(k+2)+3+R := by
  have a := forced p k hk h
  have eq := block p k hk a
  have ge : 4 ≤ D (k+1) := by
    have := after p k hk a
    have := two p (k+1) (by omega) (apart p k hk a)
    have := low p k hk a
    by_contra bad
    rw [show D (k+1) = 2 by omega] at eq
    omega
  have := Nat.mul_le_mul_right (X (k+2)) ge
  exact ⟨ge, by omega⟩


omit p in
lemma progress {P : ℕ → Prop} {k : ℕ} (base : P k)
    (step : ∀ i ≥ k, P i → P (i+2)) :
    ∀ i ≥ k, i%2 = k%2 → P i := by
  have aux (t : ℕ) : P (k+2*t) := by
    induction t with
    | zero => exact base
    | succ t ih =>
      rw [show k+2*(t+1) = k+2*t+2 by omega]
      exact step _ (by omega) ih
  intro i hi he
  obtain ⟨t, ht⟩ : ∃ t, i = k+2*t := ⟨(i-k)/2, by omega⟩
  rw [ht]
  exact aux t

/-- If the last modulus in a block is a multiple of four, the
following even input forces the gcd to absorb the full power of two. -/
lemma takePow (k : ℕ) (hk : M ≤ k) (a : D (k+2) = 1)
    (e : ℕ) (he : 2^e ∣ 2*k+6) : 2^e ∣ D (k+1) := by
  apply absorb p (k+1) (by omega) a
  rwa [show 2*(k+1)+4 = 2*k+6 by omega]

lemma phase (k : ℕ) (_hk : M ≤ k)
    (ray : ∀ i ≥ k, i%2 = k%2 → D i = 1) : k%2 = 0 := by
  by_contra h
  let e := 2*k+2*M+2*X M+100*R+200
  let n := 2^e
  have large : 2*k+2*M+2*X M+100*R+200 < n := Nat.lt_two_pow_self
  have h8 : 8 ∣ n := Nat.pow_dvd_pow 2 (show 3 ≤ e by dsimp [e]; omega)
  obtain ⟨j, hj⟩ : ∃ j, n = 2*j+14 := ⟨(n-14)/2, by omega⟩
  have a := ray j (by omega) (by omega)
  have b := ray (j+2) (by omega) (by omega)
  have c := ray (j+4) (by omega) (by omega)
  have f := ray (j+6) (by omega) (by omega)
  have bd := ceiling p j (by omega) a
  have d8 : 8 ∣ D (j+1) := takePow p j (by omega) b 3 (by change 8 ∣ _; omega)
  have d4 : 4 ∣ D (j+2+1) := takePow p (j+2) (by omega) c 2 (by change 4 ∣ _; omega)
  have dl : 8 ≤ D (j+1) :=
    Nat.le_of_dvd (by have := two p (j+1) (by omega) (apart p j (by omega) a); omega) d8
  have dm : 4 ≤ D (j+2+1) :=
    Nat.le_of_dvd (by have := two p (j+2+1) (by omega) (apart p (j+2) (by omega) b); omega) d4
  have t₁ := Nat.mul_le_mul_right (X (j+2)) dl
  rw [block p j (by omega) a] at t₁
  have t₂ := Nat.mul_le_mul_right (X (j+2+2)) dm
  rw [block p (j+2) (by omega) b] at t₂
  change 4*X (j+4) ≤ X (j+2) + 3*(2*(j+2)+3+R)+3 at t₂
  have dn : n ∣ D (j+4+1) := takePow p (j+4) (by omega) f e (by
    change n ∣ _
    rw [show 2*(j+4)+6 = n by omega])
  have dv : n ∣ X (j+4) + 3*(2*(j+4)+3+R)+3 := by
    rw [← block p (j+4) (by omega) c]
    exact dvd_mul_of_dvd_left dn _
  have lower : 3*n < X (j+4) + 3*(2*(j+4)+3+R)+3 := by
    have := range p
    omega
  have upper : X (j+4) + 3*(2*(j+4)+3+R)+3 < 4*n := by omega
  obtain ⟨t, ht⟩ := dv
  by_cases tt : t ≤ 3
  · have := Nat.mul_le_mul_left n tt; omega
  · have := Nat.mul_le_mul_left n (show 4 ≤ t by omega); omega

lemma noThree (k : ℕ) (hk : M ≤ k) (a : D k = 1) : ¬ 3 ∣ D (k+1) := by
  intro h
  have dvd := dvd_trans h (divisor p (k+1) (by omega))
  have mul := dvd_mul_of_dvd_left h (X (k+2))
  rw [block p k hk a] at mul
  have bad : 3 ∣ (X k).gcd (2*k+3) := Nat.dvd_gcd (by omega) (by omega)
  rw [odd p k hk] at bad
  omega

lemma floor (k : ℕ) (hk : M ≤ k) : 2*k+3+R < X k := by
  by_contra h
  have ray := progress (P := fun i => X i ≤ 2*i+3+R) (k := k)
    (by omega) (fun i hi low => (small p i (by omega) low).2)
  have phase := phase p k hk fun i hi he => forced p i (by omega) (ray i hi he)
  let e := k+4
  have big : k+4 < 3^e := Nat.lt_pow_self (by omega)
  have parity (t : ℕ) : 3^t % 2 = 1 := by
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ]; omega
  obtain ⟨j, hj⟩ : ∃ j, 3^e = j+3 := ⟨3^e-3, by omega⟩
  have hpar := parity e
  have sx := ray j (by omega) (by omega)
  have great := (small p j (by omega) sx).1
  have ns := noThree p j (by omega) (forced p j (by omega) sx)
  have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr ns).symm.pow_right e
  have dv := divisor p (j+1) (by omega)
  rw [show 2*(j+1)+4 = 2*3^e by omega] at dv
  have := Nat.le_of_dvd (by omega : 0 < 2) (cop.dvd_of_dvd_mul_right dv)
  omega


lemma back (k : ℕ) (hk : M + X M ≤ k) (a : D (k+2) = 1) : D k = 1 := by
  by_contra b
  have := (bound p k (by omega)).2 b
  have g : 2 ∣ D (k+1) := absorb p (k+1) (by omega) a 1 (by change 2 ∣ _; omega)
  have pos := two p (k+1) (by omega) (fun z => apart p (k+1) (by omega) z a)
  have h : X (k+2) + (2*(k+1)+3+R)+5 ≤ X (k+1) := high p (k+1) (by omega) a
  have e : D (k+1) * X (k+2) = X (k+1) + (2*(k+1)+3+R) :=
    div p (k+1) (by omega) (fun z => apart p (k+1) (by omega) z a)
  have f := floor p (k+2) (by omega)
  by_cases big : 4 ≤ D (k+1)
  · have := Nat.mul_le_mul_right (X (k+2)) big
    omega
  rw [show D (k+1) = 2 by omega] at e
  omega

lemma forward (k : ℕ) (hk : M + X M ≤ k) (a : D k = 1) : D (k+2) = 1 := by
  by_contra b
  have gap : ∀ i ≥ k+1, D i ≠ 1 ∧ D (i+1) ≠ 1 := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact ⟨apart p k (by omega) a, b⟩
    | succ i hi ih => exact ⟨ih.2, fun c => ih.1 (back p i (by omega) c)⟩
  obtain ⟨i, hi, c⟩ := often p (k+1) (by omega)
  exact (gap i hi).1 c

lemma triple (k : ℕ) (hk : M + X M + 1 ≤ k) (a : D k = 1) :
    2*X (k+2) = X k + 3*(2*k+3+R) + 3 := by
  have ray := progress (P := fun i => D i = 1) a (fun i hi => forward p i (by omega))
  have h := phase p k (by omega) ray
  have lo := floor p (k+2) (by omega)
  have bd := ceiling p k hk a
  have eq := block p k (by omega) a
  have n := divisor p (k+1) (by omega)
  have ne : ¬ 4 ∣ D (k+1) := fun z => by have := dvd_trans z n; omega
  have ev := after p k (by omega) a
  have pos := two p (k+1) (by omega) (apart p k (by omega) a)
  by_cases big : 6 ≤ D (k+1)
  · have := Nat.mul_le_mul_right (X (k+2)) big
    omega
  rwa [show D (k+1) = 2 by omega] at eq

lemma exactRow (k : ℕ) (hk : M + X M + 1 ≤ k) (a : D k = 1) :
    X k + 21 = 3*(2*k+3+R) := by
  have descend : ∀ t i, M + X M + 1 ≤ i → D i = 1 → ((X i+21 - 3*(2*i+3+R)) + (3*(2*i+3+R) - (X i+21))) ≤ t →
      X i + 21 = 3*(2*i+3+R) := by
    intro t
    induction t with
    | zero => intro i _ _ h; omega
    | succ t ih =>
      intro i hi b h
      have := triple p i hi b
      have := ih (i+2) (by omega) (forward p i (by omega) b) (by omega)
      omega
  exact descend _ k hk a le_rfl

theorem impossible : False := by
  obtain ⟨k, hk, a⟩ := often p (M+X M+1) (by omega)
  have avoid (i : ℕ) (hi : M+X M+1 ≤ i) (b : D i = 1) : ¬ 3 ∣ 2*i+3 := by
    intro h
    have := exactRow p i hi b
    have h3 : 3 ∣ (X i).gcd (2*i+3) := Nat.dvd_gcd (by omega) h
    rw [odd p i (by omega)] at h3
    omega
  have b := forward p k (by omega) a
  have h : k = 3*(k/3) ∨ k = 3*(k/3)+1 ∨ k = 3*(k/3)+2 := by omega
  rcases h with h|h|h
  · exact avoid k hk a ⟨2*(k/3)+1, by omega⟩
  · exact avoid (k+2) (by omega) b ⟨2*(k/3)+3, by omega⟩
  · exact avoid (k+4) (by omega) (forward p (k+2) (by omega) b) ⟨2*(k/3)+5, by omega⟩

end Walk

lemma add {R u n : ℕ} (h : (sequence R u n).gcd (n+2) = 1) :
    sequence R u (n+1) = sequence R u n + (n+2) + R := by
  rw [OMA.S_oeis_a262922.sequence.eq_2, if_pos h]

theorem eventual {R u N M : ℕ} (hr : 4 ≤ R) (hp : 2 ∣ R) (hn : N ≤ M)
    (ht : ∀ n ≥ N, (sequence R u n).gcd (n+2) ≠ 1 ∨
      sequence R u (n+4) ≤ sequence R u (n+1))
    (ho : ∀ k ≥ M, (sequence R u (2*k+1)).gcd (2*k+3) = 1) :
    ∃ L ≥ M, ∀ k ≥ L, (sequence R u (2*k)).gcd (2*k+2) ≠ 1 := by
  by_contra h
  have hf (l : ℕ) (hl : M ≤ l) : ∃ k ≥ l, (sequence R u (2*k)).gcd (2*k+2) = 1 := by
    by_contra h'
    exact h ⟨l,hl,fun k hk he => h' ⟨k,hk,he⟩⟩
  let X := fun k => sequence R u (2*k+1)
  let D := fun k => (sequence R u (2*k+2)).gcd (2*k+4)
  have odd (k : ℕ) (hk : M ≤ k) :
      sequence R u (2*k+2) = sequence R u (2*k+1) + (2*k+3) + R :=
    add (n := 2*k+1) (ho k hk)
  apply Walk.impossible (X := X) (D := D) (R := R) (M := M)
  refine ⟨hp,hr,ho,?_,?_,?_,?_,?_,?_⟩
  · intro k hk
    unfold X D
    rw [odd k hk, Nat.add_assoc]
  · intro k hk ha
    have eq : sequence R u (2*k+3) = sequence R u (2*k+2) + (2*k+4) + R :=
      add (n := 2*k+2) ha
    have := odd k hk
    dsimp [X]
    rw [show 2*(k+1)+1 = 2*k+3 by omega]
    omega
  · intro k hk ha
    dsimp [X, D]
    rw [show 2*(k+1)+1 = 2*k+2+1 by omega, OMA.S_oeis_a262922.sequence.eq_2 R u (2*k+2),
      if_neg ha, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), odd k hk]
    omega
  · intro k hk ha
    have low : sequence R u (2*k+5) ≤ sequence R u (2*k+2) :=
      (ht (2*k+1) (by omega)).resolve_left (fun h => h (ho k hk))
    have e : sequence R u (2*(k+1)+3) = sequence R u (2*(k+1)+2) + (2*(k+1)+4) + R :=
      add (n := 2*(k+1)+2) ha
    rw [show 2*(k+1)+3 = 2*k+5 by omega, odd (k+1) (by omega)] at e
    rw [odd k hk] at low
    dsimp [X]
    omega
  · intro k hk _
    have low : sequence R u (2*k+5) ≤ sequence R u (2*k+2) :=
      (ht (2*k+1) (by omega)).resolve_left (fun h => h (ho k hk))
    rw [odd k hk] at low
    dsimp [X]
    rw [show 2*(k+2)+1 = 2*k+5 by omega]
    omega
  · intro l hl
    obtain ⟨j, hj, hg⟩ := hf (l+1) (by omega)
    refine ⟨j-1, by omega, ?_⟩
    unfold D
    rwa [show 2*(j-1)+2 = 2*j by omega, show 2*(j-1)+4 = 2*j+2 by omega]

end EvenTail

namespace OddTail

namespace Walk
variable {R M : ℕ} {X D : ℕ → ℕ} (p :
    (¬ 2 ∣ R) ∧
    (4 ≤ R) ∧
    (∀ k ≥ M, (X k).gcd (2*k+3) = 1) ∧
    (∀ k ≥ M, D k = (X k + (2*k+3+R)).gcd (2*k+4)) ∧
    (∀ k ≥ M, D k = 1 → X (k+1) = X k + 2*(2*k+3+R)+1) ∧
    (∀ k ≥ M, D k ≠ 1 → D k * X (k+1) = X k + (2*k+3+R)) ∧
    (∀ k ≥ M, D (k+1) = 1 → X (k+1) + (2*k+3+R)+5 ≤ X k) ∧
    (∀ k ≥ M, D k = 1 → X (k+2) ≤ X k + (2*k+3+R)))
include p

lemma par : ¬ 2 ∣ R :=
  p.1

lemma range : 4 ≤ R :=
  p.2.1

lemma odd : ∀ k ≥ M, (X k).gcd (2*k+3) = 1 :=
  p.2.2.1

lemma gcd : ∀ k ≥ M, D k = (X k + (2*k+3+R)).gcd (2*k+4) :=
  p.2.2.2.1

lemma plus : ∀ k ≥ M, D k = 1 → X (k+1) = X k + 2*(2*k+3+R)+1 :=
  p.2.2.2.2.1

lemma div : ∀ k ≥ M, D k ≠ 1 → D k * X (k+1) = X k + (2*k+3+R) :=
  p.2.2.2.2.2.1

lemma high : ∀ k ≥ M, D (k+1) = 1 → X (k+1) + (2*k+3+R)+5 ≤ X k :=
  p.2.2.2.2.2.2.1

lemma low : ∀ k ≥ M, D k = 1 → X (k+2) ≤ X k + (2*k+3+R) :=
  p.2.2.2.2.2.2.2

lemma apart (k : ℕ) (hk : M ≤ k) (a : D k = 1) : D (k+1) ≠ 1 := by
  intro b
  have := high p k hk b
  have := plus p k hk a
  omega

lemma divisor (k : ℕ) (hk : M ≤ k) : D k ∣ 2*k+4 := by
  rw [gcd p k hk]
  exact Nat.gcd_dvd_right _ _

lemma two (k : ℕ) (hk : M ≤ k) (a : D k ≠ 1) : 2 ≤ D k := by
  have := Nat.pos_of_dvd_of_pos (divisor p k hk) (by omega)
  omega

lemma half (k : ℕ) (hk : M ≤ k) (a : D k ≠ 1) :
    2*X (k+1) ≤ X k + (2*k+3+R) := by
  rw [← div p k hk a]
  exact Nat.mul_le_mul_right _ (two p k hk a)

lemma oddX (k : ℕ) (hk : M ≤ k) (a : D k = 1) : ¬ 2 ∣ X k := by
  have := par p
  intro h
  have t : 2 ∣ D k := by
    rw [gcd p k hk]
    exact Nat.dvd_gcd (by omega) (by omega)
  omega

lemma after (k : ℕ) (hk : M ≤ k) (a : D k = 1) : 2 ∣ D (k+1) := by
  rw [gcd p (k+1) (by omega)]
  have := par p
  have := oddX p k hk a
  have := plus p k hk a
  exact Nat.dvd_gcd (by omega) (by omega)

lemma absorb (k : ℕ) (hk : M ≤ k) (ne : D k ≠ 1) (a : 2 ∣ X (k+1))
    (e : ℕ) (he : 2^e ∣ 2*k+4) : 2^e ∣ D k := by
  obtain ⟨s, hs⟩ := a
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ] at he ⊢
    obtain ⟨t, ht⟩ := ih (dvd_trans (dvd_mul_right _ _) he)
    have eq := div p k hk ne
    rw [gcd p k hk, ← eq]
    apply Nat.dvd_gcd _ he
    rw [ht, hs]
    exact ⟨t*s, by ring⟩

lemma block (k : ℕ) (hk : M ≤ k) (a : D k = 1) :
    D (k+1) * X (k+2) = X k + 3*(2*k+3+R)+3 := by
  have eq : D (k+1) * X (k+2) = X (k+1) + (2*(k+1)+3+R) :=
    div p (k+1) (by omega) (apart p k hk a)
  have := plus p k hk a
  omega

lemma bound (k : ℕ) (hk : M ≤ k) :
    X (k+1) ≤ 5*(2*k+3+R) + (X M - (k-M)) ∧
    (D k ≠ 1 → X (k+1) ≤ 3*(2*k+3+R) + (X M - (k-M))) := by
  induction k, hk using Nat.le_induction with
  | base =>
    by_cases a : D M = 1
    · have := plus p M le_rfl a
      exact ⟨by omega, fun h => (h a).elim⟩
    · have := half p M le_rfl a
      exact ⟨by omega, fun _ => by omega⟩
  | succ k hk ih =>
    by_cases a : D (k+1) = 1
    · have := plus p (k+1) (by omega) a
      have := ih.2 (fun b => apart p k hk b a)
      exact ⟨by omega, fun h => (h a).elim⟩
    · have := half p (k+1) (by omega) a
      have := ih.1
      exact ⟨by omega, fun _ => by omega⟩


/-- A late odd value would stay odd until a power of two, where
the gcd would have to be one. -/
lemma stayEven (l : ℕ) (hl : M ≤ l) (never : ∀ i ≥ l, D i ≠ 1) :
    ∀ i ≥ l, 2 ∣ X i := by
  intro i hi
  let e := 2*i+6
  have big : 2*i+6 < 2^e := Nat.lt_two_pow_self
  have even : 2 ∣ 2^e := Nat.pow_dvd_pow 2 (show 1 ≤ e by dsimp [e]; omega)
  obtain ⟨j, hj⟩ : ∃ j, 2^e = 2*j+4 := ⟨(2^e-4)/2, by omega⟩
  have s := divisor p j (by omega)
  rw [← hj] at s
  obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp s
  have two : 2 ∣ D j := by
    have := never j (by omega)
    have tt : 0 < t := by
      by_contra h
      rw [show t = 0 by omega, pow_zero] at ht
      omega
    rw [ht]
    exact Nat.pow_dvd_pow 2 (show 1 ≤ t by omega)
  have odd := par p
  have hdiv (k : ℕ) (hk : l ≤ k) (he : 2 ∣ X (k+1)) : 2 ∣ X k := by
    have := dvd_mul_of_dvd_right he (D k)
    rw [div p k (by omega) (never k hk)] at this
    omega
  have back (d k : ℕ) (hk : l ≤ k) (hj' : k+d=j) : 2 ∣ X k := by
    induction d generalizing k with
    | zero =>
      have := dvd_mul_of_dvd_left two (X (j+1))
      rw [div p j (by omega) (never j (by omega))] at this
      rw [show k=j by omega]
      omega
    | succ d ih => exact hdiv k hk (ih (k+1) (by omega) (by omega))
  exact back (j-i) i hi (by omega)

/-- At a power of two the entire modulus would have to divide.
Four steps earlier, divisibility by four makes the numerator too small. -/
lemma often (l : ℕ) (hl : M ≤ l) : ∃ k ≥ l, D k = 1 := by
  by_contra bad
  have never : ∀ i ≥ l, D i ≠ 1 := fun i hi a => bad ⟨i,hi,a⟩
  have ev := stayEven p l hl never
  let e := 2*l+2*X M+100*R+100
  let n := 2^e
  have big : 2*l+2*X M+100*R+100 < n := Nat.lt_two_pow_self
  have dv4 : 4 ∣ n := Nat.pow_dvd_pow 2 (show 2 ≤ e by dsimp [e]; omega)
  obtain ⟨j, hj⟩ : ∃ j, n = 2*j+12 := ⟨(n-12)/2, by omega⟩
  have a := (bound p j (by omega)).2 (never j (by omega))
  have b : 2*X (j+2) ≤ X (j+1)+(2*(j+1)+3+R) :=
    half p (j+1) (by omega) (never _ (by omega))
  have dvd : 4 ∣ D (j+2) :=
    absorb p (j+2) (by omega) (never _ (by omega)) (ev _ (by omega)) 2 (by change 4 ∣ _; omega)
  have hp := two p (j+2) (by omega) (never _ (by omega))
  have c := Nat.mul_le_mul_right (X (j+2+1)) (Nat.le_of_dvd (by omega) dvd)
  rw [div p (j+2) (by omega) (never _ (by omega))] at c
  change 4*X (j+3) ≤ X (j+2)+(2*(j+2)+3+R) at c
  have d : 2*X (j+4) ≤ X (j+3)+(2*(j+3)+3+R) :=
    half p (j+3) (by omega) (never _ (by omega))
  have v : n ∣ D (j+4) :=
    absorb p (j+4) (by omega) (never _ (by omega)) (ev _ (by omega)) e (by
      change n ∣ _
      rw [show 2*(j+4)+4 = n by omega])
  have w := dvd_mul_of_dvd_left v (X (j+4+1))
  rw [div p (j+4) (by omega) (never _ (by omega))] at w
  obtain ⟨t, ht⟩ := w
  have := range p
  by_cases h : t ≤ 1
  · have := Nat.mul_le_mul_left n h; omega
  · have := Nat.mul_le_mul_left n (show 2 ≤ t by omega); omega

lemma ceiling (k : ℕ) (hk : M + X M + 1 ≤ k) (a : D k = 1) :
    X k + 6 ≤ 3*(2*k+3+R) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i+1 := ⟨k-1, by omega⟩
  have := (bound p i (by omega)).2 (fun b => apart p i (by omega) b a)
  omega

/-- Below the increment, a missing even addition would persist forever. -/
lemma forced (k : ℕ) (hk : M ≤ k) (h : X k ≤ 2*k+3+R) : D k = 1 := by
  by_contra b
  have all : ∀ j ≥ k, D j ≠ 1 ∧ X j ≤ 2*j+3+R := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact ⟨b,h⟩
    | succ j hj ih =>
      have := half p j (by omega) ih.1
      refine ⟨fun a => ?_, by omega⟩
      have := high p j (by omega) a
      omega
  obtain ⟨i, hi, a⟩ := often p k hk
  exact (all i hi).1 a

lemma small (k : ℕ) (hk : M ≤ k) (h : X k ≤ 2*k+3+R) :
    4 ≤ D (k+1) ∧ X (k+2) ≤ 2*(k+2)+3+R := by
  have a := forced p k hk h
  have eq := block p k hk a
  have ge : 4 ≤ D (k+1) := by
    have := after p k hk a
    have := two p (k+1) (by omega) (apart p k hk a)
    have := low p k hk a
    by_contra bad
    rw [show D (k+1) = 2 by omega] at eq
    omega
  have := Nat.mul_le_mul_right (X (k+2)) ge
  exact ⟨ge, by omega⟩


omit p in
lemma progress {P : ℕ → Prop} {k : ℕ} (base : P k)
    (step : ∀ i ≥ k, P i → P (i+2)) :
    ∀ i ≥ k, i%2 = k%2 → P i := by
  have aux (t : ℕ) : P (k+2*t) := by
    induction t with
    | zero => exact base
    | succ t ih =>
      rw [show k+2*(t+1) = k+2*t+2 by omega]
      exact step _ (by omega) ih
  intro i hi he
  obtain ⟨t, ht⟩ : ∃ t, i = k+2*t := ⟨(i-k)/2, by omega⟩
  rw [ht]
  exact aux t

lemma noThree (k : ℕ) (hk : M ≤ k) (a : D k = 1) : ¬ 3 ∣ D (k+1) := by
  intro h
  have dvd := dvd_trans h (divisor p (k+1) (by omega))
  have mul := dvd_mul_of_dvd_left h (X (k+2))
  rw [block p k hk a] at mul
  have bad : 3 ∣ (X k).gcd (2*k+3) := Nat.dvd_gcd (by omega) (by omega)
  rw [odd p k hk] at bad
  omega

lemma phase (k : ℕ) (hk : M ≤ k) (h : X k ≤ 2*k+3+R) : k%2 = 1 := by
  by_contra he
  have ray := progress (P := fun i => X i ≤ 2*i+3+R) (k := k)
    (by omega) (fun i hi low => (small p i (by omega) low).2)
  have phase : k%2 = 0 := by omega
  let e := k+4
  have big : k+4 < 3^e := Nat.lt_pow_self (by omega)
  have parity (t : ℕ) : 3^t % 2 = 1 := by
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ]; omega
  obtain ⟨j, hj⟩ : ∃ j, 3^e = j+3 := ⟨3^e-3, by omega⟩
  have hpar := parity e
  have sx := ray j (by omega) (by omega)
  have great := (small p j (by omega) sx).1
  have ns := noThree p j (by omega) (forced p j (by omega) sx)
  have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr ns).symm.pow_right e
  have dv := divisor p (j+1) (by omega)
  rw [show 2*(j+1)+4 = 2*3^e by omega] at dv
  have := Nat.le_of_dvd (by omega : 0 < 2) (cop.dvd_of_dvd_mul_right dv)
  omega



/-- In the upper range, a value at most twice the increment must
start a three-addition block, as any division would trap the orbit. -/
lemma entry (hi : ∀ j ≥ M, 2*j+3+R < X j) (k : ℕ) (hk : M ≤ k)
    (h : X k ≤ 2*(2*k+3+R)) : D k = 1 := by
  by_contra b
  have all : ∀ j ≥ k, D j ≠ 1 ∧ X j ≤ 2*(2*j+3+R) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact ⟨b,h⟩
    | succ j hj ih =>
      have := half p j (by omega) ih.1
      have eq := div p j (by omega) ih.1
      have := two p j (by omega) ih.1
      have := hi (j+1) (by omega)
      have d : D j = 2 := by
        by_contra bad
        have := Nat.mul_le_mul_right (X (j+1)) (show 3 ≤ D j by omega)
        omega
      rw [d] at eq
      refine ⟨fun a => ?_, by omega⟩
      have := high p j (by omega) a
      omega
  obtain ⟨i, hh, a⟩ := often p k hk
  exact (all i hh).1 a

/-- All possible return words between blocks in the upper range. -/
lemma options (hi : ∀ j ≥ M, 2*j+3+R < X j) (k : ℕ)
    (hk : M+X M+1 ≤ k) (a : D k = 1) : ((D (k+1) = 2 ∧ D (k+2) = 1) ∨
  (D (k+1) = 4 ∧ D (k+2) = 1) ∨
  (D (k+1) = 2 ∧ D (k+2) = 3 ∧ D (k+3) = 1)) := by
  have u := ceiling p k hk a
  have eq := block p k (by omega) a
  have ev := after p k (by omega) a
  have lo := hi (k+2) (by omega)
  have pos := two p (k+1) (by omega) (apart p k (by omega) a)
  have bd : 2*X (k+2) ≤ X k + 3*(2*k+3+R)+3 := by
    rw [← eq]
    exact Nat.mul_le_mul_right _ pos
  by_cases h4 : 4 ≤ D (k+1)
  · have := Nat.mul_le_mul_right (X (k+2)) h4
    have f : D (k+1) = 4 := by
      by_contra nf
      have := Nat.mul_le_mul_right (X (k+2)) (show 6 ≤ D (k+1) by omega)
      omega
    exact Or.inr (Or.inl ⟨f, entry p hi (k+2) (by omega) (by omega)⟩)
  have d : D (k+1) = 2 := by omega
  by_cases h : D (k+2) = 1
  · exact Or.inl ⟨d,h⟩
  have t : 2*X (k+3) ≤ X (k+2)+(2*(k+2)+3+R) := half p (k+2) (by omega) h
  have b := entry p hi (k+3) (by omega) (by omega)
  have t' : X (k+3) + (2*(k+2)+3+R)+5 ≤ X (k+2) := high p (k+2) (by omega) b
  have f : D (k+2) * X (k+3) = X (k+2)+(2*(k+2)+3+R) := div p (k+2) (by omega) h
  have := hi (k+3) (by omega)
  have := two p (k+2) (by omega) h
  refine Or.inr (Or.inr ⟨d, ?_, b⟩)
  by_cases h' : 4 ≤ D (k+2)
  · have := Nat.mul_le_mul_right (X (k+3)) h'
    omega
  by_contra ne
  rw [show D (k+2) = 2 by omega] at f
  omega

lemma boost (hi : ∀ j ≥ M, 2*j+3+R < X j) (l : ℕ) (hl : M+X M+1 ≤ l) :
    ∃ k ≥ l, D k = 1 ∧ D (k+1) = 2 ∧ D (k+2) = 1 := by
  by_contra bad
  have aux : ∀ t k, l ≤ k → D k = 1 → X k ≤ 2*k+3+R+t → False := by
    intro t
    induction t with
    | zero =>
      intro k hk _ ht
      have := hi k (by omega)
      omega
    | succ t ih =>
      intro k hk a h
      have eq := block p k (by omega) a
      rcases options p hi k (by omega) a with r | ⟨h4,b⟩ | ⟨h2,h3,b⟩
      · exact bad ⟨k,hk,a,r⟩
      · rw [h4] at eq
        exact ih (k+2) (by omega) b (by omega)
      · have e : D (k+2) * X (k+3) = X (k+2)+(2*(k+2)+3+R) :=
          div p (k+2) (by omega) (by omega)
        rw [h3] at e
        rw [h2] at eq
        exact ih (k+3) (by omega) b (by omega)
  obtain ⟨i, hi', a⟩ := often p l (by omega)
  exact aux (X i) i hi' a (by omega)

lemma larger (k : ℕ) (hk : M ≤ k) (h : X k ≤ 2*k+3+R) :
    ∃ i ≥ k, i%2 = 1 ∧ 8 ≤ D (i+1) := by
  by_contra bad
  have aux : ∀ t i, k ≤ i → X i ≤ 2*i+3+R → ((3*X i+13 - 3*(2*i+3+R)) + (3*(2*i+3+R) - (3*X i+13))) ≤ t → False := by
    intro t
    induction t with
    | zero => intro i _ _ ht; omega
    | succ t ih =>
      intro i hi b ht
      have a := forced p i (by omega) b
      have hd := noThree p i (by omega) a
      have ev := after p i (by omega) a
      have h8 : D (i+1) < 8 := by
        by_contra hh
        exact bad ⟨i,hi,phase p i (by omega) b,by omega⟩
      obtain ⟨ge, s⟩ := small p i (by omega) b
      have d : D (i+1) = 4 := by
        have : D (i+1) ≠ 6 := fun e => hd (by rw [e]; decide)
        omega
      have e := block p i (by omega) a
      rw [d] at e
      exact ih (i+2) (by omega) s (by omega)
  exact aux _ k le_rfl h le_rfl


lemma four (hi : ∀ j ≥ M, 2*j+3+R < X j) (l : ℕ) (hl : M+X M+1 ≤ l) (a : D l = 1) :
    ∀ k ≥ l, D k ≤ 4 := by
  have state : ∀ k ≥ l, D k = 1 ∨ (D k ≤ 4 ∧ D (k+1) = 1) ∨
      (D k = 2 ∧ D (k+1) = 3 ∧ D (k+2) = 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact Or.inl a
    | succ k hk ih =>
      rcases ih with b|⟨_,b⟩|⟨_,b,c⟩
      · rcases options p hi k (by omega) b with ⟨x,y⟩|⟨x,y⟩|⟨x,y,z⟩
        · exact Or.inr (Or.inl ⟨by omega,y⟩)
        · exact Or.inr (Or.inl ⟨by omega,y⟩)
        · exact Or.inr (Or.inr ⟨x,y,z⟩)
      · exact Or.inl b
      · exact Or.inr (Or.inl ⟨by omega,c⟩)
  intro k hk
  have := state k hk
  omega

theorem shape :
  (∃ K ≥ M, K%2 = 1 ∧
    (∀ i ≥ K, i%2 = 1 →
      X i ≤ 2*i+3+R ∧ D i = 1 ∧ 4 ≤ D (i+1) ∧ 2 ∣ D (i+1) ∧ ¬ 3 ∣ D (i+1)) ∧
    (∀ l ≥ K, ∃ i ≥ l, i%2 = 1 ∧ 8 ≤ D (i+1))) ∨
  (∃ K ≥ M, D K = 1 ∧
    (∀ i ≥ K, 2*i+3+R < X i ∧ D i ≤ 4 ∧ (D i = 1 → ((D (i+1) = 2 ∧ D (i+2) = 1) ∨
  (D (i+1) = 4 ∧ D (i+2) = 1) ∨
  (D (i+1) = 2 ∧ D (i+2) = 3 ∧ D (i+3) = 1)))) ∧
    (∀ l ≥ K, ∃ i ≥ l, D i = 1 ∧ D (i+1) = 2 ∧ D (i+2) = 1)) := by
  by_cases h : ∃ k ≥ M, X k ≤ 2*k+3+R
  · obtain ⟨k,hk,b⟩ := h
    have ph := phase p k hk b
    have ray := progress (P := fun i => X i ≤ 2*i+3+R) (k := k)
      b (fun i hi low => (small p i (by omega) low).2)
    refine Or.inl ⟨k,hk,ph,?_,?_⟩
    · intro i hi he
      have low := ray i hi (by omega)
      have a := forced p i (by omega) low
      exact ⟨low,a,(small p i (by omega) low).1,after p i (by omega) a,noThree p i (by omega) a⟩
    · intro l hl
      obtain ⟨i,hi,he⟩ : ∃ i ≥ l, i%2 = 1 := ⟨2*l+1, by omega, by omega⟩
      obtain ⟨j,hj,r⟩ := larger p i (by omega) (ray i (by omega) (by omega))
      exact ⟨j, by omega, r⟩
  · have hi : ∀ j ≥ M, 2*j+3+R < X j :=
      fun j hj => Nat.lt_of_not_le (fun le => h ⟨j,hj,le⟩)
    obtain ⟨k,hk,a⟩ := often p (M+X M+1) (by omega)
    refine Or.inr ⟨k,by omega,a,?_,?_⟩
    · intro i he
      exact ⟨hi i (by omega), four p hi k hk a i he, options p hi i (by omega)⟩
    · intro l hl
      exact boost p hi l (by omega)

end Walk

lemma add {R u n : ℕ} (h : (sequence R u n).gcd (n+2) = 1) :
    sequence R u (n+1) = sequence R u n + (n+2) + R := by
  rw [OMA.S_oeis_a262922.sequence.eq_2, if_pos h]

theorem classify {R u N M : ℕ} (hr : 4 ≤ R) (hp : ¬ 2 ∣ R) (hn : N ≤ M)
    (ht : ∀ n ≥ N, (sequence R u n).gcd (n+2) ≠ 1 ∨
      sequence R u (n+4) ≤ sequence R u (n+1))
    (ho : ∀ k ≥ M, (sequence R u (2*k+1)).gcd (2*k+3) = 1) :
    let X := fun k => sequence R u (2*k+1)
    let D := fun k => (sequence R u (2*k+2)).gcd (2*k+4)
    (∃ K ≥ M, K%2 = 1 ∧
        (∀ i ≥ K, i%2 = 1 →
          X i ≤ 2*i+3+R ∧ D i = 1 ∧ 4 ≤ D (i+1) ∧ 2 ∣ D (i+1) ∧ ¬ 3 ∣ D (i+1)) ∧
        (∀ l ≥ K, ∃ i ≥ l, i%2 = 1 ∧ 8 ≤ D (i+1))) ∨
      (∃ K ≥ M, D K = 1 ∧
        (∀ i ≥ K, 2*i+3+R < X i ∧ D i ≤ 4 ∧ (D i = 1 → ((D (i+1) = 2 ∧ D (i+2) = 1) ∨
      (D (i+1) = 4 ∧ D (i+2) = 1) ∨
      (D (i+1) = 2 ∧ D (i+2) = 3 ∧ D (i+3) = 1)))) ∧
        (∀ l ≥ K, ∃ i ≥ l, D i = 1 ∧ D (i+1) = 2 ∧ D (i+2) = 1)) := by
  let X := fun k => sequence R u (2*k+1)
  let D := fun k => (sequence R u (2*k+2)).gcd (2*k+4)
  have odd (k : ℕ) (hk : M ≤ k) :
      sequence R u (2*k+2) = sequence R u (2*k+1) + (2*k+3) + R :=
    add (n := 2*k+1) (ho k hk)
  apply Walk.shape (X := X) (D := D) (R := R) (M := M)
  refine ⟨hp,hr,ho,?_,?_,?_,?_,?_⟩
  · intro k hk
    unfold X D
    rw [odd k hk, Nat.add_assoc]
  · intro k hk ha
    have eq : sequence R u (2*k+3) = sequence R u (2*k+2) + (2*k+4) + R :=
      add (n := 2*k+2) ha
    have := odd k hk
    dsimp [X]
    rw [show 2*(k+1)+1 = 2*k+3 by omega]
    omega
  · intro k hk ha
    dsimp [X, D]
    rw [show 2*(k+1)+1 = 2*k+2+1 by omega, OMA.S_oeis_a262922.sequence.eq_2 R u (2*k+2),
      if_neg ha, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), odd k hk]
    omega
  · intro k hk ha
    have low : sequence R u (2*k+5) ≤ sequence R u (2*k+2) :=
      (ht (2*k+1) (by omega)).resolve_left (fun h => h (ho k hk))
    have e : sequence R u (2*(k+1)+3) = sequence R u (2*(k+1)+2) + (2*(k+1)+4) + R :=
      add (n := 2*(k+1)+2) ha
    rw [show 2*(k+1)+3 = 2*k+5 by omega, odd (k+1) (by omega)] at e
    rw [odd k hk] at low
    dsimp [X]
    omega
  · intro k hk _
    have low : sequence R u (2*k+5) ≤ sequence R u (2*k+2) :=
      (ht (2*k+1) (by omega)).resolve_left (fun h => h (ho k hk))
    rw [odd k hk] at low
    dsimp [X]
    rw [show 2*(k+2)+1 = 2*k+5 by omega]
    omega

end OddTail

theorem main : H1 → H2 → H3 → OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H3_R1.H2 := by
  intro pureCase lowCase highCase R u N M hr hu hn ht ho hf
  by_cases hp : 2 ∣ R
  · obtain ⟨L,hl,he⟩ := EvenTail.eventual hr hp hn ht ho
    exact pureCase R u L hr hp hu (fun k hk => ho k (by omega)) he
      (fun i hi => hf i (by omega))
  · rcases OddTail.classify hr hp hn ht ho with low | high
    · exact lowCase R u N M hr hp hu hn ht ho hf low
    · exact highCase R u N M hr hp hu hn ht ho hf high

end OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H3_R1_H2_R2
