import OMAStatements.S_oeis_a344058

/-!
# A counterexample to A344058

Agent: Codex
Model: gpt-6.3-astra

At n = 2342414207532963 there are 52 possible exponents in each position.
The completed squares in LTS reduction #128152 turn the problem into two
families of binary quadratic forms. Of the 104 cases, 103 are excluded by
coprime factors with Jacobi symbol -1. The last case is a prime represented
by the second form, but the absolute value of its first coordinate is too
small for the original parts to be positive.

The search used the inert-prime test in the LTS notes of 2026-11-30.
Only the certificates below are needed to check the result.
-/

namespace SqPartition

/-- Extract a prime with negative Jacobi symbol, even if the obstructing
divisor in the certificate was not factored. -/
theorem badPrime (a : ℤ) (m : ℕ) (hj : jacobiSym a m = -1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ jacobiSym a p = -1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm : m ≠ 0 := by
      intro h
      subst m
      simp at hj
    have hn : m ≠ 1 := by
      intro h
      subst m
      simp at hj
    obtain ⟨p, hp, hp'⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨s, rfl⟩ := hp'
    have hs : s ≠ 0 := right_ne_zero_of_mul hm
    rw [jacobiSym.mul_right' _ hp.ne_zero hs] at hj
    rcases jacobiSym.trichotomy a p with h0|h1|h2
    · simp [h0] at hj
    · rw [h1, one_mul] at hj
      obtain ⟨q, hq, hqs, hq'⟩ :=
        ih s (by nlinarith [hp.one_lt, Nat.pos_of_ne_zero hs]) hj
      exact ⟨q, hq, dvd_mul_of_dvd_right hqs _, hq'⟩
    · exact ⟨p, hp, dvd_mul_right p s, h2⟩

/-- A coprime part of a binary norm cannot have negative symbol.
The descent removes a square from that part at each step. -/
theorem block (a : ℤ) (m c : ℕ) (hj : jacobiSym a m = -1)
    (hc : Nat.Coprime m c) (x y : ℤ) (h : x^2 - a*y^2 = (m:ℤ) * c) : False := by
  induction m using Nat.strong_induction_on generalizing x y with
  | h m ih =>
    have hm : m ≠ 0 := by
      intro h
      subst m
      simp at hj
    obtain ⟨p,hp,hpm,hjp⟩ := badPrime a m hj
    let _ : Fact p.Prime := ⟨hp⟩
    have hd : (p:ℤ) ∣ x^2 - a*y^2 := by
      rw [h]
      exact dvd_mul_of_dvd_left (by exact_mod_cast hpm) _
    obtain ⟨⟨u, rfl⟩, ⟨v,rfl⟩⟩ := jacobiSym.prime_dvd_of_eq_neg_one hjp hd
    have he : (p:ℤ)^2 * (u^2 - a*v^2) = (m:ℤ)*c := by rw [← h]; ring
    have hdiv : p^2 ∣ m*c := by
      have he' : (p:ℤ)^2 ∣ (m:ℤ)*c := ⟨_, he.symm⟩
      exact_mod_cast he'
    have hpc : Nat.Coprime (p^2) c := (hc.of_dvd_left hpm).pow_left 2
    obtain ⟨s, hms⟩ := hpc.dvd_of_dvd_mul_right hdiv
    have hs : s ≠ 0 := right_ne_zero_of_mul (hms ▸ hm)
    have hj2 : jacobiSym a s = -1 := by
      rw [hms, jacobiSym.mul_right' _ (pow_ne_zero _ hp.ne_zero) hs,
        jacobiSym.pow_right, hjp] at hj
      norm_num at hj
      exact hj
    apply ih s _ hj2 (hc.of_dvd_left ⟨p^2,hms.trans (mul_comm _ _)⟩) u v
    · exact mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)) (by
        rw [he, hms]; push_cast; ring)
    · rw [hms]
      have : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
      nlinarith [Nat.pos_of_ne_zero hs]

/-- The checker only needs a divisor with a specified residue and a coprime cofactor. -/
def Witness (d m c : ℕ) : Prop :=
  m.Coprime c ∧ ((d = 2 ∧ (m % 8 = 5 ∨ m % 8 = 7)) ∨
    (d = 3 ∧ (m % 12 = 5 ∨ m % 12 = 11)))

instance (d m c : ℕ) : Decidable (Witness d m c) := by unfold Witness; infer_instance

theorem witness_block {d m c : ℕ} (h : Witness d m c) {x y : ℤ}
    (e : x^2 + (d:ℤ)*y^2 = (m:ℤ)*c) : False := by
  obtain ⟨hc,hr⟩ := h
  refine block (-(d:ℤ)) m c ?_ hc x y (by rw [neg_mul, sub_neg_eq_add]; exact e)
  have hm : Odd m := by rw [Nat.odd_iff]; omega
  rw [jacobiSym.mod_right _ hm]
  rcases hr with (⟨rfl,h5|h7⟩|⟨rfl,h5|h11⟩) <;>
    norm_num [*]

/-- One short certificate for a value excluded by a coprime factor. -/
def Check (d : ℕ) (v : ℤ) (m : ℕ) : Prop :=
  Witness d m (v.toNat / m) ∧ v = (m:ℤ) * (↑(v.toNat / m) : ℤ)

instance (d : ℕ) (v : ℤ) (m : ℕ) : Decidable (Check d v m) := by
  unfold Check
  infer_instance

lemma reject {d m : ℕ} {v a b : ℤ} (h : Check d v m)
    (e : a^2 + (d:ℤ)*b^2 = v) : False :=
  witness_block h.1 (e.trans h.2)

def X (n k : ℕ) : ℤ := (n:ℤ)^2 + 2 * 2^k * ((n:ℤ)-2^k)
def Y (n k : ℕ) : ℤ := 9 * (n:ℤ)^2 - 8 * (2^k)^2

/-- Enter the first list at k = 0. Each entry divides X exactly once. -/
def xFactors : List ℕ := [
  20711941, 1228841644743709, 23, 1213, 1021, 13,
  13, 71, 88895288700527, 262392208673701, 541, 9709093,
  13650359, 229, 199357, 11144869429, 743, 13,
  13, 3407, 37, 47, 184631, 311,
  23, 6037, 157, 2379397, 239, 13,
  13, 37, 181, 373, 1223, 23,
  61, 39503, 431, 3301, 6951277, 13,
  71, 538808471, 47, 25455697837, 23, 551612183,
  49727, 1231511, 263, 45394266402767]

/-- The entry at k = 51 is handled by a prime certificate instead. -/
def yFactors : List ℕ := [
  17, 23, 137, 1583, 17, 14447,
  257, 401, 17, 167, 41, 113,
  17, 87623, 257, 89, 17, 22367,
  8999, 599, 17, 47, 257, 23,
  17, 113, 89, 71, 17, 239,
  41, 589823270951, 17, 479, 23, 496007850108767,
  17, 89, 257, 113, 17, 1847,
  247193, 17767961, 17, 23, 257, 96797471,
  17, 521, 41]

abbrev N : ℕ := 2342414207532963

theorem xChecks : ∀ k : Fin 52, Check 2 (X N k.val) (xFactors[k.val]?.getD 0) := by
  decide +kernel

theorem yChecks : ∀ k : Fin 51, Check 3 (Y N k.val) (yFactors[k.val]?.getD 0) := by
  decide +kernel

/-- A determinant divisible by the common norm vanishes by the strict size bound. -/
lemma parallel {a b u v P : ℤ} (hp : 0 < P) (ha : a^2+3*b^2=P)
    (hu : u^2+3*v^2=P) (hd : P ∣ a*v-b*u) : u^2 = a^2 := by
  have hs : (a*u+3*b*v)^2 + 3*(a*v-b*u)^2 = P^2 := by
    calc
      _ = (a^2+3*b^2)*(u^2+3*v^2) := by ring
      _ = P^2 := by rw [ha, hu, sq]
  have hz : a*v-b*u = 0 := by
    obtain ⟨t, ht⟩ := hd
    by_cases ht0 : t = 0
    · simp [ht, ht0]
    have h1 : 1 ≤ t^2 := by
      have := sq_pos_of_ne_zero ht0
      omega
    rw [ht, mul_pow] at hs
    nlinarith [sq_nonneg (a*u+3*b*v), mul_le_mul_of_nonneg_left h1 (sq_nonneg P)]
  apply mul_left_cancel₀ hp.ne'
  have he : P*u^2 - P*a^2 = -3*(a*v-b*u)*(a*v+b*u) := by
    linear_combination a^2 * hu - u^2 * ha
  rw [hz] at he
  nlinarith

/-- A prime has only one possible first coordinate up to sign. -/
theorem firstCoord {p : ℕ} (hp : p.Prime) {a b u v : ℤ}
    (ha : a^2+3*b^2=p) (hu : u^2+3*v^2=p) : u = a ∨ u = -a := by
  have hd : (p:ℤ) ∣ (a*v-b*u)*(a*v-(-b)*u) := by
    refine ⟨v^2-b^2, ?_⟩
    calc
      _ = (a^2+3*b^2)*v^2 - b^2*(u^2+3*v^2) := by ring
      _ = _ := by rw [ha, hu]; ring
  have hpos : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have he : u^2 = a^2 := by
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
    · exact parallel hpos ha hu h
    · exact parallel hpos (b := -b) (by simpa using ha) hu h
  exact sq_eq_sq_iff_eq_or_eq_neg.mp he

end SqPartition

/- Lucas certificates for the prime Y N 51 and the prime factors used
recursively in its primality proof. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/proofs/oeis-a000225.R1.H1.R1.H1.lean#L3-L79 (via LTS Wiki)
namespace MersenneCert

private def powLoop (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, k, a, acc =>
      powLoop n fuel (k / 2) (a ^ 2 % n)
        (if k % 2 = 0 then acc else acc * a % n)

private theorem powLoop_sound {n fuel k a acc : ℕ} (hk : k < 2 ^ fuel) :
    powLoop n fuel k a acc ≡ acc * a ^ k [MOD n] := by
  induction fuel generalizing k a acc with
  | zero =>
    have : k = 0 := by simp at hk; omega
    subst k
    simp [powLoop, Nat.ModEq.refl]
  | succ fuel ih =>
    have hhalf : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
    have hs := (Nat.mod_modEq (a ^ 2) n).pow (k / 2)
    rw [← pow_mul] at hs
    simp only [powLoop]
    split_ifs with hbit
    · have he : 2 * (k / 2) = k := by omega
      rw [he] at hs
      exact (ih hhalf).trans ((Nat.ModEq.refl acc).mul hs)
    · have he : 1 + 2 * (k / 2) = k := by omega
      have hh := (Nat.mod_modEq (acc * a) n).mul hs
      have heq : (acc * a) * a ^ (2 * (k / 2)) = acc * a ^ k := by
        calc
          _ = acc * (a ^ 1 * a ^ (2 * (k / 2))) := by rw [pow_one, mul_assoc]
          _ = acc * a ^ k := by rw [← pow_add, he]
      exact (ih hhalf).trans (heq ▸ hh)

/-- Modular exponentiation by repeated squaring. -/
def powMod (n a k : ℕ) : ℕ :=
  powLoop n (k.log2 + 1) k (a % n) (1 % n) % n

theorem powMod_eq (n a k : ℕ) : powMod n a k = a ^ k % n := by
  have h := powLoop_sound (n := n) (k := k) (a := a % n) (acc := 1 % n)
    (Nat.lt_log2_self (n := k))
  have h' := (Nat.mod_modEq 1 n).mul ((Nat.mod_modEq a n).pow k)
  simpa [powMod, Nat.ModEq] using h.trans h'

/-- A list of prime factors, with one entry for each occurrence. -/
def FactorsPrime : List ℕ → Prop
  | [] => True
  | q :: qs => q.Prime ∧ FactorsPrime qs

private theorem mem_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) {fs : List ℕ}
    (hprime : FactorsPrime fs) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons r rest ih =>
    rcases hprime with ⟨hr, hrest⟩
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with hd | hd
    · exact List.mem_cons.mpr (Or.inl ((Nat.dvd_prime_two_le hr hq.two_le).mp hd))
    · exact List.mem_cons_of_mem _ (ih hrest hd)

private theorem zmod_pow_eq_one_iff {n : ℕ} (hn : 1 < n) (a k : ℕ) :
    (a : ZMod n) ^ k = 1 ↔ powMod n a k = 1 := by
  rw [powMod_eq, ← Nat.cast_pow, ← Nat.cast_one,
    ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hn]

/-- Lucas primality using a complete prime factorization of the predecessor. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/proofs/oeis-a000225.R1.H1.R1.H1.lean#L67-L77 (via LTS Wiki)
theorem prime_of_lucas {n : ℕ} (a : ℕ) (fs : List ℕ) (hprime : FactorsPrime fs)
    (hn : 1 < n := by decide +kernel) (hprod : fs.prod = n - 1 := by decide +kernel)
    (hpow : powMod n a (n - 1) = 1 := by decide +kernel)
    (htest : fs.all (fun q => powMod n a ((n - 1) / q) != 1) = true := by decide +kernel) :
    Nat.Prime n := by
  apply lucas_primality n (a : ZMod n) ((zmod_pow_eq_one_iff hn a _).mpr hpow)
  intro q hq hd heq
  have hdprod : q ∣ fs.prod := by simpa [hprod] using hd
  have hmem := mem_of_prime_dvd_prod hq hprime hdprod
  have hb := List.all_eq_true.mp htest q hmem
  simp [(zmod_pow_eq_one_iff hn a _).mp heq] at hb

end MersenneCert

namespace SqPartition

theorem cert2 : Nat.Prime 2 := by
  norm_num

theorem cert3 : Nat.Prime 3 := by
  norm_num

theorem cert31 : Nat.Prime 31 := by
  norm_num

theorem cert113 : Nat.Prime 113 := by
  norm_num

theorem cert7 : Nat.Prime 7 := by
  norm_num

theorem cert421 : Nat.Prime 421 := by
  norm_num

theorem cert11789 : Nat.Prime 11789 := by
  exact MersenneCert.prime_of_lucas 2 [2, 2, 7, 421]
    ⟨cert2, cert2, cert7, cert421, True.intro⟩

theorem cert5 : Nat.Prime 5 := by
  norm_num

theorem cert1601 : Nat.Prime 1601 := by
  exact MersenneCert.prime_of_lucas 3 [2, 2, 2, 2, 2, 2, 5, 5]
    ⟨cert2, cert2, cert2, cert2, cert2, cert2, cert5, cert5, True.intro⟩

theorem cert3203 : Nat.Prime 3203 := by
  exact MersenneCert.prime_of_lucas 2 [2, 1601]
    ⟨cert2, cert1601, True.intro⟩

theorem cert181 : Nat.Prime 181 := by
  norm_num

theorem cert7603 : Nat.Prime 7603 := by
  exact MersenneCert.prime_of_lucas 2 [2, 3, 7, 181]
    ⟨cert2, cert3, cert7, cert181, True.intro⟩

theorem cert48704819 : Nat.Prime 48704819 := by
  exact MersenneCert.prime_of_lucas 2 [2, 3203, 7603]
    ⟨cert2, cert3203, cert7603, True.intro⟩

theorem cert389638553 : Nat.Prime 389638553 := by
  exact MersenneCert.prime_of_lucas 3 [2, 2, 2, 48704819]
    ⟨cert2, cert2, cert2, cert48704819, True.intro⟩

theorem cert101 : Nat.Prime 101 := by
  norm_num

theorem cert443 : Nat.Prime 443 := by
  norm_num

theorem cert268459 : Nat.Prime 268459 := by
  exact MersenneCert.prime_of_lucas 2 [2, 3, 101, 443]
    ⟨cert2, cert3, cert101, cert443, True.intro⟩

theorem cert1073837 : Nat.Prime 1073837 := by
  exact MersenneCert.prime_of_lucas 2 [2, 2, 268459]
    ⟨cert2, cert2, cert268459, True.intro⟩

theorem cert13 : Nat.Prime 13 := by
  norm_num

theorem cert631 : Nat.Prime 631 := by
  norm_num

theorem cert1771849 : Nat.Prime 1771849 := by
  exact MersenneCert.prime_of_lucas 22 [2, 2, 2, 3, 3, 3, 13, 631]
    ⟨cert2, cert2, cert2, cert3, cert3, cert3, cert13, cert631, True.intro⟩

theorem cert3805354029227 : Nat.Prime 3805354029227 := by
  exact MersenneCert.prime_of_lucas 2 [2, 1073837, 1771849]
    ⟨cert2, cert1073837, cert1771849, True.intro⟩

theorem cert8817319669567170649758081462289 : Nat.Prime 8817319669567170649758081462289 := by
  exact MersenneCert.prime_of_lucas 7 [2, 2, 2, 2, 3, 3, 31, 113, 11789, 389638553, 3805354029227]
    ⟨cert2, cert2, cert2, cert2, cert3, cert3, cert31, cert113, cert11789, cert389638553, cert3805354029227, True.intro⟩

/-- The first coordinate equals 6x - 3n + 4t when y = t. -/
theorem noY (k : ℕ) (hk : k < 52) (u v : ℤ)
    (hu : u^2+3*v^2=Y N k) (hl : 4*(2:ℤ)^k-3*N < u) : False := by
  by_cases h : k < 51
  · exact reject (yChecks ⟨k,h⟩) hu
  have : k = 51 := by omega
  subst k
  have he : Y N 51 = (↑(8817319669567170649758081462289 : ℕ) : ℤ) := by decide +kernel
  have hh := firstCoord cert8817319669567170649758081462289
    (a := 1749954710994191) (b := 1385036483158044) (by decide +kernel) (hu.trans he)
  have hlt : 1749954710994191 < 4*(2:ℤ)^51-3*N := by decide +kernel
  omega

/-- Convert a partition into one of the two norm identities. -/
theorem noPartition (n : ℕ) (hi : n ≤ 2^52+1)
    (hx : ∀ k < 52, ∀ u v : ℤ, u^2+2*v^2=X n k → False)
    (hy : ∀ k < 52, ∀ u v : ℤ, u^2+3*v^2=Y n k → 4*(2:ℤ)^k-3*n < u → False) :
    ¬ ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = x + y + z ∧
        IsSquare (x * y + 2 * y * z + 3 * z * x) ∧ ((∃ k : ℕ, x = 2 ^ k) ∨ ∃ k : ℕ, y = 2 ^ k) := by
  rintro ⟨x,y,z,px,py,pz,h,⟨w,hw⟩,hor⟩
  have he : (n:ℤ) = x + (y:ℤ) + z := by exact_mod_cast h
  have hq : (x:ℤ) * y + 2 * (y:ℤ) * z + 3 * (z:ℤ) * x = w * (w:ℤ) := by exact_mod_cast hw
  rcases hor with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · have hk : k < 52 := by
      by_contra! hle
      have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hle
      omega
    push_cast at he hq
    apply hx k hk ((n:ℤ)-2*z) w
    unfold X
    rw [he]
    linear_combination -2 * hq
  · have hk : k < 52 := by
      by_contra! hle
      have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hle
      omega
    push_cast at he hq
    apply hy k hk (6*(x:ℤ)-3*n+4*2^k) (2*(w:ℤ))
    · unfold Y
      rw [he]
      linear_combination -12 * hq
    · omega

end SqPartition

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a344058.main) := by
  intro h
  refine SqPartition.noPartition SqPartition.N (by decide +kernel) ?_
    SqPartition.noY (h SqPartition.N (by decide))
  intro k hk u v he
  exact SqPartition.reject (SqPartition.xChecks ⟨k,hk⟩) he
