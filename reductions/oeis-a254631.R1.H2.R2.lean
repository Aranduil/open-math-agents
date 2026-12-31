import OMAReductions.R_oeis_a254631_R1

-- Reduction oeis-a254631.R1.H2.R2 of step oeis-a254631.R1.H2
-- Credit: @NoahWLono

/-!
# Two representations in OEIS A254631

For z positive, completing the squares changes the equation into
  N = 24n + 19 = 3s² + 8a² + 8b²,   (s,a,b) = (2x+1,3y+1,3z−1).
Put X=2(a+b), Y=2(a−b). This gives N=3s²+X²+Y². The last two
coordinates are even and congruent modulo four, and exactly one is
divisible by three. We want the larger in absolute value to be the
divisible one. Then the residues of a and b recover the required order.

* Theorem ternary gives a starting point for every N prime to three.
  The proof uses Dirichlet's theorem, a reduction of integral ternary
  forms of determinant nine, and the sum of two squares theorem.
* Theorem large_multiplier proves the original multiplicity bound
  whenever the square of some m ≥ 13 divides 24n+19, for any cofactor.
  We rotate a single starting point in three ways. Congruences at a
  prime divisor of m distinguish the outputs even after sign changes.
  For exceptional primes and products of small primes we use direct
  rotations. Theorem five_or_seven covers further square multiples.
* Theorem six_progressions proves the multiplicity bound in six
  classes modulo 35. For these, −3N is a nonzero square at both 5 and
  7. A pair of reflections forces infinite divisibility if there is no
  favorable point. Further rotations exclude a unique favorable point
  on every large squarefree level of this type.
* Theorem split_region_17 gives a first favorable point when
  −3N is a nonzero square at both 5 and 17. A finite rank
  calculation leaves five cases. In each, two forced transitions
  give a pair of forms divisible by every power of five.
  Theorem split_primes_17 proves the multiplicity bound in
  these sixteen classes modulo 85. The two families cover
  166 of 595 residue classes. For each of the two prime
  pairs, the proof for a second point checks trees of rotations
  and lifted congruences using only kernel reduction.
* Theorem eleven_factor covers multiplier 11 when the cofactor
  splits at 5 or 7 or is divisible by 5. Leaving a narrow cone
  is sufficient. If every point stays inside, repeated division
  by seven gives a contradiction.
* Theorem split_multiplier covers every square multiplier above
  one when the cofactor splits at either 5 or 7. In particular
  one_split applies on nonsquarefree levels with just one of the
  two splitting conditions.
* Theorem two_seed_multiplier covers every nontrivial square
  multiplier as soon as the cofactor has two distinct normalized
  representations, without any inequality between X and Y.
  Theorem two_initial_points constructs these points when a
  squarefree cofactor c admits a prime p ≥ 5 with −3c a nonzero
  square modulo p and either p² < 3c or some prime divisor of c
  above 2p. Indeed, principal_obstruction forces p² = a² + 3cb²
  with b nonzero if the starting point is unique and 2p < c.
  The proof uses prescribed_norm, two integral normals with
  controlled lengths, and a separate reflection when X²+Y²
  vanishes modulo p.
  Theorem three_prime_divisors covers every cofactor divisible
  by three distinct primes, using two of them to get normals.
  Theorem composite_factor covers all composite cofactors
  for the multiplier seven, and those prime to five for five.
  Theorem binary_product covers every nontrivial multiplier
  when the cofactor is a product of two primes both one mod three.
  Theorem split_cofactor removes the squarefreeness assumption.
  For primes through 26832 it removes the size test as well, for
  n > 35. Theorem one_prime applies the test directly to N.
  For comparison, Berkovich and Patane, arXiv:1404.2693,
  Theorem 5.2, imply the existence of two starting points for
  every cofactor above 115 congruent to 19 modulo 24. That
  classification is neither assumed nor used here.
* Theorem line_thirty uses a square root of minus thirty modulo
  N to construct a favorable point on x=3y. For prime N the
  root exists in the classes 43 and 67 modulo 120. For squarefree
  N with such a root, composite_thirty proves the multiplicity
  bound unless N is a prime or five times a prime. The argument
  reduces a positive binary form of determinant thirty while
  retaining both columns of the change of basis.
  Theorem count_roots_thirty bounds the number of triples
  from below by the number of pairs of opposite roots.
  For example progression_thirty covers n=25025k+7179 whenever
  840k+241 is prime. Such levels are divisible by 5, 11 and 13
  and are nonsquares modulo 7.
* Theorem first_million proves the multiplicity bound through
  n = 1000000 by a calculation with bit masks checked in the kernel.
  A binary tree of shorter windows extends the check to ten
  million in first_ten_million. At nine small indices we use
  z=0. Theorem bounded_cofactor extends this to every n with
  squarefree part of 24n+19 at most 240000019.

It remains to work with squarefree N above 240000019. H1 asks for a strict
decrease of the gap |Y|−|X| from a circle where even the largest
possible |X| is too small. H2 asks for a new circle when just one
point on a circle belongs to the required region. In both cases
the new point has a different first coordinate. Theorem
circle_prime_bound uses an integral reflection at every prime
divisor of X²+Y² that is one modulo four. Explicit turns give the
further restrictions involving 5, 125, 169 and 625. Theorem
circle_product_bound uses any list of primes whose product
divides the two-square sum, including repetitions. Their angles
sum to less than a right angle. Theorems circle_not_65 and
circle_three_turns exclude all multiples of 65, 725 and 5365
from the two-square sum in H1. Theorem circle_unique_bound shows that
a sufficiently small rotation at a prime in H2 must send the
point to its own reflection. When the denominator divides
both coordinates, common_turns and separation give stricter
conditions. In particular, two distinct primes that are one
modulo four cannot both divide both coordinates in H2.
Theorem diagonal_sections uses the two diagonal coordinates
y-x and y+x. When the minimum gap is positive, every solution
on either binary section with the same residue modulo three
is bounded below by the gap. This forces an orientation at each
prime that splits minus six and divides 6s²+(y-x)². In particular
no such prime divides both s and the gap. With a unique favorable
point, changing a diagonal coordinate while preserving its sign
and residue cannot change its value. Diagonal reflections at 11
and 31 then give extra inequalities for H2.
Both hypotheses use axial_cuts, four inequalities from reflections
fixing X or Y. On an unfavorable extremal point, gap_coprime also
proves that Y−X and X²+3s² have no common prime divisor.
Theorem main uses these hypotheses only on the squarefree part,
then scales a pair of points injectively.

Source of the question is OEIS A254631, Zhi-Wei Sun, 2015.
-/

namespace OMA.R_oeis_a254631_R1_H2_R2

open OMA.S_oeis_a254631

/-- On a circle with first coordinate s, consider only its largest
possible x divisible by three. If this is still unfavorable, decrease
the gap on a different circle. The last test on the prime divisors
of the two-square sum comes from circle_prime_bound. The small
prime powers are covered by circle_exclusions. The product bound tests a
list of primes with multiplicities. Its real part must be positive
and its angle at most twice the angle from the vertical axis.
The line x=3y has already been treated by line_thirty. At fixed
x or y the extremal conditions give axial_cuts and gap_coprime.
The two diagonal sections give the final three restrictions. -/
def H1 : Prop :=
  ∀ N : ℕ, 240000019 < N → N%24=19 → Squarefree N →
    ¬ ((N%5=2 ∨ N%5=3) ∧ (N%7=1 ∨ N%7=2 ∨ N%7=4)) →
    ¬ ((N%5=2 ∨ N%5=3) ∧
      (N%17=3 ∨ N%17=5 ∨ N%17=6 ∨ N%17=7 ∨ N%17=10 ∨ N%17=11 ∨ N%17=12 ∨ N%17=14)) →
    (¬ ∃ r : ℤ, (N:ℤ) ∣ r^2+30) →
    (N.Prime → N%5≠2 ∧ N%5≠3) →
    ∀ s x y : ℤ, 0 < s → 0 ≤ x → x < y → x%3=0 → y%3≠0 →
      3*s^2+x^2+y^2=(N:ℤ) → ¬ 5 ∣ 4*x+3*y →
      (∀ u v : ℤ, u%3=0 → u^2+v^2=x^2+y^2 → u ≤ x) →
      (¬125∣x^2+y^2) → (¬169∣x^2+y^2) → (¬65∣x^2+y^2) →
      (let F := fun l : List (ℕ × ℤ × ℤ) =>
         l.foldr (fun t (r : ℤ × ℤ × ℤ) =>
           (r.1*t.1,r.2.1*t.2.1-r.2.2*t.2.2,r.2.1*t.2.2+r.2.2*t.2.1)) (1,1,0)
       ∀ l, (∀ t ∈ l, t.1.Prime ∧ (t.1:ℤ)%3≠0 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
         t.2.2%3=0 ∧ t.2.1^2+t.2.2^2=(t.1:ℤ)^2) → (F l).1∣x^2+y^2 →
         0<(F l).2.1 ∧ (F l).2.2*y≤((F l).1+(F l).2.1)*x) →
      (∀ p : ℕ, p.Prime → p%4=1 → (p:ℤ)∣x^2+y^2 → x^2+y^2≤2*p*x^2) →
      (∀ t u : ℤ, 3*t^2+u^2=3*s^2+x^2 → |u| ≤ x) →
      (∀ t v : ℤ, 3*t^2+v^2=3*s^2+y^2 → |t| ≤ s) →
      (∀ a b : ℤ, 0 < a → 0 < b →
        (a^2+3*b^2∣2*(a*x+3*b*s) → a*s ≤ b*x) ∧
        (a^2+3*b^2∣2*(a*x-3*b*s) → 3*b*s ≤ a*x) ∧
        (a^2+3*b^2∣2*(a*y+3*b*s) → b*y ≤ a*s) ∧
        (a^2+3*b^2∣2*(a*y-3*b*s) → a*y≤3*b*s)) →
      (∀ p : ℕ, p.Prime → (p:ℤ)∣y-x → ¬(p:ℤ)∣x^2+3*s^2) →
      (∀ r t u : ℤ, (r=y-x ∨ r=y+x) → u%3=y%3 →
        6*t^2+u^2=6*s^2+r^2 → y-x ≤ u) →
      (∀ a b : ℤ, 0 < a → 0 < b →
        (¬a^2+6*b^2∣2*(a*s+b*(y-x))) ∧
        (a^2+6*b^2∣2*(a*s-b*(y-x)) → b*(y-x) ≤ a*s)) →
      (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ r : ℤ, (p:ℤ)∣r^2+6 → (p:ℤ)∣6*s^2+(y-x)^2 →
        (¬(p:ℤ)∣s) ∧ (¬(p:ℤ)∣y-x) ∧ ∃ a b : ℤ, 0 < a ∧ 0 < b ∧
          (a^2+6*b^2=(p:ℤ) ∨ a^2+6*b^2=2*p) ∧ (p:ℤ)∣a*s-b*(y-x) ∧ b*(y-x) ≤ a*s) →
      ∃ t u v : ℤ, 0 < t ∧ t≠s ∧ 0 ≤ u ∧ 0 < v ∧ u%3=0 ∧ v%3≠0 ∧
        3*t^2+u^2+v^2=(N:ℤ) ∧ v-u < y-x

/-- If a circle has exactly one favorable point in the normalized
sector, find another circle with a favorable point. For a sum
divisible by 625, circle_unique_five leaves two slopes. The first
rotation test uses circle_unique_bound for every prime divisor.
Common denominators allow both directions of a turn, giving
common_turns and separation. The two other coordinate planes
satisfy the tests from axial_cuts.
For levels with a root of minus thirty it suffices to treat the
line x=3y and the two prime cases. The diagonal restrictions
come from diagonal_sections and diagonal_limits. -/
def H2 : Prop :=
  ∀ N : ℕ, 240000019 < N → N%24=19 → Squarefree N →
    ¬ ((N%5=2 ∨ N%5=3) ∧ (N%7=1 ∨ N%7=2 ∨ N%7=4)) →
    ¬ ((N%5=2 ∨ N%5=3) ∧
      (N%17=3 ∨ N%17=5 ∨ N%17=6 ∨ N%17=7 ∨ N%17=10 ∨ N%17=11 ∨ N%17=12 ∨ N%17=14)) →
    ∀ s x y : ℤ, 0 < s → 0 < y → y < x → x%3=0 → y%3≠0 →
      3*s^2+x^2+y^2=(N:ℤ) → (¬ 5 ∣ 4*x+3*y ∨ x=3*y) →
      (∀ u v : ℤ, 0 ≤ v → v < u → u%3=0 → u^2+v^2=x^2+y^2 → u=x) →
      (625∣x^2+y^2 → x=3*y ∨ 7*x=24*y) →
      (∀ p : ℕ, p.Prime → (p:ℤ)%3≠0 → (p:ℤ)∣x^2+y^2 → ∀ a b : ℤ,
        0 < a → 0 < b → b%3=0 → a^2+b^2=(p:ℤ)^2 →
          (a-b)*x ≤ (a+b)*y ∨ ((p:ℤ)-a)*x=b*y) →
      (∀ m : ℤ, 0 < m → m%3≠0 → m∣x → m∣y → ∀ a b c d : ℤ,
        0 < a → 0 < b → 0 < c → 0 < d → b%3=0 → d%3=0 →
        a^2+b^2=m^2 → c^2+d^2=m^2 → b*d < a*c → a=c ∧ b=d) →
      (∀ p q a b c d : ℤ, 0 < p → 0 < q → (p*q)%3≠0 → p*q∣x → p*q∣y →
        0 < a → 0 < b → 0 < c → 0 < d → b%3=0 → d%3=0 →
        a^2+b^2=p^2 → c^2+d^2=q^2 → b*c < a*d → q∣p^2*d) →
      ((∃ r : ℤ, (N:ℤ) ∣ r^2+30) → x=3*y ∧ (N.Prime ∨ 5∣N ∧ (N/5).Prime)) →
      (∀ t u : ℤ, 3*t^2+u^2=3*s^2+x^2 → |u| ≤ x) →
      (∀ t v : ℤ, 3*t^2+v^2=3*s^2+y^2 → |t| ≤ s) →
      (∀ a b : ℤ, 0 < a → 0 < b →
        (a^2+3*b^2∣2*(a*x+3*b*s) → a*s ≤ b*x) ∧
        (a^2+3*b^2∣2*(a*x-3*b*s) → 3*b*s ≤ a*x) ∧
        (a^2+3*b^2∣2*(a*y+3*b*s) → b*y ≤ a*s) ∧
        (a^2+3*b^2∣2*(a*y-3*b*s) → a*y≤3*b*s)) →
      (∀ r t u : ℤ, (r=y-x ∨ r=y+x) → u%3=y%3 →
        6*t^2+u^2=6*s^2+r^2 → (0 < u ↔ 0 < r) → u=r) →
      (∀ r : ℤ, (r=y-x ∨ r=y+x) →
        (11∣6*s^2+r^2 → 5*|r|≤24*s) ∧ (31∣6*s^2+r^2 → 19*|r|≤60*s)) →
      ∃ t u v : ℤ, 0 < t ∧ 0 ≤ v ∧ v < u ∧ u%3=0 ∧
        3*t^2+u^2+v^2=(N:ℤ) ∧ t≠s

/-! ## Scaling and residues -/

/-- Scaling by a number prime to six preserves the congruences after a possible swap.
The map on triples is injective, which matters for the second representation. -/
theorem scale_points (M p : ℕ) (hp : 0 < p) (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0) :
    let R (N : ℕ) (t : ℕ × ℕ × ℕ) := t.1 % 2 = 1 ∧ t.2.1 % 3 = 1 ∧ t.2.2 % 3 = 2 ∧
      3 * t.1 ^ 2 + 8 * t.2.1 ^ 2 + 8 * t.2.2 ^ 2 = N
    (∃ u v, u ≠ v ∧ R M u ∧ R M v) →
    ∃ u v, u ≠ v ∧ R (p * p * M) u ∧ R (p * p * M) v := by
  intro R h
  let f (t : ℕ × ℕ × ℕ) :=
    if p % 3 = 1 then (p * t.1, p * t.2.1, p * t.2.2)
    else (p * t.1, p * t.2.2, p * t.2.1)
  have inj : ∀ u v, f u = f v → u = v := by
    rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
    by_cases h1 : p % 3 = 1
    · simp only [f, if_pos h1, Prod.mk.injEq] at h
      exact Prod.ext (Nat.mul_left_cancel hp h.1)
        (Prod.ext (Nat.mul_left_cancel hp h.2.1) (Nat.mul_left_cancel hp h.2.2))
    · simp only [f, if_neg h1, Prod.mk.injEq] at h
      exact Prod.ext (Nat.mul_left_cancel hp h.1)
        (Prod.ext (Nat.mul_left_cancel hp h.2.2) (Nat.mul_left_cancel hp h.2.1))
  have go : ∀ u, R M u → R (p * p * M) (f u) := by
    rintro ⟨x,y,z⟩ ⟨hx,hy,hz,he⟩
    change x % 2 = 1 at hx
    change y % 3 = 1 at hy
    change z % 3 = 2 at hz
    change 3 * x ^ 2 + 8 * y ^ 2 + 8 * z ^ 2 = M at he
    by_cases h1 : p % 3 = 1
    · simp only [f, if_pos h1, R]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Nat.mul_mod, h2, hx]
      · rw [Nat.mul_mod, h1, hy]
      · rw [Nat.mul_mod, h1, hz]
      · rw [← he]
        grind
    · have htwo : p % 3 = 2 := by omega
      simp only [f, if_neg h1, R]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Nat.mul_mod, h2, hx]
      · rw [Nat.mul_mod, htwo, hz]
      · rw [Nat.mul_mod, htwo, hy]
      · rw [← he]
        grind
  obtain ⟨u,v,huv,hu,hv⟩ := h
  exact ⟨f u, f v, fun e => huv (inj u v e), go u hu, go v hv⟩

private theorem residues {p : ℕ} (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0) :
    p * p % 24 = 1 := by
  have cert : ∀ i : Fin 24, i.val % 2 = 1 → i.val % 3 ≠ 0 → i.val * i.val % 24 = 1 := by
    decide
  rw [Nat.mul_mod]
  exact cert ⟨p % 24, Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd _ (show 2 ∣ 24 by decide)] using h2)
    (by simpa only [Nat.mod_mod_of_dvd _ (show 3 ∣ 24 by decide)] using h3)

private theorem divisor_ok {N : ℕ} (res : N % 24 = 19) (m : ℕ) (h : m ∣ N) :
    m%2 = 1 ∧ m%3 ≠ 0 := by
  have h2 : ¬ 2 ∣ m := fun e => (show ¬ 2 ∣ N by omega) (Nat.dvd_trans e h)
  have h3 : ¬ 3 ∣ m := fun e => (show ¬ 3 ∣ N by omega) (Nat.dvd_trans e h)
  omega

private theorem base_residue (m c : ℕ) (res : m*m*c%24=19) : c%24=19 := by
  obtain ⟨ho,hu⟩ := divisor_ok res m ⟨m*c, Nat.mul_assoc ..⟩
  rwa [Nat.mul_mod, residues ho hu,Nat.one_mul,Nat.mod_mod] at res

/-! ## A finite interval via two masks -/

/- Sums of the last two terms are recorded in a single natural
number. Bit i means that i occurs. -/
private theorem from_union (L : List ℕ) (f : ℕ → ℕ) (i : ℕ)
    (h : (L.foldl (fun a t => a ||| f t) (0:ℕ)).testBit i = true) :
    ∃ t ∈ L, (f t).testBit i = true := by
  induction L using List.reverseRecOn with
  | nil =>
    simp at h
  | append_singleton l a ih =>
    rw [List.foldl_append] at h
    simp only [List.foldl_cons,List.foldl_nil,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨t,ht,g⟩ := ih h
      exact ⟨t,List.mem_append_left _ ht,g⟩
    · exact ⟨a,List.mem_append_right _ (by simp),h⟩

private theorem bit_of_one (j i : ℕ) (h : ((1:ℕ) <<< j).testBit i = true) : j=i := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h
  exact of_decide_eq_true h

private theorem bit_of_shift (z j i : ℕ) (h : (z <<< j).testBit i = true) :
    j ≤ i ∧ z.testBit (i-j) = true := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1,h.2⟩

private theorem reassemble (n x y z : ℕ)
    (h : x*(x+1)/2+y*(3*y+2)+(z+1)*(3*(z+1)-2)=n) :
    let t := (2*x+1,3*y+1,3*z+2)
    t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=24*n+19 := by
  dsimp only
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [show 3*(z+1)-2=3*z+1 by omega] at h
  have e : x*(x+1)%2=0 := by
    rw [Nat.mul_mod,Nat.add_mod x 1 2]
    rcases (show x%2=0 ∨ x%2=1 by omega) with a|a <;> rw [a]
  have f : 3*(2*x+1)^2+8*(3*y+1)^2+8*(3*z+2)^2=
      12*(x*(x+1))+24*(y*(3*y+2))+24*((z+1)*(3*z+1))+19 := by ring
  omega

private theorem unpack (m n x : ℕ) :
    let z := (List.range m).foldl (fun a t : ℕ => a ||| (1 <<< ((t+1)*(3*(t+1)-2)))) 0
    let b := (List.range m).foldl (fun a t : ℕ => a ||| (z <<< (t*(3*t+2)))) 0
    (b <<< (x*(x+1)/2)).testBit n = true →
      ∃ y z : ℕ, x*(x+1)/2+y*(3*y+2)+(z+1)*(3*(z+1)-2)=n := by
  intro z b h
  obtain ⟨p,hb⟩ := bit_of_shift _ _ _ h
  obtain ⟨y,_,hy⟩ := from_union (List.range m) (fun j => z <<< (j*(3*j+2))) _ hb
  obtain ⟨q,hz⟩ := bit_of_shift _ _ _ hy
  obtain ⟨t,_,ht⟩ := from_union (List.range m) (fun j => 1 <<< ((j+1)*(3*(j+1)-2))) _ hz
  have e := bit_of_one _ _ ht
  exact ⟨y,t,by omega⟩

private theorem low_bits (w n lo b : ℕ) (ex : List ℕ)
    (hn : lo ≤ n) (upper : n < b) (ne : n ∉ ex)
    (cert :
      let skip := ex.foldl (fun a t : ℕ => a ||| (1 <<< t)) 0
      let mask : ℕ := (1 <<< b) - 1
      ((w ||| ((1 <<< lo)-1) ||| skip) &&& mask) = mask) :
    w.testBit n = true := by
  let skip := ex.foldl (fun a t : ℕ => a ||| (1 <<< t)) 0
  have no : skip.testBit n ≠ true := by
    intro h
    obtain ⟨j,hj,e⟩ := from_union ex (fun i => 1 <<< i) n h
    have := bit_of_one _ _ e
    exact ne (this ▸ hj)
  have hit : (((w ||| ((1 <<< lo)-1) ||| skip) &&& ((1 <<< b)-1)) : ℕ).testBit n = true := by
    rw [show (w ||| ((1 <<< lo)-1) ||| skip) &&& ((1 <<< b)-1) = (1 <<< b)-1 from cert,
      Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true upper
  rw [Nat.testBit_and,Bool.and_eq_true] at hit
  have h := hit.1
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true] at h
  have small : (((1:ℕ) <<< lo)-1).testBit n ≠ true := by
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    simp only [ne_eq,decide_eq_true_eq]
    omega
  exact (h.resolve_right no).resolve_right small

/-! ## Representation by the unrestricted ternary form -/

private theorem nearest (s m : ℤ) (hm : 0 < m) :
    ∃ b : ℤ, -m ≤ 2 * (s - m * b) ∧ 2 * (s - m * b) ≤ m := by
  let b := (2 * s + m) / (2 * m)
  have h1 := Int.emod_nonneg (2 * s + m) (show 2 * m ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (2 * s + m) (show 0 < 2 * m by omega)
  rw [Int.emod_def] at h1 h2
  refine ⟨b, ?_, ?_⟩ <;> unfold b <;> linarith only [h1, h2]

/- A positive integral ternary form of Gram determinant nine takes
a value below three. Reduce either its leading entry a or the leading
minor D, keeping the other unchanged. -/
private theorem shrink_binary (a b d : ℤ) (ha : 0 < a) (hd : 0 < a*b-d^2)
    (small : 4*(a*b-d^2) < 3*a^2) :
    ∃ k : ℤ, 0 < b - 2*k*d + k^2*a ∧ b - 2*k*d + k^2*a < a := by
  obtain ⟨k,hk,hk'⟩ := nearest d a ha
  have ub := mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hk)
  refine ⟨k, pos_of_mul_pos_right ?_ ha.le, lt_of_mul_lt_mul_left ?_ ha.le⟩
  · linarith only [hd,sq_nonneg (d-a*k)]
  · linarith only [ub,small]

set_option maxHeartbeats 1500000 in
private theorem short_ternary_aux (n : ℕ) (a b c d e f : ℤ)
    (ha : 0 < a) (hd : 0 < a*b-d^2)
    (dt : a*b*c + 2*d*e*f - a*f^2 - b*e^2 - c*d^2 = 9)
    (hs : a+(a*b-d^2) = (n : ℤ)) :
    ∃ x y z : ℤ, 0 < a*x^2+b*y^2+c*z^2+2*d*x*y+2*e*x*z+2*f*y*z ∧
      a*x^2+b*y^2+c*z^2+2*d*x*y+2*e*x*z+2*f*y*z < 3 := by
  induction n using Nat.strongRecOn generalizing a b c d e f with
  | ind n ih =>
    by_cases low : a < 3
    · exact ⟨1,0,0,by simpa using ha,by simpa using low⟩
    by_cases small : 4*(a*b-d^2) < 3*a^2
    · obtain ⟨k,hpos,hlt⟩ := shrink_binary a b d ha hd small
      let A := b-2*k*d+k^2*a
      have hD : A*a-(d-k*a)^2 = a*b-d^2 := by unfold A; ring
      have hdet : A*a*c + 2*(d-k*a)*(f-k*e)*e - A*e^2 - a*(f-k*e)^2 - c*(d-k*a)^2 = 9 := by
        rw [← dt]
        unfold A
        ring
      obtain ⟨x,y,z,h,h'⟩ := ih (A+(a*b-d^2)).toNat (by unfold A; omega)
        A a c (d-k*a) (f-k*e) e hpos (by rw [hD]; exact hd) hdet (by rw [hD]; unfold A; omega)
      refine ⟨y-k*x,x,z,?_⟩
      rw [show a*(y-k*x)^2+b*x^2+c*z^2+2*d*(y-k*x)*x+2*e*(y-k*x)*z+2*f*x*z =
        A*x^2+a*y^2+c*z^2+2*(d-k*a)*x*y+2*(f-k*e)*x*z+2*e*y*z by unfold A; ring]
      exact ⟨h,h'⟩
    let D := a*b-d^2
    let E := a*c-e^2
    let F := a*f-d*e
    have det : D*E-F^2 = 9*a := by
      rw [← dt]
      unfold D E F
      ring
    have red : 4*(D*E-F^2) < 3*D^2 := by
      rw [det]
      have h : 2*a < D := by
        unfold D
        nlinarith only [small,show 3 ≤ a by omega]
      have h1 : 3 ≤ a := by omega
      nlinarith only [h,h1]
    obtain ⟨k,hpos,hlt⟩ := shrink_binary D E F hd (by rw [det]; omega) red
    let B := c-2*k*f+k^2*b
    have hD : a*B-(e-k*d)^2 = E-2*k*F+k^2*D := by unfold B E F D; ring
    have hdet : a*B*b + 2*(e-k*d)*d*(f-k*b) - a*(f-k*b)^2 - B*d^2 - b*(e-k*d)^2 = 9 := by
      rw [← dt]
      unfold B
      ring
    obtain ⟨x,y,z,h,h'⟩ := ih (a+(a*B-(e-k*d)^2)).toNat (by rw [hD]; unfold D at *; omega)
      a B b (e-k*d) d (f-k*b) ha (by rw [hD]; exact hpos) hdet (by rw [hD]; omega)
    refine ⟨x,z-k*y,y,?_⟩
    rw [show a*x^2+b*(z-k*y)^2+c*y^2+2*d*x*(z-k*y)+2*e*x*y+2*f*(z-k*y)*y =
      a*x^2+B*y^2+b*z^2+2*(e-k*d)*x*y+2*d*x*z+2*(f-k*b)*y*z by unfold B; ring]
    exact ⟨h,h'⟩

/- For q = -3 mod N and qH = NB²+3 the form with Gram rows
(A,B,3), (B,H,0), (3,0,3N) has determinant nine, where NA=q+3.
Its value below three must be one, by reduction modulo three. -/
private theorem form_of_nine (N q A B H : ℤ) (hn : 0 < N) (hq : 0 < q)
    (nq : (N*q) % 3 = 1)
    (ha : N*A = q+3) (hb : q*H = N*B^2+3) :
    ∃ r y u : ℤ, q*(N-3*r^2) = u^2 + 3*N*y^2 := by
  have hpos : 0 < H := pos_of_mul_pos_right (hb.symm ▸
    add_pos_of_nonneg_of_pos (mul_nonneg hn.le (sq_nonneg B)) (by decide : (0:ℤ) < 3)) hq.le
  have apos : 0 < A := pos_of_mul_pos_right (by omega : 0 < N*A) hn.le
  have D : N*(A*H-B^2) = 3+3*H := by
    rw [mul_sub, ← mul_assoc, ha]
    linarith only [hb]
  have dpos : 0 < A*H-B^2 := pos_of_mul_pos_right (by rw [D]; omega) hn.le
  have det : A*H*(3*N) + 2*B*3*0 - A*0^2 - H*3^2 - (3*N)*B^2 = 9 := by
    linarith only [D]
  obtain ⟨x,y,z,h₁,h₂⟩ := short_ternary_aux (A+(A*H-B^2)).toNat A H (3*N) B 3 0
    apos dpos det (by omega)
  let t := A*x^2+H*y^2+3*N*z^2+2*B*x*y+2*3*x*z+2*0*y*z
  let r := x+N*z
  let u := q*x+N*B*y
  have ident : N*q*t = 3*q*r^2 + u^2 + 3*N*y^2 := by
    unfold t r u
    have e₁ := congrArg (fun w : ℤ => w*q*x^2) ha
    have e₂ := congrArg (fun w : ℤ => N*w*y^2) hb
    linarith only [e₁,e₂]
  have res : t%3 = (u%3)^2%3 := by
    have left : (N*q*t)%3 = t%3 := by
      rw [Int.mul_emod,nq]
      norm_num
    have right : (3*q*r^2+u^2+3*N*y^2)%3 = u^2%3 := by
      rw [mul_assoc, mul_assoc 3 N]
      omega
    rw [← left,ident,right,pow_two,pow_two,Int.mul_emod u]
  have ht : t=1 := by
    have : 0 < t ∧ t<3 := ⟨h₁,h₂⟩
    rcases (show u%3 = 0 ∨ u%3 = 1 ∨ u%3 = 2 by omega) with e|e|e <;> rw [e] at res <;> norm_num at res <;> omega
  rw [ht] at ident
  exact ⟨r,y,u,by linarith only [ident]⟩

/- Choose q by Dirichlet in the class 4N-3 modulo 12N.
For the Jacobi symbol with numerator -3N this gives the same
value as the denominator 4N-3. Multiplying the numerator by
four makes it -9 modulo that denominator. This works for
even N as well as odd N. -/
private theorem auxiliary_nine
    (AP : ∀ n : ℕ, ∀ {m a : ℕ}, m ≠ 0 → a.Coprime m → ∃ p > n, p.Prime ∧ p ≡ a [MOD m])
    (N : ℕ) (hn : N%3≠0) :
    ∃ q : ℕ, q.Prime ∧ q%4=1 ∧ q%3=N%3 ∧ ∃ A B H : ℤ,
      (N:ℤ)*A = (q:ℤ)+3 ∧ (q:ℤ)*H = (N:ℤ)*B^2+3 := by
  let t := 4*N-3
  have c : Nat.Coprime t (12*N) := by
    unfold t
    rw [show 12*N = 3*(4*N-3)+9 by omega,Nat.coprime_mul_right_add_right]
    have h : Nat.Coprime 3 (4*N-3) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    exact h.symm.pow_right 2
  obtain ⟨q,gt,hq,he⟩ := AP N (m:=12*N) (by omega) c
  have q12 : q%12=t%12 := he.of_dvd (dvd_mul_right 12 N)
  have hd : N ∣ q+3 := by
    have h := (he.of_dvd (dvd_mul_left N 12)).add_right 3
    change (q+3)%N = (t+3)%N at h
    rw [show t+3=4*N by unfold t; omega, Nat.mul_mod_left] at h
    exact Nat.dvd_of_mod_eq_zero h
  obtain ⟨A,ha⟩ := hd
  have eq : (N:ℤ)*(A:ℤ) = (q:ℤ)+3 := by exact_mod_cast ha.symm
  have odd : Odd t := Nat.odd_iff.mpr (by unfold t; omega)
  have qo : Odd q := Nat.odd_iff.mpr (by unfold t at *; omega)
  have : Fact q.Prime := ⟨hq⟩
  have hs : IsSquare (((-3:ℤ)*(N:ℤ) : ℤ) : ZMod q) := by
    apply ZMod.isSquare_of_jacobiSym_eq_one
    have hqt : q % (4 * ((-3:ℤ)*(N:ℤ)).natAbs) = t := by
      rw [Int.natAbs_mul,Int.natAbs_natCast,← mul_assoc]
      change q % (12*N) = t
      exact Eq.trans (show q%(12*N)=t%(12*N) from he) (Nat.mod_eq_of_lt (by unfold t; omega))
    have m : ((4:ℤ)*(-3*N)) % t = (-9:ℤ) % t := by
      rw [show (4:ℤ)*(-3*N) = -9 + (t:ℤ)*(-3) by unfold t; omega,
        Int.add_mul_emod_self_left]
    rw [jacobiSym.mod_right _ qo,hqt,← one_mul (jacobiSym _ _),
      ← jacobiSym.at_four odd,← jacobiSym.mul_left,jacobiSym.mod_left' m,
      jacobiSym.mod_right (-9) odd,jacobiSym.at_four odd]
    have h : t%36=1 ∨ t%36=5 ∨ t%36=13 ∨ t%36=17 ∨ t%36=25 ∨ t%36=29 := by
      unfold t
      omega
    change jacobiSym (-9) (t%36) = 1
    rcases h with h|h|h|h|h|h <;> rw [h] <;> norm_num
  obtain ⟨r,hr⟩ := hs
  have nz : (N:ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) gt
  let b : ZMod q := r / N
  have rb : (N:ZMod q)*b = r := mul_div_cancel₀ r nz
  have e : (N:ZMod q)*b^2+3 = 0 := by
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    calc
      _ = ((N:ZMod q)*b)*((N:ZMod q)*b)+3*(N:ZMod q) := by ring
      _ = 0 := by rw [rb,← hr]; push_cast; ring
  have hb : (q:ℤ) ∣ (N:ℤ)*(b.val:ℤ)^2+3 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rwa [ZMod.natCast_zmod_val]
  obtain ⟨H,hH⟩ := hb
  exact ⟨q,hq,by unfold t at *; omega,by unfold t at *; omega,A,b.val,H,eq,hH.symm⟩

/- If a product is a sum of two squares and the factors have no
common prime that is three modulo four, the first factor is itself a
sum of two squares. -/
private theorem split_squares (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : ∃ x y : ℕ, a*b = x^2+y^2)
    (sep : ∀ p : ℕ, p.Prime → p%4=3 → p ∣ a → ¬ p ∣ b) :
    ∃ x y : ℕ, a = x^2+y^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp h4
  have pp := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨pp⟩
  have d := Nat.dvd_of_mem_primeFactors hp
  have he := Nat.eq_sq_add_sq_iff.mp hs p
    (Nat.mem_primeFactors.mpr ⟨pp,dvd_mul_of_dvd_left d b,mul_ne_zero ha hb⟩) h4
  rwa [padicValNat.mul ha hb,padicValNat.eq_zero_of_not_dvd (sep p pp h4 d),Nat.add_zero] at he

/- A common prime p that is three modulo four would force both
r=0 and y²=-1 mod p. -/
private theorem no_common_bad (p q a b : ℕ) (N A r y u : ℤ)
    (hp : p.Prime) (p4 : p%4=3) (hq : q.Prime) (q4 : q%4=1)
    (ha : (a:ℤ) = N-3*r^2) (hb : (b:ℤ) = (q:ℤ)-3*y^2)
    (eq : N*A = (q:ℤ)+3) (hs : (a:ℤ)*b = u^2+(3*r*y)^2)
    (da : p ∣ a) (db : p ∣ b) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have qne : (q:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro h
    have := (Nat.dvd_prime hq).mp h
    have := hp.two_le
    omega
  have az := (ZMod.natCast_eq_zero_iff a p).mpr da
  have bz := (ZMod.natCast_eq_zero_iff b p).mpr db
  have ha' := congrArg (fun x : ℤ => (x:ZMod p)) ha
  have hb' := congrArg (fun x : ℤ => (x:ZMod p)) hb
  have eq' := congrArg (fun x : ℤ => (x:ZMod p)) eq
  have hs' := congrArg (fun x : ℤ => (x:ZMod p)) hs
  push_cast at ha' hb' eq' hs'
  rw [az] at ha' hs'
  rw [bz] at hb'
  rw [zero_mul] at hs'
  have eqy : (q:ZMod p) = 3*(y:ZMod p)^2 := sub_eq_zero.mp hb'.symm
  have n3 : (3:ZMod p) ≠ 0 := left_ne_zero_of_mul (eqy ▸ qne)
  have ny : (y:ZMod p) ≠ 0 := by intro h; apply qne; rw [eqy,h]; ring
  have van : (3:ZMod p)*r*y = 0 := by
    by_contra h
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' h (eq_neg_of_add_eq_zero_left hs'.symm) p4
  have zr : (r:ZMod p) = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp van).resolve_right ny)).resolve_left n3
  rw [zr,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at ha'
  rw [← ha',zero_mul] at eq'
  have bad : (y:ZMod p)^2 = -1 := by
    apply mul_left_cancel₀ n3
    rw [← eqy,mul_neg,mul_one]
    exact eq_neg_of_add_eq_zero_left eq'.symm
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one bad p4

set_option maxHeartbeats 650000 in
/-- A representation before imposing any sector conditions. The even
arguments are useful for the choice of rotation as well. -/
theorem ternary (N : ℕ) (hn : N%3≠0) :
    ∃ s x y : ℕ, 3*s^2+x^2+y^2=N := by
  obtain ⟨q,hp,q4,q3,A,B,H,ha,hb⟩ := auxiliary_nine Nat.forall_exists_prime_gt_and_modEq N hn
  have np : 0 < (N:ℤ) := by omega
  have qp : 0 < (q:ℤ) := by omega
  have nq : ((N:ℤ)*q)%3=1 := by
    rw [Int.mul_emod]
    rcases (show ((N:ℤ)%3=1 ∧ (q:ℤ)%3=1) ∨ ((N:ℤ)%3=2 ∧ (q:ℤ)%3=2) by omega) with h|h <;>
      rw [h.1,h.2] <;> decide
  obtain ⟨r,y,u,he⟩ := form_of_nine N q A B H np qp nq ha hb
  have ge : 0 < (N:ℤ)-3*r^2 := by
    have h : 0 ≤ (N:ℤ)-3*r^2 := nonneg_of_mul_nonneg_right
      (by rw [he]; exact add_nonneg (sq_nonneg _) (mul_nonneg (by omega) (sq_nonneg _))) qp
    omega
  have mult : ((N:ℤ)-3*r^2)*((q:ℤ)-3*y^2) = u^2+(3*r*y)^2 := by linarith only [he]
  have gt : 0 < (q:ℤ)-3*y^2 := by
    have h : 0 ≤ (q:ℤ)-3*y^2 := nonneg_of_mul_nonneg_right
      (by rw [mult]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)) ge
    omega
  let a := ((N:ℤ)-3*r^2).toNat
  let b := ((q:ℤ)-3*y^2).toNat
  have ae : (a:ℤ) = (N:ℤ)-3*r^2 := Int.toNat_of_nonneg ge.le
  have be : (b:ℤ) = (q:ℤ)-3*y^2 := Int.toNat_of_nonneg gt.le
  rw [← ae,← be] at mult
  have both : ∃ x y : ℕ, a*b = x^2+y^2 := by
    refine ⟨u.natAbs,(3*r*y).natAbs,?_⟩
    have h : (a:ℤ)*b = (u.natAbs:ℤ)^2 + ((3*r*y).natAbs:ℤ)^2 := by
      rw [Int.natAbs_sq,Int.natAbs_sq]
      exact mult
    exact_mod_cast h
  obtain ⟨x,z,hxz⟩ := split_squares a b (by omega) (by omega) both
    (fun p pp p4 d e => no_common_bad p q a b N A r y u pp p4 hp (by omega) ae be ha mult d e)
  have total : 3*(r.natAbs:ℤ)^2+(x:ℤ)^2+(z:ℤ)^2 = (N:ℤ) := by
    have co := congrArg (fun t : ℕ => (t:ℤ)) hxz
    push_cast at co
    rw [Int.natAbs_sq]
    omega
  have nat : 3*r.natAbs^2+x^2+z^2 = N := by exact_mod_cast total
  exact ⟨r.natAbs,x,z,nat⟩

/-- Put the divisible coordinate first, before imposing the inequality. -/
theorem signed_ternary (N : ℕ) (hn : N%24=19) :
    ∃ s X Y : ℤ, 0 < s ∧ 0 ≤ X ∧ 0 < Y ∧ X%3=0 ∧ Y%3≠0 ∧ 3*s^2+X^2+Y^2=(N:ℤ) := by
  obtain ⟨s,x,z,nat⟩ := ternary N (by omega)
  have total : 3*(s:ℤ)^2+(x:ℤ)^2+(z:ℤ)^2 = (N:ℤ) := by exact_mod_cast nat
  have par : s%2=1 := by
    have t : ∀ i j k : Fin 8, (3*i.val^2+j.val^2+k.val^2)%8=3 → i.val%2=1 := by decide +kernel
    have a8 := Nat.pow_mod s 2 8
    have x8 := Nat.pow_mod x 2 8
    have z8 := Nat.pow_mod z 2 8
    have h := t ⟨s%8,by omega⟩ ⟨x%8,by omega⟩ ⟨z%8,by omega⟩ (by dsimp; omega)
    dsimp only at h
    omega
  have rest : (x%3=0 ∧ z%3≠0) ∨ (z%3=0 ∧ x%3≠0) := by
    have sq3 (a : ℕ) : a^2%3 = if a%3=0 then 0 else 1 := by
      rw [Nat.pow_mod]
      rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with e|e|e <;> rw [e] <;> decide
    have hx := sq3 x
    have hz := sq3 z
    split_ifs at hx hz <;> omega
  rcases rest with h|h
  · exact ⟨s,x,z,by omega,by omega,by omega,by omega,by omega,total⟩
  · exact ⟨s,z,x,by omega,by omega,by omega,by omega,by omega,by linarith only [total]⟩

/-! ## Returning to the required region -/

private theorem orient (s x y N : ℕ) (hs : s % 2 = 1) (hxy : x % 3 + y % 3 = 3)
    (he : 3 * s ^ 2 + 8 * x ^ 2 + 8 * y ^ 2 = N) :
    let R (t : ℕ × ℕ × ℕ) := t.1 % 2 = 1 ∧ t.2.1 % 3 = 1 ∧ t.2.2 % 3 = 2 ∧
      3 * t.1 ^ 2 + 8 * t.2.1 ^ 2 + 8 * t.2.2 ^ 2 = N
    ∃ u, R u ∧ u.1 = s ∧ u.2.1 + u.2.2 = x+y := by
  intro R
  by_cases h : x % 3 = 1
  · exact ⟨(s,x,y), ⟨hs, h, by change y % 3 = 2; omega, he⟩, rfl, rfl⟩
  · exact ⟨(s,y,x), ⟨hs, by change y % 3 = 1; omega, by change x % 3 = 2; omega,
      by change 3 * s ^ 2 + 8 * y ^ 2 + 8 * x ^ 2 = N; omega⟩, rfl, Nat.add_comm y x⟩

/-- In 3s²+X²+Y² ≡ 19 (mod 24), s is odd and X,Y are even and equal
modulo four. If the larger absolute coordinate is divisible by three,
undo X=2(x+y), Y=2(x-y), then order the two residues. -/
private theorem read_point (s X Y N : ℕ) (hn : N % 24 = 19)
    (he : 3*s^2 + X^2 + Y^2 = N) (hx : X % 3 = 0) (hbig : Y^2 ≤ X^2) :
    let R (t : ℕ × ℕ × ℕ) := t.1 % 2 = 1 ∧ t.2.1 % 3 = 1 ∧ t.2.2 % 3 = 2 ∧
      3 * t.1 ^ 2 + 8 * t.2.1 ^ 2 + 8 * t.2.2 ^ 2 = N
    ∃ u, R u ∧ u.1 = s ∧ 2*(u.2.1+u.2.2) = X := by
  intro R
  have table : ∀ i j k : Fin 8, (3*i.val^2 + j.val^2 + k.val^2) % 8 = 3 →
      i.val % 2 = 1 ∧ j.val % 4 = k.val % 4 ∧ j.val % 2 = 0 := by decide +kernel
  have two : s % 2 = 1 ∧ X % 4 = Y % 4 ∧ X % 2 = 0 := by
    have hs8 := Nat.pow_mod s 2 8
    have hx8 := Nat.pow_mod X 2 8
    have hy8 := Nat.pow_mod Y 2 8
    have t := table ⟨s % 8, by omega⟩ ⟨X % 8, by omega⟩ ⟨Y % 8, by omega⟩ (by dsimp; omega)
    dsimp only at t
    omega
  have hy : Y % 3 ≠ 0 := by
    intro h
    have hx3 := Nat.pow_mod X 2 3
    have hy3 := Nat.pow_mod Y 2 3
    rw [hx] at hx3
    rw [h] at hy3
    omega
  have hle : Y ≤ X := by nlinarith only [hbig]
  let x := (X+Y)/4
  let y := (X-Y)/4
  have hX : X = 2*x + 2*y := by unfold x y; omega
  have hY : Y + 2*y = 2*x := by unfold x y; omega
  have hxy : x % 3 + y % 3 = 3 := by
    rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h | h | h <;> omega
  have heq : 3*s^2 + 8*x^2 + 8*y^2 = N := by
    rw [hX] at he
    have t : (Y : ℤ) = 2*(x : ℤ) - 2*(y : ℤ) := by omega
    have q := congrArg (fun z : ℕ => (z : ℤ)) he
    push_cast at q
    rw [t] at q
    have res : 3*(s : ℤ)^2 + 8*(x : ℤ)^2 + 8*(y : ℤ)^2 = (N : ℤ) := by linarith only [q]
    exact_mod_cast res
  obtain ⟨u,hu,hs,ha⟩ := orient s x y N two.1 hxy heq
  exact ⟨u,hu,hs,by omega⟩

private theorem read_full (s X Y : ℤ) (N : ℕ) (hn : N % 24 = 19)
    (he : 3*s^2 + X^2 + Y^2 = (N : ℤ)) (hx : X % 3 = 0) (hbig : Y^2 ≤ X^2) :
    let R (t : ℕ × ℕ × ℕ) := t.1 % 2 = 1 ∧ t.2.1 % 3 = 1 ∧ t.2.2 % 3 = 2 ∧
      3 * t.1 ^ 2 + 8 * t.2.1 ^ 2 + 8 * t.2.2 ^ 2 = N
    ∃ u, R u ∧ u.1 = s.natAbs ∧ 2*(u.2.1+u.2.2) = X.natAbs := by
  have he' : 3 * (s.natAbs : ℤ)^2 + (X.natAbs : ℤ)^2 + (Y.natAbs : ℤ)^2 = (N : ℤ) := by
    rwa [Int.natAbs_sq, Int.natAbs_sq, Int.natAbs_sq]
  have hbig' : (Y.natAbs : ℤ)^2 ≤ (X.natAbs : ℤ)^2 := by rwa [Int.natAbs_sq, Int.natAbs_sq]
  exact read_point s.natAbs X.natAbs Y.natAbs N hn (by exact_mod_cast he') (by omega)
    (by exact_mod_cast hbig')

/- Pairs of outputs from signed triples can be separated by either
the absolute first coordinate or the absolute divisible coordinate. -/
private theorem angle_pair (N : ℕ) (hn : N%24=19) (s x y t u v : ℤ)
    (hs : 3*s^2+x^2+y^2=(N:ℤ)) (ht : 3*t^2+u^2+v^2=(N:ℤ))
    (hx : x%3=0) (hu : u%3=0)
    (h : -x ≤ y ∧ y ≤ x) (k : -u ≤ v ∧ v ≤ u)
    (diff : (s≠t ∧ s≠ -t) ∨ x≠u) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  intro R
  obtain ⟨a,ha,sa,xa⟩ := read_full s x y N hn hs hx
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)])
  obtain ⟨b,hb,sb,ub⟩ := read_full t u v N hn ht hu
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr k.1) (sub_nonneg.mpr k.2)])
  refine ⟨a,b,?_,ha,hb⟩
  rintro rfl
  omega

private theorem seed_congruences (s x y : ℤ) (h : (3*s^2+x^2+y^2)%8=3) :
    s%2=1 ∧ x%2=0 ∧ y%2=0 ∧ x%4=y%4 := by
  have t : ∀ i j k : Fin 8, (3*i.val^2+j.val^2+k.val^2)%8=3 →
      i.val%2=1 ∧ j.val%2=0 ∧ k.val%2=0 ∧ j.val%4=k.val%4 := by decide +kernel
  have h8 (a : ℤ) : a^2%8 = (a%8)^2%8 := by rw [pow_two,pow_two,Int.mul_emod a]
  have sr := h8 s
  have xr := h8 x
  have yr := h8 y
  let f (v : ℤ) : Fin 8 := ⟨(v%8).toNat,by omega⟩
  have fr (v : ℤ) : ((f v).val:ℤ)^2 = (v%8)^2 := by
    unfold f
    dsimp
    rw [Int.toNat_of_nonneg (by omega)]
  have he : (3*(f s).val^2+(f x).val^2+(f y).val^2)%8=3 := by
    have fe : (3*((f s).val:ℤ)^2+((f x).val:ℤ)^2+((f y).val:ℤ)^2)%8=3 := by
      rw [fr,fr,fr]
      omega
    exact_mod_cast fe
  have hv := t _ _ _ he
  dsimp [f] at hv
  omega

/-! ## When both five and seven split -/

/- Normalize s and y to be positive and allow either sign of x.
If no favorable point exists, every point with x < y also has −y < x.
The next two rotations would violate this, while the following
three take an unfavorable point to another one. -/
private theorem sign_x (N : ℤ) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → P s (-x) y := by
  rintro P s x y ⟨a,b,c,d,e,f⟩
  exact ⟨a,by omega,by omega,by omega,e,by rw [neg_sq,f]⟩

private theorem skip_five (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → 5 ∣ s+2*x-2*y →
    False := by
  intro P s x y h d
  obtain ⟨hs,lo,hi,h3,k3,hn⟩ := h
  obtain ⟨t,ht⟩ : (5:ℤ) ∣ s+2*x-2*y := by omega
  obtain ⟨u,hu⟩ : (5:ℤ) ∣ 6*s+2*x+3*y := by omega
  obtain ⟨v,hv⟩ : (5:ℤ) ∣ 6*s-3*x-2*y := by omega
  have eq : 3*t^2+u^2+v^2=N := by
    have a := congrArg (fun r : ℤ => r^2) ht
    have b := congrArg (fun r : ℤ => r^2) hu
    have c := congrArg (fun r : ℤ => r^2) hv
    linarith only [a,b,c,hn]
  have e : 3*t^2+(-u)^2+v^2=N := by rw [neg_sq,eq]
  have := blocked t (-u) v (by omega) (by omega) e (by omega)
  omega

private theorem skip_seven (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → 7 ∣ 5*s-2*x-2*y →
    False := by
  intro P s x y h d
  obtain ⟨hs,lo,hi,h3,k3,hn⟩ := h
  obtain ⟨t,ht⟩ : (7:ℤ) ∣ 5*s-2*x-2*y := by omega
  obtain ⟨u,hu⟩ : (7:ℤ) ∣ 6*s-x+6*y := by omega
  obtain ⟨v,hv⟩ : (7:ℤ) ∣ 6*s+6*x-y := by omega
  have eq : 3*t^2+u^2+v^2=N := by
    have a := congrArg (fun r : ℤ => r^2) ht
    have b := congrArg (fun r : ℤ => r^2) hu
    have c := congrArg (fun r : ℤ => r^2) hv
    linarith only [a,b,c,hn]
  have e : 3*t^2+(-u)^2+v^2=N := by rw [neg_sq,eq]
  have := blocked t (-u) v (by omega) (by omega) e (by omega)
  omega

private theorem first_five (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → 5 ∣ s+2*x+2*y →
    ∃ t u v : ℤ, P t u v ∧ 5*t=s+2*x+2*y ∧ 5*u=6*s+2*x-3*y ∧ 5*v=6*s-3*x+2*y := by
  intro P s x y h d
  obtain ⟨hs,lo,hi,h3,k3,hn⟩ := h
  obtain ⟨t,ht⟩ : (5:ℤ) ∣ s+2*x+2*y := by omega
  obtain ⟨u,hu⟩ : (5:ℤ) ∣ 6*s+2*x-3*y := by omega
  obtain ⟨v,hv⟩ : (5:ℤ) ∣ 6*s-3*x+2*y := by omega
  have eq : 3*t^2+u^2+v^2=N := by
    have a := congrArg (fun r : ℤ => r^2) ht
    have b := congrArg (fun r : ℤ => r^2) hu
    have c := congrArg (fun r : ℤ => r^2) hv
    linarith only [a,b,c,hn]
  have a : u%3=0 := by omega
  have b : v%3≠0 := by omega
  have lt : u < v := by omega
  exact ⟨t,u,v,⟨by omega,blocked t u v a b eq lt,lt,a,b,eq⟩,ht.symm,hu.symm,hv.symm⟩

private theorem second_five (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → 5 ∣ 4*x-3*y →
    ∃ t u v : ℤ, P t u v ∧ 5*t=5*s ∧ 5*u=-4*x+3*y ∧ 5*v=3*x+4*y := by
  intro P s x y h d
  obtain ⟨hs,lo,hi,h3,k3,hn⟩ := h
  obtain ⟨t,ht⟩ : (5:ℤ) ∣ 5*s := by omega
  obtain ⟨u,hu⟩ : (5:ℤ) ∣ -4*x+3*y := by omega
  obtain ⟨v,hv⟩ : (5:ℤ) ∣ 3*x+4*y := by omega
  have eq : 3*t^2+u^2+v^2=N := by
    have a := congrArg (fun r : ℤ => r^2) ht
    have b := congrArg (fun r : ℤ => r^2) hu
    have c := congrArg (fun r : ℤ => r^2) hv
    linarith only [a,b,c,hn]
  have a : u%3=0 := by omega
  have b : v%3≠0 := by omega
  have lt : -u < v := by omega
  have q := blocked t (-u) v (by omega) b (by rw [neg_sq,eq]) lt
  exact ⟨t,u,v,⟨by omega,by omega,by omega,a,b,eq⟩,ht.symm,hu.symm,hv.symm⟩

private theorem first_seven (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → 7 ∣ 5*s-2*x+2*y →
    ∃ t u v : ℤ, P t u v ∧ 7*t=5*s-2*x+2*y ∧ 7*u=6*s-x-6*y ∧ 7*v=6*s+6*x+y := by
  intro P s x y h d
  obtain ⟨hs,lo,hi,h3,k3,hn⟩ := h
  obtain ⟨t,ht⟩ : (7:ℤ) ∣ 5*s-2*x+2*y := by omega
  obtain ⟨u,hu⟩ : (7:ℤ) ∣ 6*s-x-6*y := by omega
  obtain ⟨v,hv⟩ : (7:ℤ) ∣ 6*s+6*x+y := by omega
  have eq : 3*t^2+u^2+v^2=N := by
    have a := congrArg (fun r : ℤ => r^2) ht
    have b := congrArg (fun r : ℤ => r^2) hu
    have c := congrArg (fun r : ℤ => r^2) hv
    linarith only [a,b,c,hn]
  have a : u%3=0 := by omega
  have b : v%3≠0 := by omega
  have lt : u < v := by omega
  exact ⟨t,u,v,⟨by omega,blocked t u v a b eq lt,lt,a,b,eq⟩,ht.symm,hu.symm,hv.symm⟩

private theorem necessary_lines (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let F := fun s x y : ℤ =>
      (s+2*x-2*y)%5≠0 ∧ (5*s-2*x-2*y)%7≠0 ∧
      ((s+2*x+2*y)%5=0 → (s+4*x)%7≠0 ∧ (s-x-y)%7≠0) ∧
      ((4*x-3*y)%5=0 → (2*s+x)%7≠0 ∧ (2*s-y)%7≠0) ∧
      ((5*s-2*x+2*y)%7=0 → (x+2*y)%5≠0 ∧ (s-2*x+2*y)%5≠0)
    ∀ s x y, P s x y → F s x y := by
  intro P F s x y h
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e
    apply skip_five N blocked s x y h
    omega
  · intro e
    apply skip_seven N blocked s x y h
    omega
  · intro d
    obtain ⟨t,u,v,g,t',u',v'⟩ := first_five N blocked s x y h (by omega)
    have a := skip_seven N blocked t u v g
    have b := skip_seven N blocked t (-u) v (sign_x N t u v g)
    constructor
    · intro e
      apply b
      omega
    · intro e
      apply a
      omega
  · intro d
    obtain ⟨t,u,v,g,t',u',v'⟩ := second_five N blocked s x y h (by omega)
    have a := skip_seven N blocked t u v g
    have b := skip_seven N blocked t (-u) v (sign_x N t u v g)
    constructor
    · intro e
      apply a
      omega
    · intro e
      apply b
      omega
  · intro d
    obtain ⟨t,u,v,g,t',u',v'⟩ := first_seven N blocked s x y h (by omega)
    have a := skip_five N blocked t u v g
    have b := skip_five N blocked t (-u) v (sign_x N t u v g)
    constructor
    · intro e
      apply a
      omega
    · intro e
      apply b
      omega

/- The two small tables are local at a single prime. J, K and T
are the three tests at seven coming from the remaining rotations. -/
private theorem reduce_total (p s x y : ℤ) :
    (3*(s%p)^2+(x%p)^2+(y%p)^2)%p=(3*s^2+x^2+y^2)%p := by
  have sq (i : ℤ) : (i%p)^2%p=i^2%p := by rw [pow_two,pow_two,← Int.mul_emod]
  rw [Int.add_emod _ ((y%p)^2), Int.add_emod _ (y^2),sq]
  rw [Int.add_emod _ ((x%p)^2), Int.add_emod _ (x^2),sq]
  rw [Int.mul_emod 3 ((s%p)^2),Int.mul_emod 3 (s^2),sq]

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 850000 in
private theorem residue_5 (N s x y : ℤ) (r5 : N%5=2 ∨ N%5=3) (h : 3*s^2+x^2+y^2=N)
    (a : (s+2*x-2*y)%5≠0) (b : (s-2*x-2*y)%5≠0) :
    let L := fun s x y : ℤ =>
      (s%5≠0 ∧ ((x%5=0 ∧ (y-2*s)%5=0) ∨ (x%5=0 ∧ y%5=0) ∨
        ((x-s)%5=0 ∧ (y-3*s)%5=0) ∨ ((-x-s)%5=0 ∧ (y-3*s)%5=0) ∨
        ((x-3*s)%5=0 ∧ (y-4*s)%5=0) ∨ ((-x-3*s)%5=0 ∧ (y-4*s)%5=0)))
    L s x y := by
  intro L
  have cert : ∀ i j k : Fin 5,
      let s := (i.val:ℤ)
      let x := (j.val:ℤ)
      let y := (k.val:ℤ)
      let t := 3*s^2+x^2+y^2
      (t%5=2 ∨ t%5=3) → (s+2*x-2*y)%5≠0 → (s-2*x-2*y)%5≠0 → L s x y := by
    dsimp only [L]
    decide +kernel
  let f (z : ℤ) : Fin 5 := ⟨(z%5).toNat,by omega⟩
  have m (z : ℤ) : ((f z).val:ℤ)=z%5 := by dsimp [f]; omega
  have z := cert (f s) (f x) (f y)
  dsimp only at z
  rw [m,m,m,reduce_total,h] at z
  have e : L (s%5) (x%5) (y%5) := z r5 (by clear * - a; omega) (by clear * - b; omega)
  refine Iff.mp ?_ e
  clear * -
  dsimp only [L]
  repeat' first | rfl | apply and_congr | apply or_congr | apply imp_congr | omega

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 850000 in
private theorem residue_7 (N s x y : ℤ) (r7 : N%7=1 ∨ N%7=2 ∨ N%7=4) (h : 3*s^2+x^2+y^2=N)
    (a : (5*s-2*x-2*y)%7≠0) (b : (5*s+2*x-2*y)%7≠0) :
    let J := fun s x y : ℤ =>
      (s+4*x)%7≠0 ∧ (s-x-y)%7≠0
    let K := fun s x y : ℤ =>
      (2*s+x)%7≠0 ∧ (2*s-y)%7≠0
    let T := fun s x y : ℤ => (5*s-2*x+2*y)%7≠0
    let G := fun s x y : ℤ =>
      ((J s x y → J s (-x) y → T s x y → T s (-x) y →
          s%7=0 ∧ y%7=0 ∧ x%7≠0) ∧
        (K s x y → K s (-x) y → T s x y → T s (-x) y → False) ∧
        (K s x y → J s (-x) y → T s x y → T s (-x) y → False) ∧
        (J s x y → K s x y → T s (-x) y →
          s%7≠0 ∧ (((x-4*s)%7=0 ∧ (y-5*s)%7=0) ∨
            ((x-2*s)%7=0 ∧ ((y-3*s)%7=0 ∨ (y-5*s)%7=0)))))
    G s x y := by
  intro J K T G
  have cert : ∀ i j k : Fin 7,
      let s := (i.val:ℤ)
      let x := (j.val:ℤ)
      let y := (k.val:ℤ)
      let t := 3*s^2+x^2+y^2
      (t%7=1 ∨ t%7=2 ∨ t%7=4) → (5*s-2*x-2*y)%7≠0 → (5*s+2*x-2*y)%7≠0 → G s x y := by
    dsimp only [J,K,T,G]
    decide +kernel
  let f (z : ℤ) : Fin 7 := ⟨(z%7).toNat,by omega⟩
  have m (z : ℤ) : ((f z).val:ℤ)=z%7 := by dsimp [f]; omega
  have z := cert (f s) (f x) (f y)
  dsimp only at z
  rw [m,m,m,reduce_total,h] at z
  have e : G (s%7) (x%7) (y%7) := z r7 (by clear * - a; omega) (by clear * - b; omega)
  refine Iff.mp ?_ e
  clear * -
  dsimp only [J,K,T,G]
  repeat' first | rfl | apply and_congr | apply or_congr | apply imp_congr | omega

/- Combining the tests leaves seven pairs of projective residue
classes. Here B includes three of the pairs and reversing x gives
another three. -/
set_option maxHeartbeats 1200000 in
private theorem seven_cases (N : ℤ) (r5 : N%5=2 ∨ N%5=3) (r7 : N%7=1 ∨ N%7=2 ∨ N%7=4)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let B := fun s x y : ℤ =>
      (x-3*s)%5=0 ∧ (y-4*s)%5=0 ∧
      (((x-4*s)%7=0 ∧ (y-5*s)%7=0) ∨
        ((x-2*s)%7=0 ∧ ((y-3*s)%7=0 ∨ (y-5*s)%7=0)))
    let D := fun s x y : ℤ =>
      (s%5≠0 ∧ ((x%5=0 ∧ (y-2*s)%5=0 ∧ s%7=0 ∧ y%7=0 ∧ x%7≠0) ∨
        (s%7≠0 ∧ (B s x y ∨ B s (-x) y))))
    ∀ s x y, P s x y → D s x y := by
  intro P B D s x y h
  have f := necessary_lines N blocked s x y h
  have g := necessary_lines N blocked s (-x) y (sign_x N s x y h)
  have e := h.2.2.2.2.2
  obtain ⟨a,b⟩ := residue_5 N s x y r5 e f.1 (by have z := g.1; clear * - z; omega)
  refine ⟨a,?_⟩
  have shape (s x y : ℤ) (h : P s x y) :
      ((x%5=0 ∧ (y-2*s)%5=0) → s%7=0 ∧ y%7=0 ∧ x%7≠0) ∧
      ((x%5=0 ∧ y%5=0) → False) ∧
      (((x-s)%5=0 ∧ (y-3*s)%5=0) → False) ∧
      (((x-3*s)%5=0 ∧ (y-4*s)%5=0) → s%7≠0 ∧ B s x y) := by
    obtain ⟨_,k,p,q,r⟩ := necessary_lines N blocked s x y h
    obtain ⟨_,w,u,v,z⟩ := necessary_lines N blocked s (-x) y (sign_x N s x y h)
    obtain ⟨l₁,l₂,l₃,l₄⟩ := residue_7 N s x y r7 h.2.2.2.2.2 k (by clear * - w; omega)
    refine ⟨?_,?_,?_,?_⟩
    · rintro ⟨c,d⟩
      refine l₁ (p (by clear * - c d; omega)) (u (by clear * - c d; omega)) ?_ ?_
      · intro j; have obs := (r j).2; clear * - obs c d; omega
      · intro j; have obs := (z j).2; clear * - obs c d; omega
    · rintro ⟨c,d⟩
      refine l₂ (q (by clear * - c d; omega)) (v (by clear * - c d; omega)) ?_ ?_
      · intro j; have obs := (r j).1; clear * - obs c d; omega
      · intro j; have obs := (z j).1; clear * - obs c d; omega
    · rintro ⟨c,d⟩
      refine l₃ (q (by clear * - c d; omega)) (u (by clear * - c d; omega)) ?_ ?_
      · intro j; have obs := (r j).2; clear * - obs c d; omega
      · intro j; have obs := (z j).1; clear * - obs c d; omega
    · rintro ⟨c,d⟩
      obtain ⟨k',l⟩ := l₄ (p (by clear * - c d; omega)) (q (by clear * - c d; omega)) (by intro j; have obs := (z j).1; clear * - obs c d; omega)
      exact ⟨k',c,d,l⟩
  obtain ⟨l,j,k,o⟩ := shape s x y h
  obtain ⟨_,_,u,v⟩ := shape s (-x) y (sign_x N s x y h)
  rcases b with t|t|t|t|t|t
  · exact .inl ⟨t.1,t.2,l t⟩
  · exact (j t).elim
  · exact (k t).elim
  · exact (u t).elim
  · exact .inr ⟨(o t).1,.inl (o t).2⟩
  · exact .inr ⟨(v t).1,.inr (v t).2⟩

/- Of the seven profiles one disappears after the first reflection,
and four more after the second. The remaining two are obtained
from one another by changing the sign of x. -/
set_option maxHeartbeats 900000 in
private theorem signed_profile (N : ℤ) (r5 : N%5=2 ∨ N%5=3) (r7 : N%7=1 ∨ N%7=2 ∨ N%7=4)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let A := fun (s x y : ℤ) =>
      (x-3*s)%5=0 ∧ (y-4*s)%5=0 ∧ (x-4*s)%7=0 ∧ (y-5*s)%7=0
    ∀ s x y, P s x y → A s x y ∨ A s (-x) y := by
  intro P A s x y h
  have profiles := seven_cases N r5 r7 blocked
  obtain ⟨r,hp⟩ := profiles s x y h
  have elim (s x y : ℤ) (a : P s x y) (g : s%7≠0)
      (l : (x-3*s)%5=0) (k : (y-4*s)%5=0)
      (bad : (x-2*s)%7=0 ∧ ((y-3*s)%7=0 ∨ (y-5*s)%7=0)) : False := by
    obtain ⟨t,u,v,q,dt,du,dv⟩ := second_five N blocked s x y a (by clear * - l k; omega)
    obtain ⟨t5,z⟩ := profiles t u v q
    have u5 : (4*u-3*v)%5=0 := by
      apply Int.emod_eq_zero_of_dvd
      refine ⟨-x,?_⟩
      clear * - du dv
      omega
    have e : (u-4*t)%7=0 ∨ (u-2*t)%7=0 := by
      rcases z with z|⟨t7,z|z⟩
      · exfalso
        obtain ⟨zu,zv,_⟩ := z
        clear * - u5 zu zv t5
        omega
      · rcases z.2.2 with p|p
        · exact .inl p.1
        · exact .inr p.1
      · exfalso
        obtain ⟨zu,zv,_⟩ := z
        clear * - u5 zu zv t5
        omega
    have eq : t=s := by clear * - dt; omega
    subst t
    apply g
    apply Int.emod_eq_zero_of_dvd
    obtain ⟨h,k⟩ := bad
    obtain ⟨a,ha⟩ := Int.dvd_of_emod_eq_zero h
    rcases k with k|k <;> rcases e with e|e <;>
      obtain ⟨b,hb⟩ := Int.dvd_of_emod_eq_zero k <;>
      obtain ⟨c,hc⟩ := Int.dvd_of_emod_eq_zero e
    · refine ⟨-3*(5*c+4*a-3*b)-8*s,?_⟩
      linear_combination -3*(5*hc+4*ha-3*hb-du)
    · refine ⟨3*(5*c+4*a-3*b)+4*s,?_⟩
      linear_combination 3*(5*hc+4*ha-3*hb-du)
    · refine ⟨5*c+4*a-3*b+2*s,?_⟩
      linear_combination 5*hc+4*ha-3*hb-du
    · refine ⟨2*(5*c+4*a-3*b)+s,?_⟩
      linear_combination 2*(5*hc+4*ha-3*hb-du)
  rcases hp with z|⟨g,z|z⟩
  · obtain ⟨t,u,v,q,dt,du,dv⟩ := first_five N blocked s x y h (by clear * - z; omega)
    obtain ⟨_,d⟩ := profiles t u v q
    have e : t%7=0 ∨ (v-3*t)%7=0 ∨ (v-5*t)%7=0 := by
      rcases d with d|⟨_,d|d⟩
      · exact .inl d.2.2.1
      · rcases d.2.2 with p|p
        · exact .inr (.inr p.2)
        · exact .inr p.2
      · rcases d.2.2 with p|p
        · exact .inr (.inr p.2)
        · exact .inr p.2
    exfalso
    obtain ⟨_,_,g,k,l⟩ := z
    apply l
    apply Int.emod_eq_zero_of_dvd
    obtain ⟨a,ha⟩ := Int.dvd_of_emod_eq_zero g
    obtain ⟨b,hb⟩ := Int.dvd_of_emod_eq_zero k
    rcases e with e|e|e <;> obtain ⟨c,hc⟩ := Int.dvd_of_emod_eq_zero e
    · refine ⟨-3*(5*c-a-2*b)+x,?_⟩
      linear_combination -3*(5*hc-ha-2*hb-dt)
    · refine ⟨3*(5*c-3*a+4*b)+4*x,?_⟩
      linear_combination 3*(5*hc-3*ha+4*hb-dv+3*dt)
    · refine ⟨5*c-a+8*b+2*x,?_⟩
      linear_combination 5*hc-ha+8*hb-dv+5*dt
  · rcases z with ⟨a,b,c|c⟩
    · exact .inl ⟨a,b,c⟩
    · exact (elim s x y h g a b c).elim
  · rcases z with ⟨a,b,c|c⟩
    · exact .inr ⟨a,b,c⟩
    · exact (elim s (-x) y (sign_x N s x y h) g a b c).elim

set_option maxHeartbeats 550000 in
private theorem mirror_closed (N : ℤ) (r5 : N%5=2 ∨ N%5=3) (r7 : N%7=1 ∨ N%7=2 ∨ N%7=4)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let A := fun (s x y : ℤ) =>
      (x-3*s)%5=0 ∧ (y-4*s)%5=0 ∧ (x-4*s)%7=0 ∧ (y-5*s)%7=0
    ∀ s x y, P s x y → A s x y →
      (∃ t u v : ℤ, P t u v ∧ A t u v ∧
        5*t=s+2*x+2*y ∧ 5*u=6*s+2*x-3*y ∧ 5*v=6*s-3*x+2*y) ∧
      (∃ u v : ℤ, P s u v ∧ A s u v ∧ 5*u= -4*x+3*y ∧ 5*v=3*x+4*y) := by
  intro P A s x y h r
  obtain ⟨a,b,c,d⟩ := r
  have f : s%7≠0 := by
    have z := (seven_cases N r5 r7 blocked s x y h).2
    rcases z with z|z
    · obtain ⟨_,_,g,_,k⟩ := z
      clear * - g k c
      omega
    · exact z.1
  have ok (t u v : ℤ) (g : P t u v) (n : t%7≠0) (l : (u-4*t)%7=0) : A t u v := by
    rcases signed_profile N r5 r7 blocked t u v g with m|m
    · exact m
    · have k := m.2.2.1
      exfalso
      clear * - k n l
      omega
  constructor
  · obtain ⟨t,u,v,q,ht,hu,hv⟩ := first_five N blocked s x y h (by clear * - a b; omega)
    exact ⟨t,u,v,q,ok t u v q (by clear * - f c d ht; omega) (by clear * - c d ht hu; omega),ht,hu,hv⟩
  · obtain ⟨t,u,v,q,ht,hu,hv⟩ := second_five N blocked s x y h (by clear * - a b; omega)
    obtain rfl : t=s := by clear * - ht; omega
    exact ⟨u,v,q,ok _ u v q f (by clear * - c d hu; omega),hu,hv⟩

/- In coordinates a=2s−x−y and b=3x−y, the two reflections
negate one coordinate and add 6a/5 or 2b/5 to the other.
Closure under both forces divisibility by five. Divide the
entire set by five and repeat. -/
private theorem two_mirrors (D : ℤ → ℤ → Prop)
    (step : ∀ a b : ℤ, D a b →
      (∃ d : ℤ, D (-a) d ∧ 5*d=5*b+6*a) ∧ (∃ e : ℤ, D e (-b) ∧ 5*e=5*a+2*b))
    (a b : ℤ) (h : D a b) : b=0 := by
  induction n : b.natAbs using Nat.strongRecOn generalizing D a b with
  | ind n ih =>
    by_cases z : b=0
    · exact z
    have divides (a b : ℤ) (h : D a b) : (5:ℤ)∣a ∧ (5:ℤ)∣b := by
      obtain ⟨⟨d,_,hd⟩,⟨e,_,he⟩⟩ := step a b h
      omega
    let E := fun u v : ℤ => D (5*u) (5*v)
    have he : ∀ a b : ℤ, E a b →
        (∃ d : ℤ, E (-a) d ∧ 5*d=5*b+6*a) ∧ (∃ e : ℤ, E e (-b) ∧ 5*e=5*a+2*b) := by
      intro a b h
      obtain ⟨⟨d,hd,cd⟩,⟨e,he,ce⟩⟩ := step (5*a) (5*b) h
      obtain ⟨d',rfl⟩ := (divides _ _ hd).2
      obtain ⟨e',rfl⟩ := (divides _ _ he).1
      exact ⟨⟨d',by unfold E; rw [mul_neg]; exact hd,by omega⟩,
        ⟨e',by unfold E; rw [mul_neg]; exact he,by omega⟩⟩
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := divides a b h
    have := ih v.natAbs (by omega) E he u v h rfl
    omega

private theorem no_block (N : ℤ) (r5 : N%5=2 ∨ N%5=3) (r7 : N%7=1 ∨ N%7=2 ∨ N%7=4)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → False := by
  intro P s x y h
  let A := fun (s x y : ℤ) =>
      (x-3*s)%5=0 ∧ (y-4*s)%5=0 ∧ (x-4*s)%7=0 ∧ (y-5*s)%7=0
  let D := fun a b : ℤ => ∃ s x y, P s x y ∧ A s x y ∧ a=2*s-x-y ∧ b=3*x-y
  have step : ∀ a b : ℤ, D a b →
      (∃ d : ℤ, D (-a) d ∧ 5*d=5*b+6*a) ∧ (∃ e : ℤ, D e (-b) ∧ 5*e=5*a+2*b) := by
    rintro _ _ ⟨s,x,y,p,q,rfl,rfl⟩
    obtain ⟨⟨t,u,v,h₁,h₂,dt,du,dv⟩,⟨i,j,h₃,h₄,di,dj⟩⟩ :=
      mirror_closed N r5 r7 blocked s x y p q
    exact ⟨⟨3*u-v,⟨t,u,v,h₁,h₂,by linarith only [dt,du,dv],rfl⟩,
        by linarith only [du,dv]⟩,
      ⟨2*s-i-j,⟨s,i,j,h₃,h₄,rfl,by linarith only [di,dj]⟩,
        by linarith only [di,dj]⟩⟩
  have bad (x : ℤ) (a : P s x y) (b : A s x y) : False := by
    have bw := two_mirrors D step _ _ ⟨s,x,y,a,b,rfl,rfl⟩
    have yn := a.2.2.2.2.1
    clear * - bw yn
    omega
  rcases signed_profile N r5 r7 blocked s x y h with a|a
  · exact bad x h a
  · exact bad (-x) (sign_x N s x y h) a

/-- When −3N is a nonzero square modulo both five and seven
the required sector contains a point. -/
theorem split_region (N : ℕ) (res : N%24=19)
    (h5 : N%5=2 ∨ N%5=3) (h7 : N%7=1 ∨ N%7=2 ∨ N%7=4) :
    ∃ t u v : ℤ, 0 < t ∧ 0 < v ∧ v < u ∧ u%3=0 ∧ v%3≠0 ∧ 3*t^2+u^2+v^2=(N:ℤ) := by
  have r5 : (N:ℤ)%5=2 ∨ (N:ℤ)%5=3 := by clear * - h5; omega
  have r7 : (N:ℤ)%7=1 ∨ (N:ℤ)%7=2 ∨ (N:ℤ)%7=4 := by clear * - h7; omega
  clear h5 h7
  by_contra empty
  have blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=(N:ℤ) → x < y → -y < x := by
    clear r5 r7
    intro s x y hx hy eq xy
    by_contra bad
    have odd := (seed_congruences s x y (by omega)).1
    apply empty
    refine ⟨s.natAbs,-x,y.natAbs,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [Int.natAbs_sq,neg_sq,Int.natAbs_sq,eq]
  obtain ⟨s,x,y,hs,hx,hy,h3,k3,he⟩ := signed_ternary N res
  have t := blocked s (-x) y (by omega) k3 (by rw [neg_sq,he]) (by omega)
  exact no_block (N:ℤ) r5 r7 blocked s x y
    ⟨hs,by omega,by omega,h3,k3,he⟩

/-! ## Five and seventeen

Suppose no point lies in the desired region. At five, keep track
of the sign of x so as to have four labels. At seventeen, a
finite table will force both available moves at five to follow
a short list of transitions. -/
private theorem five_sort (N : ℤ) (r5 : N%5=2 ∨ N%5=3)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let L := fun (i : ℕ) (s x y : ℤ) => P s x y ∧ s%5≠0 ∧
      ((i=0 ∧ x%5=0 ∧ y%5=0) ∨ (i=1 ∧ x%5=0 ∧ (y-2*s)%5=0) ∨
       (i=2 ∧ (x-s)%5=0 ∧ (y-3*s)%5=0) ∨ (i=3 ∧ (x-3*s)%5=0 ∧ (y-4*s)%5=0))
    ∀ s x y, P s x y →
      L 0 s x y ∨ L 1 s x y ∨ L 2 s x y ∨ L 2 s (-x) y ∨ L 3 s x y ∨ L 3 s (-x) y := by
  intro P L s x y h
  have h' : P s (-x) y := sign_x N s x y h
  have a := skip_five N blocked s x y h
  have b := skip_five N blocked s (-x) y h'
  obtain ⟨r,z⟩ := residue_5 N s x y r5 h.2.2.2.2.2
    (fun eq => a (by clear * - eq; omega)) (fun eq => b (by clear * - eq; omega))
  rcases z with z|z|z|z|z|z
  · exact .inr (.inl ⟨h,r,.inr (.inl ⟨rfl,z⟩)⟩)
  · exact .inl ⟨h,r,.inl ⟨rfl,z⟩⟩
  · exact .inr (.inr (.inl ⟨h,r,.inr (.inr (.inl ⟨rfl,z⟩))⟩))
  · exact .inr (.inr (.inr (.inl ⟨h',r,.inr (.inr (.inl ⟨rfl,z⟩))⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨h,r,.inr (.inr (.inr ⟨rfl,z⟩))⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨h',r,.inr (.inr (.inr ⟨rfl,z⟩))⟩))))

set_option maxHeartbeats 1100000 in
private theorem five_actions (N : ℤ) (r5 : N%5=2 ∨ N%5=3)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let L := fun (i : ℕ) (s x y : ℤ) => P s x y ∧ s%5≠0 ∧
      ((i=0 ∧ x%5=0 ∧ y%5=0) ∨ (i=1 ∧ x%5=0 ∧ (y-2*s)%5=0) ∨
       (i=2 ∧ (x-s)%5=0 ∧ (y-3*s)%5=0) ∨ (i=3 ∧ (x-3*s)%5=0 ∧ (y-4*s)%5=0))
    ∀ i s x y, L i s x y →
      i<4 ∧ (i<2 → L i s (-x) y) ∧
      (i≠1 → ∃ t u v : ℤ, (L 0 t u v ∨ L 2 t u v ∨ L 3 t u v) ∧
        5*t=5*s ∧ 5*u= -4*x+3*y ∧ 5*v=3*x+4*y) ∧
      (i≠0 → let b := if i=2 then -x else x
             ∃ t u v : ℤ, (L 1 t u v ∨ L 2 t (-u) v ∨ L 3 t u v) ∧
               5*t=s+2*b+2*y ∧ 5*u=6*s+2*b-3*y ∧ 5*v=6*s-3*b+2*y) := by
  rintro P L i s x y ⟨h,r,e⟩
  have h' : P s (-x) y := sign_x N s x y h
  refine ⟨by clear * - e; omega,?_,?_,?_⟩
  · intro hi
    rcases e with ⟨rfl,a,b⟩|⟨rfl,a,b⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩
    · exact ⟨h',r,.inl ⟨rfl,by omega,b⟩⟩
    · exact ⟨h',r,.inr (.inl ⟨rfl,by omega,b⟩)⟩
    · omega
    · omega
  · intro hi
    have k : 5 ∣ 4*x-3*y := by
      clear * - hi e
      rcases e with ⟨rfl,ha,hb⟩|⟨rfl,ha,hb⟩|⟨rfl,ha,hb⟩|⟨rfl,ha,hb⟩ <;> omega
    obtain ⟨t,u,v,p,a,b,c⟩ := second_five N blocked s x y h k
    refine ⟨t,u,v,?_,a,b,c⟩
    have d : (4*u-3*v)%5=0 := by
      rw [show 4*u-3*v= -5*x by clear * - b c; omega]
      omega
    clear * - N r5 blocked t u v d p
    rcases five_sort N r5 blocked t u v p with q|q|q|q|q|q
    · exact .inl q
    · obtain ⟨_,m,l⟩ := q
      clear * - d m l
      simp at l
      exfalso
      apply m
      omega
    · exact .inr (.inl q)
    · obtain ⟨_,m,l⟩ := q
      clear * - d m l
      simp at l
      exfalso
      apply m
      omega
    · exact .inr (.inr q)
    · obtain ⟨_,m,l⟩ := q
      clear * - d m l
      simp at l
      exfalso
      apply m
      omega
  · intro hi b
    have j : P s b y := by
      unfold b
      split
      · exact h'
      · exact h
    have k : 5 ∣ s+2*b+2*y := by
      clear * - hi e b
      unfold b
      rcases e with ⟨rfl,ha,hb⟩|⟨rfl,ha,hb⟩|⟨rfl,ha,hb⟩|⟨rfl,ha,hb⟩ <;> simp <;> omega
    obtain ⟨t,u,v,p,a,g,c⟩ := first_five N blocked s b y j k
    refine ⟨t,u,v,?_,a,g,c⟩
    have d : (t+2*u+2*v)%5=0 := by
      rw [show t+2*u+2*v=5*s by clear * - a g c; omega]
      omega
    clear * - N r5 blocked t u v d p
    rcases five_sort N r5 blocked t u v p with q|q|q|q|q|q
    · obtain ⟨_,m,l⟩ := q
      clear * - d m l
      simp at l
      exfalso
      apply m
      omega
    · exact .inl q
    · obtain ⟨_,m,l⟩ := q
      clear * - d m l
      simp at l
      exfalso
      apply m
      omega
    · exact .inr (.inl q)
    · exact .inr (.inr q)
    · obtain ⟨_,m,l⟩ := q
      clear * - d m l
      simp at l
      exfalso
      apply m
      omega

/- The inequalities for the two moves at five are homogeneous.
They apply with either sign of x. -/
private theorem five_walls (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let W := fun s x y : ℤ =>
      0 < s ∧ -y < x ∧ x < y ∧ (s+2*x-2*y)%5≠0 ∧ (s-2*x-2*y)%5≠0 ∧
      ((s+2*x+2*y)%5=0 → x+y<12*s) ∧ ((s-2*x+2*y)%5=0 → -x+y<12*s) ∧
      ((4*x-3*y)%5=0 → -7*x < y) ∧ ((-4*x-3*y)%5=0 → 7*x < y)
    ∀ s x y, P s x y → W s x y := by
  intro P W
  have half (s x y : ℤ) (p : P s x y) :
      (s+2*x-2*y)%5≠0 ∧ ((s+2*x+2*y)%5=0 → x+y<12*s) ∧
      ((4*x-3*y)%5=0 → -7*x < y) := by
    refine ⟨fun d => skip_five N blocked s x y p (by omega),?_,?_⟩
    · intro d
      obtain ⟨t,u,v,h,_,a,b⟩ := first_five N blocked s x y p (by omega)
      have := h.2.1
      omega
    · intro d
      obtain ⟨t,u,v,h,_,a,b⟩ := second_five N blocked s x y p (by omega)
      have := h.2.2.1
      omega
  intro s x y p
  obtain ⟨a,b,c⟩ := half s x y p
  obtain ⟨d,e,f⟩ := half s (-x) y (sign_x N s x y p)
  refine ⟨p.1,p.2.1,p.2.2.1,a,by omega,b,?_,c,?_⟩
  · intro h
    exact e (by omega)
  · intro h
    have := f (by omega)
    omega

private theorem image_walls (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let W := fun s x y : ℤ =>
      0 < s ∧ -y < x ∧ x < y ∧ (s+2*x-2*y)%5≠0 ∧ (s-2*x-2*y)%5≠0 ∧
      ((s+2*x+2*y)%5=0 → x+y<12*s) ∧ ((s-2*x+2*y)%5=0 → -x+y<12*s) ∧
      ((4*x-3*y)%5=0 → -7*x < y) ∧ ((-4*x-3*y)%5=0 → 7*x < y)
    ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N →
      W (17*s) (17*x) (17*y) ∨ W (17*s) (17*x) (-(17*y)) ∨
      W (-(17*s)) (17*x) (17*y) ∨ W (-(17*s)) (17*x) (-(17*y)) := by
  intro W
  have pos (s x y : ℤ) (hs : 0 < s) (hy : 0 < y) (a : x%3=0) (b : y%3≠0)
      (eq : 3*s^2+x^2+y^2=N) : W (17*s) (17*x) (17*y) := by
    have low : -y < x := by
      by_cases h : x < y
      · exact blocked s x y a b eq h
      · omega
    have high := blocked s (-x) y (by omega) b (by rw [neg_sq,eq]) (by omega)
    obtain ⟨_,_,_,d,e,f,g,h,k⟩ :=
      five_walls N blocked s x y ⟨hs,low,by omega,a,b,eq⟩
    refine ⟨by omega,by omega,by omega,?_,?_,?_,?_,?_,?_⟩
    · clear * - d; omega
    · clear * - e; omega
    · clear * - f; intro q; have := f (by omega); omega
    · clear * - g; intro q; have := g (by omega); omega
    · clear * - h; intro q; have := h (by omega); omega
    · clear * - k; intro q; have := k (by omega); omega
  intro s x y a b eq
  have odd := (seed_congruences s x y (by omega)).1
  rcases lt_or_ge 0 s with hs|hs <;> rcases lt_or_ge 0 y with hy|hy
  · exact .inl (pos s x y hs hy a b eq)
  · right; left
    rw [← mul_neg]
    exact pos s x (-y) hs (by omega) a (by omega) (by rw [neg_sq,eq])
  · right; right; left
    rw [← mul_neg]
    exact pos (-s) x y (by omega) hy a b (by rw [neg_sq,eq])
  · right; right; right
    rw [← mul_neg,← mul_neg]
    exact pos (-s) x (-y) (by omega) (by omega) a (by omega) (by rw [neg_sq,neg_sq,eq])

/- Each line modulo seventeen makes the corresponding orthogonal
map integral. Apply the walls at five to its image. -/

private theorem image17_0 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let W := fun s x y : ℤ =>
      0 < s ∧ -y < x ∧ x < y ∧ (s+2*x-2*y)%5≠0 ∧ (s-2*x-2*y)%5≠0 ∧
      ((s+2*x+2*y)%5=0 → x+y<12*s) ∧ ((s-2*x+2*y)%5=0 → -x+y<12*s) ∧
      ((4*x-3*y)%5=0 → -7*x < y) ∧ ((-4*x-3*y)%5=0 → 7*x < y)
    ∀ s x y, P s x y → (x+4*y)%17=0 →
      W (17*s) (8*x+15*y) (15*x-8*y) ∨ W (17*s) (8*x+15*y) (-(15*x-8*y)) ∨
      W (-(17*s)) (8*x+15*y) (15*x-8*y) ∨ W (-(17*s)) (8*x+15*y) (-(15*x-8*y)) := by
  rintro P W s x y ⟨_,_,_,hx,hy,eq⟩ l
  obtain ⟨t,dt⟩ : (17:ℤ) ∣ (17*s) := by omega
  obtain ⟨u,du⟩ : (17:ℤ) ∣ (8*x+15*y) := by omega
  obtain ⟨v,dv⟩ : (17:ℤ) ∣ (15*x-8*y) := by omega
  have z : 3*t^2+u^2+v^2=N := by
    linarith only [congrArg (fun z : ℤ => z^2) dt,congrArg (fun z : ℤ => z^2) du,congrArg (fun z : ℤ => z^2) dv,eq]
  have q := image_walls N blocked res t u v (by omega) (by omega) z
  rw [← dt,← du,← dv] at q
  exact q

private theorem image17_2 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let W := fun s x y : ℤ =>
      0 < s ∧ -y < x ∧ x < y ∧ (s+2*x-2*y)%5≠0 ∧ (s-2*x-2*y)%5≠0 ∧
      ((s+2*x+2*y)%5=0 → x+y<12*s) ∧ ((s-2*x+2*y)%5=0 → -x+y<12*s) ∧
      ((4*x-3*y)%5=0 → -7*x < y) ∧ ((-4*x-3*y)%5=0 → 7*x < y)
    ∀ s x y, P s x y → (s+3*x+6*y)%17=0 →
      W (7*s+4*x+8*y) (24*s+4*x-9*y) (12*s-15*x+4*y) ∨ W (7*s+4*x+8*y) (24*s+4*x-9*y) (-(12*s-15*x+4*y)) ∨
      W (-(7*s+4*x+8*y)) (24*s+4*x-9*y) (12*s-15*x+4*y) ∨ W (-(7*s+4*x+8*y)) (24*s+4*x-9*y) (-(12*s-15*x+4*y)) := by
  rintro P W s x y ⟨_,_,_,hx,hy,eq⟩ l
  obtain ⟨t,dt⟩ : (17:ℤ) ∣ (7*s+4*x+8*y) := by omega
  obtain ⟨u,du⟩ : (17:ℤ) ∣ (24*s+4*x-9*y) := by omega
  obtain ⟨v,dv⟩ : (17:ℤ) ∣ (12*s-15*x+4*y) := by omega
  have z : 3*t^2+u^2+v^2=N := by
    linarith only [congrArg (fun z : ℤ => z^2) dt,congrArg (fun z : ℤ => z^2) du,congrArg (fun z : ℤ => z^2) dv,eq]
  have q := image_walls N blocked res t u v (by omega) (by omega) z
  rw [← dt,← du,← dv] at q
  exact q

private theorem image17_3 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let W := fun s x y : ℤ =>
      0 < s ∧ -y < x ∧ x < y ∧ (s+2*x-2*y)%5≠0 ∧ (s-2*x-2*y)%5≠0 ∧
      ((s+2*x+2*y)%5=0 → x+y<12*s) ∧ ((s-2*x+2*y)%5=0 → -x+y<12*s) ∧
      ((4*x-3*y)%5=0 → -7*x < y) ∧ ((-4*x-3*y)%5=0 → 7*x < y)
    ∀ s x y, P s x y → (s+3*x+11*y)%17=0 →
      W (7*s+4*x-8*y) (24*s+4*x+9*y) (12*s-15*x-4*y) ∨ W (7*s+4*x-8*y) (24*s+4*x+9*y) (-(12*s-15*x-4*y)) ∨
      W (-(7*s+4*x-8*y)) (24*s+4*x+9*y) (12*s-15*x-4*y) ∨ W (-(7*s+4*x-8*y)) (24*s+4*x+9*y) (-(12*s-15*x-4*y)) := by
  rintro P W s x y ⟨_,_,_,hx,hy,eq⟩ l
  obtain ⟨t,dt⟩ : (17:ℤ) ∣ (7*s+4*x-8*y) := by omega
  obtain ⟨u,du⟩ : (17:ℤ) ∣ (24*s+4*x+9*y) := by omega
  obtain ⟨v,dv⟩ : (17:ℤ) ∣ (12*s-15*x-4*y) := by omega
  have z : 3*t^2+u^2+v^2=N := by
    linarith only [congrArg (fun z : ℤ => z^2) dt,congrArg (fun z : ℤ => z^2) du,congrArg (fun z : ℤ => z^2) dv,eq]
  have q := image_walls N blocked res t u v (by omega) (by omega) z
  rw [← dt,← du,← dv] at q
  exact q

private theorem image17_4 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let W := fun s x y : ℤ =>
      0 < s ∧ -y < x ∧ x < y ∧ (s+2*x-2*y)%5≠0 ∧ (s-2*x-2*y)%5≠0 ∧
      ((s+2*x+2*y)%5=0 → x+y<12*s) ∧ ((s-2*x+2*y)%5=0 → -x+y<12*s) ∧
      ((4*x-3*y)%5=0 → -7*x < y) ∧ ((-4*x-3*y)%5=0 → 7*x < y)
    ∀ s x y, P s x y → (s+6*x+3*y)%17=0 →
      W (7*s+8*x+4*y) (12*s+4*x-15*y) (24*s-9*x+4*y) ∨ W (7*s+8*x+4*y) (12*s+4*x-15*y) (-(24*s-9*x+4*y)) ∨
      W (-(7*s+8*x+4*y)) (12*s+4*x-15*y) (24*s-9*x+4*y) ∨ W (-(7*s+8*x+4*y)) (12*s+4*x-15*y) (-(24*s-9*x+4*y)) := by
  rintro P W s x y ⟨_,_,_,hx,hy,eq⟩ l
  obtain ⟨t,dt⟩ : (17:ℤ) ∣ (7*s+8*x+4*y) := by omega
  obtain ⟨u,du⟩ : (17:ℤ) ∣ (12*s+4*x-15*y) := by omega
  obtain ⟨v,dv⟩ : (17:ℤ) ∣ (24*s-9*x+4*y) := by omega
  have z : 3*t^2+u^2+v^2=N := by
    linarith only [congrArg (fun z : ℤ => z^2) dt,congrArg (fun z : ℤ => z^2) du,congrArg (fun z : ℤ => z^2) dv,eq]
  have q := image_walls N blocked res t u v (by omega) (by omega) z
  rw [← dt,← du,← dv] at q
  exact q

private theorem image17_5 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let W := fun s x y : ℤ =>
      0 < s ∧ -y < x ∧ x < y ∧ (s+2*x-2*y)%5≠0 ∧ (s-2*x-2*y)%5≠0 ∧
      ((s+2*x+2*y)%5=0 → x+y<12*s) ∧ ((s-2*x+2*y)%5=0 → -x+y<12*s) ∧
      ((4*x-3*y)%5=0 → -7*x < y) ∧ ((-4*x-3*y)%5=0 → 7*x < y)
    ∀ s x y, P s x y → (s+6*x+14*y)%17=0 →
      W (7*s+8*x-4*y) (12*s+4*x+15*y) (24*s-9*x-4*y) ∨ W (7*s+8*x-4*y) (12*s+4*x+15*y) (-(24*s-9*x-4*y)) ∨
      W (-(7*s+8*x-4*y)) (12*s+4*x+15*y) (24*s-9*x-4*y) ∨ W (-(7*s+8*x-4*y)) (12*s+4*x+15*y) (-(24*s-9*x-4*y)) := by
  rintro P W s x y ⟨_,_,_,hx,hy,eq⟩ l
  obtain ⟨t,dt⟩ : (17:ℤ) ∣ (7*s+8*x-4*y) := by omega
  obtain ⟨u,du⟩ : (17:ℤ) ∣ (12*s+4*x+15*y) := by omega
  obtain ⟨v,dv⟩ : (17:ℤ) ∣ (24*s-9*x-4*y) := by omega
  have z : 3*t^2+u^2+v^2=N := by
    linarith only [congrArg (fun z : ℤ => z^2) dt,congrArg (fun z : ℤ => z^2) du,congrArg (fun z : ℤ => z^2) dv,eq]
  have q := image_walls N blocked res t u v (by omega) (by omega) z
  rw [← dt,← du,← dv] at q
  exact q

private theorem image17_8 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let W := fun s x y : ℤ =>
      0 < s ∧ -y < x ∧ x < y ∧ (s+2*x-2*y)%5≠0 ∧ (s-2*x-2*y)%5≠0 ∧
      ((s+2*x+2*y)%5=0 → x+y<12*s) ∧ ((s-2*x+2*y)%5=0 → -x+y<12*s) ∧
      ((4*x-3*y)%5=0 → -7*x < y) ∧ ((-4*x-3*y)%5=0 → 7*x < y)
    ∀ s x y, P s x y → (s+8*x+7*y)%17=0 →
      W (13*s+2*x+6*y) (6*s+14*x-9*y) (18*s-9*x-10*y) ∨ W (13*s+2*x+6*y) (6*s+14*x-9*y) (-(18*s-9*x-10*y)) ∨
      W (-(13*s+2*x+6*y)) (6*s+14*x-9*y) (18*s-9*x-10*y) ∨ W (-(13*s+2*x+6*y)) (6*s+14*x-9*y) (-(18*s-9*x-10*y)) := by
  rintro P W s x y ⟨_,_,_,hx,hy,eq⟩ l
  obtain ⟨t,dt⟩ : (17:ℤ) ∣ (13*s+2*x+6*y) := by omega
  obtain ⟨u,du⟩ : (17:ℤ) ∣ (6*s+14*x-9*y) := by omega
  obtain ⟨v,dv⟩ : (17:ℤ) ∣ (18*s-9*x-10*y) := by omega
  have z : 3*t^2+u^2+v^2=N := by
    linarith only [congrArg (fun z : ℤ => z^2) dt,congrArg (fun z : ℤ => z^2) du,congrArg (fun z : ℤ => z^2) dv,eq]
  have q := image_walls N blocked res t u v (by omega) (by omega) z
  rw [← dt,← du,← dv] at q
  exact q

private theorem image17_9 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let W := fun s x y : ℤ =>
      0 < s ∧ -y < x ∧ x < y ∧ (s+2*x-2*y)%5≠0 ∧ (s-2*x-2*y)%5≠0 ∧
      ((s+2*x+2*y)%5=0 → x+y<12*s) ∧ ((s-2*x+2*y)%5=0 → -x+y<12*s) ∧
      ((4*x-3*y)%5=0 → -7*x < y) ∧ ((-4*x-3*y)%5=0 → 7*x < y)
    ∀ s x y, P s x y → (s+8*x+10*y)%17=0 →
      W (13*s+2*x-6*y) (6*s+14*x+9*y) (18*s-9*x+10*y) ∨ W (13*s+2*x-6*y) (6*s+14*x+9*y) (-(18*s-9*x+10*y)) ∨
      W (-(13*s+2*x-6*y)) (6*s+14*x+9*y) (18*s-9*x+10*y) ∨ W (-(13*s+2*x-6*y)) (6*s+14*x+9*y) (-(18*s-9*x+10*y)) := by
  rintro P W s x y ⟨_,_,_,hx,hy,eq⟩ l
  obtain ⟨t,dt⟩ : (17:ℤ) ∣ (13*s+2*x-6*y) := by omega
  obtain ⟨u,du⟩ : (17:ℤ) ∣ (6*s+14*x+9*y) := by omega
  obtain ⟨v,dv⟩ : (17:ℤ) ∣ (18*s-9*x+10*y) := by omega
  have z : 3*t^2+u^2+v^2=N := by
    linarith only [congrArg (fun z : ℤ => z^2) dt,congrArg (fun z : ℤ => z^2) du,congrArg (fun z : ℤ => z^2) dv,eq]
  have q := image_walls N blocked res t u v (by omega) (by omega) z
  rw [← dt,← du,← dv] at q
  exact q

private theorem image17_12 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let W := fun s x y : ℤ =>
      0 < s ∧ -y < x ∧ x < y ∧ (s+2*x-2*y)%5≠0 ∧ (s-2*x-2*y)%5≠0 ∧
      ((s+2*x+2*y)%5=0 → x+y<12*s) ∧ ((s-2*x+2*y)%5=0 → -x+y<12*s) ∧
      ((4*x-3*y)%5=0 → -7*x < y) ∧ ((-4*x-3*y)%5=0 → 7*x < y)
    ∀ s x y, P s x y → (s+10*x+8*y)%17=0 →
      W (13*s-6*x+2*y) (18*s+10*x-9*y) (6*s+9*x+14*y) ∨ W (13*s-6*x+2*y) (18*s+10*x-9*y) (-(6*s+9*x+14*y)) ∨
      W (-(13*s-6*x+2*y)) (18*s+10*x-9*y) (6*s+9*x+14*y) ∨ W (-(13*s-6*x+2*y)) (18*s+10*x-9*y) (-(6*s+9*x+14*y)) := by
  rintro P W s x y ⟨_,_,_,hx,hy,eq⟩ l
  obtain ⟨t,dt⟩ : (17:ℤ) ∣ (13*s-6*x+2*y) := by omega
  obtain ⟨u,du⟩ : (17:ℤ) ∣ (18*s+10*x-9*y) := by omega
  obtain ⟨v,dv⟩ : (17:ℤ) ∣ (6*s+9*x+14*y) := by omega
  have z : 3*t^2+u^2+v^2=N := by
    linarith only [congrArg (fun z : ℤ => z^2) dt,congrArg (fun z : ℤ => z^2) du,congrArg (fun z : ℤ => z^2) dv,eq]
  have q := image_walls N blocked res t u v (by omega) (by omega) z
  rw [← dt,← du,← dv] at q
  exact q

private theorem image17_14 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let W := fun s x y : ℤ =>
      0 < s ∧ -y < x ∧ x < y ∧ (s+2*x-2*y)%5≠0 ∧ (s-2*x-2*y)%5≠0 ∧
      ((s+2*x+2*y)%5=0 → x+y<12*s) ∧ ((s-2*x+2*y)%5=0 → -x+y<12*s) ∧
      ((4*x-3*y)%5=0 → -7*x < y) ∧ ((-4*x-3*y)%5=0 → 7*x < y)
    ∀ s x y, P s x y → (s+11*x+3*y)%17=0 →
      W (7*s-8*x+4*y) (12*s-4*x-15*y) (24*s+9*x+4*y) ∨ W (7*s-8*x+4*y) (12*s-4*x-15*y) (-(24*s+9*x+4*y)) ∨
      W (-(7*s-8*x+4*y)) (12*s-4*x-15*y) (24*s+9*x+4*y) ∨ W (-(7*s-8*x+4*y)) (12*s-4*x-15*y) (-(24*s+9*x+4*y)) := by
  rintro P W s x y ⟨_,_,_,hx,hy,eq⟩ l
  obtain ⟨t,dt⟩ : (17:ℤ) ∣ (7*s-8*x+4*y) := by omega
  obtain ⟨u,du⟩ : (17:ℤ) ∣ (12*s-4*x-15*y) := by omega
  obtain ⟨v,dv⟩ : (17:ℤ) ∣ (24*s+9*x+4*y) := by omega
  have z : 3*t^2+u^2+v^2=N := by
    linarith only [congrArg (fun z : ℤ => z^2) dt,congrArg (fun z : ℤ => z^2) du,congrArg (fun z : ℤ => z^2) dv,eq]
  have q := image_walls N blocked res t u v (by omega) (by omega) z
  rw [← dt,← du,← dv] at q
  exact q

private theorem image17_17 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let W := fun s x y : ℤ =>
      0 < s ∧ -y < x ∧ x < y ∧ (s+2*x-2*y)%5≠0 ∧ (s-2*x-2*y)%5≠0 ∧
      ((s+2*x+2*y)%5=0 → x+y<12*s) ∧ ((s-2*x+2*y)%5=0 → -x+y<12*s) ∧
      ((4*x-3*y)%5=0 → -7*x < y) ∧ ((-4*x-3*y)%5=0 → 7*x < y)
    ∀ s x y, P s x y → (s+14*x+11*y)%17=0 →
      W (7*s-4*x-8*y) (24*s-4*x+9*y) (12*s+15*x-4*y) ∨ W (7*s-4*x-8*y) (24*s-4*x+9*y) (-(12*s+15*x-4*y)) ∨
      W (-(7*s-4*x-8*y)) (24*s-4*x+9*y) (12*s+15*x-4*y) ∨ W (-(7*s-4*x-8*y)) (24*s-4*x+9*y) (-(12*s+15*x-4*y)) := by
  rintro P W s x y ⟨_,_,_,hx,hy,eq⟩ l
  obtain ⟨t,dt⟩ : (17:ℤ) ∣ (7*s-4*x-8*y) := by omega
  obtain ⟨u,du⟩ : (17:ℤ) ∣ (24*s-4*x+9*y) := by omega
  obtain ⟨v,dv⟩ : (17:ℤ) ∣ (12*s+15*x-4*y) := by omega
  have z : 3*t^2+u^2+v^2=N := by
    linarith only [congrArg (fun z : ℤ => z^2) dt,congrArg (fun z : ℤ => z^2) du,congrArg (fun z : ℤ => z^2) dv,eq]
  have q := image_walls N blocked res t u v (by omega) (by omega) z
  rw [← dt,← du,← dv] at q
  exact q

/- The source label and the walls rule out these lines.
The last test uses two different images together. -/

private theorem cut17_0_0 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → x%5=0 → y%5=0 →
      (x+4*y)%17≠0 := by
  rintro P s x y p hx hy l1
  obtain ⟨a0,b0,c0,d0,e0,f0,g0,h0,i0⟩ := five_walls N blocked s x y p
  have z1 := image17_0 N blocked res s x y p l1
  rcases z1 with ⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩
  · clear * - b0 c0 c1
    omega
  · have li1 := i1 (by clear * - hx hy; omega)
    clear * - b0 c0 li1
    omega
  · clear * - a0 b0 a1
    omega
  · clear * - a0 b0 a1
    omega

private theorem cut17_0_3 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → x%5=0 → y%5=0 →
      (s+3*x+11*y)%17≠0 := by
  rintro P s x y p hx hy l1
  obtain ⟨a0,b0,c0,d0,e0,f0,g0,h0,i0⟩ := five_walls N blocked s x y p
  have z1 := image17_3 N blocked res s x y p l1
  rcases z1 with ⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩
  · apply e1
    clear * - hx hy
    omega
  · clear * - a0 c0 a1 c1
    omega
  · have lh0 := h0 (by clear * - hx hy; omega)
    clear * - a0 b0 lh0 c1
    omega
  · apply d1
    clear * - hx hy
    omega

private theorem cut17_0_4 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → x%5=0 → y%5=0 →
      (s+6*x+3*y)%17≠0 := by
  rintro P s x y p hx hy l1
  obtain ⟨a0,b0,c0,d0,e0,f0,g0,h0,i0⟩ := five_walls N blocked s x y p
  have z1 := image17_4 N blocked res s x y p l1
  rcases z1 with ⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩
  · apply e1
    clear * - hx hy
    omega
  · clear * - a0 b0 c0 b1
    omega
  · have lh0 := h0 (by clear * - hx hy; omega)
    clear * - a0 b0 lh0 a1
    omega
  · apply d1
    clear * - hx hy
    omega

private theorem cut17_1_2 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → x%5=0 → (y-2*s)%5=0 →
      (s+3*x+6*y)%17≠0 := by
  rintro P s x y p hx hy l1
  obtain ⟨a0,b0,c0,d0,e0,f0,g0,h0,i0⟩ := five_walls N blocked s x y p
  have z1 := image17_2 N blocked res s x y p l1
  rcases z1 with ⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩
  · apply d1
    clear * - hx hy
    omega
  · apply d1
    clear * - hx hy
    omega
  · apply e1
    clear * - hx hy
    omega
  · apply e1
    clear * - hx hy
    omega

private theorem cut17_2_0 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → (x-s)%5=0 → (y-3*s)%5=0 →
      (x+4*y)%17≠0 := by
  rintro P s x y p hx hy l1
  obtain ⟨a0,b0,c0,d0,e0,f0,g0,h0,i0⟩ := five_walls N blocked s x y p
  have z1 := image17_0 N blocked res s x y p l1
  rcases z1 with ⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩
  · clear * - b0 c0 c1
    omega
  · apply d1
    clear * - hx hy
    omega
  · apply e1
    clear * - hx hy
    omega
  · clear * - a0 b0 a1
    omega

private theorem cut17_2_2 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → (x-s)%5=0 → (y-3*s)%5=0 →
      (s+3*x+6*y)%17≠0 := by
  rintro P s x y p hx hy l1
  obtain ⟨a0,b0,c0,d0,e0,f0,g0,h0,i0⟩ := five_walls N blocked s x y p
  have z1 := image17_2 N blocked res s x y p l1
  rcases z1 with ⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩
  · apply e1
    clear * - hx hy
    omega
  · apply d1
    clear * - hx hy
    omega
  · apply e1
    clear * - hx hy
    omega
  · apply d1
    clear * - hx hy
    omega

private theorem cut17_2_3 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → (x-s)%5=0 → (y-3*s)%5=0 →
      (s+3*x+11*y)%17≠0 := by
  rintro P s x y p hx hy l1
  obtain ⟨a0,b0,c0,d0,e0,f0,g0,h0,i0⟩ := five_walls N blocked s x y p
  have z1 := image17_3 N blocked res s x y p l1
  rcases z1 with ⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩
  · clear * - a0 b0 a1 c1
    omega
  · clear * - a0 c0 a1 c1
    omega
  · have li1 := i1 (by clear * - hx hy; omega)
    clear * - a0 b0 c0 li1
    omega
  · have li1 := i1 (by clear * - hx hy; omega)
    clear * - a0 b0 c0 li1
    omega

private theorem cut17_2_4 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → (x-s)%5=0 → (y-3*s)%5=0 →
      (s+6*x+3*y)%17≠0 := by
  rintro P s x y p hx hy l1
  obtain ⟨a0,b0,c0,d0,e0,f0,g0,h0,i0⟩ := five_walls N blocked s x y p
  have z1 := image17_4 N blocked res s x y p l1
  rcases z1 with ⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩
  · apply d1
    clear * - hx hy
    omega
  · clear * - a0 b0 c0 b1
    omega
  · have lg1 := g1 (by clear * - hx hy; omega)
    clear * - b0 b1 lg1
    omega
  · apply e1
    clear * - hx hy
    omega

private theorem cut17_2_5 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → (x-s)%5=0 → (y-3*s)%5=0 →
      (s+6*x+14*y)%17≠0 := by
  rintro P s x y p hx hy l1
  obtain ⟨a0,b0,c0,d0,e0,f0,g0,h0,i0⟩ := five_walls N blocked s x y p
  have z1 := image17_5 N blocked res s x y p l1
  rcases z1 with ⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩
  · apply e1
    clear * - hx hy
    omega
  · clear * - a0 b0 c0 c1
    omega
  · have lh0 := h0 (by clear * - hx hy; omega)
    clear * - a0 lh0 a1 c1
    omega
  · apply d1
    clear * - hx hy
    omega

private theorem cut17_3_9 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → (x-3*s)%5=0 → (y-4*s)%5=0 →
      (s+8*x+10*y)%17≠0 := by
  rintro P s x y p hx hy l1
  obtain ⟨a0,b0,c0,d0,e0,f0,g0,h0,i0⟩ := five_walls N blocked s x y p
  have z1 := image17_9 N blocked res s x y p l1
  rcases z1 with ⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩
  · apply e1
    clear * - hx hy
    omega
  · apply d1
    clear * - hx hy
    omega
  · apply e1
    clear * - hx hy
    omega
  · apply d1
    clear * - hx hy
    omega

private theorem cut17_3_14 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → (x-3*s)%5=0 → (y-4*s)%5=0 →
      (s+11*x+3*y)%17≠0 := by
  rintro P s x y p hx hy l1
  obtain ⟨a0,b0,c0,d0,e0,f0,g0,h0,i0⟩ := five_walls N blocked s x y p
  have z1 := image17_14 N blocked res s x y p l1
  rcases z1 with ⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩
  · apply d1
    clear * - hx hy
    omega
  · clear * - a0 b0 c0 b1
    omega
  · have lg1 := g1 (by clear * - hx hy; omega)
    clear * - c0 b1 lg1
    omega
  · apply d1
    clear * - hx hy
    omega

private theorem cut17_3_17 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → (x-3*s)%5=0 → (y-4*s)%5=0 →
      (s+14*x+11*y)%17≠0 := by
  rintro P s x y p hx hy l1
  obtain ⟨a0,b0,c0,d0,e0,f0,g0,h0,i0⟩ := five_walls N blocked s x y p
  have z1 := image17_17 N blocked res s x y p l1
  rcases z1 with ⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩
  · apply e1
    clear * - hx hy
    omega
  · clear * - a0 b0 a1 c1
    omega
  · have li1 := i1 (by clear * - hx hy; omega)
    clear * - a0 b0 c0 li1
    omega
  · apply d1
    clear * - hx hy
    omega

private theorem cut17_2_8 (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → (x-s)%5=0 → (y-3*s)%5=0 →
      ¬((s+8*x+7*y)%17=0 ∧ (s+10*x+8*y)%17=0) := by
  rintro P s x y p hx hy ⟨l1,l2⟩
  obtain ⟨a0,b0,c0,d0,e0,f0,g0,h0,i0⟩ := five_walls N blocked s x y p
  have z1 := image17_8 N blocked res s x y p l1
  have z2 := image17_12 N blocked res s x y p l2
  rcases z1 with ⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩|⟨a1,b1,c1,d1,e1,f1,g1,h1,i1⟩ <;>
    rcases z2 with ⟨a2,b2,c2,d2,e2,f2,g2,h2,i2⟩|⟨a2,b2,c2,d2,e2,f2,g2,h2,i2⟩|⟨a2,b2,c2,d2,e2,f2,g2,h2,i2⟩|⟨a2,b2,c2,d2,e2,f2,g2,h2,i2⟩
  · have lh0 := h0 (by clear * - hx hy; omega)
    have li2 := i2 (by clear * - hx hy; omega)
    clear * - a0 lh0 b1 li2
    omega
  · apply e2
    clear * - hx hy
    omega
  · apply d2
    clear * - hx hy
    omega
  · clear * - a0 b0 b1 c2
    omega
  · apply e1
    clear * - hx hy
    omega
  · apply e1
    clear * - hx hy
    omega
  · apply e1
    clear * - hx hy
    omega
  · apply e1
    clear * - hx hy
    omega
  · apply d1
    clear * - hx hy
    omega
  · apply d1
    clear * - hx hy
    omega
  · apply d1
    clear * - hx hy
    omega
  · apply d1
    clear * - hx hy
    omega
  · clear * - a0 b0 c0 a1
    omega
  · apply e2
    clear * - hx hy
    omega
  · apply d2
    clear * - hx hy
    omega
  · clear * - a0 b0 c0 a1
    omega

private theorem seventeen_allowed (N : ℤ)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x) (res : N%8=3) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let L := fun (i : ℕ) (s x y : ℤ) => P s x y ∧ s%5≠0 ∧
      ((i=0 ∧ x%5=0 ∧ y%5=0) ∨ (i=1 ∧ x%5=0 ∧ (y-2*s)%5=0) ∨
       (i=2 ∧ (x-s)%5=0 ∧ (y-3*s)%5=0) ∨ (i=3 ∧ (x-3*s)%5=0 ∧ (y-4*s)%5=0))
    let allowed := fun (i : ℕ) (s x y : ℤ) =>
      (i=0 → (x+4*y)%17≠0 ∧ (s+3*x+11*y)%17≠0 ∧ (s+6*x+3*y)%17≠0) ∧
      (i=1 → (s+3*x+6*y)%17≠0) ∧
      (i=2 → (x+4*y)%17≠0 ∧ (s+3*x+6*y)%17≠0 ∧ (s+3*x+11*y)%17≠0 ∧
        (s+6*x+3*y)%17≠0 ∧ (s+6*x+14*y)%17≠0 ∧ ¬((s+8*x+7*y)%17=0 ∧ (s+10*x+8*y)%17=0)) ∧
      (i=3 → (s+8*x+10*y)%17≠0 ∧ (s+11*x+3*y)%17≠0 ∧ (s+14*x+11*y)%17≠0)
    ∀ i s x y, L i s x y → allowed i s x y := by
  rintro P L allowed i s x y ⟨p,_,⟨rfl,a,b⟩|⟨rfl,a,b⟩|⟨rfl,a,b⟩|⟨rfl,a,b⟩⟩
  · refine ⟨fun _ => ?_,by simp,by simp,by simp⟩
    exact ⟨cut17_0_0 N blocked res s x y p a b,cut17_0_3 N blocked res s x y p a b,
      cut17_0_4 N blocked res s x y p a b⟩
  · refine ⟨by simp,fun _ => ?_,by simp,by simp⟩
    exact cut17_1_2 N blocked res s x y p a b
  · refine ⟨by simp,by simp,fun _ => ⟨?_,?_,?_,?_,?_,?_⟩,by simp⟩
    · exact cut17_2_0 N blocked res s x y p a b
    · exact cut17_2_2 N blocked res s x y p a b
    · exact cut17_2_3 N blocked res s x y p a b
    · exact cut17_2_4 N blocked res s x y p a b
    · exact cut17_2_5 N blocked res s x y p a b
    · exact cut17_2_8 N blocked res s x y p a b
  · exact ⟨by simp,by simp,by simp,fun _ => ⟨cut17_3_9 N blocked res s x y p a b,
      cut17_3_14 N blocked res s x y p a b,cut17_3_17 N blocked res s x y p a b⟩⟩

/- Scale the three residues so that their norm is 14 modulo 17.
A label from 0 to 3 records the residue condition at five. The
positive entries of R decrease along a forced move, so only the
entries with rank zero survive. Each entry uses five bits. -/
set_option synthInstance.maxSize 7000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
private theorem seventeen_induct (P : ℕ → ZMod 17 → ZMod 17 → ZMod 17 → Prop) :
  let ok := fun (i : ℕ) (a b c : ZMod 17) =>
    (i=0 → b+4*c≠0 ∧ a+3*b+11*c≠0 ∧ a+6*b+3*c≠0) ∧
    (i=1 → a+3*b+6*c≠0) ∧
    (i=2 → b+4*c≠0 ∧ a+3*b+6*c≠0 ∧ a+3*b+11*c≠0 ∧
      a+6*b+3*c≠0 ∧ a+6*b+14*c≠0 ∧ ¬(a+8*b+7*c=0 ∧ a+10*b+8*c=0)) ∧
    (i=3 → a+8*b+10*c≠0 ∧ a+11*b+3*c≠0 ∧ a+14*b+11*c≠0)
  let out := fun (i : ℕ) (a b c : ZMod 17) =>
    (i=0 → b=0 ∧ c=5*a) ∧
    (i=1 → b=0 ∧ (c=2*a ∨ c=6*a)) ∧
    (i=2 → False) ∧
    (i=3 → (b=3*a ∧ c=4*a) ∨ (b=9*a ∧ c=10*a))
  (∀ i a b c, P i a b c →
    i<4 ∧ 3*a^2+b^2+c^2=14 ∧ ok i a b c ∧
    (i<2 → P i a (-b) c) ∧
    (i≠1 → let u := 7*(-4*b+3*c)
           let v := 7*(3*b+4*c)
           P 0 a u v ∨ P 2 a u v ∨ P 3 a u v) ∧
    (i≠0 → let x := if i=2 then -b else b
           let t := 7*(a+2*x+2*c)
           let u := 7*(6*a+2*x-3*c)
           let v := 7*(6*a-3*x+2*c)
           P 1 t u v ∨ P 2 t (-u) v ∨ P 3 t u v)) →
    ∀ i a b c, P i a b c → out i a b c := by
  intro ok out h
  let W : ℕ := 31113715565540776025763058579346994838252114640104921266932603674244235154547256236335682213891775336742670075578902624584580301153950806153180479179520501956003343183744686515655812960750841814293634290914098054040218779159427512455679208355076635253382326054207719780399771331473674146417735245669436419941884444608233475328525709465167450147194735022434206141503990444884014214265993048136496191732022037957563929975339892735351544655938887045080813788747609437668953161654697498626972875426302358069702205715008082944166400965472042378669594737670915253238449549241094640580830497384199986346670392200373534915544002749398966751509993096912636161815289071039143802779019572948154557466892784527291679744257519602480108001211693129776804619595895349467901149591740963336635612322229511552265026944219422482238049697372340819630425688043260674219495890791795630250906269024654566500942992862206360379336929524963608315468169428030493387179537577869523801968712998151139985170561222983441414317632860902976468043861791326882624582603260453619686259392462215213731518794317334855054848465357833189160089926000881331330774319973373022816054577440878955934408264181333472604599805540273323982521165639418778519790215863070716605881430368702497604331837885987120576406694665351836950628337970843662819037309529348725308792246266333915455842444920968713650900360269865859720490697629137152080383796765030622547913169307037824228026117023554425958876626161470856997692568057999074178176850311937624612368610608799180611919406125956231629559735213431647041626437564645675254636943917279909371299606378070088289749341892344837743993938691860875165277951241359810917399821446311108320233539244620406973168957724696529835820167849964386385920
  let R := fun (i : ℕ) (a b c : ZMod 17) =>
    let k := if c.val ≤ 8 then a.val+17*b.val else (-a).val+17*(-b).val
    (W >>> (5*i+20*k)) % 32
  have table :
    ∀ a b c : ZMod 17, 3*a^2+b^2+c^2=14 → ∀ j : Fin 4, ok j.val a b c →
      let i := j.val
      let r := R i a b c
      let down := fun z : ℕ => 0 < z ∧ z < r
      (r=0 ∧ out i a b c) ∨
      (i<2 ∧ down (R i a (-b) c)) ∨
      (i≠1 ∧
        (let u := 7*(-4*b+3*c)
         let v := 7*(3*b+4*c)
         down (R 0 a u v) ∧ down (R 2 a u v) ∧ down (R 3 a u v))) ∨
      (i≠0 ∧
        (let x := if i=2 then -b else b
         let t := 7*(a+2*x+2*c)
         let u := 7*(6*a+2*x-3*c)
         let v := 7*(6*a-3*x+2*c)
         down (R 1 t u v) ∧ down (R 2 t (-u) v) ∧ down (R 3 t u v))) := by
      dsimp only [R,W,ok,out]
      decide +kernel
  intro i a b c g
  suffices R i a b c = 0 ∧ out i a b c from this.2
  induction e : R i a b c using Nat.strongRecOn generalizing i a b c with
  | ind n ih =>
    obtain ⟨lt,hn,hk,fl,f,z⟩ := h i a b c g
    have cut {j : ℕ} {u v w : ZMod 17} (p : P j u v w)
        (q : 0 < R j u v w ∧ R j u v w < R i a b c) : False :=
      (Nat.ne_of_gt q.1) (ih _ (q.2.trans_eq e) j u v w p rfl).1
    rcases table a b c hn ⟨i,lt⟩ hk with ⟨r,h'⟩|⟨hi,k⟩|⟨hi,k₁,k₂,k₃⟩|⟨hi,k₁,k₂,k₃⟩
    · exact ⟨e.symm.trans r,h'⟩
    · exact (cut (fl hi) k).elim
    · rcases f hi with p|p|p
      · exact (cut p k₁).elim
      · exact (cut p k₂).elim
      · exact (cut p k₃).elim
    · rcases z hi with p|p|p
      · exact (cut p k₁).elim
      · exact (cut p k₂).elim
      · exact (cut p k₃).elim

set_option maxHeartbeats 900000 in
private theorem seventeen_cast (z : ZMod 17) (hz : z≠0) :
  let ok := fun (i : ℕ) (a b c : ZMod 17) =>
    (i=0 → b+4*c≠0 ∧ a+3*b+11*c≠0 ∧ a+6*b+3*c≠0) ∧
    (i=1 → a+3*b+6*c≠0) ∧
    (i=2 → b+4*c≠0 ∧ a+3*b+6*c≠0 ∧ a+3*b+11*c≠0 ∧
      a+6*b+3*c≠0 ∧ a+6*b+14*c≠0 ∧ ¬(a+8*b+7*c=0 ∧ a+10*b+8*c=0)) ∧
    (i=3 → a+8*b+10*c≠0 ∧ a+11*b+3*c≠0 ∧ a+14*b+11*c≠0)
  let out := fun (i : ℕ) (a b c : ZMod 17) =>
    (i=0 → b=0 ∧ c=5*a) ∧
    (i=1 → b=0 ∧ (c=2*a ∨ c=6*a)) ∧
    (i=2 → False) ∧
    (i=3 → (b=3*a ∧ c=4*a) ∨ (b=9*a ∧ c=10*a))
  let allowed := fun (i : ℕ) (s x y : ℤ) =>
    (i=0 → (x+4*y)%17≠0 ∧ (s+3*x+11*y)%17≠0 ∧ (s+6*x+3*y)%17≠0) ∧
    (i=1 → (s+3*x+6*y)%17≠0) ∧
    (i=2 → (x+4*y)%17≠0 ∧ (s+3*x+6*y)%17≠0 ∧ (s+3*x+11*y)%17≠0 ∧
      (s+6*x+3*y)%17≠0 ∧ (s+6*x+14*y)%17≠0 ∧ ¬((s+8*x+7*y)%17=0 ∧ (s+10*x+8*y)%17=0)) ∧
    (i=3 → (s+8*x+10*y)%17≠0 ∧ (s+11*x+3*y)%17≠0 ∧ (s+14*x+11*y)%17≠0)
  let survivor := fun (i : ℕ) (s x y : ℤ) =>
    (i=0 → x%17=0 ∧ (y-5*s)%17=0) ∧
    (i=1 → x%17=0 ∧ ((y-2*s)%17=0 ∨ (y-6*s)%17=0)) ∧
    (i=2 → False) ∧
    (i=3 → ((x-3*s)%17=0 ∧ (y-4*s)%17=0) ∨ ((x-9*s)%17=0 ∧ (y-10*s)%17=0))
  ∀ (i : ℕ) (s x y : ℤ),
    (allowed i s x y → ok i (z*s) (z*x) (z*y)) ∧
    (out i (z*s) (z*x) (z*y) → survivor i s x y) := by
  intro ok out allowed survivor i s x y
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have cast (n : ℤ) : z*n=0 ↔ n%17=0 := by
    rw [mul_eq_zero,or_iff_right hz,ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (17:ℤ) ∣ n ↔ n%17=0
    exact ⟨Int.emod_eq_zero_of_dvd,Int.dvd_of_emod_eq_zero⟩
  have line (u v : ℤ) :
      z*s+u*(z*x)+v*(z*y)=0 ↔ (s+u*x+v*y)%17=0 := by
    rw [← cast]
    push_cast
    apply iff_of_eq
    apply congrArg (fun n : ZMod 17 => n=0)
    ring
  have point (u d : ℤ) : z*u=d*(z*s) ↔ (u-d*s)%17=0 := by
    rw [← sub_eq_zero,← cast]
    push_cast
    apply iff_of_eq
    apply congrArg (fun n : ZMod 17 => n=0)
    ring
  have vert : z*x+4*(z*y)=0 ↔ (x+4*y)%17=0 := by
    rw [← cast]
    push_cast
    apply iff_of_eq
    apply congrArg (fun n : ZMod 17 => n=0)
    ring
  have a0 := line 3 11
  have a1 := line 6 3
  have a2 := line 3 6
  have a3 := line 6 14
  have a4 := line 8 7
  have a5 := line 10 8
  have a6 := line 8 10
  have a7 := line 11 3
  have a8 := line 14 11
  have b0 := point y 5
  have b1 := point y 2
  have b2 := point y 6
  have b3 := point x 3
  have b4 := point y 4
  have b5 := point x 9
  have b6 := point y 10
  push_cast at a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6
  dsimp only [allowed,ok,out,survivor]
  simp only [ne_eq,vert,cast x,a0,a1,a2,a3,a4,a5,a6,a7,a8,
    b0,b1,b2,b3,b4,b5,b6,imp_self,and_self]

private theorem seventeen_scale (z : ZMod 17) (s x y : ℤ) :
    let a := z*s
    let b := z*x
    let c := z*y
    (3*a^2+b^2+c^2 = z^2*((3*s^2+x^2+y^2:ℤ):ZMod 17)) ∧
    (z*(-x:ℤ) = -b) ∧
    (∀ t u v : ℤ, 5*t=5*s → 5*u= -4*x+3*y → 5*v=3*x+4*y →
      z*t=a ∧ z*u=7*(-4*b+3*c) ∧ z*v=7*(3*b+4*c)) ∧
    (∀ t u v : ℤ, 5*t=s+2*x+2*y → 5*u=6*s+2*x-3*y → 5*v=6*s-3*x+2*y →
      z*t=7*(a+2*b+2*c) ∧ z*u=7*(6*a+2*b-3*c) ∧ z*v=7*(6*a-3*b+2*c)) := by
  have div (d e : ℤ) (he : 5*d=e) : z*d=7*(z*e) := by
    rw [← he]
    push_cast
    conv_lhs => rw [← one_mul (z*d),← show (7:ZMod 17)*5=1 by decide +kernel]
    ring
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · push_cast
    ring
  · push_cast
    ring
  · intro t u v i j k
    rw [show t=s by omega,div u _ j,div v _ k]
    push_cast
    exact ⟨rfl,by ring,by ring⟩
  · intro t u v i j k
    rw [div t _ i,div u _ j,div v _ k]
    push_cast
    exact ⟨by ring,by ring,by ring⟩

set_option maxHeartbeats 1100000 in
private theorem seventeen_bridge (N : ℤ) (r5 : N%5=2 ∨ N%5=3)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x)
    (z : ZMod 17) (hz : z≠0) (zn : z^2*N=14) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let L := fun (i : ℕ) (s x y : ℤ) => P s x y ∧ s%5≠0 ∧
      ((i=0 ∧ x%5=0 ∧ y%5=0) ∨ (i=1 ∧ x%5=0 ∧ (y-2*s)%5=0) ∨
       (i=2 ∧ (x-s)%5=0 ∧ (y-3*s)%5=0) ∨ (i=3 ∧ (x-3*s)%5=0 ∧ (y-4*s)%5=0))
    let allowed := fun (i : ℕ) (s x y : ℤ) =>
      (i=0 → (x+4*y)%17≠0 ∧ (s+3*x+11*y)%17≠0 ∧ (s+6*x+3*y)%17≠0) ∧
      (i=1 → (s+3*x+6*y)%17≠0) ∧
      (i=2 → (x+4*y)%17≠0 ∧ (s+3*x+6*y)%17≠0 ∧ (s+3*x+11*y)%17≠0 ∧
        (s+6*x+3*y)%17≠0 ∧ (s+6*x+14*y)%17≠0 ∧ ¬((s+8*x+7*y)%17=0 ∧ (s+10*x+8*y)%17=0)) ∧
      (i=3 → (s+8*x+10*y)%17≠0 ∧ (s+11*x+3*y)%17≠0 ∧ (s+14*x+11*y)%17≠0)
    let survivor := fun (i : ℕ) (s x y : ℤ) =>
      (i=0 → x%17=0 ∧ (y-5*s)%17=0) ∧
      (i=1 → x%17=0 ∧ ((y-2*s)%17=0 ∨ (y-6*s)%17=0)) ∧
      (i=2 → False) ∧
      (i=3 → ((x-3*s)%17=0 ∧ (y-4*s)%17=0) ∨ ((x-9*s)%17=0 ∧ (y-10*s)%17=0))
    (∀ i s x y, L i s x y → allowed i s x y) →
    ∀ i s x y, L i s x y → survivor i s x y := by
  intro P L allowed survivor heights
  let T := fun (i : ℕ) (a b c : ZMod 17) =>
    ∃ s x y : ℤ, L i s x y ∧ a=z*s ∧ b=z*x ∧ c=z*y
  intro i s x y h
  apply (seventeen_cast z hz i s x y).2
  refine seventeen_induct T ?_ i (z*s) (z*x) (z*y) ⟨s,x,y,h,rfl,rfl,rfl⟩
  rintro j d e f ⟨a,b,c,p,rfl,rfl,rfl⟩
  obtain ⟨lt,fl,m,n⟩ := five_actions N r5 blocked j a b c p
  obtain ⟨q,r,t,_⟩ := seventeen_scale z a b c
  have eq := p.1.2.2.2.2.2
  refine ⟨lt,by rw [q,eq,zn],(seventeen_cast z hz j a b c).1 (heights j a b c p),
    fun l => ⟨a,-b,c,fl l,rfl,r.symm,rfl⟩,?_,?_⟩
  · intro l u v
    obtain ⟨k,g,w,o,dt,du,dv⟩ := m l
    obtain ⟨x',y',z'⟩ := t k g w dt du dv
    rcases o with o|o|o
    · exact .inl ⟨k,g,w,o,x'.symm,y'.symm,z'.symm⟩
    · exact .inr (.inl ⟨k,g,w,o,x'.symm,y'.symm,z'.symm⟩)
    · exact .inr (.inr ⟨k,g,w,o,x'.symm,y'.symm,z'.symm⟩)
  · intro l xx tt u v
    let b' := if j=2 then -b else b
    have e' : z*b'=xx := by dsimp only [b',xx]; split <;> first | rfl | exact r
    obtain ⟨k,g,w,o,dt,du,dv⟩ := n l
    obtain ⟨x',y',z'⟩ := (seventeen_scale z a b' c).2.2.2 k g w dt du dv
    rw [e'] at x' y' z'
    rcases o with o|o|o
    · exact .inl ⟨k,g,w,o,x'.symm,y'.symm,z'.symm⟩
    · refine .inr (.inl ⟨k,-g,w,o,x'.symm,?_,z'.symm⟩)
      exact ((seventeen_scale z k g w).2.1.trans (congrArg Neg.neg y')).symm
    · exact .inr (.inr ⟨k,g,w,o,x'.symm,y'.symm,z'.symm⟩)

/- For each surviving state take two linear forms vanishing on
its rational axis. The first forms of its two successors give
an invertible pair modulo five after clearing the denominators.
Thus the collection of pairs is divisible by five, and we can
repeat the argument on the quotient. -/
set_option maxHeartbeats 850000 in
private theorem five_descent :
  let U := fun a b c e : ℤ =>
    (5*c= -4*a+3*b ∧ 5*e=4*a+3*b) ∨
    (5*c=2*a-3*b ∧ 5*e= -2*a-3*b) ∨
    (5*c= -4*a-3*b ∧ 5*e=4*a-3*b) ∨
    (5*c= -4*a+3*b ∧ 5*e=2*a-3*b) ∨
    (5*c=5*a-6*b ∧ 5*e= -11*a+8*b)
  ∀ D : ℤ → ℤ → Prop,
    (∀ a b, D a b → ∃ c d e f, D c d ∧ D e f ∧ U a b c e) →
    ∀ a b, D a b → a=0 ∧ b=0 := by
  intro U D step a b h
  induction n : a.natAbs+b.natAbs using Nat.strongRecOn generalizing D a b with
  | ind n ih =>
    have divides (a b : ℤ) (h : D a b) : (5:ℤ)∣a ∧ (5:ℤ)∣b := by
      obtain ⟨c,_,e,_,_,_,q⟩ := step a b h
      unfold U at q
      omega
    let E := fun u v : ℤ => D (5*u) (5*v)
    have next_step : ∀ a b, E a b → ∃ c d e f, E c d ∧ E e f ∧ U a b c e := by
      intro a b hb
      obtain ⟨c,d,e,f,g,k,q⟩ := step (5*a) (5*b) hb
      obtain ⟨⟨c',rfl⟩,⟨d',rfl⟩⟩ := divides _ _ g
      obtain ⟨⟨e',rfl⟩,⟨f',rfl⟩⟩ := divides _ _ k
      refine ⟨c',d',e',f',g,k,?_⟩
      unfold U at q ⊢
      rcases q with q|q|q|q|q
      · left; omega
      · right; left; omega
      · right; right; left; omega
      · right; right; right; left; omega
      · right; right; right; right; omega
    by_cases zero : a=0 ∧ b=0
    · exact zero
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := divides _ _ h
    have := ih (u.natAbs+v.natAbs) (by omega) E next_step u v h rfl
    omega

private theorem seventeen_forms (N : ℤ) (res : N%8=3) (nz : N%17≠0) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    let L := fun (i : ℕ) (s x y : ℤ) => P s x y ∧ s%5≠0 ∧
      ((i=0 ∧ x%5=0 ∧ y%5=0) ∨ (i=1 ∧ x%5=0 ∧ (y-2*s)%5=0) ∨
       (i=2 ∧ (x-s)%5=0 ∧ (y-3*s)%5=0) ∨ (i=3 ∧ (x-3*s)%5=0 ∧ (y-4*s)%5=0))
    let survivor := fun (i : ℕ) (s x y : ℤ) =>
      (i=0 → x%17=0 ∧ (y-5*s)%17=0) ∧
      (i=1 → x%17=0 ∧ ((y-2*s)%17=0 ∨ (y-6*s)%17=0)) ∧
      (i=2 → False) ∧
      (i=3 → ((x-3*s)%17=0 ∧ (y-4*s)%17=0) ∨ ((x-9*s)%17=0 ∧ (y-10*s)%17=0))
    let V := fun (i : ℕ) (s x y a b : ℤ) =>
      (i=0 ∧ x%17=0 ∧ (y-5*s)%17=0 ∧ a=x ∧ b=y-5*s) ∨
      (i=1 ∧ x%17=0 ∧ (y-2*s)%17=0 ∧ a=x ∧ b=y-2*s) ∨
      (i=1 ∧ x%17=0 ∧ (y-6*s)%17=0 ∧ a=x ∧ b=3*y-s) ∨
      (i=3 ∧ (x-3*s)%17=0 ∧ (y-4*s)%17=0 ∧ a=x-3*s ∧ b=y-4*s) ∨
      (i=3 ∧ (x-9*s)%17=0 ∧ (y-10*s)%17=0 ∧ a=2*x-s ∧ b=3*x-y)
    (∀ i s x y, L i s x y → survivor i s x y) →
    ∀ i s x y, L i s x y →
      s%2=1 ∧ x%2=0 ∧ y%2=0 ∧ x%4=y%4 ∧ s%17≠0 ∧ ∃ a b, V i s x y a b
 := by
  intro P L survivor V surv i s x y h
  have eq := h.1.2.2.2.2.2
  obtain ⟨hs,hx,hy,he⟩ := seed_congruences s x y (by omega)
  obtain ⟨p,q,r,t⟩ := surv i s x y h
  have ex : ∃ a b, V i s x y a b := by
    rcases h.2.2 with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · obtain ⟨m,k⟩ := p rfl
      exact ⟨_,_,.inl ⟨rfl,m,k,rfl,rfl⟩⟩
    · obtain ⟨m,k|k⟩ := q rfl
      · exact ⟨_,_,.inr (.inl ⟨rfl,m,k,rfl,rfl⟩)⟩
      · exact ⟨_,_,.inr (.inr (.inl ⟨rfl,m,k,rfl,rfl⟩))⟩
    · exact (r rfl).elim
    · rcases t rfl with ⟨m,k⟩|⟨m,k⟩
      · exact ⟨_,_,.inr (.inr (.inr (.inl ⟨rfl,m,k,rfl,rfl⟩)))⟩
      · exact ⟨_,_,.inr (.inr (.inr (.inr ⟨rfl,m,k,rfl,rfl⟩)))⟩
  refine ⟨hs,hx,hy,he,?_,ex⟩
  intro g
  have xy : x%17=0 ∧ y%17=0 := by
    obtain ⟨a,b,o⟩ := ex
    clear * - g o
    unfold V at o
    omega
  apply nz
  rw [← eq,← reduce_total 17,g,xy.1,xy.2]
  decide

set_option maxHeartbeats 650000 in
private theorem select_form (L : ℕ → ℤ → ℤ → ℤ → Prop) :
  let V := fun (i : ℕ) (s x y a b : ℤ) =>
    (i=0 ∧ x%17=0 ∧ (y-5*s)%17=0 ∧ a=x ∧ b=y-5*s) ∨
    (i=1 ∧ x%17=0 ∧ (y-2*s)%17=0 ∧ a=x ∧ b=y-2*s) ∨
    (i=1 ∧ x%17=0 ∧ (y-6*s)%17=0 ∧ a=x ∧ b=3*y-s) ∨
    (i=3 ∧ (x-3*s)%17=0 ∧ (y-4*s)%17=0 ∧ a=x-3*s ∧ b=y-4*s) ∨
    (i=3 ∧ (x-9*s)%17=0 ∧ (y-10*s)%17=0 ∧ a=2*x-s ∧ b=3*x-y)
  let B := fun t u n : ℤ =>
    (u%17=0 ∧ n=u) ∨ ((u-3*t)%17=0 ∧ n=u-3*t) ∨ ((u-9*t)%17=0 ∧ n=2*u-t)
  (∀ i s x y, L i s x y →
    s%2=1 ∧ x%2=0 ∧ y%2=0 ∧ x%4=y%4 ∧ s%17≠0 ∧ ∃ a b, V i s x y a b) →
  ∀ j t u v, L j t u v → ∀ n, B t u n → ∃ b, V j t u v n b := by
  rintro V B init j t u v h n r
  obtain ⟨_,_,_,_,nz,a,b,z⟩ := init j t u v h
  have m : a=n := by
    clear * - nz z r
    unfold V at z
    unfold B at r
    omega
  exact ⟨b,m ▸ z⟩

set_option maxHeartbeats 1500000 in
private theorem end_states (L : ℕ → ℤ → ℤ → ℤ → Prop) :
  let V := fun (i : ℕ) (s x y a b : ℤ) =>
    (i=0 ∧ x%17=0 ∧ (y-5*s)%17=0 ∧ a=x ∧ b=y-5*s) ∨
    (i=1 ∧ x%17=0 ∧ (y-2*s)%17=0 ∧ a=x ∧ b=y-2*s) ∨
    (i=1 ∧ x%17=0 ∧ (y-6*s)%17=0 ∧ a=x ∧ b=3*y-s) ∨
    (i=3 ∧ (x-3*s)%17=0 ∧ (y-4*s)%17=0 ∧ a=x-3*s ∧ b=y-4*s) ∨
    (i=3 ∧ (x-9*s)%17=0 ∧ (y-10*s)%17=0 ∧ a=2*x-s ∧ b=3*x-y)
  (∀ i s x y, L i s x y →
    s%2=1 ∧ x%2=0 ∧ y%2=0 ∧ x%4=y%4 ∧ s%17≠0 ∧ ∃ a b, V i s x y a b) →
  (∀ i s x y, L i s x y → i≠1 →
    ∃ t u v, (∃ j, L j t u v) ∧ 5*t=5*s ∧ 5*u= -4*x+3*y ∧ 5*v=3*x+4*y) →
  (∀ i s x y, L i s x y → i≠0 →
    ∃ t u v, (∃ j, L j t u v) ∧ 5*t=s+2*x+2*y ∧ 5*u=6*s+2*x-3*y ∧ 5*v=6*s-3*x+2*y) →
  (∀ i s x y, L i s x y → i<2 → L i s (-x) y) →
  ∀ i s x y, L i s x y → False := by
  intro V init F E flip
  let D := fun a b : ℤ => ∃ i s x y, L i s x y ∧ V i s x y a b
  have chooseForm (j : ℕ) (t u v : ℤ) (h : L j t u v) (n : ℤ)
      (r : (u%17=0 ∧ n=u) ∨ ((u-3*t)%17=0 ∧ n=u-3*t) ∨
        ((u-9*t)%17=0 ∧ n=2*u-t)) : ∃ b, D n b := by
    obtain ⟨b,z⟩ := select_form L init j t u v h n r
    exact ⟨b,j,t,u,v,h,z⟩
  have vanish : ∀ a b, D a b → a=0 ∧ b=0 := by
    apply five_descent D
    rintro a b ⟨i,s,x,y,h,q⟩
    rcases q with ⟨rfl,hx,hy,ha,hb⟩|⟨rfl,hx,hy,ha,hb⟩|⟨rfl,hx,hy,ha,hb⟩|
      ⟨rfl,hx,hy,ha,hb⟩|⟨rfl,hx,hy,ha,hb⟩
    · subst a b
      obtain ⟨t,u,v,⟨j,p0⟩,dt0,du0,_⟩ := F 0 s x y h (by decide)
      have r0 : ∃ b, D (u-3*t) b := by
        apply chooseForm j t u v p0
        refine .inr (.inl ⟨?_,rfl⟩)
        clear * - hx hy dt0 du0
        omega
      obtain ⟨w,m,n,⟨k,p1⟩,dt1,du1,_⟩ := F 0 s (-x) y (flip 0 s x y h (by decide)) (by decide)
      have r1 : ∃ b, D (m-3*w) b := by
        apply chooseForm k w m n p1
        refine .inr (.inl ⟨?_,rfl⟩)
        clear * - hx hy dt1 du1
        omega
      obtain ⟨c,hc⟩ := r0
      obtain ⟨d,hd⟩ := r1
      refine ⟨_,c,_,d,hc,hd,?_⟩
      clear * - dt0 du0 dt1 du1
      left; omega
    · subst a b
      obtain ⟨t,u,v,⟨j,p0⟩,dt0,du0,_⟩ := E 1 s x y h (by decide)
      have r0 : ∃ b, D (u) b := by
        apply chooseForm j t u v p0
        refine .inl ⟨?_,rfl⟩
        clear * - hx hy dt0 du0
        omega
      obtain ⟨w,m,n,⟨k,p1⟩,dt1,du1,_⟩ := E 1 s (-x) y (flip 1 s x y h (by decide)) (by decide)
      have r1 : ∃ b, D (m) b := by
        apply chooseForm k w m n p1
        refine .inl ⟨?_,rfl⟩
        clear * - hx hy dt1 du1
        omega
      obtain ⟨c,hc⟩ := r0
      obtain ⟨d,hd⟩ := r1
      refine ⟨_,c,_,d,hc,hd,?_⟩
      clear * - dt0 du0 dt1 du1
      right; left; omega
    · subst a b
      obtain ⟨t,u,v,⟨j,p0⟩,dt0,du0,_⟩ := E 1 s x y h (by decide)
      have r0 : ∃ b, D (u-3*t) b := by
        apply chooseForm j t u v p0
        refine .inr (.inl ⟨?_,rfl⟩)
        clear * - hx hy dt0 du0
        omega
      obtain ⟨w,m,n,⟨k,p1⟩,dt1,du1,_⟩ := E 1 s (-x) y (flip 1 s x y h (by decide)) (by decide)
      have r1 : ∃ b, D (m-3*w) b := by
        apply chooseForm k w m n p1
        refine .inr (.inl ⟨?_,rfl⟩)
        clear * - hx hy dt1 du1
        omega
      obtain ⟨c,hc⟩ := r0
      obtain ⟨d,hd⟩ := r1
      refine ⟨_,c,_,d,hc,hd,?_⟩
      clear * - dt0 du0 dt1 du1
      right; right; left; omega
    · subst a b
      obtain ⟨t,u,v,⟨j,p0⟩,dt0,du0,_⟩ := F 3 s x y h (by decide)
      have r0 : ∃ b, D (u) b := by
        apply chooseForm j t u v p0
        refine .inl ⟨?_,rfl⟩
        clear * - hx hy dt0 du0
        omega
      obtain ⟨w,m,n,⟨k,p1⟩,dt1,du1,_⟩ := E 3 s x y h (by decide)
      have r1 : ∃ b, D (m) b := by
        apply chooseForm k w m n p1
        refine .inl ⟨?_,rfl⟩
        clear * - hx hy dt1 du1
        omega
      obtain ⟨c,hc⟩ := r0
      obtain ⟨d,hd⟩ := r1
      refine ⟨_,c,_,d,hc,hd,?_⟩
      clear * - dt0 du0 dt1 du1
      right; right; right; left; omega
    · subst a b
      obtain ⟨t,u,v,⟨j,p0⟩,dt0,du0,_⟩ := F 3 s x y h (by decide)
      have r0 : ∃ b, D (2*u-t) b := by
        apply chooseForm j t u v p0
        refine .inr (.inr ⟨?_,rfl⟩)
        clear * - hx hy dt0 du0
        omega
      obtain ⟨w,m,n,⟨k,p1⟩,dt1,du1,_⟩ := E 3 s x y h (by decide)
      have r1 : ∃ b, D (2*m-w) b := by
        apply chooseForm k w m n p1
        refine .inr (.inr ⟨?_,rfl⟩)
        clear * - hx hy dt1 du1
        omega
      obtain ⟨c,hc⟩ := r0
      obtain ⟨d,hd⟩ := r1
      refine ⟨_,c,_,d,hc,hd,?_⟩
      clear * - dt0 du0 dt1 du1
      right; right; right; right; omega
  intro i s x y h
  obtain ⟨hs,hx,hy,he,_,a,b,q⟩ := init i s x y h
  obtain ⟨rfl,rfl⟩ := vanish a b ⟨i,s,x,y,h,q⟩
  clear * - hs hx hy he q
  unfold V at q
  omega

private theorem scale17 (N : ℕ) (r : N%17=3 ∨ N%17=5 ∨ N%17=6 ∨ N%17=7 ∨ N%17=10 ∨ N%17=11 ∨ N%17=12 ∨ N%17=14) :
    ∃ z : ZMod 17, z≠0 ∧ z^2*(N:ZMod 17)=14 := by
  have table : ∀ n : ZMod 17, n.val=3 ∨ n.val=5 ∨ n.val=6 ∨ n.val=7 ∨
      n.val=10 ∨ n.val=11 ∨ n.val=12 ∨ n.val=14 →
      ∃ z : ZMod 17, z≠0 ∧ z^2*n=14 := by decide +kernel
  apply table
  rw [ZMod.val_natCast]
  exact r

private theorem no_block_17 (N : ℤ) (r5 : N%5=2 ∨ N%5=3)
    (blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=N → x < y → -y < x)
    (res : N%8=3) (nz : N%17≠0) (z : ZMod 17) (hz : z≠0) (zn : z^2*N=14) :
    let P := fun s x y : ℤ => 0 < s ∧ -y < x ∧ x < y ∧ x%3=0 ∧ y%3≠0 ∧ 3*s^2+x^2+y^2=N
    ∀ s x y, P s x y → False := by
  intro P
  let L := fun (i : ℕ) (s x y : ℤ) => P s x y ∧ s%5≠0 ∧
      ((i=0 ∧ x%5=0 ∧ y%5=0) ∨ (i=1 ∧ x%5=0 ∧ (y-2*s)%5=0) ∨
       (i=2 ∧ (x-s)%5=0 ∧ (y-3*s)%5=0) ∨ (i=3 ∧ (x-3*s)%5=0 ∧ (y-4*s)%5=0))
  have surv := seventeen_bridge N r5 blocked z hz zn (seventeen_allowed N blocked res)
  have impossible (s x y : ℤ) (p : L 2 s x y) : False :=
    (surv 2 s x y p).2.2.1 rfl
  have bad : ∀ i s x y, L i s x y → False := by
    refine end_states L (seventeen_forms N res nz surv) ?_ ?_
      (fun i s x y h => (five_actions N r5 blocked i s x y h).2.1)
    · intro i s x y h hi
      obtain ⟨t,u,v,q,dt,du,dv⟩ := (five_actions N r5 blocked i s x y h).2.2.1 hi
      refine ⟨t,u,v,?_,dt,du,dv⟩
      rcases q with q|q|q
      · exact ⟨0,q⟩
      · exact ⟨2,q⟩
      · exact ⟨3,q⟩
    · intro i s x y h hi
      have ni : i≠2 := by
        rintro rfl
        exact impossible s x y h
      have e := (five_actions N r5 blocked i s x y h).2.2.2 hi
      dsimp only at e
      rw [if_neg ni] at e
      obtain ⟨t,u,v,q,dt,du,dv⟩ := e
      refine ⟨t,u,v,?_,dt,du,dv⟩
      rcases q with q|q|q
      · exact ⟨1,q⟩
      · exact (impossible t (-u) v q).elim
      · exact ⟨3,q⟩
  intro s x y p
  rcases five_sort N r5 blocked s x y p with g|g|g|g|g|g <;> exact bad _ _ _ _ g

/-- If −3N is a nonzero square at both five and seventeen, there
is a point with the multiple of three the larger coordinate. -/
theorem split_region_17 (N : ℕ) (res : N%24=19)
    (h5 : N%5=2 ∨ N%5=3)
    (h17 : N%17=3 ∨ N%17=5 ∨ N%17=6 ∨ N%17=7 ∨ N%17=10 ∨ N%17=11 ∨ N%17=12 ∨ N%17=14) :
    ∃ t u v : ℤ, 0 < t ∧ 0 < v ∧ v < u ∧ u%3=0 ∧ v%3≠0 ∧ 3*t^2+u^2+v^2=(N:ℤ) := by
  have r5 : (N:ℤ)%5=2 ∨ (N:ℤ)%5=3 := by clear * - h5; omega
  obtain ⟨z,hz,zn⟩ := scale17 N h17
  have nz : (N:ℤ)%17≠0 := by clear * - h17; omega
  clear h5 h17
  by_contra empty
  have blocked : ∀ s x y : ℤ, x%3=0 → y%3≠0 → 3*s^2+x^2+y^2=(N:ℤ) → x < y → -y < x := by
    clear r5 nz z hz zn
    intro s x y hx hy eq xy
    by_contra bad
    have odd := (seed_congruences s x y (by omega)).1
    apply empty
    refine ⟨s.natAbs,-x,y.natAbs,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [Int.natAbs_sq,neg_sq,Int.natAbs_sq,eq]
  obtain ⟨s,x,y,hs,hx,hy,h3,k3,he⟩ := signed_ternary N res
  have t := blocked s (-x) y (by omega) k3 (by rw [neg_sq,he]) (by omega)
  exact no_block_17 (N:ℤ) r5 blocked (by omega) nz z hz (by simpa only [Int.cast_natCast] using zn) s x y
    ⟨hs,by omega,by omega,h3,k3,he⟩

/-! ## Separating a second point at two splitting primes -/

/- On a rational line, the norm of a point of squarefree norm
divides the norm of any other integral point. This excludes the axes
of all the small rotations we use. -/
private theorem axis_factor (N : ℕ) (hf : Squarefree N) (hn : 0 < N)
    (s x y a b c : ℤ) (h : 3*s^2+x^2+y^2=(N:ℤ))
    (e : s*b=x*a) (f : s*c=y*a) (g : x*c=y*b) :
    ∃ k : ℤ, 3*a^2+b^2+c^2 = (N:ℤ)*k^2 := by
  have id : (N:ℤ)*(3*a^2+b^2+c^2) = (3*s*a+x*b+y*c)^2 := by
    rw [← h]
    have l : 3*(s*b-x*a)^2+3*(s*c-y*a)^2+(x*c-y*b)^2=0 := by
      rw [e,f,g]; ring
    linarith only [l]
  have z := congrArg Int.natAbs id
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow] at z
  obtain ⟨k,hk⟩ := hf.isRadical 2 (3*s*a+x*b+y*c).natAbs ⟨_,z.symm⟩
  have eq : (3*a^2+b^2+c^2).natAbs=N*k^2 := by
    apply Nat.mul_left_cancel hn
    rw [z,hk]
    ring
  have lift : ((3*a^2+b^2+c^2).natAbs:ℤ)=(N:ℤ)*(k:ℤ)^2 := by exact_mod_cast eq
  have pos : 0≤3*a^2+b^2+c^2 := by linarith only [sq_nonneg a,sq_nonneg b,sq_nonneg c]
  exact ⟨k,by omega⟩

private theorem norm_on_line (bound N : ℕ) (hf : Squarefree N) (hn : bound < N)
    (s x y a b c : ℤ) (h : 3*s^2+x^2+y^2=(N:ℤ))
    (p : 0 < 3*a^2+b^2+c^2) (u : 3*a^2+b^2+c^2 ≤ bound)
    (e : s*b=x*a) (f : s*c=y*a) (g : x*c=y*b) : False := by
  obtain ⟨k,hk⟩ := axis_factor N hf (by omega) s x y a b c h e f g
  have nz : k≠0 := by
    intro z
    rw [z,zero_pow (by decide : 2≠0),mul_zero] at hk
    omega
  have k1 := sq_pos_of_ne_zero nz
  have t := mul_le_mul_of_nonneg_left (show 1 ≤ k^2 by omega) (Int.natCast_nonneg N)
  omega

private theorem small_axis (bound N : ℕ) (hf : Squarefree N) (hn : bound < N)
    (s x y : ℤ) (h : 3*s^2+x^2+y^2=(N:ℤ))
    (i j k l m n a b c r : ℤ) (p : 0 < 3*a^2+b^2+c^2)
    (u : 3*a^2+b^2+c^2 ≤ bound) (q : r ≠ 0)
    (d₁ : j*n-k*m = r*a) (d₂ : k*l-i*n = r*b) (d₃ : i*m-j*l = r*c)
    (e : i*s+j*x+k*y=0) (f : l*s+m*x+n*y=0) : False := by
  have ef (z : ℤ) : z*(i*s+j*x+k*y)=0 := by rw [e,mul_zero]
  have fg (z : ℤ) : z*(l*s+m*x+n*y)=0 := by rw [f,mul_zero]
  apply norm_on_line bound N hf hn s x y a b c h p u <;> apply mul_left_cancel₀ q
  · linarith only [congrArg (s*·) d₂,congrArg (x*·) d₁,ef n,fg k]
  · linarith only [congrArg (s*·) d₃,congrArg (y*·) d₁,ef m,fg j]
  · linarith only [congrArg (x*·) d₃,congrArg (y*·) d₂,ef l,fg i]

/- Check the six coefficients in the identity for the norm. -/
private theorem motion_norm (s x y k a b c d e f g h i : ℤ)
    (ha : 3*a^2+d^2+g^2=3*k^2) (hb : 3*b^2+e^2+h^2=k^2)
    (hc : 3*c^2+f^2+i^2=k^2) (hd : 3*a*b+d*e+g*h=0)
    (he : 3*a*c+d*f+g*i=0) (hf : 3*b*c+e*f+h*i=0) :
    3*(a*s+b*x+c*y)^2+(d*s+e*x+f*y)^2+(g*s+h*x+i*y)^2=k^2*(3*s^2+x^2+y^2) := by
  linarith only [congrArg (s^2*·) ha,congrArg (x^2*·) hb,congrArg (y^2*·) hc,
    congrArg (s*x*·) hd,congrArg (s*y*·) he,congrArg (x*y*·) hf]

/- Row signs can be chosen so that the first coordinate is unchanged
modulo four and the last coordinate is unchanged modulo three. If their
absolute values are unchanged, both signs are then determined. -/
private theorem first_sign (s x y k a b c : ℤ)
    (hs : s%2=1) (hx : x%2=0) (hy : y%2=0) (hk : k%2=1)
    (ha : (a-k)%4=0) (hb : b%2=0) (hc : c%2=0) :
    a*s+b*x+c*y ≠ k*(-s) := by
  obtain ⟨s',hs'⟩ : (2:ℤ) ∣ s-1 := by omega
  obtain ⟨k',hk'⟩ : (2:ℤ) ∣ k-1 := by omega
  obtain ⟨x',rfl⟩ := Int.dvd_of_emod_eq_zero hx
  obtain ⟨y',rfl⟩ := Int.dvd_of_emod_eq_zero hy
  obtain ⟨b',rfl⟩ := Int.dvd_of_emod_eq_zero hb
  obtain ⟨c',rfl⟩ := Int.dvd_of_emod_eq_zero hc
  obtain ⟨a',ha'⟩ := Int.dvd_of_emod_eq_zero ha
  rw [show a=k+4*a' by omega,show s=2*s'+1 by omega,show k=2*k'+1 by omega]
  intro z
  ring_nf at z
  omega

private theorem last_sign (s x y k g h i : ℤ)
    (hx : x%3=0) (hy : y%3≠0) (hk : k%3≠0)
    (hg : g%3=0) (hi : (i-k)%3=0) : g*s+h*x+i*y ≠ k*(-y) := by
  intro z
  have w : (3:ℤ) ∣ 2*k*y := by
    obtain ⟨u,hu⟩ := Int.dvd_of_emod_eq_zero hg
    obtain ⟨v,hv⟩ := Int.dvd_of_emod_eq_zero hx
    obtain ⟨t,ht⟩ := Int.dvd_of_emod_eq_zero hi
    refine ⟨-(u*s+h*v+t*y),?_⟩
    linarith only [z,congrArg (s*·) hu,congrArg (h*·) hv,congrArg (y*·) ht]
  have r := Int.emod_eq_zero_of_dvd w
  rw [Int.mul_emod] at r
  rcases (show (2*k)%3=1 ∨ (2*k)%3=2 by omega) with e|e <;>
    rw [e] at r <;> omega

private theorem primitive_seed (p c : ℕ) (hp : p.Prime) (hf : Squarefree c)
    (s x y : ℤ) (he : 3*s^2+x^2+y^2=(c:ℤ)) :
    ¬(p:ℤ)∣s ∨ ¬(p:ℤ)∣x ∨ ¬(p:ℤ)∣y := by
  by_cases d : (p:ℤ)∣s
  · by_cases f : (p:ℤ)∣x
    · right; right
      intro g
      apply Nat.squarefree_iff_prime_squarefree.mp hf p hp
      have eq : (p:ℤ)*p ∣ (c:ℤ) := by
        rw [← he,pow_two,pow_two,pow_two]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_right (mul_dvd_mul d d) _) (mul_dvd_mul f f))
          (mul_dvd_mul g g)
      exact_mod_cast eq
    · exact .inr (.inl f)
  · exact .inl d

/- If there is only one favorable point, each new point is either
strictly outside the region or agrees with it up to signs. -/
private theorem one_only (N : ℕ) (res : N%24=19) (s x y : ℤ)
    (h : 3*s^2+x^2+y^2=(N:ℤ))
    (none : ¬ ∃ t u v : ℤ, 0 < t ∧ 0 ≤ v ∧ v < u ∧ u%3=0 ∧
      3*t^2+u^2+v^2=(N:ℤ) ∧ (t≠s ∨ u≠x))
    (t u v : ℤ) (hu : u%3=0) (e : 3*t^2+u^2+v^2=(N:ℤ)) :
    (-v < u ∧ u < v) ∨ (v < u ∧ u< -v) ∨ ((t=s ∨ t= -s) ∧ (v=y ∨ v= -y)) := by
  by_cases lt : (u.natAbs:ℤ) < v.natAbs
  · omega
  have tv : (v.natAbs:ℤ) < u.natAbs := by
    by_contra z
    have ve : v^2=u^2 := by
      rcases (show v=u ∨ v= -u by omega) with rfl|g
      · rfl
      · rw [g,neg_sq]
    obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero hu
    have dv : (3:ℤ) ∣ (N:ℤ) := by
      refine ⟨t^2+6*k^2,?_⟩
      rw [← e,ve,hk]
      ring
    omega
  have hp := (seed_congruences t u v (by omega)).1
  have hm : (t.natAbs:ℤ)=s ∧ (u.natAbs:ℤ)=x := by
    by_contra e'
    exact none ⟨t.natAbs,u.natAbs,v.natAbs,by omega,by omega,tv,by omega,
      by rw [Int.natAbs_sq,Int.natAbs_sq,Int.natAbs_sq,e],by omega⟩
  have f : (v-y)*(v+y)=0 := by
    rw [← hm.1,← hm.2,Int.natAbs_sq,Int.natAbs_sq] at h
    linarith only [h,e]
  right
  right
  rcases mul_eq_zero.mp f with g|g <;> omega

/- A certificate is a finite tree. Its state consists of strict
linear inequalities R, homogeneous equations Y and divisibility
conditions D, all on z=(s,x,y). The lists are local parameters.
Checks of the individual nodes are justified first, independently
of the particular trees and of the search used to find them.

For the first type of leaf, Cramer determinants express one strict
row as a nonpositive combination of rows known to be nonnegative.
The two signs of each equation are available. -/

/- Each branching certificate uses only integer rows of length three.
We first record the linear alternatives that can close a branch. -/
private theorem row_dependence :
  let V := ℤ × ℤ × ℤ
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let area := fun u v : V =>
    (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
  let vol := fun a b c : V => ip a (area b c)
  ∀ a b c d z : V,
    vol b c d * ip a z =
      vol a c d * ip b z + vol b a d * ip c z + vol b c a * ip d z := by
  intro V ip area vol a b c d z
  dsimp only [vol,area,ip]
  ring

private theorem rows_conflict :
  let V := ℤ × ℤ × ℤ
  let neg := fun u : V => (-u.1,-u.2.1,-u.2.2)
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let area := fun u v : V =>
    (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
  let vol := fun a b c : V => ip a (area b c)
  let unit := fun (R : List V) (i : ℕ) => (R[i]?).getD (1,0,0)
  let get := fun (R : List V) (i : ℕ) => (R[i]?).getD (0,0,0)
  let conflict := fun (R Y : List V) (c : ℕ) =>
    let rows := R++Y++Y.map neg
    let a := unit R (c%64)
    let b := get rows (c/64%64)
    let d := get rows (c/4096%64)
    let e := get rows (c/262144%64)
    decide (0 < vol b d e ∧ vol a d e≤0 ∧ vol b a e≤0 ∧ vol b d a≤0)
  ∀ (R Y : List V) (z : V) (c : ℕ), 0 < z.1 →
    (∀ a ∈ R, 0 < ip a z) → (∀ a ∈ Y, ip a z=0) →
    conflict R Y c = true → False := by
  intro V neg ip area vol unit get conflict R Y z c hz hR hY h
  have h1 (j : ℕ) : 0 < ip (unit R j) z := by
    unfold unit
    cases e : R[j]? with
    | none => simpa [ip] using hz
    | some a => exact hR a (List.mem_of_getElem? e)
  let rows := R++Y++Y.map neg
  have h2 (j : ℕ) : 0 ≤ ip (get rows j) z := by
    unfold get
    cases e : rows[j]? with
    | none => simp [ip]
    | some a =>
      change 0 ≤ ip a z
      have m := List.mem_of_getElem? e
      simp only [rows,List.mem_append,List.mem_map] at m
      rcases m with (m|m)|⟨a,g,rfl⟩
      · exact (hR a m).le
      · exact (hY a m).ge
      · have t := hY a g
        have w : ip (neg a) z= -ip a z := by dsimp only [ip,neg]; ring
        rw [w,t,neg_zero]
  obtain ⟨v,a,b,d⟩ := of_decide_eq_true h
  have e := row_dependence (unit R (c%64)) (get rows (c/64%64))
    (get rows (c/4096%64)) (get rows (c/262144%64)) z
  have pos := mul_pos v (h1 (c%64))
  have na := mul_nonpos_of_nonpos_of_nonneg a (h2 (c/64%64))
  have nb := mul_nonpos_of_nonpos_of_nonneg b (h2 (c/4096%64))
  have nd := mul_nonpos_of_nonpos_of_nonneg d (h2 (c/262144%64))
  exact (not_lt_of_ge (e.le.trans (add_nonpos (add_nonpos na nb) nd))) pos

/- Two independent equations can pin down a short rational axis.
A single primitive equation can already contradict the residues
modulo three or four. -/

private theorem prim_factor :
  let V := ℤ × ℤ × ℤ
  let common := fun x : V => (Nat.gcd x.1.natAbs (Nat.gcd x.2.1.natAbs x.2.2.natAbs) : ℤ)
  let prim := fun x : V =>
    let r := common x
    (x.1/r,x.2.1/r,x.2.2/r)
  ∀ q : V, let r := common q
           let u := prim q
           q.1=r*u.1 ∧ q.2.1=r*u.2.1 ∧ q.2.2=r*u.2.2 := by
  intro V common prim q r u
  let d := Nat.gcd q.2.1.natAbs q.2.2.natAbs
  have a : r ∣ q.1 := by
    rw [← Int.natAbs_dvd_natAbs]
    dsimp only [r,common,Int.natAbs_natCast]
    exact Nat.gcd_dvd_left _ _
  have e : r.natAbs ∣ d := by
    dsimp only [r,common,Int.natAbs_natCast]
    exact Nat.gcd_dvd_right _ _
  have b : r ∣ q.2.1 := Int.natAbs_dvd_natAbs.mp (dvd_trans e (Nat.gcd_dvd_left _ _))
  have c : r ∣ q.2.2 := Int.natAbs_dvd_natAbs.mp (dvd_trans e (Nat.gcd_dvd_right _ _))
  exact ⟨(Int.mul_ediv_cancel' a).symm,(Int.mul_ediv_cancel' b).symm,
    (Int.mul_ediv_cancel' c).symm⟩

private theorem plane_zero :
  let V := ℤ × ℤ × ℤ
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let get := fun (R : List V) (i : ℕ) => (R[i]?).getD (0,0,0)
  ∀ (z : V) (Y : List V) (j : ℕ), (∀ q ∈ Y, ip q z=0) → ip (get Y j) z=0 := by
  intro V ip get z Y j h
  unfold get
  cases e : Y[j]? with
  | none => simp [ip]
  | some q => exact h q (List.mem_of_getElem? e)

private theorem prim_zero :
  let V := ℤ × ℤ × ℤ
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let common := fun x : V => (Nat.gcd x.1.natAbs (Nat.gcd x.2.1.natAbs x.2.2.natAbs) : ℤ)
  let prim := fun x : V =>
    let r := common x
    (x.1/r,x.2.1/r,x.2.2/r)
  ∀ z q : V, common q ≠ 0 → ip q z=0 → ip (prim q) z=0 := by
  intro V ip common prim z q e h
  obtain ⟨a,b,c⟩ := prim_factor q
  apply mul_left_cancel₀ e
  rw [mul_zero]
  dsimp only [ip] at h ⊢
  rw [a,b,c] at h
  rw [mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc]
  exact h

private theorem parity_conflict (s x y : ℤ) (hs : s%2=1)
    (hx : x%2=0) (he : x%4=y%4) (h3 : x%3=0) (k3 : y%3≠0) :
  let V := ℤ × ℤ × ℤ
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let common := fun x : V => (Nat.gcd x.1.natAbs (Nat.gcd x.2.1.natAbs x.2.2.natAbs) : ℤ)
  let prim := fun x : V =>
    let r := common x
    (x.1/r,x.2.1/r,x.2.2/r)
  let get := fun (R : List V) (i : ℕ) => (R[i]?).getD (0,0,0)
  let parity := fun (Y : List V) (c : ℕ) =>
    let q := get Y (c%32)
    let u := prim q
    decide (common q≠0 ∧ ((u.1%3=0 ∧ u.2.2%3≠0) ∨
      (u.1%4≠0 ∧ (u.1+2*u.2.1+2*u.2.2)%4≠0)))
  ∀ (Y : List V) (c : ℕ), (∀ a ∈ Y, ip a (s,x,y)=0) → parity Y c=true → False := by
  intro V ip common prim get parity Y c h t
  let q := get Y (c%32)
  let w := prim q
  obtain ⟨a,b⟩ := of_decide_eq_true t
  have eq : w.1*s+w.2.1*x+w.2.2*y=0 := prim_zero (s,x,y) q a (plane_zero _ _ _ h)
  rcases b with ⟨u,v⟩|⟨u,v⟩
  · have j := congrArg (fun z : ℤ => z%3) eq
    rw [Int.add_emod, Int.add_emod (w.1*s),Int.mul_emod w.1,Int.mul_emod w.2.1,
      Int.mul_emod w.2.2,u,h3] at j
    change w.2.2%3≠0 at v
    rcases (show y%3=1 ∨ y%3=2 by clear * - k3; omega) with r|r <;>
      rw [r] at j <;> clear * - j v <;> omega
  · have j := congrArg (fun z : ℤ => z%4) eq
    rw [Int.add_emod, Int.add_emod (w.1*s),Int.mul_emod w.1,Int.mul_emod w.2.1,
      Int.mul_emod w.2.2,← he] at j
    change w.1%4≠0 at u
    change (w.1+2*w.2.1+2*w.2.2)%4≠0 at v
    rcases (show s%4=1 ∨ s%4=3 by clear * - hs; omega) with r|r <;>
      rcases (show x%4=0 ∨ x%4=2 by clear * - hx; omega) with l|l <;>
      rw [r,l] at j <;> clear * - j u v <;> omega

private theorem axis_conflict (N : ℕ) (hf : Squarefree N) (s x y : ℤ)
    (hN : 3*s^2+x^2+y^2=(N:ℤ)) (hn : 24000019 < N) :
  let V := ℤ × ℤ × ℤ
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let area := fun u v : V =>
    (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
  let common := fun x : V => (Nat.gcd x.1.natAbs (Nat.gcd x.2.1.natAbs x.2.2.natAbs) : ℤ)
  let prim := fun x : V =>
    let r := common x
    (x.1/r,x.2.1/r,x.2.2/r)
  let get := fun (R : List V) (i : ℕ) => (R[i]?).getD (0,0,0)
  let small := fun (Y : List V) (c : ℕ) =>
    let q := area (get Y (c%32)) (get Y (c/32%32))
    let u := prim q
    let z := 3*u.1^2+u.2.1^2+u.2.2^2
    decide (common q≠0 ∧ 0 < z ∧ z≤24000019)
  ∀ (Y : List V) (c : ℕ), (∀ a ∈ Y, ip a (s,x,y)=0) → small Y c=true → False := by
  intro V ip area common prim get small Y c h t
  let a := get Y (c%32)
  let b := get Y (c/32%32)
  let q := area a b
  let u := prim q
  obtain ⟨hr,hp,hu⟩ := of_decide_eq_true t
  obtain ⟨d,e,f⟩ := prim_factor q
  refine small_axis 24000019 N hf hn s x y hN a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2
    u.1 u.2.1 u.2.2 (common q) hp (by exact hu) hr d e f ?_ ?_
  · exact plane_zero _ _ _ h
  · exact plane_zero _ _ _ h

/- If two rows at p have independent reductions, their common
annihilator is a line. A third row with nonzero determinant on
these two has nonzero value at our primitive input. -/

private theorem using_mark :
  let V := ℤ × ℤ × ℤ
  let J := ℕ × V
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let atD := fun (D : List J) (i : ℕ) => (D[i]?).getD (1,(1,0,0))
  let meets := fun (z : V) (j : J) => (j.1:ℤ) ∣ ip j.2 z
  ∀ (z : V) (D : List J) (i : ℕ), (∀ j ∈ D, meets z j) → meets z (atD D i) := by
  intro V J ip atD meets z D i h
  unfold atD
  cases e : D[i]? with
  | none => exact one_dvd _
  | some j => exact h j (List.mem_of_getElem? e)

private theorem row_unit (N : ℕ) (hf : Squarefree N) (s x y : ℤ)
    (hN : 3*s^2+x^2+y^2=(N:ℤ)) :
  let V := ℤ × ℤ × ℤ
  let J := ℕ × V
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let area := fun u v : V =>
    (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
  let vol := fun a b c : V => ip a (area b c)
  let atD := fun (D : List J) (i : ℕ) => (D[i]?).getD (1,(1,0,0))
  let transverse := fun (D : List J) (r : ℕ) (w : V) =>
    let a := atD D (2*r)
    let b := atD D (2*r+1)
    decide ((a.1=5 ∨ a.1=7 ∨ a.1=17) ∧ a.1=b.1 ∧ ¬(a.1:ℤ)∣vol w a.2 b.2)
  let meets := fun (z : V) (j : J) => (j.1:ℤ) ∣ ip j.2 z
  ∀ (D : List J) (r : ℕ) (w : V), (∀ j ∈ D, meets (s,x,y) j) →
    transverse D r w=true →
    let p := (atD D (2*r)).1
    Nat.Prime p ∧ ¬(p:ℤ)∣ip w (s,x,y) := by
  intro V J ip area vol atD transverse meets D r w h t
  let z := (s,x,y)
  let a := atD D (2*r)
  let b := atD D (2*r+1)
  let p := a.1
  obtain ⟨q,e,nd⟩ := of_decide_eq_true t
  have hp : Nat.Prime p := by
    change p=5 ∨ p=7 ∨ p=17 at q
    rcases q with l|l|l <;> rw [l] <;> decide
  refine ⟨hp,?_⟩
  intro hw
  have ha : (p:ℤ) ∣ ip a.2 z := using_mark z D (2*r) h
  have hb : (b.1:ℤ) ∣ ip b.2 z := using_mark z D (2*r+1) h
  change p=b.1 at e
  rw [← e] at hb
  have kill (u : V) : (p:ℤ) ∣ ip u z := by
    have mul : (p:ℤ) ∣ vol w a.2 b.2 * ip u z := by
      rw [row_dependence u w a.2 b.2 z]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hw _) (dvd_mul_of_dvd_right ha _))
        (dvd_mul_of_dvd_right hb _)
    change ¬(p:ℤ)∣vol w a.2 b.2 at nd
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul,hp.dvd_mul] at mul
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at nd ⊢
    exact mul.resolve_left nd
  rcases primitive_seed p N hp hf s x y hN with k|k|k
  · exact k (by simpa [ip,z] using kill (1,0,0))
  · exact k (by simpa [ip,z] using kill (0,1,0))
  · exact k (by simpa [ip,z] using kill (0,0,1))

private theorem exclude_plane (N : ℕ) (hf : Squarefree N) (s x y : ℤ)
    (hN : 3*s^2+x^2+y^2=(N:ℤ)) :
  let V := ℤ × ℤ × ℤ
  let J := ℕ × V
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let area := fun u v : V =>
    (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
  let vol := fun a b c : V => ip a (area b c)
  let common := fun x : V => (Nat.gcd x.1.natAbs (Nat.gcd x.2.1.natAbs x.2.2.natAbs) : ℤ)
  let prim := fun x : V =>
    let r := common x
    (x.1/r,x.2.1/r,x.2.2/r)
  let get := fun (R : List V) (i : ℕ) => (R[i]?).getD (0,0,0)
  let atD := fun (D : List J) (i : ℕ) => (D[i]?).getD (1,(1,0,0))
  let transverse := fun (D : List J) (r : ℕ) (w : V) =>
    let a := atD D (2*r)
    let b := atD D (2*r+1)
    decide ((a.1=5 ∨ a.1=7 ∨ a.1=17) ∧ a.1=b.1 ∧ ¬(a.1:ℤ)∣vol w a.2 b.2)
  let excluded := fun (Y : List V) (D : List J) (c : ℕ) =>
    let q := get Y (c%32)
    decide (common q≠0) && transverse D (c/32%2) (prim q)
  let meets := fun (z : V) (j : J) => (j.1:ℤ) ∣ ip j.2 z
  ∀ (D : List J) (Y : List V) (c : ℕ), (∀ j ∈ D, meets (s,x,y) j) →
    (∀ u ∈ Y, ip u (s,x,y)=0) → excluded Y D c=true → False := by
  intro V J ip area vol common prim get atD transverse excluded meets D Y c h k t
  obtain ⟨p,v⟩ := (Bool.and_eq_true _ _).mp t
  let q := get Y (c%32)
  have e := prim_zero (s,x,y) q (of_decide_eq_true p) (plane_zero _ _ _ k)
  apply (row_unit N hf s x y hN D (c/32%2) (prim q) h v).2
  rw [e]
  exact dvd_zero _

/- At a rotation, check the norm identity and use two coprime
congruences to divide all three output entries. The two excluded
regions give two strict rows each. A return gives two equations,
since reduction modulo four and three fixes two of the signs. -/

private theorem carry_row :
  let V := ℤ × ℤ × ℤ
  let J := ℕ × V
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let row := fun (m : J) (u : V) =>
    let x := m.2
    let z := if x.1=1 then u.1 else if x.2.1=1 then u.2.1 else u.2.2
    decide ((m.1:ℤ) ∣ u.1-z*x.1 ∧ (m.1:ℤ) ∣ u.2.1-z*x.2.1 ∧ (m.1:ℤ) ∣ u.2.2-z*x.2.2)
  let meets := fun (z : V) (j : J) => (j.1:ℤ) ∣ ip j.2 z
  ∀ (z : V) (m : J) (u : V), meets z m → row m u=true → (m.1:ℤ) ∣ ip u z := by
  intro V J ip row meets z m u h t
  let w := m.2
  let d := if w.1=1 then u.1 else if w.2.1=1 then u.2.1 else u.2.2
  obtain ⟨l,b,c⟩ := of_decide_eq_true t
  have e : ip u z=d*ip w z+
      ((u.1-d*w.1)*z.1+(u.2.1-d*w.2.1)*z.2.1+(u.2.2-d*w.2.2)*z.2.2) := by
    dsimp only [ip]
    ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right h _)
    (dvd_add (dvd_add (dvd_mul_of_dvd_left l _) (dvd_mul_of_dvd_left b _))
      (dvd_mul_of_dvd_left c _))

private theorem merge_rows (m n : ℕ) (h : Nat.gcd m n=1)
    (a : ℤ) (hm : (m:ℤ)∣a) (hn : (n:ℤ)∣a) : (m:ℤ)*n ∣ a := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hm hn
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h hm hn

set_option maxHeartbeats 900000 in
private theorem image_alternatives (N : ℕ) (s x y : ℤ) (hN : 3*s^2+x^2+y^2=(N:ℤ))
    (hs : s%2=1) (hx : x%2=0) (hy : y%2=0) (h3 : x%3=0) (k3 : y%3≠0)
    (block : ∀ t u v : ℤ, u%3=0 → 3*t^2+u^2+v^2=(N:ℤ) →
      (-v < u ∧ u < v) ∨ (v < u ∧ u< -v) ∨ ((t=s ∨ t= -s) ∧ (v=y ∨ v= -y))) :
  let V := ℤ × ℤ × ℤ
  let J := ℕ × V
  let plus := fun u v : V => (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
  let neg := fun u : V => (-u.1,-u.2.1,-u.2.2)
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let row := fun (m : J) (u : V) =>
    let x := m.2
    let z := if x.1=1 then u.1 else if x.2.1=1 then u.2.1 else u.2.2
    decide ((m.1:ℤ) ∣ u.1-z*x.1 ∧ (m.1:ℤ) ∣ u.2.1-z*x.2.1 ∧ (m.1:ℤ) ∣ u.2.2-z*x.2.2)
  let allowed := fun (m n : J) (a b c : V) =>
    let k := (m.1:ℤ)*n.1
    row m a && row m b && row m c && row n a && row n b && row n c &&
    decide (Nat.gcd m.1 n.1=1 ∧ 0 < k ∧ k%2=1 ∧ k%3≠0 ∧ (a.1-k)%4=0 ∧
      a.2.1%2=0 ∧ a.2.2%2=0 ∧ b.1%3=0 ∧ b.2.2%3=0 ∧ c.1%3=0 ∧ (c.2.2-k)%3=0 ∧
      3*a.1^2+b.1^2+c.1^2=3*k^2 ∧ 3*a.2.1^2+b.2.1^2+c.2.1^2=k^2 ∧
      3*a.2.2^2+b.2.2^2+c.2.2^2=k^2 ∧ 3*a.1*a.2.1+b.1*b.2.1+c.1*c.2.1=0 ∧
      3*a.1*a.2.2+b.1*b.2.2+c.1*c.2.2=0 ∧ 3*a.2.1*a.2.2+b.2.1*b.2.2+c.2.1*c.2.2=0)
  let meets := fun (z : V) (j : J) => (j.1:ℤ) ∣ ip j.2 z
  ∀ (m n : J) (a b c : V), meets (s,x,y) m → meets (s,x,y) n → allowed m n a b c=true →
    let z := (s,x,y)
    let L := plus c b
    let U := plus c (neg b)
    let k := ((m.1*n.1:ℕ):ℤ)
    (0 < ip L z ∧ 0 < ip U z) ∨ (0 < ip (neg L) z ∧ 0 < ip (neg U) z) ∨
      (ip (plus a (-k,0,0)) z=0 ∧ ip (plus c (0,0,-k)) z=0) := by
  intro V J plus neg ip row allowed meets m n a b c hm hn ok z L U k
  dsimp only [allowed] at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨ma,mb⟩,mc⟩,na⟩,nb⟩,nc⟩,test⟩ := ok
  obtain ⟨cp,hk,ho,hu,ha,hb,hc,hd,hf,hg,hi,z₁,z₂,z₃,z₄,z₅,z₆⟩ := of_decide_eq_true test
  obtain ⟨t,ht⟩ := merge_rows m.1 n.1 cp _ (carry_row z m a hm ma) (carry_row z n a hn na)
  obtain ⟨u,uu⟩ := merge_rows m.1 n.1 cp _ (carry_row z m b hm mb) (carry_row z n b hn nb)
  obtain ⟨v,vv⟩ := merge_rows m.1 n.1 cp _ (carry_row z m c hm mc) (carry_row z n c hn nc)
  let r := (m.1:ℤ)*n.1
  have kr : k=r := Nat.cast_mul _ _
  dsimp only [ip,z] at ht uu vv
  have eq : 3*t^2+u^2+v^2=(N:ℤ) := by
    have f := motion_norm s x y r a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 c.1 c.2.1 c.2.2
      z₁ z₂ z₃ z₄ z₅ z₆
    rw [ht,uu,vv,hN] at f
    apply mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hk))
    dsimp only [r] at f
    linarith only [f]
  have xu : u%3=0 := by
    have e : (r*u)%3=0 := by
      unfold r
      rw [← uu,Int.add_emod,Int.add_emod (b.1*s),Int.mul_emod b.1,Int.mul_emod b.2.1,
        Int.mul_emod b.2.2,hd,h3,hf]
      simp
    rw [Int.mul_emod] at e
    change r%3≠0 at hu
    rcases (show r%3=1 ∨ r%3=2 by clear * - hu; omega) with g|g <;>
      rw [g] at e <;> clear * - e <;> omega
  have l : ip L z=r*(v+u) := by dsimp only [ip,L,plus,z,r]; linarith only [uu,vv]
  have j : ip U z=r*(v-u) := by dsimp only [ip,U,plus,neg,z,r]; linarith only [uu,vv]
  rcases block t u v xu eq with ⟨b₁,b₂⟩|⟨b₁,b₂⟩|⟨b₁,b₂⟩
  · left
    rw [l,j]
    exact ⟨mul_pos hk (by omega),mul_pos hk (by omega)⟩
  · right; left
    have inv (w : V) : ip (neg w) z= -ip w z := by dsimp only [ip,neg]; ring
    rw [inv,inv,l,j]
    exact ⟨neg_pos.mpr (mul_neg_of_pos_of_neg hk (by omega)),
      neg_pos.mpr (mul_neg_of_pos_of_neg hk (by omega))⟩
  · have tt : t=s := b₁.resolve_right (fun e =>
      first_sign s x y r a.1 a.2.1 a.2.2 hs hx hy ho ha hb hc (e ▸ ht))
    have tv : v=y := b₂.resolve_right (fun e =>
      last_sign s x y r c.1 c.2.1 c.2.2 h3 k3 hu hg hi (e ▸ vv))
    rw [tt] at ht
    rw [tv] at vv
    right; right
    rw [kr]
    dsimp only [ip,plus,z,r]
    constructor <;> linarith only [ht,vv]

/- A lift replaces a congruence by a stronger one. The new row
differs from the old by a multiple of the old modulus. At least
one of p such choices must work by invertibility modulo p.
The scan reads these p subtrees in order. -/

private theorem finite_shift (p : ℕ) (hp : p.Prime) (a b : ℤ) (hb : ¬(p:ℤ) ∣ b) :
    ∃ i : ℕ, i < p ∧ (p:ℤ) ∣ a+i*b := by
  have : Fact p.Prime := ⟨hp⟩
  let c := -(a:ZMod p)/(b:ZMod p)
  have nb : (b:ZMod p)≠0 := fun e => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
  refine ⟨c.val,ZMod.val_lt c,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  unfold c
  rw [div_mul_cancel₀ _ nb,add_neg_cancel]

private theorem lift_mark :
  let V := ℤ × ℤ × ℤ
  let J := ℕ × V
  let plus := fun u v : V => (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
  let times := fun (d : ℤ) (u : V) => (d*u.1,d*u.2.1,d*u.2.2)
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let meets := fun (z : V) (j : J) => (j.1:ℤ) ∣ ip j.2 z
  ∀ (z : V) (h : J) (p : ℕ) (u v : V), meets z h → p.Prime → ¬ (p:ℤ) ∣ ip v z →
    ∃ i : ℕ, i < p ∧ meets z (h.1*p,plus h.2 (times h.1 (plus u (times i v)))) := by
  intro V J plus times ip meets z h p u v d hp hv
  obtain ⟨k,hk⟩ := d
  obtain ⟨i,hi,r,hr⟩ := finite_shift p hp (k+ip u z) (ip v z) hv
  refine ⟨i,hi,r,?_⟩
  have add (a b : V) : ip (plus a b) z=ip a z+ip b z := by dsimp only [ip,plus]; ring
  have mul (s : ℤ) (a : V) : ip (times s a) z=s*ip a z := by dsimp only [ip,times]; ring
  dsimp only
  rw [add,mul,add,mul,hk,Nat.cast_mul]
  linarith only [congrArg (fun t : ℤ => (h.1:ℤ)*t) hr]

private theorem scan_success :
  let scan := fun (p : ℕ) (f : ℕ → ℕ → Option ℕ) (s : ℕ) =>
    Nat.rec (motive := fun _ => Option ℕ) (some s) (fun i u => u.bind (f i)) p
  ∀ (p : ℕ) (f : ℕ → ℕ → Option ℕ) (x y : ℕ), scan p f x=some y →
    ∀ i : ℕ, i < p → ∃ a b : ℕ, f i a=some b := by
  intro scan p f x
  induction p with
  | zero => intro y h i hi; omega
  | succ p ih =>
    intro y h i hi
    change (scan p f x).bind (f p)=some y at h
    obtain ⟨v,e,hv⟩ := Option.bind_eq_some_iff.mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact ⟨v,y,hv⟩
    · exact ih v e i lt

private theorem extend_valid (N : ℕ) (hf : Squarefree N) (s x y : ℤ)
    (hN : 3*s^2+x^2+y^2=(N:ℤ)) :
  let V := ℤ × ℤ × ℤ
  let J := ℕ × V
  let plus := fun u v : V => (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
  let times := fun (d : ℤ) (u : V) => (d*u.1,d*u.2.1,d*u.2.2)
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let area := fun u v : V =>
    (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
  let vol := fun a b c : V => ip a (area b c)
  let atD := fun (D : List J) (i : ℕ) => (D[i]?).getD (1,(1,0,0))
  let transverse := fun (D : List J) (r : ℕ) (w : V) =>
    let a := atD D (2*r)
    let b := atD D (2*r+1)
    decide ((a.1=5 ∨ a.1=7 ∨ a.1=17) ∧ a.1=b.1 ∧ ¬(a.1:ℤ)∣vol w a.2 b.2)
  let scan := fun (p : ℕ) (f : ℕ → ℕ → Option ℕ) (s : ℕ) =>
    Nat.rec (motive := fun _ => Option ℕ) (some s) (fun i u => u.bind (f i)) p
  let bits := fun (c : ℕ) => (((c%32:ℕ):ℤ),(((c/32)%32:ℕ):ℤ),(((c/1024)%32:ℕ):ℤ))
  let Check := List V → List V → List J → ℕ → Option ℕ
  let extend := fun (next : Check) (R Y : List V) (D : List J) (c : ℕ) =>
    let r := c%2
    let h := atD D (c/2%16)
    let p := (atD D (2*r)).1
    let u := bits (c/32)
    let v := bits (c/1048576)
    if transverse D r v then
      scan p (fun i => next R Y (D++[(h.1*p,plus h.2 (times h.1 (plus u (times i v))))]))
        (c/34359738368)
    else none
  let meets := fun (z : V) (j : J) => (j.1:ℤ) ∣ ip j.2 z
  let feasible := fun (z : V) (R Y : List V) (D : List J) =>
    (∀ a ∈ R, 0 < ip a z) ∧ (∀ a ∈ Y, ip a z=0) ∧ (∀ j ∈ D, meets z j)
  let valid := fun (z : V) (f : Check) =>
    ∀ (R Y : List V) (D : List J) (n m : ℕ),
      feasible z R Y D → f R Y D n = some m → False
  ∀ next : Check, valid (s,x,y) next → valid (s,x,y) (extend next) := by
  intro V J plus times ip area vol atD transverse scan bits Check extend meets feasible valid next ih R Y D c m H eq
  dsimp only [extend] at eq
  split at eq
  next test =>
    let r := c%2
    let h := atD D (c/2%16)
    let p := (atD D (2*r)).1
    let u := bits (c/32)
    let v := bits (c/1048576)
    obtain ⟨hp,hv⟩ := row_unit N hf s x y hN D r v H.2.2 test
    obtain ⟨i,hi,k⟩ := lift_mark (s,x,y) h p u v (using_mark _ _ _ H.2.2) hp hv
    obtain ⟨a,b,t⟩ := scan_success _ _ _ _ eq i hi
    refine ih _ _ _ a b ⟨H.1,H.2.1,?_⟩ t
    intro j hj
    rcases List.mem_append.mp hj with l|l
    · exact H.2.2 _ l
    · rw [List.mem_singleton.mp l]
      exact k
  next => contradiction

/- To shorten the certificate, each of the two tables supplies a
natural number book. The first 127 slots, each 128 bits, encode
frequent matrices. Index 127 means that the matrix is supplied
inline. At bit 16384 begin 128 slots of 24 bits for frequent
conflicts of four rows. The validity proof works for any book.
It checks the decoded entries exactly like the inline ones. -/
private theorem rotate_valid (book N : ℕ) (s x y : ℤ) (hN : 3*s^2+x^2+y^2=(N:ℤ))
    (hs : s%2=1) (hx : x%2=0) (hy : y%2=0) (h3 : x%3=0) (k3 : y%3≠0)
    (block : ∀ t u v : ℤ, u%3=0 → 3*t^2+u^2+v^2=(N:ℤ) →
      (-v < u ∧ u < v) ∨ (v < u ∧ u< -v) ∨ ((t=s ∨ t= -s) ∧ (v=y ∨ v= -y))) :
  let V := ℤ × ℤ × ℤ
  let J := ℕ × V
  let plus := fun u v : V => (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
  let neg := fun u : V => (-u.1,-u.2.1,-u.2.2)
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let atD := fun (D : List J) (i : ℕ) => (D[i]?).getD (1,(1,0,0))
  let row := fun (m : J) (u : V) =>
    let x := m.2
    let z := if x.1=1 then u.1 else if x.2.1=1 then u.2.1 else u.2.2
    decide ((m.1:ℤ) ∣ u.1-z*x.1 ∧ (m.1:ℤ) ∣ u.2.1-z*x.2.1 ∧ (m.1:ℤ) ∣ u.2.2-z*x.2.2)
  let allowed := fun (m n : J) (a b c : V) =>
    let k := (m.1:ℤ)*n.1
    row m a && row m b && row m c && row n a && row n b && row n c &&
    decide (Nat.gcd m.1 n.1=1 ∧ 0 < k ∧ k%2=1 ∧ k%3≠0 ∧ (a.1-k)%4=0 ∧
      a.2.1%2=0 ∧ a.2.2%2=0 ∧ b.1%3=0 ∧ b.2.2%3=0 ∧ c.1%3=0 ∧ (c.2.2-k)%3=0 ∧
      3*a.1^2+b.1^2+c.1^2=3*k^2 ∧ 3*a.2.1^2+b.2.1^2+c.2.1^2=k^2 ∧
      3*a.2.2^2+b.2.2^2+c.2.2^2=k^2 ∧ 3*a.1*a.2.1+b.1*b.2.1+c.1*c.2.1=0 ∧
      3*a.1*a.2.2+b.1*b.2.2+c.1*c.2.2=0 ∧ 3*a.2.1*a.2.2+b.2.1*b.2.2+c.2.1*c.2.2=0)
  let unpack := fun (k c : ℕ) =>
    let w := 4*k+1
    let e := (2*k:ℤ)
    (((c%w:ℕ):ℤ)-e,(((c/w)%w:ℕ):ℤ)-e,(((c/(w*w))%w:ℕ):ℤ)-e)
  let Check := List V → List V → List J → ℕ → Option ℕ
  let rotate := fun (next : Check) (R Y : List V) (D : List J) (c : ℕ) =>
    let m := atD D (c%16)
    let n := atD D (c/16%16)
    let k := m.1*n.1
    let w := (4*k+1)^3
    let pos := c/256%128
    let z := if pos=127 then c/32768 else (book >>> (128*pos))%340282366920938463463374607431768211456
    let a := unpack k z
    let b := unpack k (z/w)
    let f := unpack k (z/(w*w))
    let L := plus f b
    let U := plus f (neg b)
    if allowed m n a b f then
      (next (L::U::R) Y D (if pos=127 then z/(w*w*w) else c/32768)).bind fun s =>
        (next (neg L::neg U::R) Y D s).bind fun t =>
          next R (plus a (-(k:ℤ),0,0)::plus f (0,0,-(k:ℤ))::Y) D t
    else none
  let meets := fun (z : V) (j : J) => (j.1:ℤ) ∣ ip j.2 z
  let feasible := fun (z : V) (R Y : List V) (D : List J) =>
    (∀ a ∈ R, 0 < ip a z) ∧ (∀ a ∈ Y, ip a z=0) ∧ (∀ j ∈ D, meets z j)
  let valid := fun (z : V) (f : Check) =>
    ∀ (R Y : List V) (D : List J) (n m : ℕ),
      feasible z R Y D → f R Y D n = some m → False
  ∀ next : Check, valid (s,x,y) next → valid (s,x,y) (rotate next) := by
  intro V J plus neg ip atD row allowed unpack Check rotate meets feasible valid next ih R Y D c v H e
  let m := atD D (c%16)
  let n := atD D (c/16%16)
  let k := m.1*n.1
  let w := (4*k+1)^3
  let pos := c/256%128
  let z := if pos=127 then c/32768 else (book >>> (128*pos))%340282366920938463463374607431768211456
  let a := unpack k z
  let b := unpack k (z/w)
  let f := unpack k (z/(w*w))
  let L := plus f b
  let U := plus f (neg b)
  dsimp only [rotate] at e
  by_cases t : allowed m n a b f = true
  · rw [if_pos t] at e
    obtain ⟨s₁,t₁,e'⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨s₂,t₂,t₃⟩ := Option.bind_eq_some_iff.mp e'
    have choices :=  image_alternatives N s x y hN hs hx hy h3 k3 block m n a b f
      (using_mark _ _ _ H.2.2) (using_mark _ _ _ H.2.2) t
    rcases choices with ⟨l,u⟩|⟨l,u⟩|⟨l,u⟩
    · refine ih _ _ _ _ _ ⟨?_,H.2⟩ t₁
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl|rfl|hd
      · exact l
      · exact u
      · exact H.1 d hd
    · refine ih _ _ _ _ _ ⟨?_,H.2⟩ t₂
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl|rfl|hd
      · exact l
      · exact u
      · exact H.1 d hd
    · refine ih _ _ _ _ _ ⟨H.1,?_,H.2.2⟩ t₃
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl|rfl|hd
      · exact l
      · exact u
      · exact H.2.1 d hd
  rw [if_neg t] at e
  contradiction

/- The low three bits of the program choose the rule. The four
leaf types are followed by rotation and lifting. A successful
subtree returns the unread part of the natural number. Validity
means that no successful check is possible at a feasible state. -/

set_option maxHeartbeats 1600000 in
private theorem step_valid (book N : ℕ) (s x y : ℤ) (hN : 3*s^2+x^2+y^2=(N:ℤ))
    (hs : s%2=1) (hx : x%2=0) (hy : y%2=0) (h3 : x%3=0) (k3 : y%3≠0)
    (block : ∀ t u v : ℤ, u%3=0 → 3*t^2+u^2+v^2=(N:ℤ) →
      (-v < u ∧ u < v) ∨ (v < u ∧ u< -v) ∨ ((t=s ∨ t= -s) ∧ (v=y ∨ v= -y)))
    (hf : Squarefree N) (hn : 24000019 < N) (he : x%4=y%4) (sz : 0 < s) :
  let V := ℤ × ℤ × ℤ
  let J := ℕ × V
  let plus := fun u v : V => (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
  let neg := fun u : V => (-u.1,-u.2.1,-u.2.2)
  let times := fun (d : ℤ) (u : V) => (d*u.1,d*u.2.1,d*u.2.2)
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let area := fun u v : V =>
    (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
  let vol := fun a b c : V => ip a (area b c)
  let common := fun x : V => (Nat.gcd x.1.natAbs (Nat.gcd x.2.1.natAbs x.2.2.natAbs) : ℤ)
  let prim := fun x : V =>
    let r := common x
    (x.1/r,x.2.1/r,x.2.2/r)
  let unit := fun (R : List V) (i : ℕ) => (R[i]?).getD (1,0,0)
  let get := fun (R : List V) (i : ℕ) => (R[i]?).getD (0,0,0)
  let atD := fun (D : List J) (i : ℕ) => (D[i]?).getD (1,(1,0,0))
  let conflict := fun (R Y : List V) (c : ℕ) =>
    let rows := R++Y++Y.map neg
    let a := unit R (c%64)
    let b := get rows (c/64%64)
    let d := get rows (c/4096%64)
    let e := get rows (c/262144%64)
    decide (0 < vol b d e ∧ vol a d e≤0 ∧ vol b a e≤0 ∧ vol b d a≤0)
  let small := fun (Y : List V) (c : ℕ) =>
    let q := area (get Y (c%32)) (get Y (c/32%32))
    let u := prim q
    let z := 3*u.1^2+u.2.1^2+u.2.2^2
    decide (common q≠0 ∧ 0 < z ∧ z≤24000019)
  let parity := fun (Y : List V) (c : ℕ) =>
    let q := get Y (c%32)
    let u := prim q
    decide (common q≠0 ∧ ((u.1%3=0 ∧ u.2.2%3≠0) ∨
      (u.1%4≠0 ∧ (u.1+2*u.2.1+2*u.2.2)%4≠0)))
  let transverse := fun (D : List J) (r : ℕ) (w : V) =>
    let a := atD D (2*r)
    let b := atD D (2*r+1)
    decide ((a.1=5 ∨ a.1=7 ∨ a.1=17) ∧ a.1=b.1 ∧ ¬(a.1:ℤ)∣vol w a.2 b.2)
  let excluded := fun (Y : List V) (D : List J) (c : ℕ) =>
    let q := get Y (c%32)
    decide (common q≠0) && transverse D (c/32%2) (prim q)
  let row := fun (m : J) (u : V) =>
    let x := m.2
    let z := if x.1=1 then u.1 else if x.2.1=1 then u.2.1 else u.2.2
    decide ((m.1:ℤ) ∣ u.1-z*x.1 ∧ (m.1:ℤ) ∣ u.2.1-z*x.2.1 ∧ (m.1:ℤ) ∣ u.2.2-z*x.2.2)
  let allowed := fun (m n : J) (a b c : V) =>
    let k := (m.1:ℤ)*n.1
    row m a && row m b && row m c && row n a && row n b && row n c &&
    decide (Nat.gcd m.1 n.1=1 ∧ 0 < k ∧ k%2=1 ∧ k%3≠0 ∧ (a.1-k)%4=0 ∧
      a.2.1%2=0 ∧ a.2.2%2=0 ∧ b.1%3=0 ∧ b.2.2%3=0 ∧ c.1%3=0 ∧ (c.2.2-k)%3=0 ∧
      3*a.1^2+b.1^2+c.1^2=3*k^2 ∧ 3*a.2.1^2+b.2.1^2+c.2.1^2=k^2 ∧
      3*a.2.2^2+b.2.2^2+c.2.2^2=k^2 ∧ 3*a.1*a.2.1+b.1*b.2.1+c.1*c.2.1=0 ∧
      3*a.1*a.2.2+b.1*b.2.2+c.1*c.2.2=0 ∧ 3*a.2.1*a.2.2+b.2.1*b.2.2+c.2.1*c.2.2=0)
  let scan := fun (p : ℕ) (f : ℕ → ℕ → Option ℕ) (s : ℕ) =>
    Nat.rec (motive := fun _ => Option ℕ) (some s) (fun i u => u.bind (f i)) p
  let bits := fun (c : ℕ) => (((c%32:ℕ):ℤ),(((c/32)%32:ℕ):ℤ),(((c/1024)%32:ℕ):ℤ))
  let unpack := fun (k c : ℕ) =>
    let w := 4*k+1
    let e := (2*k:ℤ)
    (((c%w:ℕ):ℤ)-e,(((c/w)%w:ℕ):ℤ)-e,(((c/(w*w))%w:ℕ):ℤ)-e)
  let Check := List V → List V → List J → ℕ → Option ℕ
  let extend := fun (next : Check) (R Y : List V) (D : List J) (c : ℕ) =>
    let r := c%2
    let h := atD D (c/2%16)
    let p := (atD D (2*r)).1
    let u := bits (c/32)
    let v := bits (c/1048576)
    if transverse D r v then
      scan p (fun i => next R Y (D++[(h.1*p,plus h.2 (times h.1 (plus u (times i v))))]))
        (c/34359738368)
    else none
  let rotate := fun (next : Check) (R Y : List V) (D : List J) (c : ℕ) =>
    let m := atD D (c%16)
    let n := atD D (c/16%16)
    let k := m.1*n.1
    let w := (4*k+1)^3
    let pos := c/256%128
    let z := if pos=127 then c/32768 else (book >>> (128*pos))%340282366920938463463374607431768211456
    let a := unpack k z
    let b := unpack k (z/w)
    let f := unpack k (z/(w*w))
    let L := plus f b
    let U := plus f (neg b)
    if allowed m n a b f then
      (next (L::U::R) Y D (if pos=127 then z/(w*w*w) else c/32768)).bind fun s =>
        (next (neg L::neg U::R) Y D s).bind fun t =>
          next R (plus a (-(k:ℤ),0,0)::plus f (0,0,-(k:ℤ))::Y) D t
    else none
  let step := fun (next : Check) (R Y : List V) (D : List J) (x : ℕ) =>
    let c := x/8
    if x%8=0 then if conflict R Y c then some (c/16777216) else none
    else if x%8=1 then if small Y c then some (c/1024) else none
    else if x%8=2 then if parity Y c then some (c/32) else none
    else if x%8=3 then if excluded Y D c then some (c/64) else none
    else if x%8=4 then rotate next R Y D c
    else if x%8=5 then extend next R Y D c
    else if x%8=6 then
      if conflict R Y ((book >>> (16384+24*(c%128)))%16777216) then some (c/128) else none
    else none
  let meets := fun (z : V) (j : J) => (j.1:ℤ) ∣ ip j.2 z
  let feasible := fun (z : V) (R Y : List V) (D : List J) =>
    (∀ a ∈ R, 0 < ip a z) ∧ (∀ a ∈ Y, ip a z=0) ∧ (∀ j ∈ D, meets z j)
  let valid := fun (z : V) (f : Check) =>
    ∀ (R Y : List V) (D : List J) (n m : ℕ),
      feasible z R Y D → f R Y D n = some m → False
  ∀ next : Check, valid (s,x,y) next → valid (s,x,y) (step next) := by
  intro V J plus neg times ip area vol common prim unit get atD conflict small parity transverse excluded row allowed scan bits unpack Check extend rotate step meets feasible valid next ih R Y D n v H e
  dsimp only [step] at e
  split at e
  · split at e
    next t => exact rows_conflict R Y (s,x,y) (n/8) sz H.1 H.2.1 t
    next => contradiction
  split at e
  · split at e
    next t => exact axis_conflict N hf s x y hN hn Y (n/8) H.2.1 t
    next => contradiction
  split at e
  · split at e
    next t => exact parity_conflict s x y hs hx he h3 k3 Y (n/8) H.2.1 t
    next => contradiction
  split at e
  · split at e
    next t => exact exclude_plane N hf s x y hN D Y (n/8) H.2.2 H.2.1 t
    next => contradiction
  split at e
  · exact rotate_valid book N s x y hN hs hx hy h3 k3 block next ih R Y D (n/8) v H e
  split at e
  · exact extend_valid N hf s x y hN next ih R Y D (n/8) v H e
  split at e
  · split at e
    next t => exact rows_conflict R Y (s,x,y) ((book >>> (16384+24*(n/8%128)))%16777216) sz H.1 H.2.1 t
    next => contradiction
  contradiction

set_option maxHeartbeats 1600000 in
private theorem valid_run (book N : ℕ) (s x y : ℤ) (hN : 3*s^2+x^2+y^2=(N:ℤ))
    (hs : s%2=1) (hx : x%2=0) (hy : y%2=0) (h3 : x%3=0) (k3 : y%3≠0)
    (block : ∀ t u v : ℤ, u%3=0 → 3*t^2+u^2+v^2=(N:ℤ) →
      (-v < u ∧ u < v) ∨ (v < u ∧ u< -v) ∨ ((t=s ∨ t= -s) ∧ (v=y ∨ v= -y)))
    (hf : Squarefree N) (hn : 24000019 < N) (he : x%4=y%4) (sz : 0 < s) (xy : y < x) (yz : 0 < y) :
  let V := ℤ × ℤ × ℤ
  let J := ℕ × V
  let plus := fun u v : V => (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
  let neg := fun u : V => (-u.1,-u.2.1,-u.2.2)
  let times := fun (d : ℤ) (u : V) => (d*u.1,d*u.2.1,d*u.2.2)
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let area := fun u v : V =>
    (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
  let vol := fun a b c : V => ip a (area b c)
  let common := fun x : V => (Nat.gcd x.1.natAbs (Nat.gcd x.2.1.natAbs x.2.2.natAbs) : ℤ)
  let prim := fun x : V =>
    let r := common x
    (x.1/r,x.2.1/r,x.2.2/r)
  let unit := fun (R : List V) (i : ℕ) => (R[i]?).getD (1,0,0)
  let get := fun (R : List V) (i : ℕ) => (R[i]?).getD (0,0,0)
  let atD := fun (D : List J) (i : ℕ) => (D[i]?).getD (1,(1,0,0))
  let conflict := fun (R Y : List V) (c : ℕ) =>
    let rows := R++Y++Y.map neg
    let a := unit R (c%64)
    let b := get rows (c/64%64)
    let d := get rows (c/4096%64)
    let e := get rows (c/262144%64)
    decide (0 < vol b d e ∧ vol a d e≤0 ∧ vol b a e≤0 ∧ vol b d a≤0)
  let small := fun (Y : List V) (c : ℕ) =>
    let q := area (get Y (c%32)) (get Y (c/32%32))
    let u := prim q
    let z := 3*u.1^2+u.2.1^2+u.2.2^2
    decide (common q≠0 ∧ 0 < z ∧ z≤24000019)
  let parity := fun (Y : List V) (c : ℕ) =>
    let q := get Y (c%32)
    let u := prim q
    decide (common q≠0 ∧ ((u.1%3=0 ∧ u.2.2%3≠0) ∨
      (u.1%4≠0 ∧ (u.1+2*u.2.1+2*u.2.2)%4≠0)))
  let transverse := fun (D : List J) (r : ℕ) (w : V) =>
    let a := atD D (2*r)
    let b := atD D (2*r+1)
    decide ((a.1=5 ∨ a.1=7 ∨ a.1=17) ∧ a.1=b.1 ∧ ¬(a.1:ℤ)∣vol w a.2 b.2)
  let excluded := fun (Y : List V) (D : List J) (c : ℕ) =>
    let q := get Y (c%32)
    decide (common q≠0) && transverse D (c/32%2) (prim q)
  let row := fun (m : J) (u : V) =>
    let x := m.2
    let z := if x.1=1 then u.1 else if x.2.1=1 then u.2.1 else u.2.2
    decide ((m.1:ℤ) ∣ u.1-z*x.1 ∧ (m.1:ℤ) ∣ u.2.1-z*x.2.1 ∧ (m.1:ℤ) ∣ u.2.2-z*x.2.2)
  let allowed := fun (m n : J) (a b c : V) =>
    let k := (m.1:ℤ)*n.1
    row m a && row m b && row m c && row n a && row n b && row n c &&
    decide (Nat.gcd m.1 n.1=1 ∧ 0 < k ∧ k%2=1 ∧ k%3≠0 ∧ (a.1-k)%4=0 ∧
      a.2.1%2=0 ∧ a.2.2%2=0 ∧ b.1%3=0 ∧ b.2.2%3=0 ∧ c.1%3=0 ∧ (c.2.2-k)%3=0 ∧
      3*a.1^2+b.1^2+c.1^2=3*k^2 ∧ 3*a.2.1^2+b.2.1^2+c.2.1^2=k^2 ∧
      3*a.2.2^2+b.2.2^2+c.2.2^2=k^2 ∧ 3*a.1*a.2.1+b.1*b.2.1+c.1*c.2.1=0 ∧
      3*a.1*a.2.2+b.1*b.2.2+c.1*c.2.2=0 ∧ 3*a.2.1*a.2.2+b.2.1*b.2.2+c.2.1*c.2.2=0)
  let scan := fun (p : ℕ) (f : ℕ → ℕ → Option ℕ) (s : ℕ) =>
    Nat.rec (motive := fun _ => Option ℕ) (some s) (fun i u => u.bind (f i)) p
  let bits := fun (c : ℕ) => (((c%32:ℕ):ℤ),(((c/32)%32:ℕ):ℤ),(((c/1024)%32:ℕ):ℤ))
  let unpack := fun (k c : ℕ) =>
    let w := 4*k+1
    let e := (2*k:ℤ)
    (((c%w:ℕ):ℤ)-e,(((c/w)%w:ℕ):ℤ)-e,(((c/(w*w))%w:ℕ):ℤ)-e)
  let Check := List V → List V → List J → ℕ → Option ℕ
  let extend := fun (next : Check) (R Y : List V) (D : List J) (c : ℕ) =>
    let r := c%2
    let h := atD D (c/2%16)
    let p := (atD D (2*r)).1
    let u := bits (c/32)
    let v := bits (c/1048576)
    if transverse D r v then
      scan p (fun i => next R Y (D++[(h.1*p,plus h.2 (times h.1 (plus u (times i v))))]))
        (c/34359738368)
    else none
  let rotate := fun (next : Check) (R Y : List V) (D : List J) (c : ℕ) =>
    let m := atD D (c%16)
    let n := atD D (c/16%16)
    let k := m.1*n.1
    let w := (4*k+1)^3
    let pos := c/256%128
    let z := if pos=127 then c/32768 else (book >>> (128*pos))%340282366920938463463374607431768211456
    let a := unpack k z
    let b := unpack k (z/w)
    let f := unpack k (z/(w*w))
    let L := plus f b
    let U := plus f (neg b)
    if allowed m n a b f then
      (next (L::U::R) Y D (if pos=127 then z/(w*w*w) else c/32768)).bind fun s =>
        (next (neg L::neg U::R) Y D s).bind fun t =>
          next R (plus a (-(k:ℤ),0,0)::plus f (0,0,-(k:ℤ))::Y) D t
    else none
  let step := fun (next : Check) (R Y : List V) (D : List J) (x : ℕ) =>
    let c := x/8
    if x%8=0 then if conflict R Y c then some (c/16777216) else none
    else if x%8=1 then if small Y c then some (c/1024) else none
    else if x%8=2 then if parity Y c then some (c/32) else none
    else if x%8=3 then if excluded Y D c then some (c/64) else none
    else if x%8=4 then rotate next R Y D c
    else if x%8=5 then extend next R Y D c
    else if x%8=6 then
      if conflict R Y ((book >>> (16384+24*(c%128)))%16777216) then some (c/128) else none
    else none
  let check := fun n : ℕ =>
    Nat.repeat step n (fun _ _ _ _ => (none : Option ℕ))
  let run := fun (D : List J) (x : ℕ) =>
    (check 16 [(1,0,0),(0,1,-1),(0,0,1)] [] D x).isSome
  let meets := fun (z : V) (j : J) => (j.1:ℤ) ∣ ip j.2 z
  ∀ (D : List J) (n : ℕ), (∀ j ∈ D, meets (s,x,y) j) → run D n=true → False := by
  intro V J plus neg times ip area vol common prim unit get atD conflict small parity transverse excluded row allowed scan bits unpack Check extend rotate step check run meets D n marks success
  let feasible := fun (z : V) (R Y : List V) (D : List J) =>
    (∀ a ∈ R, 0 < ip a z) ∧ (∀ a ∈ Y, ip a z=0) ∧ (∀ j ∈ D, meets z j)
  let valid := fun (z : V) (f : Check) =>
    ∀ (R Y : List V) (D : List J) (n m : ℕ),
      feasible z R Y D → f R Y D n = some m → False
  have claim (i : ℕ) : valid (s,x,y) (check i) := by
    induction i with
    | zero =>
      intro R Y D z w h e
      change (none : Option ℕ)=some w at e
      contradiction
    | succ i ih =>
      exact step_valid book N s x y hN hs hx hy h3 k3 block hf hn he sz (check i) ih
  let R : List V := [(1,0,0),(0,1,-1),(0,0,1)]
  have hR : ∀ a ∈ R, 0 < ip a (s,x,y) := by
    intro a ha
    simp [R] at ha
    rcases ha with rfl|rfl|rfl <;> simp [ip] <;> omega
  obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp success
  exact claim 16 R [] D n v ⟨hR,by simp,marks⟩ h

/- Two congruence lines hold at each prime. Scale the input
modulo the prime to a fixed norm before the finite check. -/

private theorem pair_lines (N p : ℕ) (hp : p.Prime) (u r : ZMod p) (hu : u≠0)
    (nr : u^2*(N:ZMod p)=r) (s x y : ℤ) (hN : 3*s^2+x^2+y^2=(N:ℤ)) :
  let V := ℤ × ℤ × ℤ
  let J := ℕ × V
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let get := fun (R : List V) (i : ℕ) => (R[i]?).getD (0,0,0)
  let meets := fun (z : V) (j : J) => (j.1:ℤ) ∣ ip j.2 z
  let twice := fun (z : V) (p : ℕ) (L : List V) =>
    ∃ i j : ℕ, i < j ∧ j < L.length ∧ meets z (p,get L i) ∧ meets z (p,get L j)
  let dot := fun (v : V) (a b c : ZMod p) => v.1*a+v.2.1*b+v.2.2*c
  ∀ L : List V,
    (∀ a b c : ZMod p, 3*a^2+b^2+c^2=r → ∃ i j : Fin L.length, i < j ∧
      dot (get L i.val) a b c=0 ∧ dot (get L j.val) a b c=0) →
    twice (s,x,y) p L := by
  intro V J ip get meets twice dot L table
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have norm : 3*(u*s)^2+(u*x)^2+(u*y)^2=r := by
    have h := congrArg (fun v : ℤ => (v : ZMod p)) hN
    push_cast at h
    rw [← nr,← h]
    ring
  have convertLine (v : V) (d : dot v (u*s) (u*x) (u*y)=0) :
      meets (s,x,y) (p,v) := by
    change (p:ℤ) ∣ v.1*s+v.2.1*x+v.2.2*y
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    refine (mul_eq_zero.mp (show u*(v.1*s+v.2.1*x+v.2.2*y)=0 from ?_)).resolve_left hu
    rw [← d]
    unfold dot
    ring
  obtain ⟨i,j,ij,hi,hj⟩ := table _ _ _ norm
  exact ⟨i.val,j.val,ij,j.isLt,convertLine _ hi,convertLine _ hj⟩

private theorem scale5 (N : ℕ) (r : N%5=2 ∨ N%5=3) :
    ∃ z : ZMod 5, z≠0 ∧ z^2*(N:ZMod 5)=2 := by
  have table : ∀ n : ZMod 5, n.val=2 ∨ n.val=3 →
      ∃ z : ZMod 5, z≠0 ∧ z^2*n=2 := by decide +kernel
  apply table
  rw [ZMod.val_natCast]
  exact r

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem two_at_5 (N : ℕ) (s x y : ℤ) (hN : 3*s^2+x^2+y^2=(N:ℤ))
    (r : N%5=2 ∨ N%5=3) :
  let V := ℤ × ℤ × ℤ
  let J := ℕ × V
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let get := fun (R : List V) (i : ℕ) => (R[i]?).getD (0,0,0)
  let meets := fun (z : V) (j : J) => (j.1:ℤ) ∣ ip j.2 z
  let twice := fun (z : V) (p : ℕ) (L : List V) =>
    ∃ i j : ℕ, i < j ∧ j < L.length ∧ meets z (p,get L i) ∧ meets z (p,get L j)
  twice (s,x,y) 5 [(0,1,2),(0,1,3),(1,2,2),(1,2,3),(1,3,2),(1,3,3)] := by
  intro V J ip get meets twice
  obtain ⟨u,hu,nr⟩ := scale5 N r
  exact pair_lines N 5 (by decide) u 2 hu nr s x y hN _ (by decide +kernel)

private theorem scale7 (N : ℕ) (r : N%7=1 ∨ N%7=2 ∨ N%7=4) :
    ∃ z : ZMod 7, z≠0 ∧ z^2*(N:ZMod 7)=4 := by
  have table : ∀ n : ZMod 7, n.val=1 ∨ n.val=2 ∨ n.val=4 →
      ∃ z : ZMod 7, z≠0 ∧ z^2*n=4 := by decide +kernel
  apply table
  rw [ZMod.val_natCast]
  exact r

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem two_at_7 (N : ℕ) (s x y : ℤ) (hN : 3*s^2+x^2+y^2=(N:ℤ))
    (r : N%7=1 ∨ N%7=2 ∨ N%7=4) :
  let V := ℤ × ℤ × ℤ
  let J := ℕ × V
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let get := fun (R : List V) (i : ℕ) => (R[i]?).getD (0,0,0)
  let meets := fun (z : V) (j : J) => (j.1:ℤ) ∣ ip j.2 z
  let twice := fun (z : V) (p : ℕ) (L : List V) =>
    ∃ i j : ℕ, i < j ∧ j < L.length ∧ meets z (p,get L i) ∧ meets z (p,get L j)
  twice (s,x,y) 7 [(1,0,3),(1,0,4),(1,1,1),(1,1,6),(1,3,0),(1,4,0),(1,6,1),(1,6,6)] := by
  intro V J ip get meets twice
  obtain ⟨u,hu,nr⟩ := scale7 N r
  exact pair_lines N 7 (by decide) u 4 hu nr s x y hN _ (by decide +kernel)

/- The incidence calculation in the field of order seventeen is batched. -/
private theorem line_ranges (P : ZMod 17 → Prop)
    (h0 : ∀ x : ZMod 17, x.val < 5 → P x)
    (h1 : ∀ x : ZMod 17, 5 ≤ x.val ∧ x.val < 9 → P x)
    (h2 : ∀ x : ZMod 17, 9 ≤ x.val ∧ x.val < 13 → P x)
    (h3 : ∀ x : ZMod 17, 13 ≤ x.val → P x)
    : ∀ x, P x := by
  intro x
  by_cases t : x.val < 5
  · exact h0 x t
  by_cases t : 5 ≤ x.val ∧ x.val < 9
  · exact h1 x t
  by_cases t : 9 ≤ x.val ∧ x.val < 13
  · exact h2 x t
  exact h3 x (by omega)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem two_at_17 (N : ℕ) (s x y : ℤ) (hN : 3*s^2+x^2+y^2=(N:ℤ))
    (r : N%17=3 ∨ N%17=5 ∨ N%17=6 ∨ N%17=7 ∨ N%17=10 ∨ N%17=11 ∨ N%17=12 ∨ N%17=14) :
  let V := ℤ × ℤ × ℤ
  let J := ℕ × V
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let get := fun (R : List V) (i : ℕ) => (R[i]?).getD (0,0,0)
  let meets := fun (z : V) (j : J) => (j.1:ℤ) ∣ ip j.2 z
  let twice := fun (z : V) (p : ℕ) (L : List V) =>
    ∃ i j : ℕ, i < j ∧ j < L.length ∧ meets z (p,get L i) ∧ meets z (p,get L j)
  twice (s,x,y) 17 [(0,1,4),(0,1,13),(1,3,6),(1,3,11),(1,6,3),(1,6,14),(1,7,8),(1,7,9),(1,8,7),(1,8,10),(1,9,7),(1,9,10),(1,10,8),(1,10,9),(1,11,3),(1,11,14),(1,14,6),(1,14,11)] := by
  intro V J ip get meets twice
  obtain ⟨u,hu,nr⟩ := scale17 N r
  refine pair_lines N 17 (by decide) u 14 hu nr s x y hN _ ?_
  apply line_ranges
  all_goals decide +kernel

/- A row of the table is indexed by 100*i+j for the pair of
lines at five. Its first list gives programs using just one line
at the other prime. Zero calls for a second line. Its second
list, indexed by 100*k+l, handles pairs of these remaining lines.
Testing the actual programs makes defaults and unused trailing
digits harmless. -/

private theorem table_valid :
  let V := ℤ × ℤ × ℤ
  let J := ℕ × V
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let get := fun (R : List V) (i : ℕ) => (R[i]?).getD (0,0,0)
  let meets := fun (z : V) (j : J) => (j.1:ℤ) ∣ ip j.2 z
  let twice := fun (z : V) (p : ℕ) (L : List V) =>
    ∃ i j : ℕ, i < j ∧ j < L.length ∧ meets z (p,get L i) ∧ meets z (p,get L j)
  let Code := List (ℕ × List ℕ × List (ℕ × ℕ))
  let accept := fun (f : List J → ℕ → Bool) (p q : ℕ) (P Q : List V) (A : Code) =>
    let I := List.range P.length
    let K := List.range Q.length
    I.all fun i => I.all fun j =>
      if i < j then
        let a : J := (p,get P i)
        let b : J := (p,get P j)
        let w := fun k => (q,get Q k)
        let r := (A.lookup (100*i+j)).getD ([],[])
        let n := fun k : ℕ => (r.1[k]?).getD 0
        (K.all fun k => if n k=0 then true else f [a,b,w k] (n k)) &&
          K.all fun k => K.all fun l =>
            if k < l ∧ n k=0 ∧ n l=0 then f [a,b,w k,w l] ((r.2.lookup (100*k+l)).getD 0)
            else true
      else true
  ∀ (z : V) (p q : ℕ) (P Q : List V) (f : List J → ℕ → Bool) (A : Code),
    twice z p P → twice z q Q →
    (∀ (D : List J) (n : ℕ), (∀ j ∈ D, meets z j) → f D n=true → False) →
    accept f p q P Q A=true → False := by
  intro V J ip get meets twice Code accept z p q P Q f A u v he t
  obtain ⟨i,j,ij,jp,hi,hj⟩ := u
  obtain ⟨k,l,kl,lq,hk,hl⟩ := v
  have ip' := List.mem_range.mpr (lt_trans ij jp)
  have jp' := List.mem_range.mpr jp
  have kq' := List.mem_range.mpr (lt_trans kl lq)
  have lq' := List.mem_range.mpr lq
  have r := List.all_eq_true.mp (List.all_eq_true.mp t i ip') j jp'
  rw [if_pos ij] at r
  obtain ⟨single,both⟩ := (Bool.and_eq_true _ _).mp r
  let data := (A.lookup (100*i+j)).getD ([],[])
  let n := fun d : ℕ => (data.1[d]?).getD 0
  have zero (d : ℕ) (h : d ∈ List.range Q.length) (m : meets z (q,get Q d)) :
      n d=0 := by
    have s := List.all_eq_true.mp single d h
    by_contra w
    rw [if_neg w] at s
    refine he _ _ ?_ s
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro e (rfl|rfl|rfl)
    · exact hi
    · exact hj
    · exact m
  have e := List.all_eq_true.mp (List.all_eq_true.mp both k kq') l lq'
  rw [if_pos (And.intro kl (And.intro (zero k kq' hk) (zero l lq' hl)))] at e
  refine he _ _ ?_ e
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro w (rfl|rfl|rfl|rfl)
  · exact hi
  · exact hj
  · exact hk
  · exact hl

/- Check the programs for the prime seven in three parts. -/
private theorem bands7 (f : ℕ → ℕ → Bool)
    (a : ∀ i j : Fin 6, i.val≤1 → f i.val j.val=true)
    (b : ∀ i j : Fin 6, i.val=2 ∨ i.val=3 → f i.val j.val=true)
    (c : ∀ i j : Fin 6, 4 ≤ i.val → f i.val j.val=true) :
    (List.range 6).all (fun i => (List.range 6).all (f i))=true := by
  refine List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun j hj => ?_
  have p : i<6 := List.mem_range.mp hi
  have r : j<6 := List.mem_range.mp hj
  let u : Fin 6 := ⟨i,p⟩
  let v : Fin 6 := ⟨j,r⟩
  by_cases t : i≤1
  · exact a u v t
  by_cases t : i=2 ∨ i=3
  · exact b u v t
  exact c u v (by change 4 ≤ i; omega)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32768 in
set_option synthInstance.maxSize 5000 in
private theorem checked7 :
  ∃ book : ℕ,
  let V := ℤ × ℤ × ℤ
  let J := ℕ × V
  let plus := fun u v : V => (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
  let neg := fun u : V => (-u.1,-u.2.1,-u.2.2)
  let times := fun (d : ℤ) (u : V) => (d*u.1,d*u.2.1,d*u.2.2)
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let area := fun u v : V =>
    (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
  let vol := fun a b c : V => ip a (area b c)
  let common := fun x : V => (Nat.gcd x.1.natAbs (Nat.gcd x.2.1.natAbs x.2.2.natAbs) : ℤ)
  let prim := fun x : V =>
    let r := common x
    (x.1/r,x.2.1/r,x.2.2/r)
  let unit := fun (R : List V) (i : ℕ) => (R[i]?).getD (1,0,0)
  let get := fun (R : List V) (i : ℕ) => (R[i]?).getD (0,0,0)
  let atD := fun (D : List J) (i : ℕ) => (D[i]?).getD (1,(1,0,0))
  let conflict := fun (R Y : List V) (c : ℕ) =>
    let rows := R++Y++Y.map neg
    let a := unit R (c%64)
    let b := get rows (c/64%64)
    let d := get rows (c/4096%64)
    let e := get rows (c/262144%64)
    decide (0 < vol b d e ∧ vol a d e≤0 ∧ vol b a e≤0 ∧ vol b d a≤0)
  let small := fun (Y : List V) (c : ℕ) =>
    let q := area (get Y (c%32)) (get Y (c/32%32))
    let u := prim q
    let z := 3*u.1^2+u.2.1^2+u.2.2^2
    decide (common q≠0 ∧ 0 < z ∧ z≤24000019)
  let parity := fun (Y : List V) (c : ℕ) =>
    let q := get Y (c%32)
    let u := prim q
    decide (common q≠0 ∧ ((u.1%3=0 ∧ u.2.2%3≠0) ∨
      (u.1%4≠0 ∧ (u.1+2*u.2.1+2*u.2.2)%4≠0)))
  let transverse := fun (D : List J) (r : ℕ) (w : V) =>
    let a := atD D (2*r)
    let b := atD D (2*r+1)
    decide ((a.1=5 ∨ a.1=7 ∨ a.1=17) ∧ a.1=b.1 ∧ ¬(a.1:ℤ)∣vol w a.2 b.2)
  let excluded := fun (Y : List V) (D : List J) (c : ℕ) =>
    let q := get Y (c%32)
    decide (common q≠0) && transverse D (c/32%2) (prim q)
  let row := fun (m : J) (u : V) =>
    let x := m.2
    let z := if x.1=1 then u.1 else if x.2.1=1 then u.2.1 else u.2.2
    decide ((m.1:ℤ) ∣ u.1-z*x.1 ∧ (m.1:ℤ) ∣ u.2.1-z*x.2.1 ∧ (m.1:ℤ) ∣ u.2.2-z*x.2.2)
  let allowed := fun (m n : J) (a b c : V) =>
    let k := (m.1:ℤ)*n.1
    row m a && row m b && row m c && row n a && row n b && row n c &&
    decide (Nat.gcd m.1 n.1=1 ∧ 0 < k ∧ k%2=1 ∧ k%3≠0 ∧ (a.1-k)%4=0 ∧
      a.2.1%2=0 ∧ a.2.2%2=0 ∧ b.1%3=0 ∧ b.2.2%3=0 ∧ c.1%3=0 ∧ (c.2.2-k)%3=0 ∧
      3*a.1^2+b.1^2+c.1^2=3*k^2 ∧ 3*a.2.1^2+b.2.1^2+c.2.1^2=k^2 ∧
      3*a.2.2^2+b.2.2^2+c.2.2^2=k^2 ∧ 3*a.1*a.2.1+b.1*b.2.1+c.1*c.2.1=0 ∧
      3*a.1*a.2.2+b.1*b.2.2+c.1*c.2.2=0 ∧ 3*a.2.1*a.2.2+b.2.1*b.2.2+c.2.1*c.2.2=0)
  let scan := fun (p : ℕ) (f : ℕ → ℕ → Option ℕ) (s : ℕ) =>
    Nat.rec (motive := fun _ => Option ℕ) (some s) (fun i u => u.bind (f i)) p
  let bits := fun (c : ℕ) => (((c%32:ℕ):ℤ),(((c/32)%32:ℕ):ℤ),(((c/1024)%32:ℕ):ℤ))
  let unpack := fun (k c : ℕ) =>
    let w := 4*k+1
    let e := (2*k:ℤ)
    (((c%w:ℕ):ℤ)-e,(((c/w)%w:ℕ):ℤ)-e,(((c/(w*w))%w:ℕ):ℤ)-e)
  let Check := List V → List V → List J → ℕ → Option ℕ
  let extend := fun (next : Check) (R Y : List V) (D : List J) (c : ℕ) =>
    let r := c%2
    let h := atD D (c/2%16)
    let p := (atD D (2*r)).1
    let u := bits (c/32)
    let v := bits (c/1048576)
    if transverse D r v then
      scan p (fun i => next R Y (D++[(h.1*p,plus h.2 (times h.1 (plus u (times i v))))]))
        (c/34359738368)
    else none
  let rotate := fun (next : Check) (R Y : List V) (D : List J) (c : ℕ) =>
    let m := atD D (c%16)
    let n := atD D (c/16%16)
    let k := m.1*n.1
    let w := (4*k+1)^3
    let pos := c/256%128
    let z := if pos=127 then c/32768 else (book >>> (128*pos))%340282366920938463463374607431768211456
    let a := unpack k z
    let b := unpack k (z/w)
    let f := unpack k (z/(w*w))
    let L := plus f b
    let U := plus f (neg b)
    if allowed m n a b f then
      (next (L::U::R) Y D (if pos=127 then z/(w*w*w) else c/32768)).bind fun s =>
        (next (neg L::neg U::R) Y D s).bind fun t =>
          next R (plus a (-(k:ℤ),0,0)::plus f (0,0,-(k:ℤ))::Y) D t
    else none
  let step := fun (next : Check) (R Y : List V) (D : List J) (x : ℕ) =>
    let c := x/8
    if x%8=0 then if conflict R Y c then some (c/16777216) else none
    else if x%8=1 then if small Y c then some (c/1024) else none
    else if x%8=2 then if parity Y c then some (c/32) else none
    else if x%8=3 then if excluded Y D c then some (c/64) else none
    else if x%8=4 then rotate next R Y D c
    else if x%8=5 then extend next R Y D c
    else if x%8=6 then
      if conflict R Y ((book >>> (16384+24*(c%128)))%16777216) then some (c/128) else none
    else none
  let check := fun n : ℕ =>
    Nat.repeat step n (fun _ _ _ _ => (none : Option ℕ))
  let run := fun (D : List J) (x : ℕ) =>
    (check 16 [(1,0,0),(0,1,-1),(0,0,1)] [] D x).isSome
  let Code := List (ℕ × List ℕ × List (ℕ × ℕ))
  let accept := fun (f : List J → ℕ → Bool) (p q : ℕ) (P Q : List V) (A : Code) =>
    let I := List.range P.length
    let K := List.range Q.length
    I.all fun i => I.all fun j =>
      if i < j then
        let a : J := (p,get P i)
        let b : J := (p,get P j)
        let w := fun k => (q,get Q k)
        let r := (A.lookup (100*i+j)).getD ([],[])
        let n := fun k : ℕ => (r.1[k]?).getD 0
        (K.all fun k => if n k=0 then true else f [a,b,w k] (n k)) &&
          K.all fun k => K.all fun l =>
            if k < l ∧ n k=0 ∧ n l=0 then f [a,b,w k,w l] ((r.2.lookup (100*k+l)).getD 0)
            else true
      else true
  let A : Code :=
    [
    (1,[22214504104622357722171268,
      0,
      10932017656264509457847861076347586436,
      187054958443764498604056462895875972,
      62918531323029737487501243899709316,
      5301899059487773717694340,
      457706601628312691112594535267960708,
      3655560917637011199365178812853127044],[]),
    (2,[55776903825753625309962801943938948,
      52531877364162174758592908981962628,
      48962174672335568166045110012217220,
      0,
      42798696984386641742390248819132292,
      0,
      42798696982119905830612819116558212,
      47665050574868624058851527245694852],[(305,73394015438724)]),
    (3,[42323169702977447214190504684554116,
      1675113531319253852489604,
      22214461441460137688041348,
      42323328318431165601958056231962500,
      0,
      42310019531531651324883701211858820,
      0,
      42317941730474887819604511939889028],[(406,73394015438724)]),
    (4,[56266693254871837514840999816857476,
      0,
      0,
      0,
      2475515486476,
      0,
      1898834486020099060270980,
      3655560917637011199365178812853127044],[(102,791128792411060235438623865783239827569636856553961486519007451144647282910993276792131317247948248057732),
      (103,73394015438724),
      (105,73394015438724),
      (203,73394015438724),
      (205,73394015438724),
      (305,73394015438724)]),
    (5,[193372943280282398269350151804422020,
      42319842277009678083416933017323396,
      526653485657539710001652374531737476,
      187047200115774067961974921490859908,
      0,
      457208574018022785329447388216559492,
      0,
      1889980046612918661810052],[(406,73394015438724)]),
    (102,[151598081412793724100868,
      171039798995366874453900,
      154510940986933329270668,
      175175326180009852802956,
      42163514683266973018685708,
      5304252745149488265986308,
      1664499726176895665998092,
      0],[]),
    (103,[153934477965620751110028,
      1682199954128564991332620,
      0,
      153943128252915488133004,
      42310348978622798222655714191478668,
      5304252745149488265986308,
      153935057804045929418636,
      0],[(207,5516403823363458974768870405742228392975731939982634283831251627546841755822362576819704575640855074299357636226744093426847628)]),
    (104,[151598081412793724100868,
      0,
      0,
      0,
      826248044812,
      5304252745149488265986308,
      2270131137890361668030732,
      0],[(102,1669807779610956022176012),
      (103,1669807798164121673816332),
      (107,1669816424833949090470156),
      (203,59585576515767049322751804086698932225229078526571131411368928921809197959320857551565255270053487375280402194326858772541133196),
      (207,1943417577301196731182152211065088072531292358424406282417162115006882085421263878418670590718385697220819779472906091401568876930210054608669133003813193473616623393582932717344101604600707409159380244877486056621005196),
      (307,59585576415055925509239596022527134506790107895330087499868021305218998477021435234191703633970525631921591603691743476880298252)]),
    (105,[65999887255088880885601740898478348,
      415724910904390098364796,
      0,
      0,
      0,
      5304252745149488265986308,
      1665091752483880373936508,
      0],[(203,3003855008096224958295319999136615447070686884108),
      (204,4866590927956936207386140714815950341747061148354208748779212332799781288945973641700354892906408475268208436217661948),
      (207,141728266756974591778850395869448163290698786056266106219570684009009170431870766775061219666555278571614604),
      (304,82346807475181545836902901145602645139408204600737331113020918685609097060440643031601971842709419723008265597159470349367134716),
      (307,457048693442520103820971102910820748),
      (407,635692510880069614710546838568055180)]),
    (203,[76960033433876956188556,
      1682199954128564991332620,
      153922956093089708511116,
      153933901537279344643980,
      153929874724376145825676,
      153922954383348592545676,
      153929874724368092761996,
      0],[]),
    (204,[0,
      1669828530509732801173772,
      154510940986931181787012,
      0,
      826248044812,
      0,
      1664492817853700959129868,
      0],[(3,5806441768419536525478283435080290765288175562199778739002795493946610492320923772295599699865228751937074838662048786796537871603588),
      (5,220694224446611210624233785155937340255997206967784519180079269457783746222266678186434053059163655396043869629532548),
      (7,1146845860826870685994448836435606321051248866288893587510987483526186644020749450322916045339048377109017939909857048762579778634844128485374029433668767985816213630381201284),
      (305,23482623838472299966110438798371566333121326515737442410947640909666702208245899078109193828738793759081978028016303654179083139062877591832841988058157612877090257901894192577920107852549986973086556784048604928837471215389666159265642411030385417415277759321746911611268),
      (307,5805987341864739282730602859890099105051376250992045694942297134564441750090669629943037533329148070783212330783833858333862803281796),
      (507,16436763716093768362138017715905755803996785154585380892371304647121506117534130507919887677941773021552370331428190822134244349623779543300)]),
    (205,[240103267143595087931660,
      171039798995366874453892,
      154510940986931181787012,
      0,
      42163514683266973016588548,
      1668035753331776147769604,
      1664499726176895663900932,
      18591813161870050337501452],[]),
    (304,[76960033433876956188548,
      1682199954128564991332612,
      0,
      153933901537279342546820,
      826248044812,
      153922954383348590448516,
      74200696269135513409573132,
      0],[(207,3396209025067202422427427861678795821167525357768324561385171143208244283895053886701019895957348605299017168426640841358931357190896574609061674775111437203136562521710511112957227914593575209693064888042950101418029358633610167169724714884)]),
    (305,[244847530127303252683020,
      1682199954128564991332612,
      0,
      153933901537279342546820,
      0,
      153922954383348590448516,
      0,
      154520161631563396165900],[(204,1628155032385111359954227993826817727685988387697074681713432748383563655251905608509699280894266736164263902351515747142203213337027280887947988868),
      (206,189542192079250269886868791975903875397127338628251583938413754415652717711196374646029805907055819397939002506576595744703558730927574916),
      (406,719156374876478783128603601181641908604291014703449485638303314794935433044176955252778714642134779337206911755322057312473942467450341340186067293916085536688327797064816064443984825714796330443160687850004316551122820)]),
    (405,[240103266046385562626316,
      1669807798168529887320324,
      0,
      0,
      826248044804,
      1663315102698189676919164,
      0,
      0],[(203,4094210857939758702672557994996450409143917421044698362382091260787682922990721809706453892653406866585786528813730831832399277466699200207199647987756716089011822040678720095315223957892),
      (206,58163346460125703073290330794486158685444467854883746902019349568689168839563591753411839022997991728772596789922556922846634243746571670271840644),
      (207,87053045609478388522855760600950140991499778207914313556054238811866544498839054977353827613204805619732394396418628473491952537382353178988680866638691160955374164616067260361459254697528764996042092140782135002404256162708174371790623890921709293599749349120370669443847806027502130941647095945562052531870294960613372300),
      (306,50819767690315746194470601253110754508791285301548148510496691438691220510174000543950477185875152092006430758210742947809002449622394398194209658293054590456506051967451040129679150948388501166898222066079119200644),
      (307,236672432013250409730286339288042545378562492658542627034654748954972712418953417519084974794172703749456198514560398461565051458578638998493791444345860054856076),
      (607,802186355416199533043113283844)])]
  accept run 5 7 [(0,1,2),(0,1,3),(1,2,2),(1,2,3),(1,3,2),(1,3,3)] [(1,0,3),(1,0,4),(1,1,1),(1,1,6),(1,3,0),(1,4,0),(1,6,1),(1,6,6)] A=true := by
  refine ⟨1513712162092862157354246550919796033666856622644062634671651681620158537796725568187211698722941352230618036892452043841424568522613315181309575086200208536496880125757349798086999078092518723475680410769643618491969585350402015240755259766534541255762431139857243890217570383142395497387619640125091157721424191756045434158905225447927686224129588173970798320554383188109576138030621637819400010450070558847334688589029108874668817250297651147994956835040994403587856906836465759026444089152494252118280212944085373968261979248514260460245012110353433681266704330481095183425030762229952129809032322698780655149542324958168296558798177270272155541497967990604527092784270724182678554593122807264067581390727867660370846085856457185065610898206172591704215311171209204656809132406919111675749418519636855368576779509224829422080942201670077882464522711792894946824007943529357683864374071510691372706881081481369135731075319779674566878929057313186169223999914143644141721618297472878594626120183750590637115407839295737835456915896152939185007988957456058010669599884671073074176193126859881757742145429673974713933676490451557022025184930025313755467128980312064559809513734997477410039064498172906740631786245420049928182206792615470782814130889042479495693391626862342487500976367986238894798700277508478796252779156786109464193185689274510937771402511371595009780201299374367825493454878497326658114552891391665492337620248207158652744866761943520482979448469143717191453997757707381120974139133860481781911423271038703643227426316964914400730108856482866435002399699800783504744305724634937220391540205420843930230602660641641690959396152649498885734676760613846879755645390514359283463191739222203581944183762462563167098865146941358514187727513869227297558935969398388747686374866016278711877776405264390054170114326579308016532342851391913094481899673710858018536003858287810524766812513293693961840464309772293963230887894341666368838853976008700247655589309040766757348769349473621211883246825298703507722137011069867747875499622411963599899156012312210567833830299845020811256989558676231350963932164469027037429129173682573688767020095409084776900920629180366157612154333813397644255135808589819097802809944746065997793935793277208521026528958128406380187583266846121914319407029821569089810091635144184602524026652267476033666963856613908176542658441376686122714886694371491730056512448860619124347279699070763045362946863894396570716879872847955201056569540614260340186407564110895239444443272631423753052649210246441662635725221236405079043450677414691466081502842449637479404548418744243937739815129861413207195041123798267037427873842755698971369413117656892886436427343439896840834970707209202190254499329064081283708114966589657252444452772186375596018330649701155405765094375672523493256801431021949119985883112903448522987260161290673711644527763466289804129561488098013304256298233835531531433895440047409717146657675434862440183065447783682910371537680679480709534243106494867480972384187001672927385004496376083684050993965240828247734434559754854862313794510223952427446766389256036290410044630191692213553965933604412921862970278012261020950312462142057046495426114920539104159311866313183976054736530529741720827420992970198807369309480406431248672089130093057894400916872956536659475419453580868147188414005430131627166850568848560886782897076990764039857346264734268506442127770470616562937988557386361460972092485557683468590736743266099664383631605991692527335510680793990838721950892834637045428582411515288362549736493542168873652995860895928049910748508423692183036787071486664949538674444447478645839576741040097677522356160880165697160785912424018016137184251975849647845800760772976279733797468462852916039613285372950205905802026997445496285099122055096805955094516988051395492999695551780954376006295179166378856612020509846223510298575730324094330484678401764598700463313623168346953462284883324802594279709993271659178813681898970574553032746337606400966873269474229916200511183162667910318053372069397807309699890768739988390531841545233260331244733219093477849492910810466759037559869174352402938265979692275443724333536491517607964033319548332680310462904647937691229084218353421420604347893617063732428093219850528366143048160540351437938391374785977163080482615110877271530969440038736131575731881720826398134183536604180176569805437508738558597728037317673726765980594035066117758141621601122840178858380006472974726225546798407263880218220871275882691701676510142634429163165657152298857083098597102713944252319313749990377395262540186108897837936533430214937675191562932697411038895589182494166470148320589519076296432164377339128900466085682544976569632708120716765410020829559689816446549582853399025238601740589710262755973937002276427948880993787841029419298725150649090324972018652374025972166731913704263301622980261461303270608076208448101993645326704367306056677153516597676797656096112636659643677764554333290276692482579863198492727415846380887345640591194521238679316051217294850094274613049656611073543780916427154107148189323368804283216207957504525337695429714115223492184424769580929881848494426521214756519707266882616778310885307171899554900467925992294002954112681732460904714006865736030222839503726904377842433202652575230754204751421646968184307746592779007680968574101654274001561844789483653966093971512333091874426173404593548438430321312735545488558419441216505584966262112475244315215011141190704631327436978983658471245915155708610390083237488311041974057624236604413811465835127585136055224996692361275907705856387744853595200970592096831322379284729827018037560970680943858918708983206524333809928499646195706416622217210314182437793396847407486876833357707393664012078370411974108915774227042497854883845240081376577321517462333160438980545662842951445913722828543756967203877,?_⟩
  intro V J plus neg times ip area vol common prim unit get atD conflict small parity transverse excluded row allowed scan bits unpack Check extend rotate step check run Code accept A
  let P : List V := [(0,1,2),(0,1,3),(1,2,2),(1,2,3),(1,3,2),(1,3,3)]
  let Q : List V := [(1,0,3),(1,0,4),(1,1,1),(1,1,6),(1,3,0),(1,4,0),(1,6,1),(1,6,6)]
  let K := List.range Q.length
  let F := fun i j : ℕ =>
      if i < j then
        let a : J := (5,get P i)
        let b : J := (5,get P j)
        let w := fun k => (7,get Q k)
        let r := (A.lookup (100*i+j)).getD ([],[])
        let n := fun k : ℕ => (r.1[k]?).getD 0
        (K.all fun k => if n k=0 then true else run [a,b,w k] (n k)) &&
          K.all fun k => K.all fun l =>
            if k < l ∧ n k=0 ∧ n l=0 then run [a,b,w k,w l] ((r.2.lookup (100*k+l)).getD 0)
            else true
      else true
  refine bands7 F ?_ ?_  ?_
  all_goals decide +kernel

/- Divide the larger calculation into eight parts. -/

private theorem bands17 (f : ℕ → ℕ → Bool)
    (a : ∀ i j : Fin 6, i.val=0 ∧ j.val≤2 → f i.val j.val=true)
    (b : ∀ i j : Fin 6, i.val=0 ∧ 2 < j.val → f i.val j.val=true)
    (c : ∀ i j : Fin 6, i.val=1 ∧ j.val≤2 → f i.val j.val=true)
    (d : ∀ i j : Fin 6, i.val=1 ∧ 3 ≤ j.val ∧ j.val≤4 → f i.val j.val=true)
    (e : ∀ i j : Fin 6, i.val=1 ∧ j.val=5 → f i.val j.val=true)
    (g : ∀ i j : Fin 6, i.val=2 ∧ j.val≤4 → f i.val j.val=true)
    (h : ∀ i j : Fin 6, i.val=2 ∧ j.val=5 → f i.val j.val=true)
    (k : ∀ i j : Fin 6, 3 ≤ i.val → f i.val j.val=true) :
    (List.range 6).all (fun i => (List.range 6).all (f i))=true := by
  refine List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun j hj => ?_
  have p : i<6 := List.mem_range.mp hi
  have r : j<6 := List.mem_range.mp hj
  let u : Fin 6 := ⟨i,p⟩
  let v : Fin 6 := ⟨j,r⟩
  by_cases t : i=0 ∧ j≤2
  · exact a u v t
  by_cases t : i=0 ∧ 2 < j
  · exact b u v t
  by_cases t : i=1 ∧ j≤2
  · exact c u v t
  by_cases t : i=1 ∧ 3 ≤ j ∧ j≤4
  · exact d u v t
  by_cases t : i=1 ∧ j=5
  · exact e u v t
  by_cases t : i=2 ∧ j≤4
  · exact g u v t
  by_cases t : i=2 ∧ j=5
  · exact h u v t
  exact k u v (by change 3 ≤ i; omega)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 32768 in
set_option synthInstance.maxSize 5000 in
private theorem checked17 :
  ∃ book : ℕ,
  let V := ℤ × ℤ × ℤ
  let J := ℕ × V
  let plus := fun u v : V => (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
  let neg := fun u : V => (-u.1,-u.2.1,-u.2.2)
  let times := fun (d : ℤ) (u : V) => (d*u.1,d*u.2.1,d*u.2.2)
  let ip := fun u v : V => u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
  let area := fun u v : V =>
    (u.2.1*v.2.2-u.2.2*v.2.1,u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)
  let vol := fun a b c : V => ip a (area b c)
  let common := fun x : V => (Nat.gcd x.1.natAbs (Nat.gcd x.2.1.natAbs x.2.2.natAbs) : ℤ)
  let prim := fun x : V =>
    let r := common x
    (x.1/r,x.2.1/r,x.2.2/r)
  let unit := fun (R : List V) (i : ℕ) => (R[i]?).getD (1,0,0)
  let get := fun (R : List V) (i : ℕ) => (R[i]?).getD (0,0,0)
  let atD := fun (D : List J) (i : ℕ) => (D[i]?).getD (1,(1,0,0))
  let conflict := fun (R Y : List V) (c : ℕ) =>
    let rows := R++Y++Y.map neg
    let a := unit R (c%64)
    let b := get rows (c/64%64)
    let d := get rows (c/4096%64)
    let e := get rows (c/262144%64)
    decide (0 < vol b d e ∧ vol a d e≤0 ∧ vol b a e≤0 ∧ vol b d a≤0)
  let small := fun (Y : List V) (c : ℕ) =>
    let q := area (get Y (c%32)) (get Y (c/32%32))
    let u := prim q
    let z := 3*u.1^2+u.2.1^2+u.2.2^2
    decide (common q≠0 ∧ 0 < z ∧ z≤24000019)
  let parity := fun (Y : List V) (c : ℕ) =>
    let q := get Y (c%32)
    let u := prim q
    decide (common q≠0 ∧ ((u.1%3=0 ∧ u.2.2%3≠0) ∨
      (u.1%4≠0 ∧ (u.1+2*u.2.1+2*u.2.2)%4≠0)))
  let transverse := fun (D : List J) (r : ℕ) (w : V) =>
    let a := atD D (2*r)
    let b := atD D (2*r+1)
    decide ((a.1=5 ∨ a.1=7 ∨ a.1=17) ∧ a.1=b.1 ∧ ¬(a.1:ℤ)∣vol w a.2 b.2)
  let excluded := fun (Y : List V) (D : List J) (c : ℕ) =>
    let q := get Y (c%32)
    decide (common q≠0) && transverse D (c/32%2) (prim q)
  let row := fun (m : J) (u : V) =>
    let x := m.2
    let z := if x.1=1 then u.1 else if x.2.1=1 then u.2.1 else u.2.2
    decide ((m.1:ℤ) ∣ u.1-z*x.1 ∧ (m.1:ℤ) ∣ u.2.1-z*x.2.1 ∧ (m.1:ℤ) ∣ u.2.2-z*x.2.2)
  let allowed := fun (m n : J) (a b c : V) =>
    let k := (m.1:ℤ)*n.1
    row m a && row m b && row m c && row n a && row n b && row n c &&
    decide (Nat.gcd m.1 n.1=1 ∧ 0 < k ∧ k%2=1 ∧ k%3≠0 ∧ (a.1-k)%4=0 ∧
      a.2.1%2=0 ∧ a.2.2%2=0 ∧ b.1%3=0 ∧ b.2.2%3=0 ∧ c.1%3=0 ∧ (c.2.2-k)%3=0 ∧
      3*a.1^2+b.1^2+c.1^2=3*k^2 ∧ 3*a.2.1^2+b.2.1^2+c.2.1^2=k^2 ∧
      3*a.2.2^2+b.2.2^2+c.2.2^2=k^2 ∧ 3*a.1*a.2.1+b.1*b.2.1+c.1*c.2.1=0 ∧
      3*a.1*a.2.2+b.1*b.2.2+c.1*c.2.2=0 ∧ 3*a.2.1*a.2.2+b.2.1*b.2.2+c.2.1*c.2.2=0)
  let scan := fun (p : ℕ) (f : ℕ → ℕ → Option ℕ) (s : ℕ) =>
    Nat.rec (motive := fun _ => Option ℕ) (some s) (fun i u => u.bind (f i)) p
  let bits := fun (c : ℕ) => (((c%32:ℕ):ℤ),(((c/32)%32:ℕ):ℤ),(((c/1024)%32:ℕ):ℤ))
  let unpack := fun (k c : ℕ) =>
    let w := 4*k+1
    let e := (2*k:ℤ)
    (((c%w:ℕ):ℤ)-e,(((c/w)%w:ℕ):ℤ)-e,(((c/(w*w))%w:ℕ):ℤ)-e)
  let Check := List V → List V → List J → ℕ → Option ℕ
  let extend := fun (next : Check) (R Y : List V) (D : List J) (c : ℕ) =>
    let r := c%2
    let h := atD D (c/2%16)
    let p := (atD D (2*r)).1
    let u := bits (c/32)
    let v := bits (c/1048576)
    if transverse D r v then
      scan p (fun i => next R Y (D++[(h.1*p,plus h.2 (times h.1 (plus u (times i v))))]))
        (c/34359738368)
    else none
  let rotate := fun (next : Check) (R Y : List V) (D : List J) (c : ℕ) =>
    let m := atD D (c%16)
    let n := atD D (c/16%16)
    let k := m.1*n.1
    let w := (4*k+1)^3
    let pos := c/256%128
    let z := if pos=127 then c/32768 else (book >>> (128*pos))%340282366920938463463374607431768211456
    let a := unpack k z
    let b := unpack k (z/w)
    let f := unpack k (z/(w*w))
    let L := plus f b
    let U := plus f (neg b)
    if allowed m n a b f then
      (next (L::U::R) Y D (if pos=127 then z/(w*w*w) else c/32768)).bind fun s =>
        (next (neg L::neg U::R) Y D s).bind fun t =>
          next R (plus a (-(k:ℤ),0,0)::plus f (0,0,-(k:ℤ))::Y) D t
    else none
  let step := fun (next : Check) (R Y : List V) (D : List J) (x : ℕ) =>
    let c := x/8
    if x%8=0 then if conflict R Y c then some (c/16777216) else none
    else if x%8=1 then if small Y c then some (c/1024) else none
    else if x%8=2 then if parity Y c then some (c/32) else none
    else if x%8=3 then if excluded Y D c then some (c/64) else none
    else if x%8=4 then rotate next R Y D c
    else if x%8=5 then extend next R Y D c
    else if x%8=6 then
      if conflict R Y ((book >>> (16384+24*(c%128)))%16777216) then some (c/128) else none
    else none
  let check := fun n : ℕ =>
    Nat.repeat step n (fun _ _ _ _ => (none : Option ℕ))
  let run := fun (D : List J) (x : ℕ) =>
    (check 16 [(1,0,0),(0,1,-1),(0,0,1)] [] D x).isSome
  let Code := List (ℕ × List ℕ × List (ℕ × ℕ))
  let accept := fun (f : List J → ℕ → Bool) (p q : ℕ) (P Q : List V) (A : Code) =>
    let I := List.range P.length
    let K := List.range Q.length
    I.all fun i => I.all fun j =>
      if i < j then
        let a : J := (p,get P i)
        let b : J := (p,get P j)
        let w := fun k => (q,get Q k)
        let r := (A.lookup (100*i+j)).getD ([],[])
        let n := fun k : ℕ => (r.1[k]?).getD 0
        (K.all fun k => if n k=0 then true else f [a,b,w k] (n k)) &&
          K.all fun k => K.all fun l =>
            if k < l ∧ n k=0 ∧ n l=0 then f [a,b,w k,w l] ((r.2.lookup (100*k+l)).getD 0)
            else true
      else true
  let A : Code :=
    [
    (1,[24034927380131849008842628,
      24033157704699037259138948,
      0,
      975625063566944071121510522726909828,
      0,
      0,
      161599101497237766145924,
      0,
      738955160671923323197104182169904402686034099790326046385325248874372,
      7436467325052819449674457470949918596,
      20894590364715365208552165481297479556,
      463957290139991216858422029138122361880256111938277134043012,
      459105891362579269814148,
      1657322105212,
      0,
      0,
      27478923317259454307042795277046648422836023139913350786081950776360909827202981824388,
      0],[(204,73396165019524),
      (205,8314788828102617512633373669200770591486747813520483572395002222624159551283710565306578120202993113454226541358706953102819703971199446571431182742875035809829427659649434141695788588226042273825723265678008618214573440363491224166883495651858682684545696792414109102128156481630362074331135795656325396165799460737703286374725709276505159833226501467674164591759051947407166546271024130201037281370772624842087518929054173644818513265914171572428747231211239418938585519465187952017443471136051271838757743740985570462873093778988028145925239799175224667974217517781148134915503430271639834916337723353979053131911015688735378608185990894268958880036952758760112088096022090047442629932538327442730236830847961838246325179316468139159580081977328582732219613626037197068077129108124411235605142848465545617687218817191081710391396228),
      (207,73396165019524),
      (214,73396165019524),
      (215,73396165019524),
      (217,73396165019524),
      (405,73396165019524),
      (407,73396165019524),
      (414,73396165019524),
      (415,73396165019524),
      (417,73396165019524),
      (507,73396165019524),
      (514,73396165019524),
      (515,73396165019524),
      (517,73396165019524),
      (714,73396165019524),
      (715,627744183781995426446328285644720004),
      (717,73396165019524),
      (1415,73396165019524),
      (1417,14389219391051675743473294919618040980940269974676367578571926182122103158298096507943206563536343603015183887992330116883830943866307128356013189686148428359038397012983305027039028888185899709380370644795587282794751765509563803718686773117007522639866052745993866044643110284688088481694861383885035950639318115365277342766864100804070470860438120397145448398524506336988216881181756676011247496447806763011024548832339632189101360662649155719644898663536024901252172937709151721704967301428606270183378898227810990220095783944183668390341130278485342644931982501992653829048962510863157264258916265880617046358725245543277078460074138633381949155894695753014898763894107393009422576466766009063963675486302575102413432464252171349291692498319322951457370942347314172622957079970407233757890808954626788715754678046591415414361514656610305716863660225097907251156077100443981314832206437906758815407536145810113514180712695817207107910519218948377458732351693959761993402446833702352676765622430729392757997661985532184300657810384973100564125354064387759391603623327282739529008327746247058730109962760850082268088960762724095155973453015574078088747430521984860067015636718096774798076243765954265955509446801820523536432496247444304676823900967330296467656179400630639043046170483580940333373488960318046758043746549737229554969025807778874189978442852139925816711488161328221964502629363042792415798350136036611223930553277705018616289278353773969845940329571917171684680711713930610564),
      (1517,73396165019524)]),
    (2,[24034927380131849008842628,
      1659469687052,
      0,
      45075081014729583247551472801941380,
      49125541753629231339652064252266372,
      55453020343789573767364824398301060,
      161599101497237766145924,
      0,
      0,
      5958264815745874929767826078173750626180,
      59022566125355569095085963376854916,
      0,
      532984764562654666084090111740872580,
      1657322105212,
      0,
      0,
      42635645897262244846023057738303364,
      0],[(207,73396165019524),
      (208,73396165019524),
      (211,73396165019524),
      (214,73396165019524),
      (215,73396165019524),
      (217,73396165019524),
      (708,73396165019524),
      (711,73396165019524),
      (714,73396165019524),
      (715,3136397666176340825341253163734254603223040344108311450242647549410551551849329490790708006406631427354169483827730861838253713018556472419556142374540579386810385082645278456869582177714599702365354798722973064508774556001694787459293182330143103985902721919191079344131165742829347964869198329744752677058010772501769189729002888738269848276354988725480010244182370673544676801860486271707516668809852757453000537941558520914952526425439609762697942974767165503699372751638921292231543556443064072791314607794400497983324415204291307675138537857452644759900227458732294981524051275211657970961611304593329322062502894703392881763107961165290132441932701415594867594442567801526926289176847703956845882361887958133340465234715265739796607234590473224628941644371490110403954325635507449103221206428555522272673612218881667296272504963173107126645583292319378699305588337223755566760135263586685636342961849101986048340060940190591775990490180964003821959282755235083868708433443040994652723257866079935922641120566506424196),
      (717,73396165019524),
      (811,73396165019524),
      (814,73396165019524),
      (815,73396165019524),
      (817,73396165019524),
      (1114,73396165019524),
      (1115,73396165019524),
      (1117,73396165019524),
      (1415,73396165019524),
      (1417,574250310915506903858796620208932735495516626128051848432229764321214751056481478737267784291972858513284),
      (1517,73396165019524)]),
    (3,[24034927380131849008842628,
      24033157704699037259138948,
      42324596431301782804132869583669124,
      42310182476605626780306499954018180,
      42318103898059036407640033708214148,
      725242160803646769362409341165276976279040110068699512236201538488196,
      161599101497237766145924,
      5546039007693443789529207924561370679172,
      42312873446801814066710468869228420,
      5546040904416429901773714808512689211268,
      42326180839497452340935572734871428,
      2637901900602966076851044959210211350904405917512244922244,
      0,
      1657322105212,
      42312553595552221928095845071718276,
      0,
      0,
      42310176908592876759081564375615364],[(1215,73396165019524),
      (1216,73396165019524),
      (1516,73396165019524)]),
    (4,[24034927380131849008842628,
      1861339494668,
      551374428428,
      0,
      0,
      1024597779796594413212717257733498625030892152323642845388343172,
      161599101497237766145924,
      0,
      50229641294570784694487994220717587612194760022551798146022656376797830593124437019529316228,
      60789804813282819032885870164223623422118483993478931713646659460,
      8859070833082016588017071742025876200154542193884771387268,
      463643898679680760606515370409108789327206298436839704889220,
      17189688141778434373397654316656667311027720558624613649362454415148932,
      1657322105212,
      8070169494490312749385619913780156219015145872926570973060,
      7857500936024001277583206984483103813389204605610623502212,
      2274262627600687491975044,
      0],[(304,73396165019524),
      (307,73396165019524),
      (317,73396165019524),
      (407,73396165019524),
      (417,73396165019524),
      (717,73396165019524)]),
    (5,[24034927380131849008842628,
      24033157704699037259138948,
      0,
      2271903760335361044645764,
      0,
      0,
      161599101497237766145924,
      463825981275837279242116,
      0,
      0,
      0,
      0,
      0,
      1657322105212,
      59751342141432476452410393839649303071417061053823419156356,
      59589805803140791633952961419139953405178360927259842840452,
      29253134302243689168318074943733077140096598896654208310548921763977278808309561296772,
      0],[(204,73396165019524),
      (205,413101622736886033417349795418730189133766009849938069875233476360553303380909723688717753134965534803728130220046249840912053759112038869252101987554174675543244932996),
      (208,73396165019524),
      (209,73396165019524),
      (210,73396165019524),
      (211,73396165019524),
      (212,73396165019524),
      (217,73396165019524),
      (405,73396165019524),
      (408,73396165019524),
      (409,73396165019524),
      (410,73396165019524),
      (411,73396165019524),
      (412,273964252048119356730314209462785023500959161368241263074930405573706500882796441791482298507839150431321143242558741082350575216695411071738511209058278364721155515880714307156663640752706291588),
      (417,73396165019524),
      (508,73396165019524),
      (509,73396165019524),
      (510,73396165019524),
      (511,73396165019524),
      (512,73396165019524),
      (517,73396165019524),
      (809,73396165019524),
      (810,73396165019524),
      (811,73396165019524),
      (812,73396165019524),
      (817,73396165019524),
      (910,172672231609838948480201684490961932759081717783262682358867464536404705276882712470034721998476978972218585667871187996480368538220931784163259995735091966052353110993302985879252939823598364255848725530214238981438522536142220222845720098878573295435258634197758328865097628426562133784229651494438494231805149917467906385048935288548469877556737385230475437687955042254257781946833615276160288997523123507034223190857497224763654819765979628577274159264649809897305376425029866469041748124598779781942286812537677249092820899175789103345881664679024973841591517041882730684687525368070274824788323509823693650366973592332516665568692122863056345693565812024008889834905142416337105843729940890225580242872785255406140632278169336339979252097613562053247722938493987758214838733792950344439274523675741304937523062100392224184086278644790128717048119186587341601754306437417346670709775540328194887741998170549674966946270527259097791380905715889689634832815700141078484383240830226760468356),
      (911,73396165019524),
      (912,73396165019524),
      (917,73396165019524),
      (1011,73396165019524),
      (1012,73396165019524),
      (1017,73396165019524),
      (1112,73396165019524),
      (1117,73396165019524),
      (1217,73396165019524)]),
    (102,[0,
      1659469687052,
      0,
      3482598175399015561681156,
      185210933700547969554316,
      8916878093122358461200652,
      2606715553253796836559791103945084,
      0,
      173401559276964434941836,
      158052171458785331140988,
      38480054935076067205380,
      175171867982844051068812,
      459693874958327067742468,
      1657322105212,
      0,
      0,
      7310852956302975261425223594771297605516,
      0],[(2,52470329710270568051217438158876744997621123335976709512035453521140470170524051674462900862394394001554952988709328260708550875396),
      (7,45070328406673958924640694818085124),
      (14,86806179122831949033351548171746365262040779429936833638352789281478152147220373195177778931676765858343065721392472501830342461546256463851145429218688970957660858487976117180676),
      (15,11931160778923588367747822273534442345292637554359600228177276997978363250930536517239235435090052091759648484982936610984328005910199285703212017378695428),
      (17,400316846544422668805076274536651065764179099367002175375965169180999060713899479688228156188592913188513896749071082362280196),
      (207,9004025977260143632402803200882197221022212011692443541798921289516547561717406883666036544063121402965253044175359050760694317717388),
      (214,6147844983996010044862885548898097871580316698416608644313225985143146647971735294634224636629635326116260436734866972696099504861531142321285468707130998948588057388537776383311868385352355474375475009471146334179332141883140672387417813451451851418456215565817309742364479410184589898490942086227544193162470104310072771759214853962136963820826844192758384311265728284702061373167500),
      (215,4519811267246815788598479642342262751679513398930405848352778988347088575473634278704898227686699100102225529392279782286295265777958081416214149849971689102212626435595367358328413401675002521560590374974197620849349246982273368293138742775145184821888788488464371055065255320702370187538024669003956119093932034918430902185477186016351381999690128808157057786736368613376195975938168462144285495533006903624422604617877229365656767109769241969852001727587249274888706915284577812935879405770601177712729284626037874995926769373721937198000738578094442757116963606973922447852307336479954965718404753043174629169035031575355780),
      (217,11010283973665373220283287863320031238122577736989374981408363551802145239979703235679771267440844453206308962209432922886116842310707908836164479894415291148109618783210014702509936648213726122561517530804328374036807424674219596510540241706215083692808289590316552411695902028057098084554940589333225469482748000729597721259689529660805495844942289323617852927256761733623389729605022313124241826361485822483710458454816332149513725662549783096227846273175169311572329572348832753412292797309324248096169869367202372878057569176401016590181954892861663918380251267572687870171834647433515672919890764326224166353127237600775927541838191483798681573820838785737137446228283962401440107401291416946959946550516220268332293093769871440350236942042945098938764),
      (714,5559547011499839790434480897012023196972253635568741913154498464738823055106995999372005704300319683189401362685498872040887068495410335749383716710347597928245330925852551360953194380),
      (715,629202931777767492842176766704968068),
      (717,3497946989566794061642124),
      (1415,172633833334512228895024817304911617037182783814674646462995497659576883947345070115966773407183823237637144140932399797964612066675151350926839643207574646416707271266086522659621293746636494954864376983064158473483544760329618807620096413764304451950640487939125117668090208356411773099260895202908634379011422059727489613547126312871646750086309402796645294086562793113884161153652021992240061634939286210101872896651669627268),
      (1417,1274726592784622459768845969036569541796525938522695962030122453702613061669456486546122677579633987159165294409224029848786045022304010539709229151451217129195028889378400824372866720745661912825126355044547414182979915392805882889787232727869306158268386071950004335681459147954118491404459560664123085525520056599596694592451762120064338890751323912954228876184306738647830944942168436629263448054233484),
      (1517,12849821597891696863838605543289561728551412276804366757515624472795415144305429931043970602366985911938932235883990759001456569435796031289710424623802086554771774933680623205818260247884493241516429215082287134069422378817376029068616410638720981979753912656633763219228562936373394926708031803822365317383451934515896879074042595836941242564769322785564000241916365942624061920390790453992630965438935493176601268989305312237253333144566639943365796892855425755511997831819222298839479004419408419358994218188571115497042487166253400546103030721128066754784191847522873765325035811074010890393195260343169941608816321630908379474884130381119228544584899799474373166716956384872549715266249200807488171667686293272586989645051201520928273506935685550405492329607775596322061370842064445700)]),
    (103,[3722650560342277373805194341255172680554847288203524,
      0,
      153952349944940990566284,
      20175460957717251083465658252,
      42318106221451042170971714894172044,
      2637892040885329975113196567424642002566148151659776184204,
      153925319896838305746828,
      42312556070519997746817093719822220,
      153931600166534748573580,
      38480055499122847780748,
      38480054935076067205380,
      153943124877419085827980,
      0,
      1657322105212,
      153927561568532814630796,
      0,
      5547361791272287953149580169840262385548,
      153923526904018157703052],[(112,459695028433983387505028),
      (115,163985628321652719857132662873475877150307042228544334111660358426778681061581028630980029263256714708257317042109757123792918974342559450533772),
      (1215,459696179137839613120772)]),
    (104,[0,
      1861339494668,
      551374428428,
      3482599311438751779641604,
      0,
      7847345796727423102365964751812680944251938827385984590204,
      42635011612570316970689736318396796,
      0,
      0,
      155111041746656397121916,
      38480054935076067205380,
      0,
      459695028428487976849668,
      1657322105212,
      8069863264686566175876748841188561955044346422469032331532,
      2290792056834037082841348,
      0,
      1019291209037569486958498214023979378969881961369943732419819788],[(4,52697231250584040863177025686929672349460827258717693632054397180374531134706129857083399451956291011308511866858068958901349443543675593226562037463676368518433809596738347987652540916686095161604),
      (7,8833689989939569146609224682886446849810234731308748448435695065071963738399599863476646534308462682358363913959305980804999783645978408546077204343708163463035379166038421316328701999238499849139605754307958113964349497917496646796557135029654412897610498446604246075294914820),
      (8,3618100883964390121340609491234510836234261833287959314547974608887957465389740905225824032828723209766236292828455085979617843097779695679278822832915157715942691739752994432958885241133849736779634847174688048735602515790392732742789424536582129416306001775824495934967616936810364829424457284079702323029862150643854119444516924835003397681237367815104446542350723017346908287986496919476058942191070817563108542805248074401003803469309486341041361717065048056842776410638965881865242691679852804),
      (11,3070952738445670874273694906525007311295381189782251054199364922978186584271358947523084300054932031122858930631102395979719691617231798395271809666795673604364548),
      (16,626767304406614908627368950806124804),
      (407,43858132972603123266161190390461804519014336631232143199987992906101868302043646872295530505815955990029352059187007620044692730635488640527608717788500132752847375820823373073280864251183346094734417199854923774981340989700),
      (408,2270726029990863205636484),
      (411,36071923662103266327621476202465293753453185284),
      (416,45931478042136927231732789180820105683080929340150114900342212591315605901842061725829849103457903017719095784493916141417465389161333163187717228440109507970774123357696941402508),
      (708,38952753920811209368890380901751172),
      (711,1951713960668733224675791279012825066480030092783560712580),
      (716,2289024628716678696970636),
      (811,524968727824236933175551776926729655522644983005319368815583544113312248652757043566292620915832133431528298368084879576961305428720355162171214953795189650670481991477160690554094740280746035039874970885589903459112905894719460605231213825316004693912337603332608609147664220327933074032792054605540743829816854366214656519375118696051021968034478112370725160093374985248702796904389305469496325651748260725398525722163157941358481886579606318299112721370945563465988),
      (816,2289024623091577209268620),
      (1116,2284303414021167414552972)]),
    (105,[3480829623860086586251524,
      0,
      0,
      3482599311438751779641604,
      0,
      0,
      0,
      467370027993407998800140,
      35339260108820768025111548918652000785183348996,
      155111041746656397121916,
      38480054935076067205380,
      0,
      0,
      1657322105212,
      216969665297838119027093414656715784017793335564,
      2271320365530637416358148,
      0,
      0],[(102,9077493480886863716447179213030301520410680612466272252232550717111649563320831747641019883069968603273860989859711307704220207658146962680575490784898995624785288981984028704092769044060741971327729583043749798036881478508395291687029603587244364924443058091809389970495945610794937131257358157981778144703772108085756),
      (104,46331163682078037360940045208219788806874834326837843609046263709112154261215903288467313771184837955845634219379358467419325379362801997187309843324021031851534541687111254824444532597671078339531388444305857089913674247395987433755336599964591218696201395214776071317460644115368142103467297740882500271854540355256515103108),
      (105,130742752283028128020193032374104460),
      (106,12960811227659757394942712004485323609848589872610334048218434014350690476474494419559200094141743495523591576216766693979685208712151855115157688915396956840692558332),
      (111,35090304099614151930201730797150442499945337228),
      (112,459695028433983387505028),
      (116,919016795296617948060229298080871837056606070818156474744082680845042110388094740684170018988969951009648457776553535402722497679198645330573150627130034916896884015833969381764),
      (117,278900803259851724847897421719115561222791658830742157943331568233069837854917389166263408255049215998482703551672894758987526552797146622750303362043714479348151133072424104561810655115561154773842110738062811931072887439043080935670790313879878775011694590616893919914639640099147845425791236),
      (204,503634042730048561239901227980849127023817146198786960664868647122913215034312744094212164456057832398827866589039520003402111663507501817129767677186393490581448739450878747969495506943362893389238222892446186606000320723384958934393237999875532526297931083515333291770610280657172625972418506435421845166291508887364718801733847375265570323595675787631412492585995404731032754834013872850935872541891700384190377626474134355335618776126537443315826855193305738169170865566931980255192550465916028208556802959332674495772543402450694406328288076675029134443016474691732282408633914792388458513556277368978716217897121292114920916393234823556482985462144375488526230520885480713089940766796811547521228034657869835012081824031052561741138726886829414175324067235726992291176414641904824258297978702630931411848781608668971517255864652760094988776130403638591247034178838713127705387866955488006451099039189078123428197998595479469787498760770391867228886079898656787933565189973659799918997450893742558155525117677754232451690612708576656318996345133247577586896367966362994926005253792631333126111373323946160427697171703038329596773058782505224634467943104392313223854951879180400476296378361787264594039640100151204786274020634896644612672255915544218221683742524517824021796915681943887717584982428984240065230851530589271311325545029087309465642738589435970731082788940748049570803084285836562209232576049216390738217568487119659754607925130409278200599144552102807364178109881849538821967632890004300982744556787417662697150016460514013384303001174499193569061267440809562993426628973678906088502249353594340715511642497995176782614882839852561260143806037674993105411904734254170538331072213530086992133567925776240609566296935481921120498809192169497350723660100954018177773575319081468640209832678392533111881692427802943464161371732642180),
      (205,14746335012779302765340128163028260737599773348305199402684272612519710228243412653748337652840184261697423567859167797578859108710181838746172862346202244393271816003182787009535586700),
      (206,1670512160587381500228550738362511658522939629775356),
      (211,384415808013078885613482203332907672486963709997733203689697520448865825289318020919572081175045608109878626585833512489642584766496838174393759270564271709279432110288037746264122064031801975091883892437207811437788337131139654604260122875458914276844020280440362153219413866470642229669091169282953532456890334798311197821592245758567950999865185733317207025694822225314842974063413297688163200202309607471262741046174405188490216661217343136460261537032138413728441749701002306826874157645666502475710322244136065410544577965109357539561868),
      (212,457335576827706947965316),
      (216,10865378668159176917430101950391739953818873345690139786490291182411710748606272339907412885399962232089244399269149086638055350409904685652172924241711854636849532),
      (217,13677172673087236715076409613360459143711209644003800164933565183607594538156421414825337787084018076028460231413153778430132526852742264921621487410833601652123925027875663354500264596648764172487989950075154205491764080122514673504096779978145172508643178349461288693141883489901564144032641770427533146619443704386191091967817124934923256254334787490378575153370055765624451600504787338494737193134339883563376499269169499577786049121585709285893793905684944013583968659670692075564297181088646702170461487438979353236901306229579245016933356140853791121476650561717625803537535056498708209184265833079894725896458515845205809867522134357831159254853330259470508788371656122315771066839416275468581403474132865970325820774297415019820576840019523888246516118704921381126658960497978077216991451932769910321451927104382854897754863966620372792409419979119184723923281928301831467780347094494105519954712016029740041261887808094530819621845593217674776259181073795069954942312761621405804826409220724230198675589123524002277722016876416666214406384042978595779883604663933993495159475536848354502944962754775782149810498405669770579219303391189836546730828027273454632742146042168939405014779000801839993016621206279632956987185117687597928847308872423680804939810918812827306648126269727258911809552792915860479720048789027756236782831758192265569125052931266791875459078891424651801107131065431673001914454309009634130490650786543781355499281679791592186403636463074036615805548047534369195062315136210023300939255471836331365687680356790240982494439668378612254126461752974983094491654172308344971417954985078814810301879364991692750669267241697519229928260168064705882957287935800352363084178728429211771478350676310730487150939894431280951886029656958592996649374961129368007602354128500514108038905718543485786205219687441820069031145669654481030956718949587216914763061799209936587878442488037032374484179878568383541753012899799953676361118078820620576998979379118885233240148140225512763734973929354769453340451376633401989540327617251576532277265589537074380819121167100505685921327968849604935225633735838927325050466637040378501472955468192890468017965963643645463075503211709796295234884598490515487424712458545751134649117313372734591190049597876498037496002141014265948108694976774887598113080369921584102228566699408889658019550620386167465433255763802310226677589189680807677918125281302416543336411485751884317048744263650584884163295819726377042701238968774562989300681533860548846830431078708784130458139275390179708),
      (405,285203220615783048208893727937309937413307483241054084339043837363218309587926462458243215199390672381845026733271973909207741769983766924),
      (406,3503521309877432425663244275873949751478611600343535987196),
      (411,36071923662103265844671175888037920422300289284),
      (412,459106459168624048902532),
      (416,12700847347886887931307521990350213938481050439590077778477460960529469720147272424236157797341008790999546273847239839268416991684750292653418707998336972280631282303137175791335004546896951493169159924824993634443285304853544335409040459703725546825927499637355668507830719785535139940778725823007140434357544112484911826793990404),
      (417,131752130402380671993081297935406666314771808500485554317610157946765058858698656406187876638411213241309531259798618814332617179344091101860722172524489460227016896521086295247931416831315905559684122471711593617631493342493914047842205338154908575490758753695014154371273572647501714020278581702930214469227519581640656343216745509431840009644314277271544788832936232060519722896683522487687436551005599412123513306869569198673549344614750628760280675286526857138342168036602753708102032408849565961447901966889631243201165087283263549607306347563502839372059452650416638719824320312703240009367025922513519288873258747910296567683865892818517418848996019889126307724796311163653158510288294708457184011876760751568488646515003288313192651972850012604031289228226193481157762154001451628074418795857573308306751327178216246993476296078482754329441479717140079468807238070854060104177630340345553145164776002559972922980851138703173730807045534415249813465320363570297991074811254844844893391479495076567527469066752252911425197329841219645973736943010780871181391899884436534285285547392643306408481488713230655133118146570968684790350501748872224777323912792966962181930208824010303419551123716),
      (506,127347823509151259418496551175631116),
      (511,477415428562334044958988),
      (512,459694451403716273148292),
      (516,499244280257457684001036),
      (517,112505607702478811381073915136748406251499321808332821804401183795365834405362486411440329064370051587780874996070386006779957538995798457417383926925168330730345811731844362187020),
      (611,46367292032083183716143283641002364),
      (612,459693299028119189492100),
      (616,869934836056931711476458852818192278544978950067785956059907194650034681869184082824383954596208698080296822216240156747659506037937592303123059226804575581943429147443784969064095063946247233417210984724063209057720553856966445439832355721193852),
      (617,43716620687733054508972524910897304456844831688247928399371482462499822750624962950552642165193836220758160814458047910438386379398477315766255035844759850918645178170997419665192614119099815107430198682364261805335834032716823182214623211383280339564035076240624879967712500300169201185456747280896353947247770288943990627663546893610848322447097432248721542046727680452851135550149097584735373921051541330628900320810328488558153723582602821176465862771266235844824542664429939068),
      (1112,457333268149055098753412),
      (1116,8431419966096120788719820867369209328980415348614987141122399683779686550447949289198880053910223717564250901894837559057553436757108928047021530881219071622724848071898216160193655564310656053210690667722415093344768374149388),
      (1117,7750924295667236072013547710967686657845843777839509459025936437595689625992688366374353352548381444466724993145813273257301931432129186851331539775037226641442038930101382822208011745956108),
      (1216,457358056532085040517380),
      (1217,405799410734279271724914885243318597216756677542241425280537157834365207297351698259446139401507993961905941778153067255104100204181564134411591940505631489322615607556),
      (1617,58372933547179445696504549864079678576951860518362300902884157825008661638152253059833053953670164158585612384133843517044973880983920089141408178269767574567243643118995689732)]),
    (203,[2637753739342154121552484225666466089456956041605837492108,
      1659469687044,
      153952349944940990566284,
      42312400244813672272455817170521996,
      153952355004882225205132,
      153970220224953122295692,
      153925319896838305746828,
      0,
      153933336866618680020876,
      38480055499122847780748,
      38480054935076067086220,
      2637822871752401462626374753283237186678309935534750830476,
      42310654442748893951240717235916684,
      1657322105212,
      153927561568532814630796,
      0,
      0,
      153923526904018157703052],[(715,42312556069623790356112025718886284),
      (716,42310181855217026274866271062331276),
      (1516,34001665420878094947451386086208857588506212875259798419069567655646878007153404757131021553958216883138517673323393296071918397942451626701473788215945227004626353737663193811815653273137043218394779532)]),
    (204,[2688480788683450409160132483443276438842803433429421004676,
      1659469687044,
      551374428428,
      0,
      185210933700545822070660,
      8916878093122358459103492,
      2606715553253649262607201425435004,
      0,
      348383578884930473473058354226742639982947898562024099624261508,
      158052171458783183657340,
      37929249501780456773508,
      156876158908826283153284,
      43123691066597770217923611071092612,
      1657322105212,
      54154634470592571620276449280792452,
      16588796704035164333675172809368767930636,
      2276623807293514566904076,
      216969341009623248884374619277694979228057532676],[(307,9283334607272880566589865747861959247636348332466308189940994476826068156102427406950147370828946430342129124662815397160162397210984588406746326451922171761050006507072683251588)]),
    (205,[3480829564547030077647116,
      1659469687044,
      0,
      0,
      185210933700545822070660,
      505146077020543092568332,
      2606715553253649262607201425435004,
      465601441939809910796556,
      0,
      158052171458783183657340,
      37929249501780456773508,
      0,
      43123695084869323167263386456561540,
      1657322105212,
      869064053748396260409612,
      3477291818741645859418380,
      0,
      0],[(203,94965239511244127565563126084741133988121759589848964549521482547948863709383574253357310307283709830686998870049879456795130777647067223902266671942456040151078290880453102398430282042833063261987936349465888566975962605441788284606753888520955445853675920978401898810232661425692811163858696529847915732176193894073187346376677997321805594267777016220222044556),
      (208,20825550951595318218967043409781726985427157850719478951401067815408938973580738167411368900008934934178059009276192893189008000353290906283199226730051336077727457089778645510918901289183931852341503041994312144235739736083557764884056010947013203906646367451192146109704421700329850896271275756763895271033036426947621393139253011698034445350730633526410356403965153596297483800504799528863351281793879159161504054147168289679138552729750429164786753461086752227453231450934371424132),
      (211,28113043989363944037517934844057178731028479434877071910515698879995695106009411422196077895146172230642399895866072505073354617755152727318309723610292378199647348178729437207584133589112647675858113209923856305712152720994896396704127053908660079615771146463992122152605026765281347834894372421314359201372870131156992535300017308019033248979086991326646441509936456835731561397125463173016236736132897107165854909419222025067373583299868211249096097660262652392017653960635684213138653743621599992103220687477708230219473262311165692790516763155464465464634753304644087152176547039689111253024215407687912440462987972019103023586075450144335824043849465166326405181752232618428563664798254037073847899371540436130858278641642901590576958153564053902988109512900179632178143168765096866440184887539789927713242347731918191451162280875996617760380641088674234179043147551974161888630325778644972942224489333178181879440010856887022708647048243453987467778423681347710771487727911667122014404512622585655930926127894442417094793999345522564),
      (216,19023523470707155141864896803604443760252799658466606729881898218114409394038972260822935139659897473676445875923348841754838258909483637039210924961806084232550320912609533666786250672986627063699069904170657336306181524349035066334968000626267963165812270294734390490651824963488740294845045182013580695320800812118579076),
      (217,105567895872355362336437192896240642746433041985551089029816778300081770603154478676747821558631764829631351953628889141860755981535874658717859910624481152620306740636801730497991444823539803441708632858498584741077721926381135789532128520967931026344138015211584771551614010603676365608611411998728254713768110216929899458042643958909455758505430126567001128626830273030351714388171118939945979769070180635208276272290933086125233389539162163225732464190042833325847527752993398075146407658718848098361785028069793188161229549995180046090747014457074209852600698481387874498705765845770255232987742948676751202000758838255795003861464862119896717187001043864648629793506497483312217066448137215144673589211482919947610564890618289416945108351734096425547023995956667695527570326277741376440921848804866436),
      (308,45907748990461783609577186609825982298723548155167131589820328031770974705314779392788969630643111408250570785446341576484968491873679738511355999928362176692909597350736007084300),
      (311,350248329089830365025652276693579235216294724021667435331018592104910337521156651331476326588004395514056439994671974630175935198018509234056834106755383434804780251764832524),
      (316,25106259981665656220092345734573741458768682964717801485496551483774503338514758341816121061921555008064427251557071064927655315488328549801543172776173162152650074801942302502463808866378956808768925430540932138844577116977143867834829678887338202703943586616908678984430872869327126904249003650979690383098355311089896904461163940816259327840565516),
      (317,3497947564907144016361860),
      (811,839048055048515233392589183006132811760839292665843420073408450226113383585450777539014136728991346383465623879878704128680964239024283358422738660622870071049536724740873302702556249391754017555855771100243322378614151976595058018925648083420338749843086161078711515430713412752554832155644877698565377651493352613339088526235882831623070118410094882798259155522096198130406549048999170567909030243559157456405286621405136768741937012525947984509641907626468115860380796641614789686121291490810979024440938999670401054051080739759855492),
      (816,37670458766358196489485904852353810567721566820185296500499914585826129203279757615218420450048986198383636103834312831295716717185396525315889777995499561911751700089937159788420),
      (817,6291693385452983489946183146311817612489035660149959478265443305570268632234816763001179705543236418518624632876806729664538194111003930573430883844459132180767791189333997296042635111890929363538864159893160688406365008784870930820),
      (1116,1234385468426039799965835775762476124998144980372285923345297219273775827631555833935213420105309354272554063607854796737526594567475705409390614053467604811516146854952473142807238532),
      (1117,95944677399518650366148394881176915737738080509981389732678461925600894951045966007388650987811628177350669527061091864405532760468066795301434009318125652122777762518920890858202110389827046570087833701520931138184913508282520692510315166348886856751350102961922933894618492852739160533007109934014906254244469366622280219957853231634956370070185447490835713703162759153280998805323594642106365977756148146964041454062698911760658411079353097839997155716),
      (1617,3521558818597947156527492)]),
    (304,[2637753739342154121552484225666466089456956041605835394948,
      1861339494668,
      551374428428,
      0,
      42318106221451042170971714892074884,
      153923524655528690061188,
      153925319896838305746820,
      0,
      153933336866618677923716,
      38480055499122847780740,
      38480054935076067086212,
      153925259098277129752452,
      0,
      1657322105212,
      153927561568532812533636,
      42312874066368139725209372722204548,
      0,
      153923526904018155605892],[(307,1516112726955940077612310557325127590079881613615610140178798097549758226923779526258486868690206518876780949295768706477291358165341401445845715309380094569482362887202218070634519368390116917760661119270038522127394851904882255159501288646329284128601752594600984909588765204778948614773558791131897255615521220721124686527608366461895710389624002736473618779901430083892400557844341646479593348),
      (312,3228354221527471061056379806641093933783696411687756140353369097731620754432806444426054679990875427405505311060484783179749470213754241043325517740228414546126169089981907797132537902641917377455782678060531907707184816098360935384676989553986638151313299901617374734561898467867686688865547984027159164199582818555466934441453959912298910345186274526331433451759129690435440552193422361387708804450070770159040374418345075294160068207620230551406563437384847984362339413613261344307114446371424092806839941181982549711229476297429983800014466936281656335610193138193500656144535083123980233881360402934818582790430566252298040002853503863900581613728970815077500951504372188151035164522613658269624807026079005014593557905398192900463647086942666713877138057975883258747464208533120636371792444856046919938729582997197808930785891369705528264701508578977280898470167336868035726469097725238242459943485075164099097829909127319780760178659204),
      (316,663809991343547011110782770611267809350543079085502093697890609872686720653076041820826798657279603702792130073383265166571888839352459910646510270851335798145781282971450433846178172719203909219513016303410636705408332548936726222655319915880253515235966941133915728918318303290180084211883968194035392125295533930004174042476887107544500525739190952274697147385805654622333756819594206753377096272620901163883021839124659027902670341120669466640162985235823432169006077731344368786941486878410660616290362667551499234940310701779340),
      (712,5545830018062264034654670214896974565252),
      (716,23456354268649662569281656053512778238334330059797861630985696087827727421564201486907283347932249780678830446118600248681898127220232707360913827729315936805034652904026871378575033316127961591724948122358060352259748738179553804591628078526607497078428166739600655516044009909743937621116498779108831028678808939316796184988346215783589488442060705574480540133683970496496380421494241927536182081796031235222135830681793142855353893146316225853185736461468368503221243410455472924225004343134378659558726788805166128648070140225109209083414106598611923293353586389454401114276361056645501158611693691363258946302372005967428200065432953033376399212880982095602003333921508845462357535944531294516162374967131722407360617047709621942024638764471959589795190201540639447441194604576039901649060668701672332823443971726808298902274445656139261736575988484664856020652734299066750497418254626917766645911310885296682535376223371376340508280342889575241985775226705644869848270308141680407880814817239063665226103001414811298188),
      (1216,108606201918546518178600992295865370444870087396029970451661254501904768468632174991790964580924162311547110463230380310368416974013984118411374544542082186556366026649787509851253995935460095093130451732305627736227411455574320244393746881036771079220809666510347993925155449767332429739605145016581439341034153314734216093623412412869491594405949690519099930537814937029211728743262714096764235625261769410932164599351045786713902852492)]),
    (305,[3480829564547030077647116,
      153927568316791872556932,
      153952349944940988469124,
      42312398696335683013440733218606980,
      42318106221451042170971714892074884,
      28732734018364408068299815825274669289182900492,
      153925319896838305746820,
      465601441939809910796556,
      153933336866618677923716,
      38480055499122847780740,
      38480054935076067086212,
      2637822871752401462626374753283237186678309935534748733316,
      0,
      1657322105212,
      153927561568532812533636,
      153933332926488697114500,
      0,
      153923526904018155605892],[(1216,92064755912712575504091264433000542103666978486707355516016393932639931464865705306412655200785381640296748084404614208913361362021071462153958922087724035491057579378425021085170223311675908514277342785804701572)]),
    (405,[3480829564547030077647116,
      1861339494660,
      551374428420,
      0,
      0,
      477402178451027449655564,
      0,
      465601441939809910796556,
      182734370517467267543863251269495185996413332206691505320795004313031996651653500,
      11104788771935741700339811869524195368058247548,
      9448924277080383992622150624798252320164970876,
      126359532501513191309056002801864972,
      0,
      1657322105212,
      0,
      0,
      2284302256598814106888452,
      484840316912807239867026824418030381202842194377048388787480723375642172635740420],[(304,4209718700597666473473514116293020427773551707788315508088474552416089975905343575157726924322457866572815590728864190265313817401414306686250749901931398979327309665999075596),
      (306,42635011612579171408973206737922556),
      (312,171928804291459652245149062810642857420371081484),
      (314,3486736570258033452073356),
      (315,3477291819288109712994700),
      (406,42635011612579171417978214454143484),
      (412,561708915957484569600515761565760000043294603028316599537843393937807706086279117262316834731196764329513659514280858434852993442974797505234753571006951584568753430933334276),
      (414,3486734255978439306199436),
      (415,3477291836162322149208460),
      (612,2658014906161215012185774664676985936553197388099425937788),
      (614,273979166713822031074211555406850343845292495803933754186490887459285547610117754868033523665460402596658653117241324339627996515481247075323670748110334825893131702780072450494328007932675563060060813919549735308),
      (615,238957249727217004085065543312273804),
      (1214,216969484588115580915219032702253549850791068044),
      (1215,3477348905776821694427532),
      (1415,386678851980536783824545550214133335609417454072178917640489510522990414632502906588759309467782705932631275199067823964882972030654939530240681786872081491608493970542026934754021701385165009104838689215803788)])]
  accept run 5 17 [(0,1,2),(0,1,3),(1,2,2),(1,2,3),(1,3,2),(1,3,3)] [(0,1,4),(0,1,13),(1,3,6),(1,3,11),(1,6,3),(1,6,14),(1,7,8),(1,7,9),(1,8,7),(1,8,10),(1,9,7),(1,9,10),(1,10,8),(1,10,9),(1,11,3),(1,11,14),(1,14,6),(1,14,11)] A=true := by
  refine ⟨1204878965347717912026791914940634995039281313656578245286682566182625254283748527037788106672152090559099884702082771470773297607292131579217044480592720866903599511913495036527643594316689285947578594847378229185189339264405698523236468272202180769331400880075851385887124903864937212926045626565440769106041585124070151485560928082794580091277350172104708829893567811031235738098145351631328842872609885850455509219999852629462206120525430978612194978259528030198516755848185872270546863079216583953883901827144444464045528784277605148315923926324044743246212955907560958580099389117723561468852744863734173562726325886020731745200264771612095040565766942617602042785405582761017271557509098135876755439065143755878716468413582241900516618711648926096041919438893942090338942336081477816279973400471140651665700742455510699591949397719347466843572970971888903100276799435502044072108203034169837671756704002871751899023937207239856891877240277386615527763850467753078504594711977134362472720335897685768329304475453244342451529855480724900911613515719319460462428550009777729203172193057778897754583104479265663038468956425666566674569393354866115795596306495560698471960312670180440832344558337607401295169807366064197315932492953711379055539702331793361487893605133269759000817212138063556888983543790436898100108015062780262724296403450047703559319592449357240846157772329685423267212551629042726761814716632718428309874366243870690178865878283358120743390053881972693383282743377418368622196644271274044496469053778397352458409780255928484908019405224211904596588789884215951616074061228797923666238731269963173849771249837134318196490195523427871017263788599863226080874037824531684660629038325325404671927823474038847341889298551889765919570022513621436020180229631478051882296836262514396816733706710183443469614046661392344906796876267749827500316511154852350886294596612012784299837448727237703842349169348179412766688241923961645576404827124232976774175061886375535890821644995360898868039234852372647906425569428714844933054943004035683804179100958151825836494418755396287588242013532867624609242235978179015877814532696425304977828111377382147262503980898244193477116226171020530058501936090693800349687001943202037277137906849188256256862491266569986610792419878568182044991290091422706055139915895051519844872544293305220158485681063033749089329338858035807221092380379761535117307019815989809508662660499409270815458194399490728124274199027654302984249374516770278223563737760214236079981503580557482320119603770728291003767782737709670142916428952023225782117456052137896573657445097237272069430930267550272583509609443563612470997223413627841874115974362396004836799041947308531109201186679033870994474005901729655931195298020065510856530581929555412579414863652862190810751321166080107794304378990499430881704899165948468449353686455719625726338539327380981111922973113093075747843796133763446916472445168288955254691802222038076483582428121082253114573367042982667110160898193763961304692984743874812927701398734589605584149067080608990489796207929729078010380677033284168279819501363612005622902439466862209315547354561011026565650690724344109161268037084001573233311076306706036792415693570286851262294017235057517763521686298391086092090596127753875743909247220990100664899763503484938239486118189741405433546039190908291107263114643126047744127727977336500045711249394948575268481020689979228969146299928625987021118826402688470438327903784046379259548027504919764906007902630877548931726312759872351571962048200419204117409814466296316927029740015728366056392618552045445269458636558692860044109133426931241433116221871308399978194301143257859056060979202154978892897584163113608497301296336117460503059372012462277016175471626339770581370345040187521585366156597741111367742044465151496602823105961817503632547317894612009748723021486282608321223714981441195127791175073860454108362664687705962564916926779822974499877888401433232304759437842219468740549977218261492465168845876401451696000812862536884682703686868556281174804400553471245039863416919275228417775422246107875324872780817405237185952507861246004644310296194232863790274127346725978397411550349616246968143079291559132002398265833453758010406893258989160319788059230885637904935351632009784001438575718030156811945995510207491494923231340658332031947910207989747553136304255006841616141859873175687836861591970379717051700342050100053835395823032846982524909517620772104097261939863662060854549191518604708330460021284487692031982827433939219582655863985361429072970482794264654519359478642541195726277734016899485207907260596380650219144931880106486025752314367526343521534040327975104835568278416533511065109562736467479213349994770805844559054454724580508934631752658701739406011972905788587770127542448536267387681460943998419022347068480184055772329904561161133386188250613151527320101073804886306188805666108741227454438746890320832278826815850757487152641194803649826293251198113432582058721288245367487225285147852913804982472415102103692734175356580095249571028985909305921573405211878146494767337707855430818783153653474620764032072643568149809513296303594244544241152010044530850519968612656860616750414583773268939027504732275924633479627657350396070856038984044678538919897910344627432981755060528611013847190857942524690334101006855126627638333648633513002864259411238024606149532020017389469703260586601473936758537345384220098360108982409420198822786987354128186921774722208107076692076388586894828820292713334745468696581983313244802860636504100506324492701463782404052124167801017658308770264627866795217175015537908630228905260235197613222544675365896033906747377554191972766924360410596585513335002797786228595666307546073891668441954063851129502763752920157901681812017858086020917271947216044071065614697284462073848140247145864527035346310181,?_⟩
  intro V J plus neg times ip area vol common prim unit get atD conflict small parity transverse excluded row allowed scan bits unpack Check extend rotate step check run Code accept A
  let P : List V := [(0,1,2),(0,1,3),(1,2,2),(1,2,3),(1,3,2),(1,3,3)]
  let Q : List V := [(0,1,4),(0,1,13),(1,3,6),(1,3,11),(1,6,3),(1,6,14),(1,7,8),(1,7,9),(1,8,7),(1,8,10),(1,9,7),(1,9,10),(1,10,8),(1,10,9),(1,11,3),(1,11,14),(1,14,6),(1,14,11)]
  let K := List.range Q.length
  let F := fun i j : ℕ =>
      if i < j then
        let a : J := (5,get P i)
        let b : J := (5,get P j)
        let w := fun k => (17,get Q k)
        let r := (A.lookup (100*i+j)).getD ([],[])
        let n := fun k : ℕ => (r.1[k]?).getD 0
        (K.all fun k => if n k=0 then true else run [a,b,w k] (n k)) &&
          K.all fun k => K.all fun l =>
            if k < l ∧ n k=0 ∧ n l=0 then run [a,b,w k,w l] ((r.2.lookup (100*k+l)).getD 0)
            else true
      else true
  refine bands17 F ?_ ?_  ?_ ?_  ?_ ?_  ?_ ?_
  all_goals decide +kernel

set_option maxHeartbeats 1500000 in
/-- A second favorable point on a large squarefree level when both
5 and 7 split. -/
theorem second_region (N : ℕ) (hn : 24000019 < N) (res : N%24=19) (hf : Squarefree N)
    (r5 : N%5=2 ∨ N%5=3) (rq : N%7=1 ∨ N%7=2 ∨ N%7=4)
    (s x y : ℤ) (hs : 0 < s) (hy : 0 < y) (hyx : y < x)
    (h3 : x%3=0) (k3 : y%3≠0) (hN : 3*s^2+x^2+y^2=(N:ℤ)) :
    ∃ t u v : ℤ, 0 < t ∧ 0 ≤ v ∧ v < u ∧ u%3=0 ∧
      3*t^2+u^2+v^2=(N:ℤ) ∧ (t≠s ∨ u≠x) := by
  by_contra none
  obtain ⟨odd,evx,evy,par⟩ := seed_congruences s x y (by clear * - hN res; omega)
  obtain ⟨book,cert⟩ := checked7
  exact table_valid (s,x,y) 5 7 _ _ _ _
    (two_at_5 N s x y hN r5) (two_at_7 N s x y hN rq)
    (valid_run book N s x y hN odd evx evy h3 k3 (one_only N res s x y hN none)
      hf hn par hs hyx hy) cert

set_option maxHeartbeats 1500000 in
/-- A second favorable point on a large squarefree level when both
5 and 17 split. -/
theorem second_region_17 (N : ℕ) (hn : 24000019 < N) (res : N%24=19) (hf : Squarefree N)
    (r5 : N%5=2 ∨ N%5=3) (rq : N%17=3 ∨ N%17=5 ∨ N%17=6 ∨ N%17=7 ∨ N%17=10 ∨ N%17=11 ∨ N%17=12 ∨ N%17=14)
    (s x y : ℤ) (hs : 0 < s) (hy : 0 < y) (hyx : y < x)
    (h3 : x%3=0) (k3 : y%3≠0) (hN : 3*s^2+x^2+y^2=(N:ℤ)) :
    ∃ t u v : ℤ, 0 < t ∧ 0 ≤ v ∧ v < u ∧ u%3=0 ∧
      3*t^2+u^2+v^2=(N:ℤ) ∧ (t≠s ∨ u≠x) := by
  by_contra none
  obtain ⟨odd,evx,evy,par⟩ := seed_congruences s x y (by clear * - hN res; omega)
  obtain ⟨book,cert⟩ := checked17
  exact table_valid (s,x,y) 5 17 _ _ _ _
    (two_at_5 N s x y hN r5) (two_at_17 N s x y hN rq)
    (valid_run book N s x y hN odd evx evy h3 k3 (one_only N res s x y hN none)
      hf hn par hs hyx hy) cert

/-! ## Improving the gap and separating favorable points -/

/- Rotate the two unweighted coordinates if the numerator is divisible
by five. Both quotients are integral. If x < y this strictly reduces y-x.
If x > y it gives a different favorable point unless x=3y. -/
private theorem turn_five (x y : ℤ) (hx : 0 ≤ x) (hy : 0 < y)
    (h3 : x%3=0) (k3 : y%3≠0) (hd : 5 ∣ 4*x+3*y) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u%3=0 ∧ v%3≠0 ∧ x^2+y^2=u^2+v^2 ∧
      (x < y → v-u < y-x) ∧ (y < x → v < u) ∧ (x≠3*y → u≠x) := by
  obtain ⟨u,h⟩ := hd
  let w := 4*y-3*x
  obtain ⟨t,ht⟩ : (5:ℤ) ∣ w := by unfold w; omega
  unfold w at ht
  have eq : x^2+y^2=u^2+t^2 := by
    have e := congrArg (fun r : ℤ => r^2) h
    have f := congrArg (fun r : ℤ => r^2) ht
    linarith only [e,f]
  by_cases he : 0 ≤ t
  · exact ⟨u,t,by omega,by omega,by omega,by omega,eq,by omega,by omega,by omega⟩
  exact ⟨u,-t,by omega,by omega,by omega,by omega,by rw [neg_sq]; exact eq,by omega,by omega,by omega⟩

/-! ## Direct rotations for small and exceptional multipliers -/

/- For the multiplier five, only x=0 and x=3y are left out.
When x is larger, rotate just the last two coordinates. -/
set_option maxHeartbeats 750000 in
private theorem lift_five (N : ℕ) (hn : N%24=19)
    (s x y : ℤ) (hs : 0 < s) (hx : 0 < x) (hy : 0 < y)
    (h3 : x%3=0) (ne : x ≠ 3*y) (he : 5^2*(3*s^2+x^2+y^2)=(N:ℤ)) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  obtain ⟨os,xe,ye,xy⟩ := seed_congruences s x y (by norm_num at he; omega)
  by_cases h : y ≤ x
  · exact angle_pair N hn (5*s) (5*x) (5*y) (5*s) (4*x+3*y) (3*x-4*y)
      (by linarith only [he]) (by linarith only [he]) (by omega) (by omega)
      (by omega) (by omega) (.inr (by omega))
  exact angle_pair N hn (s+2*x-2*y) (6*s+2*x+3*y) (6*s-3*x-2*y)
    (s-2*x-2*y) (6*s-2*x+3*y) (6*s+3*x-2*y)
    (by linarith only [he]) (by linarith only [he]) (by omega) (by omega)
    (by omega) (by omega) (.inl (by omega))

/- For the multiplier seven, only x=0 is left out. -/
set_option maxHeartbeats 950000 in
private theorem lift_seven (N : ℕ) (hn : N%24=19)
    (s x y : ℤ) (hs : 0 < s) (hx : 0 < x) (hy : 0 < y)
    (h3 : x%3=0) (he : 7^2*(3*s^2+x^2+y^2)=(N:ℤ)) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  obtain ⟨os,xe,ye,xy⟩ := seed_congruences s x y (by norm_num at he; omega)
  by_cases h : x ≤ y
  · exact angle_pair N hn (5*s-2*x-2*y) (6*s-x+6*y) (6*s+6*x-y)
      (5*s+2*x-2*y) (6*s+x+6*y) (6*s-6*x-y)
      (by linarith only [he]) (by linarith only [he]) (by omega) (by omega)
      (by omega) (by omega) (.inl (by omega))
  by_cases k : 5*(x-y) ≤ 12*s
  · exact angle_pair N hn (7*s) (7*x) (7*y) (5*s+2*x-2*y) (6*s+x+6*y) (6*s-6*x-y)
      (by linarith only [he]) (by linarith only [he]) (by omega) (by omega)
      (by omega) (by omega) (.inl (by omega))
  exact angle_pair N hn (7*s) (7*x) (7*y) (s+4*y) (7*x) (12*s-y)
    (by linarith only [he]) (by linarith only [he]) (by omega) (by omega)
    (by omega) (by omega) (.inl (by omega))

/- Two rotations suffice on either side of X=Y. The first witness
keeps 13s. The second has first coordinate different up to sign. -/
set_option maxHeartbeats 1200000 in
private theorem lift_thirteen (N : ℕ) (hn : N%24=19)
    (s x y : ℤ) (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 < y)
    (h3 : x%3=0) (he : 13^2*(3*s^2+x^2+y^2)=(N:ℤ)) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  obtain ⟨os,xe,ye,xy⟩ := seed_congruences s x y (by norm_num at he; omega)
  have fst : ∃ u v : ℤ, 3*(13*s)^2+u^2+v^2=(N:ℤ) ∧ u%3=0 ∧ -u ≤ v ∧ v ≤ u := by
    by_cases h : y ≤ x
    · exact ⟨13*x,13*y,by linarith only [he],by omega,by omega,by omega⟩
    · exact ⟨5*x+12*y,12*x-5*y,by linarith only [he],by omega,by omega,by omega⟩
  obtain ⟨u,v,eq,uv,ok⟩ := fst
  by_cases low : 5*y > 24*s+11*x
  · exact angle_pair N hn (13*s) u v (7*s-2*x+6*y) (-6*s+11*x+6*y) (18*s+6*x-5*y)
      eq (by linarith only [he]) uv (by omega) ok (by omega) (.inl (by omega))
  by_cases high : x > 12*s+17*y
  · exact angle_pair N hn (13*s) u v (7*s+2*x-6*y) (6*s+11*x+6*y) (18*s-6*x+5*y)
      eq (by linarith only [he]) uv (by omega) ok (by omega) (.inl (by omega))
  exact angle_pair N hn (13*s) u v (7*s-6*x-2*y) (18*s+5*x+6*y) (6*s+6*x-11*y)
    eq (by linarith only [he]) uv (by omega) ok (by omega) (.inl (by omega))

set_option maxHeartbeats 1200000 in
private theorem lift_seventeen (N : ℕ) (hn : N%24=19)
    (s x y : ℤ) (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 < y)
    (h3 : x%3=0) (he : 17^2*(3*s^2+x^2+y^2)=(N:ℤ)) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  obtain ⟨os,xe,ye,xy⟩ := seed_congruences s x y (by norm_num at he; omega)
  have fst : ∃ u v : ℤ, 3*(17*s)^2+u^2+v^2=(N:ℤ) ∧ u%3=0 ∧ -u ≤ v ∧ v ≤ u := by
    by_cases h : y ≤ x
    · exact ⟨17*x,17*y,by linarith only [he],by omega,by omega,by omega⟩
    · exact ⟨8*x+15*y,15*x-8*y,by linarith only [he],by omega,by omega,by omega⟩
  obtain ⟨u,v,eq,uv,ok⟩ := fst
  by_cases low : 5*y > 24*s+19*x
  · exact angle_pair N hn (17*s) u v (7*s-8*x+4*y) (-12*s+4*x+15*y) (24*s+9*x+4*y)
      eq (by linarith only [he]) uv (by omega) ok (by omega) (.inl (by omega))
  by_cases high : 23*x ≥ 12*s+y
  · exact angle_pair N hn (17*s) u v (13*s+2*x-6*y) (6*s+14*x+9*y) (18*s-9*x+10*y)
      eq (by linarith only [he]) uv (by omega) ok (by omega) (.inl (by omega))
  exact angle_pair N hn (17*s) u v (13*s-6*x-2*y) (18*s+10*x+9*y) (6*s+9*x-14*y)
    eq (by linarith only [he]) uv (by omega) ok (by omega) (.inl (by omega))

/-! ## Three choices of quaternion with a prescribed sign -/

/- A short interval containing three consecutive choices. -/
private theorem close_args (n : ℕ) (hn : 4800 ≤ n) (res : n%3≠0) :
    ∃ r : ℕ, ∀ t : ℕ, r ≤ t → t ≤ r+2 → 2*n ≤ 7*t^2 ∧ 3*t^2 < n := by
  let m := Nat.sqrt (n/3)
  have lm : 40 ≤ m := Nat.le_sqrt'.mpr (by omega)
  have small : m^2 ≤ n/3 := Nat.sqrt_le' _
  have big : n/3 < (m+1)^2 := Nat.lt_succ_sqrt' _
  refine ⟨m-2,?_⟩
  intro t l u
  have h : 38 ≤ t := by omega
  have step : 6*(t+3)^2 ≤ 7*t^2 := by nlinarith only [h]
  have hi : (m+1)^2 ≤ (t+3)^2 := Nat.pow_le_pow_left (by omega) _
  have lo : t^2 ≤ m^2 := Nat.pow_le_pow_left (by omega) _
  omega

/- When the third entry has at least six sevenths of the weighted
norm, the quartic coefficient governing the sign average is nonnegative. -/
private theorem dominant (A B C D : ℤ)
    (bound : 2*(A^2+B^2+3*C^2+3*D^2) ≤ 7*C^2) :
    0 ≤ A^4+B^4-6*A^2*B^2 + 9*(C^4+D^4-6*C^2*D^2) := by
  have h : 0 ≤ C^2-2*(A^2+B^2)-6*D^2 := by linarith only [bound]
  have l : 0 ≤ 18*C^2-(A^2+B^2) := by
    linarith only [h,sq_nonneg C,sq_nonneg D]
  linarith only [mul_nonneg (sq_nonneg C) h,
    mul_nonneg (add_nonneg (sq_nonneg A) (sq_nonneg B)) l,
    sq_nonneg (A^2-B^2),sq_nonneg (D^2)]

private theorem pair_parity (p x y t z : ℤ) (odd : p%2=1)
    (val : x^2+y^2+3*t^2+3*z^2=2*p) : x%2=y%2 ∧ t%2=z%2 := by
  have residue (a : ℤ) : a^2%4=a%2 := by
    obtain ⟨k,hk⟩ : ∃ k : ℤ, a=2*k+a%2 := ⟨a/2,by omega⟩
    rcases (show a%2=0 ∨ a%2=1 by omega) with h|h
    · rw [h] at hk ⊢
      rw [hk,show (2*k+0)^2=4*k^2 by ring]
      omega
    · rw [h] at hk ⊢
      rw [hk,show (2*k+1)^2=4*(k^2+k)+1 by ring]
      omega
  have hx := residue x
  have hy := residue y
  have ht := residue t
  have hz := residue z
  have bin (v : ℤ) : v%2 = 0 ∨ v%2 = 1 := by omega
  rcases bin x with h|h <;> rcases bin y with i|i <;>
    rcases bin t with j|j <;> rcases bin z with k|k <;> omega

private theorem axis_seed
    (rep : ∀ n : ℕ, n%3≠0 → ∃ s x y : ℕ, 3*s^2+x^2+y^2=n)
    (p t : ℕ) (res : p%3≠0) (lo : 2*p ≤ 7*t^2) (hi : 3*t^2 < p) :
    ∃ A B C D : ℤ, A^2+B^2+3*C^2+3*D^2=(p:ℤ) ∧ 0 < C^2+D^2 ∧
      0 ≤ A^4+B^4-6*A^2*B^2 + 9*(C^4+D^4-6*C^2*D^2) ∧
      max C.natAbs D.natAbs=t := by
  obtain ⟨d,a,b,e⟩ := rep (p-3*t^2) (by omega)
  have dt : d^2 ≤ t^2 := by omega
  have le : d ≤ t := by nlinarith only [dt]
  have norm : (a:ℤ)^2+(b:ℤ)^2+3*(t:ℤ)^2+3*(d:ℤ)^2=(p:ℤ) := by
    exact_mod_cast (show a^2+b^2+3*t^2+3*d^2=p by omega)
  refine ⟨a,b,t,d,norm,?_,dominant _ _ _ _ ?_,?_⟩
  · exact_mod_cast (show 0 < t^2+d^2 by omega)
  · rw [norm]
    exact_mod_cast lo
  · simpa using max_eq_left le

/- On replacing both coordinate pairs by their sums and differences
the norm doubles and the quartic is multiplied by -4. -/
set_option maxHeartbeats 800000 in
private theorem diagonal_seed
    (rep : ∀ n : ℕ, n%3≠0 → ∃ s x y : ℕ, 3*s^2+x^2+y^2=n)
    (p t : ℕ) (odd : p%2=1) (res : p%3≠0) (lo : 2*(2*p) ≤ 7*t^2) (hi : 3*t^2 < 2*p) :
    ∃ A B C D : ℤ, A^2+B^2+3*C^2+3*D^2=(p:ℤ) ∧ 0 < C^2+D^2 ∧
      A^4+B^4-6*A^2*B^2 + 9*(C^4+D^4-6*C^2*D^2) ≤ 0 ∧
      C.natAbs + D.natAbs=t := by
  obtain ⟨z,x,y,e⟩ := rep (2*p-3*t^2) (by omega)
  have htz : z^2 ≤ t^2 := by omega
  have le : z ≤ t := by nlinarith only [htz]
  have norm : (x:ℤ)^2+(y:ℤ)^2+3*(t:ℤ)^2+3*(z:ℤ)^2=2*(p:ℤ) := by
    exact_mod_cast (show x^2+y^2+3*t^2+3*z^2=2*p by omega)
  obtain ⟨xy,tz⟩ := pair_parity _ _ _ _ _ (by omega) norm
  obtain ⟨A,B,ha,hb⟩ : ∃ A B : ℤ, A+B=(x:ℤ) ∧ A-B=(y:ℤ) :=
    ⟨((x:ℤ)+y)/2,((x:ℤ)-y)/2,by omega,by omega⟩
  obtain ⟨C,D,hc,hd⟩ : ∃ C D : ℤ, C+D=(t:ℤ) ∧ C-D=(z:ℤ) :=
    ⟨((t:ℤ)+z)/2,((t:ℤ)-z)/2,by omega,by omega⟩
  have dom := dominant (x:ℤ) y t z (by rw [norm]; exact_mod_cast lo)
  rw [← ha,← hb,← hc,← hd] at norm dom
  refine ⟨A,B,C,D,by linarith only [norm],?_,by linarith only [dom],by omega⟩
  have ts : 0 < (t:ℤ)^2 := by exact_mod_cast (show 0 < t^2 by omega)
  rw [← hc] at ts
  linarith only [ts,sq_nonneg (C-D)]

/- Check the norm table in groups of ten rows. -/
private theorem mark_ranges (P : Fin 40 → Prop)
    (h0 : ∀ x : Fin 40, x.val < 10 → P x)
    (h1 : ∀ x : Fin 40, 10 ≤ x.val ∧ x.val < 20 → P x)
    (h2 : ∀ x : Fin 40, 20 ≤ x.val ∧ x.val < 30 → P x)
    (h3 : ∀ x : Fin 40, 30 ≤ x.val → P x)
    : ∀ x, P x := by
  intro x
  by_cases t : x.val < 10
  · exact h0 x t
  by_cases t : 10 ≤ x.val ∧ x.val < 20
  · exact h1 x t
  by_cases t : 20 ≤ x.val ∧ x.val < 30
  · exact h2 x t
  exact h3 x (by omega)

/- For each sign there are three quaternions of norm p that can be
distinguished even if the last coordinates are swapped or negated.
For large p the proof uses three consecutive third coordinates
or three consecutive sums of the last two coordinates. -/
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem three_norms
    (rep : ∀ n : ℕ, n%3≠0 → ∃ s x y : ℕ, 3*s^2+x^2+y^2=n)
    (p : ℕ) (b : Bool) (hp : p.Prime) (lo : 13 ≤ p)
    (other : p ∉ ([13,17,19,23,29,31,37,41,43,47,61,71,73,101,139] : List ℕ)) :
    let K := fun (A B C D : ℤ) =>
      A^4+B^4-6*A^2*B^2 + 9*(C^4+D^4-6*C^2*D^2)
    let good := fun (p : ℕ) (b : Bool) (q : (ℤ × ℤ × ℤ × ℤ)) =>
      let A := q.1
      let B := q.2.1
      let C := q.2.2.1
      let D := q.2.2.2
      A^2+B^2+3*C^2+3*D^2=(p:ℤ) ∧ 0 < C^2+D^2 ∧
        (if b then 0 ≤ K A B C D else K A B C D ≤ 0)
    let key := fun (b : Bool) (q : (ℤ × ℤ × ℤ × ℤ)) =>
      let x := q.2.2.1.natAbs
      let y := q.2.2.2.natAbs
      if b then max x y else x+y
    ∃ u v w, good p b u ∧ good p b v ∧ good p b w ∧
      key b u < key b v ∧ key b v < key b w := by
  intro K good key
  have res : p%3≠0 := by
    intro e
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero e)
    omega
  have odd : p%2=1 := by have := hp.eq_two_or_odd; omega
  let n := if b then p else 2*p
  have make_one (t : ℕ) (bounds : 2*n ≤ 7*t^2 ∧ 3*t^2 < n) :
      ∃ q, good p b q ∧ key b q=t := by
    obtain ⟨ll,uu⟩ := bounds
    cases b
    · obtain ⟨A,B,C,D,hn,hl,hk,ht⟩ := diagonal_seed rep p t odd res ll uu
      exact ⟨(A,B,C,D),⟨hn,hl,hk⟩,ht⟩
    · obtain ⟨A,B,C,D,hn,hl,hk,ht⟩ := axis_seed rep p t res ll uu
      exact ⟨(A,B,C,D),⟨hn,hl,hk⟩,ht⟩
  by_cases small : p < 4800
  case neg =>
    obtain ⟨r,h⟩ := close_args n (by unfold n; split <;> omega) (by unfold n; split <;> omega)
    obtain ⟨u,hu,ku⟩ := make_one r (h r (by omega) (by omega))
    obtain ⟨v,hv,kv⟩ := make_one (r+1) (h _ (by omega) (by omega))
    obtain ⟨w,hw,kw⟩ := make_one (r+2) (h _ (by omega) (by omega))
    exact ⟨u,v,w,hu,hv,hw,by omega,by omega⟩
  /- The small table handles residues one and five modulo six.
  Zero marks a separate case. A small positive entry is a proper
  divisor. Otherwise the low bit of each of six fields selects
  either a six-bit value t for make_one, or explicit quaternion
  coordinates of widths 7,6,6,5. The first three fields are for
  the nonnegative sign, the last three for the nonpositive sign. -/
  let decode := fun (z : ℕ) =>
    (((z%128:ℕ):ℤ), ((z/128%64:ℕ):ℤ), ((z/8192%64:ℕ):ℤ), ((z/524288%32:ℕ):ℤ))
  let skip := fun (z : ℕ) => if z%2=0 then z/128 else z/33554432
  let track := fun z => skip (skip (skip z))
  let mark := fun b z => if z%2=0 then z/2%64 else key b (decode (z/2))
  let entry := fun (p : ℕ) (b : Bool) (z : ℕ) =>
    if z%2=0 then
      let t := z/2%64
      let m := if b then p else 2*p
      2*m ≤ 7*t^2 ∧ 3*t^2 < m
    else good p b (decode (z/2))
  let pass := fun (p : ℕ) (b : Bool) (z : ℕ) =>
    let v := skip z
    let w := skip v
    entry p b z ∧ entry p b v ∧ entry p b w ∧
      mark b z < mark b v ∧ mark b v < mark b w
  let test := fun (p z : ℕ) =>
    if z=0 then p < 13 ∨ p ∈ ([13,17,19,23,29,31,37,41,43,47,61,71,73,101,139] : List ℕ)
    else if z < 128 then 1 < z ∧ z < p ∧ p%z=0
    else pass p true z ∧ pass p false (track z)
  let rows : List (List ℕ) :=
    [[0,0,0,0,0,0,0,0,
      5,0,0,5,0,0,0,0,
      7,345684140669321086013021829040875520271,5,513144974383138600730433300282205028879,0,5,135917243244180945259082327535405523634503697,0,
      0,7,2282011303649809914897735938491153,2287081896374594485565138880463377,5,91348591424758101242895834072375018947379473,7,5,
      683286489967465692924038469369764807187,0,681916053185349662127958969753716932629,684615393445296650774291846588683797013,2596311929233510177556554865213971,348467870965074980111437719219994657045,5,7],
     [11,5,767028183291690495473817323905553022999,766986971969458478472342212844750651927,7,768337613119772556567324503111207256599,0,11,
      5,181068220245931326631185854803589760023,3250422124653988086609683547177497,5,3245431978535467617558979353280793,7,3245430750415516222825215234688025,3255574411603565286258878461297687,
      13,850769876614068212865713268788041892123,5,47476920326672890972381991855065389515948571,47466117669659936631538899864650896130458395,5,11,935841439404286356200527669297081762843,
      3580010061967384199177921878852379,3569950551536708036888213254587675,3585163577485390900240747004444701,7,5,11,3574861479013005359296896285295389,5,
      7,13,3899539717418570253983229665132573,1020912680171647631695477708915093816605,1023549076469086480368161150394444038431,1022220172991245923128594963611741357341,5,1023571136163198272999128790689646691357],
     [1023570814142178896847219653844720976415,5,13,3899543421564884055119622231344413,11,4223983984852081258770791254786333,7,4224059518534966491012631200023073,
      5,4229049664509564598038790632669473,4218991382493951418704545652425505,5,4218913392120214002999345404740385,4219068144299002519766784404390177,4229132587295704043402651645296673,7,
      17,1108620966272317287371668423345325490467,5,13,7,5,4558796039104936293176449289979425,4548501329733443493811469186778147,
      4553647456301672892447641184535331,4543511183614923024760180943373603,11,17,5,7,4558720524757854700250020523819557,5,
      4553574398194384273319811939862051,11,7,4873100349348067302902591980093987,4867948062242762689713347812689443,1276144266206579981436166144001276151587,5,1277411513653655499493192181700350755875],
     [19,5,4873097892810948845613643423825959,7,4868029756613875759594405514724135,13,4883240326183638864227708806645541,4868028528496432257365779212682279,
      5,19952116859895264530239866151,17,5,5192545853735184026943491433072421,5202610296585418690969484347344167,13,11,
      5202687058690486772919097270240807,7,5,5197617694080895201705020148958249,5197695684303333575370525481403177,5,7,1363854811299604754446405166536225473833,
      5202691990956751968894832707928873,19,21199877097465778281350448681,21199884253937788843055957033,5,5527208088380108088396842063136041,11,5,
      5522055800977110784037725591863851,5522216713837117085179098211321641,5527206859962684210395058201969707,5522061961811805479175815413385257,7,11,5,5532281156689859641637085918562345],
     [13,5,22447488653700309664409862189,22447488617095016743063011885,17,7,22447488580489793537827685165,22447337354658338036405781549,
      5,5851651127396195215288190019600685,7,5,11,5851804651606111171250353162192173,5846658524884551859271983354103341,17,
      23,13,5,7,5841667150650912177708471167238959,5,23694948874289935457298990637,19,
      7,23694951382182331168273220911,13,23695100063516061779394332717,5,6176172156932450010054302177985839,6171173393741729556633317507352877,5,
      6186470570598864155092310466529581,7,11,6171178326154278007322479295514669,19,6176168472277777658371930447709999,5,6171094175245973272027784243333167],
     [24942713907437446581142454577,5,24942565189498387271798244657,13,24942560357316095912567654703,24942562645000662364318631983,24942711619752916911491433521,7,
      5,17,24942560320710873875429214001,5,7,6500690729933543431822480878109235,6495615204935594585183875938404401,6495776117802684147853811491292211,
      11,6500683340976829865461923841066291,5,6495537214562077377661943034200627,6495774889682732753015610879820595,5,23,11,
      26190178960206934345405990451,99907595338916263118643,7,99907576905603823452725,5,13,26190323102779111975674725173,5,
      17,6815069326399339665165220606674995,19,7,6825211759472269516155345206004019,23,5,6825286065042359825640447501452341],
     [7,5,27437783433182188930988017205,17,27437783396576895502833959223,11,27437936910092846511869149751,27437783359971743276092901429,
      5,7,27437934365595156213302051895,5,27437783323366379367727908151,27437936653279652837473715509,7,13,
      104667422486418102978869,27235640445479047434168502835,5,19,11,5,27255606500863917314782806073,7,
      13,28685394696000554778826408249,17,11,5,28685396983684910656987889977,28685394879603199358403657785,5,
      19,28685394842998046659081962809,28685394659395190930523833913,28685545848621389244725773369,28685399638574904840715044663,7,5,28685701906635100354203633465],
     [29,5,7,23,7464110157207791897477628081228599,7474326895697335147224475786838587,7464184462775594522607393384221239,7479558401447224378491276933219387,
      5,11,13,5,114185366250283073571129,114186536765073237509435,114185951857872609494587,114185357663097260624441,
      7,19,5,29,17,5,29933157331647656292492788285,29933011121601171415901424441,
      11,7,29933464358679557777918018621,13,5,7788782254270266939075341936790329,7,5,
      7798840536281304749453137854629181,31180620206548458722156414779,23,31180771175566754616928389691,13,31180922438003361881165695547,5,7],
     [31,5,31180773646853928840450820157,31180617918863997333830386239,7,118944626223507818185279,11,118944616796295122666559,
      5,23,118945193537422891174971,5,118944626083869841460283,7,17,19,
      30988193340593215800107632191,8113225293432673928118794593519423,5,32428380480724229746253152831,32428229181682258075365443135,5,13,32428380407513783421542351425,
      32428382658592916231635897149,17,32428384946277445729755611969,7,5,32428231616364280097850558527,32428387417564692039807844417,5,
      7,32428229401890265489630856513,32428229365285007134315005505,11,32428229328679714797016631615,29,5,13],
     [23,5,123703895903221212825153,123704463077498308020289,123703877469908773126467,128464299089254235015999,7,128463713481664700123201,
      5,128463146028111650409279,11,5,128463147007776510723395,19,128463714182053607031363,7,
      128463146728500558333251,11,5,17,7,5,31,33675991817329430009180343105,
      33676145330845451369778808643,13,19,33675840811706052239230517829,5,7,33675991780724206786763050049,5,
      11,133229922477667633889605,7,34923452184337798219460265285,29,34923459230994000351642813765,5,11],
     [133222406140974371736131,5,17,7,133222407120639232068419,133222406981001255356229,23,133222396713761675167813,
      5,133222406001336394989895,133222974155278351614023,5,133222406701725301883719,17,11,29,
      133223559623229908748613,7,5,133223567649664791497285,13,5,7,31,
      19,36171068536151545179896039239,36171068499546358885410455623,36171063483761281659424492357,5,36171070714020337750974171973,36171214672987586059318642247,5,
      36171065918443339922844732739,36171222013062238460545370183,36171063630758809694847913029,36171214929800780292060924741,7,13,5,36171214856590265247809456199],
     [36171370621185488679211141447,5,137981675541411813934409,11,31,7,13,17,
      5,19,7,5,23,544544310504229703,29,544544310504230469,
      37,142740917919143321157963,5,7,142740917079116437537611,5,19,13,
      7,11,142741503247456902597193,23,5,37418979632924510593544654151,17,5,
      13,7,37418826339616496647213697865,37418675077179888841809481287,37418677585072321927453903689,37418979853132518076396375623,5,37418828554090582122458794059],
     [11,5,147508571619016640053325,147508571619042342748749,562700554669672779,31,562700554670719821,7,
      5,13,562700554670722377,5,7,147500763639595577412171,147500177191979158881869,147500753372355997254733,
      147501339540696464395593,147500177892368065776459,5,147501349247185113335629,19,5,11,147500177752730089048141,
      17,37,7,147500754773133812074573,5,11,147500754633495835330893,5,
      29,23,580856790180185167,7,152268122036415613650255,152268122107909573217611,5,152268122072733791062605],
     [7,5,152268122143153940644943,152268122037016843013707,11,19,39913898189651169408581683533,39914051739772412797795748429,
      5,7,37,5,152259446031665669885771,152260023612820322092877,7,152260609499685810356817,
      152259446592416601116491,152259456159267273343313,5,152260042046132761674833,152259437865592810406737,5,152259456019629297650255,7,
      23,599013034345661777,11,31,5,17,13,5,
      599013034346711887,11,599013034345678417,599013034345646161,599013034345679695,7,5,23],
     [41,5,7,19,157018698397360804875599,41161511887151346035500024403,41161509415864136670555197261,13,
      5,41161514468254363348864353619,29,5,17,41161511850546158031749547347,41161514138230688852315491919,11,
      7,157018697278066624841555,5,37,617169278514269775,5,617169278512155729,17,
      617169278513285967,7,617169278513220689,41,5,29,7,5,
      617169278512169301,13,617169278512153685,617169278513203795,617169278512173135,11,5,7],
     [161777985391083802101077,5,13,161777958510223527284305,7,23,17,161778543978175084416593,
      5,31,161778534271686434375765,5,11,7,19,635325514022719057,
      43,17,5,11,166546771144160797803351,5,166546771215147950164565,166546771179482408567895,
      166546771145388958188375,635325522678662487,635325522679728725,7,5,635325522678681171,31,5,
      7,635325522678662999,11,166537794663825110257235,23,166537227210272061556567,5,19],
     [17,5,41,166537217643421390392915,166537218623086247561559,13,7,29,
      5,653481758188146771,653481758189175641,5,19,37,13,7,
      11,653481758188129111,5,653481758188160089,7,5,653481758189192793,11,
      653481758188176217,653481758188144473,653481758189177943,653481758188128345,5,7,653481758190257753,5,
      171306321669449150663767,43,7,44904348476915006337108199513,171297639544250481787227,19,5,171297072930724316727897],
     [13,5,23,7,171296478875586945631579,11,29,671638002355686233,
      5,671638002354654041,19,5,31,671638002356751193,671638002354637913,671638002355719001,
      671638002355703639,7,5,671638002357816919,11,5,7,671638002355687511,
      671638002356750427,29,13,11,5,671638002354651485,671638002355685979,5,
      671638002354653787,671638002354639191,671638002354667613,19,7,176056899657104546104669,5,17],
     [176056323476727708814171,5,11,13,41,7,689794237864134237,37,
      5,11,7,5,13,31,689794246522194269,689794246522212441,
      47,689794246521143647,5,7,689794246521144159,5,17,23,
      7,689794246521144671,689794246522224735,689794246522194781,5,13,689794246522193503,5,
      37,7,31,689794246522227549,180815007828127523047007,180816160889270105573215,5,43],
     [180815007688489546354267,5,707950482031661147,29,707950482030610783,707950482030628189,11,7,
      5,707950482032725341,707950482030608993,5,7,11,23,13,
      17,707950482030611295,5,707950482030644829,707950482030626145,5,707950482031660893,707950482032741981,
      13,2700616801076,7,17,5,23,707950490687653985,5,
      707950490689768543,707950490687655263,707950490688718945,7,707950490687704925,707950490688720223,5,185574835394543290994781],
     [7,5,29,726106726198169949,19,726106726197137757,41,726106726198166627,
      5,7,11,5,726106726197120863,726106726198183267,7,726106726198199395,
      31,11,5,726106726200299869,23,5,726106726197154397,7,
      726106726199250783,726106726197137503,37,13,5,19,47,5,
      11,41,726106726197120609,23,13,7,5,11],
     [726106726197134181,5,7,2839137918006,17,43,2839137918006,2839137918006,
      5,2839137918006,2839137918006,5,744262970363645027,13,11,17,
      7,31,5,744262970364692581,29,5,13,744262970363660389,
      744262970363644261,7,23,19,5,744262970363645539,7,5,
      744262970363642471,744262970365742691,43,37,11,744262970363644773,5,7],
     [19,5,744262970363628645,11,7,744262970365775459,744262970364693605,762419205874143331,
      5,17,762419205874144097,5,762419205873111905,7,762419205875223653,762419205874176099,
      762419205875209057,762419205873095011,5,762419205873094245,37,5,2908398492984,2908398492984,
      2908398492984,11,2908398492984,7,5,2908398492984,2908398492984,5,
      7,2908398492984,13,41,762419214532252259,762419214532248937,5,31],
     [11,5,762419214530168425,17,47,762419214531203939,7,11,
      5,762419214530171747,762419214531185001,5,762419214530152809,780575450039619941,780575450040651367,7,
      53,29,5,780575450040648299,7,5,11,19,
      780575450040664939,780575450039600491,17,780575450040681067,5,7,780575450039602281,5,
      780575450039617131,780575450039601003,7,47,19,13,5,780575450040651113],
     [43,5,2977659067962,7,11,2977659067962,13,2977659067962,
      5,2977659067962,41,5,2977659067962,23,37,2977659067962,
      29,7,5,2977659067962,17,5,7,13,
      798731694206125421,798731694206143339,11,798731694206111849,5,798731694208240491,798731694207158125,5,
      13,11,19,29,7,41,5,798731694207160681],
     [798731694208242535,5,31,798731694207159915,23,7,798731694206110317,798731694207193449,
      5,13,7,5,798731694206111595,798731694206124655,17,11,
      798731694206126957,43,5,7,798731694208224109,5,798731694207157871,37,
      7,17,3046919642940,3046919642940,5,3116180184892,11,5,
      19,7,29,13,3116180184892,11,5,3116180184892],
     [3116180184892,5,53,31,13,3116180184892,43,7,
      5,47,23,5,7,29,816887938372649073,816887938373666161,
      816887938374735209,19,5,11,816887938372635759,5,816887938373685357,816887938373666673,
      31,23,7,816887938372618353,5,816887938373684591,13,5,
      816887938372637037,816887938372637803,11,7,816887938372634993,53,5,41],
     [7,5,17,835044173883148913,835044173882086763,835044173882135659,835044173883130483,13,
      5,7,3185440759870,5,29,17,7,19,
      11,37,5,3185440759870,3185440759870,5,3185440759870,7,
      3185440759870,31,3185440759870,3185440759870,5,3185440759870,3185440759870,5,
      47,13,3185440759870,3185440759870,17,7,5,3185440759870],
     [3185440759870,5,7,835044182539125365,835044182539127667,11,31,17,
      5,853200418048594799,853200418048622709,5,43,19,41,853200418049658993,
      7,853200418050704757,5,13,11,5,23,47,
      853200418049658227,7,19,11,5,853200418050708591,7,5,
      853200418048609907,853200418048640885,853200418048594545,853200418048592501,3254701334848,23,5,7],
     [59,5,11,3254701334848,7,13,3254701334848,31,
      5,11,3254701334848,5,3254701334848,7,13,3254701334848,
      3254701334848,3254701334848,5,3254701334848,3254701334848,5,3323961876800,53,
      11,3323961876800,3323961876800,7,5,43,3323961876800,5,
      7,3323961876800,3323961876800,17,37,871356662215117431,5,59],
     [13,5,871356662215099001,23,871356662215103347,871356662216166263,7,871356662215104113,
      5,19,871356662216150135,5,871356662215117943,11,871356662215132281,7,
      41,13,5,871356662216151413,7,5,19,871356662216152945,
      871356662217217139,3323961909826,13,29,5,7,3323961909826,5,
      3323961909826,3323961909826,7,11,3393222451778,47,5,3393222451778],
     [61,5,3393222451778,7,3393222451778,37,3393222451778,19,
      5,23,11,5,13,3393222451778,53,3393222451778,
      3393222451778,7,5,3393222451778,19,5,7,17,
      3393222451778,3393222451778,29,3393222451778,5,13,37,5,
      11,889512906382709111,889512906381643385,43,7,889512906381625979,5,11],
     [23,5,889512906381607037,889512906381612661,889512906381661557,7,17,889512906381608061,
      5,53,7,5,907669141891091579,907669141891089789,11,13,
      3462483026756,17,5,7,47,5,3462483026756,3462483026756,
      7,3462483026756,3462483026756,3462483026756,5,3462483026756,3462483026756,5,
      31,7,3462483026756,3462483026756,11,59,5,37],
     [17,5,3462483026756,11,29,41,23,7,
      5,3462483026756,13,5,7,3462483026756,3462483026756,3462483026756,
      19,3462483026756,5,3462483026756,3462483026756,5,3462483026756,29,
      37,11,7,13,5,925825386059716471,925825386058633851,5,
      925825386057601659,31,17,7,13,925825386059730301,5,925825386059714173],
     [7,5,61,925825386058681981,925825386057583487,17,925825386057580673,11,
      5,7,3531743601734,5,23,13,7,3531743601734,
      3531743601734,3531743601734,5,3531743601734,41,5,11,7,
      3531743601734,3531743601734,3531743601734,23,5,11,43,5,
      3531743601734,37,47,53,59,7,5,13],
     [3531743601734,5,7,3601004143686,11,3601004143686,3601004143686,41,
      5,3601004143686,3601004143686,5,19,3601004143686,3601004143686,31,
      7,3601004143686,5,3601004143686,3601004143686,5,17,3601004143686,
      3601004143686,7,11,3601004143686,5,943981630225155971,7,5,
      943981630224110973,11,13,59,31,19,5,7],
     [29,5,943981630225141633,61,7,3601004176712,3601004176712,43,
      5,3601004176712,19,5,3601004176712,7,3601004176712,11,
      17,3601004176712,5,29,13,5,41,3670264718664,
      23,3670264718664,53,7,5,3670264718664,11,5,
      7,3670264718664,3670264718664,19,43,11,5,23],
     [3670264718664,5,3670264718664,3670264718664,61,3670264718664,7,3670264718664,
      5,41,17,5,11,3670264718664,3670264718664,7,
      67,3670264718664,5,11,7,5,3670264718664,13,
      3670264718664,3670264718664,3670264718664,3670264718664,5,7,23,5,
      13,19,7,962137874393776775,962137874390619521,29,5,47],
     [980294109900083843,5,3739525293642,7,17,23,19,3739525293642,
      5,13,3739525293642,5,3739525293642,43,3739525293642,17,
      11,7,5,31,3739525293642,5,7,11,
      41,3739525293642,3739525293642,3739525293642,5,3739525293642,3739525293642,5,
      3739525293642,59,3739525293642,13,7,3739525293642,5,3739525293642],
     [31,5,43,3739525293642,13,7,37,3739525293642,
      5,17,7,5,53,3739525293642,3739525293642,29,
      3739525293642,3808785835594,5,7,11,5,47,3808785835594,
      7,67,3808785835594,11,5,19,13,5,
      17,7,3808785835594,3808785835594,3808785835594,998450354067640711,5,998450354067623305]]
  have cert : ∀ i : Fin 40, ∀ j : Fin 40,
      test (120*i.val+6*(j.val/2)+4*(j.val%2)+1) ((rows.getD i.val []).getD j.val 0) := by
    apply mark_ranges
    all_goals decide +kernel
  have one : p%6=1 ∨ p%6=5 := by
    have a := hp.eq_two_or_odd
    have h : ¬ 3 ∣ p := by
      intro hd
      have := (Nat.dvd_prime hp).mp hd
      omega
    omega
  let i : Fin 40 := ⟨p/120,by omega⟩
  let j : Fin 40 := ⟨2*(p/6%20)+p%6/4,by omega⟩
  let z := (rows.getD i.val []).getD j.val 0
  have ok : test p z := by
    have hh := cert i j
    rw [show 120*i.val+6*(j.val/2)+4*(j.val%2)+1=p by dsimp [i,j]; omega] at hh
    exact hh
  unfold test at ok
  split at ok
  · exact (other (ok.resolve_left (by omega))).elim
  split at ok
  · obtain ⟨a,c,d⟩ := ok
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero d)
    omega
  have supply (j : ℕ) (q : entry p b j) : ∃ w, good p b w ∧ key b w=mark b j := by
    dsimp only [entry] at q
    dsimp only [mark]
    split at q
    next h =>
      rw [if_pos h]
      exact make_one _ q
    next h =>
      rw [if_neg h]
      exact ⟨_,q,rfl⟩
  obtain ⟨j,k⟩ : ∃ j, pass p b j := by
    cases b
    · exact ⟨_,ok.2⟩
    · exact ⟨_,ok.1⟩
  obtain ⟨l,r,g,d,e⟩ := k
  obtain ⟨u,hu,ku⟩ := supply _ l
  obtain ⟨v,hv,kv⟩ := supply _ r
  obtain ⟨w,hw,kw⟩ := supply _ g
  exact ⟨u,v,w,hu,hv,hw,by rw [ku,kv]; exact d,by rw [kv,kw]; exact e⟩

/-! ## Directions attached to rotations -/

/- The vector (3s,X,Y) is a pure quaternion of norm
3(3s²+X²+Y²). Conjugation multiplies this form by a square. -/
set_option maxHeartbeats 800000 in
private theorem spin_norm (A B C D s X Y : ℤ) :
    let S := (A^2+B^2-3*C^2-3*D^2)*s + 2*(B*C-A*D)*X + 2*(B*D+A*C)*Y
    let U := 6*(B*C+A*D)*s + (A^2-B^2+3*C^2-3*D^2)*X + 2*(3*C*D-A*B)*Y
    let V := 6*(B*D-A*C)*s + 2*(3*C*D+A*B)*X + (A^2-B^2-3*C^2+3*D^2)*Y
    3*S^2 + U^2 + V^2 = (A^2+B^2+3*C^2+3*D^2)^2 * (3*s^2 + X^2 + Y^2) := by
  dsimp only
  ring

private theorem spin_first {K : Type} [Field K] (u v A B C D s X Y : K)
    (huv : u^2 + v^2 = -3) (hA : A = u*C - v*D) (hB : B = v*C + u*D) :
    (A^2+B^2-3*C^2-3*D^2)*s + 2*(B*C-A*D)*X + 2*(B*D+A*C)*Y =
      2*(C^2+D^2)*(v*X+u*Y-3*s) := by
  have h : A^2 + B^2 = -3*(C^2+D^2) := by rw [hA,hB,← huv]; ring
  rw [h, hA, hB]
  ring

/-- Average over the four signs of a pair of coordinates. At least one
choice realizes at least the average difference of the two squares. -/
private theorem peak (a b c d e f s X Y : ℤ) :
    ∃ x y : ℤ, (x = X ∨ x = -X) ∧ (y = Y ∨ y = -Y) ∧
      (a^2-d^2)*s^2 + (b^2-e^2)*X^2 + (c^2-f^2)*Y^2 ≤
        (a*s+b*x+c*y)^2 - (d*s+e*x+f*y)^2 := by
  apply Classical.byContradiction
  intro h
  have lt (x y : ℤ) (hx : x = X ∨ x = -X) (hy : y = Y ∨ y = -Y) :
      (a*s+b*x+c*y)^2 - (d*s+e*x+f*y)^2 <
        (a^2-d^2)*s^2 + (b^2-e^2)*X^2 + (c^2-f^2)*Y^2 :=
    lt_of_not_ge (fun he => h ⟨x,y,hx,hy,he⟩)
  linarith only [lt X Y (.inl rfl) (.inl rfl), lt X (-Y) (.inl rfl) (.inr rfl),
    lt (-X) Y (.inr rfl) (.inl rfl), lt (-X) (-Y) (.inr rfl) (.inr rfl)]

/-- Compare the two possible orders as well. The s² term now cancels,
leaving a coefficient times X²-Y². Choose the sign of the coefficient
to match the sign of this last difference. -/
private theorem compare_orders (a b c d e f s X Y : ℤ) (hX : X % 3 = 0)
    (h : 0 ≤ ((b^2-e^2)-(c^2-f^2)) * (X^2-Y^2)) :
    ∃ x y : ℤ, ((x^2=X^2 ∧ y^2=Y^2) ∨ (x^2=Y^2 ∧ y^2=X^2)) ∧
      ((x % 3 = 0 ∧ (d*s+e*x+f*y)^2 ≤ (a*s+b*x+c*y)^2) ∨
       (y % 3 = 0 ∧ (a*s+b*x+c*y)^2 ≤ (d*s+e*x+f*y)^2)) := by
  obtain ⟨x,y,hx,hy,hxy⟩ := peak a b c d e f s X Y
  obtain ⟨z,w,hz,hw,hzw⟩ := peak d e f a b c s Y X
  by_cases q : (d*s+e*x+f*y)^2 ≤ (a*s+b*x+c*y)^2
  · refine ⟨x,y,?_,Or.inl ⟨?_,q⟩⟩
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
    · omega
  · have q' : (a*s+b*z+c*w)^2 ≤ (d*s+e*z+f*w)^2 := by linarith only [h,hxy,hzw,q]
    refine ⟨z,w,?_,Or.inr ⟨?_,q'⟩⟩
    · rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> simp
    · omega

private theorem row_mod (a b c s x y : ℤ) (ha : a % 3 = 0) (hc : c % 3 = 0) (hx : x % 3 = 0) :
    (a*s+b*x+c*y) % 3 = 0 := by
  have h₁ : (a*s) % 3 = 0 := by rw [Int.mul_emod, ha, zero_mul, Int.zero_emod]
  have h₂ : (b*x) % 3 = 0 := by rw [Int.mul_emod, hx, mul_zero, Int.zero_emod]
  have h₃ : (c*y) % 3 = 0 := by rw [Int.mul_emod, hc, zero_mul, Int.zero_emod]
  omega

private theorem square_three (a : ℤ) :
    (a%3 = 0 ∧ a^2%3 = 0) ∨ (a%3 ≠ 0 ∧ a^2%3 = 1) := by
  rw [pow_two,Int.mul_emod]
  rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with h | h | h <;> rw [h] <;> decide

private theorem arrange_one (s X Y a b c d e f : ℤ) (hX : X%3=0)
    (ha : a%3=0) (hc : c%3=0) (hd : d%3=0) (he : e%3=0)
    (h : 0 ≤ ((b^2-e^2)-(c^2-f^2)) * (X^2-Y^2)) :
    ∃ x y : ℤ, ((x^2=X^2 ∧ y^2=Y^2) ∨ (x^2=Y^2 ∧ y^2=X^2)) ∧
      (((a*s+b*x+c*y)%3=0 ∧ (d*s+e*x+f*y)^2 ≤ (a*s+b*x+c*y)^2) ∨
       ((d*s+e*x+f*y)%3=0 ∧ (a*s+b*x+c*y)^2 ≤ (d*s+e*x+f*y)^2)) := by
  obtain ⟨x,y,sz,hxy⟩ := compare_orders a b c d e f s X Y hX h
  refine ⟨x,y,sz,?_⟩
  rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact .inl ⟨row_mod a b c s x y ha hc h1,h2⟩
  · refine .inr ⟨?_,h2⟩
    rw [show d*s+e*x+f*y = d*s+f*y+e*x by ring]
    exact row_mod d f e s y x hd he h1

private theorem mod_rows (p : ℕ) (A B C D : ℤ)
    (_r : p%3≠0) (hn : A^2+B^2+3*C^2+3*D^2=(p:ℤ)) :
    (p%3=1 → (2*(3*C*D-A*B))%3=0 ∧ (2*(3*C*D+A*B))%3=0) ∧
    (p%3≠1 → (A^2-B^2+3*C^2-3*D^2)%3=0 ∧ (A^2-B^2-3*C^2+3*D^2)%3=0) := by
  have ha := square_three A
  have hb := square_three B
  constructor
  · intro e
    have h : A%3=0 ∨ B%3=0 := by omega
    have m : (A*B)%3 = 0 := by
      rw [Int.mul_emod]
      rcases h with h | h <;> rw [h] <;> simp
    rw [mul_assoc 3 C D]
    omega
  · intro e
    omega

/- The signed comparison reduces to the sign of a single quartic.
When p is 2 modulo 3 interchange the rows. -/
set_option maxHeartbeats 750000 in
private theorem spin_rows (p : ℕ) (s X Y A B C D : ℤ) (r : p%3≠0) (hX : X%3=0)
    (hn : A^2+B^2+3*C^2+3*D^2=(p:ℤ)) :
    let K := A^4+B^4-6*A^2*B^2 + 9*(C^4+D^4-6*C^2*D^2)
    let U := fun x y : ℤ => 6*(B*C+A*D)*s + (A^2-B^2+3*C^2-3*D^2)*x + 2*(3*C*D-A*B)*y
    let V := fun x y : ℤ => 6*(B*D-A*C)*s + 2*(3*C*D+A*B)*x + (A^2-B^2-3*C^2+3*D^2)*y
    (if p%3=1 then 0 ≤ K*(X^2-Y^2) else K*(X^2-Y^2) ≤ 0) →
    ∃ x y : ℤ, ((x^2=X^2 ∧ y^2=Y^2) ∨ (x^2=Y^2 ∧ y^2=X^2)) ∧
      ((U x y%3=0 ∧ (V x y)^2 ≤ (U x y)^2) ∨
       (V x y%3=0 ∧ (U x y)^2 ≤ (V x y)^2)) := by
  intro K U V h
  obtain ⟨a,d⟩ := mod_rows p A B C D r hn
  by_cases t : p%3=1
  · rw [if_pos t] at h
    obtain ⟨g,l⟩ := a t
    refine arrange_one s X Y (6*(B*C+A*D)) (A^2-B^2+3*C^2-3*D^2) (2*(3*C*D-A*B))
      (6*(B*D-A*C)) (2*(3*C*D+A*B)) (A^2-B^2-3*C^2+3*D^2) hX (by omega) g (by omega) l ?_
    exact le_trans (mul_nonneg (by decide : (0:ℤ) ≤ 2) h) (le_of_eq (by unfold K; ring))
  · rw [if_neg t] at h
    obtain ⟨g,l⟩ := d t
    obtain ⟨x,y,z,e⟩ := arrange_one s X Y (6*(B*D-A*C)) (2*(3*C*D+A*B)) (A^2-B^2-3*C^2+3*D^2)
      (6*(B*C+A*D)) (A^2-B^2+3*C^2-3*D^2) (2*(3*C*D-A*B)) hX (by omega) l (by omega) g
      (le_trans (mul_nonneg_of_nonpos_of_nonpos (by decide : (-2:ℤ) ≤ 0) h)
        (le_of_eq (by unfold K; ring)))
    exact ⟨x,y,z,e.symm⟩

/- Multiplying one quaternion by the conjugate of another in the
same direction gives a multiple of p. After dividing by p the norm
is one, so the last two coordinates can only be permuted and negated. -/
private theorem unit_action (x y z w e f g h c d : ℤ)
    (hu : x^2+y^2+3*z^2+3*w^2=1)
    (hc : x*g-y*h+z*e+w*f=c) (hd : x*h+y*g-z*f+w*e=d) :
    (c^2=g^2 ∧ d^2=h^2) ∨ (c^2=h^2 ∧ d^2=g^2) := by
  have zw : z=0 ∧ w=0 := by
    constructor <;> nlinarith only [hu,sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg w]
  obtain ⟨rfl,rfl⟩ := zw
  have split : (x=1 ∧ y=0) ∨ (x= -1 ∧ y=0) ∨ (x=0 ∧ y=1) ∨ (x=0 ∧ y= -1) := by
    have hi : -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
      refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [hu,sq_nonneg x,sq_nonneg y]
    have lo : x≠0 ∨ y≠0 := by
      by_cases h : x=0
      · right; intro h'; rw [h,h'] at hu; norm_num at hu
      exact Or.inl h
    have one : x=0 ∨ y=0 := by
      by_cases hx : x=0
      · exact Or.inl hx
      right
      rcases (show x=1 ∨ x= -1 by omega) with rfl|rfl <;> nlinarith only [hu]
    omega
  rcases split with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rw [← hc,← hd] <;> simp

set_option maxHeartbeats 1000000 in
private theorem quat_cancel (p a b c d e f g h : ℤ) (hp : 0 < p)
    (ha : a^2+b^2+3*c^2+3*d^2=p) (he : e^2+f^2+3*g^2+3*h^2=p)
    (h₁ : p ∣ a*e+b*f+3*c*g+3*d*h) (h₂ : p ∣ b*e-a*f-3*c*h+3*d*g)
    (h₃ : p ∣ -a*g+b*h+c*e-d*f) (h₄ : p ∣ -a*h-b*g+c*f+d*e) :
    (c^2=g^2 ∧ d^2=h^2) ∨ (c^2=h^2 ∧ d^2=g^2) := by
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  obtain ⟨z,hz⟩ := h₃
  obtain ⟨w,hw⟩ := h₄
  apply unit_action x y z w e f g h
  · apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
    calc
      _ = (p*x)^2+(p*y)^2+3*(p*z)^2+3*(p*w)^2 := by ring
      _ = (a^2+b^2+3*c^2+3*d^2)*(e^2+f^2+3*g^2+3*h^2) := by
        rw [← hx,← hy,← hz,← hw]
        ring
      _ = _ := by rw [ha,he,pow_two p,mul_one]
  · apply mul_left_cancel₀ hp.ne'
    calc
      _ = (p*x)*g-(p*y)*h+(p*z)*e+(p*w)*f := by ring
      _ = (e^2+f^2+3*g^2+3*h^2)*c := by rw [← hx,← hy,← hz,← hw]; ring
      _ = _ := by rw [he]
  · apply mul_left_cancel₀ hp.ne'
    calc
      _ = (p*x)*h+(p*y)*g-(p*z)*f+(p*w)*e := by ring
      _ = (e^2+f^2+3*g^2+3*h^2)*d := by rw [← hx,← hy,← hz,← hw]; ring
      _ = _ := by rw [he]

private theorem same_direction (p : ℕ) (hp : 0 < p)
    (a b c d e f g h : ℤ) (u v : ZMod p) (circle : u^2+v^2= -3)
    (ha : a^2+b^2+3*c^2+3*d^2=(p:ℤ)) (he : e^2+f^2+3*g^2+3*h^2=(p:ℤ))
    (a₁ : (a:ZMod p)=u*c-v*d) (a₂ : (b:ZMod p)=v*c+u*d)
    (e₁ : (e:ZMod p)=u*g-v*h) (e₂ : (f:ZMod p)=v*g+u*h) :
    (c^2=g^2 ∧ d^2=h^2) ∨ (c^2=h^2 ∧ d^2=g^2) := by
  apply quat_cancel p a b c d e f g h (by omega) ha he <;>
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] <;> push_cast <;> rw [a₁,a₂,e₁,e₂]
  · calc
      _ = (u^2+v^2+3)*((c:ZMod p)*g+d*h) := by ring
      _ = 0 := by rw [circle]; ring
  · calc
      _ = (u^2+v^2+3)*((d:ZMod p)*g-c*h) := by ring
      _ = 0 := by rw [circle]; ring
  · ring
  · ring

/- The dot product with the given normal is fixed on a line.
Two different circle points on the line have opposite projections
on the perpendicular. -/
private theorem chord {F : Type} [Field F] (x y r d u v a b : F)
    (hn : u^2+v^2=d) (hl : v*x+u*y=r) (hm : a^2+b^2=d) (hk : b*x+a*y=r)
    (ne : (u,v) ≠ (a,b)) : (u*x-v*y)+(a*x-b*y)=0 := by
  by_contra h
  let L := (u*x-v*y)+(a*x-b*y)
  have e : (u-a)*L=0 := by
    calc
      _ = x*((u^2+v^2)-(a^2+b^2))-(v+b)*((v*x+u*y)-(b*x+a*y)) := by unfold L; ring
      _ = 0 := by rw [hn,hm,hl,hk]; ring
  have f : (v-b)*L=0 := by
    calc
      _ = (u+a)*((v*x+u*y)-(b*x+a*y))-y*((u^2+v^2)-(a^2+b^2)) := by unfold L; ring
      _ = 0 := by rw [hn,hm,hl,hk]; ring
  exact ne (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right h))
    (sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right h)))

private theorem foot {F : Type} [Field F] (x y r d u v : F)
    (hn : u^2+v^2=d) (hl : v*x+u*y=r) (h : u*x-v*y=0) :
    r*u=d*y ∧ r*v=d*x := by
  rw [← hn,← hl]
  constructor
  · calc
      _ = (u^2+v^2)*y+v*(u*x-v*y) := by ring
      _ = _ := by rw [h]; ring
  · calc
      _ = (u^2+v^2)*x-u*(u*x-v*y) := by ring
      _ = _ := by rw [h]; ring

set_option maxHeartbeats 600000 in
private theorem at_most_two {F : Type} [Field F] (x y r d u v a b i j : F)
    (two : (2:F) ≠ 0) (nd : d ≠ 0) (nz : r ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0)
    (hn : u^2+v^2=d) (hl : v*x+u*y=r) (hm : a^2+b^2=d) (hk : b*x+a*y=r)
    (ho : i^2+j^2=d) (hp : j*x+i*y=r) :
    (u,v)=(a,b) ∨ (u,v)=(i,j) ∨ (a,b)=(i,j) := by
  by_cases q : (u,v)=(a,b)
  · exact .inl q
  by_cases w : (u,v)=(i,j)
  · exact .inr (.inl w)
  by_cases e : (a,b)=(i,j)
  · exact .inr (.inr e)
  have g := chord x y r d u v a b hn hl hm hk q
  have k := chord x y r d u v i j hn hl ho hp w
  have l := chord x y r d a b i j hm hk ho hp e
  have eq : u*x-v*y=0 := by
    apply mul_left_cancel₀ two
    calc
      _ = ((u*x-v*y)+(a*x-b*y))+((u*x-v*y)+(i*x-j*y))-((a*x-b*y)+(i*x-j*y)) := by ring
      _ = _ := by rw [g,k,l]; ring
  rw [eq,zero_add] at g
  obtain ⟨r₁,r₂⟩ := foot x y r d u v hn hl eq
  obtain ⟨s₁,s₂⟩ := foot x y r d a b hm hk g
  have ne : r ≠ 0 := by
    intro h
    rw [h,zero_mul] at r₁ r₂
    exact nz.elim (fun nr => nr h) (fun bad => bad.elim
      (fun nx => nx ((mul_eq_zero.mp r₂.symm).resolve_left nd))
      (fun ny => ny ((mul_eq_zero.mp r₁.symm).resolve_left nd)))
  exact .inl (Prod.ext (mul_left_cancel₀ ne (r₁.trans s₁.symm))
    (mul_left_cancel₀ ne (r₂.trans s₂.symm)))

private theorem tangent {F : Type} [Field F] (s x y u v : F)
    (hn : u^2+v^2= -3) (hl : v*x+u*y=3*s) (hs : 3*s^2+x^2+y^2=0) :
    3*s*u= -3*y ∧ 3*s*v= -3*x := by
  apply foot x y (3*s) (-3) u v hn hl
  have eq : (u*x-v*y)^2=0 := by
    calc
      _ = (u^2+v^2)*(x^2+y^2)-(v*x+u*y)^2 := by ring
      _ = (-3)*(3*s^2+x^2+y^2) := by rw [hn,hl]; ring
      _ = 0 := by rw [hs,mul_zero]
  exact sq_eq_zero_iff.mp eq

/- A direction has a well-defined mark. Reflecting it or swapping
its coordinates preserves the mark. -/
private theorem tag_rules (p : ℕ) (b : Bool) (hp : 0 < p) :
    let mark := fun (c d : ℤ) => if b then max c.natAbs d.natAbs else c.natAbs+d.natAbs
    let T := fun (u v : ZMod p) (k : ℕ) =>
      u^2+v^2= -3 ∧ ∃ A B C D : ℤ, A^2+B^2+3*C^2+3*D^2=(p:ℤ) ∧ mark C D=k ∧
        (A:ZMod p)=u*C-v*D ∧ (B:ZMod p)=v*C+u*D
    (∀ u v i j, T u v i → T u v j → i=j) ∧
    (∀ u v k, T u v k → T v u k) ∧ (∀ u v k, T u v k → T u (-v) k) := by
  intro mark T
  refine ⟨?_,?_,?_⟩
  · rintro u v i j ⟨hn,a₁,a₂,c,d,h₁,rfl,ha,hb⟩ ⟨_,a₃,a₄,g,h,h₂,rfl,he,hf⟩
    have rel := same_direction p hp a₁ a₂ c d a₃ a₄ g h u v hn h₁ h₂ ha hb he hf
    have ab (x y : ℤ) (h : x^2=y^2) : x.natAbs=y.natAbs := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h <;> omega
    rcases rel with ⟨r,t⟩|⟨r,t⟩
    · unfold mark
      rw [ab _ _ r,ab _ _ t]
    · unfold mark
      rw [ab _ _ r,ab _ _ t,max_comm,add_comm]
  · rintro u v k ⟨hn,A,B,C,D,he,hk,ha,hb⟩
    refine ⟨by rw [add_comm,hn], B,A,C,-D,?_,?_,?_,?_⟩
    · linarith only [he]
    · simpa [mark] using hk
    · rw [hb,Int.cast_neg]; ring
    · rw [ha,Int.cast_neg]; ring
  · rintro u v k ⟨hn,A,B,C,D,he,hk,ha,hb⟩
    refine ⟨by rw [neg_sq,hn], A,-B,C,-D,?_,?_,?_,?_⟩
    · rw [neg_sq,neg_sq,he]
    · simpa [mark] using hk
    · rw [ha,Int.cast_neg]; ring
    · rw [Int.cast_neg,hb,Int.cast_neg]; ring

private theorem line_symm (p : ℕ) (b : Bool) (hp : 0 < p) :
    let mark := fun (c d : ℤ) => if b then max c.natAbs d.natAbs else c.natAbs+d.natAbs
    let T := fun (u v : ZMod p) (k : ℕ) =>
      u^2+v^2= -3 ∧ ∃ A B C D : ℤ, A^2+B^2+3*C^2+3*D^2=(p:ℤ) ∧ mark C D=k ∧
        (A:ZMod p)=u*C-v*D ∧ (B:ZMod p)=v*C+u*D
    let E := fun (s x y : ℤ) (k : ℕ) =>
      ∃ u v : ZMod p, T u v k ∧ v*x+u*y=3*s
    (∀ s x y k, E s x y k → E s y x k) ∧
    (∀ s x y k, E s x y k → E s (-x) y k) ∧
    (∀ s x y k, E s x y k → E (-s) x y k) := by
  intro mark T E
  obtain ⟨_,sw,neg⟩ := tag_rules p b hp
  refine ⟨?_,?_,?_⟩
  · rintro s x y k ⟨u,v,t,h⟩
    exact ⟨v,u,sw u v k t,by rw [add_comm,h]⟩
  · rintro s x y k ⟨u,v,t,h⟩
    exact ⟨u,-v,neg u v k t,by rw [Int.cast_neg,neg_mul_neg,h]⟩
  · rintro s x y k ⟨u,v,t,h⟩
    have flip := neg (-u) v k (sw v (-u) k (neg v u k (sw u v k t)))
    refine ⟨-u,-v,flip,?_⟩
    rw [Int.cast_neg,mul_neg,← h]; ring

private theorem align_line (p : ℕ) (b : Bool) (hp : 0 < p) :
    let mark := fun (c d : ℤ) => if b then max c.natAbs d.natAbs else c.natAbs+d.natAbs
    let T := fun (u v : ZMod p) (k : ℕ) =>
      u^2+v^2= -3 ∧ ∃ A B C D : ℤ, A^2+B^2+3*C^2+3*D^2=(p:ℤ) ∧ mark C D=k ∧
        (A:ZMod p)=u*C-v*D ∧ (B:ZMod p)=v*C+u*D
    let E := fun (s x y : ℤ) (k : ℕ) =>
      ∃ u v : ZMod p, T u v k ∧ v*x+u*y=3*s
    ∀ (s x y t u v : ℤ) (k : ℕ), s^2=t^2 →
      ((x^2=u^2 ∧ y^2=v^2) ∨ (x^2=v^2 ∧ y^2=u^2)) →
      E s x y k → E t u v k := by
  intro mark T E s x y t u v k st xy src
  obtain ⟨sw,neg,flip⟩ := line_symm p b hp
  have ex : E t x y k := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp st with e|e
    · rw [← e]; exact src
    · rw [e] at src; simpa using flip (-t) x y k src
  have both (x y : ℤ) (e : E t x y k) (a : x^2=u^2) (d : y^2=v^2) : E t u v k := by
    have eu : E t u y k := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with h|h
      · rw [← h]; exact e
      · rw [h] at e; simpa using neg t (-u) y k e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp d with h|h
    · rw [← h]; exact eu
    · rw [h] at eu
      have z := sw t (- -v) u k (neg t (-v) u k (sw t u (-v) k eu))
      simpa using z
  rcases xy with ⟨h,g⟩|⟨h,g⟩
  · exact both x y ex h g
  · exact both y x (sw t x y k ex) g h

private theorem small_nonzero (p : ℕ) (lo : 13 ≤ p) :
    (2:ZMod p) ≠ 0 ∧ (3:ZMod p) ≠ 0 := by
  constructor
  · rw [← Nat.cast_two, ne_eq, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  · have h : ((3:ℕ):ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega
    exact_mod_cast h

/- A primitive input excludes at most two marks. A primitive
output of norm divisible by p determines its mark uniquely. -/
private theorem capacities (p : ℕ) (b : Bool) (hp : p.Prime) (lo : 13 ≤ p) :
    let mark := fun (c d : ℤ) => if b then max c.natAbs d.natAbs else c.natAbs+d.natAbs
    let T := fun (u v : ZMod p) (k : ℕ) =>
      u^2+v^2= -3 ∧ ∃ A B C D : ℤ, A^2+B^2+3*C^2+3*D^2=(p:ℤ) ∧ mark C D=k ∧
        (A:ZMod p)=u*C-v*D ∧ (B:ZMod p)=v*C+u*D
    let E := fun (s x y : ℤ) (k : ℕ) =>
      ∃ u v : ZMod p, T u v k ∧ v*x+u*y=3*s
    (∀ s x y i j k, (¬(p:ℤ)∣s ∨ ¬(p:ℤ)∣x ∨ ¬(p:ℤ)∣y) →
      E s x y i → E s x y j → E s x y k → i=j ∨ i=k ∨ j=k) ∧
    (∀ s x y i j, ¬(p:ℤ)∣s → (p:ℤ)∣3*s^2+x^2+y^2 →
      E s x y i → E s x y j → i=j) := by
  intro mark T E
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨uniq,_,_⟩ := tag_rules p b hp.pos
  obtain ⟨two,three⟩ := small_nonzero p lo
  have un {u v a c : ZMod p} {i j : ℕ} (h : T u v i) (g : T a c j)
      (e : (u,v)=(a,c)) : i=j := by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact uniq u v i j h g
  constructor
  · rintro s x y i j k nz ⟨u,v,t,h⟩ ⟨a,c,t',h'⟩ ⟨d,f,t'',h''⟩
    have ne : 3*(s:ZMod p)≠0 ∨ (x:ZMod p)≠0 ∨ (y:ZMod p)≠0 := by
      simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd] at nz
      exact nz.imp (mul_ne_zero three) id
    rcases at_most_two (x:ZMod p) y (3*s) (-3) u v a c d f two (neg_ne_zero.mpr three)
      ne t.1 h t'.1 h' t''.1 h'' with e|e|e
    · exact .inl (un t t' e)
    · exact .inr (.inl (un t t'' e))
    · exact .inr (.inr (un t' t'' e))
  · rintro s x y i j nz div ⟨u,v,t,h⟩ ⟨a,c,t',h'⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at div nz
    push_cast at div
    have n := mul_ne_zero three nz
    obtain ⟨r,l⟩ := tangent (s:ZMod p) x y u v t.1 h div
    obtain ⟨r',l'⟩ := tangent (s:ZMod p) x y a c t'.1 h' div
    exact un t t' (Prod.ext (mul_left_cancel₀ n (r.trans r'.symm))
      (mul_left_cancel₀ n (l.trans l'.symm)))

private theorem norm_quotient {F : Type} [Field F] (A B C D : F)
    (n : A^2+B^2+3*C^2+3*D^2=0) (h : C^2+D^2≠0) :
    ∃ u v, u^2+v^2= -3 ∧ A=u*C-v*D ∧ B=v*C+u*D := by
  let L := C^2+D^2
  let u := (A*C+B*D)/L
  let v := (B*C-A*D)/L
  have hu : u*L=A*C+B*D := div_mul_cancel₀ _ h
  have hv : v*L=B*C-A*D := div_mul_cancel₀ _ h
  have ha : A=u*C-v*D := by
    apply mul_right_cancel₀ h
    calc
      _ = (A*C+B*D)*C-(B*C-A*D)*D := by ring
      _ = _ := by rw [← hu,← hv]; unfold L; ring
  have hb : B=v*C+u*D := by
    apply mul_right_cancel₀ h
    calc
      _ = (B*C-A*D)*C+(A*C+B*D)*D := by ring
      _ = _ := by rw [← hu,← hv]; unfold L; ring
  refine ⟨u,v,?_,ha,hb⟩
  apply mul_right_cancel₀ h
  calc
    _ = A^2+B^2 := by rw [ha,hb]; ring
    _ = A^2+B^2+3*C^2+3*D^2+ -3*(C^2+D^2) := by ring
    _ = _ := by rw [n,zero_add]

/- If the first coordinate of the rotated vector vanishes modulo
p, the quotient of the quaternion's two complex coordinates lies
on the line corresponding to the original vector. -/
private theorem cast_spin (p : ℕ) (b : Bool) (hp : p.Prime) (lo : 13 ≤ p) :
    let mark := fun (c d : ℤ) => if b then max c.natAbs d.natAbs else c.natAbs+d.natAbs
    let T := fun (u v : ZMod p) (k : ℕ) =>
      u^2+v^2= -3 ∧ ∃ A B C D : ℤ, A^2+B^2+3*C^2+3*D^2=(p:ℤ) ∧ mark C D=k ∧
        (A:ZMod p)=u*C-v*D ∧ (B:ZMod p)=v*C+u*D
    let E := fun (s x y : ℤ) (k : ℕ) =>
      ∃ u v : ZMod p, T u v k ∧ v*x+u*y=3*s
    ∀ A B C D s X Y : ℤ, A^2+B^2+3*C^2+3*D^2=(p:ℤ) → 0 < C^2+D^2 →
      (p:ℤ) ∣ (A^2+B^2-3*C^2-3*D^2)*s + 2*(B*C-A*D)*X + 2*(B*D+A*C)*Y →
      E s X Y (mark C D) := by
  intro mark T E A B C D s X Y hn hl div
  have : Fact p.Prime := ⟨hp⟩
  have zn : (p:ℤ) ∣ A^2+B^2+3*C^2+3*D^2 := by rw [hn]
  have zl : ¬(p:ℤ) ∣ C^2+D^2 := by
    intro h
    linarith only [hn,sq_nonneg A,sq_nonneg B,hl,Int.le_of_dvd hl h]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at zn zl div
  push_cast at zn zl div
  obtain ⟨u,v,h,ha,hb⟩ := norm_quotient (A:ZMod p) B C D zn zl
  refine ⟨u,v,⟨h,A,B,C,D,hn,rfl,ha,hb⟩,?_⟩
  rw [spin_first u v A B C D s X Y h ha hb] at div
  exact sub_eq_zero.mp ((mul_eq_zero.mp div).resolve_left
    (mul_ne_zero (small_nonzero p lo).1 zl))

/- Apply the preceding test to the conjugate quaternion. Its
rotation after the original one has first coordinate p²s. -/
set_option maxHeartbeats 900000 in
private theorem inverse_spin (p : ℕ) (b : Bool) (hp : p.Prime) (lo : 13 ≤ p) :
    let mark := fun (c d : ℤ) => if b then max c.natAbs d.natAbs else c.natAbs+d.natAbs
    let T := fun (u v : ZMod p) (k : ℕ) =>
      u^2+v^2= -3 ∧ ∃ A B C D : ℤ, A^2+B^2+3*C^2+3*D^2=(p:ℤ) ∧ mark C D=k ∧
        (A:ZMod p)=u*C-v*D ∧ (B:ZMod p)=v*C+u*D
    let E := fun (s x y : ℤ) (k : ℕ) =>
      ∃ u v : ZMod p, T u v k ∧ v*x+u*y=3*s
    ∀ A B C D s X Y : ℤ, A^2+B^2+3*C^2+3*D^2=(p:ℤ) → 0 < C^2+D^2 →
      let S := (A^2+B^2-3*C^2-3*D^2)*s + 2*(B*C-A*D)*X + 2*(B*D+A*C)*Y
      let U := 6*(B*C+A*D)*s + (A^2-B^2+3*C^2-3*D^2)*X + 2*(3*C*D-A*B)*Y
      let V := 6*(B*D-A*C)*s + 2*(3*C*D+A*B)*X + (A^2-B^2-3*C^2+3*D^2)*Y
      E S U V (mark C D) ∧ ((p:ℤ)∣S → E s X Y (mark C D)) := by
  intro mark T E A B C D s X Y hn hl S U V
  refine ⟨?_,cast_spin p b hp lo A B C D s X Y hn hl⟩
  have h : mark C D=mark (-C) (-D) := by simp [mark]
  rw [h]
  refine cast_spin p b hp lo A (-B) (-C) (-D) S U V
    (by rw [neg_sq,neg_sq,neg_sq,hn]) (by rw [neg_sq,neg_sq]; exact hl) ?_
  refine ⟨(p:ℤ)*s,?_⟩
  rw [← hn]
  unfold S U V
  ring

/-! ## Separating two outputs -/

private theorem sign_cut (p : ℕ) (X Y k : ℤ) :
    let b := if p%3=1 then decide (Y^2 ≤ X^2) else decide (X^2 ≤ Y^2)
    (if b then 0 ≤ k else k ≤ 0) →
      (if p%3=1 then 0 ≤ k*(X^2-Y^2) else k*(X^2-Y^2) ≤ 0) := by
  intro b h
  unfold b at h
  by_cases e : p%3=1
  · rw [if_pos e] at h ⊢
    split at h
    · exact mul_nonneg h (sub_nonneg.mpr (of_decide_eq_true (by assumption)))
    · rename_i l
      have : ¬ Y^2 ≤ X^2 := fun g => l (decide_eq_true g)
      exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · rw [if_neg e] at h ⊢
    split at h
    · exact mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr (of_decide_eq_true (by assumption)))
    · rename_i l
      have : ¬ X^2 ≤ Y^2 := fun g => l (decide_eq_true g)
      exact mul_nonpos_of_nonpos_of_nonneg h (by omega)

set_option maxHeartbeats 680000 in
private theorem produce_mark (p N : ℕ) (hp : p.Prime) (lo : 13 ≤ p) (r : p%3≠0)
    (s X Y : ℤ) (hX : X%3=0) (total : (p:ℤ)^2*(3*s^2+X^2+Y^2)=(N:ℤ)) :
    let b := if p%3=1 then decide (Y^2 ≤ X^2) else decide (X^2 ≤ Y^2)
    let mark := fun (c d : ℤ) => if b then max c.natAbs d.natAbs else c.natAbs+d.natAbs
    let T := fun (u v : ZMod p) (k : ℕ) =>
      u^2+v^2= -3 ∧ ∃ A B C D : ℤ, A^2+B^2+3*C^2+3*D^2=(p:ℤ) ∧ mark C D=k ∧
        (A:ZMod p)=u*C-v*D ∧ (B:ZMod p)=v*C+u*D
    let E := fun (s x y : ℤ) (k : ℕ) =>
      ∃ u v : ZMod p, T u v k ∧ v*x+u*y=3*s
    let P := fun (k : ℕ) => ∃ S U V : ℤ,
      3*S^2+U^2+V^2=(N:ℤ) ∧ U%3=0 ∧ V^2 ≤ U^2 ∧ E S U V k ∧
        ((p:ℤ) ∣ S → E s X Y k)
    let K := fun (A B C D : ℤ) =>
      A^4+B^4-6*A^2*B^2 + 9*(C^4+D^4-6*C^2*D^2)
    let good := fun (p : ℕ) (b : Bool) (q : (ℤ × ℤ × ℤ × ℤ)) =>
      let A := q.1
      let B := q.2.1
      let C := q.2.2.1
      let D := q.2.2.2
      A^2+B^2+3*C^2+3*D^2=(p:ℤ) ∧ 0 < C^2+D^2 ∧
        (if b then 0 ≤ K A B C D else K A B C D ≤ 0)
    let key := fun (b : Bool) (q : (ℤ × ℤ × ℤ × ℤ)) =>
      let x := q.2.2.1.natAbs
      let y := q.2.2.2.natAbs
      if b then max x y else x+y
    ∀ q, good p b q → P (key b q) := by
  intro b mark T E P K good key
  rintro ⟨A,B,C,D⟩ ⟨norm,hl,cut⟩
  change A^2+B^2+3*C^2+3*D^2=(p:ℤ) at norm
  change 0 < C^2+D^2 at hl
  change P (mark C D)
  obtain ⟨x,y,xy,ord⟩ := spin_rows p s X Y A B C D r hX norm (sign_cut p X Y (K A B C D) cut)
  let S := (A^2+B^2-3*C^2-3*D^2)*s + 2*(B*C-A*D)*x + 2*(B*D+A*C)*y
  let U := 6*(B*C+A*D)*s + (A^2-B^2+3*C^2-3*D^2)*x + 2*(3*C*D-A*B)*y
  let V := 6*(B*D-A*C)*s + 2*(3*C*D+A*B)*x + (A^2-B^2-3*C^2+3*D^2)*y
  have eq : 3*S^2+U^2+V^2=(N:ℤ) := by
    have norm' : 3*s^2+x^2+y^2=3*s^2+X^2+Y^2 := by rcases xy with h|h <;> omega
    exact (spin_norm A B C D s x y).trans (by rw [norm,norm',total])
  obtain ⟨g,h⟩ := inverse_spin p b hp lo A B C D s x y norm hl
  have e : (p:ℤ) ∣ S → E s X Y (mark C D) :=
    fun d => align_line p b hp.pos s x y s X Y (mark C D) rfl xy (h d)
  rcases ord with ⟨a,t⟩|⟨a,t⟩
  · exact ⟨S,U,V,eq,a,t,g,e⟩
  · exact ⟨S,V,U,by omega,a,t,(line_symm p b hp.pos).1 S U V _ g,e⟩

/- Read the two outputs back into the positive sector. Equality
there determines all three squared coordinates. The first mark
was chosen to force a nonzero first coordinate modulo p, so the
tangency argument forces the other mark to coincide with it. -/
set_option maxHeartbeats 700000 in
private theorem separate_marks (p N : ℕ) (b : Bool) (hp : p.Prime) (lo : 13 ≤ p)
    (hn : N%24=19) (div : p ∣ N) (s X Y : ℤ) :
    let mark := fun (c d : ℤ) => if b then max c.natAbs d.natAbs else c.natAbs+d.natAbs
    let T := fun (u v : ZMod p) (k : ℕ) =>
      u^2+v^2= -3 ∧ ∃ A B C D : ℤ, A^2+B^2+3*C^2+3*D^2=(p:ℤ) ∧ mark C D=k ∧
        (A:ZMod p)=u*C-v*D ∧ (B:ZMod p)=v*C+u*D
    let E := fun (s x y : ℤ) (k : ℕ) =>
      ∃ u v : ZMod p, T u v k ∧ v*x+u*y=3*s
    let P := fun (k : ℕ) => ∃ S U V : ℤ,
      3*S^2+U^2+V^2=(N:ℤ) ∧ U%3=0 ∧ V^2 ≤ U^2 ∧ E S U V k ∧
        ((p:ℤ) ∣ S → E s X Y k)
    ∀ i j, i≠j → ¬E s X Y i → P i → P j →
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  intro mark T E P i j ne out pi pj R
  obtain ⟨S,U,V,eq,hx,hxy,e,f⟩ := pi
  obtain ⟨A,B,C,eq',hx',hxy',e',_⟩ := pj
  obtain ⟨a,h,ha,hb⟩ := read_full S U V N hn eq hx hxy
  obtain ⟨d,k,hd,hc⟩ := read_full A B C N hn eq' hx' hxy'
  refine ⟨a,d,?_,h,k⟩
  rintro rfl
  have sq (x y : ℤ) (m : x.natAbs=y.natAbs) : x^2=y^2 := by
    rw [← Int.natAbs_sq x,← Int.natAbs_sq y,m]
  have t := sq A S (hd.symm.trans ha)
  have u := sq B U (hc.symm.trans hb)
  have v : C^2=V^2 := by linarith only [eq,eq',t,u]
  have l := align_line p b hp.pos A B C S U V j t (.inl ⟨u,v⟩) e'
  apply ne
  apply (capacities p b hp lo).2 S U V i j (fun hs => out (f hs)) _ e l
  rw [eq]
  exact_mod_cast div

private theorem choose_marks (p N : ℕ) (b : Bool) (hp : p.Prime) (lo : 13 ≤ p)
    (hn : N%24=19) (div : p ∣ N) (s X Y : ℤ)
    (nz : ¬(p:ℤ)∣s ∨ ¬(p:ℤ)∣X ∨ ¬(p:ℤ)∣Y) :
    let mark := fun (c d : ℤ) => if b then max c.natAbs d.natAbs else c.natAbs+d.natAbs
    let T := fun (u v : ZMod p) (k : ℕ) =>
      u^2+v^2= -3 ∧ ∃ A B C D : ℤ, A^2+B^2+3*C^2+3*D^2=(p:ℤ) ∧ mark C D=k ∧
        (A:ZMod p)=u*C-v*D ∧ (B:ZMod p)=v*C+u*D
    let E := fun (s x y : ℤ) (k : ℕ) =>
      ∃ u v : ZMod p, T u v k ∧ v*x+u*y=3*s
    let P := fun (k : ℕ) => ∃ S U V : ℤ,
      3*S^2+U^2+V^2=(N:ℤ) ∧ U%3=0 ∧ V^2 ≤ U^2 ∧ E S U V k ∧
        ((p:ℤ) ∣ S → E s X Y k)
    ∀ i j k, i < j → j < k → P i → P j → P k →
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  intro mark T E P i j k ij jk pi pj pk
  have use := separate_marks p N b hp lo hn div s X Y
  by_cases a : E s X Y i
  · by_cases d : E s X Y j
    · have z : ¬ E s X Y k := by
        intro f
        have := (capacities p b hp lo).1 s X Y i j k nz a d f
        omega
      exact use k j jk.ne' z pk pj
    · exact use j i ij.ne' d pj pi
  · exact use i j ij.ne a pi pj

/- Of three available marks at least one is missing at the input.
Take this one and any of the other two. -/
private theorem rotate_prime
    (p c : ℕ) (hp : p.Prime) (lo : 13 ≤ p)
    (other : p ∉ ([13,17,19,23,29,31,37,41,43,47,61,71,73,101,139] : List ℕ))
    (hf : Squarefree c) (hn : p*p*c%24=19) :
    let N := p*p*c
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  obtain ⟨s,X,Y,_,_,_,hX,_,he⟩ := signed_ternary c (base_residue p c hn)
  have nz := primitive_seed p c hp hf s X Y he
  let b := if p%3=1 then decide (Y^2 ≤ X^2) else decide (X^2 ≤ Y^2)
  obtain ⟨u,v,w,hu,hv,hw,uv,vw⟩ := three_norms ternary p b hp lo other
  have div : p ∣ p*p*c := ⟨p*c,Nat.mul_assoc ..⟩
  have t : (p:ℤ)^2*(3*s^2+X^2+Y^2)=((p*p*c:ℕ):ℤ) := by
    rw [he]
    push_cast
    ring
  have run := produce_mark p (p*p*c) hp lo (divisor_ok hn p div).2 s X Y hX t
  exact choose_marks p (p*p*c) b hp lo hn div s X Y nz _ _ _ uv vw
    (run u hu) (run v hv) (run w hw)

/- Reuse the norm identity to avoid expanding two polynomials for
each region. The test contains only the six Gram equations and the
two divisibilities for the second row of each matrix. -/
private theorem direct_pair (N : ℕ) (hn : N%24=19) (s x y k : ℤ)
    (h3 : x%3=0) (he : k^2*(3*s^2+x^2+y^2)=(N:ℤ))
    (a b c d e f g h i A B C D E F G H I : ℤ)
    (cert : decide (
        let pass := fun a b c d e f g h i : ℤ =>
          3*a^2+d^2+g^2=3*k^2 ∧ 3*b^2+e^2+h^2=k^2 ∧ 3*c^2+f^2+i^2=k^2 ∧
          3*a*b+d*e+g*h=0 ∧ 3*a*c+d*f+g*i=0 ∧ 3*b*c+e*f+h*i=0 ∧ d%3=0 ∧ f%3=0
        pass a b c d e f g h i ∧ pass A B C D E F G H I) = true)
    (l : -(d*s+e*x+f*y) ≤ g*s+h*x+i*y ∧ g*s+h*x+i*y ≤ d*s+e*x+f*y)
    (r : -(D*s+E*x+F*y) ≤ G*s+H*x+I*y ∧ G*s+H*x+I*y ≤ D*s+E*x+F*y)
    (sep : a*s+b*x+c*y ≠ A*s+B*x+C*y ∧ a*s+b*x+c*y ≠ -(A*s+B*x+C*y)) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  obtain ⟨⟨u,v,w,j,q,t,y₁,y₂⟩,⟨u',v',w',j',q',t',z₁,z₂⟩⟩ := of_decide_eq_true cert
  exact angle_pair N hn _ _ _ _ _ _
    ((motion_norm s x y k a b c d e f g h i u v w j q t).trans he)
    ((motion_norm s x y k A B C D E F G H I u' v' w' j' q' t').trans he)
    (row_mod _ _ _ _ _ _ y₁ y₂ h3) (row_mod _ _ _ _ _ _ z₁ z₂ h3) l r (.inl sep)

/- Many small multipliers use just two closed cones. On each side
check each output inequality by subtracting a nonnegative multiple
of the cutting form. The two first coordinates are separated by
the same parity test as in the squarefree argument. -/
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2400000 in
private theorem double_cone (N : ℕ) (hn : N%24=19) (s x y k : ℤ)
    (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 < y)
    (os : s%2=1) (xe : x%2=0) (xy : x%4=y%4)
    (h3 : x%3=0) (k3 : y%3≠0)
    (he : k^2*(3*s^2+x^2+y^2)=(N:ℤ)) :
  let V := ℤ × ℤ × ℤ
  let M := V × V × V
  let plus := fun u v : V => (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
  let neg := fun u : V => (-u.1,-u.2.1,-u.2.2)
  let common := fun u : V => (Nat.gcd u.1.natAbs (Nat.gcd u.2.1.natAbs u.2.2.natAbs) : ℤ)
  let apart := fun u : V =>
    let g := common u
    let v := (u.1/g,u.2.1/g,u.2.2/g)
    g≠0 ∧ ((v.1%3=0 ∧ v.2.2%3≠0) ∨
      (v.1%4≠0 ∧ (v.1+2*v.2.1+2*v.2.2)%4≠0))
  let above := fun r u : V =>
    let sub := fun a b : ℤ => 0 < a ∧ 0 ≤ b ∧ b*r.1 ≤ a*u.1 ∧ b*r.2.1 ≤ a*u.2.1 ∧ b*r.2.2 ≤ a*u.2.2
    (0 ≤ u.1 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2) ∨ sub (-r.1) (-u.1) ∨
      sub (-r.2.1) (-u.2.1) ∨ sub (-r.2.2) (-u.2.2)
  let ok := fun (r : V) (m : M) =>
    let pass := fun a b c d e f g h i : ℤ =>
      3*a^2+d^2+g^2=3*k^2 ∧ 3*b^2+e^2+h^2=k^2 ∧ 3*c^2+f^2+i^2=k^2 ∧
      3*a*b+d*e+g*h=0 ∧ 3*a*c+d*f+g*i=0 ∧ 3*b*c+e*f+h*i=0 ∧ d%3=0 ∧ f%3=0
    let x := m.1
    let y := m.2.1
    let z := m.2.2
    pass x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 z.1 z.2.1 z.2.2 ∧
      above r (plus y z) ∧ above r (plus y (neg z))
  let pair := fun (r : V) (p : M × M) =>
    ok r p.1 ∧ ok r p.2 ∧ apart (plus p.1.1 p.2.1) ∧ apart (plus p.1.1 (neg p.2.1))
  let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
    3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
  ∀ (r : V) (m n : M × M), (decide (pair r m) && decide (pair (neg r) n))=true →
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  intro V M plus neg common apart above ok pair R r m n h
  let atSeed := fun u : V => u.1*s+u.2.1*x+u.2.2*y
  have separate (u : V) (q : apart u) : atSeed u ≠ 0 := by
    intro t
    apply parity_conflict s x y os xe xy h3 k3 [u] 0 _ (decide_eq_true q)
    intro a j
    rw [List.mem_singleton.mp j]
    exact t
  have nonneg (v u : V) (d : 0 ≤ atSeed v) (h : above v u) : 0 ≤ atSeed u := by
    have step (a b : ℤ) (ha : 0 < a) (hb : 0 ≤ b)
        (f : b*v.1 ≤ a*u.1) (g : b*v.2.1 ≤ a*u.2.1) (l : b*v.2.2 ≤ a*u.2.2) :
        0 ≤ atSeed u := by
      apply nonneg_of_mul_nonneg_right _ ha
      have j := mul_nonneg hb d
      unfold atSeed at *
      linarith only [j, mul_le_mul_of_nonneg_right f hs.le,
        mul_le_mul_of_nonneg_right g hx,mul_le_mul_of_nonneg_right l hy.le]
    rcases h with ⟨a,b,c⟩|⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩|⟨a,b,c,d,e⟩
    · exact add_nonneg (add_nonneg (mul_nonneg a hs.le) (mul_nonneg b hx)) (mul_nonneg c hy.le)
    all_goals exact step _ _ a b c d e
  have bounds (v u w : V) (d : 0 ≤ atSeed v)
      (a : above v (plus u w)) (b : above v (plus u (neg w))) :
      -(atSeed u) ≤ atSeed w ∧ atSeed w ≤ atSeed u := by
    have i := nonneg _ _ d a
    have j := nonneg _ _ d b
    simp only [atSeed,plus,neg,add_mul,neg_mul] at i j ⊢
    constructor <;> linarith only [i,j]
  have side (v : V) (A B : M) (d : 0 ≤ atSeed v) (q : pair v (A,B)) :
      ∃ a b, a ≠ b ∧ R a ∧ R b := by
    obtain ⟨⟨a,c,e⟩,⟨b,f,g⟩,i,j⟩ := q
    refine direct_pair N hn s x y k h3 he
      A.1.1 A.1.2.1 A.1.2.2 A.2.1.1 A.2.1.2.1 A.2.1.2.2 A.2.2.1 A.2.2.2.1 A.2.2.2.2
      B.1.1 B.1.2.1 B.1.2.2 B.2.1.1 B.2.1.2.1 B.2.1.2.2 B.2.2.1 B.2.2.2.1 B.2.2.2.2
      (decide_eq_true ⟨a,b⟩) (bounds _ _ _ d c e) (bounds _ _ _ d f g) ?_
    have p := separate _ i
    have t := separate _ j
    simp only [atSeed,plus,neg,add_mul,neg_mul] at p t
    constructor
    · exact fun h => t (by linarith only [h])
    exact fun h => p (by linarith only [h])
  obtain ⟨l,u⟩ := (Bool.and_eq_true _ _).mp h
  rcases le_total 0 (atSeed r) with g|g
  · exact side r m.1 m.2 g (of_decide_eq_true l)
  exact side (neg r) n.1 n.2 (by simpa only [neg,atSeed,neg_mul,←neg_add,neg_nonneg] using g) (of_decide_eq_true u)

/- The exceptional primes and the six products of two primes
in {5,7,11} admit direct rotations on finitely many regions. -/
set_option maxHeartbeats 7000000 in
set_option maxRecDepth 8192 in
private theorem wide_points
    (m c : ℕ)
    (hm : m ∈ ([13,17,19,23,29,31,37,41,43,47,61,71,73,101,139] ++ [25,35,49,55,77,121])) (res : m*m*c%24=19) :
    let N := m*m*c
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  obtain ⟨s,x,y,hs,hx,hy,h3,k3,he⟩ := signed_ternary c (base_residue m c res)
  have mult (p : ℕ) : (p:ℤ)^2*(3*s^2+x^2+y^2) = ((p*p*c:ℕ):ℤ) := by
    rw [he]
    push_cast
    ring
  have r := base_residue m c res
  have ld : (3*s^2+x^2+y^2)%8 = 3 := by rw [he]; omega
  obtain ⟨os,xe,ye,xy⟩ := seed_congruences s x y ld
  have turn := direct_pair _ res s x y m h3 (mult m)
  have both := double_cone _ res s x y m hs hx hy os xe xy h3 k3 (mult m)
  clear he ld r
  simp only [List.mem_append,List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl)
  · exact lift_thirteen _ res s x y hs hx hy h3 (by simpa only [Nat.cast_ofNat] using mult 13)
  · exact lift_seventeen _ res s x y hs hx hy h3 (by simpa only [Nat.cast_ofNat] using mult 17)
  all_goals clear res mult
  · by_cases high : 13*x > 36*s+11*y
    · exact turn 11 4 (-8) 12 13 12 24 (-12) 5
        13 0 8 0 19 0 24 0 (-13) (by decide +kernel)
        (by omega) (by omega) (by omega)
    by_cases low : 25*x+7*y < 12*s
    · exact turn 11 (-8) (-4) 24 5 12 12 12 (-13)
        7 (-2) (-10) 30 5 6 6 (-18) 5 (by decide +kernel)
        (by omega) (by omega) (by omega)
    exact turn 11 4 (-8) 12 13 12 24 (-12) 5
      7 (-2) (-10) 30 5 6 6 (-18) 5 (by decide +kernel)
      (by omega) (by omega) (by omega)
  · by_cases side0 : 0 ≤ 12*s-13*x+29*y
    · by_cases side1 : 0 ≤ 12*s+31*x-7*y
      · exact turn 11 (-10) (-6) 30 2 15 18 15 (-14)
          17 (-4) (-8) 24 16 9 12 (-15) 16 (by decide +kernel)
          (by omega) (by omega) (by omega)
      · exact turn 11 6 (-10) 18 14 15 30 (-15) 2
          11 (-10) (-6) 30 2 15 18 15 (-14) (by decide +kernel)
          (by omega) (by omega) (by omega)
    · exact turn 7 4 (-12) 12 20 9 36 (-9) 4
        7 4 12 12 20 (-9) 36 (-9) (-4) (by decide +kernel)
        (by omega) (by omega) (by omega)
  · exact both (24,11,-37)
      (((19,-12,-4),(36,20,-3),(12,-3,28)),((19,-12,4),(36,20,3),(12,-3,-28)))
      (((23,-10,2),(6,10,27),(30,21,-10)),((29,0,0),(0,20,21),(0,21,-20)))
      (by decide +kernel)
  · exact both (48,23,-25)
      (((29,-6,-2),(18,23,18),(6,18,-25)),((19,-10,10),(30,25,6),(30,-6,-25)))
      (((1,-8,16),(24,25,12),(48,-12,-7)),((19,-14,2),(6,7,30),(42,18,-7)))
      (by decide +kernel)
  · exact both (48,11,-43)
      (((13,-20,0),(60,13,0),(0,0,37)),((17,-18,6),(54,19,6),(18,-6,-35)))
      (((31,-6,10),(-18,19,30),(30,30,-13)),((31,6,-10),(18,19,30),(30,-30,13)))
      (by decide +kernel)
  · exact both (84,-13,-29)
      (((7,-20,12),(60,16,15),(36,-15,-32)),((11,6,-22),(54,22,15),(42,-33,-2)))
      (((11,18,-14),(18,22,33),(66,-15,-2)),((17,-20,8),(24,20,33),(60,9,-20)))
      (by decide +kernel)
  · exact both (12,25,-55)
      (((31,-10,-14),(42,35,6),(30,-18,35)),((37,-12,-4),(36,29,24),(12,24,-35)))
      (((35,-12,-8),(36,11,36),(24,36,-19)),((17,-22,6),(42,19,30),(54,6,-29)))
      (by decide +kernel)
  · exact both (48,13,-59)
      (((31,-20,4),(60,28,-15),(12,15,44)),((31,-20,-4),(60,28,15),(12,15,-44)))
      (((13,-26,2),(42,10,39),(66,9,-26)),((7,24,-12),(36,16,39),(72,-15,-16)))
      (by decide +kernel)
  · exact both (0,1,-1)
      (((41,-26,2),(66,37,30),(42,18,-53)),((41,-22,-14),(78,37,18),(6,-30,53)))
      (((59,-8,-4),(24,35,48),(12,48,-37)),((61,0,0),(0,11,60),(0,60,-11)))
      (by decide +kernel)
  · exact both (0,1,-1)
      (((59,-22,-6),(66,50,33),(18,33,-62)),((71,0,0),(0,71,0),(0,0,71)))
      (((59,-18,-14),(54,10,63),(42,63,-22)),((31,8,-36),(84,40,33),(72,-57,8)))
      (by decide +kernel)
  · exact both (0,1,-1)
      (((25,-28,28),(84,49,24),(84,-24,-49)),((25,-28,-28),(84,49,-24),(84,-24,49)))
      (((47,-4,-32),(84,41,36),(48,-60,31)),((49,-24,-20),(72,-1,60),(60,60,-23)))
      (by decide +kernel)
  · exact both (84,-133,-19)
      (((49,10,-50),(150,10,51),(30,-99,-10)),((1,-6,-58),(162,38,-3),(66,-93,10)))
      (((19,12,-56),(72,88,27),(156,-45,8)),((1,30,-50),(90,74,45),(150,-45,-26)))
      (by decide +kernel)
  · exact both (0,1,-1)
      (((79,-66,2),(162,67,78),(114,42,-115)),((139,0,0),(0,139,0),(0,0,139)))
      (((131,-24,-12),(72,77,108),(36,108,-85)),((107,-40,-32),(120,11,120),(96,120,-43)))
      (by decide +kernel)
  · exact both (12,-1,-1)
      (((5,2,-14),(30,17,6),(30,-18,1)),((1,12,-8),(36,7,12),(24,-12,-17)))
      (((5,-10,10),(-6,17,18),(42,6,-1)),((5,10,-10),(6,17,18),(42,-6,1)))
      (by decide +kernel)
  · exact both (0,1,-1)
      (((5,-20,0),(48,4,21),(36,3,-28)),((29,-8,8),(24,32,3),(24,-3,-32)))
      (((25,2,-14),(30,22,21),(30,-27,14)),((19,12,-12),(36,8,27),(36,-27,-8)))
      (by decide +kernel)
  · exact both (0,1,-1)
      (((1,-20,20),(60,25,24),(60,-24,-25)),((1,-20,-20),(60,25,-24),(60,-24,25)))
      (((29,6,-22),(54,23,30),(42,-42,7)),((29,-14,-18),(66,7,30),(18,42,-23)))
      (by decide +kernel)
  · exact both (0,1,-1)
      (((47,-16,-4),(48,41,24),(12,24,-49)),((43,-14,14),(42,49,6),(42,-6,-49)))
      (((53,-6,-6),(18,-1,54),(18,54,-1)),((23,-24,-16),(72,-1,36),(48,36,-31)))
      (by decide +kernel)
  · exact both (0,1,-1)
      (((73,-14,-2),(42,70,21),(6,21,-74)),((43,-8,-36),(84,56,21),(72,-51,40)))
      (((73,10,-10),(30,2,75),(30,-75,-2)),((25,-2,-42),(114,34,21),(54,-69,14)))
      (by decide +kernel)
  · exact both (0,1,-1)
      (((119,-12,-4),(36,95,72),(12,72,-97)),((121,0,0),(0,121,0),(0,0,121)))
      (((71,-40,-40),(120,-25,96),(120,96,-25)),((91,2,-46),(114,65,78),(78,-102,47)))
      (by decide +kernel)

/-! ## From prime factors to arbitrary multipliers -/

/- A multiplier at least thirteen has a large prime divisor or
a divisor that is the product of two small primes. -/
private theorem suitable_factor (m c : ℕ) (hm : 13 ≤ m) (res : m*m*c%24=19) :
    ∃ p : ℕ, p ∣ m ∧ ((p.Prime ∧ 13 ≤ p) ∨ p ∈ [25,35,49,55,77,121]) := by
  have classify (q : ℕ) (hq : q.Prime) (hq' : q ∣ m) (le : ¬13 ≤ q) :
      q=5 ∨ q=7 ∨ q=11 := by
    have := hq.two_le
    have := divisor_ok res q (Nat.dvd_trans hq' ⟨m*c,Nat.mul_assoc ..⟩)
    omega
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  by_cases g : 13 ≤ p
  · exact ⟨p,d,.inl ⟨hp,g⟩⟩
  have a := classify p hp d g
  obtain ⟨u,rfl⟩ := d
  have ne : u≠1 := by rintro rfl; rw [Nat.mul_one] at hm; omega
  obtain ⟨q,hq,f⟩ := Nat.exists_prime_and_dvd ne
  have e : q ∣ p*u := Nat.dvd_mul_left_of_dvd f p
  by_cases j : 13 ≤ q
  · exact ⟨q,e,.inl ⟨hq,j⟩⟩
  have b := classify q hq e j
  refine ⟨p*q,Nat.mul_dvd_mul_left p f,.inr ?_⟩
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;> decide

set_option maxHeartbeats 650000 in
private theorem large_squarefree
    (m c : ℕ) (hm : 13 ≤ m) (hf : Squarefree c) (res : m*m*c%24=19) :
    let N := m*m*c
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  obtain ⟨p,⟨k,rfl⟩,h⟩ := suitable_factor m c hm res
  rw [show p*k*(p*k)*c = k*k*(p*p*c) by ring] at res ⊢
  obtain ⟨ho,hu⟩ := divisor_ok res k ⟨k*(p*p*c),Nat.mul_assoc ..⟩
  apply scale_points _ k (by omega) ho hu
  have r := base_residue k _ res
  rcases h with ⟨hp,lo⟩|h
  · by_cases t : p ∈ ([13,17,19,23,29,31,37,41,43,47,61,71,73,101,139] : List ℕ)
    · exact wide_points p c (List.mem_append.mpr (.inl t)) r
    exact rotate_prime p c hp lo t hf r
  · exact wide_points p c (List.mem_append.mpr (.inr h)) r

private theorem large_points
    (m c : ℕ) (hm : 13 ≤ m) (res : m*m*c%24=19) :
    let N := m*m*c
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  obtain ⟨d,k,he,hf⟩ := Nat.sq_mul_squarefree c
  rw [pow_two] at he
  have ne : k≠0 := by
    rintro rfl
    rw [← he] at res
    simp at res
  have h : m*m*c=(m*k)*(m*k)*d := by rw [← he]; ring
  rw [h] at res ⊢
  exact large_squarefree (m*k) d (le_trans hm (Nat.le_mul_of_pos_right m (by omega))) hf res

/-! ## Returning to the original count -/

/-- Divide out the three residue classes. The third coordinate in the
original equation is positive because the last residue is 2. -/
private theorem decode (n : ℕ) (t : ℕ × ℕ × ℕ)
    (h : t.1 % 2 = 1 ∧ t.2.1 % 3 = 1 ∧ t.2.2 % 3 = 2 ∧
      3 * t.1 ^ 2 + 8 * t.2.1 ^ 2 + 8 * t.2.2 ^ 2 = 24 * n + 19) :
    ∃ x y z : ℕ, t = (2 * x + 1, 3 * y + 1, 3 * z - 1) ∧
      x * (x + 1) / 2 + y * (3 * y + 2) + z * (3 * z - 2) = n := by
  obtain ⟨s,a,b⟩ := t
  obtain ⟨hs,ha,hb,he⟩ := h
  dsimp only at hs ha hb he
  let x := s / 2
  let y := a / 3
  let w := b / 3
  have sx : s = 2 * x + 1 := by unfold x; omega
  have ay : a = 3 * y + 1 := by unfold y; omega
  have bw : b = 3 * w + 2 := by unfold w; omega
  refine ⟨x, y, w + 1, Prod.ext sx (Prod.ext ay (by change b = 3 * (w + 1) - 1; omega)), ?_⟩
  rw [sx, ay, bw] at he
  rw [show 3 * (w + 1) - 2 = 3 * w + 1 by omega]
  have hid : 12 * (x * (x + 1)) + 24 * (y * (3 * y + 2)) +
      24 * ((w + 1) * (3 * w + 1)) + 19 = 24 * n + 19 := by
    rw [← he]
    grind
  omega

private theorem coord_bounds (n x y z : ℕ)
    (he : x * (x + 1) / 2 + y * (3 * y + 2) + z * (3 * z - 2) = n) :
    x < n + 1 ∧ y < n + 1 ∧ z < n + 1 := by
  have hx : x * 2 ≤ x * (x + 1) := by
    by_cases h : x = 0
    · simp [h]
    · exact Nat.mul_le_mul_left _ (by omega)
  have hy : y ≤ y * (3 * y + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hz : z ≤ z * (3 * z - 2) := by
    by_cases h : z = 0
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ (by omega)
  omega

private theorem count_pair (n : ℕ) (u v : ℕ × ℕ × ℕ)
    (h : u ≠ v ∧
      u.1 * (u.1 + 1) / 2 + u.2.1 * (3 * u.2.1 + 2) + u.2.2 * (3 * u.2.2 - 2) = n ∧
      v.1 * (v.1 + 1) / 2 + v.2.1 * (3 * v.2.1 + 2) + v.2.2 * (3 * v.2.2 - 2) = n) :
    1 < a n := by
  obtain ⟨hne, hu, hv⟩ := h
  apply Finset.one_lt_card_iff.mpr
  refine ⟨u, v, ?_, ?_, hne⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨coord_bounds n _ _ _ hu, hu⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨coord_bounds n _ _ _ hv, hv⟩

private theorem count_points (n : ℕ)
    (h : let R (t : ℕ × ℕ × ℕ) := t.1 % 2 = 1 ∧ t.2.1 % 3 = 1 ∧ t.2.2 % 3 = 2 ∧
           3 * t.1 ^ 2 + 8 * t.2.1 ^ 2 + 8 * t.2.2 ^ 2 = 24 * n + 19
         ∃ u v, u ≠ v ∧ R u ∧ R v) :
    1 < a n := by
  obtain ⟨u, v, hne, hu, hv⟩ := h
  obtain ⟨x, y, z, rfl, hu'⟩ := decode n u hu
  obtain ⟨i, j, k, rfl, hv'⟩ := decode n v hv
  refine count_pair n (x,y,z) (i,j,k) ⟨?_, hu', hv'⟩
  intro e
  obtain ⟨rfl, rfl, rfl⟩ := (show x = i ∧ y = j ∧ z = k by
    simpa only [Prod.mk.injEq] using e)
  exact hne rfl

/-- Two further families. Only two binary forms can obstruct the
argument for the multiplier five, and only one for seven. -/
theorem five_or_seven (n m c : ℕ) (hm : m=5 ∨ m=7) (he : m*m*c=24*n+19)
    (h₀ : ¬ ∃ s y : ℤ, 3*s^2+y^2=(c:ℤ))
    (h₁ : m=5 → ¬ ∃ s y : ℤ, 3*s^2+10*y^2=(c:ℤ)) : 1 < a n := by
  obtain ⟨s,x,y,hs,hx,hy,h3,_,eq⟩ := signed_ternary c (base_residue m c (by omega))
  have xp : 0 < x := by
    refine lt_of_le_of_ne hx (fun h => h₀ ⟨s,y,?_⟩)
    rw [← h,zero_pow (by decide : 2 ≠ 0),add_zero] at eq
    exact eq
  have tot : (m:ℤ)^2*(3*s^2+x^2+y^2) = ((24*n+19:ℕ):ℤ) := by
    rw [eq,← he]
    push_cast
    ring
  apply count_points
  rcases hm with rfl|rfl
  · have ne : x ≠ 3*y := by
      intro e
      rw [e] at eq
      exact h₁ rfl ⟨s,y,by linarith only [eq]⟩
    exact lift_five _ (by omega) s x y hs xp hy h3 ne (by simpa only [Nat.cast_ofNat] using tot)
  · exact lift_seven _ (by omega) s x y hs xp hy h3 (by simpa only [Nat.cast_ofNat] using tot)

/-- Every square divisor with square root at least thirteen suffices.
For example this includes every n congruent to 133 modulo 169. -/
theorem large_multiplier (n m : ℕ) (hm : 13 ≤ m) (h : m^2 ∣ 24*n+19) :
    1 < a n := by
  obtain ⟨c,he⟩ := h
  rw [pow_two] at he
  apply count_points
  rw [he]
  exact large_points m c hm (by omega)

/- A block of 2^d first coordinates starts at i. Store its two
masks relative to f i. Joining consecutive blocks only requires
shifting the second pair by the difference of the offsets. -/
private theorem tree_sound (f : ℕ → ℕ) (mono : Monotone f) (B : ℕ)
    (T : ℕ → ℕ → ℕ × ℕ) (start : ∀ i, T 0 i = (B,0))
    (node : ∀ d i, T (d+1) i =
      let k := i+2^d
      let u := T d i
      let v := T d k
      let p := f k - f i
      let a := v.1 <<< p
      (u.1 ||| a, u.2 ||| (v.2 <<< p) ||| (u.1 &&& a))) (d i j : ℕ) :
    ((T d i).1.testBit j = true →
      ∃ x, i ≤ x ∧ x < i+2^d ∧ (B <<< f x).testBit (f i+j) = true) ∧
    ((T d i).2.testBit j = true →
      ∃ x y, x ≠ y ∧ (B <<< f x).testBit (f i+j) = true ∧
        (B <<< f y).testBit (f i+j) = true) := by
  induction d generalizing i j with
  | zero =>
    rw [start]
    constructor
    · intro h
      refine ⟨i,le_rfl,by omega,?_⟩
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true]
      exact ⟨decide_eq_true (by omega),by rw [Nat.add_sub_cancel_left]; exact h⟩
    · simp
  | succ d ih =>
    let k := i+2^d
    have lo : f i ≤ f k := mono (Nat.le_add_right ..)
    have lift (z : ℕ) (h : (z <<< (f k-f i)).testBit j = true) :
        z.testBit (j-(f k-f i)) = true ∧ f k+(j-(f k-f i)) = f i+j := by
      obtain ⟨p,q⟩ := bit_of_shift _ _ _ h
      exact ⟨q,by omega⟩
    have right (h : ((T d k).1 <<< (f k-f i)).testBit j = true) :
        ∃ y, k ≤ y ∧ y < k+2^d ∧ (B <<< f y).testBit (f i+j) = true := by
      obtain ⟨p,q⟩ := lift _ h
      rw [← q]
      exact (ih k _).1 p
    rw [node,pow_succ]
    simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
    constructor
    · rintro (h|h)
      · obtain ⟨x,a,b,c⟩ := (ih i j).1 h
        exact ⟨x,a,by omega,c⟩
      · obtain ⟨y,a,b,c⟩ := right h
        exact ⟨y,by omega,by omega,c⟩
    · rintro ((h|h)|⟨a,b⟩)
      · exact (ih i j).2 h
      · obtain ⟨p,q⟩ := lift (T d k).2 h
        rw [← q]
        exact (ih k _).2 p
      · obtain ⟨x,_,hx,h⟩ := (ih i j).1 a
        obtain ⟨y,hy,_,g⟩ := right b
        exact ⟨x,y,by omega,h,g⟩

private theorem sums_skipping (m i d lo hi n : ℕ) (ex : List ℕ)
    (lower : i*(i+1)/2+lo ≤ n) (upper : n < i*(i+1)/2+hi)
    (ne : n-i*(i+1)/2 ∉ ex)
    (cert :
      let z := (List.range m).foldl (fun a t : ℕ => a ||| (1 <<< ((t+1)*(3*(t+1)-2)))) 0
      let b := (List.range m).foldl (fun a t : ℕ => a ||| (z <<< (t*(3*t+2)))) 0
      let h := Nat.rec (motive := fun _ => ℕ → ℕ × ℕ)
        (fun _ => (b,0))
        (fun j r t =>
          let k := t+2^j
          let u := r t
          let v := r k
          let p := k*(k+1)/2 - t*(t+1)/2
          let a := v.1 <<< p
          (u.1 ||| a, u.2 ||| (v.2 <<< p) ||| (u.1 &&& a))) d i
      let skip := ex.foldl (fun a t : ℕ => a ||| (1 <<< t)) 0
      let mask : ℕ := (1 <<< hi) - 1
      ((h.2 ||| ((1 <<< lo)-1) ||| skip) &&& mask) = mask) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=24*n+19
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  let z := (List.range m).foldl (fun a t : ℕ => a ||| (1 <<< ((t+1)*(3*(t+1)-2)))) 0
  let b := (List.range m).foldl (fun a t : ℕ => a ||| (z <<< (t*(3*t+2)))) 0
  let f (t : ℕ) := t*(t+1)/2
  have mono : Monotone f := fun _ _ h =>
    Nat.div_le_div_right (Nat.mul_le_mul h (Nat.succ_le_succ h))
  let T := Nat.rec (motive := fun _ => ℕ → ℕ × ℕ)
    (fun _ => (b,0))
    (fun j r t =>
      let k := t+2^j
      let u := r t
      let v := r k
      let p := f k - f t
      let a := v.1 <<< p
      (u.1 ||| a, u.2 ||| (v.2 <<< p) ||| (u.1 &&& a)))
  have le : f i + lo ≤ n := lower
  have lt : n < f i + hi := upper
  have test := low_bits (T d i).2 (n-f i) lo hi ex (by omega) (by omega) ne cert
  have hit := (tree_sound f mono b T (fun _ => rfl) (fun _ _ => rfl) d i (n-f i)).2 test
  rw [Nat.add_sub_of_le (show f i ≤ n by omega)] at hit
  obtain ⟨x,t,ne',h,g⟩ := hit
  obtain ⟨y,v,hv⟩ := unpack m n x h
  obtain ⟨u,w,hw⟩ := unpack m n t g
  refine ⟨_,_,?_,reassemble n x y v hv,reassemble n t u w hw⟩
  intro e
  have r' : 2*x+1=2*t+1 := congrArg Prod.fst e
  omega

private theorem window_sums (m i d lo hi n : ℕ)
    (lower : i*(i+1)/2+lo ≤ n) (upper : n < i*(i+1)/2+hi)
    (cert :
      let z := (List.range m).foldl (fun a t : ℕ => a ||| (1 <<< ((t+1)*(3*(t+1)-2)))) 0
      let b := (List.range m).foldl (fun a t : ℕ => a ||| (z <<< (t*(3*t+2)))) 0
      let h := Nat.rec (motive := fun _ => ℕ → ℕ × ℕ)
        (fun _ => (b,0))
        (fun j r t =>
          let k := t+2^j
          let u := r t
          let v := r k
          let p := k*(k+1)/2 - t*(t+1)/2
          let a := v.1 <<< p
          (u.1 ||| a, u.2 ||| (v.2 <<< p) ||| (u.1 &&& a))) d i
      let mask : ℕ := (1 <<< hi) - 1
      ((h.2 ||| ((1 <<< lo)-1)) &&& mask) = mask) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=24*n+19
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  apply sums_skipping m i d lo hi n [] lower upper (by simp)
  simpa only [List.foldl_nil,Nat.or_zero] using cert

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 25000 in
private theorem million_mask (n : ℕ) (hn : 35 < n) (hi : n ≤ 1000000)
    (ne : n ∉ [39,48,50,59,88,105,110,158,208]) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=24*n+19
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  by_cases small : n ≤ 100000
  · exact sums_skipping 183 0 8 36 100001 n _ hn (Nat.lt_succ_of_le small) ne
      (by decide +kernel)
  exact window_sums 195 350 10 38576 938576 n (lt_of_not_ge small) (Nat.lt_succ_of_le hi)
    (by decide +kernel)

/-- The kernel checks a bounded union of shifts, keeping a second
bit mask for two distinct triangular indices. Nine small cases
are finished with explicit triples permitting the last entry zero. -/
theorem first_million (n : ℕ) (hn : 35 < n) (hn' : n≤1000000) : 1 < a n := by
  by_cases he : n ∈ [39,48,50,59,88,105,110,158,208]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact count_pair 39 (3,3,0) (5,2,2) (by decide)
    · exact count_pair 48 (2,1,4) (5,3,0) (by decide)
    · exact count_pair 50 (4,0,4) (9,1,0) (by decide)
    · exact count_pair 59 (2,2,4) (2,4,0) (by decide)
    · exact count_pair 88 (2,5,0) (5,3,4) (by decide)
    · exact count_pair 105 (7,4,3) (14,0,0) (by decide)
    · exact count_pair 110 (9,0,5) (14,1,0) (by decide)
    · exact count_pair 158 (3,4,6) (17,1,0) (by decide)
    · exact count_pair 208 (0,8,0) (18,2,3) (by decide)
  exact count_points n (million_mask n hn hn' he)

/-! ## Extending the bound to ten million -/

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 25000 in
private theorem cover_ten_million_001 (n : ℕ) (le : 1000001 ≤ n) (lt : n < 1645869) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=24*n+19
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  exact window_sums 258 1302 9 151748 797616 n le lt (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 25000 in
private theorem cover_ten_million_002 (n : ℕ) (le : 1645869 ≤ n) (lt : n < 2568378) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=24*n+19
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  exact window_sums 287 1754 9 106734 1029243 n le lt (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 25000 in
private theorem cover_ten_million_003 (n : ℕ) (le : 2568378 ≤ n) (lt : n < 3661789) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=24*n+19
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  exact window_sums 312 2194 9 160463 1253874 n le lt (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 25000 in
private theorem cover_ten_million_004 (n : ℕ) (le : 3661789 ≤ n) (lt : n < 5016136) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=24*n+19
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  exact window_sums 336 2655 9 135949 1490296 n le lt (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 25000 in
private theorem cover_ten_million_005 (n : ℕ) (le : 5016136 ≤ n) (lt : n < 6451310) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=24*n+19
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  exact window_sums 356 3080 9 271396 1706570 n le lt (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 25000 in
private theorem cover_ten_million_006 (n : ℕ) (le : 6451310 ≤ n) (lt : n < 8154138) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=24*n+19
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  exact window_sums 377 3526 9 233209 1936037 n le lt (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 25000 in
private theorem cover_ten_million_007 (n : ℕ) (le : 8154138 ≤ n) (lt : n < 10000001) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=24*n+19
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  exact window_sums 396 3960 9 311358 2157221 n le lt (by decide +kernel)

private theorem ten_million_region (n : ℕ) (h : 1000000 < n) (u : n ≤ 10000000) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=24*n+19
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  by_cases t3 : n < 3661789
  · by_cases t1 : n < 1645869
    · exact cover_ten_million_001 n (by omega) (by omega)
    by_cases t2 : n < 2568378
    · exact cover_ten_million_002 n (by omega) (by omega)
    exact cover_ten_million_003 n (by omega) (by omega)
  by_cases t5 : n < 6451310
  · by_cases t4 : n < 5016136
    · exact cover_ten_million_004 n (by omega) (by omega)
    exact cover_ten_million_005 n (by omega) (by omega)
  by_cases t6 : n < 8154138
  · exact cover_ten_million_006 n (by omega) (by omega)
  exact cover_ten_million_007 n (by omega) (by omega)

/-- At least two distinct ordered triples in the required box. -/
theorem first_ten_million (n : ℕ) (h : 35 < n) (u : n ≤ 10000000) : 1 < a n := by
  by_cases l : n ≤ 1000000
  · exact first_million n h l
  exact count_points n (ten_million_region n (by omega) u)

private theorem positive_window (n : ℕ) (h : 208 < n) (u : n≤10000000) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=24*n+19
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  by_cases l : n ≤ 1000000
  · exact million_mask n (by omega) l (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  exact ten_million_region n (by omega) u

/-- For a cofactor beyond the nine small exceptions, use positive
last coordinates and scale. For smaller cofactors, the preceding
interval and large multipliers overlap. -/
theorem bounded_cofactor
    (n c m : ℕ) (hn : 35 < n)
    (hc : c ≤ 240000019) (heq : m*m*c = 24*n+19) : 1 < a n := by
  by_cases low : n≤10000000
  · exact first_ten_million n hn low
  by_cases high : 13 ≤ m
  · exact large_multiplier n m high ⟨c,by rw [pow_two,heq]⟩
  have above : 5011 < c := by
    by_contra h
    have mul : m*m*c ≤ 12*12*5011 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  have res : m*m*c%24=19 := by omega
  have r := base_residue m c res
  obtain ⟨ho,hu⟩ := divisor_ok res m ⟨m*c,Nat.mul_assoc ..⟩
  apply count_points
  rw [← heq]
  apply scale_points c m (by omega) ho hu
  have pts := positive_window (c/24) (by omega) (by omega)
  rw [show 24*(c/24)+19=c by omega] at pts
  exact pts

/-! ## One splitting prime and a nontrivial square -/

/- Three regions suffice for the multiplier eleven outside
the narrow cone given by 3x < y and 24s+5x<5y. -/
private theorem lift_eleven (N : ℕ) (hn : N%24=19)
    (s x y : ℤ) (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 < y)
    (h3 : x%3=0) (he : 11^2*(3*s^2+x^2+y^2)=(N:ℤ))
    (wide : y ≤ 3*x ∨ 5*y ≤ 24*s+5*x) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  obtain ⟨os,xe,ye,xy⟩ := seed_congruences s x y (by norm_num at he; omega)
  have turn := direct_pair N hn s x y 11 h3 he
  by_cases hi : 13*x+5*y ≤ 12*s
  · exact turn 1 (-6) 2 18 2 3 6 (-3) (-10)
      5 (-4) 4 12 8 3 12 (-3) (-8) (by decide +kernel)
      (by omega) (by omega) (by omega)
  by_cases mid : 5*y ≤ 24*s+5*x
  · exact turn 1 (-2) 6 6 10 3 18 (-3) (-2)
      5 (-4) 4 12 8 3 12 (-3) (-8) (by decide +kernel)
      (by omega) (by omega) (by omega)
  exact turn 1 (-2) 6 6 10 3 18 (-3) (-2)
    1 2 (-6) (-6) 10 3 18 3 2 (by decide +kernel)
    (by omega) (by omega) (by omega)

/- A nonempty set closed under the two integral motions with
first coordinates (s+4x)/7 and (s-4x)/7 admits repeated division
by seven. Here the minus sign is supplied by symmetry in x. -/
private theorem seven_descent (D : ℤ → ℤ → Prop)
    (sym : ∀ s x : ℤ, D s x → D s (-x))
    (step : ∀ s x : ℤ, D s x → ∃ t u, D t u ∧ 7*t=s+4*x ∧ 7*u=12*s-x)
    (s x : ℤ) (h : D s x) : s=0 := by
  induction n : s.natAbs using Nat.strongRecOn generalizing D s x with
  | ind n ih =>
    by_cases z : s=0
    · exact z
    have div (s x : ℤ) (hd : D s x) : (7:ℤ)∣s ∧ (7:ℤ)∣x := by
      obtain ⟨_,_,_,h₁,_⟩ := step _ _ hd
      obtain ⟨_,_,_,h₂,_⟩ := step _ _ (sym _ _ hd)
      omega
    let E := fun a b : ℤ => D (7*a) (7*b)
    have sy : ∀ a b : ℤ, E a b → E a (-b) := by
      intro a b hx
      unfold E
      rw [mul_neg]
      exact sym _ _ hx
    have st : ∀ a b : ℤ, E a b → ∃ t u, E t u ∧ 7*t=a+4*b ∧ 7*u=12*a-b := by
      intro a b hx
      obtain ⟨t,u,w,ht,hu⟩ := step (7*a) (7*b) hx
      obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := div _ _ w
      exact ⟨i,j,w,by omega,by omega⟩
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := div s x h
    have := ih a.natAbs (by omega) E sy st a b h rfl
    omega

/- Four rotations move a point out of the cone. Signs of any
coordinate may be changed before applying them. -/
set_option maxHeartbeats 1300000 in
private theorem narrow_lines (N : ℤ)
    (small : ∀ s x y : ℤ, x%3=0 → 3*s^2+x^2+y^2=N →
      3*x.natAbs < y.natAbs ∧ 4*s.natAbs < y.natAbs)
    (s x y : ℤ) (h3 : x%3=0) (eq : 3*s^2+x^2+y^2=N) :
    ¬5 ∣ s+2*x-2*y ∧ ¬5 ∣ 4*x-3*y ∧ ¬7 ∣ 5*s-2*x-2*y ∧ ¬7 ∣ s+4*y := by
  obtain ⟨h₁,h₂⟩ := small s x y h3 eq
  refine ⟨?_,?_,?_,?_⟩
  · intro hd
    obtain ⟨t,ht⟩ := hd
    obtain ⟨u,hu⟩ : (5:ℤ) ∣ 6*s+2*x+3*y := by omega
    obtain ⟨v,hv⟩ : (5:ℤ) ∣ 6*s-3*x-2*y := by omega
    have he : 3*t^2+u^2+v^2=N := by
      linarith only [eq,congrArg (fun a : ℤ => a^2) ht,congrArg (fun a : ℤ => a^2) hu,
        congrArg (fun a : ℤ => a^2) hv]
    obtain ⟨m,n⟩ := small t u v (by omega) he
    clear * - h₁ h₂ ht hu hv m n
    omega
  · intro hd
    obtain ⟨u,hu⟩ := hd
    obtain ⟨v,hv⟩ : (5:ℤ) ∣ 3*x+4*y := by omega
    have he : 3*s^2+u^2+v^2=N := by
      linarith only [eq,congrArg (fun a : ℤ => a^2) hu,congrArg (fun a : ℤ => a^2) hv]
    have m := (small s u v (by omega) he).1
    clear * - h₁ hu hv m
    omega
  · intro hd
    obtain ⟨t,ht⟩ := hd
    obtain ⟨u,hu⟩ : (7:ℤ) ∣ 6*s-x+6*y := by omega
    obtain ⟨v,hv⟩ : (7:ℤ) ∣ 6*s+6*x-y := by omega
    have he : 3*t^2+u^2+v^2=N := by
      linarith only [eq,congrArg (fun a : ℤ => a^2) ht,congrArg (fun a : ℤ => a^2) hu,
        congrArg (fun a : ℤ => a^2) hv]
    obtain ⟨m,n⟩ := small t u v (by omega) he
    clear * - h₁ h₂ ht hu hv m n
    omega
  · intro hd
    obtain ⟨t,ht⟩ := hd
    obtain ⟨v,hv⟩ : (7:ℤ) ∣ 12*s-y := by omega
    have he : 3*t^2+x^2+v^2=N := by
      linarith only [eq,congrArg (fun a : ℤ => a^2) ht,congrArg (fun a : ℤ => a^2) hv]
    have n := (small t x v h3 he).2
    clear * - h₂ ht hv n
    omega

/- If none of the lines at five applies, −3N is a nonsquare.
Include the ramified case in this test. -/
set_option synthInstance.maxSize 2000 in
private theorem no_five (s x y : ℤ)
    (a : ¬5 ∣ s+2*x-2*y) (b : ¬5 ∣ s-2*x-2*y)
    (c : ¬5 ∣ s+2*x+2*y) (d : ¬5 ∣ s-2*x+2*y)
    (e : ¬5 ∣ 4*x-3*y) (f : ¬5 ∣ 4*x+3*y) :
    (3*s^2+x^2+y^2)%5=1 ∨ (3*s^2+x^2+y^2)%5=4 := by
  let P := fun s x y : ℤ =>
    ¬5 ∣ s+2*x-2*y ∧ ¬5 ∣ s-2*x-2*y ∧ ¬5 ∣ s+2*x+2*y ∧
    ¬5 ∣ s-2*x+2*y ∧ ¬5 ∣ 4*x-3*y ∧ ¬5 ∣ 4*x+3*y
  have cert : ∀ i j k : Fin 5,
      let s := (i.val:ℤ)
      let x := (j.val:ℤ)
      let y := (k.val:ℤ)
      let t := 3*s^2+x^2+y^2
      P s x y → t%5=1 ∨ t%5=4 := by
    dsimp only [P]
    decide +kernel
  let g (z : ℤ) : Fin 5 := ⟨(z%5).toNat,by clear * - z; omega⟩
  have m (z : ℤ) : ((g z).val:ℤ)=z%5 := by dsimp [g]; clear * - z; omega
  have h := cert (g s) (g x) (g y)
  dsimp only at h
  rw [m,m,m,reduce_total] at h
  apply h
  have hp : P s x y := ⟨a,b,c,d,e,f⟩
  refine Iff.mpr ?_ hp
  clear * - P s x y
  dsimp only [P]
  repeat' first | apply and_congr | omega

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 850000 in
private theorem residue_narrow (N : ℤ)
    (small : ∀ s x y : ℤ, x%3=0 → 3*s^2+x^2+y^2=N →
      3*x.natAbs < y.natAbs ∧ 4*s.natAbs < y.natAbs)
    (s x y : ℤ) (h3 : x%3=0) (eq : 3*s^2+x^2+y^2=N) :
    (N%5=1 ∨ N%5=4) ∧ ((N%7=1 ∨ N%7=2 ∨ N%7=4) → 7 ∣ s ∧ 7 ∣ x) := by
  obtain ⟨a,e,i,u⟩ := narrow_lines N small s x y h3 eq
  obtain ⟨b,_,j,_⟩ := narrow_lines N small s (-x) y (by omega) (by rw [neg_sq,eq])
  obtain ⟨c,f,k,v⟩ := narrow_lines N small s x (-y) h3 (by rw [neg_sq,eq])
  obtain ⟨d,_,l,_⟩ := narrow_lines N small s (-x) (-y) (by omega) (by rw [neg_sq,neg_sq,eq])
  constructor
  · rw [← eq]
    exact no_five s x y a (by clear * - b; omega) (by clear * - c; omega)
      (by clear * - d; omega) e (by clear * - f; omega)
  intro r
  have ai : ¬7 ∣ s+x+y := by clear * - i; omega
  have aj : ¬7 ∣ s-x+y := by clear * - j; omega
  have ak : ¬7 ∣ s+x-y := by clear * - k; omega
  have al : ¬7 ∣ s-x-y := by clear * - l; omega
  have au : ¬7 ∣ 2*s+y := by clear * - u; omega
  have av : ¬7 ∣ 2*s-y := by clear * - v; omega
  let P := fun s x y : ℤ => ¬7 ∣ s+x+y ∧ ¬7 ∣ s-x+y ∧ ¬7 ∣ s+x-y ∧
    ¬7 ∣ s-x-y ∧ ¬7 ∣ 2*s+y ∧ ¬7 ∣ 2*s-y
  have cert : ∀ i j k : Fin 7,
      let s := (i.val:ℤ)
      let x := (j.val:ℤ)
      let y := (k.val:ℤ)
      let t := 3*s^2+x^2+y^2
      (t%7=1 ∨ t%7=2 ∨ t%7=4) → P s x y → 7 ∣ s ∧ 7 ∣ x := by
    dsimp only [P]
    decide +kernel
  let g (z : ℤ) : Fin 7 := ⟨(z%7).toNat,by clear * - z; omega⟩
  have m (z : ℤ) : ((g z).val:ℤ)=z%7 := by dsimp [g]; clear * - z; omega
  have h := cert (g s) (g x) (g y)
  dsimp only at h
  rw [m,m,m,reduce_total,eq] at h
  have hp : P s x y := ⟨ai,aj,ak,al,au,av⟩
  have w : P (s%7) (x%7) (y%7) := by
    refine Iff.mpr ?_ hp
    clear * - P s x y
    dsimp only [P]
    repeat' first | apply and_congr | omega
  have z := h r w
  clear * - z
  omega

/- The scalar image and a second image also work on the plane
x=3y as soon as y≤6s. -/
private theorem five_above (N : ℕ) (hn : N%24=19)
    (s x y : ℤ) (hs : 0 < s) (hx : 0 < x) (hy : 0 < y)
    (h3 : x%3=0) (wide : x≠3*y ∨ y≤6*s) (he : 5^2*(3*s^2+x^2+y^2)=(N:ℤ)) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  by_cases z : x=3*y
  · obtain ⟨os,_,ey,_⟩ := seed_congruences s x y (by norm_num at he; omega)
    exact direct_pair N hn s x y 5 h3 he 5 0 0 0 5 0 0 0 5
      1 2 (-2) 6 2 3 6 (-3) (-2) (by decide +kernel)
      (by omega) (by omega) (by omega)
  exact lift_five N hn s x y hs hx hy h3 z he

private theorem positive_coords (N : ℕ) (r : N%24=19)
    (s x y : ℤ) (h3 : x%3=0) (q : 3*s^2+x^2+y^2=(N:ℤ)) :
    0<(s.natAbs:ℤ) ∧ 0<(y.natAbs:ℤ) ∧ (x.natAbs:ℤ)%3=0 := by
  have os := (seed_congruences s x y (by omega)).1
  have ny : y ≠ 0 := by
    intro hz
    obtain ⟨w,hw⟩ := Int.dvd_of_emod_eq_zero h3
    have div : (3:ℤ) ∣ (N:ℤ) := by
      refine ⟨s^2+3*w^2,?_⟩
      rw [← q,hz,hw]
      ring
    omega
  omega

private theorem leave_cone (N : ℤ)
    (test : N%5=0 ∨ N%5=2 ∨ N%5=3 ∨ N%7=1 ∨ N%7=2 ∨ N%7=4)
    (s x y : ℤ) (hs : 0 < s) (h3 : x%3=0) (eq : 3*s^2+x^2+y^2=N)
    (small : ∀ s x y : ℤ, x%3=0 → 3*s^2+x^2+y^2=N →
      3*x.natAbs < y.natAbs ∧ 4*s.natAbs < y.natAbs) : False := by
  let D := fun a b : ℤ => b%3=0 ∧ 3*a^2+b^2+y^2=N
  have sym : ∀ a b : ℤ, D a b → D a (-b) := by
    rintro a b ⟨i,j⟩
    exact ⟨by omega,by rw [neg_sq,j]⟩
  have step : ∀ a b : ℤ, D a b → ∃ t u, D t u ∧ 7*t=a+4*b ∧ 7*u=12*a-b := by
    rintro a b ⟨i,j⟩
    have r := residue_narrow N small a b y i j
    obtain ⟨ha,hb⟩ := r.2 (by clear * - r test; omega)
    obtain ⟨t,ht⟩ : (7:ℤ) ∣ a+4*b := by omega
    obtain ⟨u,hu⟩ : (7:ℤ) ∣ 12*a-b := by omega
    refine ⟨t,u,⟨by omega,?_⟩,ht.symm,hu.symm⟩
    linarith only [j,congrArg (fun a : ℤ => a^2) ht,congrArg (fun a : ℤ => a^2) hu]
  exact hs.ne' (seven_descent D sym step s x ⟨h3,eq⟩)

set_option maxHeartbeats 650000 in
/-- For square multiplier eleven it suffices that five ramify
or split, or that seven split. The conditions are imposed on the
cofactor, which can itself have square factors. -/
theorem eleven_factor
    (n c : ℕ) (he : 121*c=24*n+19)
    (test : c%5=0 ∨ c%5=2 ∨ c%5=3 ∨ c%7=1 ∨ c%7=2 ∨ c%7=4) : 1 < a n := by
  have r : c%24=19 := by clear * - he; omega
  obtain ⟨s,x,y,hs,_,_,h3,_,eq⟩ := signed_ternary c r
  by_contra bad
  refine leave_cone (c:ℤ) (by clear * - test; omega) s x y hs h3 eq ?_
  clear * - he r bad
  intro t u v k z
  by_contra far
  apply bad
  obtain ⟨ht,hv,hu⟩ := positive_coords c r t u v k z
  have tot : (11:ℤ)^2*(3*(t.natAbs:ℤ)^2+(u.natAbs:ℤ)^2+(v.natAbs:ℤ)^2)=((24*n+19:ℕ):ℤ) := by
    rw [Int.natAbs_sq,Int.natAbs_sq,Int.natAbs_sq,z,← he]
    push_cast
    ring
  apply count_points
  exact lift_eleven _ (by clear * - n; omega) _ _ _ ht (by omega) hv hu tot
    (by clear * - far; omega)

/- Removing a square preserves each splitting condition separately. -/
private theorem descend_split (m c : ℕ) :
    ((m*m*c%5=2 ∨ m*m*c%5=3) → (c%5=2 ∨ c%5=3)) ∧
    ((m*m*c%7=1 ∨ m*m*c%7=2 ∨ m*m*c%7=4) → (c%7=1 ∨ c%7=2 ∨ c%7=4)) := by
  have e (p : ℕ) : (m%p*(m%p)*(c%p))%p=m*m*c%p := by
    rw [Nat.mul_mod (m%p*(m%p)),Nat.mod_mod,← Nat.mul_mod m m p,← Nat.mul_mod]
  constructor
  · intro h
    have t : ∀ i j : Fin 5, (i.val*i.val*j.val%5=2 ∨ i.val*i.val*j.val%5=3) →
        j.val=2 ∨ j.val=3 := by decide +kernel
    exact t ⟨m%5,by omega⟩ ⟨c%5,by omega⟩ (by dsimp; rw [e]; exact h)
  · intro g
    have t : ∀ i j : Fin 7, (i.val*i.val*j.val%7=1 ∨ i.val*i.val*j.val%7=2 ∨ i.val*i.val*j.val%7=4) →
        j.val=1 ∨ j.val=2 ∨ j.val=4 := by decide +kernel
    exact t ⟨m%7,by omega⟩ ⟨c%7,by omega⟩ (by dsimp; rw [e]; exact g)

/-! ## Two starting points and any nontrivial square factor -/

/- Keeping the last coordinate in the collision test turns the
separation of two images into a linear calculation. -/
private theorem separate_pair (N : ℕ) (hn : N%24=19) (s x y t u v : ℤ)
    (hs : 3*s^2+x^2+y^2=(N:ℤ)) (ht : 3*t^2+u^2+v^2=(N:ℤ))
    (hx : x%3=0) (hu : u%3=0)
    (h : -x ≤ y ∧ y ≤ x) (k : -u ≤ v ∧ v ≤ u)
    (diff : (s=t ∨ s= -t) → x=u → (y=v ∨ y= -v) → False) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  apply angle_pair N hn s x y t u v hs ht hx hu h k
  by_contra e
  have hst : s=t ∨ s= -t := by omega
  have hxu : x=u := by omega
  have eq : s^2=t^2 := by rcases hst with rfl | rfl <;> ring
  apply diff hst hxu
  have zero : (y-v)*(y+v)=0 := by
    rw [hxu,eq] at hs
    linarith only [hs,ht]
  rcases mul_eq_zero.mp zero with z|z <;> omega

private theorem two_five (N : ℕ) (hn : N%24=19)
    (s x y t u v : ℤ) (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 < y) (h3 : x%3=0)
    (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 < v) (k3 : u%3=0) (diff : s≠t ∨ x≠u)
    (he : 5^2*(3*s^2+x^2+y^2)=(N:ℤ)) (hf : 5^2*(3*t^2+u^2+v^2)=(N:ℤ)) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  by_cases a : 0 < x ∧ (x≠3*y ∨ y≤6*s)
  · exact five_above N hn s x y hs a.1 hy h3 a.2 he
  by_cases b : 0 < u ∧ (u≠3*v ∨ v≤6*t)
  · exact five_above N hn t u v ht b.1 hv k3 b.2 hf
  have left : x=0 ∨ (x=3*y ∧ 6*s < y) := by omega
  have right : u=0 ∨ (u=3*v ∧ 6*t < v) := by omega
  clear a b
  rcases left with rfl | ⟨rfl,ly⟩ <;> rcases right with rfl | ⟨rfl,rv⟩
  · exact separate_pair N hn (s-2*y) (6*s+3*y) (6*s-2*y) (t-2*v) (6*t+3*v) (6*t-2*v)
      (by linarith only [he]) (by linarith only [hf]) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · exact separate_pair N hn (s-2*y) (6*s+3*y) (6*s-2*y) (5*t) (15*v) (5*v)
      (by linarith only [he]) (by linarith only [hf]) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · exact separate_pair N hn (5*s) (15*y) (5*y) (t-2*v) (6*t+3*v) (6*t-2*v)
      (by linarith only [he]) (by linarith only [hf]) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  · exact separate_pair N hn (5*s) (15*y) (5*y) (5*t) (15*v) (5*v)
      (by linarith only [he]) (by linarith only [hf]) (by omega) (by omega)
      (by omega) (by omega) (by omega)

private theorem two_seven (N : ℕ) (hn : N%24=19)
    (s x y t u v : ℤ) (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 < y) (h3 : x%3=0)
    (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 < v) (k3 : u%3=0) (diff : s≠t ∨ x≠u)
    (he : 7^2*(3*s^2+x^2+y^2)=(N:ℤ)) (hf : 7^2*(3*t^2+u^2+v^2)=(N:ℤ)) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  by_cases a : 0 < x
  · exact lift_seven N hn s x y hs a hy h3 he
  by_cases b : 0 < u
  · exact lift_seven N hn t u v ht b hv k3 hf
  rw [show x=0 by omega] at he
  rw [show u=0 by omega] at hf
  exact separate_pair N hn (5*s-2*y) (6*s+6*y) (6*s-y) (5*t-2*v) (6*t+6*v) (6*t-v)
    (by linarith only [he]) (by linarith only [hf]) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/- In the two narrow cones the same rotation works. A collision
forces all three image coordinates to be divisible by eleven.
Removing this factor puts a seed in the wide region. -/
set_option maxHeartbeats 1200000 in
private theorem two_eleven (N : ℕ) (hn : N%24=19)
    (s x y t u v : ℤ) (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 < y) (h3 : x%3=0)
    (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 < v) (k3 : u%3=0) (diff : s≠t ∨ x≠u)
    (he : 11^2*(3*s^2+x^2+y^2)=(N:ℤ)) (hf : 11^2*(3*t^2+u^2+v^2)=(N:ℤ)) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  by_cases h : y ≤ 3*x ∨ 5*y ≤ 24*s+5*x
  · exact lift_eleven N hn s x y hs hx hy h3 he h
  by_cases k : v ≤ 3*u ∨ 5*v ≤ 24*t+5*u
  · exact lift_eleven N hn t u v ht hu hv k3 hf k
  have first : 3*(s-2*x+6*y)^2+(6*s+10*x+3*y)^2+(18*s-3*x-2*y)^2=(N:ℤ) := by
    linarith only [he]
  have second : 3*(t-2*u+6*v)^2+(6*t+10*u+3*v)^2+(18*t-3*u-2*v)^2=(N:ℤ) := by
    linarith only [hf]
  have sy : 3*x < y := by clear * - h; omega
  have tv : 3*u < v := by clear * - k; omega
  have bd : -(6*s+10*x+3*y) ≤ 18*s-3*x-2*y ∧ 18*s-3*x-2*y ≤ 6*s+10*x+3*y :=
    by clear * - hs hx hy h; omega
  have bn : -(6*t+10*u+3*v) ≤ 18*t-3*u-2*v ∧ 18*t-3*u-2*v ≤ 6*t+10*u+3*v :=
    by clear * - ht hu hv k; omega
  have sb : 0 < s-2*x+6*y := by clear * - hs hx sy; omega
  have tb : 0 < t-2*u+6*v := by clear * - ht hu tv; omega
  have u3 : (6*s+10*x+3*y)%3=0 := by clear * - h3; omega
  have v3 : (6*t+10*u+3*v)%3=0 := by clear * - k3; omega
  by_cases e : s-2*x+6*y=t-2*u+6*v ∧ 6*s+10*x+3*y=6*t+10*u+3*v ∧
      18*s-3*x-2*y= -(18*t-3*u-2*v)
  · obtain ⟨w,hw⟩ : (11:ℤ) ∣ 18*s-3*x-2*y := by
      refine ⟨11*(s-t)-(18*s-3*x-2*y),?_⟩
      linarith only [e.1,e.2.1,e.2.2]
    obtain ⟨a,ha⟩ : (11:ℤ) ∣ s-2*x+6*y := by
      exact ⟨5*s-x-3*w,by linarith only [hw]⟩
    obtain ⟨b,hb⟩ : (11:ℤ) ∣ 6*s+10*x+3*y := by
      exact ⟨2*x-3*y+6*a,by linarith only [ha]⟩
    have neq : w≠0 := by
      intro zw
      have st : s=t := by linarith only [e.1,e.2.1,e.2.2,hw,zw]
      have xu : x=u := by linarith only [e.1,e.2.1,st]
      exact diff.elim (fun f => f st) (fun f => f xu)
    have eq : 11^2*(3*a^2+b^2+(w.natAbs:ℤ)^2)=(N:ℤ) := by
      rw [ha,hb,hw] at first
      rw [Int.natAbs_sq]
      linarith only [first]
    rw [hb] at u3
    rw [hb,hw] at bd
    rw [ha] at sb
    exact lift_eleven N hn a b (w.natAbs:ℤ) (by clear * - sb; omega)
      (by clear * - bd; omega) (by clear * - neq; omega)
      (by clear * - u3; omega) eq (.inl (by clear * - bd; omega))
  exact separate_pair N hn _ _ _ _ _ _ first second
    u3 v3 bd bn (by
      intro fs fu fv
      have st : s-2*x+6*y=t-2*u+6*v := by clear * - fs sb tb; omega
      rcases fv with f|f
      · have est : s=t := by linarith only [st,fu,f]
        have exu : x=u := by linarith only [st,fu,f]
        exact diff.elim (fun g => g est) (fun g => g exu)
      exact e ⟨st,fu,f⟩)

/-- Any two different normalized starting points suffice in
the presence of a nontrivial square factor. -/
theorem two_seed_multiplier
    (n m c : ℕ) (hm : 1 < m) (he : m*m*c=24*n+19)
    (s x y t u v : ℤ) (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 < y) (h3 : x%3=0)
    (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 < v) (k3 : u%3=0) (diff : s≠t ∨ x≠u)
    (q : 3*s^2+x^2+y^2=(c:ℤ)) (r : 3*t^2+u^2+v^2=(c:ℤ)) : 1 < a n := by
  by_cases large : 13 ≤ m
  · exact large_multiplier n m large ⟨c,by rw [pow_two,he]⟩
  have h := divisor_ok (N:=m*m*c) (by rw [he]; omega) m ⟨m*c,Nat.mul_assoc ..⟩
  have eq : (m:ℤ)^2*(3*s^2+x^2+y^2)=((24*n+19:ℕ):ℤ) := by
    rw [q,← he,pow_two,Nat.cast_mul,Nat.cast_mul]
  have er : (m:ℤ)^2*(3*t^2+u^2+v^2)=((24*n+19:ℕ):ℤ) := by rw [r,← q,eq]
  have hn : (24*n+19)%24=19 := by omega
  apply count_points
  rcases (show m=5 ∨ m=7 ∨ m=11 by clear * - hm h large; omega) with rfl|rfl|rfl
  · exact two_five _ hn s x y t u v hs hx hy h3 ht hu hv k3 diff eq er
  · exact two_seven _ hn s x y t u v hs hx hy h3 ht hu hv k3 diff eq er
  · exact two_eleven _ hn s x y t u v hs hx hy h3 ht hu hv k3 diff eq er

/- If a seed is the only one after normalization, every point on
the level agrees with it up to signs and one possible interchange. -/
private theorem only_seed (N : ℕ) (hn : N%24=19) (s x y : ℤ)
    (en : 3*s^2+x^2+y^2=(N:ℤ))
    (unique : ∀ t u v : ℤ, 0 < t → 0 ≤ u → 0 < v → u%3=0 →
      3*t^2+u^2+v^2=(N:ℤ) → t=s ∧ u=x)
    (t u v : ℤ) (e : 3*t^2+u^2+v^2=(N:ℤ)) :
    (t=s ∨ t= -s) ∧ (u=x ∨ u= -x ∨ u=y ∨ u= -y) := by
  have go (a b : ℤ) (g : a%3=0) (q : 3*t^2+a^2+b^2=(N:ℤ)) :
      (t=s ∨ t= -s) ∧ (a=x ∨ a= -x) ∧ (b=y ∨ b= -y) := by
    obtain ⟨ht,hb,ha⟩ := positive_coords N hn t a b g q
    obtain ⟨f,k⟩ := unique t.natAbs a.natAbs b.natAbs ht (by omega) hb ha
      (by rwa [Int.natAbs_sq,Int.natAbs_sq,Int.natAbs_sq])
    have m : (b-y)*(b+y)=0 := by
      rw [← f,← k,Int.natAbs_sq,Int.natAbs_sq] at en
      linarith only [q,en]
    rcases mul_eq_zero.mp m with z|z <;> omega
  have hu := square_three u
  have hv := square_three v
  rcases (show u%3=0 ∨ v%3=0 by omega) with z|z
  · obtain ⟨f,h,_⟩ := go u v z e
    exact ⟨f,h.elim Or.inl (fun a => Or.inr (Or.inl a))⟩
  obtain ⟨f,_,h⟩ := go v u z (by linarith only [e])
  exact ⟨f,.inr (.inr h)⟩

/-! ## A quaternion in a prescribed direction -/

/- A direction on the conic u²+v²=−3 modulo p can be lifted to
a quaternion of norm p. Work first in the larger order with norm
a²+ac+c²+b²+bd+d², using nearest remainders in each variable pair. -/
private theorem close_pair (a c m : ℤ) (hm : 0 < m) :
    ∃ x z : ℤ, 16*((a-m*x)^2+(a-m*x)*(c-m*z)+(c-m*z)^2) ≤ 7*m^2 := by
  obtain ⟨z,z₁,z₂⟩ := nearest c m hm
  obtain ⟨x,x₁,x₂⟩ := nearest (2*a+c-m*z) (2*m) (by omega)
  let r := 2*a+c-m*z-2*m*x
  have lo : 0 ≤ m+r := by unfold r; omega
  have hi : 0 ≤ m-r := by unfold r; omega
  have h : 0 ≤ (m+r)*(m-r) := mul_nonneg lo hi
  have h' : 0 ≤ (m+2*(c-m*z))*(m-2*(c-m*z)) := mul_nonneg (by omega) (by omega)
  refine ⟨x,z,?_⟩
  unfold r at h
  linarith only [h,h']

private theorem positive_pair (a c : ℤ) :
    0 ≤ a^2+a*c+c^2 ∧ (a^2+a*c+c^2=0 → a=0 ∧ c=0) := by
  have ha := sq_nonneg a
  have hc := sq_nonneg c
  have h := sq_nonneg (a+c)
  refine ⟨by linarith only [ha,hc,h],fun e => ⟨?_,?_⟩⟩ <;>
    apply sq_eq_zero_iff.mp <;> linarith only [ha,hc,h,e]

private theorem direction_closed {F : Type} [Field F] (u v a b c d x y z w : F)
    (two : (2:F)≠0) (hn : u^2+v^2= -3)
    (ha : 2*a+c=u*c-v*d) (hb : 2*b+d=v*c+u*d) :
    let e := a*x+a*z+z*c+b*y+b*w+w*d
    let f := b*x-a*y+w*c-z*d
    let g := x*c+y*d-a*z-b*w
    let h := x*d-y*c+b*z-a*w+z*d-c*w
    2*e+g=u*g-v*h ∧ 2*f+h=v*g+u*h := by
  dsimp only
  constructor <;> apply mul_left_cancel₀ two
  · linear_combination (2*x+z+z*u-w*v)*ha + (2*y+w+z*v+w*u)*hb + (z*c+w*d)*hn
  · linear_combination (-(2*y+w)+z*v+w*u)*ha + (2*x+z-z*u+w*v)*hb + (w*c-z*d)*hn

private theorem direction_divides (p : ℕ) (hp : p.Prime) (u v : ZMod p)
    (two : (2:ZMod p)≠0) (hn : u^2+v^2= -3) (a b c d : ℤ)
    (ha : 2*(a:ZMod p)+c=u*c-v*d) (hb : 2*(b:ZMod p)+d=v*c+u*d) :
    (p:ℤ) ∣ a^2+a*c+c^2+(b^2+b*d+d^2) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  apply mul_left_cancel₀ (pow_ne_zero 2 two)
  rw [mul_zero]
  calc
    _ = (2*(a:ZMod p)+c)^2+(2*(b:ZMod p)+d)^2+3*((c:ZMod p)^2+(d:ZMod p)^2) := by ring
    _ = (u^2+v^2+3)*((c:ZMod p)^2+(d:ZMod p)^2) := by rw [ha,hb]; ring
    _ = 0 := by rw [hn]; ring

set_option maxHeartbeats 1000000 in
private theorem direction_norm (p m a b c d x y z w : ℤ)
    (norm : a^2+a*c+c^2+(b^2+b*d+d^2)=p*m) :
    let e := a*x+a*z+z*c+b*y+b*w+w*d
    let f := b*x-a*y+w*c-z*d
    let g := x*c+y*d-a*z-b*w
    let h := x*d-y*c+b*z-a*w+z*d-c*w
    m*((p-e)^2+(p-e)*(-g)+(-g)^2+((-f)^2+(-f)*(-h)+(-h)^2)) =
      p*((a-m*x)^2+(a-m*x)*(c-m*z)+(c-m*z)^2+
         ((b-m*y)^2+(b-m*y)*(d-m*w)+(d-m*w)^2)) := by
  dsimp only
  linear_combination (m*(x^2+x*z+z^2+(y^2+y*w+w^2))-p)*norm

private theorem positive_remainder (p : ℕ) (hp : p.Prime) (m a b c d x y z w : ℤ)
    (lo : 1 < m) (hi : m<(p:ℤ))
    (norm : a^2+a*c+c^2+(b^2+b*d+d^2)=(p:ℤ)*m) :
    0 < (a-m*x)^2+(a-m*x)*(c-m*z)+(c-m*z)^2+
        ((b-m*y)^2+(b-m*y)*(d-m*w)+(d-m*w)^2) := by
  obtain ⟨l,f⟩ := positive_pair (a-m*x) (c-m*z)
  obtain ⟨r,g⟩ := positive_pair (b-m*y) (d-m*w)
  by_contra h
  obtain ⟨e₁,e₂⟩ := f (by omega)
  obtain ⟨e₃,e₄⟩ := g (by omega)
  rw [sub_eq_zero.mp e₁,sub_eq_zero.mp e₂,sub_eq_zero.mp e₃,sub_eq_zero.mp e₄] at norm
  have dv : m.toNat ∣ p := by
    rw [← Int.natCast_dvd_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ m)]
    refine ⟨x^2+x*z+z^2+(y^2+y*w+w^2),?_⟩
    apply mul_right_cancel₀ (by omega : m≠0)
    rw [← norm]
    ring
  have := (Nat.dvd_prime hp).mp dv
  omega

set_option maxHeartbeats 1100000 in
private theorem descend_direction (p : ℕ) (hp : p.Prime) (u v : ZMod p)
    (two : (2:ZMod p)≠0) (hn : u^2+v^2= -3) (limit : ℕ) :
    ∀ m a b c d : ℤ, m ≤ (limit:ℤ) → 0 < m → m<(p:ℤ) →
      a^2+a*c+c^2+(b^2+b*d+d^2)=(p:ℤ)*m →
      2*(a:ZMod p)+c=u*c-v*d → 2*(b:ZMod p)+d=v*c+u*d →
      ∃ A B C D : ℤ, A^2+A*C+C^2+(B^2+B*D+D^2)=(p:ℤ) ∧
        2*(A:ZMod p)+C=u*C-v*D ∧ 2*(B:ZMod p)+D=v*C+u*D := by
  have : Fact p.Prime := ⟨hp⟩
  induction limit with
  | zero => intros; omega
  | succ k ih =>
    intro m a b c d le lo hi n ha hb
    by_cases done : m=1
    · rw [done,mul_one] at n
      exact ⟨a,b,c,d,n,ha,hb⟩
    obtain ⟨x,z,xz⟩ := close_pair a c m lo
    obtain ⟨y,w,yw⟩ := close_pair b d m lo
    let e := a*x+a*z+z*c+b*y+b*w+w*d
    let f := b*x-a*y+w*c-z*d
    let g := x*c+y*d-a*z-b*w
    let h := x*d-y*c+b*z-a*w+z*d-c*w
    have rel : 2*(e:ZMod p)+g=u*g-v*h ∧ 2*(f:ZMod p)+h=v*g+u*h := by
      unfold e f g h
      push_cast
      exact direction_closed u v a b c d x y z w two hn ha hb
    have eq : 2*((p-e:ℤ):ZMod p)+(-g:ℤ)=u*(-g:ℤ)-v*(-h:ℤ) ∧
        2*((-f:ℤ):ZMod p)+(-h:ℤ)=v*(-g:ℤ)+u*(-h:ℤ) := by
      push_cast
      rw [ZMod.natCast_self]
      constructor
      · linear_combination -rel.1
      · linear_combination -rel.2
    obtain ⟨t,ht⟩ := direction_divides p hp u v two hn (p-e) (-f) (-g) (-h) eq.1 eq.2
    have val : m*t=(a-m*x)^2+(a-m*x)*(c-m*z)+(c-m*z)^2+
        ((b-m*y)^2+(b-m*y)*(d-m*w)+(d-m*w)^2) := by
      apply mul_left_cancel₀ (by omega : (p:ℤ)≠0)
      rw [mul_left_comm,← ht]
      exact direction_norm p m a b c d x y z w n
    have pos : 0 < t := by
      have r := positive_remainder p hp m a b c d x y z w (by omega) hi n
      rw [← val] at r
      exact pos_of_mul_pos_right r lo.le
    have lt : t < m := by
      apply lt_of_mul_lt_mul_left _ lo.le
      rw [val]
      linarith only [xz,yw,sq_pos_of_pos lo]
    exact ih t (p-e) (-f) (-g) (-h) (by omega) pos (by omega) ht eq.1 eq.2

/- One of three unit multiples has even last two coordinates
and thus belongs to the original order. -/
private theorem unit_parity (a b c d : ℤ)
    (h : (a^2+a*c+c^2+(b^2+b*d+d^2))%2=1) :
    (c%2=0 ∧ d%2=0) ∨ (a%2=0 ∧ (b+d)%2=0) ∨ ((a+c)%2=0 ∧ b%2=0) := by
  have pair (x y : ℤ) :
      (x^2+x*y+y^2)%2 = if x%2=0 ∧ y%2=0 then 0 else 1 := by
    rw [pow_two,pow_two,Int.add_emod,Int.add_emod (x*x),Int.mul_emod x x,
        Int.mul_emod x y,Int.mul_emod y y]
    rcases (show x%2=0 ∨ x%2=1 by omega) with e|e <;>
      rcases (show y%2=0 ∨ y%2=1 by omega) with f|f <;> rw [e,f] <;> decide
  have e := pair a c
  have f := pair b d
  split_ifs at e f <;> omega

set_option maxHeartbeats 800000 in
private theorem integral_direction (p : ℕ) (hp : p.Prime) (odd : p%2=1) (u v : ZMod p)
    (two : (2:ZMod p)≠0) (hn : u^2+v^2= -3) (a b c d : ℤ)
    (n : a^2+a*c+c^2+(b^2+b*d+d^2)=(p:ℤ))
    (ha : 2*(a:ZMod p)+c=u*c-v*d) (hb : 2*(b:ZMod p)+d=v*c+u*d) :
    ∃ A B C D : ℤ, A^2+B^2+3*C^2+3*D^2=(p:ℤ) ∧
      (A:ZMod p)=u*C-v*D ∧ (B:ZMod p)=v*C+u*D := by
  have : Fact p.Prime := ⟨hp⟩
  have finish (i j k l : ℤ) (hk : k%2=0) (hl : l%2=0)
      (norm : i^2+i*k+k^2+(j^2+j*l+l^2)=(p:ℤ))
      (e : 2*(i:ZMod p)+k=u*k-v*l ∧ 2*(j:ZMod p)+l=v*k+u*l) :
      ∃ A B C D : ℤ, A^2+B^2+3*C^2+3*D^2=(p:ℤ) ∧
        (A:ZMod p)=u*C-v*D ∧ (B:ZMod p)=v*C+u*D := by
    obtain ⟨C,rfl⟩ := Int.dvd_of_emod_eq_zero hk
    obtain ⟨D,rfl⟩ := Int.dvd_of_emod_eq_zero hl
    push_cast at e
    refine ⟨i+C,j+D,C,D,by rw [← norm]; ring,?_,?_⟩ <;> push_cast <;>
      apply mul_left_cancel₀ two
    · linear_combination e.1
    · linear_combination e.2
  have h := unit_parity a b c d (by rw [n]; omega)
  rcases h with h|h|h
  · exact finish a b c d h.1 h.2 n ⟨ha,hb⟩
  · apply finish (a+c) (-d) (-a) (b+d) (by omega) h.2 (by rw [← n]; ring)
    push_cast
    simpa only [mul_zero,mul_one,zero_mul,one_mul,add_zero,zero_add,zero_sub,sub_zero]
      using direction_closed u v a b c d 0 0 1 0 two hn ha hb
  · apply finish (-c) (b+d) (a+c) (-b) h.1 (by omega) (by rw [← n]; ring)
    push_cast
    have e := direction_closed u v a b c d 1 0 (-1) 0 two hn ha hb
    dsimp only at e
    constructor
    · linear_combination e.1
    · linear_combination e.2

private theorem centered_conic_coordinate (p : ℕ) (hp : p.Prime) (u : ZMod p) :
    ∃ a : ℤ, (a:ZMod p)=u ∧ 4*a^2 ≤ (p:ℤ)^2 := by
  have pp := hp.pos
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨x,l,r⟩ := nearest u.val p (by omega)
  refine ⟨(u.val:ℤ)-p*x,?_,?_⟩
  · push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_self,zero_mul,sub_zero]
  · have h : 0 ≤ ((p:ℤ)+2*((u.val:ℤ)-p*x))*((p:ℤ)-2*((u.val:ℤ)-p*x)) :=
      mul_nonneg (by omega) (by omega)
    linarith only [h]

/-- An integral quaternion for a prescribed direction. -/
theorem prescribed_norm (p : ℕ) (hp : p.Prime) (lo : 5 ≤ p)
    (u v : ZMod p) (hn : u^2+v^2= -3) :
    ∃ A B C D : ℤ, A^2+B^2+3*C^2+3*D^2=(p:ℤ) ∧
      (A:ZMod p)=u*C-v*D ∧ (B:ZMod p)=v*C+u*D := by
  have two : (2:ZMod p)≠0 := by
    have h : ((2:ℕ):ZMod p)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact_mod_cast h
  have odd : p%2=1 := by
    have := hp.eq_two_or_odd
    omega
  obtain ⟨a,ha,sa⟩ := centered_conic_coordinate p hp u
  obtain ⟨b,hb,sb⟩ := centered_conic_coordinate p hp v
  have X : 2*((a-1:ℤ):ZMod p)+((2:ℤ):ZMod p)=u*2-v*0 := by push_cast; rw [ha]; ring
  have Y : 2*(b:ZMod p)+((0:ℤ):ZMod p)=v*2+u*0 := by push_cast; rw [hb]; ring
  obtain ⟨m,h⟩ := direction_divides p hp u v two hn (a-1) b 2 0
    (by push_cast at X ⊢; exact X) (by push_cast at Y ⊢; exact Y)
  have mpos : 0 < m := pos_of_mul_pos_right
    (by rw [← h]; nlinarith only [sq_nonneg a,sq_nonneg b]) (by omega : (0:ℤ) ≤ p)
  have small : m < (p:ℤ) := by
    apply lt_of_mul_lt_mul_left _ (by omega : (0:ℤ) ≤ p)
    rw [← h]
    nlinarith only [sa,sb,show (5:ℤ) ≤ p by omega]
  obtain ⟨A,B,C,D,n,e,f⟩ := descend_direction p hp u v two hn p m (a-1) b 2 0
    small.le mpos small h (by push_cast at X ⊢; exact X) (by push_cast at Y ⊢; exact Y)
  exact integral_direction p hp odd u v two hn A B C D n e f

/-! ## Exact equations from returns up to signs and interchange -/

private theorem through_lines {F : Type} [Field F] (s x y l : F)
    (hl : l≠0) (two : (2:F)≠0) (he : l^2= -3*(3*s^2+x^2+y^2))
    (nz : x^2+y^2≠0) :
    ∃ u v w z : F, u^2+v^2= -3 ∧ w^2+z^2= -3 ∧
      v*x+u*y=3*s ∧ z*x+w*y=3*s ∧ (u≠w ∨ v≠z) := by
  have make (a : F) (h : a^2= -3*(3*s^2+x^2+y^2)) :
      ∃ u v : F, u^2+v^2= -3 ∧ v*x+u*y=3*s ∧ u*x-v*y=a := by
    let u := (3*s*y+a*x)/(x^2+y^2)
    let v := (3*s*x-a*y)/(x^2+y^2)
    have e : u*(x^2+y^2)=3*s*y+a*x := div_mul_cancel₀ _ nz
    have f : v*(x^2+y^2)=3*s*x-a*y := div_mul_cancel₀ _ nz
    have i : v*x+u*y=3*s := by
      apply mul_right_cancel₀ nz
      linear_combination y*e + x*f
    have j : u*x-v*y=a := by
      apply mul_right_cancel₀ nz
      linear_combination x*e - y*f
    refine ⟨u,v,?_,i,j⟩
    apply mul_right_cancel₀ nz
    calc
      _ = (u*x-v*y)^2+(v*x+u*y)^2 := by ring
      _ = _ := by rw [i,j,h]; ring
  obtain ⟨u,v,a,b,c⟩ := make l he
  obtain ⟨w,z,d,e,f⟩ := make (-l) (by rw [neg_sq,he])
  refine ⟨u,v,w,z,a,d,b,e,?_⟩
  by_cases eq : u=w
  · right
    intro eq'
    rw [eq,eq',f] at c
    apply mul_ne_zero two hl
    linear_combination -c
  · exact .inl eq

private theorem row_image (p : ℕ) (hp : p.Prime) (lo : 5 ≤ p)
    (u v : ZMod p) (A B C D : ℤ)
    (ha : (A:ZMod p)=u*C-v*D) (hb : (B:ZMod p)=v*C+u*D)
    (n : A^2+B^2+3*C^2+3*D^2=(p:ℤ)) (big : 0 < C^2+D^2) :
    let a : ℤ := A^2+B^2-3*C^2-3*D^2
    let b : ℤ := 2*(B*C-A*D)
    let c : ℤ := 2*(B*D+A*C)
    ∃ r : ZMod p, r≠0 ∧ (a:ZMod p)= -3*r ∧ (b:ZMod p)=v*r ∧ (c:ZMod p)=u*r := by
  have : Fact p.Prime := ⟨hp⟩
  have two : (2:ZMod p)≠0 := by
    have h : ((2:ℕ):ZMod p)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact_mod_cast h
  have h : ¬(p:ℤ) ∣ C^2+D^2 := by
    intro e
    linarith only [n,sq_nonneg A,sq_nonneg B,big,Int.le_of_dvd big e]
  have t : (p:ℤ) ∣ A^2+B^2+3*C^2+3*D^2 := by rw [n]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h t
  push_cast at h t
  dsimp only
  refine ⟨2*((C:ZMod p)^2+(D:ZMod p)^2),mul_ne_zero two h,?_,?_,?_⟩ <;> push_cast
  · linear_combination t
  · rw [ha,hb]; ring
  · rw [ha,hb]; ring

/- If p is a sum of two squares, the vanishing of the first output
coordinate modulo p need not force the last two to vanish. Use the
quaternion congruences directly for those coordinates. -/
private theorem norm_not_zero_pair (p : ℕ) (lo : 5 ≤ p) (a b : ℤ)
    (e : a^2+b^2=(p:ℤ)) (u : (a:ZMod p)=0) (v : (b:ZMod p)=0) : False := by
  obtain ⟨x,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp u
  obtain ⟨y,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp v
  have one : (p:ℤ) ∣ 1 := by
    refine ⟨x^2+y^2,?_⟩
    apply mul_left_cancel₀ (by omega : (p:ℤ)≠0)
    linarith only [e]
  have := Int.le_of_dvd (by decide : (0:ℤ)<1) one
  omega

set_option maxHeartbeats 800000 in
private theorem spin_vanish (p : ℕ) (s x y A B C D : ℤ) (u v : ZMod p)
    (nu : u^2+v^2= -3) (line : v*x+u*y=3*s)
    (ha : (A:ZMod p)=u*C-v*D) (hb : (B:ZMod p)=v*C+u*D) :
    (p:ℤ) ∣ 6*(B*C+A*D)*s+(A^2-B^2+3*C^2-3*D^2)*x+2*(3*C*D-A*B)*y ∧
    (p:ℤ) ∣ 6*(B*D-A*C)*s+2*(3*C*D+A*B)*x+(A^2-B^2-3*C^2+3*D^2)*y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ha,hb]
  constructor
  · linear_combination
      (-2*((v*C+u*D)*C+(u*C-v*D)*D))*line +
        (((C:ZMod p)^2-D^2)*x+2*C*D*y)*nu
  · linear_combination
      (-2*((v*C+u*D)*D-(u*C-v*D)*C))*line +
        (2*(C:ZMod p)*D*x-(C^2-D^2)*y)*nu

/- Multiplying the rotated vector on the right by the quaternion
cancels the conjugate. After subtracting a return up to signs, this
gives four linear equations in the original vector. Here a,b,c are
the sign bits, with 1 for a negative sign. -/
set_option maxHeartbeats 850000 in
private theorem intertwine (s x y A B C D p a b c : ℤ) (pos : 0 < p)
    (n : A^2+B^2+3*C^2+3*D^2=p)
    (hs : (A^2+B^2-3*C^2-3*D^2)*s+2*(B*C-A*D)*x+2*(B*D+A*C)*y=(1-2*a)*p*s)
    (hx : 6*(B*C+A*D)*s+(A^2-B^2+3*C^2-3*D^2)*x+2*(3*C*D-A*B)*y=(1-2*b)*p*x)
    (hy : 6*(B*D-A*C)*s+2*(3*C*D+A*B)*x+(A^2-B^2-3*C^2+3*D^2)*y=(1-2*c)*p*y) :
    a*B*s+b*C*x+c*D*y=0 ∧
    a*A*s+(-(1-b)*D)*x+(1-c)*C*y=0 ∧
    3*(1-a)*D*s+b*A*x+(-(1-c)*B)*y=0 ∧
    (-3*(1-a)*C)*s+(1-b)*B*x+c*A*y=0 := by
  have nz : 2*p≠0 := by omega
  refine ⟨?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ nz
    linear_combination B*hs+C*hx+D*hy-(B*s+C*x+D*y)*n
  · apply mul_left_cancel₀ nz
    linear_combination A*hs+D*hx-C*hy-(A*s-D*x+C*y)*n
  · apply mul_left_cancel₀ nz
    linear_combination -3*D*hs+A*hx+B*hy-(3*D*s+A*x-B*y)*n
  · apply mul_left_cancel₀ nz
    linear_combination 3*C*hs-B*hx+A*hy-(-3*C*s+B*x+A*y)*n

/- A rotation fixing the original vector has its axis on that
line. If the axis has smaller norm than the squarefree level,
it is zero. This leaves only the cases of a reflection. -/
private theorem no_small_axis (N : ℕ) (hf : Squarefree N) (hn : N%24=19) (s x y : ℤ)
    (en : 3*s^2+x^2+y^2=(N:ℤ)) (r u v : ℤ)
    (small : 3*r^2+u^2+v^2 < N ∨
      (3*r^2+u^2+v^2<3*(N:ℤ) ∧ 3 ∣ 3*r^2+u^2+v^2)) (e : s*u=x*r) (f : s*v=y*r) (g : x*v=y*u) :
    r=0 ∧ u=0 ∧ v=0 := by
  obtain ⟨k,hk⟩ := axis_factor N hf (by omega) s x y r u v en e f g
  have l : k^2<3 := by
    by_contra q
    have := mul_le_mul_of_nonneg_left (by omega : 3 ≤ k^2) (Int.natCast_nonneg N)
    omega
  have a := sq_nonneg r
  have b := sq_nonneg u
  have c := sq_nonneg v
  have e : k^2=0 ∨ k^2=1 := by
    have := sq_nonneg k
    have q := square_three k
    omega
  rcases e with e|e <;> rw [e] at hk
  · exact ⟨sq_eq_zero_iff.mp (by omega),sq_eq_zero_iff.mp (by omega),sq_eq_zero_iff.mp (by omega)⟩
  omega

set_option maxHeartbeats 1650000 in
private theorem exact_slices (N : ℕ) (hf : Squarefree N) (hn : N%24=19) (s x y : ℤ)
    (ps : 0 < s) (py : 0 < y) (en : 3*s^2+x^2+y^2=(N:ℤ))
    (A B C D P a b c : ℤ) (n : A^2+B^2+3*C^2+3*D^2=P)
    (small : P < N) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hc : c=0 ∨ c=1)
    (e₀ : a*B*s+b*C*x+c*D*y=0)
    (e₁ : a*A*s+(-(1-b)*D)*x+(1-c)*C*y=0)
    (e₂ : 3*(1-a)*D*s+b*A*x+(-(1-c)*B)*y=0)
    (e₃ : (-3*(1-a)*C)*s+(1-b)*B*x+c*A*y=0) :
    let T (i j k : ℤ) := let z := i^2+3*j^2+3*k^2; z=0 ∨ z=P ∨ z=3*P
    T (a*B) (b*C) (c*D) ∧
    T (a*A) (-(1-b)*D) ((1-c)*C) ∧
    T (3*(1-a)*D) (b*A) (-(1-c)*B) ∧
    T (-3*(1-a)*C) ((1-b)*B) (c*A) := by
  have aa := sq_nonneg A
  have bb := sq_nonneg B
  have cc := sq_nonneg C
  have dd := sq_nonneg D
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    simp only [zero_mul,one_mul,mul_one,mul_zero,sub_zero,sub_self,neg_zero,neg_one_mul,
      zero_add,add_zero] at e₀ e₁ e₂ e₃
  · obtain ⟨h,i,j⟩ := no_small_axis N hf hn s x y en B (3*C) (3*D)
      (.inr ⟨by linarith only [n,small,aa],⟨B^2+3*C^2+3*D^2,by ring⟩⟩) (by linarith only [e₃])
      (by linarith only [e₂]) (by linarith only [e₁])
    have l : C=0 := by omega
    have k : D=0 := by omega
    simp [h,l,k]
  · have d : D=0 := (mul_eq_zero.mp e₀).resolve_right (by omega)
    simp [d] at n ⊢
    right; right
    linarith only [n]
  · have d : C=0 := (mul_eq_zero.mp e₁).resolve_right (by omega)
    simp [d] at n ⊢
    right; right
    linarith only [n]
  · obtain ⟨h,i,j⟩ := no_small_axis N hf hn s x y en A (-3*D) (3*C)
      (.inr ⟨by linarith only [n,small,bb],⟨A^2+3*C^2+3*D^2,by ring⟩⟩) (by linarith only [e₂])
      (by linarith only [e₃]) (by linarith only [e₀])
    have l : D=0 := by omega
    have k : C=0 := by omega
    simp [h,l,k]
  · have d : B=0 := (mul_eq_zero.mp e₀).resolve_right (by omega)
    simp [d] at n ⊢
    right; left
    linarith only [n]
  · obtain ⟨h,i,j⟩ := no_small_axis N hf hn s x y en D A (-B)
      (.inl (by linarith only [n,small,cc,aa,bb,dd])) (by linarith only [e₁])
      (by linarith only [e₀]) (by linarith only [e₃])
    have k : B=0 := by omega
    simp [h,i,k]
  · obtain ⟨h,i,j⟩ := no_small_axis N hf hn s x y en C (-B) (-A)
      (.inl (by linarith only [n,small,dd,aa,bb,cc])) (by linarith only [e₀])
      (by linarith only [e₁]) (by linarith only [e₂])
    have k : B=0 := by omega
    have l : A=0 := by omega
    simp [h,k,l]
  · have d : A=0 := (mul_eq_zero.mp e₁).resolve_right (by omega)
    simp [d] at n ⊢
    right; left
    linarith only [n]

/- Modulo p each original row is in the span of the four short
rows. A test vector separating the original row from zero therefore
selects a short row with the same separation property. -/
set_option maxHeartbeats 1150000 in
private theorem choose_exact (p N : ℕ) (hn : N%24=19) (hf : Squarefree N) (large : 2*p < N)
    (P : ℤ) (pos : 0 < P) (bound : P≤2*p) (multiple : (P:ZMod p)=0) (size : P=p ∨ P=2*p)
    (s x y A B C D a b c : ℤ) (ps : 0 < s) (py : 0 < y)
    (en : 3*s^2+x^2+y^2=(N:ℤ)) (n : A^2+B^2+3*C^2+3*D^2=P)
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hc : c=0 ∨ c=1)
    (hs : (A^2+B^2-3*C^2-3*D^2)*s+2*(B*C-A*D)*x+2*(B*D+A*C)*y=(1-2*a)*P*s)
    (hx : 6*(B*C+A*D)*s+(A^2-B^2+3*C^2-3*D^2)*x+2*(3*C*D-A*B)*y=(1-2*b)*P*x)
    (hy : 6*(B*D-A*C)*s+2*(3*C*D+A*B)*x+(A^2-B^2-3*C^2+3*D^2)*y=(1-2*c)*P*y)
    (X Y Z : ZMod p)
    (ne : ((A^2+B^2-3*C^2-3*D^2:ℤ):ZMod p)*X +
      ((2*(B*C-A*D):ℤ):ZMod p)*Y+((2*(B*D+A*C):ℤ):ZMod p)*Z≠0) :
    ∃ i j k : ℤ, i*s+j*x+k*y=0 ∧
      (let h : ℤ := i^2+3*j^2+3*k^2
       h=(p:ℤ) ∨ h=2*(p:ℤ) ∨ h=3*(p:ℤ) ∨ h=6*(p:ℤ)) ∧
      (i:ZMod p)*X+j*Y+k*Z≠0 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := intertwine s x y A B C D P a b c pos n hs hx hy
  obtain ⟨b₀,b₁,b₂,b₃⟩ := exact_slices N hf hn s x y ps py en A B C D P a b c n (by clear * - bound large; omega)
    ha hb hc h₀ h₁ h₂ h₃
  by_contra bad
  have g (i j k : ℤ) (r : i*s+j*x+k*y=0)
      (t : let z := i^2+3*j^2+3*k^2
           z=0 ∨ z=P ∨ z=3*P) :
      (i:ZMod p)*X+j*Y+k*Z=0 := by
    dsimp only at t
    rcases t with z|w
    · have x := sq_nonneg i
      have y := sq_nonneg j
      have h := sq_nonneg k
      rw [show i=0 from sq_eq_zero_iff.mp (by omega),show j=0 from sq_eq_zero_iff.mp (by omega),
        show k=0 from sq_eq_zero_iff.mp (by omega)]
      simp
    by_contra nz
    refine bad ⟨i,j,k,r,?_,nz⟩
    clear * - w size
    dsimp only
    omega
  have l₀ := g _ _ _ h₀ b₀
  have l₁ := g _ _ _ h₁ b₁
  have l₂ := g _ _ _ h₂ b₂
  have l₃ := g _ _ _ h₃ b₃
  have zero := congrArg (fun t : ℤ => (t:ZMod p)) n
  apply ne
  push_cast at zero l₀ l₁ l₂ l₃ ⊢
  rw [multiple] at zero
  linear_combination 2*(B:ZMod p)*l₀ + 2*(A:ZMod p)*l₁ - 2*(D:ZMod p)*l₂ +
    2*(C:ZMod p)*l₃ + (1-2*(a:ZMod p))*X*zero

private theorem sign_bit (a b : ℤ) (h : a=b ∨ a= -b) :
    ∃ i : ℤ, (i=0 ∨ i=1) ∧ a=(1-2*i)*b := by
  rcases h with f|f
  · exact ⟨0,.inl rfl,by omega⟩
  exact ⟨1,.inr rfl,by omega⟩

private theorem spin_signs (p N : ℕ) (hp : p.Prime)
    (s x y S U V : ℤ) (dv : (p:ℤ) ∣ S) (du : (p:ℤ) ∣ U) (dw : (p:ℤ) ∣ V)
    (en : 3*s^2+x^2+y^2=(N:ℤ)) (eq : 3*S^2+U^2+V^2=(p:ℤ)^2*(N:ℤ))
    (fixed : ∀ t u v : ℤ, 3*t^2+u^2+v^2=(N:ℤ) →
      (t=s ∨ t= -s) ∧ (u=x ∨ u= -x ∨ u=y ∨ u= -y)) :
    ∃ a b c : ℤ, (a=0 ∨ a=1) ∧ (b=0 ∨ b=1) ∧ (c=0 ∨ c=1) ∧
      S=(1-2*a)*p*s ∧ ((U=(1-2*b)*p*x ∧ V=(1-2*c)*p*y) ∨
        (-V=(1-2*b)*p*x ∧ U=(1-2*c)*p*y)) := by
  obtain ⟨t,rfl⟩ := dv
  obtain ⟨u,rfl⟩ := du
  obtain ⟨v,rfl⟩ := dw
  have e : 3*t^2+u^2+v^2=(N:ℤ) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (by have := hp.pos; omega : (p:ℤ)≠0))
    linarith only [eq]
  obtain ⟨f,g⟩ := fixed t u v e
  have h : t^2=s^2 := sq_eq_sq_iff_eq_or_eq_neg.mpr f
  obtain ⟨a,ha,ea⟩ := sign_bit t s f
  have h₁ : (p:ℤ)*t=(1-2*a)*p*s := by rw [ea]; ring
  rcases (show (u=x ∨ u= -x) ∨ (u=y ∨ u= -y) by omega) with z|z
  · have l : u^2=x^2 := sq_eq_sq_iff_eq_or_eq_neg.mpr z
    have r : v^2=y^2 := by linarith only [en,e,h,l]
    obtain ⟨b,hb,eb⟩ := sign_bit u x z
    obtain ⟨c,hc,ec⟩ := sign_bit v y (sq_eq_sq_iff_eq_or_eq_neg.mp r)
    exact ⟨a,b,c,ha,hb,hc,h₁,.inl ⟨by rw [eb]; ring,by rw [ec]; ring⟩⟩
  have l : u^2=y^2 := sq_eq_sq_iff_eq_or_eq_neg.mpr z
  have r : (-v)^2=x^2 := by linarith only [en,e,h,l]
  obtain ⟨b,hb,eb⟩ := sign_bit (-v) x (sq_eq_sq_iff_eq_or_eq_neg.mp r)
  obtain ⟨c,hc,ec⟩ := sign_bit u y z
  exact ⟨a,b,c,ha,hb,hc,h₁,.inr ⟨by rw [← mul_neg,eb]; ring,by rw [ec]; ring⟩⟩

/- Multiplication on the left by 1+i rotates the final pair through
a right angle. Its norm is two, so unlike a general change of
coordinates this costs only a factor two in the row estimates. -/
set_option maxHeartbeats 950000 in
private theorem exact_exchange (p N : ℕ) (hp : p.Prime) (lo : 5 ≤ p)
    (hn : N%24=19) (hf : Squarefree N) (large : 2*p < N)
    (s x y A B C D a b c : ℤ) (ps : 0 < s) (py : 0 < y)
    (en : 3*s^2+x^2+y^2=(N:ℤ)) (n : A^2+B^2+3*C^2+3*D^2=(p:ℤ))
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hc : c=0 ∨ c=1)
    (hs : (A^2+B^2-3*C^2-3*D^2)*s+2*(B*C-A*D)*x+2*(B*D+A*C)*y=(1-2*a)*p*s)
    (hx : -(6*(B*D-A*C)*s+2*(3*C*D+A*B)*x+(A^2-B^2-3*C^2+3*D^2)*y)=(1-2*b)*p*x)
    (hy : 6*(B*C+A*D)*s+(A^2-B^2+3*C^2-3*D^2)*x+2*(3*C*D-A*B)*y=(1-2*c)*p*y)
    (X Y Z : ZMod p) (two : (2:ZMod p)≠0)
    (ne : ((A^2+B^2-3*C^2-3*D^2:ℤ):ZMod p)*X +
      ((2*(B*C-A*D):ℤ):ZMod p)*Y+((2*(B*D+A*C):ℤ):ZMod p)*Z≠0) :
    ∃ i j k : ℤ, i*s+j*x+k*y=0 ∧
      (let h : ℤ := i^2+3*j^2+3*k^2
       h=(p:ℤ) ∨ h=2*(p:ℤ) ∨ h=3*(p:ℤ) ∨ h=6*(p:ℤ)) ∧
      (i:ZMod p)*X+j*Y+k*Z≠0 := by
  have : Fact p.Prime := ⟨hp⟩
  refine choose_exact p N hn hf large (2*p) (by omega) le_rfl (by push_cast; rw [ZMod.natCast_self,mul_zero])
    (.inr rfl) s x y (A-B) (A+B) (C-D) (C+D) a b c ps py en ?_ ha hb hc ?_ ?_ ?_ X Y Z ?_
  · linear_combination 2*n
  · linear_combination 2*hs
  · linear_combination 2*hx
  · linear_combination 2*hy
  intro z
  apply mul_ne_zero two ne
  push_cast at z ⊢
  linear_combination z

/- A test vector not killed by the direction gives a short equation
that does not kill it either. This retains the independence needed
for the bound on the cross product. -/
set_option maxHeartbeats 1150000 in
private theorem exact_motion (p N : ℕ) (hp : p.Prime) (lo : 5 ≤ p)
    (hn : N%24=19) (hf : Squarefree N) (large : 2*p < N)
    (s x y : ℤ) (ps : 0 < s) (py : 0 < y) (en : 3*s^2+x^2+y^2=(N:ℤ))
    (fixed : ∀ t u v : ℤ, 3*t^2+u^2+v^2=(N:ℤ) →
      (t=s ∨ t= -s) ∧ (u=x ∨ u= -x ∨ u=y ∨ u= -y))
    (u v : ZMod p) (nu : u^2+v^2= -3) (line : v*x+u*y=3*s)
    (X Y Z : ZMod p) (ne : -3*X+v*Y+u*Z≠0) :
    ∃ i j k : ℤ, i*s+j*x+k*y=0 ∧
      (let h : ℤ := i^2+3*j^2+3*k^2
       h=(p:ℤ) ∨ h=2*(p:ℤ) ∨ h=3*(p:ℤ) ∨ h=6*(p:ℤ)) ∧
      (i:ZMod p)*X+j*Y+k*Z≠0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,B,C,D,n,ha,hb⟩ := prescribed_norm p hp lo u v nu
  have pos : 0 < C^2+D^2 := by
    by_contra h
    have e : A^2+B^2=(p:ℤ) := by linarith only [n,h,sq_nonneg C,sq_nonneg D]
    have z : C=0 ∧ D=0 := by
      have c := sq_nonneg C
      have d := sq_nonneg D
      exact ⟨sq_eq_zero_iff.mp (by linarith only [c,d,h]),sq_eq_zero_iff.mp (by linarith only [c,d,h])⟩
    exact norm_not_zero_pair p lo A B e (by simpa [z.1,z.2] using ha) (by simpa [z.1,z.2] using hb)
  let a : ℤ := A^2+B^2-3*C^2-3*D^2
  let b : ℤ := 2*(B*C-A*D)
  let c : ℤ := 2*(B*D+A*C)
  let S : ℤ := a*s+b*x+c*y
  let U : ℤ := 6*(B*C+A*D)*s+(A^2-B^2+3*C^2-3*D^2)*x+2*(3*C*D-A*B)*y
  let V : ℤ := 6*(B*D-A*C)*s+2*(3*C*D+A*B)*x+(A^2-B^2-3*C^2+3*D^2)*y
  have eq : 3*S^2+U^2+V^2=(p:ℤ)^2*(N:ℤ) := by
    rw [← n,← en]
    exact spin_norm A B C D s x y
  obtain ⟨r,rn,ai,bj,ck⟩ := row_image p hp lo u v A B C D ha hb n pos
  change (a:ZMod p)= -3*r at ai
  change (b:ZMod p)=v*r at bj
  change (c:ZMod p)=u*r at ck
  have dv : (p:ℤ) ∣ S := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold S
    rw [Int.cast_add,Int.cast_add,Int.cast_mul a s,Int.cast_mul b x,Int.cast_mul c y,ai,bj,ck]
    linear_combination r*line
  obtain ⟨du,dw⟩ := spin_vanish p s x y A B C D u v nu line ha hb
  have test : (a:ZMod p)*X+b*Y+c*Z≠0 := by
    rw [ai,bj,ck]
    intro t
    apply mul_ne_zero rn ne
    linear_combination t
  obtain ⟨l,m,t,hl,hm,ht,hS,h⟩ := spin_signs p N hp s x y S U V dv du dw en eq fixed
  rcases h with ⟨hU,hV⟩|⟨hV,hU⟩
  · exact choose_exact p N hn hf large p (by omega) (by omega) (by rw [Int.cast_natCast,ZMod.natCast_self])
      (.inl rfl) s x y A B C D l m t ps py en n hl hm ht hS hU hV X Y Z test
  have two : (2:ZMod p)≠0 := by
    have h : ((2:ℕ):ZMod p)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact_mod_cast h
  exact exact_exchange p N hp lo hn hf large s x y A B C D l m t ps py en n hl hm ht hS hV hU X Y Z two test

/-! ## The area of a pair of normals and a principal binary form -/

/- Local arithmetic for the binary form that arises from the
two reflection normals. The level is 19 modulo 24 throughout. -/
private theorem sq_eight (x : ℤ) :
    (x%2=0 ∧ (x^2%8=0 ∨ x^2%8=4)) ∨ (x%2=1 ∧ x^2%8=1) := by
  rw [pow_two,Int.mul_emod]
  rcases (show x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨ x%8=6 ∨ x%8=7 by omega)
    with h|h|h|h|h|h|h|h <;> rw [h] <;> omega

private theorem strip_two (N Z : ℤ) (res : N%24=19)
    (h : ∃ a b : ℤ, b≠0 ∧ 4*Z=a^2+3*N*b^2) :
    ∃ a b : ℤ, b≠0 ∧ Z=a^2+3*N*b^2 := by
  obtain ⟨a,b,hb,eq⟩ := h
  have p : (3*N*b^2)%4=b^2%4 := by
    rw [Int.mul_emod (3*N) (b^2),show 3*N%4=1 by omega,one_mul,Int.emod_emod]
  have u := sq_eight a
  have v := sq_eight b
  have fa : a=2*(a/2) := by omega
  have fb : b=2*(b/2) := by omega
  rw [fa,fb] at eq
  exact ⟨a/2,b/2,by omega,by linarith only [eq]⟩

private theorem strip_three (N Z : ℤ) (res : N%24=19)
    (h : ∃ a b : ℤ, b≠0 ∧ 9*Z=a^2+3*N*b^2) :
    ∃ a b : ℤ, b≠0 ∧ Z=a^2+3*N*b^2 := by
  obtain ⟨a,b,hb,eq⟩ := h
  have u := square_three a
  have v := square_three b
  have p : (N*b^2)%3=b^2%3 := by
    rw [Int.mul_emod N (b^2),show N%3=1 by omega,one_mul,Int.emod_emod]
  rw [mul_assoc 3 N] at eq
  have fa : a=3*(a/3) := by omega
  rw [fa] at eq
  have e : 3*Z=3*(a/3)^2+N*b^2 := by linarith only [eq]
  have fb : b=3*(b/3) := by omega
  rw [fb] at e
  exact ⟨a/3,b/3,by omega,by linarith only [e]⟩

private theorem strip_factor (N p Z : ℤ) (res : N%24=19)
    (odd : p%2=1) (prime3 : p%3≠0)
    (forms : Z=p^2 ∨ Z=2*p^2 ∨ Z=3*p^2 ∨ Z=6*p^2)
    (h : ∃ a b : ℤ, b≠0 ∧ Z=a^2+3*N*b^2) :
    ∃ a b : ℤ, b≠0 ∧ p^2=a^2+3*N*b^2 := by
  rcases forms with eq|eq|eq|eq
  · exact eq ▸ h
  all_goals
    obtain ⟨a,b,hb,e⟩ := h
    rw [eq,mul_assoc 3 N] at e
    have v := square_three a
    have q := square_three p
  · omega
  all_goals
    have fa : a=3*(a/3) := by omega
    rw [fa] at e
  · have f : p^2=3*(a/3)^2+N*b^2 := by linarith only [e]
    have r : (N*b^2)%8=(3*b^2)%8 := by
      rw [Int.mul_emod N (b^2),Int.mul_emod 3 (b^2),show N%8=3 by omega,show (3:ℤ)%8=3 by decide]
    have u := sq_eight (a/3)
    have w := sq_eight b
    have j := sq_eight p
    omega
  have f : 2*p^2=3*(a/3)^2+N*b^2 := by linarith only [e]
  have r : (N*b^2)%3=b^2%3 := by
    rw [Int.mul_emod N (b^2),show N%3=1 by omega,one_mul,Int.emod_emod]
  have u := square_three b
  omega

private theorem product_form (N p A B : ℤ) (res : N%24=19)
    (odd : p%2=1) (prime3 : p%3≠0)
    (u : A=p ∨ A=2*p ∨ A=3*p ∨ A=6*p)
    (v : B=p ∨ B=2*p ∨ B=3*p ∨ B=6*p)
    (h : ∃ a b : ℤ, b≠0 ∧ A*B=a^2+3*N*b^2) :
    ∃ a b : ℤ, b≠0 ∧ p^2=a^2+3*N*b^2 := by
  have d : A*B=p^2 ∨ A*B=2*p^2 ∨ A*B=3*p^2 ∨ A*B=6*p^2 ∨
      A*B=4*p^2 ∨ A*B=9*p^2 ∨ A*B=4*(3*p^2) ∨ A*B=9*(2*p^2) ∨ A*B=4*(9*p^2) := by
    rcases u with rfl|rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl|rfl <;>
      ring_nf <;> simp
  rcases d with a|a|a|a|a|a|a|a|a <;> rw [a] at h
  · exact h
  · exact strip_factor N p _ res odd prime3 (.inr (.inl rfl)) h
  · exact strip_factor N p _ res odd prime3 (.inr (.inr (.inl rfl))) h
  · exact strip_factor N p _ res odd prime3 (.inr (.inr (.inr rfl))) h
  · exact strip_two N _ res h
  · exact strip_three N _ res h
  · exact strip_factor N p _ res odd prime3 (.inr (.inr (.inl rfl))) (strip_two N _ res h)
  · exact strip_factor N p _ res odd prime3 (.inr (.inl rfl)) (strip_three N _ res h)
  · exact strip_three N _ res (strip_two N _ res h)

/- The scalar product and the signed area of two normals at a
primitive point. Squarefreeness makes the area parameter integral. -/
set_option maxHeartbeats 610000 in
private theorem row_area (N : ℕ) (hn : N%24=19) (hf : Squarefree N)
    (s x y : ℤ) (en : 3*s^2+x^2+y^2=(N:ℤ))
    (i j k l m n : ℤ) (e : i*s+j*x+k*y=0) (f : l*s+m*x+n*y=0)
    : ∃ w : ℤ, 3*(j*n-k*m)^2+(k*l-i*n)^2+(i*m-j*l)^2=(N:ℤ)*w^2 ∧
      (i*l+3*j*m+3*k*n)^2+3*N*w^2=(i^2+3*j^2+3*k^2)*(l^2+3*m^2+3*n^2) := by
  let a := j*n-k*m
  let b := k*l-i*n
  let c := i*m-j*l
  let q := 3*a^2+b^2+c^2
  have id : 3*q+(i*l+3*j*m+3*k*n)^2 =
      (i^2+3*j^2+3*k^2)*(l^2+3*m^2+3*n^2) := by unfold q a b c; ring
  have g₁ : s*b=x*a := by unfold b a; linear_combination k*f-n*e
  have g₂ : s*c=y*a := by unfold c a; linear_combination m*e-j*f
  have g₃ : x*c=y*b := by unfold c b; linear_combination i*f-l*e
  obtain ⟨w,eq'⟩ := axis_factor N hf (by omega) s x y a b c en g₁ g₂ g₃
  change q=(N:ℤ)*w^2 at eq'
  refine ⟨w,eq',?_⟩
  linarith only [id,eq']

/- Two independent reflection normals of these lengths give a
nontrivial representation of p² by the principal binary form. -/
set_option maxHeartbeats 1100000 in
private theorem form_cross (p N : ℕ) (hp : p.Prime) (lo : 5 ≤ p)
    (hn : N%24=19) (hf : Squarefree N)
    (s x y : ℤ) (en : 3*s^2+x^2+y^2=(N:ℤ))
    (i j k l m n : ℤ) (e : i*s+j*x+k*y=0) (f : l*s+m*x+n*y=0)
    (u : let h : ℤ := i^2+3*j^2+3*k^2
         h=(p:ℤ) ∨ h=2*(p:ℤ) ∨ h=3*(p:ℤ) ∨ h=6*(p:ℤ))
    (v : let h : ℤ := l^2+3*m^2+3*n^2
         h=(p:ℤ) ∨ h=2*(p:ℤ) ∨ h=3*(p:ℤ) ∨ h=6*(p:ℤ))
    (pos : 0<3*(j*n-k*m)^2+(k*l-i*n)^2+(i*m-j*l)^2) :
    ∃ a b : ℤ, b≠0 ∧ (p:ℤ)^2=a^2+3*N*b^2 := by
  obtain ⟨w,eq',id⟩ := row_area N hn hf s x y en i j k l m n e f
  have odd : p%2=1 := by have := hp.eq_two_or_odd; omega
  have p3 : p%3≠0 := by
    intro a
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero a)
    omega
  apply product_form N p (i^2+3*j^2+3*k^2) (l^2+3*m^2+3*n^2)
    (by omega) (by omega) (by omega) u v
  refine ⟨i*l+3*j*m+3*k*n,w,?_,?_⟩
  · intro g
    rw [g,zero_pow (by decide : 2≠0),mul_zero] at eq'
    omega
  exact id.symm

/-- An odd prime divisor above 2p immediately excludes the binary
form. Apply this with q=N for a prime level. -/
theorem large_prime_divisor (p N q : ℕ) (hq : q.Prime) (dvd : q ∣ N) (large : 2*p < q)
    (hn : 0 < N) : ¬∃ a b : ℤ, b≠0 ∧ (p:ℤ)^2=a^2+3*N*b^2 := by
  rintro ⟨a,b,nb,eq⟩
  have e : p^2=a.natAbs^2+3*N*b.natAbs^2 := by
    have v : (p:ℤ)^2=(a.natAbs:ℤ)^2+3*N*(b.natAbs:ℤ)^2 := by
      rwa [Int.natAbs_sq,Int.natAbs_sq]
    exact_mod_cast v
  have pos : 0<3*N*b.natAbs^2 :=
    Nat.mul_pos (Nat.mul_pos (by decide) hn) (Nat.pow_pos (by omega))
  have lt : a.natAbs < p := by
    by_contra h
    have := Nat.pow_le_pow_left (show p ≤ a.natAbs by omega) 2
    omega
  have f : q ∣ (p-a.natAbs)*(p+a.natAbs) := by
    rw [Nat.sub_mul,mul_add,mul_add,show a.natAbs*p=p*a.natAbs by ring]
    have e' : p*p=a.natAbs*a.natAbs+3*N*b.natAbs^2 := by simpa only [← pow_two] using e
    rw [show p*p+p*a.natAbs-(p*a.natAbs+a.natAbs*a.natAbs)=3*N*b.natAbs^2 by omega]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd _) _
  rcases hq.dvd_mul.mp f with f|f
  · have := Nat.le_of_dvd (by omega) f
    omega
  have := Nat.le_of_dvd (by omega) f
  omega

private theorem level_size (p N : ℕ) (hn : N%24=19)
    (test : p^2<3*N ∨ ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ 2*p < q) :
    2*p < N ∧ ¬∃ a b : ℤ, b≠0 ∧ (p:ℤ)^2=a^2+3*N*b^2 := by
  rcases test with small|⟨q,hq,dvd,h⟩
  · constructor
    · by_contra h
      have w := Nat.pow_le_pow_left (show N≤2*p by omega) 2
      nlinarith only [small,w,show 19 ≤ N by omega]
    rintro ⟨a,b,nb,e⟩
    have t : (p:ℤ)^2 < 3*N := by exact_mod_cast small
    have z : 1 ≤ b^2 := by have := sq_pos_of_ne_zero nb; omega
    have mul := mul_le_mul_of_nonneg_left z (show (0:ℤ)≤3*N by omega)
    linarith only [mul,sq_nonneg a,e,t]
  exact ⟨lt_of_lt_of_le h (Nat.le_of_dvd (by omega) dvd),
    large_prime_divisor p N q hq dvd h (by omega)⟩

/- When the last two squares have nonzero sum modulo p, take the
two finite directions. Choose a vector killed by the second but
not the first, then a vector killed by the first short row but not
the second direction. This gives two independent short rows. -/
set_option maxHeartbeats 950000 in
private theorem finite_binary (p N : ℕ) (hp : p.Prime) (lo : 5 ≤ p)
    (hn : N%24=19) (hf : Squarefree N) (large : 2*p < N)
    (s x y : ℤ) (ps : 0 < s) (py : 0 < y) (en : 3*s^2+x^2+y^2=(N:ℤ))
    (fixed : ∀ t u v : ℤ, 3*t^2+u^2+v^2=(N:ℤ) →
      (t=s ∨ t= -s) ∧ (u=x ∨ u= -x ∨ u=y ∨ u= -y))
    (nz : (x:ZMod p)^2+y^2≠0)
    (split : ∃ l : ZMod p, l≠0 ∧ l^2= -3*(N:ZMod p)) :
    ∃ a b : ℤ, b≠0 ∧ (p:ℤ)^2=a^2+3*N*b^2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h,hz,e⟩ := split
  have t := congrArg (fun r : ℤ => (r:ZMod p)) en
  push_cast at t
  rw [← t] at e
  have two : (2:ZMod p)≠0 := by
    have h : ((2:ℕ):ZMod p)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact_mod_cast h
  have three : (3:ZMod p)≠0 := by
    have h : ((3:ℕ):ZMod p)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact_mod_cast h
  obtain ⟨u,v,w,z,h₁,h₂,h₃,h₄,ne⟩ := through_lines (s:ZMod p) x y h hz two e nz
  obtain ⟨a,b,d⟩ : ∃ a b : ZMod p, v*a+u*b ≠ z*a+w*b := by
    rcases ne with g|g
    · exact ⟨0,1,by simpa using g⟩
    exact ⟨1,0,by simpa using g⟩
  have hv : -3*(z*a+w*b)+v*(3*a)+u*(3*b)≠0 := by
    intro q
    apply d
    apply mul_left_cancel₀ three
    linear_combination q
  obtain ⟨i,j,k,g,bd,hg⟩ := exact_motion p N hp lo hn hf large s x y ps py en fixed u v h₁ h₃ _ _ _ hv
  have hw : -3*(-((j:ZMod p)*a+k*b))+z*(i*a)+w*(i*b)≠0 := by
    intro q
    apply hg
    linear_combination q
  obtain ⟨l,m,n,f,be,hf'⟩ := exact_motion p N hp lo hn hf large s x y ps py en fixed w z h₂ h₄ _ _ _ hw
  apply form_cross p N hp lo hn hf s x y en i j k l m n g f bd be
  by_contra bad
  have l₁ : i*m-j*l=0 := by
    apply sq_eq_zero_iff.mp
    linarith only [bad,sq_nonneg (j*n-k*m),sq_nonneg (k*l-i*n),sq_nonneg (i*m-j*l)]
  have l₂ : k*l-i*n=0 := by
    apply sq_eq_zero_iff.mp
    linarith only [bad,sq_nonneg (j*n-k*m),sq_nonneg (k*l-i*n),sq_nonneg (i*m-j*l)]
  have m₁ := congrArg (fun z : ℤ => (z:ZMod p)) l₁
  have m₂ := congrArg (fun z : ℤ => (z:ZMod p)) l₂
  push_cast at m₁ m₂
  apply hf'
  linear_combination a*m₁-b*m₂

/-! ## Reflections when the last two squares sum to zero modulo p -/

/- A direction with zero first coefficient is an ordinary integral
reflection in the last two coordinates, divided by p. A return after
signs and interchanging coordinates gives one of four short rows. -/
set_option maxHeartbeats 1100000 in
private theorem pure_equation (p N : ℕ) (hp : p.Prime)
    (two : (2:ZMod p)≠0) (s x y a b : ℤ)
    (en : 3*s^2+x^2+y^2=(N:ℤ)) (n : a^2+b^2=(p:ℤ))
    (ha : (a:ZMod p)≠0) (hb : (b:ZMod p)≠0)
    (fixed : ∀ u v : ℤ, 3*s^2+u^2+v^2=(N:ℤ) → u=x ∨ u= -x ∨ u=y ∨ u= -y)
    (line : (a:ZMod p)*x+b*y=0) :
    ∃ j k : ℤ, j*x+k*y=0 ∧ (3*j^2+3*k^2=3*(p:ℤ) ∨ 3*j^2+3*k^2=6*(p:ℤ)) ∧
      (j:ZMod p)≠0 ∧ (a:ZMod p)*k=b*j := by
  have : Fact p.Prime := ⟨hp⟩
  have n' := congrArg (fun z : ℤ => (z:ZMod p)) n
  push_cast at n'
  rw [ZMod.natCast_self] at n'
  have nd : ((b:ZMod p)-a)*((a:ZMod p)+b)≠0 := by
    have eq : ((b:ZMod p)-a)*((a:ZMod p)+b)=2*(b:ZMod p)^2 := by
      linear_combination -n'
    rw [eq]
    exact mul_ne_zero two (pow_ne_zero 2 hb)
  have d₁ : (b:ZMod p)-a≠0 := left_ne_zero_of_mul nd
  have d₂ : (a:ZMod p)+b≠0 := right_ne_zero_of_mul nd
  have iz (t : ℤ) (h : (t:ZMod p)≠0) : t≠0 := by
    intro e
    exact h (by rw [e,Int.cast_zero])
  have aa := iz a ha
  have bb := iz b hb
  have dd := iz (b-a) (by push_cast; exact d₁)
  have ss := iz (a+b) (by push_cast; exact d₂)
  obtain ⟨h,l⟩ : (p:ℤ) ∣ a*x+b*y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact line
  have r : (b^2-a^2)*x-2*a*b*y=(p:ℤ)*(x-2*a*h) := by
    linear_combination x*n-2*a*l
  have eq : 3*s^2+(x-2*a*h)^2+(y-2*b*h)^2=(N:ℤ) := by
    linear_combination en+4*h^2*n-4*h*l
  rcases fixed _ _ eq with f|f|f|f
  · refine ⟨a,b,?_,by left; linarith only [n],ha,mul_comm _ _⟩
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ)≠0) aa)
    rw [f] at r
    linear_combination -r+x*n
  · refine ⟨b,-a,?_,by left; linarith only [n],hb,?_⟩
    · apply mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ)≠0) bb)
      rw [f] at r
      linear_combination r+x*n
    · push_cast
      linear_combination -n'
  · refine ⟨b-a,-(a+b),?_,by right; linarith only [n],by push_cast; exact d₁,?_⟩
    · apply mul_left_cancel₀ ss
      rw [f] at r
      linear_combination r-y*n
    · push_cast
      linear_combination -n'
  · refine ⟨a+b,b-a,?_,by right; linarith only [n],by push_cast; exact d₂,?_⟩
    · apply mul_left_cancel₀ dd
      rw [f] at r
      linear_combination r+y*n
    · push_cast
      linear_combination -n'

/- A degenerate intersection in affine coordinates still gives one
finite direction provided the last two coordinates are not both zero. -/
private theorem singular_line {F : Type} [Field F] (r x y : F)
    (hr : r≠0) (two : (2:F)≠0) (eq : x^2+y^2=0) (hx : x≠0) :
    ∃ u v : F, u^2+v^2= -3 ∧ v*x+u*y=r := by
  have hy : y≠0 := by
    intro z
    rw [z,zero_pow (by decide : 2≠0),add_zero] at eq
    exact hx (sq_eq_zero_iff.mp eq)
  let u := (r^2+3*x^2)/(2*r*y)
  let v := (r-u*y)/x
  have e : u*(2*r*y)=r^2+3*x^2 := div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero two hr) hy)
  have f : v*x=r-u*y := div_mul_cancel₀ _ hx
  refine ⟨u,v,?_,by rw [f]; ring⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hx)
  linear_combination (v*x+r-u*y)*f-e+u^2*eq

private theorem pure_direction (p : ℕ) (hp : p.Prime) (lo : 5 ≤ p)
    (h4 : p%4≠3) (x y : ℤ) (eq : (x:ZMod p)^2+y^2=0) :
    ∃ a b : ℤ, a^2+b^2=(p:ℤ) ∧ (a:ZMod p)≠0 ∧ (b:ZMod p)≠0 ∧
      (a:ZMod p)*x+b*y=0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,d,n⟩ := Nat.Prime.sq_add_sq (p:=p) h4
  let a : ℤ := c
  let b : ℤ := d
  have q : a^2+b^2=(p:ℤ) := by unfold a b; exact_mod_cast n
  have q' := congrArg (fun z : ℤ => (z:ZMod p)) q
  push_cast at q'
  rw [ZMod.natCast_self] at q'
  have ha : (a:ZMod p)≠0 := by
    intro z
    rw [z,zero_pow (by decide : 2≠0),zero_add] at q'
    exact norm_not_zero_pair p lo a b q z (sq_eq_zero_iff.mp q')
  have hb : (b:ZMod p)≠0 := by
    intro z
    rw [z,zero_pow (by decide : 2≠0),add_zero] at q'
    exact ha (sq_eq_zero_iff.mp q')
  have both : ((a:ZMod p)*x+b*y)*(a*x-b*y)=0 := by
    linear_combination (x:ZMod p)^2*q'-(b:ZMod p)^2*eq
  rcases mul_eq_zero.mp both with u|u
  · exact ⟨a,b,q,ha,hb,u⟩
  · refine ⟨a,-b,by rwa [neg_sq],ha,by rw [Int.cast_neg]; exact neg_ne_zero.mpr hb,?_⟩
    rw [Int.cast_neg,neg_mul,← sub_eq_add_neg]
    exact u

private theorem two_pure_lines (p : ℕ) (hp : p.Prime)
    (x y a b j k m n : ℤ) (hy : 0 < y) (two : (2:ZMod p)≠0)
    (hb : (b:ZMod p)≠0)
    (e : j*x+k*y=0) (f : m*x+n*y=0)
    (nj : (j:ZMod p)≠0) (nm : (m:ZMod p)≠0)
    (u : (a:ZMod p)*k=b*j) (v : (a:ZMod p)*n=(-b:ℤ)*m) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have h : j*n-k*m=0 := by
    apply mul_right_cancel₀ (ne_of_gt hy)
    linear_combination j*f-m*e
  have z := congrArg (fun t : ℤ => (t:ZMod p)) h
  push_cast at z v
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero two hb) nj) nm
  linear_combination (j:ZMod p)*v-(m:ZMod p)*u-(a:ZMod p)*z

/- The two rows for a pure direction and a finite direction are
independent because exactly one has zero leading coefficient. -/
set_option maxHeartbeats 920000 in
private theorem singular_binary (p N : ℕ) (hp : p.Prime) (lo : 5 ≤ p)
    (hn : N%24=19) (hf : Squarefree N) (large : 2*p < N)
    (s x y : ℤ) (ps : 0 < s) (hy : 0 < y) (en : 3*s^2+x^2+y^2=(N:ℤ))
    (fixed : ∀ t u v : ℤ, 3*t^2+u^2+v^2=(N:ℤ) →
      (t=s ∨ t= -s) ∧ (u=x ∨ u= -x ∨ u=y ∨ u= -y))
    (eq : (x:ZMod p)^2+y^2=0)
    (split : ∃ l : ZMod p, l≠0 ∧ l^2= -3*(N:ZMod p)) :
    ∃ a b : ℤ, b≠0 ∧ (p:ℤ)^2=a^2+3*N*b^2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨l,hl,e⟩ := split
  have t := congrArg (fun z : ℤ => (z:ZMod p)) en
  push_cast at t
  have le : l^2= -(3*(s:ZMod p))^2 := by rw [e,← t,add_assoc,eq]; ring
  have h4 := ZMod.mod_four_ne_three_of_sq_eq_neg_sq hl le
  have hs : 3*(s:ZMod p)≠0 := by
    intro z
    rw [z,zero_pow (by decide : 2≠0),neg_zero] at le
    exact hl (sq_eq_zero_iff.mp le)
  have two : (2:ZMod p)≠0 := by
    have h : ((2:ℕ):ZMod p)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact_mod_cast h
  have three : (3:ZMod p)≠0 := left_ne_zero_of_mul hs
  have rigid (a b : ℤ) (z : 3*s^2+a^2+b^2=(N:ℤ)) := (fixed s a b z).2
  obtain ⟨a,b,n,ha,hb,line⟩ := pure_direction p hp lo h4 x y eq
  obtain ⟨j,k,hjk,bjk,nj,u⟩ := pure_equation p N hp two s x y a b en n ha hb rigid line
  by_cases z : (x:ZMod p)=0
  · have zy : (y:ZMod p)=0 := by
      rw [z,zero_pow (by decide : 2≠0),zero_add] at eq
      exact sq_eq_zero_iff.mp eq
    obtain ⟨c,d,hcd,_,nc,v⟩ := pure_equation p N hp two s x y a (-b) en
      (by rwa [neg_sq]) ha (by rw [Int.cast_neg]; exact neg_ne_zero.mpr hb) rigid
      (by rw [z,zy,mul_zero,mul_zero,add_zero])
    exact False.elim (two_pure_lines p hp x y a b j k c d hy two hb hjk hcd nj nc u v)
  obtain ⟨c,d,f,g⟩ := singular_line (3*(s:ZMod p)) x y hs two eq z
  obtain ⟨i,m,r,hf',bd,ri⟩ := exact_motion p N hp lo hn hf large s x y ps hy en fixed c d f g 1 0 0
    (by simpa using neg_ne_zero.mpr three)
  have ni : (i:ZMod p)≠0 := by simpa using ri
  have nonzero : i*j≠0 := by
    intro h
    have h' := congrArg (fun z : ℤ => (z:ZMod p)) h
    rw [Int.cast_mul,Int.cast_zero] at h'
    exact mul_ne_zero ni nj h'
  have pos : 0<3*(m*k-r*j)^2+(r*0-i*k)^2+(i*j-m*0)^2 := by
    rw [mul_zero,mul_zero,sub_zero]
    linarith only [sq_pos_of_ne_zero nonzero,sq_nonneg (m*k-r*j),sq_nonneg (0-i*k)]
  refine form_cross p N hp lo hn hf s x y en i m r 0 j k hf' (by simpa using hjk) bd ?_ pos
  dsimp only
  rw [zero_pow (by decide : 2≠0),zero_add]
  exact .inr (.inr bjk)

/-! ## The obstruction to a unique starting point at a split prime -/

/-- If there is only one normalized starting point, every split
prime below half the level gives a nontrivial representation of p²
by the principal binary form a² + 3Nb². -/
theorem principal_obstruction (N p : ℕ) (hn : N%24=19) (hf : Squarefree N)
    (hp : p.Prime) (lo : 5 ≤ p) (large : 2*p < N)
    (split : ∃ a : ZMod p, a≠0 ∧ a^2= -3*(N:ZMod p))
    (s x y : ℤ) (ps : 0 < s) (hy : 0 < y) (en : 3*s^2+x^2+y^2=(N:ℤ))
    (unique : ∀ t u v : ℤ, 0 < t → 0 ≤ u → 0 < v → u%3=0 →
      3*t^2+u^2+v^2=(N:ℤ) → t=s ∧ u=x) :
    ∃ a b : ℤ, b≠0 ∧ (p:ℤ)^2=a^2+3*N*b^2 := by
  have shape := only_seed N hn s x y en unique
  by_cases z : (x:ZMod p)^2+y^2=0
  · exact singular_binary p N hp lo hn hf large s x y ps hy en shape z split
  exact finite_binary p N hp lo hn hf large s x y ps hy en shape z split

/-- Two different normalized starting points from any sufficiently
small split prime. This does not require either point to be favorable. -/
theorem two_initial_points (N p : ℕ) (hn : N%24=19)
    (hf : Squarefree N) (large : p^2<3*N ∨ ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ 2*p < q)
    (hp : p.Prime) (lo : 5 ≤ p)
    (split : ∃ a : ZMod p, a≠0 ∧ a^2= -3*(N:ZMod p))
    (s x y : ℤ) (ps : 0 < s) (hy : 0 < y) (en : 3*s^2+x^2+y^2=(N:ℤ)) :
    ∃ t u v : ℤ, 0 < t ∧ 0 ≤ u ∧ 0 < v ∧ u%3=0 ∧ 3*t^2+u^2+v^2=(N:ℤ) ∧
      (s≠t ∨ x≠u) := by
  by_contra bad
  have unique (t u v : ℤ) (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 < v) (k : u%3=0)
      (q : 3*t^2+u^2+v^2=(N:ℤ)) : t=s ∧ u=x := by
    by_contra d
    exact bad ⟨t,u,v,ht,hu,hv,k,q,by omega⟩
  obtain ⟨lt,exclude⟩ := level_size p N hn large
  exact exclude (principal_obstruction N p hn hf hp lo lt split s x y ps hy en unique)

/-- A split prime in the indicated range suffices for every
nontrivial square multiplier, even in the remaining thin cases. -/
theorem small_split_prime
    (n m c p : ℕ) (hm : 1 < m) (he : m*m*c=24*n+19)
    (hf : Squarefree c) (large : p^2<3*c ∨ ∃ q : ℕ, q.Prime ∧ q ∣ c ∧ 2*p < q)
    (hp : p.Prime) (lo : 5 ≤ p)
    (split : ∃ a : ZMod p, a≠0 ∧ a^2= -3*(c:ZMod p)) : 1 < a n := by
  have r := base_residue m c (by rw [he]; omega)
  obtain ⟨s,x,y,hs,hx,hy,h3,_,q⟩ := signed_ternary c r
  obtain ⟨t,u,v,ht,hu,hv,k3,e,d⟩ := two_initial_points c p r hf large hp lo split s x y hs hy q
  exact two_seed_multiplier n m c hm he s x y t u v hs hx hy h3 ht hu hv k3 d q e

/-! ## Two distinct prime divisors in place of a split prime -/

/- One exact normal at each of two distinct primes suffices. A
vanishing determinant would give a square divisible by p, dividing
36pq, although p divides 36pq to exponent one. -/
private theorem row_length (p : ℕ) (r : ℤ)
    (h : r=(p:ℤ) ∨ r=2*(p:ℤ) ∨ r=3*(p:ℤ) ∨ r=6*(p:ℤ)) :
    (p:ℤ) ∣ r ∧ r ∣ 6*(p:ℤ) ∧ 0 ≤ r ∧ r≤6*(p:ℤ) := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨dvd_refl _,dvd_mul_left _ _,by omega,by omega⟩
  · exact ⟨dvd_mul_left _ _,⟨3,by ring⟩,by omega,by omega⟩
  · exact ⟨dvd_mul_left _ _,⟨2,by ring⟩,by omega,by omega⟩
  · exact ⟨dvd_mul_left _ _,dvd_refl _,by omega,by omega⟩

private theorem not_square_mixed (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (lo : 5 ≤ p) (different : p≠q) (a : ℤ)
    (dv : (p:ℤ) ∣ a^2) (bd : a^2 ∣ (6*(p:ℤ))*(6*(q:ℤ))) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have dz : (p:ℤ) ∣ a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_pow] at dv
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact sq_eq_zero_iff.mp dv
  have r : (p:ℤ)^2 ∣ (6*(p:ℤ))*(6*(q:ℤ)) := dvd_trans (pow_dvd_pow_of_dvd dz 2) bd
  have r' : p^2 ∣ (6*p)*(6*q) := by exact_mod_cast r
  rw [show 6*p*(6*q)=p*(6*6*q) by ring,pow_two] at r'
  have d := (Nat.mul_dvd_mul_iff_left hp.pos).mp r'
  have n6 : ¬p∣6 := by
    intro h
    rcases hp.dvd_mul.mp (show p∣2*3 from h) with f|f
    · have := Nat.le_of_dvd (by decide) f
      omega
    have := Nat.le_of_dvd (by decide) f
    omega
  rcases hp.dvd_mul.mp d with h|h
  · exact (hp.dvd_mul.mp h).elim n6 n6
  have := (Nat.dvd_prime hq).mp h
  omega

set_option maxHeartbeats 650000 in
private theorem mixed_obstruction (p q N : ℕ) (hp : p.Prime) (hq : q.Prime)
    (lo : 5 ≤ p) (different : p≠q) (hn : N%24=19) (hf : Squarefree N) (large : 12*p*q < N)
    (s x y : ℤ) (en : 3*s^2+x^2+y^2=(N:ℤ))
    (i j k l m n : ℤ) (e : i*s+j*x+k*y=0) (f : l*s+m*x+n*y=0)
    (u : let h : ℤ := i^2+3*j^2+3*k^2
         h=(p:ℤ) ∨ h=2*(p:ℤ) ∨ h=3*(p:ℤ) ∨ h=6*(p:ℤ))
    (v : let h : ℤ := l^2+3*m^2+3*n^2
         h=(q:ℤ) ∨ h=2*(q:ℤ) ∨ h=3*(q:ℤ) ∨ h=6*(q:ℤ))
    : False := by
  obtain ⟨w,eq',id⟩ := row_area N hn hf s x y en i j k l m n e f
  obtain ⟨dp,bp,np,hp'⟩ := row_length p _ u
  obtain ⟨_,bq,nq,hq'⟩ := row_length q _ v
  have nz : w≠0 := by
    intro e0
    rw [e0,zero_pow (by decide : 2≠0),mul_zero,add_zero] at id
    apply not_square_mixed p q hp hq lo different (i*l+3*j*m+3*k*n)
    · rw [id]
      exact dvd_mul_of_dvd_left dp _
    · rw [id]
      exact mul_dvd_mul bp bq
  have v1 : 1 ≤ w^2 := by have := sq_pos_of_ne_zero nz; omega
  have lower := mul_le_mul_of_nonneg_left v1 (show (0:ℤ)≤3*N by omega)
  have upper := mul_le_mul hp' hq' nq (by omega)
  have big : (12:ℤ)*p*q < N := by exact_mod_cast large
  linarith only [id,lower,upper,big,sq_nonneg (i*l+3*j*m+3*k*n)]

/- At a prime dividing the level use the line of the point
itself. When the first coordinate vanishes in the residue field
the line lies at infinity in our affine parameterization. -/
set_option maxHeartbeats 900000 in
private theorem ramified_row (p N : ℕ) (hp : p.Prime) (lo : 5 ≤ p)
    (hn : N%24=19) (hf : Squarefree N) (large : 2*p < N) (div : p ∣ N)
    (s x y : ℤ) (ps : 0 < s) (hy : 0 < y) (en : 3*s^2+x^2+y^2=(N:ℤ))
    (fixed : ∀ t u v : ℤ, 3*t^2+u^2+v^2=(N:ℤ) →
      (t=s ∨ t= -s) ∧ (u=x ∨ u= -x ∨ u=y ∨ u= -y)) :
    ∃ i j k : ℤ, i*s+j*x+k*y=0 ∧
      (let h : ℤ := i^2+3*j^2+3*k^2
       h=(p:ℤ) ∨ h=2*(p:ℤ) ∨ h=3*(p:ℤ) ∨ h=6*(p:ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have t := congrArg (fun z : ℤ => (z:ZMod p)) en
  push_cast at t
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr div] at t
  by_cases nz : (s:ZMod p)≠0
  · let u : ZMod p := -y/(s:ZMod p)
    let v : ZMod p := -x/(s:ZMod p)
    have ux : u*s= -y := div_mul_cancel₀ _ nz
    have vx : v*s= -x := div_mul_cancel₀ _ nz
    have norm : u^2+v^2= -3 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 nz)
      rw [add_mul,← mul_pow,← mul_pow,ux,vx,neg_sq,neg_sq]
      linear_combination t
    have ln : v*x+u*y=3*s := by
      apply mul_right_cancel₀ nz
      linear_combination (x:ZMod p)*vx+(y:ZMod p)*ux-t
    have three : (3:ZMod p)≠0 := by
      have h : ((3:ℕ):ZMod p)≠0 := by
        rw [Ne,ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
      exact_mod_cast h
    obtain ⟨i,j,k,e,d,_⟩ := exact_motion p N hp lo hn hf large s x y ps hy en fixed u v norm ln
      1 0 0 (by simpa using neg_ne_zero.mpr three)
    exact ⟨i,j,k,e,d⟩
  have nz := not_not.mp nz
  rw [nz,zero_pow (by decide : 2≠0),mul_zero,zero_add] at t
  have hx : (x:ZMod p)≠0 := by
    intro z
    have zy : (y:ZMod p)=0 := by
      rw [z,zero_pow (by decide : 2≠0),zero_add] at t
      exact sq_eq_zero_iff.mp t
    rcases primitive_seed p N hp hf s x y en with h|h|h
    · exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp nz)
    · exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)
    exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zy)
  have h4 := ZMod.mod_four_ne_three_of_sq_eq_neg_sq hx (eq_neg_of_add_eq_zero_left t)
  have two : (2:ZMod p)≠0 := by
    have h : ((2:ℕ):ZMod p)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact_mod_cast h
  have rigid (a b : ℤ) (z : 3*s^2+a^2+b^2=(N:ℤ)) := (fixed s a b z).2
  obtain ⟨a,b,n,ha,hb,line⟩ := pure_direction p hp lo h4 x y t
  obtain ⟨j,k,hjk,bjk,_,_⟩ := pure_equation p N hp two s x y a b en n ha hb rigid line
  refine ⟨0,j,k,by simpa using hjk,?_⟩
  dsimp only
  rw [zero_pow (by decide : 2≠0),zero_add]
  exact .inr (.inr bjk)

/-- If two distinct prime divisors leave a factor above twelve,
there are two normalized starting points. -/
theorem two_divisors (N p q : ℕ) (hn : N%24=19) (hf : Squarefree N)
    (hp : p.Prime) (hq : q.Prime) (lo : 5 ≤ p) (lt : p < q)
    (dp : p∣N) (dq : q∣N) (large : 12*p*q < N)
    (s x y : ℤ) (ps : 0 < s) (hy : 0 < y) (en : 3*s^2+x^2+y^2=(N:ℤ)) :
    ∃ t u v : ℤ, 0 < t ∧ 0 ≤ u ∧ 0 < v ∧ u%3=0 ∧ 3*t^2+u^2+v^2=(N:ℤ) ∧
      (s≠t ∨ x≠u) := by
  by_contra bad
  have unique (t u v : ℤ) (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 < v) (k : u%3=0)
      (e : 3*t^2+u^2+v^2=(N:ℤ)) : t=s ∧ u=x := by
    by_contra d
    exact bad ⟨t,u,v,ht,hu,hv,k,e,by omega⟩
  have shape := only_seed N hn s x y en unique
  have bd := Nat.mul_le_mul_right q (by omega : 2≤12*p)
  obtain ⟨i,j,k,e,d⟩ := ramified_row p N hp lo hn hf (by omega) dp s x y ps hy en shape
  obtain ⟨l,m,r,f,b⟩ := ramified_row q N hq (by omega) hn hf (by omega) dq s x y ps hy en shape
  exact mixed_obstruction p q N hp hq lo lt.ne hn hf large s x y en i j k l m r e f d b

private theorem triple_bound (c p q r : ℕ) (hc : 240000019 < c)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p < q) (qr : q < r) (dp : p∣c) (dq : q∣c) (dr : r∣c) : 12*p*q < c := by
  by_cases h : r≤12
  · have u := Nat.mul_le_mul (by omega : 12*p≤144) (by omega : q≤12)
    omega
  have cp : Nat.Coprime (p*q) r := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_primes hp hr).mpr (by omega),(Nat.coprime_primes hq hr).mpr qr.ne⟩
  have dv := cp.mul_dvd_of_dvd_of_dvd
    (((Nat.coprime_primes hp hq).mpr pq.ne).mul_dvd_of_dvd_of_dvd dp dq) dr
  have b := Nat.le_of_dvd (by omega) dv
  rw [show 12*p*q=p*q*12 by ring]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hp.pos hq.pos)) b

/-! ## Multipliers with conditions on the cofactor -/

private theorem reduce_cofactor
    (n m c : ℕ) (hn : 35 < n) (hm : 1 < m) (he : m*m*c=24*n+19)
    (useLarge : 240000019 < c → Squarefree c → 1 < a n) : 1 < a n := by
  by_cases small : c ≤ 240000019
  · exact bounded_cofactor n c m hn small he
  by_cases sf : Squarefree c
  · exact useLarge (by omega) sf
  obtain ⟨b,k,e,f⟩ := Nat.sq_mul_squarefree c
  rw [pow_two] at e
  have res : m*m*c%24=19 := by rw [he]; omega
  have hm' := divisor_ok res m ⟨m*c,Nat.mul_assoc ..⟩
  have hk := divisor_ok (base_residue m c res) k ⟨k*b,by rw [← Nat.mul_assoc,e]⟩
  have nk : k≠1 := by
    rintro rfl
    simp only [one_mul] at e
    exact sf (e ▸ f)
  have high : 25 ≤ m*k := Nat.mul_le_mul (by omega : 5 ≤ m) (by omega : 5 ≤ k)
  apply large_multiplier n (m*k) (by omega)
  refine ⟨b,?_⟩
  rw [← he,← e]
  ring

/-- Three distinct prime divisors of the cofactor suffice for
every nontrivial square multiplier. -/
theorem three_prime_divisors
    (n m c p q r : ℕ) (hn : 35 < n) (hm : 1 < m) (he : m*m*c=24*n+19)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p < q) (qr : q < r) (dp : p∣c) (dq : q∣c) (dr : r∣c) : 1 < a n := by
  apply reduce_cofactor n m c hn hm he
  intro big hf
  have level := base_residue m c (by rw [he]; omega)
  have lo : 5 ≤ p := by
    have := divisor_ok level p dp
    have := hp.two_le
    omega
  have bound := triple_bound c p q r big hp hq hr pq qr dp dq dr
  obtain ⟨s,x,y,hs,hx,hy,h3,_,e⟩ := signed_ternary c level
  obtain ⟨t,u,v,ht,hu,hv,k3,f,d⟩ := two_divisors c p q level hf hp hq lo pq dp dq bound s x y hs hy e
  exact two_seed_multiplier n m c hm he s x y t u v hs hx hy h3 ht hu hv k3 d e f

/-! ## Composite cofactors and the form of discriminant −12 -/

/- For a large composite level the least prime divisor produces
a short equation. On x=0 use the second normal (0,2,0) of length
12. On x=3y the normal (0,1,−3) has length 30. -/
private theorem small_ramified (N : ℕ) (hn : N%24=19)
    (big : 240000019 < N) (comp : ¬N.Prime) :
    (N.minFac).Prime ∧ 5 ≤ N.minFac ∧ 60*N.minFac < N := by
  have hp := Nat.minFac_prime (show N≠1 by omega)
  have lo : 5 ≤ N.minFac := by
    have := divisor_ok hn N.minFac (Nat.minFac_dvd N)
    have := hp.two_le
    omega
  refine ⟨hp,lo,?_⟩
  have low := Nat.minFac_sq_le_self (by omega : 0 < N) comp
  by_cases h : N.minFac≤60
  · omega
  have d := Nat.mul_lt_mul_of_pos_right (by omega : 60 < N.minFac) hp.pos
  rw [pow_two] at low
  exact lt_of_lt_of_le d low

set_option maxHeartbeats 520000 in
private theorem narrow_composite (N : ℕ) (hn : N%24=19)
    (big : 240000019 < N) (hf : Squarefree N) (comp : ¬N.Prime)
    (s x y : ℤ) (ps : 0 < s) (hy : 0 < y) (en : 3*s^2+x^2+y^2=(N:ℤ))
    (bin : x=0 ∨ (x=3*y ∧ ¬5∣N)) :
    ∃ t u v : ℤ, 0 < t ∧ 0 ≤ u ∧ 0 < v ∧ u%3=0 ∧ 3*t^2+u^2+v^2=(N:ℤ) ∧
      (s≠t ∨ x≠u) := by
  by_contra bad
  have unique (t u v : ℤ) (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 < v) (k : u%3=0)
      (e : 3*t^2+u^2+v^2=(N:ℤ)) : t=s ∧ u=x := by
    by_contra d
    exact bad ⟨t,u,v,ht,hu,hv,k,e,by omega⟩
  have shape := only_seed N hn s x y en unique
  obtain ⟨hp,lo,large⟩ := small_ramified N hn big comp
  have dp := Nat.minFac_dvd N
  obtain ⟨i,j,k,e,d⟩ := ramified_row _ N hp lo hn hf (by omega) dp s x y ps hy en shape
  rcases bin with r|⟨r,h⟩
  · exact mixed_obstruction _ 2 N hp (by decide) lo (by omega) hn hf (by omega)
      s x y en i j k 0 2 0 e (by omega) d (by decide)
  have ne : N.minFac≠5 := by
    intro t
    exact h (t ▸ dp)
  exact mixed_obstruction _ 5 N hp (by decide) lo ne hn hf (by omega)
    s x y en i j k 0 1 (-3) e (by omega) d (by decide)

/-- A composite cofactor suffices for the multiplier seven.
For five we can allow every composite cofactor prime to five. -/
theorem composite_factor
    (n m c : ℕ) (hn : 35 < n) (hm : m=7 ∨ (m=5 ∧ ¬5∣c))
    (he : m*m*c=24*n+19) (hc : ¬c.Prime) : 1 < a n := by
  have gt : 1 < m := by omega
  apply reduce_cofactor n m c hn gt he
  intro big sf
  have level := base_residue m c (by rw [he]; omega)
  obtain ⟨s,x,y,hs,hx,hy,h3,_,e⟩ := signed_ternary c level
  by_cases bin : x=0 ∨ (x=3*y ∧ ¬5∣c)
  · obtain ⟨t,u,v,ht,hu,hv,k3,f,d⟩ := narrow_composite c level big sf hc s x y hs hy e bin
    exact two_seed_multiplier n m c gt he s x y t u v hs hx hy h3 ht hu hv k3 d e f
  have tot : (m:ℤ)^2*(3*s^2+x^2+y^2) = ((24*n+19:ℕ):ℤ) := by
    rw [e,← he,pow_two,Nat.cast_mul,Nat.cast_mul]
  have xp : 0 < x := by omega
  apply count_points
  rcases hm with rfl|⟨rfl,pr⟩
  · exact lift_seven _ (by omega) s x y hs xp hy h3 (by simpa only [Nat.cast_ofNat] using tot)
  have ne : x≠3*y := fun eq => bin (.inr ⟨eq,pr⟩)
  exact lift_five _ (by omega) s x y hs xp hy h3 ne (by simpa only [Nat.cast_ofNat] using tot)

/-- A composite cofactor represented by the binary form of
discriminant −12 works for every nontrivial square multiplier. -/
theorem binary_cofactor
    (n m c : ℕ) (hn : 35 < n) (hm : 1 < m) (he : m*m*c=24*n+19)
    (hc : ¬c.Prime) (s y : ℤ) (eq : y^2+3*s^2=(c:ℤ)) : 1 < a n := by
  apply reduce_cofactor n m c hn hm he
  intro big sf
  have level := base_residue m c (by rw [he]; omega)
  have e : 3*s^2+(0:ℤ)^2+y^2=(c:ℤ) := by linarith only [eq]
  obtain ⟨hs,hy,_⟩ := positive_coords c level s 0 y (by decide) e
  have nat : 3*(s.natAbs:ℤ)^2+(0:ℤ)^2+(y.natAbs:ℤ)^2=(c:ℤ) := by
    rwa [Int.natAbs_sq,Int.natAbs_sq]
  obtain ⟨t,u,v,ht,hu,hv,k3,f,d⟩ := narrow_composite c level big sf hc s.natAbs 0 y.natAbs
    hs hy nat (.inl rfl)
  exact two_seed_multiplier n m c hm he s.natAbs 0 y.natAbs t u v hs (by decide) hy
    (by decide) ht hu hv k3 d nat f

/- In the direction (u,0) for u²=−3 our quaternion is already
supported in one binary plane. -/
private theorem binary_residue (p : ℕ) (hp : p.Prime)
    (lo : 5 ≤ p) (u : ZMod p) (sq : u^2= -3) : ∃ a b : ℤ, a^2+3*b^2=(p:ℤ) := by
  obtain ⟨A,B,C,D,H,k,_⟩ := prescribed_norm p hp lo u 0 (by rw [sq]; ring)
  have dv : (p:ℤ) ∣ A^2+3*C^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [k,zero_mul,sub_zero,mul_pow,sq]
    ring
  by_cases h : A^2+3*C^2=0
  · exact ⟨B,D,by linarith only [H,h]⟩
  have b : A^2+3*C^2≤(p:ℤ) := by linarith only [H,sq_nonneg B,sq_nonneg D]
  have t := Int.le_of_dvd (show 0 < A^2+3*C^2 by
    have := sq_nonneg A
    have := sq_nonneg C
    omega) dv
  exact ⟨A,C,le_antisymm b t⟩

set_option maxHeartbeats 490000 in
private theorem binary_prime (p : ℕ) (hp : p.Prime)
    (lo : 5 ≤ p) (one : p%3=1) : ∃ a b : ℤ, a^2+3*b^2=(p:ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (3:ℕ).Prime := ⟨by decide⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3
    (by rw [ZMod.card_units]; omega)
  have nz : (z:ZMod p)≠1 := by
    intro h
    have h' : z=1 := Units.ext h
    rw [h',orderOf_one] at hz
    omega
  have hc : (z:ZMod p)^3=1 := by
    have e : z^3=1 := hz ▸ pow_orderOf_eq_one z
    simpa using congrArg (fun w : (ZMod p)ˣ => (w:ZMod p)) e
  have tri : (z:ZMod p)^2+z+1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr nz)
    linear_combination hc
  let u : ZMod p := 2*z+1
  have sq : u^2= -3 := by
    unfold u
    linear_combination 4*tri
  exact binary_residue p hp lo u sq

/-- Two primes congruent to one modulo three suffice for the
cofactor, with every nontrivial square multiplier. -/
theorem binary_product
    (n m p q : ℕ) (hn : 35 < n) (hm : 1 < m) (he : m*m*(p*q)=24*n+19)
    (hp : p.Prime) (hq : q.Prime) (rp : p%3=1) (rq : q%3=1) : 1 < a n := by
  have r := base_residue m (p*q) (by rw [he]; omega)
  have lo : 5 ≤ p := by
    have := divisor_ok r p (dvd_mul_right _ _)
    have := hp.two_le
    omega
  have lq : 5 ≤ q := by
    have := divisor_ok r q (dvd_mul_left _ _)
    have := hq.two_le
    omega
  have nc : ¬(p*q).Prime := by
    intro h
    have := (Nat.dvd_prime h).mp (dvd_mul_right p q)
    have := Nat.mul_lt_mul_of_pos_left (by omega : 1 < q) hp.pos
    omega
  obtain ⟨u,v,up⟩ := binary_prime p hp lo rp
  obtain ⟨w,z,wq⟩ := binary_prime q hq lq rq
  apply binary_cofactor n m (p*q) hn hm he nc (u*z+v*w) (u*w-3*v*z)
  rw [Nat.cast_mul,← up,← wq]
  ring

/-- A convenient test on any cofactor, without requiring its
factorization. The size restriction disappears through p=26832. -/
theorem split_cofactor
    (n m c p : ℕ) (hn : 35 < n) (hm : 1 < m) (he : m*m*c=24*n+19)
    (hp : p.Prime) (lo : 5 ≤ p) (hi : p≤26832 ∨ p^2<3*c ∨ ∃ q : ℕ, q.Prime ∧ q ∣ c ∧ 2*p < q)
    (split : ∃ a : ZMod p, a≠0 ∧ a^2= -3*(c:ZMod p)) : 1 < a n := by
  apply reduce_cofactor n m c hn hm he
  intro big sf
  refine small_split_prime n m c p hm he sf ?_ hp lo split
  rcases hi with h|h
  · exact .inl (lt_of_le_of_lt (Nat.pow_le_pow_left h 2) (by omega : 26832^2<3*c))
  exact h

/-- At every nonsquarefree level above the stated threshold,
one split prime from 5 through 26832 suffices. -/
theorem one_prime
    (n p : ℕ) (hn : 35 < n) (sq : ¬Squarefree (24*n+19))
    (hp : p.Prime) (lo : 5 ≤ p) (hi : p≤26832)
    (split : ∃ a : ZMod p, a≠0 ∧ a^2= -3*((24*n+19:ℕ):ZMod p)) : 1 < a n := by
  obtain ⟨c,m,e,hf⟩ := Nat.sq_mul_squarefree (24*n+19)
  rw [pow_two] at e
  have gt : 1 < m := by
    by_contra h
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl
    · simp at e
    · simp only [one_mul] at e
      exact sq (e ▸ hf)
  apply split_cofactor n m c p hn gt e hp lo (.inl hi)
  obtain ⟨a,ha,v⟩ := split
  have : Fact p.Prime := ⟨hp⟩
  rw [← e] at v
  push_cast at v
  have nz : (m:ZMod p)≠0 := by
    intro z
    rw [z,zero_mul,zero_mul,mul_zero] at v
    exact ha (sq_eq_zero_iff.mp v)
  refine ⟨a/m,div_ne_zero ha nz,?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero 2 nz)]
  linear_combination v

/-- A version for cofactors that split at 5 or 7, using just
residue classes. The index bound is automatic in these classes. -/
theorem split_multiplier
    (n m c : ℕ) (hm : 1 < m) (he : m*m*c=24*n+19)
    (test : (c%5=2 ∨ c%5=3) ∨ (c%7=1 ∨ c%7=2 ∨ c%7=4)) : 1 < a n := by
  have res : m*m*c%24=19 := by rw [he]; omega
  have h := divisor_ok res m ⟨m*c,Nat.mul_assoc ..⟩
  have r := base_residue m c res
  have cm : 43 ≤ c := by omega
  have mn : 5 ≤ m := by omega
  have ll := Nat.mul_le_mul (Nat.mul_le_mul mn mn) cm
  have hn : 35 < n := by omega
  rcases test with h|h
  · apply split_cofactor n m c 5 hn hm he (by decide) le_rfl (.inl (by decide))
    rw [← ZMod.natCast_mod c 5]
    rcases h with h|h <;> rw [h]
    · exact ⟨2,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
  · apply split_cofactor n m c 7 hn hm he (by decide) (by decide) (.inl (by decide))
    rw [← ZMod.natCast_mod c 7]
    rcases h with h|h|h <;> rw [h]
    · exact ⟨2,by decide,by decide⟩
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨3,by decide,by decide⟩

/-- On every nonsquarefree level it suffices that −3N be a
nonzero square at either 5 or 7. -/
theorem one_split
    (n : ℕ) (sq : ¬Squarefree (24*n+19))
    (test : ((24*n+19)%5=2 ∨ (24*n+19)%5=3) ∨
      ((24*n+19)%7=1 ∨ (24*n+19)%7=2 ∨ (24*n+19)%7=4)) : 1 < a n := by
  obtain ⟨c,m,e,hf⟩ := Nat.sq_mul_squarefree (24*n+19)
  rw [pow_two] at e
  have gt : 1 < m := by
    by_contra h
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl
    · simp at e
    · simp only [one_mul] at e
      exact sq (e ▸ hf)
  apply split_multiplier n m c gt e
  rw [← e] at test
  exact Or.imp (descend_split m c).1 (descend_split m c).2 test

/-- The multiplicity bound holds in six residue classes modulo 35.
It applies to arbitrary square multiples as well as squarefree levels. -/
theorem split_primes (n : ℕ) (hn : 35 < n)
    (h5 : (24*n+19)%5=2 ∨ (24*n+19)%5=3)
    (h7 : (24*n+19)%7=1 ∨ (24*n+19)%7=2 ∨ (24*n+19)%7=4) : 1 < a n := by
  obtain ⟨c,m,he,hf⟩ := Nat.sq_mul_squarefree (24*n+19)
  rw [pow_two] at he
  by_cases h : c ≤ 240000019
  · exact bounded_cofactor n c m hn h he
  have res : m*m*c % 24 = 19 := by omega
  have r := base_residue m c res
  obtain ⟨ho,hu⟩ := divisor_ok res m ⟨m*c,Nat.mul_assoc ..⟩
  have p := (descend_split m c).1 (by rw [he]; exact h5)
  have q := (descend_split m c).2 (by rw [he]; exact h7)
  obtain ⟨s,x,y,hs,hy,hlt,h3,k3,eq⟩ := split_region c r p q
  obtain ⟨t,u,v,ht,hv,hl,hu',eq',diff⟩ :=
    second_region c (by omega) r hf p q s x y hs hy hlt h3 k3 eq
  apply count_points
  rw [← he]
  apply scale_points c m (by omega) ho hu
  exact angle_pair c r s x y t u v eq eq' h3 hu'
    (by clear * - hy hlt; omega) (by clear * - hv hl; omega) (by clear * - hs ht diff; omega)

/-- A version of the preceding result directly in terms of n. -/
theorem six_progressions (n : ℕ) (hn : 35 < n)
    (h : n%35=1 ∨ n%35=2 ∨ n%35=6 ∨ n%35=16 ∨ n%35=22 ∨ n%35=27) :
    1 < a n := by
  apply split_primes n hn <;> omega

private theorem descend_split17 (m c : ℕ) (h : m*m*c%17=3 ∨ m*m*c%17=5 ∨ m*m*c%17=6 ∨ m*m*c%17=7 ∨ m*m*c%17=10 ∨ m*m*c%17=11 ∨ m*m*c%17=12 ∨ m*m*c%17=14) :
    c%17=3 ∨ c%17=5 ∨ c%17=6 ∨ c%17=7 ∨ c%17=10 ∨ c%17=11 ∨ c%17=12 ∨ c%17=14 := by
  have e : (m%17*(m%17)*(c%17))%17=m*m*c%17 := by
    rw [Nat.mul_mod (m%17*(m%17)),Nat.mod_mod,← Nat.mul_mod m m 17,← Nat.mul_mod]
  have t : ∀ i j : Fin 17, (i.val*i.val*j.val%17=3 ∨ i.val*i.val*j.val%17=5 ∨ i.val*i.val*j.val%17=6 ∨ i.val*i.val*j.val%17=7 ∨ i.val*i.val*j.val%17=10 ∨ i.val*i.val*j.val%17=11 ∨ i.val*i.val*j.val%17=12 ∨ i.val*i.val*j.val%17=14) →
      j.val=3 ∨ j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=10 ∨ j.val=11 ∨ j.val=12 ∨ j.val=14 := by decide +kernel
  exact t ⟨m%17,by omega⟩ ⟨c%17,by omega⟩ (by dsimp; rw [e]; exact h)

/-- The multiplicity bound also holds in sixteen classes modulo 85. -/
theorem split_primes_17 (n : ℕ) (hn : 35 < n)
    (h5 : (24*n+19)%5=2 ∨ (24*n+19)%5=3)
    (h17 : (24*n+19)%17=3 ∨ (24*n+19)%17=5 ∨ (24*n+19)%17=6 ∨ (24*n+19)%17=7 ∨ (24*n+19)%17=10 ∨ (24*n+19)%17=11 ∨ (24*n+19)%17=12 ∨ (24*n+19)%17=14) : 1 < a n := by
  obtain ⟨c,m,he,hf⟩ := Nat.sq_mul_squarefree (24*n+19)
  rw [pow_two] at he
  by_cases h : c ≤ 240000019
  · exact bounded_cofactor n c m hn h he
  have res : m*m*c % 24 = 19 := by omega
  have r := base_residue m c res
  obtain ⟨ho,hu⟩ := divisor_ok res m ⟨m*c,Nat.mul_assoc ..⟩
  have p := (descend_split m c).1 (by rw [he]; exact h5)
  have q := descend_split17 m c (by rw [he]; exact h17)
  obtain ⟨s,x,y,hs,hy,hlt,h3,k3,eq⟩ := split_region_17 c r p q
  obtain ⟨t,u,v,ht,hv,hl,hu',eq',diff⟩ :=
    second_region_17 c (by omega) r hf p q s x y hs hy hlt h3 k3 eq
  apply count_points
  rw [← he]
  apply scale_points c m (by omega) ho hu
  exact angle_pair c r s x y t u v eq eq' h3 hu'
    (by clear * - hy hlt; omega) (by clear * - hv hl; omega) (by clear * - hs ht diff; omega)

/-- The second prime pair in terms of n. -/
theorem sixteen_progressions (n : ℕ) (hn : 35 < n)
    (h : n%85 ∈ [6,11,16,22,26,32,37,42,56,57,62,66,67,71,76,77]) : 1 < a n := by
  have table : ∀ i : Fin 85, i.val ∈ [6,11,16,22,26,32,37,42,56,57,62,66,67,71,76,77] →
      ((24*i.val+19)%5=2 ∨ (24*i.val+19)%5=3) ∧
      ((24*i.val+19)%17=3 ∨ (24*i.val+19)%17=5 ∨ (24*i.val+19)%17=6 ∨ (24*i.val+19)%17=7 ∨ (24*i.val+19)%17=10 ∨ (24*i.val+19)%17=11 ∨ (24*i.val+19)%17=12 ∨ (24*i.val+19)%17=14) := by decide +kernel
  have t := table ⟨n%85,by omega⟩ h
  dsimp only at t
  simp only [show (24*(n%85)+19)%5=(24*n+19)%5 by omega,
    show (24*(n%85)+19)%17=(24*n+19)%17 by omega] at t
  exact split_primes_17 n hn t.1 t.2

/-- The union of the two families over one common period. -/
theorem covered_progressions :
    ((List.range 595).filter fun r =>
      decide (r%35 ∈ [1,2,6,16,22,27] ∨ r%85 ∈ [6,11,16,22,26,32,37,42,56,57,62,66,67,71,76,77])).length=166 := by
  decide +kernel

/-! ## Moving between circles of fixed first coordinate -/

/- On a circle of fixed first coordinate, rotate or reflect the last
two coordinates. If a second numerator of length at most d*x can
be formed, a lower bound on the original angle follows. -/
set_option maxHeartbeats 550000 in
private theorem angular_bound (x y d a b : ℤ) (hx : 0 ≤ x) (hy : 0 < y)
    (hd : 0 < d) (n : a^2+b^2=d^2) (nz : b≠0)
    (test : |a*x+b*y| ≤ d*x) : x^2+y^2≤2*d*x^2 := by
  have lt : |a| < d := by
    by_contra bad
    have l := pow_le_pow_left₀ hd.le (show d≤|a| by omega) 2
    rw [sq_abs] at l
    have := sq_pos_of_ne_zero nz
    omega
  have small : |b| *y ≤ (d+|a|)*x := by
    rw [add_mul]
    have r := abs_sub (a*x+b*y) (a*x)
    rw [add_sub_cancel_left, abs_mul b y, abs_mul a x, abs_of_nonneg hx, abs_of_pos hy] at r
    omega
  have e := pow_le_pow_left₀ (mul_nonneg (abs_nonneg b) hy.le) small 2
  rw [mul_pow,sq_abs,mul_pow] at e
  have bound : (d-|a|)*(x^2+y^2)≤2*d*x^2 := by
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg hd (abs_nonneg a))
    have z : |a|^2+b^2=d^2 := by rwa [sq_abs]
    linarith only [e,congrArg (fun t : ℤ => t*y^2) z]
  have l := mul_le_mul_of_nonneg_right (by omega : 1 ≤ d-|a|)
    (add_nonneg (sq_nonneg x) (sq_nonneg y))
  omega

set_option maxHeartbeats 900000 in
/-- Suppose the coordinate divisible by three is maximal on its
circle. Every prime 1 modulo 4 dividing the two-square sum imposes
a quantitative lower bound on that coordinate. -/
theorem circle_prime_bound (x y : ℤ) (hx : 0 ≤ x) (hy : 0 < y)
    (h3 : x%3=0)
    (peak : ∀ u v : ℤ, u%3=0 → u^2+v^2=x^2+y^2 → u ≤ x)
    (p : ℕ) (hp : p.Prime) (h4 : p%4=1) (dv : (p:ℤ)∣x^2+y^2) :
    x^2+y^2≤2*p*x^2 := by
  have : Fact p.Prime := ⟨hp⟩
  have lo : 5 ≤ p := by have := hp.two_le; omega
  have eq : (x:ZMod p)^2+y^2=0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at dv
    push_cast at dv
    exact dv
  obtain ⟨a,b,n,ha,hb,line⟩ := pure_direction p hp lo (by omega) x y eq
  obtain ⟨h,r⟩ : (p:ℤ)∣a*x+b*y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact line
  let u := x-2*a*h
  let v := y-2*b*h
  have e : u^2+v^2=x^2+y^2 := by
    unfold u v
    linear_combination 4*h^2*n-4*h*r
  have first (i j : ℤ) (z : i%3=0) (g : i^2+j^2=x^2+y^2) :
      |(p:ℤ)*i| ≤ p*x := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg p)]
    apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg p)
    exact abs_le.mpr ⟨by have := peak (-i) j (by omega) (by rwa [neg_sq]); omega,
      peak i j z g⟩
  have pos : 0<(p:ℤ) := by omega
  by_cases z : u%3=0
  · apply angular_bound x y p (b^2-a^2) (-2*a*b) hx hy pos
    · rw [← n]
      ring
    · have na : a≠0 := by intro H; exact ha (by rw [H,Int.cast_zero])
      have nb : b≠0 := by intro H; exact hb (by rw [H,Int.cast_zero])
      exact mul_ne_zero (mul_ne_zero (by decide) na) nb
    have id : (b^2-a^2)*x+(-2*a*b)*y=(p:ℤ)*u := by
      unfold u
      linear_combination x*n-2*a*r
    rw [id]
    exact first u v z e
  have z' : v%3=0 := by
    have r₁ := square_three u
    have r₂ := square_three v
    have r₃ := square_three x
    have r₄ := square_three y
    omega
  apply angular_bound x y p (-2*a*b) (a^2-b^2) hx hy pos
  · rw [← n]
    ring
  · have := hp.eq_two_or_odd
    omega
  have id : (-2*a*b)*x+(a^2-b^2)*y=(p:ℤ)*v := by
    unfold v
    linear_combination y*n-2*b*r
  rw [id]
  exact first v u z' (by rwa [add_comm])

/- Select the integral orientation of a rotation at a prime power.
The unused orientation is required to have first numerator prime to p. -/
set_option maxHeartbeats 500000 in
private theorem lift_turn (p k : ℕ) (hp : p.Prime)
    (x y d a b : ℤ) (pow : d=(p:ℤ)^k) (len : a^2+b^2=d^2)
    (level : d∣x^2+y^2) (other : ¬(p:ℤ)∣a*x-b*y) :
    d∣a*x+b*y ∧ d∣a*y-b*x := by
  have cop : Int.gcd d (a*x-b*y)=1 := by
    rw [Int.gcd_def,pow,Int.natAbs_pow,Int.natAbs_natCast]
    have h : p.Coprime (a*x-b*y).natAbs := by
      apply hp.coprime_iff_not_dvd.mpr
      intro l
      exact other (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr l))
    exact h.pow_left k
  have f : d∣d^2 := by rw [pow_two]; exact dvd_mul_right _ _
  constructor
  · apply Int.dvd_of_dvd_mul_right_of_gcd_one _ cop
    rw [show (a*x-b*y)*(a*x+b*y)=d^2*x^2-b^2*(x^2+y^2) by rw [← len]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left f _) (dvd_mul_of_dvd_right level _)
  apply Int.dvd_of_dvd_mul_right_of_gcd_one _ cop
  rw [show (a*x-b*y)*(a*y-b*x)=d^2*(x*y)-a*b*(x^2+y^2) by rw [← len]; ring]
  exact dvd_sub (dvd_mul_of_dvd_left f _) (dvd_mul_of_dvd_right level _)

set_option maxHeartbeats 450000 in
private theorem circle_turn (x y d a b : ℤ) (hd : 0 < d)
    (h3 : x%3=0) (len : a^2+b^2=d^2)
    (b3 : b%3=0) (d3 : d%3≠0)
    (dv : d∣a*x+b*y ∧ d∣a*y-b*x) :
    ∃ u v : ℤ, u%3=0 ∧ u^2+v^2=x^2+y^2 ∧ a*x+b*y=d*u ∧ a*y-b*x=d*v := by
  obtain ⟨⟨u,h⟩,⟨v,g⟩⟩ := dv
  refine ⟨u,v,?_,?_,h,g⟩
  · have e : (a*x+b*y)%3=0 := by
      rw [Int.add_emod,Int.mul_emod a x,Int.mul_emod b y,h3,b3]
      simp
    rw [h,Int.mul_emod] at e
    rcases (show d%3=1 ∨ d%3=2 by omega) with t|t <;> rw [t] at e <;> omega
  apply mul_left_cancel₀ (pow_ne_zero 2 hd.ne')
  calc
    _ = (a*x+b*y)^2+(a*y-b*x)^2 := by rw [h,g]; ring
    _ = _ := by rw [← len]; ring

set_option maxHeartbeats 550000 in
/-- A maximal but unfavorable point excludes two prime powers from
the sum of the last two squares. Use the rotations of denominators
13, 125 and 169 with positive first numerator. -/
theorem circle_exclusions (x y : ℤ) (hx : 0 ≤ x) (lt : x < y)
    (h3 : x%3=0) (bad : ¬5∣4*x+3*y)
    (peak : ∀ u v : ℤ, u%3=0 → u^2+v^2=x^2+y^2 → u ≤ x) :
    (¬125∣x^2+y^2) ∧ (¬169∣x^2+y^2) := by
  have n : ¬13∣5*x+12*y := by
    intro g
    obtain ⟨u,v,z,e,t,_⟩ := circle_turn x y 13 5 12 (by decide) h3 (by decide)
      (by decide) (by decide) ⟨g,by omega⟩
    have := peak u v z e
    omega
  constructor
  · intro g
    have f := lift_turn 5 3 (by decide) x y 125 44 117 (by decide) (by decide) g (by omega)
    obtain ⟨u,v,z,e,t,_⟩ := circle_turn x y 125 44 117 (by decide) h3 (by decide)
      (by decide) (by decide) f
    have := peak u v z e
    omega
  intro g
  have f := lift_turn 13 2 (by decide) x y 169 119 120 (by decide) (by decide) g (by omega)
  obtain ⟨u,v,z,e,t,_⟩ := circle_turn x y 169 119 120 (by decide) h3 (by decide)
    (by decide) (by decide) f
  have := peak u v z e
  omega

set_option maxHeartbeats 500000 in
/-- At a unique favorable point of a fixed circle, divisibility
of the two-square sum by 625 leaves just two possible slopes. -/
theorem circle_unique_five (x y : ℤ) (hy : 0 < y) (lt : y < x) (h3 : x%3=0)
    (rest : ¬5∣4*x+3*y ∨ x=3*y)
    (un : ∀ u v : ℤ, 0 ≤ v → v < u → u%3=0 → u^2+v^2=x^2+y^2 → u=x)
    (dv : 625∣x^2+y^2) : x=3*y ∨ 7*x=24*y := by
  rcases rest with g|g
  · have f := lift_turn 5 4 (by decide) x y 625 527 336 (by decide) (by decide) dv (by omega)
    obtain ⟨u,v,z,e,t,r⟩ := circle_turn x y 625 527 336 (by decide) h3 (by decide)
      (by decide) (by decide) f
    have h := un u |v| (abs_nonneg _) (abs_lt.mpr (by constructor <;> omega)) z
      (by rwa [sq_abs])
    omega
  exact .inl g

/- For a prime denominator, integrality of one coordinate of the
rotation implies integrality of the other. -/
private theorem other_numerator (p : ℕ) (hp : p.Prime) (x y a b : ℤ)
    (len : a^2+b^2=(p:ℤ)^2) (h : (p:ℤ)∣a*x+b*y) :
    (p:ℤ)∣a*y-b*x := by
  have : Fact p.Prime := ⟨hp⟩
  have sq : (p:ℤ)∣(a*y-b*x)^2 := by
    rw [show (a*y-b*x)^2=(p:ℤ)*((p:ℤ)*(x^2+y^2))-(a*x+b*y)^2 by
      linear_combination (x^2+y^2)*len]
    exact dvd_sub (dvd_mul_right _ _) (dvd_pow h (by decide))
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_pow] at sq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact sq_eq_zero_iff.mp sq

private theorem no_positive (x y d a b : ℤ) (hx : 0 ≤ x) (lt : x < y)
    (h3 : x%3=0) (hd : 0 < d) (d3 : d%3≠0) (ha : 0 ≤ a) (hb : 0 < b)
    (len : a^2+b^2=d^2) (b3 : b%3=0)
    (peak : ∀ u v : ℤ, u%3=0 → u^2+v^2=x^2+y^2 → u ≤ x)
    (dv : d∣a*x+b*y ∧ d∣a*y-b*x) : False := by
  obtain ⟨u,v,z,e,t,_⟩ := circle_turn x y d a b hd h3 len b3 d3 dv
  have ge : d ≤ a+b := by nlinarith only [hd,ha,hb,len,mul_nonneg ha hb.le]
  linarith only [mul_le_mul_of_nonneg_right ge hx,mul_lt_mul_of_pos_left lt hb,
    mul_le_mul_of_nonneg_left (peak u v z e) hd.le,t]

/- At a maximal unfavorable point, each turn has a definite
orientation. The next argument retains integrality even if the new
prime divides the product of previous denominators. -/
private theorem cancel_turn (p : ℕ) (hp : p.Prime) (P w z : ℤ)
    (pos : 0 < P) (nw : ¬(p:ℤ)∣w) (d : P∣z) (t : P*p∣w*z) : P*p∣z := by
  obtain ⟨u,rfl⟩ := d
  obtain ⟨v,e⟩ := t
  have g : Int.gcd (p:ℤ) w=1 := by
    rw [Int.gcd_def,Int.natAbs_natCast]
    exact hp.coprime_iff_not_dvd.mpr (fun h =>
      nw (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)))
  have q : (p:ℤ)∣u := by
    apply Int.dvd_of_dvd_mul_right_of_gcd_one _ g
    exact ⟨v,mul_left_cancel₀ pos.ne' (by rw [mul_left_comm P w u,←mul_assoc P (p:ℤ),e])⟩
  exact mul_dvd_mul (dvd_refl _) q

set_option maxHeartbeats 1300000 in
private theorem compose_turn (p : ℕ) (hp : p.Prime) (x y P A B a b : ℤ)
    (pos : 0 < P) (nw : ¬(p:ℤ)∣a*x+b*y) (len : a^2+b^2=(p:ℤ)^2)
    (h : P*p∣x^2+y^2) (u : P∣A*x-B*y) (v : P∣A*y+B*x) :
    P*p∣(A*a-B*b)*x-(A*b+B*a)*y ∧ P*p∣(A*a-B*b)*y+(A*b+B*a)*x := by
  have scale (z : ℤ) (g : P∣z) : P*p∣(p:ℤ)^2*(x*z) := by
    rw [show (p:ℤ)^2*(x*z) = z*p*((p:ℤ)*x) by ring]
    exact dvd_mul_of_dvd_left (mul_dvd_mul g (dvd_refl _)) _
  constructor
  · apply cancel_turn p hp P (a*x+b*y) _ pos nw
    · rw [show (A*a-B*b)*x-(A*b+B*a)*y=a*(A*x-B*y)-b*(A*y+B*x) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right u _) (dvd_mul_of_dvd_right v _)
    rw [show (a*x+b*y)*((A*a-B*b)*x-(A*b+B*a)*y) =
      (p:ℤ)^2*(x*(A*x-B*y))-(A*b^2+B*a*b)*(x^2+y^2) by rw [←len]; ring]
    exact dvd_sub (scale _ u) (dvd_mul_of_dvd_right h _)
  apply cancel_turn p hp P (a*x+b*y) _ pos nw
  · rw [show (A*a-B*b)*y+(A*b+B*a)*x=a*(A*y+B*x)+b*(A*x-B*y) by ring]
    exact dvd_add (dvd_mul_of_dvd_right v _) (dvd_mul_of_dvd_right u _)
  rw [show (a*x+b*y)*((A*a-B*b)*y+(A*b+B*a)*x) =
    (p:ℤ)^2*(x*(A*y+B*x))+(A*a*b-B*b^2)*(x^2+y^2) by rw [←len]; ring]
  exact dvd_add (scale _ v) (dvd_mul_of_dvd_right h _)

private theorem inside_turn (x y P A B : ℤ) (hx : 0 ≤ x) (lt : x < y)
    (h3 : x%3=0) (peak : ∀ u v : ℤ, u%3=0 → u^2+v^2=x^2+y^2 → u ≤ x)
    (pos : 0 < P) (nz : P%3≠0) (bp : 0 < B) (z : B%3=0)
    (len : A^2+B^2=P^2) (d : P∣A*x-B*y ∧ P∣A*y+B*x) :
    0 < A ∧ B*y≤(P+A)*x := by
  have neg : P∣-A*x+B*y ∧ P∣-A*y-B*x := by
    rw [show -A*x+B*y= -(A*x-B*y) by ring, show -A*y-B*x= -(A*y+B*x) by ring]
    exact ⟨dvd_neg.mpr d.1,dvd_neg.mpr d.2⟩
  have n : (-A)^2+B^2=P^2 := by rwa [neg_sq]
  constructor
  · by_contra! bad
    exact no_positive x y P (-A) B hx lt h3 pos nz (neg_nonneg.mpr bad) bp n z peak neg
  obtain ⟨u,v,k,e,h,_⟩ := circle_turn x y P (-A) B pos h3 n z nz neg
  linarith only [h,mul_le_mul_of_nonneg_left (peak u v k e) pos.le]

/- Multiply any list of first-quadrant Pythagorean rotations,
allowing a prime as many times as its multiplicity in the sum of
squares. On an unfavorable maximal point the product stays in the
first quadrant and its angle is at most twice the angle from the
vertical axis. This holds for every sublist as well. -/
set_option maxHeartbeats 1500000 in
theorem circle_product_bound (x y : ℤ) (hx : 0 ≤ x) (lt : x < y) (h3 : x%3=0)
    (peak : ∀ u v : ℤ, u%3=0 → u^2+v^2=x^2+y^2 → u ≤ x) :
    let F := fun l : List (ℕ × ℤ × ℤ) =>
      l.foldr (fun t (r : ℤ × ℤ × ℤ) =>
        (r.1*t.1,r.2.1*t.2.1-r.2.2*t.2.2,r.2.1*t.2.2+r.2.2*t.2.1)) (1,1,0)
    ∀ l, (∀ t ∈ l, t.1.Prime ∧ (t.1:ℤ)%3≠0 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
      t.2.2%3=0 ∧ t.2.1^2+t.2.2^2=(t.1:ℤ)^2) → (F l).1∣x^2+y^2 →
      0<(F l).2.1 ∧ (F l).2.2*y≤((F l).1+(F l).2.1)*x := by
  intro F
  let ok := fun t : ℕ × ℤ × ℤ => t.1.Prime ∧ (t.1:ℤ)%3≠0 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
    t.2.2%3=0 ∧ t.2.1^2+t.2.2^2=(t.1:ℤ)^2
  let S := fun P A B : ℤ => 0 < P ∧ P%3≠0 ∧ 0 ≤ B ∧ B%3=0 ∧ A^2+B^2=P^2 ∧
    (P∣A*x-B*y ∧ P∣A*y+B*x) ∧ 0 < A ∧ B*y≤(P+A)*x
  have all (l : List (ℕ × ℤ × ℤ)) (good : ∀ t ∈ l, ok t)
      (h : (F l).1∣x^2+y^2) : S (F l).1 (F l).2.1 (F l).2.2 := by
    induction l with
    | nil =>
      change S 1 1 0
      simp [S]
      omega
    | cons t l ih =>
      obtain ⟨p,a,b⟩ := t
      have g : ok (p,a,b) := good _ (List.mem_cons_self ..)
      change p.Prime ∧ (p:ℤ)%3≠0 ∧ 0 < a ∧ 0 < b ∧ b%3=0 ∧ a^2+b^2=(p:ℤ)^2 at g
      obtain ⟨hp,p3,ha,hb,b3,n⟩ := g
      obtain ⟨P,A,B,eq⟩ : ∃ P A B : ℤ, F l=(P,A,B) := ⟨_,_,_,rfl⟩
      have step : F ((p,a,b)::l)=(P*p,A*a-B*b,A*b+B*a) := by
        unfold F at eq ⊢
        rw [List.foldr_cons,eq]
      rw [step] at h ⊢
      change P*p∣x^2+y^2 at h
      specialize ih (fun u hu => good u (List.mem_cons_of_mem _ hu))
      rw [eq] at ih
      have old : S P A B := ih (dvd_of_mul_right_dvd h)
      obtain ⟨pos,nz,bp,z,len,uv,ap,_⟩ := old
      have nw : ¬ (p:ℤ)∣a*x+b*y :=
        fun t => no_positive x y p a b hx lt h3 (by exact_mod_cast hp.pos) p3 ha.le hb
          n b3 peak ⟨t,other_numerator p hp x y a b n t⟩
      have d := compose_turn p hp x y P A B a b pos nw n h uv.1 uv.2
      have pq : 0 < P*p := mul_pos pos (by exact_mod_cast hp.pos)
      have pp : P*p%3≠0 := by
        rw [Int.mul_emod]
        rcases (show P%3=1 ∨ P%3=2 by omega) with e|e <;> rw [e] <;> omega
      have bb := add_pos_of_pos_of_nonneg (mul_pos ap hb) (mul_nonneg bp ha.le)
      have zz : (A*b+B*a)%3=0 := by rw [Int.add_emod,Int.mul_emod,Int.mul_emod B,z,b3]; simp
      have nm : (A*a-B*b)^2+(A*b+B*a)^2=(P*p)^2 := by
        rw [mul_pow,←len,←n]
        ring
      exact ⟨pq,pp,bb.le,zz,nm,d,inside_turn x y _ _ _ hx lt h3 peak pq pp bb zz nm d⟩
  intro l g h
  obtain ⟨_,_,_,_,_,_,r⟩ := all l g h
  exact r

/- Each prime forces the negative turn. If their angles add to
at least a right angle, composing these turns and changing both
signs gives a forbidden positive turn. The size test depends on
the circle alone. -/
set_option maxHeartbeats 1200000 in
theorem circle_pair_bound (x y : ℤ) (hx : 0 ≤ x) (lt : x < y) (h3 : x%3=0)
    (peak : ∀ u v : ℤ, u%3=0 → u^2+v^2=x^2+y^2 → u ≤ x)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (p3 : (p:ℤ)%3≠0) (q3 : (q:ℤ)%3≠0) (sp : (p:ℤ)∣x^2+y^2) (sq : (q:ℤ)∣x^2+y^2)
    (a b c d : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (b3 : b%3=0) (d3 : d%3=0) (s : a^2+b^2=(p:ℤ)^2) (t : c^2+d^2=(q:ℤ)^2) :
    b*d < a*c := by
  have f := circle_product_bound x y hx lt h3 peak [(q,c,d),(p,a,b)] (by
    intro w m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨hq,q3,hc,hd,d3,t⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨hp,p3,ha,hb,b3,s⟩
    cases m)
  have cop : Nat.gcd p q=1 := (Nat.coprime_primes hp hq).mpr ne
  have e := (f (by
    change (1:ℤ)*p*q∣x^2+y^2
    rw [one_mul]
    exact merge_rows p q cop _ sp sq)).1
  change 0<((1:ℤ)*a-0*b)*c-(1*b+0*a)*d at e
  simpa only [one_mul,zero_mul,sub_zero,add_zero,sub_pos] using e

/-- In particular 65 cannot divide the two-square sum. -/
theorem circle_not_65 (x y : ℤ) (hx : 0 ≤ x) (lt : x < y) (h3 : x%3=0)
    (peak : ∀ u v : ℤ, u%3=0 → u^2+v^2=x^2+y^2 → u ≤ x) :
    ¬ 65∣x^2+y^2 := by
  intro dv
  have := circle_pair_bound x y hx lt h3 peak 5 13 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega) (by omega)
    4 3 5 12 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  omega

/-- Each of these products passes every distinct-pair angle
test. In each case three turns together exceed a right angle. -/
theorem circle_three_turns (x y : ℤ) (hx : 0 ≤ x) (lt : x < y) (h3 : x%3=0)
    (peak : ∀ u v : ℤ, u%3=0 → u^2+v^2=x^2+y^2 → u ≤ x) :
    ¬725∣x^2+y^2 ∧ ¬5365∣x^2+y^2 := by
  constructor
  · intro h
    have t := circle_product_bound x y hx lt h3 peak
      [(5,4,3),(5,4,3),(29,20,21)] (by decide +kernel) h
    exact (by decide : ¬(0:ℤ)< -364) t.1
  intro h
  have t := circle_product_bound x y hx lt h3 peak
    [(5,4,3),(29,20,21),(37,35,12)] (by decide +kernel) h
  exact (by decide : ¬(0:ℤ)< -1133) t.1

set_option maxHeartbeats 950000 in
/-- A turn through an angle smaller than the distance to either
wall keeps a favorable point favorable. If that point is unique
the turn must take it to its own reflection. -/
theorem circle_unique_bound (x y : ℤ) (hy : 0 < y) (lt : y < x) (h3 : x%3=0)
    (un : ∀ u v : ℤ, 0 ≤ v → v < u → u%3=0 → u^2+v^2=x^2+y^2 → u=x)
    (p : ℕ) (hp : p.Prime) (p3 : (p:ℤ)%3≠0) (dv : (p:ℤ)∣x^2+y^2)
    (a b : ℤ) (ha : 0 < a) (hb : 0 < b) (b3 : b%3=0) (len : a^2+b^2=(p:ℤ)^2) :
    (a-b)*x ≤ (a+b)*y ∨ ((p:ℤ)-a)*x=b*y := by
  by_cases le : (a-b)*x ≤ (a+b)*y
  · exact .inl le
  right
  have hx := hy.trans lt
  have pos : 0<(p:ℤ) := by exact_mod_cast hp.pos
  obtain ⟨B,pm,f⟩ : ∃ B : ℤ, (B=b ∨ B= -b) ∧
      ((p:ℤ)∣a*x+B*y ∧ (p:ℤ)∣a*y-B*x) := by
    by_cases g : (p:ℤ)∣a*x+b*y
    · exact ⟨b,.inl rfl,g,other_numerator p hp x y a b len g⟩
    exact ⟨-b,.inr rfl,lift_turn p 1 hp x y p a (-b) (pow_one _).symm
      (by rwa [neg_sq]) dv (by rwa [neg_mul,sub_neg_eq_add])⟩
  obtain ⟨u,v,z,e,t,w⟩ := circle_turn x y p a B pos h3
    (by rcases pm with rfl|rfl <;> simpa using len) (by omega) p3 f
  have h : |v| < u := by
    refine abs_lt.mpr ⟨lt_of_mul_lt_mul_left ?_ pos.le,lt_of_mul_lt_mul_left ?_ pos.le⟩
    all_goals
      rcases pm with rfl|rfl <;>
        linarith only [le,t,w,mul_pos ha hy,mul_pos hb hx,mul_pos hb hy]
  have eq := un u |v| (abs_nonneg _) h z (by rwa [sq_abs])
  rw [eq] at t
  rcases pm with rfl|rfl
  · linarith only [t]
  have k : a<(p:ℤ) := by nlinarith only [ha,hb,len,pos]
  linarith only [t,mul_lt_mul_of_pos_right k hx,mul_pos hb hy]

/-! ## A binary form on the line x=3y -/

/- Reduction of binary forms of determinant thirty. All reduced
forms are diagonal. We retain both columns in order to distinguish
the representations obtained from inequivalent square roots. -/
private theorem small_det_thirty (a b d : ℤ) (ha : 0 < a) (hi : a≤6)
    (lo : -a≤2*d) (up : 2*d ≤ a) (h : a*b-d^2=30) :
    d=0 ∧ ((a=1 ∧ b=30) ∨ (a=2 ∧ b=15) ∨ (a=3 ∧ b=10) ∨
      (a=5 ∧ b=6) ∨ (a=6 ∧ b=5)) := by
  have bounds : (d=0 ∧ d^2=0) ∨ (2 ≤ a ∧ d^2=1) ∨ (4 ≤ a ∧ d^2=4) ∨ (6 ≤ a ∧ d^2=9) := by
    have p : d= -3 ∨ d= -2 ∨ d= -1 ∨ d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;> omega
  have p : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem diagonal_thirty (n : ℕ) (a b d : ℤ) (ha : 0 < a) (h : a*b-d^2=30)
    (e : a=(n:ℤ)) :
    ∃ A B s t u v : ℤ,
      ((A=1 ∧ B=30) ∨ (A=2 ∧ B=15) ∨ (A=3 ∧ B=10) ∨
       (A=5 ∧ B=6) ∨ (A=6 ∧ B=5)) ∧
      a=A*s^2+B*t^2 ∧ b=A*u^2+B*v^2 ∧ d=A*s*u+B*t*v ∧ (s*v-t*u)^2=1 := by
  induction n using Nat.strongRecOn generalizing a b d with
  | ind n ih =>
    by_cases hi : a≤6
    · obtain ⟨k,lo,up⟩ := nearest d a ha
      let B := b-2*k*d+k^2*a
      have det : a*B-(d-a*k)^2=30 := by unfold B; rw [← h]; ring
      obtain ⟨r,w⟩ := small_det_thirty a B (d-a*k) ha hi lo up det
      refine ⟨a,B,1,0,k,1,w,by ring,?_,?_,by ring⟩
      · unfold B
        linear_combination 2*k*r
      · linear_combination r
    obtain ⟨k,pos,lt⟩ := shrink_binary a b d ha (by omega) (by nlinarith only [h,hi])
    let c := b-2*k*d+k^2*a
    have det : c*a-(d-a*k)^2=30 := by unfold c; rw [← h]; ring
    obtain ⟨A,B,s,t,u,v,w,g,j,l,r⟩ :=
      ih c.toNat (by unfold c; omega) c a (d-a*k) pos det (by unfold c; omega)
    refine ⟨A,B,u,v,s+k*u,t+k*v,w,j,?_,?_,?_⟩
    · unfold c at g
      linear_combination g+2*k*l+k^2*j
    · linear_combination l+k*j
    · linear_combination r

private theorem square_options_eight (u : ℤ) :
    u^2%8 = 0 ∨ u^2%8 = 1 ∨ u^2%8 = 4 := by
  rw [pow_two, Int.mul_emod]
  have h : u%8=0 ∨ u%8=1 ∨ u%8=2 ∨ u%8=3 ∨
      u%8=4 ∨ u%8=5 ∨ u%8=6 ∨ u%8=7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> rw [h] <;> decide

private theorem raw_thirty (N r : ℤ) (hN : N%24=19) (pos : 0 < N)
    (root : N ∣ r^2+30) :
    ∃ s y u v : ℤ, 3*s^2+10*y^2=N ∧ 3*s*u+10*y*v=r ∧ (s*v-y*u)^2=1 := by
  obtain ⟨b,hb⟩ := root
  obtain ⟨A,B,s,y,u,v,w,g,_,l,h⟩ :=
    diagonal_thirty N.toNat N b r pos (by omega) (by omega)
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have p := square_options_eight s
    have q := square_options_eight y
    clear * - p q g hN
    omega
  · have p := square_three s
    clear * - p g hN
    omega
  · exact ⟨s,y,u,v,g.symm,l.symm,h⟩
  · have p := square_three s
    clear * - p g hN
    omega
  · have p := square_three y
    clear * - p g hN
    omega

/-- Each square root of minus thirty modulo the level gives a
point on the line x=3y. The last two equations keep track of the
root when the signs are normalized. -/
theorem line_thirty (N : ℕ) (hN : N%24=19) (r : ℤ) (root : (N:ℤ) ∣ r^2+30) :
    ∃ s y u v : ℤ, 0 < s ∧ 0 < y ∧ 3*s^2+10*y^2=(N:ℤ) ∧
      3*s*u+10*y*v=r ∧ (s*v-y*u)^2=1 := by
  obtain ⟨s,y,u,v,g,l,h⟩ := raw_thirty N r (by omega) (by omega) root
  have ps : 0 < |s| := abs_pos.mpr (by
    rintro rfl
    norm_num at g
    omega)
  have py : 0 < |y| := abs_pos.mpr (by
    rintro rfl
    norm_num at g
    omega)
  refine ⟨|s|,|y|,if 0 ≤ s then u else -u,if 0 ≤ y then v else -v,
    ps,py,by rwa [sq_abs,sq_abs],?_⟩
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs, if_pos hs]
    by_cases hy : 0 ≤ y
    · rw [abs_of_nonneg hy, if_pos hy]
      exact ⟨l,h⟩
    · rw [abs_of_neg (lt_of_not_ge hy), if_neg hy]
      constructor
      · linear_combination l
      · linear_combination h
  · rw [abs_of_neg (lt_of_not_ge hs), if_neg hs]
    by_cases hy : 0 ≤ y
    · rw [abs_of_nonneg hy, if_pos hy]
      constructor
      · linear_combination l
      · linear_combination h
    · rw [abs_of_neg (lt_of_not_ge hy), if_neg hy]
      constructor
      · linear_combination l
      · linear_combination h

/-- The prime case of the square root criterion. -/
theorem prime_root_thirty (N : ℕ) (hN : N%24=19) (hp : N.Prime)
    (h5 : N%5=2 ∨ N%5=3) : ∃ r : ℤ, (N:ℤ) ∣ r^2+30 := by
  have : Fact N.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ : IsSquare ((-30:ℤ) : ZMod N) := by
    apply ZMod.isSquare_of_jacobiSym_eq_one
    rw [jacobiSym.mod_right (-30) (Nat.odd_iff.mpr (by omega))]
    change jacobiSym (-30) (N%120)=1
    rcases (show N%120=43 ∨ N%120=67 by omega) with z|z <;> rw [z] <;> norm_num
  refine ⟨r.val,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val,pow_two,← hr]
  norm_num

private theorem same_root (s y u v U V N r t : ℤ)
    (g : 3*s^2+10*y^2=N) (a : 3*s*u+10*y*v=r) (b : 3*s*U+10*y*V=t)
    (d : (s*v-y*u)^2=1) (e : (s*V-y*U)^2=1) : N∣r-t ∨ N∣r+t := by
  have eq : (s*V-y*U)*r - (s*v-y*u)*t=N*(u*V-v*U) := by rw [← g,← a,← b]; ring
  have pm (x : ℤ) (h : x^2=1) : x=1 ∨ x= -1 := by
    have z : (x-1)*(x+1)=0 := by linear_combination h
    have := mul_eq_zero.mp z
    omega
  clear * - pm d e eq
  rcases pm _ d with z|z <;> rcases pm _ e with w|w <;> rw [z,w] at eq
  · exact .inl ⟨u*V-v*U,by omega⟩
  · exact .inr ⟨-(u*V-v*U),by rw [mul_neg]; omega⟩
  · exact .inr ⟨u*V-v*U,by omega⟩
  · exact .inl ⟨-(u*V-v*U),by rw [mul_neg]; omega⟩

private theorem factors_thirty (N : ℕ) (hN : N%24=19) (hf : Squarefree N)
    (prime : ¬ (N.Prime ∨ 5∣N ∧ (N/5).Prime)) :
    ∃ a b : ℕ, 5 < a ∧ 5 < b ∧ a*b=N := by
  obtain ⟨m,k,mk,pos,lt,n5,np⟩ : ∃ m k : ℕ,
      m*k=N ∧ 0 < m ∧ 1 < k ∧ ¬ 5∣k ∧ ¬k.Prime := by
    by_cases hd : 5∣N
    · have e := Nat.mul_div_cancel' hd
      have c := Nat.coprime_of_squarefree_mul (show Squarefree (5*(N/5)) by rwa [e])
      have nd : ¬ 5∣N/5 := by
        intro d
        have f := Nat.dvd_gcd (dvd_refl 5) d
        rw [c.gcd_eq_one] at f
        omega
      exact ⟨5,N/5,e,by decide,by omega,nd,fun h => prime (.inr ⟨hd,h⟩)⟩
    exact ⟨1,N,one_mul N,by decide,by omega,hd,fun h => prime (.inl h)⟩
  have big (a : ℕ) (ha : 1 < a) (h : a∣k) : 5 < a := by
    have d : a∣N := mk ▸ dvd_mul_of_dvd_right h m
    have t : ¬ 2∣a := fun z => (show ¬2∣N by omega) (dvd_trans z d)
    have u : ¬ 3∣a := fun z => (show ¬3∣N by omega) (dvd_trans z d)
    have w : ¬ 5∣a := fun z => n5 (dvd_trans z h)
    by_contra g
    have r : a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
    rcases r with rfl|rfl|rfl|rfl <;> omega
  obtain ⟨a,p,d⟩ := Nat.exists_prime_and_dvd (by omega : k≠1)
  have ha := big a p.one_lt d
  obtain ⟨b,rfl⟩ := d
  have bp : b≠1 := by rintro rfl; exact np (by simpa)
  have nz : b≠0 := by rintro rfl; simp at lt
  have hb := big b (by omega) (dvd_mul_left b a)
  exact ⟨a,m*b,ha,lt_of_lt_of_le hb (Nat.le_mul_of_pos_left _ pos),by rw [mul_left_comm,mk]⟩

/- Reverse the sign of the root on one factor only. If the
new root agreed up to a global sign, one of the two factors
would divide 120 and hence divide 5. -/
private theorem change_root (N : ℕ) (hN : N%24=19) (hf : Squarefree N)
    (prime : ¬ (N.Prime ∨ 5∣N ∧ (N/5).Prime))
    (r : ℤ) (hr : (N:ℤ)∣r^2+30) :
    ∃ z : ℤ, (N:ℤ)∣z^2+30 ∧ (¬ (N:ℤ)∣r-z) ∧ (¬ (N:ℤ)∣r+z) := by
  obtain ⟨a,b,ha,hb,eq⟩ := factors_thirty N hN hf prime
  have c := Nat.coprime_of_squarefree_mul (show Squarefree (a*b) by rwa [eq])
  obtain ⟨u,v,uv⟩ : ∃ u v : ℤ, (a:ℤ)*u+(b:ℤ)*v=1 := by
    have z := Nat.gcd_eq_gcd_ab a b
    rw [c.gcd_eq_one] at z
    exact ⟨_,_,by exact_mod_cast z.symm⟩
  have ab : (a:ℤ)*b=N := by exact_mod_cast eq
  have bad (d : ℤ) (hd : 5 < d) (h : d∣(N:ℤ)) (k : d∣2*r) : False := by
    have h120 : d∣(120:ℤ) := by
      have e : (120:ℤ)=4*(r^2+30)-2*r*(2*r) := by ring
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_trans h hr) _) (dvd_mul_of_dvd_right k _)
    have f : d∣(5:ℤ) := by
      have e : (5:ℤ)=95*(N:ℤ)-120*(19*((N:ℤ)/24)+15) := by clear * - hN; omega
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left h120 _)
    exact (not_le.mpr hd) (Int.le_of_dvd (by decide) f)
  have da : (a:ℤ)∣N := ⟨b,ab.symm⟩
  have db : (b:ℤ)∣N := ⟨a,by rw [mul_comm,ab]⟩
  let z := ((a:ℤ)*u-(b:ℤ)*v)*r
  have x : r+z=(a:ℤ)*(2*u*r) := by unfold z; linear_combination -r*uv
  have y : r-z=(b:ℤ)*(2*v*r) := by unfold z; linear_combination -r*uv
  refine ⟨z,?_,?_,?_⟩
  · have e : z^2+30=r^2+30-(r+z)*(r-z) := by ring
    rw [e,x,y,mul_mul_mul_comm,ab]
    exact dvd_sub hr (dvd_mul_right _ _)
  · intro h
    apply bad a (by omega) da
    rw [show 2*r=(r+z)+(r-z) by ring,x]
    exact dvd_add (dvd_mul_right _ _) (dvd_trans da h)
  · intro h
    apply bad b (by omega) db
    rw [show 2*r=(r+z)+(r-z) by ring,y]
    exact dvd_add (dvd_trans db h) (dvd_mul_right _ _)

private theorem good_thirty (N : ℕ) (hN : N%24=19) (r : ℤ) (root : (N:ℤ) ∣ r^2+30) :
    ∃ s y : ℤ, 0 < s ∧ 0 < y ∧ y%3≠0 ∧ 3*s^2+(3*y)^2+y^2=(N:ℤ) := by
  obtain ⟨s,y,_,_,h,k,e,_⟩ := line_thirty N hN r root
  have z := square_three y
  refine ⟨s,y,h,k,by clear * - e hN z; omega,?_⟩
  linear_combination e

private theorem only_thirty (N : ℕ) (hN : N%24=19) (s x y : ℤ)
    (hy : 0 < y) (he : 3*s^2+x^2+y^2=(N:ℤ))
    (unique : ∀ u v : ℤ, 0 ≤ v → v < u → u%3=0 → u^2+v^2=x^2+y^2 → u=x)
    (fixed : ∀ t u v : ℤ, 0 < t → 0 ≤ v → v < u → u%3=0 → 3*t^2+u^2+v^2=(N:ℤ) → t=s) :
    ∀ r : ℤ, (N:ℤ) ∣ r^2+30 → x=3*y ∧
      ∀ z : ℤ, (N:ℤ) ∣ z^2+30 → ((N:ℤ)∣r-z ∨ (N:ℤ)∣r+z) := by
  have point (r : ℤ) (root : (N:ℤ)∣r^2+30) :
      x=3*y ∧ ∃ u v : ℤ, 3*s*u+10*y*v=r ∧ (s*v-y*u)^2=1 := by
    obtain ⟨a,b,u,v,ha,hb,e,f,g⟩ := line_thirty N hN r root
    have c : 3*a^2+(3*b)^2+b^2=(N:ℤ) := by linear_combination e
    have l : b<3*b := by omega
    have m : (3*b)%3=0 := by omega
    have eq := fixed a (3*b) b ha hb.le l m c
    subst a
    have q := unique (3*b) b hb.le l m (by clear * - c he; omega)
    have t : b=y := by
      rw [q] at c
      nlinarith only [c,he,hb,hy]
    subst b
    exact ⟨q.symm,u,v,f,g⟩
  intro r hr
  obtain ⟨a,u,v,l,d⟩ := point r hr
  refine ⟨a,fun z hz => ?_⟩
  obtain ⟨_,U,V,b,f⟩ := point z hz
  rw [a] at he
  exact same_root s y u v U V N r z (by linear_combination he) l b d f

/-- Two square roots of minus thirty inequivalent up to sign
give two distinct first coordinates of favorable points. -/
theorem two_lines_thirty (N : ℕ) (hN : N%24=19) (r z : ℤ)
    (hr : (N:ℤ) ∣ r^2+30) (hz : (N:ℤ) ∣ z^2+30)
    (diff : ¬(N:ℤ)∣r-z) (sum : ¬(N:ℤ)∣r+z) :
    ∃ s t x y : ℤ, 0 < s ∧ 0 < t ∧ s≠t ∧ 0 < x ∧ 0 < y ∧
      3*s^2+(3*x)^2+x^2=(N:ℤ) ∧ 3*t^2+(3*y)^2+y^2=(N:ℤ) := by
  obtain ⟨s,x,u,v,a,b,g,l,d⟩ := line_thirty N hN r hr
  obtain ⟨t,y,U,V,c,f,k,h,e⟩ := line_thirty N hN z hz
  refine ⟨s,t,x,y,a,c,?_,b,f,by linear_combination g,by linear_combination k⟩
  rintro rfl
  have j : x=y := by nlinarith only [g,k,b,f]
  subst y
  exact (same_root _ _ _ _ _ _ _ _ _ g l h d e).elim diff sum

/-- Count one representative from each pair of opposite roots.
Their triples even have pairwise distinct first coordinates. -/
theorem count_roots_thirty (n : ℕ) :
    ((Finset.range ((24*n+19)/2+1)).filter fun r => 24*n+19 ∣ r^2+30).card ≤ a n := by
  classical
  let N := 24*n+19
  have hn : N%24=19 := by unfold N; omega
  let R := (Finset.range (N/2+1)).filter fun r => N ∣ r^2+30
  let S := ((Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1)).filter fun t =>
    t.1*(t.1+1)/2 + t.2.1*(3*t.2.1+2) + t.2.2*(3*t.2.2-2) = n)
  let P := fun (r : ℕ) (w : ℕ × ℕ × ℕ) =>
    w∈S ∧ ∃ s y u v : ℤ, 0 < s ∧ 0 < y ∧ s.natAbs = 2*w.1+1 ∧
      3*s^2+10*y^2=(N:ℤ) ∧ 3*s*u+10*y*v=(r:ℤ) ∧ (s*v-y*u)^2=1
  have pick (r : ℕ) : ∃ w, r∈R → P r w := by
    by_cases hr : r∈R
    · have h : N∣r^2+30 := (Finset.mem_filter.mp hr).2
      obtain ⟨s,y,u,v,hs,hy,g,l,d⟩ := line_thirty N hn r (by exact_mod_cast h)
      obtain ⟨t,ht,f,_⟩ := read_full s (3*y) y N hn
        (by linear_combination g) (by omega) (by nlinarith only [sq_nonneg y])
      obtain ⟨i,j,k,rfl,e⟩ := decode n t ht
      refine ⟨(i,j,k),fun _ => ⟨?_,s,y,u,v,hs,hy,f.symm,g,l,d⟩⟩
      simp only [S,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
      exact ⟨coord_bounds n _ _ _ e,e⟩
    exact ⟨(0,0,0),fun z => (hr z).elim⟩
  let F := fun r => Classical.choose (pick r)
  have spec (r : ℕ) : r∈R → P r (F r) := Classical.choose_spec (pick r)
  change R.card ≤ S.card
  refine Finset.card_le_card_of_injOn F (fun r h => (spec r h).1) ?_
  intro r hr z hz eq
  obtain ⟨_,s,x,u,v,hs,hx,a,g,l,d⟩ := spec r hr
  obtain ⟨_,t,y,U,V,ht,hy,b,k,h,e⟩ := spec z hz
  rw [eq] at a
  have st : s=t := by clear * - hs ht a b; omega
  subst t
  have xy : x=y := by nlinarith only [g,k,hx,hy]
  subst y
  have lr := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  have lz := Finset.mem_range.mp (Finset.mem_filter.mp hz).1
  have j := same_root _ _ _ _ _ _ _ _ _ g l h d e
  clear * - lr lz hn j
  rcases j with j|j
  · by_cases cmp : z ≤ r
    · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) j
      omega
    · have w : (N:ℤ)∣(z:ℤ)-r := by rw [← neg_sub]; exact dvd_neg.mpr j
      have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) w
      omega
  have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) j
  omega

/- The primes in this progression provide a family outside the
two split pairs. The level is divisible by 5, 11 and 13, and is
a nonsquare modulo 7. Use the root 270 modulo 715. -/
private theorem family_thirty (q : ℕ) (hp : q.Prime) (hq : q%840=241) :
    Squarefree (715*q) ∧ (¬ ((715*q).Prime ∨ 5∣715*q ∧ (715*q/5).Prime)) ∧
    ∃ r : ℤ, (715*(q:ℤ)) ∣ r^2+30 := by
  have c : Nat.Coprime 715 q := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    rw [show 715=5*143 by decide,hp.dvd_mul]
    exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
      Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩
  have sq : Squarefree (715:ℕ) := by
    rw [show 715=5*(11*13) by decide]
    exact Nat.squarefree_mul_iff.mpr ⟨by decide,(by decide : Nat.Prime 5).squarefree,
      Nat.squarefree_mul_iff.mpr ⟨by decide,(by decide : Nat.Prime 11).squarefree,
        (by decide : Nat.Prime 13).squarefree⟩⟩
  refine ⟨Nat.squarefree_mul_iff.mpr ⟨c,sq,hp.squarefree⟩,?_,?_⟩
  · have np (m : ℕ) (hm : 1 < m) : ¬ (m*q).Prime := by
      intro h
      have w := (Nat.dvd_prime h).mp (dvd_mul_right m q)
      have l := Nat.mul_lt_mul_of_pos_left hp.one_lt (show 0 < m by omega)
      rw [mul_one] at l
      omega
    rw [show 715*q/5=143*q by omega]
    exact not_or.mpr ⟨np _ (by decide),fun h => np _ (by decide) h.2⟩
  have : Fact q.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ : IsSquare ((-30:ℤ) : ZMod q) := by
    apply ZMod.isSquare_of_jacobiSym_eq_one
    rw [jacobiSym.mod_right (-30) (Nat.odd_iff.mpr (by omega))]
    change jacobiSym (-30) (q%120)=1
    rw [show q%120=1 by omega]
    norm_num
  obtain ⟨m,hm⟩ : (q:ℤ)∣(r.val:ℤ)^2+30 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val,pow_two,← hr]
    norm_num
  obtain ⟨u,v,h⟩ : ∃ u v : ℤ, 715*u+(q:ℤ)*v=1 := by
    have z := Nat.gcd_eq_gcd_ab 715 q
    rw [c.gcd_eq_one] at z
    exact ⟨_,_,by exact_mod_cast z.symm⟩
  refine ⟨715*u*r.val+q*v*270,u*m+v*102-u*v*((r.val:ℤ)-270)^2,?_⟩
  linear_combination (715*u*(r.val:ℤ)^2+(q:ℤ)*v*270^2-30)*h + 715*u*hm

/-- The two roots need only be different up to sign.
This test also works when the level has a square factor. -/
theorem distinct_roots_thirty (n : ℕ) (r z : ℤ)
    (hr : ((24*n+19:ℕ):ℤ)∣r^2+30) (hz : ((24*n+19:ℕ):ℤ)∣z^2+30)
    (d : ¬ ((24*n+19:ℕ):ℤ)∣r-z) (w : ¬ ((24*n+19:ℕ):ℤ)∣r+z) : 1 < a n := by
  have h : (24*n+19)%24=19 := by omega
  obtain ⟨s,t,x,y,hs,ht,ne,hx,hy,j,l⟩ := two_lines_thirty _ h r z hr hz d w
  apply count_points
  exact angle_pair _ h s (3*x) x t (3*y) y j l (by omega) (by omega)
    (by omega) (by omega) (.inl ⟨ne,by omega⟩)

/-- If the squarefree level has a square root of minus thirty,
a single representation is only possible on a prime or five
times a prime. No test of the two auxiliary splitting primes is
required here. -/
theorem composite_thirty (n : ℕ) (hf : Squarefree (24*n+19))
    (prime : ¬ ((24*n+19).Prime ∨ 5∣24*n+19 ∧ ((24*n+19)/5).Prime))
    (r : ℤ) (hr : ((24*n+19:ℕ):ℤ) ∣ r^2+30) : 1 < a n := by
  have h : (24*n+19)%24=19 := by omega
  obtain ⟨z,hz,d,w⟩ := change_root _ h hf prime r hr
  exact distinct_roots_thirty n r z hr hz d w

/-- Each prime of the form 840k+241 gives two distinct triples
at index 25025k+7179, with no upper bound on k. -/
theorem progression_thirty (k : ℕ) (hp : (840*k+241).Prime) :
    1 < a (25025*k+7179) := by
  obtain ⟨hf,np,r,hr⟩ := family_thirty _ hp (by omega)
  refine composite_thirty _ ?_ ?_ r ?_
  · rw [show 24*(25025*k+7179)+19=715*(840*k+241) by ring]
    exact hf
  · rw [show 24*(25025*k+7179)+19=715*(840*k+241) by ring]
    exact np
  · rw [show 24*(25025*k+7179)+19=715*(840*k+241) by ring]
    exact_mod_cast hr

/- At a unique favorable point, all positive turns whose common
denominator divides both coordinates can be used in both directions.
If two angles sum to less than a right angle they must be identical. -/
set_option maxHeartbeats 1100000 in
theorem common_turns (x y : ℤ) (hy : 0 < y) (lt : y < x) (h3 : x%3=0)
    (un : ∀ u v : ℤ, 0 ≤ v → v < u → u%3=0 → u^2+v^2=x^2+y^2 → u=x)
    (m : ℤ) (hm : 0 < m) (m3 : m%3≠0) (dx : m∣x) (dy : m∣y)
    (a b c d : ℤ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (b3 : b%3=0) (d3 : d%3=0) (l : a^2+b^2=m^2) (r : c^2+d^2=m^2)
    (cut : b*d < a*c) : a=c ∧ b=d := by
  have hx := hy.trans lt
  have test (A B : ℤ) (hA : 0 < A) (hB : 0 < B) (z : B%3=0) (e : A^2+B^2=m^2) :
      A*(x-y) ≤ B*(x+y) ∧ (B*(x-y) < A*(x+y) →
        A*(x^2+y^2)=m*(x^2-y^2) ∧ B*(x^2+y^2)=2*m*x*y) := by
    have turn (D : ℤ) (g : D^2=B^2) (t : D%3=0) :=
      circle_turn x y m A D hm h3 (by rwa [g]) t m3
        ⟨dvd_add (dvd_mul_of_dvd_right dx _) (dvd_mul_of_dvd_right dy _),
         dvd_sub (dvd_mul_of_dvd_right dy _) (dvd_mul_of_dvd_right dx _)⟩
    constructor
    · by_contra! h
      obtain ⟨u,v,w,k,i,j⟩ := turn (-B) (neg_sq _) (by omega)
      have g : |v| < u := by
        refine abs_lt.mpr ⟨lt_of_mul_lt_mul_left ?_ hm.le,lt_of_mul_lt_mul_left ?_ hm.le⟩ <;>
          linarith only [i,j,h,mul_pos hA hy,mul_pos hB hx]
      have f := un u |v| (abs_nonneg _) g w (by rwa [sq_abs])
      rw [f] at i
      have t : A < m := by nlinarith only [e,hA,hB,hm]
      linarith only [i,mul_lt_mul_of_pos_right t hx,mul_pos hB hy]
    intro h
    obtain ⟨u,v,w,k,i,j⟩ := turn B rfl z
    have g : |v| < u := by
      refine abs_lt.mpr ⟨lt_of_mul_lt_mul_left ?_ hm.le,lt_of_mul_lt_mul_left ?_ hm.le⟩ <;>
        linarith only [i,j,h,mul_pos hA (sub_pos.mpr lt),mul_pos hB hx,mul_pos hB hy]
    rw [un u |v| (abs_nonneg _) g w (by rwa [sq_abs])] at i
    have f : A*y-B*x= -m*y := by
      apply mul_left_cancel₀ hB.ne'
      linear_combination (A+m)*i - x*e
    constructor
    · linear_combination x*i + y*f
    · linear_combination y*i - x*f
  obtain ⟨p,f⟩ := test a b ha hb b3 l
  obtain ⟨q,g⟩ := test c d hc hd d3 r
  have h := mul_lt_mul_of_pos_right cut (show 0 < x+y by omega)
  have i := f (lt_of_mul_lt_mul_left (by
    linarith only [h,mul_le_mul_of_nonneg_left q hb.le]) hc.le)
  have j := g (lt_of_mul_lt_mul_left (by
    linarith only [h,mul_le_mul_of_nonneg_left p hd.le]) ha.le)
  have ne : x^2+y^2≠0 := (add_pos (sq_pos_of_pos hx) (sq_pos_of_pos hy)).ne'
  exact ⟨mul_right_cancel₀ ne (i.1.trans j.1.symm),mul_right_cancel₀ ne (i.2.trans j.2.symm)⟩

set_option maxHeartbeats 850000 in
/-- An obstruction on the common divisor alone. For example, two
different primes congruent to one modulo four cannot both divide
x and y. Order the two turns by angle. For prime denominators, d
is positive and strictly smaller than q, so q cannot divide p²d. -/
theorem separation (x y : ℤ) (hy : 0 < y) (lt : y < x) (h3 : x%3=0)
    (un : ∀ u v : ℤ, 0 ≤ v → v < u → u%3=0 → u^2+v^2=x^2+y^2 → u=x)
    (p q a b c d : ℤ) (hp : 0 < p) (hq : 0 < q) (z : (p*q)%3≠0)
    (dx : p*q∣x) (dy : p*q∣y)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (b3 : b%3=0) (d3 : d%3=0) (l : a^2+b^2=p^2) (r : c^2+d^2=q^2)
    (ord : b*c < a*d) : q∣p^2*d := by
  obtain ⟨u,v⟩ := common_turns x y hy lt h3 un (p*q) (mul_pos hp hq) z dx dy
    (a*q) (b*q) (a*c+b*d) (a*d-b*c)
    (mul_pos ha hq) (mul_pos hb hq) (add_pos (mul_pos ha hc) (mul_pos hb hd)) (sub_pos.mpr ord)
    (by rw [Int.mul_emod,b3,zero_mul]; decide)
    (by rw [Int.sub_emod,Int.mul_emod a d,Int.mul_emod b c,b3,d3]; simp)
    (by rw [mul_pow p,←l]; ring)
    (by rw [mul_pow,←l,←r]; ring)
    (by linarith only [mul_pos (sq_pos_of_pos hp) (mul_pos hc hq),congrArg (· * (c*q)) l])
  exact ⟨2*a*b,by linear_combination -d*l - b*u - a*v⟩

/-! ## Extremal conditions from the other two coordinate planes -/

/- Reflection in the binary form w²+3s². No primality condition
on the denominator is needed. The factor two matters when it is
even. -/
private theorem axial_step (s w a b k : ℤ)
    (e : 2*(a*w+3*b*s)=(a^2+3*b^2)*k) :
    3*(s-b*k)^2+(w-a*k)^2=3*s^2+w^2 := by
  linear_combination -k*e

set_option maxHeartbeats 550000 in
/-- The other two coordinate planes give opposite tests on
the two sides of a point that cannot decrease its signed gap. -/
theorem axial_cuts (s x y : ℤ)
    (X : ∀ t u : ℤ, 3*t^2+u^2=3*s^2+x^2 → |u| ≤ x)
    (Y : ∀ t v : ℤ, 3*t^2+v^2=3*s^2+y^2 → |t| ≤ s) :
    ∀ a b : ℤ, 0 < a → 0 < b →
      (a^2+3*b^2∣2*(a*x+3*b*s) → a*s ≤ b*x) ∧
      (a^2+3*b^2∣2*(a*x-3*b*s) → 3*b*s ≤ a*x) ∧
      (a^2+3*b^2∣2*(a*y+3*b*s) → b*y ≤ a*s) ∧
      (a^2+3*b^2∣2*(a*y-3*b*s) → a*y≤3*b*s) := by
  intro a b ha hb
  have d : 0 ≤ a^2+3*b^2 := add_nonneg (sq_nonneg a) (mul_nonneg (by decide) (sq_nonneg b))
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨k,e⟩
    have h := (abs_le.mp (X _ _ (axial_step s x a b k e))).1
    apply le_of_mul_le_mul_left _ hb
    linarith only [mul_le_mul_of_nonneg_left h d,congrArg (a*·) e]
  · rintro ⟨k,e⟩
    have h := (abs_le.mp (X _ _ (axial_step s x a (-b) k
      (by rwa [neg_sq,mul_neg,neg_mul,←sub_eq_add_neg])))).2
    apply le_of_mul_le_mul_left _ ha
    linarith only [mul_le_mul_of_nonneg_left h d,congrArg (a*·) e]
  · rintro ⟨k,e⟩
    have h := (abs_le.mp (Y _ _ (axial_step s y a b k e))).1
    apply le_of_mul_le_mul_left _ ha
    linarith only [mul_le_mul_of_nonneg_left h d,congrArg (b*·) e]
  rintro ⟨k,e⟩
  have h := (abs_le.mp (Y _ _ (axial_step s y a (-b) k
    (by rwa [neg_sq,mul_neg,neg_mul,←sub_eq_add_neg])))).2
  apply le_of_mul_le_mul_left _ hb
  linarith only [mul_le_mul_of_nonneg_left h d,congrArg (b*·) e]

set_option maxHeartbeats 900000 in
private theorem axial_extrema (N : ℕ) (res : N%24=19) (s x y : ℤ)
    (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 < y) (h3 : x%3=0) (k3 : y%3≠0)
    (he : 3*s^2+x^2+y^2=(N:ℤ))
    (stop : ∀ t u v : ℤ, 0 < t → 0 ≤ u → 0 < v → u%3=0 → v%3≠0 →
      3*t^2+u^2+v^2=(N:ℤ) → t≠s → y-x ≤ v-u) :
    (∀ t u : ℤ, 3*t^2+u^2=3*s^2+x^2 → |u| ≤ x) ∧
    (∀ t v : ℤ, 3*t^2+v^2=3*s^2+y^2 → |t| ≤ s) := by
  constructor
  · intro t u eq
    by_contra! better
    have id : 3*|t|^2+|u|^2+y^2=(N:ℤ) := by rw [sq_abs,sq_abs,eq,he]
    have ht : 0 < |t| := by
      have h := (seed_congruences |t| |u| y (by rw [id]; omega)).1
      have h' := abs_nonneg t
      clear * - h h'
      omega
    have g : |u|%3=0 := by
      have a := square_three |u|
      have b := square_three x
      rw [sq_abs] at a
      clear * - a b h3 eq
      omega
    have d : |t|≠s := by
      intro q
      rw [q] at id
      have l := pow_lt_pow_left₀ better hx (by decide : 2≠0)
      clear * - id he l
      omega
    have := stop |t| |u| y ht (abs_nonneg u) hy g k3 id d
    omega
  intro t v eq
  by_contra! better
  have id : 3*|t|^2+x^2+|v|^2=(N:ℤ) := by rw [sq_abs,sq_abs]; linarith only [he,eq]
  have g : |v|%3≠0 := by
    have a := square_three |v|
    have b := square_three y
    rw [sq_abs] at a
    clear * - a b k3 eq
    omega
  have hv : 0 < |v| := by
    have h := abs_nonneg v
    clear * - h g
    omega
  have l := stop |t| x |v| (hs.trans better) hx hv h3 g id better.ne'
  have h := pow_le_pow_left₀ hy.le (by omega : y≤|v|) 2
  have m := pow_lt_pow_left₀ better hs.le (by decide : 2≠0)
  clear * - id he h m
  omega

/- Opposite slope inequalities contradict one another if x and y
agree modulo a prime dividing x²+3s². -/
set_option maxHeartbeats 1200000 in
theorem gap_coprime (N : ℕ) (res : N%24=19) (hf : Squarefree N) (s x y : ℤ)
    (lt : x < y) (h3 : x%3=0) (k3 : y%3≠0) (he : 3*s^2+x^2+y^2=(N:ℤ))
    (X : ∀ t u : ℤ, 3*t^2+u^2=3*s^2+x^2 → |u| ≤ x)
    (Y : ∀ t v : ℤ, 3*t^2+v^2=3*s^2+y^2 → |t| ≤ s) :
    ∀ p : ℕ, p.Prime → (p:ℤ)∣y-x → ¬(p:ℤ)∣x^2+3*s^2 := by
  intro p hp d h
  have lo : 5 ≤ p := by
    have alt := hp.eq_two_or_odd
    have := hp.two_le
    by_contra! l
    rcases (show p=2 ∨ p=3 by omega) with rfl|rfl
    · have g := (seed_congruences s x y (by rw [he]; omega)).2.2.1
      have r : y^2%2=0 := by rw [pow_two,Int.mul_emod,g,zero_mul,Int.zero_emod]
      norm_num at h
      omega
    norm_num at d
    omega
  have inst : Fact p.Prime := ⟨hp⟩
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (x^2+3*s^2) p).mpr h
  push_cast at z
  have nz : (s:ZMod p)≠0 := by
    intro q
    rw [q,zero_pow (by decide : 2≠0),mul_zero,add_zero] at z
    have ds := (ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp q
    have dx := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp (sq_eq_zero_iff.mp z)
    have dy : (p:ℤ)∣y := by simpa using dvd_add d dx
    exact (primitive_seed p N hp hf s x y he).elim (· ds) (fun e => e.elim (· dx) (· dy))
  obtain ⟨u,v,uv⟩ := binary_residue p hp lo (x/(s:ZMod p)) (by
    rw [div_pow,div_eq_iff (pow_ne_zero 2 nz)]
    linear_combination z)
  have ex : ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a^2+3*b^2=(p:ℤ) := by
    have r : u.natAbs^2+3*v.natAbs^2=p := by
      simpa only [Int.natAbs_add_of_nonneg (sq_nonneg u) (mul_nonneg (by decide : (0:ℤ)≤3) (sq_nonneg v)),
        Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast,show (3:ℤ).natAbs=3 by rfl] using congrArg Int.natAbs uv
    refine ⟨|u|,|v|,abs_pos.mpr ?_,abs_pos.mpr ?_,by rwa [sq_abs,sq_abs]⟩
    · intro j
      rw [j,Int.natAbs_zero,zero_pow (by decide : 2≠0),zero_add] at r
      have := (Nat.dvd_prime hp).mp (show 3∣p by rw [←r]; exact dvd_mul_right _ _)
      omega
    intro j
    rw [j,Int.natAbs_zero,zero_pow (by decide : 2≠0),mul_zero,add_zero] at r
    exact (by decide : 2≠1) ((hp.pow_eq_iff.mp r).2)
  obtain ⟨a,b,ha,hb,ab⟩ := ex
  have f : (p:ℤ)∣(a*x+3*b*s)*(a*x-3*b*s) := by
    rw [show (a*x+3*b*s)*(a*x-3*b*s)=(p:ℤ)*x^2-3*b^2*(x^2+3*s^2) by rw [←ab]; ring]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right h _)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul,mul_eq_zero,
    ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd] at f
  obtain ⟨r,t,i,j⟩ := axial_cuts s x y X Y a b ha hb
  rw [ab] at r t i j
  rcases f with f|f
  · have w := r (dvd_mul_of_dvd_right f 2)
    have g := i (dvd_mul_of_dvd_right (show (p:ℤ)∣a*y+3*b*s by
      rw [show a*y+3*b*s=a*(y-x)+(a*x+3*b*s) by ring]
      exact dvd_add (dvd_mul_of_dvd_right d _) f) 2)
    exact (not_le.mpr (mul_lt_mul_of_pos_left lt hb)) (g.trans w)
  have w := t (dvd_mul_of_dvd_right f 2)
  have g := j (dvd_mul_of_dvd_right (show (p:ℤ)∣a*y-3*b*s by
    rw [show a*y-3*b*s=a*(y-x)+(a*x-3*b*s) by ring]
    exact dvd_add (dvd_mul_of_dvd_right d _) f) 2)
  exact (not_le.mpr (mul_lt_mul_of_pos_left lt ha)) (g.trans w)

/-! ## The two diagonal sections -/

/- For a counterexample to the first step, changing either diagonal
coordinate cannot decrease the gap. For a counterexample to the
second, a change preserving its sign cannot change its value. -/
set_option maxHeartbeats 1200000 in
theorem diagonal_sections (N : ℕ) (res : N%24=19) (s x y : ℤ)
    (_hs : 0 < s) (hx : 0 ≤ x) (hy : 0 < y) (h3 : x%3=0) (k3 : y%3≠0)
    (he : 3*s^2+x^2+y^2=(N:ℤ))
    (stop : ∀ t u v : ℤ, 0 < t → 0 ≤ u → 0 < v → u%3=0 → v%3≠0 →
      3*t^2+u^2+v^2=(N:ℤ) → t≠s → max (y-x) 0 ≤ v-u)
    (r t u : ℤ) (h : r=y-x ∨ r=y+x) (j : u%3=y%3)
    (e : 6*t^2+u^2=6*s^2+r^2) :
    (x < y → y-x ≤ u) ∧ (y < x → (0 < u ↔ 0 < r) → u=r) := by
  by_cases w : |t|=s
  · have i : u^2=r^2 := by rw [← w,sq_abs] at e; linarith only [e]
    have g := sq_eq_sq_iff_eq_or_eq_neg.mp i
    clear * - g h j h3 k3 hx
    omega
  let v := 2*y-r
  have z : r^2+v^2=2*(x^2+y^2) := by
    unfold v
    rcases h with rfl|rfl <;> ring
  have a : v%2=u%2 := by
    have l (b : ℤ) : b^2%2=b%2 := by
      rw [pow_two,Int.mul_emod b b]
      rcases (show b%2=0 ∨ b%2=1 by omega) with m|m <;> rw [m] <;> decide
    have c := l u
    have d := l r
    unfold v
    clear * - c d e
    omega
  let U := (v-u)/2
  let W := (v+u)/2
  have b : 2*U=v-u := by unfold U; clear * - a; omega
  have c : 2*W=v+u := by unfold W; clear * - a; omega
  have n : 3*|t|^2+|U|^2+|W|^2=(N:ℤ) := by
    have d : (2*U)^2=(v-u)^2 := congrArg (·^2) b
    have f : (2*W)^2=(v+u)^2 := congrArg (·^2) c
    rw [sq_abs,sq_abs,sq_abs]
    linarith only [he,z,e,d,f]
  have sign (w : ℤ) : |w|=w ∨ |w|= -w :=
    (le_total 0 w).imp abs_of_nonneg abs_of_nonpos
  have su := sign U
  have sw := sign W
  have g : |U|%3=0 ∧ |W|%3≠0 := by
    unfold v at b c
    clear * - b c h j h3 k3 su sw
    omega
  have l : 0 < |t| := by
    have d : (3*|t|^2+|U|^2+|W|^2)%8=3 := by clear * - n res; omega
    have f := (seed_congruences _ _ _ d).1
    have x := abs_nonneg t
    clear * - f x
    omega
  have p := abs_nonneg U
  have q := abs_nonneg W
  have i := stop _ _ _ l p (show 0 < |W| by clear * - g q; omega) g.1 g.2 n w
  unfold v at b c
  clear * - b c i h hx hy su sw p q g
  omega

/- A root of minus six at p supplies a positive pair whose
binary norm is either p or twice p. -/
private theorem small_six (n : ℕ) (a b d : ℤ) (ha : 0 < a)
    (h : a*b-d^2=6) (e : a=n) :
    ∃ x y : ℤ, 0 < a*x^2+b*y^2+2*d*x*y ∧ a*x^2+b*y^2+2*d*x*y≤2 := by
  induction n using Nat.strongRecOn generalizing a b d with
  | ind n ih =>
    by_cases lo : a≤2
    · exact ⟨1,0,by simpa using ha,by simpa using lo⟩
    obtain ⟨k,pos,lt⟩ := shrink_binary a b d ha (by omega) (by nlinarith only [h,lo])
    let c := b-2*k*d+k^2*a
    have det : c*a-(d-a*k)^2=6 := by unfold c; rw [← h]; ring
    obtain ⟨x,y,hx,hy⟩ :=
      ih c.toNat (by unfold c; omega) c a (d-a*k) pos det (by unfold c; omega)
    have j : a*(y-k*x)^2+b*x^2+2*d*(y-k*x)*x=c*x^2+a*y^2+2*(d-a*k)*x*y := by
      unfold c
      ring
    exact ⟨y-k*x,x,j.symm ▸ hx,j.symm ▸ hy⟩

theorem binary_six (p : ℕ) (hp : p.Prime) (lo : 5 ≤ p) (r : ℤ)
    (root : (p:ℤ)∣r^2+6) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ (a^2+6*b^2=(p:ℤ) ∨ a^2+6*b^2=2*p) := by
  obtain ⟨m,g⟩ := root
  obtain ⟨x,y,v,w⟩ := small_six p p m r (by omega) (by omega) rfl
  let a := (p:ℤ)*x+r*y
  have eq : a^2+6*y^2=(p:ℤ)*((p:ℤ)*x^2+m*y^2+2*r*x*y) := by
    unfold a
    linear_combination y^2*g
  have h : a^2+6*y^2=(p:ℤ) ∨ a^2+6*y^2=2*p := by
    rcases (show (p:ℤ)*x^2+m*y^2+2*r*x*y=1 ∨ (p:ℤ)*x^2+m*y^2+2*r*x*y=2 by omega) with f|f <;>
      rw [f] at eq <;> omega
  have na : a≠0 := by
    intro z
    rw [z] at h
    have : 3∣p := by omega
    have := (Nat.dvd_prime hp).mp this
    omega
  have ny : y≠0 := by
    intro z
    rw [z] at h
    have d : (p:ℤ)∣a^2 := by
      rcases h with h|h <;> (simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
        mul_zero,add_zero] at h; simp [h])
    obtain ⟨k,hk⟩ := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow d
    have u : 0 < a^2 := sq_pos_of_ne_zero na
    have t := Int.le_of_dvd u (show (p:ℤ)^2∣a^2 by rw [hk,mul_pow]; simp)
    nlinarith
  exact ⟨|a|,|y|,abs_pos.mpr na,abs_pos.mpr ny,by rwa [sq_abs,sq_abs]⟩

private theorem decreasing_test (s d : ℤ)
    (min : ∀ t u : ℤ, u%3=d%3 → 6*t^2+u^2=6*s^2+d^2 → d ≤ u)
    (a b : ℤ) (h : a^2+6*b^2∣2*(a*s+b*d)) :
    b*(a*s+b*d) ≤ 0 := by
  obtain ⟨k,e⟩ := h
  have q := min (s-a*k) (d-6*(b*k)) (by omega) (by linear_combination -6*k*e)
  have v : b*k ≤ 0 := by omega
  have g := mul_nonpos_of_nonneg_of_nonpos (add_nonneg (sq_nonneg a)
    (mul_nonneg (show (0:ℤ)≤6 by decide) (sq_nonneg b))) v
  linarith only [g,congrArg (b * ·) e]

theorem diagonal_test (s d : ℤ) (hs : 0 < s) (hd : 0 < d)
    (min : ∀ t u : ℤ, u%3=d%3 → 6*t^2+u^2=6*s^2+d^2 → d ≤ u)
    (a b : ℤ) (ha : 0 < a) (hb : 0 < b) :
    (¬a^2+6*b^2∣2*(a*s+b*d)) ∧ (a^2+6*b^2∣2*(a*s-b*d) → b*d ≤ a*s) := by
  constructor
  · exact fun h => (not_le.mpr (mul_pos hb (add_pos (mul_pos ha hs)
      (mul_pos hb hd)))) (decreasing_test s d min a b h)
  intro h
  have i := decreasing_test s d min a (-b) (by simpa [sub_eq_add_neg] using h)
  by_contra! lo
  exact (not_le.mpr (mul_pos_of_neg_of_neg (neg_neg_of_pos hb)
    (by linarith only [lo]))) i

/-- A split prime factor of the smaller diagonal section has a
forced orientation. In particular it cannot divide the two inputs. -/
theorem diagonal_prime (s d : ℤ) (hs : 0 < s) (hd : 0 < d)
    (min : ∀ t u : ℤ, u%3=d%3 → 6*t^2+u^2=6*s^2+d^2 → d ≤ u)
    (p : ℕ) (hp : p.Prime) (lo : 5 ≤ p) (r : ℤ) (root : (p:ℤ)∣r^2+6)
    (dvd : (p:ℤ)∣6*s^2+d^2) :
    (¬(p:ℤ)∣s) ∧ (¬(p:ℤ)∣d) ∧ ∃ a b : ℤ, 0 < a ∧ 0 < b ∧
      (a^2+6*b^2=(p:ℤ) ∨ a^2+6*b^2=2*p) ∧ (p:ℤ)∣a*s-b*d ∧ b*d ≤ a*s := by
  obtain ⟨a,b,ha,hb,e⟩ := binary_six p hp lo r root
  have transfer (w : ℤ) (g : (p:ℤ)∣w) : a^2+6*b^2∣2*w := by
    rcases e with e|e <;> rw [e]
    · exact dvd_mul_of_dvd_right g _
    · exact mul_dvd_mul_left _ g
  have t : (p:ℤ)∣(a*s+b*d)*(a*s-b*d) := by
    have z : (p:ℤ)∣a^2+6*b^2 := by rcases e with e|e <;> simp [e]
    rw [show (a*s+b*d)*(a*s-b*d)=(a^2+6*b^2)*s^2-b^2*(6*s^2+d^2) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left z _) (dvd_mul_of_dvd_right dvd _)
  obtain ⟨u,v⟩ := diagonal_test s d hs hd min a b ha hb
  have no : ¬(p:ℤ)∣a*s+b*d := fun f => u (transfer _ f)
  have yes := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp t).resolve_left no
  refine ⟨fun g => no ?_,fun g => no ?_,a,b,ha,hb,e,yes,v (transfer _ yes)⟩
  · rw [show a*s+b*d=2*a*s-(a*s-b*d) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right g _) yes
  rw [show a*s+b*d=(a*s-b*d)+2*b*d by ring]
  exact dvd_add yes (dvd_mul_of_dvd_right g _)

/-- On a diagonal section with a unique point of its prescribed
sign, a reflection fixing the residue must fix the point or send
the diagonal coordinate to the other side of zero. -/
theorem diagonal_unique (s r : ℤ)
    (one : ∀ t u : ℤ, u%3=r%3 → 6*t^2+u^2=6*s^2+r^2 → (0 < u ↔ 0 < r) → u=r)
    (a b : ℤ) (hb : b≠0) (dv : a^2+6*b^2∣2*(a*s+b*r)) :
    a*s+b*r=0 ∨ (a^2-6*b^2)*r^2≤12*a*b*s*r := by
  obtain ⟨k,e⟩ := dv
  let u := r-(6*(b*k))
  have h : 6*(s-a*k)^2+u^2=6*s^2+r^2 := by unfold u; linear_combination -6*k*e
  by_cases same : 0 < u ↔ 0 < r
  · have j := one _ _ (by unfold u; omega) h same
    have p : (6*(b*k))=0 := sub_eq_self.mp j
    rw [← mul_assoc] at p
    have k0 := (mul_eq_zero.mp p).resolve_left (mul_ne_zero (by decide) hb)
    rw [k0,mul_zero] at e
    exact Or.inl (by omega)
  have g : u*r≤0 := by
    by_cases z : u≤0
    · exact mul_nonpos_of_nonpos_of_nonneg z (by omega)
    exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  have w := mul_nonpos_of_nonneg_of_nonpos (add_nonneg (sq_nonneg a)
    (mul_nonneg (show (0:ℤ)≤6 by decide) (sq_nonneg b))) g
  unfold u at w
  exact Or.inr (by linarith only [w,congrArg (fun z : ℤ => 6*b*r*z) e])

theorem diagonal_estimate (s r : ℤ) (hs : 0 < s) (hr : r≠0)
    (one : ∀ t u : ℤ, u%3=r%3 → 6*t^2+u^2=6*s^2+r^2 → (0 < u ↔ 0 < r) → u=r)
    (p : ℕ) (hp : p.Prime) (a : ℤ) (ha : 0 < a)
    (e : a^2+6=(p:ℤ) ∨ a^2+6=2*p) (h : (p:ℤ)∣6*s^2+r^2) :
    a*s=|r| ∨ (a^2-6)*|r|≤12*a*s := by
  have d : (p:ℤ)∣(a*s+r)*(a*s-r) := by
    have y : (p:ℤ)∣a^2+6 := by rcases e with e|e <;> simp [e]
    rw [show (a*s+r)*(a*s-r)=(a^2+6)*s^2-(6*s^2+r^2) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left y _) h
  have g : ∃ b : ℤ, (b=1 ∨ b= -1) ∧ (p:ℤ)∣a*s+b*r := by
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp d with i|i
    · exact ⟨1,Or.inl rfl,by simpa using i⟩
    exact ⟨-1,Or.inr rfl,by simpa [sub_eq_add_neg] using i⟩
  obtain ⟨b,f,t⟩ := g
  have j : b^2=1 := by rcases f with rfl|rfl <;> decide
  have z : a^2+6*b^2∣2*(a*s+b*r) := by
    rw [j,mul_one]
    rcases e with e|e <;> rw [e]
    · exact dvd_mul_of_dvd_right t _
    exact mul_dvd_mul_left _ t
  have v : |b*r|=|r| := by rcases f with rfl|rfl <;> simp
  rcases diagonal_unique s r one a b (by omega) z with w|w
  · left
    rw [← v,show b*r= -(a*s) by linarith only [w],abs_neg,abs_of_pos (mul_pos ha hs)]
  right
  have l := mul_le_mul_of_nonneg_left ((le_abs_self (b*r)).trans v.le)
    (show 0≤12*a*s by exact mul_nonneg (mul_nonneg (by decide) ha.le) hs.le)
  rw [j] at w
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hr)
  rw [mul_assoc,←sq,sq_abs]
  linarith only [l,w]

theorem diagonal_limits (s r : ℤ) (hs : 0 < s) (os : s%2=1) (hr : r≠0) (ev : r%2=0)
    (one : ∀ t u : ℤ, u%3=r%3 → 6*t^2+u^2=6*s^2+r^2 → (0 < u ↔ 0 < r) → u=r) :
    (11∣6*s^2+r^2 → 5*|r|≤24*s) ∧ (31∣6*s^2+r^2 → 19*|r|≤60*s) := by
  constructor
  · intro h
    have i := diagonal_estimate s r hs hr one 11 (by decide) 4 (by decide) (by decide) h
    norm_num at i
    omega
  intro h
  have i := diagonal_estimate s r hs hr one 31 (by decide) 5 (by decide) (by decide) h
  norm_num at i
  have x : |r|=r ∨ |r|= -r := (le_total 0 r).imp abs_of_nonneg abs_of_nonpos
  omega

/- A one-step improvement is enough. Induct on the nonnegative part
of the gap, stopping as soon as it has become negative. -/
set_option maxHeartbeats 1400000 in
private theorem enter_region (h₁ : H1) (N : ℕ) (hn : 240000019 < N) (res : N%24=19)
    (hf : Squarefree N) (s x y : ℤ) (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 < y)
    (h3 : x%3=0) (k3 : y%3≠0) (he : 3*s^2+x^2+y^2=(N:ℤ)) :
    ∃ t u v : ℤ, 0 < t ∧ 0 < v ∧ v < u ∧ u%3=0 ∧ v%3≠0 ∧ 3*t^2+u^2+v^2=(N:ℤ) := by
  by_cases spl : (N%5=2 ∨ N%5=3) ∧ (N%7=1 ∨ N%7=2 ∨ N%7=4)
  · exact split_region N res spl.1 spl.2
  by_cases extra : (N%5=2 ∨ N%5=3) ∧
      (N%17=3 ∨ N%17=5 ∨ N%17=6 ∨ N%17=7 ∨ N%17=10 ∨ N%17=11 ∨ N%17=12 ∨ N%17=14)
  · exact split_region_17 N res extra.1 extra.2
  by_cases root : ∃ r : ℤ, (N:ℤ) ∣ r^2+30
  · obtain ⟨r,h⟩ := root
    obtain ⟨t,z,hp,hz,k,g⟩ := good_thirty N res r h
    exact ⟨t,3*z,z,hp,hz,by omega,by omega,k,g⟩
  have nr (hp : N.Prime) : N%5≠2 ∧ N%5≠3 :=
    ⟨fun h => root (prime_root_thirty N res hp (.inl h)),
     fun h => root (prime_root_thirty N res hp (.inr h))⟩
  induction height : (y-x).toNat using Nat.strongRecOn generalizing s x y with
  | ind n ih =>
    by_cases hit : y < x
    · exact ⟨s,x,y,hs,hy,hit,h3,k3,he⟩
    have lt : x < y := by clear * - hit h3 k3; omega
    have down (w : ℤ) (less : w < y-x) : w.toNat < n := by
      clear * - lt less height
      omega
    by_cases hd : 5 ∣ 4*x+3*y
    · obtain ⟨u,v,hu,hv,h3',k3',eq,dec,_⟩ := turn_five x y hx hy h3 k3 hd
      exact ih (v-u).toNat (down _ (dec lt)) s u v hs hu.le hv h3' k3'
        (by linarith only [he,eq]) rfl
    by_cases same : ∃ u v : ℤ, u%3=0 ∧ u^2+v^2=x^2+y^2 ∧ x < u
    · obtain ⟨u,v,g,e,d⟩ := same
      have ux := pow_lt_pow_left₀ d hx (by decide : 2≠0)
      have lv : |v| < y := by
        by_contra bad
        have z := pow_le_pow_left₀ hy.le (le_of_not_gt bad) 2
        rw [sq_abs] at z
        clear * - ux e z
        omega
      have nz : |v|%3≠0 := by
        have a := square_three |v|
        rw [sq_abs] at a
        have b := square_three u
        have c := square_three x
        have f := square_three y
        clear * - a b c f e g h3 k3
        omega
      have hv : 0 < |v| := by
        have l := abs_nonneg v
        clear * - nz l
        omega
      exact ih (|v| -u).toNat (down _ (by clear * - lv d; omega))
        s u |v| hs (hx.trans d.le) hv g nz
        (by rw [sq_abs,add_assoc,e,← add_assoc,he]) rfl
    have peak (u v : ℤ) (g : u%3=0) (e : u^2+v^2=x^2+y^2) : u ≤ x :=
      le_of_not_gt (fun w => same ⟨u,v,g,e,w⟩)
    obtain ⟨h₅,h₁₃⟩ := circle_exclusions x y hx lt h3 hd peak
    have bound := circle_prime_bound x y hx hy h3 peak
    obtain ⟨t,u,v,ht,_,hu,hv,h3',k3',eq,dec⟩ :
        ∃ t u v : ℤ, 0 < t ∧ t≠s ∧ 0 ≤ u ∧ 0 < v ∧ u%3=0 ∧ v%3≠0 ∧
          3*t^2+u^2+v^2=(N:ℤ) ∧ v-u < y-x := by
      by_contra none
      obtain ⟨X,Y⟩ := axial_extrema N res s x y hs hx hy h3 k3 he
        (fun t u v ht hu hv g k e d => le_of_not_gt
          (fun better => none ⟨t,u,v,ht,d,hu,hv,g,k,e,better⟩))
      have test (r t u : ℤ) (j : r=y-x ∨ r=y+x) (f : u%3=y%3)
          (e : 6*t^2+u^2=6*s^2+r^2) : y-x ≤ u := by
        refine (diagonal_sections N res s x y hs hx hy h3 k3 he ?_ r t u j f e).1 lt
        intro t u v ht hu hv g k eq d
        rw [max_eq_left (sub_nonneg.mpr lt.le)]
        exact le_of_not_gt (fun h => none ⟨t,u,v,ht,d,hu,hv,g,k,eq,h⟩)
      have gap (t u : ℤ) (f : u%3=(y-x)%3) (e : 6*t^2+u^2=6*s^2+(y-x)^2) : y-x ≤ u :=
        test (y-x) t u (Or.inl rfl) (by clear * - h3 f; omega) e
      exact none (h₁ N hn res hf spl extra root nr s x y hs hx lt h3 k3 he hd peak h₅ h₁₃
        (circle_not_65 x y hx lt h3 peak) (circle_product_bound x y hx lt h3 peak) bound
        X Y (axial_cuts s x y X Y) (gap_coprime N res hf s x y lt h3 k3 he X Y)
        test (diagonal_test s (y-x) hs (sub_pos.mpr lt) gap)
        (diagonal_prime s (y-x) hs (sub_pos.mpr lt) gap))
    exact ih (v-u).toNat (down _ dec) t u v ht hu hv h3' k3' eq rfl

set_option maxHeartbeats 1400000 in
private theorem from_favorable (h₂ : H2) (N : ℕ) (hn : 240000019 < N) (res : N%24=19)
    (hf : Squarefree N) (s x y : ℤ) (hs : 0 < s) (hy : 0 < y) (hlt : y < x)
    (h3 : x%3=0) (k3 : y%3≠0) (he : 3*s^2+x^2+y^2=(N:ℤ)) :
    let R (t : ℕ × ℕ × ℕ) := t.1%2=1 ∧ t.2.1%3=1 ∧ t.2.2%3=2 ∧
      3*t.1^2+8*t.2.1^2+8*t.2.2^2=N
    ∃ a b, a ≠ b ∧ R a ∧ R b := by
  by_cases rest : ¬ 5 ∣ 4*x+3*y ∨ x=3*y
  · obtain ⟨t,u,v,ht,hv,hl,hu,eq,diff⟩ :
        ∃ t u v : ℤ, 0 < t ∧ 0 ≤ v ∧ v < u ∧ u%3=0 ∧
          3*t^2+u^2+v^2=(N:ℤ) ∧ (t≠s ∨ u≠x) := by
      by_cases spl : (N%5=2 ∨ N%5=3) ∧ (N%7=1 ∨ N%7=2 ∨ N%7=4)
      · exact second_region N (by clear * - hn; omega) res hf spl.1 spl.2 s x y hs hy hlt h3 k3 he
      by_cases extra : (N%5=2 ∨ N%5=3) ∧
        (N%17=3 ∨ N%17=5 ∨ N%17=6 ∨ N%17=7 ∨ N%17=10 ∨ N%17=11 ∨ N%17=12 ∨ N%17=14)
      · exact second_region_17 N (by clear * - hn; omega) res hf extra.1 extra.2 s x y hs hy hlt h3 k3 he
      by_cases same : ∃ u v : ℤ, 0 ≤ v ∧ v < u ∧ u%3=0 ∧ u^2+v^2=x^2+y^2 ∧ u≠x
      · obtain ⟨u,v,hv,hu,g,e,d⟩ := same
        exact ⟨s,u,v,hs,hv,hu,g,by rw [add_assoc,e,← add_assoc,he],.inr d⟩
      have unique (u v : ℤ) (hv : 0 ≤ v) (hu : v < u) (g : u%3=0) (e : u^2+v^2=x^2+y^2) :
          u=x := by
        by_contra d
        exact same ⟨u,v,hv,hu,g,e,d⟩
      by_contra lost
      have fixed (t u v : ℤ) (ht : 0 < t) (hv : 0 ≤ v) (l : v < u) (g : u%3=0)
          (eq : 3*t^2+u^2+v^2=(N:ℤ)) : t=s :=
        Classical.byContradiction fun d => lost ⟨t,u,v,ht,hv,l,g,eq,.inl d⟩
      have stop (t u v : ℤ) (ht : 0 < t) (_ : 0 ≤ u) (hv : 0 < v) (g : u%3=0)
          (_ : v%3≠0) (e : 3*t^2+u^2+v^2=(N:ℤ)) (d : t≠s) : y-x ≤ v-u := by
        have h : u ≤ v := le_of_not_gt (fun l => d (fixed t u v ht hv.le l g e))
        clear * - hlt h
        omega
      obtain ⟨X,Y⟩ := axial_extrema N res s x y hs (hy.trans hlt).le hy h3 k3 he stop
      have test (r t u : ℤ) (j : r=y-x ∨ r=y+x) (f : u%3=y%3)
          (e : 6*t^2+u^2=6*s^2+r^2) : (0 < u ↔ 0 < r) → u=r := by
        refine (diagonal_sections N res s x y hs (hy.trans hlt).le hy h3 k3 he ?_ r t u j f e).2 hlt
        intro t u v ht _ hv g _ eq d
        rw [max_eq_right (sub_nonpos.mpr hlt.le)]
        exact sub_nonneg.mpr (le_of_not_gt (fun l => d (fixed t u v ht hv.le l g eq)))
      have limit (r : ℤ) (j : r=y-x ∨ r=y+x) :
          (11∣6*s^2+r^2 → 5*|r|≤24*s) ∧ (31∣6*s^2+r^2 → 19*|r|≤60*s) := by
        obtain ⟨os,ex,ey,_⟩ := seed_congruences s x y (by clear * - he res; omega)
        apply diagonal_limits s r hs os (by clear * - j hy hlt; omega) (by clear * - j ex ey; omega)
        intro t u w e
        exact test r t u j (by clear * - j h3 w; omega) e
      have narrow : (∃ r : ℤ, (N:ℤ) ∣ r^2+30) →
          x=3*y ∧ (N.Prime ∨ 5∣N ∧ (N/5).Prime) := by
        rintro ⟨r,hr⟩
        obtain ⟨line,w⟩ := only_thirty N res s x y hy he unique fixed r hr
        refine ⟨line,?_⟩
        by_contra bad
        obtain ⟨z,hz,d,t⟩ := change_root N res hf bad r hr
        exact (w z hz).elim d t
      obtain ⟨t,u,v,ht,hv,hu,g,e,d⟩ :=
        h₂ N hn res hf spl extra s x y hs hy hlt h3 k3 he rest unique
          (circle_unique_five x y hy hlt h3 rest unique)
          (circle_unique_bound x y hy hlt h3 unique)
        (common_turns x y hy hlt h3 unique) (separation x y hy hlt h3 unique)
        narrow X Y (axial_cuts s x y X Y) test limit
      exact lost ⟨t,u,v,ht,hv,hu,g,e,.inl d⟩
    exact angle_pair N res s x y t u v he eq h3 hu
      (by clear * - hy hlt; omega) (by clear * - hv hl; omega)
      (by clear * - hs ht diff; omega)
  obtain ⟨u,v,hu,hv,h3',_,eq,_,order,ne⟩ := turn_five x y (hy.trans hlt).le hy h3 k3
    (by clear * - rest; omega)
  exact angle_pair N res s x y s u v he (by linarith only [he,eq]) h3 h3'
    (by clear * - hy hlt; omega)
    (by have d := order hlt; clear * - hv d; omega)
    (.inr (ne (by clear * - rest; omega)).symm)

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_oeis_a254631_R1.H2 := by
  intro h₁ h₂ n hn
  obtain ⟨c,m,he,hf⟩ := Nat.sq_mul_squarefree (24*n+19)
  rw [pow_two] at he
  by_cases h : c ≤ 240000019
  · exact bounded_cofactor n c m hn h he
  have res : m*m*c % 24 = 19 := by omega
  have r := base_residue m c res
  obtain ⟨ho,hu⟩ := divisor_ok res m ⟨m*c,Nat.mul_assoc ..⟩
  apply count_points
  rw [← he]
  apply scale_points c m (by clear * - ho; omega) ho hu
  obtain ⟨s,x,y,hs,hx,hy,h3,k3,he⟩ := signed_ternary c r
  obtain ⟨t,u,v,ht,hv,hlt,h3',k3',eq⟩ :=
    enter_region h₁ c (lt_of_not_ge h) r hf s x y hs hx hy h3 k3 he
  exact from_favorable h₂ c (lt_of_not_ge h) r hf t u v ht hv hlt h3' k3' eq

end OMA.R_oeis_a254631_R1_H2_R2
