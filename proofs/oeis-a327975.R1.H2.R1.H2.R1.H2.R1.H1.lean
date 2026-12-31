import OMAReductions.R_oeis_a327975_R1_H2_R1_H2_R1_H2_R1

/-!
# First exits in the arithmetic-derivative tree of 5

A single strictly growing path supplies exits for all bounds from 5
through 10^108, always within 34 derivatives of the root.

At an even node 2p, choose primes q,r with q+r = 2p and qr-2 prime.
The next two nodes can be qr and 2(qr-2). This allows unequal summands
when the repeated square construction stops. We end with a square.
The proof checks the edges directly, including the initial 5 to 6.

The edge calculation builds on the earlier interval proof
https://github.com/lefttosolve2/open-math-agents/blob/b7ffcce7d7f332018eadb7ffa5297a88789ae5d5/proofs/oeis-a327975.R1.H2.R1.H2.R1.H1.lean
and the preimage discussion in Left to Solve note 3135547.
-/

namespace DerivativePath

open OMA.S_oeis_a327975

private theorem edge {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    arithDeriv (p*q) = p+q := by
  unfold arithDeriv
  by_cases he : p = q
  · subst q
    rw [← sq, Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0), hp.primeFactors,
      Finset.sum_singleton, Nat.factorization_pow, Finsupp.smul_apply,
      hp.factorization_self, sq, Nat.mul_div_cancel_left p hp.pos]
    simp [Nat.mul_two]
  · rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
      show ({p} : Finset ℕ) ∪ {q} = {p,q} by rfl, Finset.sum_pair he,
      Nat.mul_div_cancel_left q hp.pos, Nat.mul_div_cancel p hq.pos,
      Nat.factorization_mul hp.ne_zero hq.ne_zero]
    simp [hp.factorization, hq.factorization, he, Ne.symm he, add_comm]

def Exit (B depth : ℕ) : Prop :=
  ∃ m ≤ B^2 / 4, B < m ∧ (∀ p ≤ m, p.Prime → ¬ p^p ∣ m) ∧
    ∃ k ≤ depth, k ≤ B+1 ∧ arithDeriv^[k] m = 5 ∧ ∀ i < k, arithDeriv^[i+1] m ≤ B

-- Along a growing path we retain the exits already obtained.
private def Reached (x d : ℕ) : Prop :=
  d < x ∧ arithDeriv^[d] x = 5 ∧ (∀ i ≤ d, arithDeriv^[i] x ≤ x) ∧
    ∀ B : ℕ, 5 ≤ B → B < x → Exit B d

private lemma initial : Reached 5 0 := by
  refine ⟨by decide, rfl, ?_, ?_⟩
  · intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact le_rfl
  · intro B h1 h2
    omega

private lemma push {x d p q : ℕ} (hx : Reached x d)
    (hp : p.Prime) (hq : q.Prime) (sum : p + q = x) (grow : x < p*q) :
    Reached (p*q) (d+1) := by
  obtain ⟨hd, he, hm, old⟩ := hx
  have step (i : ℕ) : arithDeriv^[i+1] (p*q) = arithDeriv^[i] x := by
    rw [Function.iterate_succ_apply, edge hp hq, sum]
  have reaches := (step d).trans he
  refine ⟨by omega, reaches, ?_, ?_⟩
  · rintro (_ | i) hi
    · exact le_rfl
    · rw [step]
      exact (hm i (by omega)).trans grow.le
  intro B b5 b
  by_cases h : B < x
  · obtain ⟨m,bm,mb,free,k,hk,t,root,below⟩ := old B b5 h
    exact ⟨m,bm,mb,free,k,by omega,t,root,below⟩
  have size : 4*(p*q) ≤ x^2 := by
    rw [← sum]
    zify
    nlinarith [sq_nonneg ((p : ℤ) - q)]
  have le := size.trans (Nat.pow_le_pow_left (le_of_not_gt h) 2)
  refine ⟨p*q,by omega,b,fun r _ => OMA.R_oeis_a327975_R1.sieve reaches r,
    d+1,le_rfl,by omega,reaches,?_⟩
  intro i hi
  rw [step]
  exact (hm i (by omega)).trans (le_of_not_gt h)

/-- Verify a path using only the prime pairs defining its edges. -/
private def walk (prime : ℕ → Bool) (top : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | x, [] => decide (top < x)
  | x, (p,q) :: rest =>
    prime p && prime q && decide (p+q = x ∧ x < p*q) && walk prime top (p*q) rest

private theorem walk_sound {prime : ℕ → Bool} (sound : ∀ a, prime a = true → Nat.Prime a)
    {top : ℕ} (xs : List (ℕ × ℕ)) {x d : ℕ} (hx : Reached x d)
    (h : walk prime top x xs = true) :
    ∀ B : ℕ, 5 ≤ B → B ≤ top → Exit B (d + xs.length) := by
  induction xs generalizing x d with
  | nil =>
    simp only [walk, decide_eq_true_eq] at h
    intro B hb ht
    exact hx.2.2.2 B hb (lt_of_le_of_lt ht h)
  | cons z zs ih =>
    obtain ⟨p,q⟩ := z
    simp only [walk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp,hq⟩,hs,hl⟩,more⟩ := h
    rw [List.length_cons, show d + (zs.length+1) = d + 1 + zs.length by omega]
    exact ih (push hx (sound p hp) (sound q hq) hs hl) more

/-- Reduce after each binary digit of the exponent. -/
def residue (q a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h+1, e =>
    let t := residue q a h (e / 2)
    (t * t * (if e % 2 = 0 then 1 else a)) % q

theorem cast_residue {q a h e : ℕ} (he : e < 2 ^ h) :
    ((residue q a h e : ℕ) : ZMod q) = (a : ZMod q) ^ e := by
  induction h generalizing e with
  | zero =>
    rw [pow_zero] at he
    have : e = 0 := by omega
    simp [this, residue]
  | succ h ih =>
    rw [pow_succ] at he
    simp only [residue, ZMod.natCast_mod, Nat.cast_mul, ih (show e / 2 < 2^h by omega)]
    by_cases hb : e % 2 = 0
    · rw [if_pos hb, Nat.cast_one, mul_one, ← pow_add]
      congr 1
      omega
    · rw [if_neg hb, ← pow_add, ← pow_succ]
      congr 1
      omega

theorem one_iff {q a h e : ℕ} (hq : 3 ≤ q) (he : e < 2^h) :
    residue q a h e = 1 ↔ (a : ZMod q) ^ e = 1 := by
  rw [← cast_residue he]
  constructor
  · intro h1
    rw [h1, Nat.cast_one]
  · intro heq
    have hlt : residue q a h e < q := by
      cases h with
      | zero => simp only [residue]; omega
      | succ h => exact Nat.mod_lt _ (by omega)
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hval
    exact hval

-- Lucas tests may use primes already certified in the same list.
private def known (ps : List ℕ) (q : ℕ) : Bool :=
  if q < 1000 then decide q.Prime else ps.contains q

private lemma known_sound {ps : List ℕ} (h : ∀ q ∈ ps, Nat.Prime q) (q : ℕ)
    (e : known ps q = true) : Nat.Prime q := by
  unfold known at e
  split at e
  · exact of_decide_eq_true e
  · exact h q (by simpa using e)

private def valid (ps : List ℕ) (q a h : ℕ) (fs : List ℕ) : Bool :=
  decide (3 ≤ q ∧ q ≤ 2^h ∧ (q-1) ∣ fs.prod ^ 64 ∧ residue q a h (q-1) = 1) &&
    fs.all fun p => known ps p && decide (residue q a h ((q-1)/p) ≠ 1)

private lemma factor_mem {p : ℕ} (hp : p.Prime) {fs : List ℕ}
    (h : ∀ f ∈ fs, Nat.Prime f) (hd : p ∣ fs.prod) : p ∈ fs := by
  induction fs with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons f fs ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (h f (by simp))).mp hd))
    · exact List.mem_cons.mpr (.inr (ih (fun a ha => h a (by simp [ha])) hd))

private lemma valid_sound {ps : List ℕ} {q a h : ℕ} {fs : List ℕ}
    (prime : ∀ t ∈ ps, Nat.Prime t) (hv : valid ps q a h fs = true) : q.Prime := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hq, hb, hd, he⟩, hs⟩ := hv
  have h1 : (a : ZMod q) ^ (q-1) = 1 := (one_iff hq (by omega : q-1 < 2^h)).mp he
  apply lucas_primality q a h1
  intro p hp hdiv
  have hm : p ∈ fs :=
    factor_mem hp (fun f hf => known_sound prime f (hs f hf).1)
      (hp.dvd_of_dvd_pow (hdiv.trans hd))
  have hl : (q-1)/p < 2^h := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  exact fun heq => (hs p hm).2 ((one_iff hq hl).mpr heq)

private abbrev Cert := ℕ × ℕ × ℕ × List ℕ

private def check (top : ℕ) (path : List (ℕ × ℕ)) : List ℕ → List Cert → Bool
  | ps, [] => walk (known ps) top 5 path
  | ps, (q,a,h,fs) :: rest => valid ps q a h fs && check top path (q :: ps) rest

private theorem check_sound {top : ℕ} {path : List (ℕ × ℕ)}
    {ps : List ℕ} (pr : ∀ q ∈ ps, Nat.Prime q) (cs : List Cert)
    (ok : check top path ps cs = true) :
    ∀ B, 5 ≤ B → B ≤ top → Exit B path.length := by
  induction cs generalizing ps with
  | nil =>
    rw [check] at ok
    simpa only [Nat.zero_add] using walk_sound (known_sound pr) path initial ok
  | cons z rest ih =>
    obtain ⟨q,a,h,fs⟩ := z
    rw [check, Bool.and_eq_true] at ok
    apply ih _ ok.2
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hl
    · exact valid_sound pr ok.1
    · exact pr t hl

private def path : List (ℕ × ℕ) :=
  [(2, 3),
   (3, 3),
   (2, 7),
   (7, 7),
   (2, 47),
   (47, 47),
   (2, 2207),
   (17, 4397),
   (2, 74747),
   (53, 149441),
   (2, 7920371),
   (131, 15840611),
   (2, 2075120039),
   (1499, 4150238579),
   (2, 6221207629919),
   (11909, 12442415247929),
   (2, 148176723187586459),
   (7589, 296353446375165329),
   (2, 2249026304541129681779),
   (55949, 4498052609082259307609),
   (2, 251661545425543326001415939),
   (10169, 503323090851086652002821709),
   (2, 5118292510864700164216693958819),
   (21569, 10236585021729400328433387896069),
   (2, 220792902333681435683979743530312259),
   (32909, 441585804667362871367959487060591609),
   (2, 14532147245798244733848178759677009260579),
   (12149, 29064294491596489467696357519354018509009),
   (2, 353102113778405750543043047502631970865950339),
   (23279, 706204227556811501086086095005263941731877399),
   (2, 16439728213295014933782998205627539299576373971319),
   (89069, 32879456426590029867565996411255078599152747853569),
   (2, 2928540304459947370274235734354078595747936098569537259),
   (2928540304459947370274235734354078595747936098569537259, 2928540304459947370274235734354078595747936098569537259)]

-- Each row gives a prime, a Lucas witness, an exponent bit bound and
-- the distinct prime divisors of the predecessor.
private def certificates : List Cert :=
  [(1103, 5, 11, [2, 19, 29]),
   (2207, 5, 12, [2, 1103]),
   (4397, 2, 13, [2, 7, 157]),
   (74747, 2, 17, [2, 7, 19, 281]),
   (149441, 3, 18, [2, 5, 467]),
   (792037, 2, 20, [2, 3, 7, 449]),
   (7920371, 2, 23, [2, 5, 792037]),
   (6311, 7, 13, [2, 5, 631]),
   (15840611, 2, 24, [2, 5, 251, 6311]),
   (1842913, 5, 21, [2, 3, 79]),
   (2075120039, 11, 31, [2, 563, 1842913]),
   (1499, 2, 11, [2, 7, 107]),
   (2141, 2, 12, [2, 5, 107]),
   (15889, 21, 14, [2, 3, 331]),
   (4150238579, 2, 32, [2, 61, 2141, 15889]),
   (968963, 2, 20, [2, 19, 43, 593]),
   (93020449, 13, 27, [2, 3, 968963]),
   (8185799513, 3, 33, [2, 11, 93020449]),
   (163715990261, 7, 38, [2, 5, 8185799513]),
   (6221207629919, 7, 43, [2, 19, 163715990261]),
   (11909, 2, 14, [2, 13, 229]),
   (1871, 14, 11, [2, 5, 11, 17]),
   (1879, 6, 11, [2, 3, 313]),
   (1117, 2, 11, [2, 3, 31]),
   (6703, 5, 13, [2, 3, 1117]),
   (442399, 3, 19, [2, 3, 11, 6703]),
   (12442415247929, 3, 44, [2, 1871, 1879, 442399]),
   (119851, 3, 17, [2, 3, 5, 17, 47]),
   (41131, 10, 16, [2, 3, 5, 457]),
   (493573, 2, 19, [2, 3, 41131]),
   (88843141, 6, 27, [2, 3, 5, 493573]),
   (618170575079, 13, 40, [2, 7, 71, 88843141]),
   (148176723187586459, 2, 58, [2, 119851, 618170575079]),
   (7589, 2, 13, [2, 7, 271]),
   (1187, 2, 11, [2, 593]),
   (16619, 2, 15, [2, 7, 1187]),
   (123379457, 3, 27, [2, 29, 16619]),
   (264301, 10, 19, [2, 3, 5, 881]),
   (150122969, 3, 28, [2, 71, 264301]),
   (296353446375165329, 3, 59, [2, 123379457, 150122969]),
   (16979, 2, 15, [2, 13, 653]),
   (419687, 5, 19, [2, 223, 941]),
   (2531, 2, 12, [2, 5, 11, 23]),
   (106303, 3, 17, [2, 3, 7, 2531]),
   (20835389, 2, 25, [2, 7, 106303]),
   (22543890899, 2, 35, [2, 541, 20835389]),
   (2249026304541129681779, 2, 71, [2, 7, 16979, 419687, 22543890899]),
   (55949, 2, 16, [2, 71, 197]),
   (3709, 2, 12, [2, 3, 103]),
   (4523, 5, 13, [2, 7, 17, 19]),
   (79930457, 3, 27, [2, 47, 4523]),
   (51114234194116583041, 7, 66, [2, 3, 5, 37, 809, 3709, 79930457]),
   (4498052609082259307609, 3, 72, [2, 11, 51114234194116583041]),
   (1759, 6, 11, [2, 3, 293]),
   (49253, 2, 16, [2, 7, 1759]),
   (105541, 2, 17, [2, 3, 5, 1759]),
   (42216401, 3, 26, [2, 5, 105541]),
   (19928336524853, 2, 45, [2, 7, 23, 733, 42216401]),
   (232253084191958151143, 5, 68, [2, 41, 311, 457, 19928336524853]),
   (251661545425543326001415939, 2, 88, [2, 11, 49253, 232253084191958151143]),
   (10169, 3, 14, [2, 31, 41]),
   (2221, 2, 12, [2, 3, 5, 37]),
   (1039429, 7, 20, [2, 3, 13, 2221]),
   (1193, 3, 11, [2, 149]),
   (2543, 5, 12, [2, 31, 41]),
   (5087, 5, 13, [2, 2543]),
   (2646287923, 2, 32, [2, 3, 277, 313, 5087]),
   (340958321151013, 5, 49, [2, 3, 1193, 2646287923]),
   (503323090851086652002821709, 2, 89, [2, 23, 43, 359, 1039429, 340958321151013]),
   (146743, 3, 18, [2, 3, 37, 661]),
   (1269017, 3, 21, [2, 7, 17, 31, 43]),
   (83755123, 2, 27, [2, 3, 11, 1269017]),
   (3847, 5, 12, [2, 3, 641]),
   (1061773, 2, 21, [2, 3, 23, 3847]),
   (28558752588791, 38, 45, [2, 5, 17, 41, 227, 1061773]),
   (5118292510864700164216693958819, 2, 103, [2, 23, 317, 146743, 83755123, 28558752588791]),
   (21569, 3, 15, [2, 337]),
   (5052889, 11, 23, [2, 3, 149, 157]),
   (236566157203, 3, 38, [2, 3, 17, 5052889]),
   (1419396943219, 10, 41, [2, 3, 236566157203]),
   (56843, 2, 16, [2, 97, 293]),
   (4206383, 5, 23, [2, 37, 56843]),
   (5416507, 2, 23, [2, 3, 17, 31, 571]),
   (136703417785087, 3, 47, [2, 3, 4206383, 5416507]),
   (10236585021729400328433387896069, 2, 104, [2, 11, 109, 1419396943219, 136703417785087]),
   (1931, 2, 11, [2, 5, 193]),
   (1973, 2, 11, [2, 17, 29]),
   (11839, 3, 14, [2, 3, 1973]),
   (22778237, 2, 25, [2, 13, 37, 11839]),
   (76369, 11, 17, [2, 3, 37, 43]),
   (11115257, 3, 24, [2, 23, 193, 313]),
   (1697722123667, 2, 41, [2, 76369, 11115257]),
   (220792902333681435683979743530312259, 2, 118, [2, 59, 167, 443, 577, 587, 1931, 22778237, 1697722123667]),
   (32909, 2, 16, [2, 19, 433]),
   (789391, 3, 20, [2, 3, 5, 7, 179]),
   (24109, 2, 15, [2, 3, 7, 41]),
   (686238577, 7, 30, [2, 3, 593, 24109]),
   (4117431463, 3, 32, [2, 3, 686238577]),
   (13709, 2, 14, [2, 23, 149]),
   (18753913, 5, 25, [2, 3, 19, 13709]),
   (8514276503, 5, 33, [2, 227, 18753913]),
   (8018268811041233, 3, 53, [2, 71, 829, 8514276503]),
   (48109612866247399, 3, 56, [2, 3, 8018268811041233]),
   (441585804667362871367959487060591609, 3, 119, [2, 353, 789391, 4117431463, 48109612866247399]),
   (2729, 3, 12, [2, 11, 31]),
   (357659, 2, 19, [2, 7, 59, 433]),
   (1229, 2, 11, [2, 307]),
   (2459, 2, 12, [2, 1229]),
   (117028729, 7, 27, [2, 3, 661, 2459]),
   (30319, 3, 15, [2, 3, 31, 163]),
   (1758503, 5, 21, [2, 29, 30319]),
   (5897, 3, 13, [2, 11, 67]),
   (2600046271, 3, 32, [2, 3, 5, 23, 71, 5897]),
   (133078137914852462179, 3, 67, [2, 3, 7, 11, 1758503, 2600046271]),
   (7444355431497985270495233554699, 2, 103, [2, 239, 117028729, 133078137914852462179]),
   (14532147245798244733848178759677009260579, 2, 134, [2, 2729, 357659, 7444355431497985270495233554699]),
   (3037, 2, 12, [2, 3, 11, 23]),
   (12149, 2, 14, [2, 3037]),
   (41719, 6, 16, [2, 3, 17, 409]),
   (113892871, 3, 27, [2, 3, 5, 7, 13, 41719]),
   (8263, 3, 14, [2, 3, 17]),
   (5844329, 6, 23, [2, 7, 17, 877]),
   (175298836613011, 3, 48, [2, 3, 5, 11, 8263, 5844329]),
   (631273, 5, 20, [2, 3, 29, 907]),
   (1601, 3, 11, [2, 5]),
   (57637, 2, 16, [2, 3, 1601]),
   (14755073, 3, 24, [2, 57637]),
   (90983832805370473, 5, 57, [2, 3, 11, 37, 631273, 14755073]),
   (29064294491596489467696357519354018509009, 3, 135, [2, 113892871, 175298836613011, 90983832805370473]),
   (25246769, 3, 25, [2, 17, 101, 919]),
   (5655276257, 3, 33, [2, 7, 25246769]),
   (959719, 3, 20, [2, 3, 17, 97]),
   (1531, 2, 11, [2, 3, 5, 17]),
   (51829, 2, 16, [2, 3, 7, 617]),
   (8209, 7, 14, [2, 3, 19]),
   (9133, 6, 14, [2, 3, 761]),
   (3287881, 31, 22, [2, 3, 5, 9133]),
   (107960860517, 2, 37, [2, 8209, 3287881]),
   (17133431532470385767, 5, 64, [2, 1531, 51829, 107960860517]),
   (69210907877770902595054909, 2, 86, [2, 3, 113, 331, 17133431532470385767]),
   (664230232975464128676235022105711, 7, 110, [2, 5, 959719, 69210907877770902595054909]),
   (353102113778405750543043047502631970865950339, 2, 148, [2, 47, 5655276257, 664230232975464128676235022105711]),
   (23279, 7, 15, [2, 103, 113]),
   (1475861, 2, 21, [2, 5, 109, 677]),
   (2951723, 2, 22, [2, 1475861]),
   (1109, 2, 11, [2, 277]),
   (103265051, 2, 27, [2, 5, 7, 113, 373]),
   (1858770919, 3, 31, [2, 3, 103265051]),
   (4122753898343, 5, 42, [2, 1109, 1858770919]),
   (4919, 13, 13, [2, 2459]),
   (9839, 7, 14, [2, 4919]),
   (103913, 3, 17, [2, 31, 419]),
   (363223960886863, 3, 49, [2, 3, 17, 43, 9839, 103913]),
   (5390938802584439239774204832401, 13, 103, [2, 3, 5, 4122753898343, 363223960886863]),
   (32345632815506635438645228994407, 3, 105, [2, 3, 5390938802584439239774204832401]),
   (706204227556811501086086095005263941731877399, 7, 149, [2, 7, 479, 1103, 2951723, 32345632815506635438645228994407]),
   (49531, 10, 16, [2, 3, 5, 13, 127]),
   (80153, 3, 17, [2, 43, 233]),
   (54984959, 14, 26, [2, 7, 80153]),
   (54469200084581, 2, 46, [2, 5, 49531, 54984959]),
   (14897, 3, 14, [2, 7, 19]),
   (4597, 5, 13, [2, 3, 383]),
   (27583, 3, 15, [2, 3, 4597]),
   (1777, 5, 11, [2, 3, 37]),
   (597073, 10, 20, [2, 3, 7, 1777]),
   (255471392422030945553, 3, 68, [2, 7, 31, 787, 811, 27583, 597073]),
   (12773569621101547277651, 2, 74, [2, 5, 255471392422030945553]),
   (4438484660021312342245747326471383, 7, 112, [2, 7, 29, 73, 787, 14897, 12773569621101547277651]),
   (8876969320042624684491494652942767, 5, 113, [2, 4438484660021312342245747326471383]),
   (16439728213295014933782998205627539299576373971319, 7, 164, [2, 17, 54469200084581, 8876969320042624684491494652942767]),
   (3181, 7, 12, [2, 3, 5, 53]),
   (89069, 2, 17, [2, 7, 3181]),
   (1301893, 2, 21, [2, 3, 23, 53, 89]),
   (9677, 2, 14, [2, 41, 59]),
   (363119, 11, 19, [2, 7, 37, 701]),
   (330306840923, 2, 39, [2, 47, 9677, 363119]),
   (860048328099534479, 11, 60, [2, 1301893, 330306840923]),
   (10750604101244180987501, 2, 74, [2, 5, 860048328099534479]),
   (64503624607465085925007, 5, 76, [2, 3, 10750604101244180987501]),
   (522281, 3, 19, [2, 5, 11, 1187]),
   (10445621, 2, 24, [2, 5, 522281]),
   (25873, 10, 15, [2, 3, 7, 11]),
   (440579, 2, 19, [2, 43, 47, 109]),
   (615551425219, 2, 40, [2, 3, 25873, 440579]),
   (1991134257151547974442329, 13, 81, [2, 3, 11, 17, 23, 10445621, 615551425219]),
   (32879456426590029867565996411255078599152747853569, 3, 165, [2, 64503624607465085925007, 1991134257151547974442329]),
   (1381, 2, 11, [2, 3, 5, 23]),
   (6829, 2, 13, [2, 3, 569]),
   (65809, 11, 17, [2, 3, 457]),
   (2333, 2, 12, [2, 11, 53]),
   (620579, 2, 20, [2, 7, 19, 2333]),
   (182146142291, 2, 38, [2, 5, 7, 599, 620579]),
   (236425692693719, 7, 48, [2, 11, 59, 182146142291]),
   (18433, 5, 15, [2, 3]),
   (2441, 6, 12, [2, 5, 61]),
   (23563, 2, 15, [2, 3, 7, 11, 17]),
   (94253, 2, 17, [2, 23563]),
   (565519, 3, 20, [2, 3, 94253]),
   (12441419, 2, 24, [2, 11, 565519]),
   (303695037791, 13, 39, [2, 5, 2441, 12441419]),
   (906877722319443487, 3, 60, [2, 3, 18433, 303695037791]),
   (1286455162127259468711540122148919, 3, 110, [2, 3, 236425692693719, 906877722319443487]),
   (649631833287477233867399231223176263475584760108593, 10, 169, [2, 3, 11, 23, 67, 1381, 6829, 65809, 1286455162127259468711540122148919]),
   (209181450318567669305302552453862756839138292754966947, 5, 178, [2, 7, 23, 649631833287477233867399231223176263475584760108593]),
   (2928540304459947370274235734354078595747936098569537259, 2, 181, [2, 7, 209181450318567669305302552453862756839138292754966947])]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem checked : check (10^108) path [] certificates = true := by
  decide +kernel

theorem exits : ∀ B : ℕ, 5 ≤ B → B ≤ 10^108 → Exit B 34 := by
  have run := check_sound (by simp : ∀ q ∈ ([] : List ℕ), Nat.Prime q) certificates checked
  rw [show path.length = 34 by decide +kernel] at run
  exact run

end DerivativePath

theorem OMA.solution : OMA.R_oeis_a327975_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro B lo hi
  obtain ⟨m,le,gt,free,k,_,bound,hit,small⟩ :=
    DerivativePath.exits B (by omega) (hi.trans (by decide))
  exact ⟨m,le,gt,free,k,bound,hit,small⟩
