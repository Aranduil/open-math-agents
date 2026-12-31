import OMAReductions.R_oeis_a337649_R1

-- Reduction oeis-a337649.R1.H1.R1
-- Credit: @Cube-Oakley
-- Source: https://oeis.org/A337649 and https://oeis.org/A336957
-- Greedy description by Blomberg, Shannon and Sloane. Statement by Sudharsan Rajendiran.

/-!
# A necessary shortage of missing triples at the first occurrence of a prime

Before a new prime p appears, any term from the third on has the form r*t,
where r is a prime shared with the previous term and t < p. Indeed r*p
would be an eligible alternative.

Suppose the first multiple of p is 3p. Write A and B for the entries two and
one places earlier. If p/3 < q < p is prime and 3q has not yet been used,
q must divide A. Otherwise q cannot divide B either. The shared prime r
between A and B divides neither 3 nor q, so B = r*t would give 3q ∣ t < p.
Now 3q is a legal alternative to 3p, a contradiction.

Three such distinct primes cannot all divide A. In its own r*t factorization
at least two would have to divide t, and their product exceeds p. This
gives an obstruction involving only terms *before* a first multiple. H2 asks
for three missing triples at every sufficiently late prime introduction.
-/

namespace OMA.R_oeis_a337649_R1_H1_R1
open OMA.S_oeis_a337649

/-- Explicit finite range, including the initial prime 2. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 1223 → p.Prime → FirstIsThreeP p →
    p ∈ (({2, 5, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 71, 79, 97, 101, 103, 107, 109, 113, 139, 167, 173, 179, 181, 191, 197, 199, 211, 233, 367} : Finset ℕ) : Set ℕ)

/-- Count missing triples at prime introductions, without specifying the cofactor. -/
def H2 : Prop :=
  ∀ p i : ℕ, 1223 < p → p.Prime → 3 ≤ i → p ∣ a i →
    (∀ j, 3 ≤ j → j < i → ¬ p ∣ a j) →
    2 < ((Finset.range p).filter fun q =>
      q.Prime ∧ p < 3*q ∧ ∀ j ∈ Finset.Ico 1 i, a j ≠ 3*q).card

lemma length_pre (k : ℕ) : (pre k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pre, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma stable {k i m : ℕ} (hk : k ≤ m) (hi : i < k+2) :
    (pre m).getD i 0 = (pre k).getD i 0 := by
  induction m, hk using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [pre, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [length_pre]; omega),
      ← List.getD_eq_getElem?_getD, ih]

lemma read_pre {k i : ℕ} (pos : 1 ≤ i) (hi : i ≤ k+2) :
    (pre k).getD (i-1) 0 = a i := by
  rw [a, if_neg (by omega)]
  exact (stable (k := k) (m := k+i) (i := i-1) (by omega) (by omega)).symm.trans
    (stable (by omega) (by omega))

lemma mem_pre {m k : ℕ} : m ∈ pre k ↔ ∃ j, 1 ≤ j ∧ j ≤ k+2 ∧ a j = m := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have h : j+1 ≤ k+2 := by rw [length_pre] at hj; omega
    refine ⟨j+1, by omega, h, ?_⟩
    rw [← read_pre (by omega) h, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj]
    rfl
  · rintro ⟨j,hj,hj',rfl⟩
    have ok : j-1 < (pre k).length := by rw [length_pre]; omega
    refine ⟨j-1,ok,?_⟩
    rw [← read_pre hj hj', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ok]
    rfl

lemma first_one : a 1 = 1 := (read_pre (k := 0) (i := 1) (by decide) (by decide)).symm
lemma first_two : a 2 = 2 := (read_pre (k := 0) (i := 2) (by decide) (by decide)).symm

lemma next_eq (k : ℕ) : a (k+3) = OMA.S_oeis_a337649.next (pre k) := by
  rw [← read_pre (k := k+1) (by omega) (by omega), pre, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [length_pre]; omega), length_pre,
    show k + 3 - 1 - (k+2) = 0 by omega]
  rfl

lemma last_pre (k : ℕ) : (pre k).getLastD 0 = a (k+2) := by
  cases k with
  | zero => exact first_two.symm
  | succ k =>
    rw [pre, List.getLastD_concat, show k+1+2 = k+3 by omega, next_eq]

lemma formula {i : ℕ} (hi : 3 ≤ i) :
    a i = sInf {m : ℕ | 0 < m ∧ (∀ j, 1 ≤ j → j < i → a j ≠ m) ∧
        1 < Nat.gcd m (a (i-1)) ∧ m.Coprime (a (i-2)) ∧
        ¬ m.primeFactors ⊆ (a (i-1)).primeFactors} := by
  obtain ⟨k,rfl⟩ : ∃ k, i = k+3 := ⟨i-3, by omega⟩
  rw [next_eq, OMA.S_oeis_a337649.next, last_pre, length_pre,
      show k+2-2 = k+1-1 by omega, read_pre (by omega) (show k+1 ≤ k+2 by omega)]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, mem_pre, show k+3-1 = k+2 by omega,
    show k+3-2 = k+1 by omega, Nat.lt_succ_iff, not_exists, not_and, ne_eq]

/-- Nonzero output suffices for the specification, even without a separate existence
theorem. In a prefix avoiding a prime, every term is automatically nonzero. -/
lemma spec {i : ℕ} (hi : 3 ≤ i) (h0 : a i ≠ 0) :
    IsLeast {m : ℕ | 0 < m ∧ (∀ j, 1 ≤ j → j < i → a j ≠ m) ∧
        1 < Nat.gcd m (a (i-1)) ∧ m.Coprime (a (i-2)) ∧
        ¬ m.primeFactors ⊆ (a (i-1)).primeFactors} (a i) := by
  have h := formula hi
  rw [h] at h0 ⊢
  refine ⟨Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr ?_), fun _ hp => Nat.sInf_le hp⟩
  · intro e
    rw [e, Nat.sInf_empty] at h0
    contradiction

/-- The given r must be one of the primes shared across the step. -/
private lemma shares {r m x : ℕ} (hr : r.Prime) (hm : 0 < m) (h1 : r ∣ m) (h2 : r ∣ x) :
    1 < Nat.gcd m x :=
  lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x hm) (Nat.dvd_gcd h1 h2))

private lemma outside {p m x : ℕ} (hp : p.Prime) (hm : 0 < m)
    (h1 : p ∣ m) (h2 : ¬ p ∣ x) : ¬ m.primeFactors ⊆ x.primeFactors := by
  intro h
  exact h2 (Nat.dvd_of_mem_primeFactors (h (Nat.mem_primeFactors.mpr ⟨hp,h1,hm.ne'⟩)))

/-- Before a prime p is introduced, a term is a shared prime times a number below p. -/
lemma small_quotient {p j : ℕ} (hp : p.Prime) (hj : 3 ≤ j)
    (absent : ∀ k, 1 ≤ k → k ≤ j → ¬ p ∣ a k) :
    ∃ r t : ℕ, r.Prime ∧ r ∣ a (j-1) ∧ a j = r*t ∧ 0 < t ∧ t < p := by
  have nz : a j ≠ 0 := fun h => absent j (by omega) le_rfl (h ▸ dvd_zero _)
  have hs := spec hj nz
  obtain ⟨pos,_,large,cop,_⟩ := hs.1
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt large)
  have r1 := hd.trans (Nat.gcd_dvd_left _ _)
  have r2 := hd.trans (Nat.gcd_dvd_right _ _)
  have new : 0 < r*p := Nat.mul_pos hr.pos hp.pos
  have le : a j ≤ r*p := by
    apply hs.2
    refine ⟨new, ?_, shares hr new (dvd_mul_right _ _) r2,
      (cop.coprime_dvd_left r1).mul_left (hp.coprime_iff_not_dvd.mpr
        (absent _ (by omega) (by omega))),
      outside hp new (dvd_mul_left _ _) (absent _ (by omega) (by omega))⟩
    intro k hk hk' h
    exact absent k hk (by omega) (by rw [h]; exact dvd_mul_left _ _)
  have lt : a j < r*p := lt_of_le_of_ne le (fun e => absent j (by omega) le_rfl
    (by rw [e]; exact dvd_mul_left _ _))
  obtain ⟨t,eqt⟩ := r1
  rw [eqt] at pos lt
  exact ⟨r,t,hr,r2,eqt,Nat.pos_of_mul_pos_left pos,Nat.lt_of_mul_lt_mul_left lt⟩

private lemma three_prev {p i : ℕ} (hp : p.Prime) (hi : 3 ≤ i) (he : a i = 3*p)
    (absent : ∀ j, 1 ≤ j → j < i → ¬ p ∣ a j) :
    4 ≤ i ∧ 3 ∣ a (i-1) ∧ ¬ 3 ∣ a (i-2) := by
  have nz : a i ≠ 0 := he.symm ▸ (Nat.mul_pos (by decide : 0 < 3) hp.pos).ne'
  obtain ⟨_,_,shares',cop,_⟩ := (spec hi nz).1
  rw [he] at shares' cop
  obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd (ne_of_gt shares')
  have dr' := dr.trans (Nat.gcd_dvd_right _ _)
  have r3 : r = 3 := by
    rcases hr.dvd_mul.mp (dr.trans (Nat.gcd_dvd_left _ _)) with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h
    · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp h] at dr'
      exact (absent (i-1) (by omega) (by omega) dr').elim
  subst r
  refine ⟨?_,dr',Nat.prime_three.coprime_iff_not_dvd.mp
    (cop.coprime_dvd_left (dvd_mul_right 3 p))⟩
  by_contra! bad
  rw [show i-1 = 2 by omega, first_two] at dr'
  omega

/-- Any missing triple in the specified interval forces its prime into the lagging term. -/
lemma missing_dvd {p q i : ℕ} (large : 9 < p) (hp : p.Prime)
    (hi : 3 ≤ i) (he : a i = 3*p)
    (absent : ∀ j, 1 ≤ j → j < i → ¬ p ∣ a j)
    (hq : q.Prime) (qlo : p < 3*q) (qhi : q < p)
    (unplayed : ∀ j ∈ Finset.Ico 1 i, a j ≠ 3*q) : q ∣ a (i-2) := by
  obtain ⟨hi',three,noThree⟩ := three_prev hp hi he absent
  by_contra hqLag
  have hqPrev : ¬ q ∣ a (i-1) := by
    intro d
    obtain ⟨r,t,_,hr,et,pt,lt⟩ := small_quotient (j := i-1) hp
      (by omega) (fun k h hk => absent k h (by omega))
    rw [show i-1-1 = i-2 by omega] at hr
    rw [et] at d three
    have dt : 3 ∣ t := (Nat.prime_three.dvd_mul.mp three).resolve_left
      (fun h => noThree (h.trans hr))
    have qt : q ∣ t := (hq.dvd_mul.mp d).resolve_left (fun h => hqLag (h.trans hr))
    have cop : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq).mpr (by omega)
    have := Nat.le_of_dvd pt (cop.mul_dvd_of_dvd_of_dvd dt qt)
    omega
  have mpos : 0 < 3*q := by omega
  have nz : a i ≠ 0 := by omega
  have le : a i ≤ 3*q := by
    apply (spec hi nz).2
    exact ⟨mpos, fun j hj hj' => unplayed j (Finset.mem_Ico.mpr ⟨hj,hj'⟩),
      shares Nat.prime_three mpos (dvd_mul_right _ _) three,
      (Nat.prime_three.coprime_iff_not_dvd.mpr noThree).mul_left
        (hq.coprime_iff_not_dvd.mpr hqLag),
      outside hq mpos (dvd_mul_left _ _) hqPrev⟩
  omega

/-- A large prime first introduced as 3p leaves at most two missing triples. -/
theorem shortage {p i : ℕ} (large : 9 < p) (hp : p.Prime)
    (hi : 3 ≤ i) (he : a i = 3*p) (first : ∀ j, 3 ≤ j → j < i → ¬ p ∣ a j) :
    ((Finset.range p).filter fun q =>
      q.Prime ∧ p < 3*q ∧ ∀ j ∈ Finset.Ico 1 i, a j ≠ 3*q).card ≤ 2 := by
  let W := (Finset.range p).filter fun q =>
    q.Prime ∧ p < 3*q ∧ ∀ j ∈ Finset.Ico 1 i, a j ≠ 3*q
  have absent : ∀ j, 1 ≤ j → j < i → ¬ p ∣ a j := by
    intro j hj hlt
    by_cases h : 3 ≤ j
    · exact first _ h hlt
    have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl|rfl
    · rw [first_one]; exact hp.not_dvd_one
    · rw [first_two]; exact fun d => (not_le_of_gt (by omega : 2 < p)) (Nat.le_of_dvd (by decide) d)
  have bound {q : ℕ} (hq : q ∈ W) : q.Prime ∧ p < 3*q ∧ q ∣ a (i-2) := by
    obtain ⟨lt,h,lo,u⟩ := Finset.mem_filter.mp hq
    exact ⟨h,lo,missing_dvd large hp hi he absent h lo (Finset.mem_range.mp lt) u⟩
  change W.card ≤ 2
  by_contra! size
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := Finset.two_lt_card_iff.mp size
  have hi' : 5 ≤ i := by
    have ge := (three_prev hp hi he absent).1
    by_contra! bad
    obtain ⟨_,lx,dx⟩ := bound hx
    rw [show i-2 = 2 by omega, first_two] at dx
    have := Nat.le_of_dvd (by decide : 0 < 2) dx
    omega
  obtain ⟨r,t,hr,_,et,pt,lt⟩ := small_quotient (j := i-2) hp
    (by omega) (fun k h hk => absent k h (by omega))
  have divides {q : ℕ} (hq : q ∈ W) (ne : q ≠ r) : q ∣ t := by
    obtain ⟨hq',_,d⟩ := bound hq
    rw [et] at d
    exact (hq'.dvd_mul.mp d).resolve_left (fun u =>
      ne ((Nat.prime_dvd_prime_iff_eq hq' hr).mp u))
  have clash {u v : ℕ} (hu : u ∈ W) (hv : v ∈ W) (hne : u ≠ v)
      (du : u ≠ r) (dv : v ≠ r) : False := by
    obtain ⟨pu,lu,_⟩ := bound hu
    obtain ⟨pv,lv,_⟩ := bound hv
    have cop := (Nat.coprime_primes pu pv).mpr hne
    have l := Nat.le_of_dvd pt (cop.mul_dvd_of_dvd_of_dvd (divides hu du) (divides hv dv))
    have : 3*v ≤ u*v := Nat.mul_le_mul_right _ (by omega)
    omega
  by_cases dx : x = r
  · exact clash hy hz yz (by omega) (by omega)
  by_cases dy : y = r
  · exact clash hx hz xz dx (by omega)
  exact clash hx hy xy dx dy

theorem main : H1 → H2 → OMA.R_oeis_a337649_R1.H1 := by
  intro finite gap p h
  obtain ⟨hp,hit⟩ := h
  by_cases small : p ≤ 1223
  · exact finite p small hp hit
  obtain ⟨i,hi,he,first⟩ := hit
  have hd : p ∣ a i := by rw [he]; exact dvd_mul_left _ _
  exact (not_lt_of_ge (shortage (by omega) hp hi he first)
    (gap p i (by omega) hp hi hd first)).elim

end OMA.R_oeis_a337649_R1_H1_R1
