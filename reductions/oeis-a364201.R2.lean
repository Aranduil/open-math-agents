import OMAStatements.S_oeis_a364201

/-!
# Binary factors and the relative size of greedy jumps in A364201

The new step H1 asks that the jumps become negligible relative to the partial
sum. We prove that this is equivalent to the concatenation containing the
binary representation of every positive integer. The forward direction
uses the first crossing of a scaled binary interval. For the converse,
each skipped old value consumes a different previously used label.
Many old binary prefixes then rule out a large jump.

H2 is a finite comparison of two holes in a single prefix. If m has not
yet appeared as a term, some x at most 16m² is still missing as a binary
factor. The two claims together imply coverage.

The availability proof and initial list lemmas are adapted from the
merged R1 and its H1 proof as indicated below.
-/

namespace OMA.R_oeis_a364201_R2
open OMA.S_oeis_a364201 Finset

def H1 : Prop := ∀ D : ℕ, ∃ N : ℕ, ∀ n ≥ N, D * a (n+1) ≤ (terms n).sum

def H2 : Prop := ∀ m n : ℕ, 0 < m → m ∉ terms n →
  ∃ x : ℕ, 0 < x ∧ x ≤ 16*m^2 ∧ ¬ List.IsInfix (bin x) ((terms n).flatMap bin)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f47d9cb68cd48e51a110c0080777a3c559eb208e/proofs/oeis-a364201.R1.H1.lean (via LTS Wiki)
section Availability

-- Step oeis-a364201.R1.H1: hypothesis H1 of reduction oeis-a364201.R1
-- Credit: @sonyafarmer54-art
-- H1 := every list of positive integers admits a new positive integer m, not in the list, such that
-- the binary expansion of (sum of the list) + m is a contiguous block of the concatenated binary
-- expansions of the list followed by m.

-- Proof. For the empty list take m = 1. Otherwise let t be the last term, S the sum, j the number
-- of binary digits of t, and pick K with S + 2 ^ j ≤ 2 ^ K. Divide 2 ^ (K + 1) * t - S by 2 ^ j - 1:
-- quotient q, remainder r. Then 2 ^ K ≤ q < 2 ^ (K + 1), so q has exactly K + 1 binary digits, and
-- with m = 2 ^ j * q + r one gets S + m = 2 ^ (K + 1) * t + q. Hence the binary expansion of S + m
-- is that of t followed by that of q, while the binary expansion of m starts with that of q. The
-- block made of the last term and the first K + 1 digits of m is the expansion of the new sum.
-- Finally m > S, so m is positive and exceeds every term of the list.

open OMA.S_oeis_a364201 Nat List

/-- A number between `2 ^ K` and `2 ^ (K + 1)` has exactly `K + 1` binary digits. -/
theorem digits_length_of_bounds {K q : ℕ} (h1 : 2 ^ K ≤ q) (h2 : q < 2 ^ (K + 1)) :
    (digits 2 q).length = K + 1 := by
  have hq0 : q ≠ 0 := by
    have : 0 < 2 ^ K := pos_of_ne_zero (pow_ne_zero K (by norm_num))
    omega
  have hlt := lt_base_pow_length_digits (b := 2) (m := q) (by norm_num)
  have hle := base_pow_length_digits_le 2 q (by norm_num) hq0
  have a1 : K < (digits 2 q).length := by
    by_contra hcon
    rw [not_lt] at hcon
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hcon
    omega
  have a2 : (digits 2 q).length < K + 2 := by
    by_contra hcon
    rw [not_lt] at hcon
    have h3 := Nat.pow_le_pow_right (by norm_num : 0 < 2) hcon
    have e : 2 ^ (K + 2) = 2 * 2 ^ (K + 1) := by rw [pow_succ]; ring
    omega
  omega

/-- The arithmetic behind the construction. Here `S` is the sum of the list, `t` its last term,
`P = 2 ^ j` where `j` is the number of binary digits of `t`, and `M` is a large power of two.
Dividing `2 * M * t - S` by `P - 1` gives a quotient `q` with exactly as many digits as `M` and a
remainder `r < P`, and the new term `m = r + P * q` satisfies `S + m = q + 2 * M * t`. -/
theorem construct (S t P M : ℕ) (ht : 0 < t) (hS : t ≤ S) (htP : t < P) (hP : P ≤ 2 * t)
    (hM : S + P ≤ M) :
    ∃ q r : ℕ, r < P ∧ M ≤ q ∧ q < 2 * M ∧ S + (r + P * q) = q + 2 * M * t := by
  obtain ⟨D, rfl⟩ : ∃ D, P = D + 1 := ⟨P - 1, by omega⟩
  have hD : 0 < D := by omega
  have hX : S ≤ t * (2 * M) := by
    have : 1 * (2 * M) ≤ t * (2 * M) := mul_le_mul_right _ ht
    omega
  obtain ⟨X, hXdef⟩ : ∃ X, X + S = t * (2 * M) := ⟨t * (2 * M) - S, by omega⟩
  have h1 : D * (X / D) + X % D = X := div_add_mod X D
  have h2 : X % D < D := mod_lt _ hD
  obtain ⟨q, hq⟩ : ∃ q, q = X / D := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = X % D := ⟨_, rfl⟩
  rw [← hq, ← hr] at h1
  rw [← hr] at h2
  have e2 : t * (2 * M) ≤ D * (2 * M) := mul_le_mul_right _ (by omega)
  have e3 : (D + 1) * M ≤ t * (2 * M) := by
    have h3 : (D + 1) * M ≤ (2 * t) * M := mul_le_mul_right _ hP
    have e : t * (2 * M) = (2 * t) * M := by ring
    omega
  have e4 : (D + 1) * M = D * M + M := by ring
  have hupper : q < 2 * M := by
    have h3 : D * q < D * (2 * M) := by omega
    exact Nat.lt_of_mul_lt_mul_left h3
  have hlower : M ≤ q := by
    by_contra hcon
    rw [not_le] at hcon
    have h5 : D * (q + 1) ≤ D * M := mul_le_mul_left _ hcon
    have e5 : D * (q + 1) = D * q + D := by ring
    omega
  refine ⟨q, r, by omega, hlower, hupper, ?_⟩
  have e6 : (D + 1) * q = D * q + q := by ring
  have e7 : 2 * M * t = t * (2 * M) := by ring
  omega

theorem available : ∀ L : List ℕ, (∀ t ∈ L, 0 < t) → ∃ m : ℕ,
    0 < m ∧ m ∉ L ∧ List.IsInfix (bin (L.sum + m)) ((L ++ [m]).flatMap bin) := by
  intro L hL
  by_cases hnil : L = []
  · subst hnil
    exact ⟨1, by norm_num, by simp, [], [], by simp⟩
  · obtain ⟨L', t, rfl⟩ : ∃ L' t, L = L' ++ [t] :=
      ⟨L.dropLast, L.getLast hnil, (dropLast_append_getLast hnil).symm⟩
    have ht : 0 < t := hL t (by simp)
    obtain ⟨S, hSdef⟩ : ∃ S, S = (L' ++ [t]).sum := ⟨_, rfl⟩
    have hmax : ∀ x ∈ L' ++ [t], x ≤ S := by
      intro x hx
      rw [hSdef]
      exact single_le_sum (fun _ _ => zero_le _) x hx
    have hS : t ≤ S := hmax t (by simp)
    obtain ⟨j, hj⟩ : ∃ j, j = (digits 2 t).length := ⟨_, rfl⟩
    have htP : t < 2 ^ j := by
      rw [hj]
      exact lt_base_pow_length_digits (by norm_num)
    have hP : 2 ^ j ≤ 2 * t := by
      rw [hj]
      exact base_pow_length_digits_le 2 t (by norm_num) (by omega)
    obtain ⟨K, hK⟩ : ∃ K, S + 2 ^ j ≤ 2 ^ K := ⟨S + 2 ^ j, Nat.lt_two_pow_self.le⟩
    obtain ⟨q, r, hr, hq1, hq2, hsum⟩ := construct S t (2 ^ j) (2 ^ K) ht hS htP hP hK
    have hq2' : q < 2 ^ (K + 1) := by
      rw [pow_succ]
      omega
    have hlen : (digits 2 q).length = K + 1 := digits_length_of_bounds hq1 hq2'
    have hqpos : 0 < q := by
      have : 0 < 2 ^ K := pos_of_ne_zero (pow_ne_zero K (by norm_num))
      omega
    obtain ⟨m, hm⟩ : ∃ m, m = r + 2 ^ j * q := ⟨_, rfl⟩
    have hmS : S < m := by
      have h3 : 1 * q ≤ 2 ^ j * q := mul_le_mul_right q (by omega)
      omega
    -- the binary digits of the new sum: those of `q` below those of `t`
    have hd1 : digits 2 (S + m) = digits 2 q ++ digits 2 t := by
      have e : q + 2 ^ (K + 1) * t = S + m := by
        rw [hm, hsum]
        ring
      rw [digits_append_digits (by norm_num : 0 < 2), hlen, e]
    -- the binary digits of the new term: `j` low digits coming from `r`, then those of `q`
    have hrlen : (digits 2 r).length ≤ j := by
      by_contra hcon
      rw [not_le] at hcon
      have hr0 : r ≠ 0 := by
        rintro rfl
        simp at hcon
      have h3 := base_pow_length_digits_le 2 r (by norm_num) hr0
      have h4 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hcon)
      rw [pow_succ] at h4
      omega
    have hd2 : digits 2 m =
        digits 2 r ++ replicate (j - (digits 2 r).length) 0 ++ digits 2 q := by
      rw [digits_append_zeroes_append_digits (by norm_num : 1 < 2) hqpos,
        Nat.add_sub_cancel' hrlen, hm]
    refine ⟨m, by omega, ?_, ?_⟩
    · intro hmem
      have := hmax m hmem
      omega
    · rw [← hSdef]
      refine ⟨L'.flatMap bin,
        (digits 2 r ++ replicate (j - (digits 2 r).length) 0).reverse, ?_⟩
      simp only [bin, hd1, hd2, reverse_append, flatMap_append, flatMap_cons,
        flatMap_nil, append_nil, append_assoc]
end Availability

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f47d9cb68cd48e51a110c0080777a3c559eb208e/reductions/oeis-a364201.R1.lean (via LTS Wiki)
theorem greedy_candidate {L : List ℕ} (hL : ∀ t ∈ L, 0 < t) :
    0 < next L ∧ next L ∉ L ∧
    List.IsInfix (bin (L.sum + next L)) ((L ++ [next L]).flatMap bin) :=
  Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ L ∧
    List.IsInfix (bin (L.sum + m)) ((L ++ [m]).flatMap bin)}) (available L hL)

theorem positive_terms (k : ℕ) : ∀ t ∈ terms k, 0 < t := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    intro t ht
    simp only [terms, List.mem_append, List.mem_singleton] at ht
    rcases ht with h|rfl
    · exact ih _ h
    · exact (greedy_candidate ih).1

theorem length_terms (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms,ih]

theorem terms_prefix {i j : ℕ} (h : i ≤ j) : List.IsPrefix (terms i) (terms j) := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ j hj ih => exact ih.trans ⟨[next (terms j)],rfl⟩

theorem a_succ (k : ℕ) : a (k + 1) = next (terms k) := by
  rw [a, terms, Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (by simp [length_terms])]
  simp [length_terms]

theorem a_mem_terms {i n : ℕ} (hi : 0 < i) (hin : i ≤ n) : a i ∈ terms n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact (terms_prefix hin).subset (by simp [a_succ,terms])

theorem occurs_of_mem_terms {m k : ℕ} (hm : m ∈ terms k) : ∃ i : ℕ, 0 < i ∧ a i = m := by
  induction k with
  | zero => simp [terms] at hm
  | succ k ih =>
    simp only [terms,List.mem_append,List.mem_singleton] at hm
    rcases hm with hm|rfl
    · exact ih hm
    · exact ⟨k + 1,by omega,a_succ k⟩

theorem injective_positive : Set.InjOn a {k : ℕ | 1 ≤ k} := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  have k_lt {i j : ℕ} (hi : 0 < i) (hlt : i < j) : a i ≠ a j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    intro h
    have hm := a_mem_terms hi (show i ≤ k by omega)
    rw [h,a_succ] at hm
    exact (greedy_candidate (positive_terms k)).2.1 hm
  exact le_antisymm (le_of_not_gt (fun h => k_lt (by omega) h he.symm))
    (le_of_not_gt (fun h => k_lt (by omega) h he))


theorem advance (n : ℕ) : (terms (n+1)).sum = (terms n).sum + a (n+1) := by
  simp [terms,a_succ]

theorem term_hit (n : ℕ) : List.IsInfix (bin (a (n+1))) ((terms (n+1)).flatMap bin) := by
  refine ⟨(terms n).flatMap bin, [], ?_⟩
  simp [terms,a_succ]

theorem sum_hit (n : ℕ) : List.IsInfix (bin (terms (n+1)).sum) ((terms (n+1)).flatMap bin) := by
  rw [advance,a_succ]
  exact (greedy_candidate (positive_terms n)).2.2

theorem lower (n : ℕ) : n ≤ (terms n).sum := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [advance,a_succ]
    have := (greedy_candidate (positive_terms n)).1
    omega

theorem old_later {n k x : ℕ} (hn : n ≤ k) (hx : List.IsInfix (bin x) ((terms n).flatMap bin)) : List.IsInfix (bin x) ((terms k).flatMap bin) := by
  obtain ⟨l,r,h⟩ := hx
  obtain ⟨u,hu⟩ := terms_prefix hn
  refine ⟨l,r ++ u.flatMap bin,?_⟩
  rw [← hu,List.flatMap_append,← h]
  simp [List.append_assoc]

theorem skipped {n x : ℕ} (hx : List.IsInfix (bin x) ((terms n).flatMap bin)) (lo : (terms n).sum < x) (hi : x < (terms (n+1)).sum) :
    x - (terms n).sum ∈ terms n := by
  by_contra hf
  have hc : x - (terms n).sum ∈ {m : ℕ | 0 < m ∧ m ∉ terms n ∧
      List.IsInfix (bin ((terms n).sum + m)) ((terms n ++ [m]).flatMap bin)} := by
    refine ⟨by omega,hf,?_⟩
    change List.IsInfix (bin ((terms n).sum + (x - (terms n).sum))) _
    rw [Nat.add_sub_of_le lo.le]
    obtain ⟨l,r,h⟩ := hx
    refine ⟨l,r ++ bin (x-(terms n).sum),?_⟩
    rw [List.flatMap_append,← h]
    simp [List.append_assoc]
  have h : next (terms n) ≤ x - (terms n).sum := Nat.sInf_le hc
  rw [advance,a_succ] at hi
  omega

theorem list_ge (l : List ℕ) : ∑ x ∈ l.toFinset, x ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.toFinset_cons,List.sum_cons]
    by_cases h : x ∈ l.toFinset
    · rw [insert_eq_of_mem h]; omega
    rw [sum_insert h]; omega

/-- Each skipped old value consumes a different previously used increment. -/
theorem skipped_sum (n : ℕ) (P : Finset ℕ)
    (hp : ∀ x ∈ P, List.IsInfix (bin x) ((terms n).flatMap bin) ∧ (terms n).sum < x ∧ x < (terms (n+1)).sum) :
    (∑ x ∈ P, (x-(terms n).sum)) ≤ (terms n).sum := by
  let f := fun x => x-(terms n).sum
  have inj : Set.InjOn f P := by
    intro x hx y hy eq
    have := (hp x hx).2.1
    have := (hp y hy).2.1
    dsimp [f] at eq
    omega
  have sub : P.image f ⊆ (terms n).toFinset := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact List.mem_toFinset.mpr (skipped (hp x hx).1 (hp x hx).2.1 (hp x hx).2.2)
  calc
    _ = ∑ x ∈ P.image f, x := (sum_image inj).symm
    _ ≤ ∑ x ∈ (terms n).toFinset, x := sum_le_sum_of_subset sub
    _ ≤ _ := list_ge _

/-- A sufficiently numerous cluster of distinct old values forces a visit. -/
theorem force_visit (n L g U : ℕ) (P : Finset ℕ)
    (start : (terms n).sum ≤ L) (hg : 0 < g) (mass : L < P.card * g)
    (hp : ∀ x ∈ P, List.IsInfix (bin x) ((terms n).flatMap bin) ∧ L+g ≤ x ∧ x ≤ U) :
    ∃ j ≥ n, L < (terms j).sum ∧ (terms j).sum ≤ U := by
  have ex : ∃ t, L < (terms (n+t)).sum := ⟨L+1, by have := lower (n+(L+1)); omega⟩
  have hit := Nat.find_spec ex
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find ex ≠ 0 by intro h; rw [h,Nat.add_zero] at hit; omega)
  rw [hk, Nat.add_succ] at hit
  have prev := Nat.find_min ex (show k < Nat.find ex by omega)
  refine ⟨n+k+1, by omega, hit, ?_⟩
  by_contra! h
  have bound := skipped_sum (n+k) P (by
    intro x hx
    obtain ⟨old,a,b⟩ := hp x hx
    exact ⟨old_later (by omega) old,by omega,by omega⟩)
  have le : P.card * g ≤ ∑ x ∈ P, (x-(terms (n+k)).sum) := by
    calc
      _ = ∑ _ ∈ P, g := by simp
      _ ≤ _ := sum_le_sum fun x hx => by have := (hp x hx).2.1; omega
  omega


theorem high_bits {x k y : ℕ} (hx : 0 < x) (lo : x*2^k ≤ y) (hi : y < (x+1)*2^k) :
    List.IsPrefix (bin x) (bin y) := by
  let r := y - x*2^k
  have hr : r < 2^k := by dsimp [r]; rw [Nat.add_mul] at hi; omega
  have hlen : (Nat.digits 2 r).length ≤ k := by
    by_contra! h
    have hr0 : r ≠ 0 := by intro e; simp [e] at h
    have h3 := Nat.base_pow_length_digits_le 2 r (by decide) hr0
    have h4 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt h)
    rw [pow_succ] at h4
    omega
  have hsum : r + 2^k*x = y := by dsimp [r]; rw [mul_comm (2^k) x]; omega
  have he : Nat.digits 2 y =
      Nat.digits 2 r ++ List.replicate (k - (Nat.digits 2 r).length) 0 ++ Nat.digits 2 x := by
    rw [Nat.digits_append_zeroes_append_digits (by decide : 1 < 2) hx,
      Nat.add_sub_cancel' hlen, hsum]
  refine ⟨(Nat.digits 2 r ++ List.replicate (k - (Nat.digits 2 r).length) 0).reverse,?_⟩
  simp only [bin,he,List.reverse_append]

theorem rich_of_slow (slow : H1) (x : ℕ) (hx : 0 < x) :
    ∃ n, List.IsInfix (bin x) ((terms n).flatMap bin) := by
  obtain ⟨N,hN⟩ := slow x
  let k := (terms N).sum
  let L := x*2^k
  have h0 : (terms N).sum < L := by
    have h : 2^k ≤ x*2^k := by simpa using Nat.mul_le_mul_right (2^k) hx
    exact lt_of_lt_of_le Nat.lt_two_pow_self h
  have ex : ∃ t, L ≤ (terms (N+t)).sum := ⟨L, by have := lower (N+L); omega⟩
  have hit := Nat.find_spec ex
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find ex ≠ 0 by intro h; rw [h,Nat.add_zero] at hit; omega)
  rw [hi,Nat.add_succ] at hit
  have prev := Nat.find_min ex (show i < Nat.find ex by omega)
  have step : a (N+i+1) < 2^k :=
    Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (hN (N+i) (by omega)) (lt_of_not_ge prev))
  have up : (terms (N+i+1)).sum < (x+1)*2^k := by
    rw [advance,Nat.add_mul,one_mul]
    dsimp [L] at prev
    omega
  obtain ⟨w,hw⟩ := high_bits hx hit up
  obtain ⟨l,r,h⟩ := sum_hit (N+i)
  refine ⟨N+i+1,l,w++r,?_⟩
  rw [← h, ← hw]
  simp [List.append_assoc]

theorem simultaneous (rich : ∀ x : ℕ, 0 < x →
    ∃ n, List.IsInfix (bin x) ((terms n).flatMap bin)) (B : ℕ) :
    ∃ N, ∀ x : ℕ, 0 < x → x ≤ B → List.IsInfix (bin x) ((terms N).flatMap bin) := by
  induction B with
  | zero => exact ⟨0,by intros; omega⟩
  | succ B ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := rich (B+1) (by omega)
    refine ⟨max N M,fun x hx h => ?_⟩
    by_cases e : x = B+1
    · subst x; exact old_later (le_max_right _ _) hM
    exact old_later (le_max_left _ _) (hN x hx (by omega))

theorem sum_lt_length (l : List ℕ) : l.sum < 2 ^ (l.flatMap bin).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons,List.flatMap_cons,List.length_append,pow_add]
    have hx : x < 2 ^ (bin x).length := by
      simpa only [bin,List.length_reverse] using
        Nat.lt_base_pow_length_digits (b:=2) (m:=x) (by decide)
    exact lt_of_lt_of_le (by nlinarith [Nat.zero_le (x*l.sum)] : x+l.sum < (x+1)*(l.sum+1))
      (Nat.mul_le_mul hx ih)

theorem extend_word {x k : ℕ} (hx : 0 < x) (u : List ℕ) (hu : k ≤ u.length)
    (hb : ∀ b ∈ u, b < 2) :
    ∃ y : ℕ, x*2^k ≤ y ∧ y < (x+1)*2^k ∧ List.IsPrefix (bin y) (bin x ++ u) := by
  induction k generalizing x u with
  | zero => exact ⟨x,by simp,by simp,u,rfl⟩
  | succ k ih =>
    cases u with
    | nil => simp at hu
    | cons d u =>
      have hd : d < 2 := hb d (by simp)
      have hdig : bin (d+2*x) = bin x ++ [d] := by
        simp only [bin,Nat.digits_add 2 (by decide) d x hd (Or.inr hx.ne'),List.reverse_cons]
      obtain ⟨y,h₁,h₂,hp⟩ := ih (x:=d+2*x) (by omega) u (by simpa using hu)
        (fun b h => hb b (by simp [h]))
      rw [hdig,List.append_assoc,List.singleton_append] at hp
      refine ⟨y,?_,?_,hp⟩
      · rw [pow_succ]
        exact le_trans (by nlinarith [Nat.zero_le (d*2^k)]) h₁
      · rw [pow_succ]
        have := Nat.mul_le_mul_right (2^k) (show d+2*x+1 ≤ 2*(x+1) by omega)
        exact lt_of_lt_of_le h₂ (by nlinarith)

theorem old_extension {N n k x : ℕ} (hx : 0 < x)
    (old : List.IsInfix (bin x) ((terms N).flatMap bin))
    (hn : N ≤ n) (hs : 2*(terms N).sum ≤ (terms n).sum)
    (hk : 2*2^k ≤ (terms n).sum) :
    ∃ y : ℕ, x*2^k ≤ y ∧ y < (x+1)*2^k ∧ List.IsInfix (bin y) ((terms n).flatMap bin) := by
  obtain ⟨v,hv⟩ := terms_prefix hn
  obtain ⟨l,r,he⟩ := old
  rw [← hv,List.sum_append] at hs hk
  have large : 2^k < 2^(v.flatMap bin).length :=
    lt_of_le_of_lt (by omega) (sum_lt_length v)
  have size : k ≤ (r ++ v.flatMap bin).length := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp large
    rw [List.length_append]; omega
  have bits : ∀ b ∈ r ++ v.flatMap bin, b < 2 := by
    intro b hb
    have h : b ∈ (terms n).flatMap bin := by
      rw [← hv,List.flatMap_append,← he,List.append_assoc]
      exact List.mem_append.mpr (Or.inr hb)
    obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp h
    exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hz)
  obtain ⟨y,lo,hi,w,hw⟩ := extend_word hx _ size bits
  refine ⟨y,lo,hi,l,w,?_⟩
  rw [← hv,List.flatMap_append,← he]
  simpa only [List.append_assoc] using congrArg (l ++ ·) hw

/-- All short words seen by stage N force a small relative jump once the sum has doubled. -/
theorem local_bound {D N n : ℕ} (hd : 0 < D)
    (full : ∀ x : ℕ, 0 < x → x ≤ 24*D^2+10*D →
      List.IsInfix (bin x) ((terms N).flatMap bin))
    (hn : N ≤ n) (hs : 2*(terms N).sum ≤ (terms n).sum)
    (hl : 12*D^2 ≤ (terms n).sum) : D * a (n+1) ≤ (terms n).sum := by
  let s := (terms n).sum
  let A := 5*D
  let B := 12*D^2
  have hb : 2 ≤ B := by dsimp [B]; nlinarith
  have hdiv : 0 < s/B := (Nat.le_div_iff_mul_le (by omega : 0 < B)).mpr (by simpa [B,s] using hl)
  let k := Nat.log 2 (s/B)
  let q := 2^k
  have hq : 0 < q := by dsimp [q]; positivity
  have lq : B*q ≤ s := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < B)).mp (Nat.pow_log_le_self 2 hdiv.ne')
  have uq : s < 2*B*q := by
    have hz : s/B < q*2 := by
      simpa only [q,k,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s/B)
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < B)).mp hz
    nlinarith
  let t := s/q
  have low : t*q ≤ s := Nat.div_mul_le_self s q
  have high : s < (t+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
  have th : t < 2*B := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt low uq)
  have hq2 : 2*2^k ≤ (terms n).sum := (Nat.mul_le_mul_right q hb).trans lq
  have many (i : ℕ) (hi : i ∈ range A) :
      ∃ y : ℕ, (t+A+1+i)*q ≤ y ∧ y < (t+A+1+i+1)*q ∧
        List.IsInfix (bin y) ((terms n).flatMap bin) := by
    have pos : 0 < t+A+1+i := Nat.add_pos_left (Nat.succ_pos _) _
    have bound : t+A+1+i ≤ 24*D^2+10*D := by
      have hi' := mem_range.mp hi
      have le : t+A+1+i ≤ 2*B+2*A := by omega
      exact le.trans (by dsimp [B,A]; nlinarith)
    exact old_extension pos (full _ pos bound) hn hs hq2
  choose! f hf using many
  have inj : Set.InjOn f (range A) := by
    have lt (i j : ℕ) (hi : i ∈ range A) (hj : j ∈ range A) (h : i < j) : f i < f j :=
      lt_of_lt_of_le (hf i hi).2.1
        ((Nat.mul_le_mul_right q (by omega : t+A+1+i+1 ≤ t+A+1+j)).trans (hf j hj).1)
    intro i hi j hj h
    rcases lt_trichotomy i j with u|u|u
    · exact (ne_of_lt (lt i j hi hj u) h).elim
    · exact u
    · exact (ne_of_lt (lt j i hj hi u) h.symm).elim
  by_contra! jump
  have width : (2*A+1)*q < a (n+1) := by
    have le : D*(2*A+1) ≤ B := by dsimp [A,B]; nlinarith
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    rw [← mul_assoc]
    exact lt_of_le_of_lt ((Nat.mul_le_mul_right q le).trans lq) jump
  have gap (i : ℕ) (hi : i ∈ range A) : s + A*q < f i := by
    have := (hf i hi).1
    nlinarith [Nat.zero_le (i*q)]
  let P := (range A).image f
  have up : ∑ y ∈ P, (y-s) ≤ s := by
    apply skipped_sum n P
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    refine ⟨(hf i hi).2.2, lt_of_le_of_lt (Nat.le_add_right _ _) (gap i hi),?_⟩
    rw [advance]
    have hi' := mem_range.mp hi
    have bd := Nat.mul_le_mul_right q (show t+A+1+i+1 ≤ t+(2*A+1) by omega)
    exact lt_of_lt_of_le (hf i hi).2.1 (bd.trans (by rw [add_mul]; exact Nat.add_le_add low width.le))
  have dn : A*(A*q) ≤ ∑ y ∈ P, (y-s) := by
    calc
      _ = ∑ _ ∈ P, (A*q) := by simp [P,card_image_of_injOn inj]
      _ ≤ _ := by
        apply sum_le_sum
        intro y hy
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
        have := gap i hi
        omega
  have cap : 2*B ≤ A*A := by dsimp [A,B]; nlinarith
  have impossible : 2*B*q ≤ s := (Nat.mul_le_mul_right q cap).trans (by rw [mul_assoc]; exact dn.trans up)
  exact (not_lt_of_ge impossible) uq

theorem slow_iff_rich : H1 ↔ ∀ x : ℕ, 0 < x →
    ∃ n, List.IsInfix (bin x) ((terms n).flatMap bin) := by
  refine ⟨rich_of_slow,?_⟩
  intro rich D
  obtain ⟨N,hN⟩ := simultaneous rich (24*D^2+10*D)
  refine ⟨N+2*(terms N).sum+12*D^2,fun n hn => ?_⟩
  by_cases hd : D = 0
  · simp [hd]
  have := lower n
  exact local_bound (by omega) hN (by omega) (by omega) (by omega)

theorem slow_of_coverage
    (cov : ∀ x : ℕ, 0 < x → ∃ j : ℕ, 0 < j ∧ a j = x) : H1 := by
  apply slow_iff_rich.mpr
  intro x hx
  obtain ⟨j,hj,rfl⟩ := cov x hx
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact ⟨_,term_hit i⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364201.main := by
  intro small holes
  refine ⟨?_, injective_positive, ?_⟩
  · intro i hi
    exact positive_terms i _ (a_mem_terms hi (le_refl i))
  · intro m hm
    obtain ⟨N,hN⟩ := simultaneous (slow_iff_rich.mp small) (16*m^2)
    have mem : m ∈ terms N := by
      by_contra h
      obtain ⟨x,hx,hb,miss⟩ := holes m N hm h
      exact miss (hN x hx hb)
    obtain ⟨i,hi,e⟩ := occurs_of_mem_terms mem
    exact ⟨i,hi,e⟩

end OMA.R_oeis_a364201_R2
