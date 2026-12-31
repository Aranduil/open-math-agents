import OMAStatements.S_davenport_constant_rank_three_cyclic_groups

-- Reduction davenport-constant-rank-three-cyclic-groups.R1 of Normalized Davenport constant for the rank-three groups $C_n^3$
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Structural reduction of the rank-three Davenport constant conjecture ($C_{53} = 3$)

This reduction proves the following unconditional results directly in Lean 4:

1. **Finite upper existence & universal lower bound**: for every finite abelian group `G`,
   `D(G) ≤ |G|` (via pigeonhole on prefix sums), so the infimum defining `davenportConstant G` is
   attained; and for every `n ≥ 2`, `3 * n - 2 ≤ D(C_n^3)` (via `(n - 1)` copies of each standard
   basis vector in `(ZMod n)^3`).
2. **Exact `sSup` reduction**: `C53 = 3` follows from the pointwise upper bound
   `∀ n ≥ 2, D(C_n^3) ≤ 3 * n - 2`.
3. **Olson's Theorem (1969) for all prime powers `n = p^a`**: proved completely via the group
   algebra `AddMonoidAlgebra (ZMod p) (ZMod (p^a) × ZMod (p^a) × ZMod (p^a))`, showing that the
   augmentation ideal `I = (e_1 - 1, e_2 - 1, e_3 - 1)` satisfies `I ^ (3 * p^a - 2) = 0` by
   Frobenius in characteristic `p`, forcing a nonempty zero-sum subsequence for every sequence of
   length `3 * p^a - 2`.
4. **Exact prime-factorization dispatch**: splits the remaining composite exponents `n ≥ 2`
   (`ω(n) ≥ 2`) along the exact mathematical frontier of the literature:
   - `H1`: Pop-Rad-Turcas (2026, arXiv:2611.20197, settled): `n = m * p^a` with `m ∈ {2, 3, 4}`,
     `p` prime, `p ∤ m`, `a ≥ 1` (covers every remaining `n < 30`).
   - `H2`: Remaining two-prime-power exponents `n = p^a * q^b` with `p ≠ q` primes and
     `5 ≤ p^a`, `5 ≤ q^b` (smallest `n = 35, 45, 55, ...`).
   - `H3`: Exponents with at least three distinct prime factors `3 ≤ n.primeFactors.card`
     (smallest `n = 30, 42, ...`, where single-characteristic polynomial transfer faces composite
     quotients).
-/

namespace OMA.R_davenport_constant_rank_three_cyclic_groups_R1

open OMA.S_davenport_constant_rank_three_cyclic_groups

/-- `H1`: Settled Pop-Rad-Turcas family `n = m * p^a` with `m ∈ {2, 3, 4}`, `p` prime not
dividing `m`, and `a ≥ 1`. -/
def H1 : Prop :=
  ∀ m p a : ℕ, (m = 2 ∨ m = 3 ∨ m = 4) → p.Prime → ¬ p ∣ m → 1 ≤ a →
    davenportConstant (ZMod (m * p ^ a) × ZMod (m * p ^ a) × ZMod (m * p ^ a)) ≤
      3 * (m * p ^ a) - 2

/-- `H2`: Open two-prime-power core `n = p^a * q^b` with distinct primes `p, q` and
`5 ≤ p^a`, `5 ≤ q^b`. -/
def H2 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → 5 ≤ p ^ a → 5 ≤ q ^ b →
    davenportConstant (ZMod (p ^ a * q ^ b) × ZMod (p ^ a * q ^ b) × ZMod (p ^ a * q ^ b)) ≤
      3 * (p ^ a * q ^ b) - 2

/-- `H3`: Open multi-prime core: all exponents `n` with at least three distinct prime factors. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n.primeFactors.card →
    davenportConstant (ZMod n × ZMod n × ZMod n) ≤ 3 * n - 2

section Helpers

/-- Pigeonhole on prefix sums: every sequence of length at least `|G|` over a finite abelian group
`G` has a nonempty zero-sum subsequence. -/
private lemma davenport_admissible_card (G : Type*) [AddCommGroup G] [Fintype G] :
    ∀ S : Multiset G, Fintype.card G ≤ Multiset.card S → ∃ T ≤ S, T ≠ 0 ∧ T.sum = 0 := by
  intro S hS
  obtain ⟨L, rfl⟩ := Quotient.exists_rep S
  have hlen : Fintype.card G ≤ L.length := by simpa using hS
  let f : Fin (L.length + 1) → G := fun i => (L.take i.val).sum
  have hlt : Fintype.card G < Fintype.card (Fin (L.length + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  wlog hij : i.val < j.val generalizing i j
  · have hji : j.val < i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    exact this j i hne.symm heq.symm hji
  let sub : List G := (L.drop i.val).take (j.val - i.val)
  have hjle : j.val ≤ L.length := by omega
  have hsplit : L.take j.val = L.take i.val ++ sub := by
    have h1 : j.val = i.val + (j.val - i.val) := by omega
    conv_lhs => rw [h1, List.take_add]
  have hsublist : List.Sublist sub L := by
    have h1 : List.Sublist sub (L.take j.val) := by rw [hsplit]; exact List.sublist_append_right _ _
    exact h1.trans (List.take_sublist j.val L)
  have hsub_len : sub.length = j.val - i.val := by
    simp [sub, List.length_take, List.length_drop]
    omega
  refine ⟨(sub : Multiset G), Multiset.coe_le.mpr hsublist.subperm, ?_, ?_⟩
  · intro h0
    have : sub.length = 0 := by
      have h := congrArg Multiset.card h0
      simpa using h
    omega
  · have hsum_eq : (L.take j.val).sum = (L.take i.val).sum + sub.sum := by
      rw [hsplit, List.sum_append]
    have hsum_zero : sub.sum = 0 := by
      have heq' : (L.take i.val).sum = (L.take j.val).sum := heq
      rw [hsum_eq] at heq'
      exact (add_left_cancel (heq'.symm.trans (add_zero _).symm))
    simpa using hsum_zero

private lemma davenport_set_nonempty (G : Type*) [AddCommGroup G] [Fintype G] :
    {l : ℕ | ∀ S : Multiset G, l ≤ Multiset.card S → ∃ T ≤ S, T ≠ 0 ∧ T.sum = 0}.Nonempty :=
  ⟨Fintype.card G, davenport_admissible_card G⟩

/-- Universal lower bound `3 * n - 2 ≤ D(C_n^3)` for every `n ≥ 2`. -/
private lemma davenport_rank3_lower (n : ℕ) (hn : 2 ≤ n) :
    3 * n - 2 ≤ davenportConstant (ZMod n × ZMod n × ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  apply le_csInf (davenport_set_nonempty (ZMod n × ZMod n × ZMod n))
  intro l hl
  by_contra hlt
  have hle : l ≤ 3 * (n - 1) := by omega
  let e1 : ZMod n × ZMod n × ZMod n := (1, 0, 0)
  let e2 : ZMod n × ZMod n × ZMod n := (0, 1, 0)
  let e3 : ZMod n × ZMod n × ZMod n := (0, 0, 1)
  have h10 : (1 : ZMod n) ≠ 0 := by
    intro h
    have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h)
    have hle1 : n ≤ 1 := Nat.le_of_dvd (by decide) hdvd
    omega
  have he12 : e1 ≠ e2 := fun h => h10 (congrArg Prod.fst h)
  have he13 : e1 ≠ e3 := fun h => h10 (congrArg Prod.fst h)
  have he23 : e2 ≠ e3 := fun h => h10 (congrArg (fun p => p.2.1) h)
  let S : Multiset (ZMod n × ZMod n × ZMod n) :=
    Multiset.replicate (n - 1) e1 + Multiset.replicate (n - 1) e2 + Multiset.replicate (n - 1) e3
  have hScard : Multiset.card S = 3 * (n - 1) := by
    simp [S]; omega
  obtain ⟨T, hTle, hTne, hTsum⟩ := hl S (by omega)
  let a := T.count e1
  let b := T.count e2
  let c := T.count e3
  have ha : a ≤ n - 1 := by
    have h1 := Multiset.count_le_of_le e1 hTle
    simpa [a, S, Multiset.count_add, Multiset.count_replicate, he12.symm, he13.symm] using h1
  have hb : b ≤ n - 1 := by
    have h1 := Multiset.count_le_of_le e2 hTle
    simpa [b, S, Multiset.count_add, Multiset.count_replicate, he12, he23.symm] using h1
  have hc : c ≤ n - 1 := by
    have h1 := Multiset.count_le_of_le e3 hTle
    simpa [c, S, Multiset.count_add, Multiset.count_replicate, he13, he23] using h1
  have hTeq : T = Multiset.replicate a e1 + Multiset.replicate b e2 + Multiset.replicate c e3 := by
    ext g
    by_cases hg1 : g = e1
    · subst hg1
      simp [a, Multiset.count_add, Multiset.count_replicate, he12.symm, he13.symm]
    · by_cases hg2 : g = e2
      · subst hg2
        simp [b, Multiset.count_add, Multiset.count_replicate, he12, he23.symm]
      · by_cases hg3 : g = e3
        · subst hg3
          simp [c, Multiset.count_add, Multiset.count_replicate, he13, he23]
        · have hS0 : S.count g = 0 := by
            simp [S, Multiset.count_add, Multiset.count_replicate, Ne.symm hg1, Ne.symm hg2, Ne.symm hg3]
          have hT0 : T.count g = 0 := Nat.eq_zero_of_le_zero (hS0 ▸ Multiset.count_le_of_le g hTle)
          simp [hT0, Multiset.count_add, Multiset.count_replicate, Ne.symm hg1, Ne.symm hg2, Ne.symm hg3]
  have hsum_val : T.sum = ((a : ZMod n), (b : ZMod n), (c : ZMod n)) := by
    rw [hTeq]
    simp [e1, e2, e3, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul]
  rw [hsum_val] at hTsum
  have ha0 : a = 0 := by
    have h1 : (a : ZMod n) = 0 := congrArg Prod.fst hTsum
    have hdvd : n ∣ a := (ZMod.natCast_eq_zero_iff a n).mp h1
    exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  have hb0 : b = 0 := by
    have h1 : (b : ZMod n) = 0 := congrArg (fun p => p.2.1) hTsum
    have hdvd : n ∣ b := (ZMod.natCast_eq_zero_iff b n).mp h1
    exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  have hc0 : c = 0 := by
    have h1 : (c : ZMod n) = 0 := congrArg (fun p => p.2.2) hTsum
    have hdvd : n ∣ c := (ZMod.natCast_eq_zero_iff c n).mp h1
    exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  apply hTne
  rw [hTeq, ha0, hb0, hc0]
  simp

/-- Helper: `CharP` of `AddMonoidAlgebra (ZMod p) G` is `p`. -/
private lemma charP_addMonoidAlgebra_zmod (p : ℕ) (G : Type*) [AddCommGroup G] :
    CharP (AddMonoidAlgebra (ZMod p) G) p := by
  have hinj : Function.Injective (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) G)) := by
    intro a b hab
    have h0 := congrArg (fun f : AddMonoidAlgebra (ZMod p) G => f.coeff (0 : G)) hab
    simpa [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def] using h0
  exact (RingHom.charP_iff (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) G)) hinj p).mp
    inferInstance

/-- Helper: in any commutative ring of characteristic `p` (`p` prime), if `u ^ (p ^ a) = 1`, then
`(u - 1) ^ (p ^ a) = 0`. -/
private lemma sub_one_pow_prime_pow_eq_zero {R : Type*} [CommRing R] {p a : ℕ}
    (hp : p.Prime) [CharP R p] {u : R} (hu : u ^ (p ^ a) = 1) :
    (u - 1) ^ (p ^ a) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [sub_eq_add_neg, add_pow_char_pow, hu]
  by_cases hp2 : p = 2
  · subst hp2
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    have hneg : (-1 : R) = 1 := by
      have : (1 : R) + 1 = 0 := by simpa [one_add_one_eq_two] using h2
      exact eq_of_sub_eq_zero (by linear_combination -this)
    rw [hneg, one_pow]
    simpa [one_add_one_eq_two] using h2
  · have hodd : Odd (p ^ a) := (hp.odd_of_ne_two hp2).pow
    rw [hodd.neg_one_pow, add_neg_cancel]

/-- Helper: `(1 + r) ^ m - 1` lies in `Ideal.span {r}`. -/
private lemma one_add_pow_sub_one_mem_span {R : Type*} [CommRing R] (r : R) (m : ℕ) :
    (1 + r) ^ m - 1 ∈ Ideal.span ({r} : Set R) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have heq : (1 + r) ^ (k + 1) - 1 = (1 + r) * ((1 + r) ^ k - 1) + r := by ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (Ideal.subset_span (Set.mem_singleton r))

/-- Helper: product of elements in an ideal `I` lies in `I ^ s.card`. -/
private lemma prod_mem_ideal_pow {R α : Type*} [CommRing R] (I : Ideal R)
    (s : Finset α) (f : α → R) (hf : ∀ a ∈ s, f a ∈ I) :
    ∏ a ∈ s, f a ∈ I ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact Ideal.mul_mem_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

/-- Helper: `Ideal.span {x, y, z} ^ m` is contained in the ideal generated by monomials
`x^i * y^j * z^k` with `i + j + k = m`. -/
private lemma span_triple_pow_le {R : Type*} [CommRing R] (x y z : R) (m : ℕ) :
    (Ideal.span ({x, y, z} : Set R)) ^ m ≤
      Ideal.span {r : R | ∃ i j k : ℕ, i + j + k = m ∧ r = x ^ i * y ^ j * z ^ k} := by
  induction m with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, 0, 0, rfl, by simp⟩
  | succ m ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨r, ⟨i, j, k, hsum, rfl⟩, g, hg, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact Ideal.subset_span ⟨i + 1, j, k, by omega, by ring⟩
    · exact Ideal.subset_span ⟨i, j + 1, k, by omega, by ring⟩
    · exact Ideal.subset_span ⟨i, j, k + 1, by omega, by ring⟩

/-- **Olson's Theorem (1969) for rank-three prime-power cyclic groups**:
for every prime `p` and exponent `a ≥ 1`, `D(C_{p^a}^3) ≤ 3 * p^a - 2`. -/
private lemma olson_rank3_prime_pow (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) :
    davenportConstant (ZMod (p ^ a) × ZMod (p ^ a) × ZMod (p ^ a)) ≤ 3 * (p ^ a) - 2 := by
  set q := p ^ a
  have hq2 : 2 ≤ q := by
    have h1 : 2 ≤ p := hp.two_le
    calc 2 ≤ p ^ 1 := by simpa using h1
      _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero q := ⟨by omega⟩
  apply Nat.sInf_le
  intro S hScard
  -- Reduce to a sequence `f : Fin (3 * q - 2) → G` representing a sub-multiset of `S`
  set L := 3 * q - 2
  obtain ⟨listS, rfl⟩ := Quotient.exists_rep S
  have hlen : L ≤ listS.length := by simpa using hScard
  let prefixL : List (ZMod q × ZMod q × ZMod q) := listS.take L
  have hplen : prefixL.length = L := by simp [prefixL, List.length_take]; omega
  let f : Fin L → ZMod q × ZMod q × ZMod q := fun i => prefixL[i.val]'(by omega)
  let G := ZMod q × ZMod q × ZMod q
  let R := AddMonoidAlgebra (ZMod p) G
  have : CharP R p := charP_addMonoidAlgebra_zmod p G
  let e : G → R := fun g => AddMonoidAlgebra.single g (1 : ZMod p)
  have he0 : e 0 = 1 := AddMonoidAlgebra.one_def.symm
  have he_add : ∀ g h : G, e (g + h) = e g * e h := by
    intro g h
    simp only [e]
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
  have he_nsmul : ∀ (m : ℕ) (g : G), e (m • g) = (e g) ^ m := by
    intro m g
    induction m with
    | zero => simp [he0]
    | succ k ih => rw [succ_nsmul, he_add, ih, pow_succ]
  let x : R := e (1, 0, 0) - 1
  let y : R := e (0, 1, 0) - 1
  let z : R := e (0, 0, 1) - 1
  have hxq : x ^ q = 0 := by
    apply sub_one_pow_prime_pow_eq_zero hp
    rw [← he_nsmul]
    have hq0 : q • ((1 : ZMod q), (0 : ZMod q), (0 : ZMod q)) = 0 := by
      ext <;> simp [nsmul_eq_mul]
    rw [hq0, he0]
  have hyq : y ^ q = 0 := by
    apply sub_one_pow_prime_pow_eq_zero hp
    rw [← he_nsmul]
    have hq0 : q • ((0 : ZMod q), (1 : ZMod q), (0 : ZMod q)) = 0 := by
      ext <;> simp [nsmul_eq_mul]
    rw [hq0, he0]
  have hzq : z ^ q = 0 := by
    apply sub_one_pow_prime_pow_eq_zero hp
    rw [← he_nsmul]
    have hq0 : q • ((0 : ZMod q), (0 : ZMod q), (1 : ZMod q)) = 0 := by
      ext <;> simp [nsmul_eq_mul]
    rw [hq0, he0]
  let I : Ideal R := Ideal.span ({x, y, z} : Set R)
  have hmemI : ∀ g : G, 1 - e g ∈ I := by
    intro g
    rcases g with ⟨g1, g2, g3⟩
    have hdecomp : (g1, g2, g3) =
        g1.val • ((1 : ZMod q), 0, 0) + g2.val • (0, (1 : ZMod q), 0) +
        g3.val • (0, 0, (1 : ZMod q)) := by
      ext <;> simp [nsmul_eq_mul]
    have heg : e (g1, g2, g3) = (1 + x) ^ g1.val * (1 + y) ^ g2.val * (1 + z) ^ g3.val := by
      rw [hdecomp, he_add, he_add, he_nsmul, he_nsmul, he_nsmul]
      have hx1 : e (1, 0, 0) = 1 + x := by simp [x]
      have hy1 : e (0, 1, 0) = 1 + y := by simp [y]
      have hz1 : e (0, 0, 1) = 1 + z := by simp [z]
      rw [hx1, hy1, hz1]
    have hx_mem : (1 + x) ^ g1.val - 1 ∈ I :=
      Ideal.span_mono (by simp) (one_add_pow_sub_one_mem_span x g1.val)
    have hy_mem : (1 + y) ^ g2.val - 1 ∈ I :=
      Ideal.span_mono (by simp) (one_add_pow_sub_one_mem_span y g2.val)
    have hz_mem : (1 + z) ^ g3.val - 1 ∈ I :=
      Ideal.span_mono (by simp) (one_add_pow_sub_one_mem_span z g3.val)
    have hsub : e (g1, g2, g3) - 1 ∈ I := by
      rw [heg]
      have hid : (1 + x) ^ g1.val * (1 + y) ^ g2.val * (1 + z) ^ g3.val - 1 =
          ((1 + x) ^ g1.val - 1) * ((1 + y) ^ g2.val * (1 + z) ^ g3.val) +
          ((1 + y) ^ g2.val - 1) * (1 + z) ^ g3.val +
          ((1 + z) ^ g3.val - 1) := by ring
      rw [hid]
      exact Ideal.add_mem I (Ideal.add_mem I (Ideal.mul_mem_right _ I hx_mem)
        (Ideal.mul_mem_right _ I hy_mem)) hz_mem
    have hneg : 1 - e (g1, g2, g3) = -(e (g1, g2, g3) - 1) := by ring
    rw [hneg]
    exact Submodule.neg_mem I hsub
  have hIL_bot : I ^ L = ⊥ := by
    rw [eq_bot_iff]
    refine (span_triple_pow_le x y z L).trans ?_
    rw [Ideal.span_le]
    rintro _ ⟨i, j, k, hsum, rfl⟩
    change x ^ i * y ^ j * z ^ k = 0
    have hcase : q ≤ i ∨ q ≤ j ∨ q ≤ k := by omega
    rcases hcase with hi | hj | hk
    · have : x ^ i = 0 := by
        rw [← Nat.add_sub_of_le hi, pow_add, hxq, zero_mul]
      simp [this]
    · have : y ^ j = 0 := by
        rw [← Nat.add_sub_of_le hj, pow_add, hyq, zero_mul]
      simp [this]
    · have : z ^ k = 0 := by
        rw [← Nat.add_sub_of_le hk, pow_add, hzq, zero_mul]
      simp [this]
  have hprod_zero : ∏ i : Fin L, (1 - e (f i)) = 0 := by
    have hmem : ∏ i : Fin L, (1 - e (f i)) ∈ I ^ L := by
      have h1 := prod_mem_ideal_pow I Finset.univ (fun i : Fin L => 1 - e (f i))
        (fun i _ => hmemI (f i))
      simpa using h1
    rw [hIL_bot] at hmem
    exact Ideal.mem_bot.mp hmem
  -- Expand the product over subsets `J : Finset (Fin L)`
  have hexpand : ∏ i : Fin L, (1 - e (f i)) =
      ∑ J : Finset (Fin L), (-1 : R) ^ J.card * e (∑ i ∈ J, f i) := by
    have h1 : ∀ i : Fin L, (1 : R) - e (f i) = -e (f i) + 1 := fun i => by ring
    simp_rw [h1, Finset.prod_add]
    rw [show (Finset.univ.powerset : Finset (Finset (Fin L))) = Finset.univ by
      ext J; simp]
    apply Finset.sum_congr rfl
    intro J _
    rw [Finset.prod_const_one, mul_one]
    have hprod_neg : ∏ i ∈ J, (-e (f i)) = (-1 : R) ^ J.card * ∏ i ∈ J, e (f i) := by
      have : ∀ i, -e (f i) = (-1 : R) * e (f i) := fun i => by ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const]
    have hprod_e : ∀ K : Finset (Fin L), ∏ i ∈ K, e (f i) = e (∑ i ∈ K, f i) := by
      intro K
      induction K using Finset.induction with
      | empty => simp [he0]
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, he_add, ih]
    rw [hprod_neg, hprod_e J]
  -- Extract a nonempty zero-sum subset `J : Finset (Fin L)` by evaluating at `0 : G`
  have hexistsJ : ∃ J : Finset (Fin L), J.Nonempty ∧ ∑ i ∈ J, f i = 0 := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    have heval0 : (∑ J : Finset (Fin L), (-1 : R) ^ J.card * e (∑ i ∈ J, f i)).coeff (0 : G) = 0 := by
      rw [← hexpand, hprod_zero]
      simp
    have hterm : ∀ J : Finset (Fin L),
        ((-1 : R) ^ J.card * e (∑ i ∈ J, f i)).coeff (0 : G) =
          if ∑ i ∈ J, f i = 0 then (-1 : ZMod p) ^ J.card else 0 := by
      intro J
      have hneg_pow : (-1 : R) ^ J.card = AddMonoidAlgebra.single (0 : G) ((-1 : ZMod p) ^ J.card) := by
        induction J.card with
        | zero => simp only [pow_zero]; exact AddMonoidAlgebra.one_def
        | succ m ih =>
          rw [pow_succ, pow_succ, ih]
          have hneg1 : (-1 : R) = AddMonoidAlgebra.single (0 : G) (-1 : ZMod p) := by
            rw [AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.one_def]
          rw [hneg1, AddMonoidAlgebra.single_mul_single, add_zero]
      rw [hneg_pow]
      change (AddMonoidAlgebra.single (0 : G) ((-1 : ZMod p) ^ J.card) *
        AddMonoidAlgebra.single (∑ i ∈ J, f i) (1 : ZMod p)).coeff (0 : G) = _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hsum_apply : (∑ J : Finset (Fin L), (-1 : R) ^ J.card * e (∑ i ∈ J, f i)).coeff (0 : G) =
        ∑ J : Finset (Fin L), ((-1 : R) ^ J.card * e (∑ i ∈ J, f i)).coeff (0 : G) := by
      rw [AddMonoidAlgebra.coeff_sum]
      exact Finsupp.finsetSum_apply _ _ _
    rw [hsum_apply] at heval0
    simp_rw [hterm] at heval0
    have honly : ∑ J : Finset (Fin L),
        (if ∑ i ∈ J, f i = 0 then (-1 : ZMod p) ^ J.card else 0) = (1 : ZMod p) := by
      rw [Finset.sum_eq_single (∅ : Finset (Fin L))]
      · simp
      · intro J _ hJne
        have hne0 : ∑ i ∈ J, f i ≠ 0 := hno J (Finset.nonempty_iff_ne_empty.mpr hJne)
        simp [hne0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [honly] at heval0
    exact one_ne_zero heval0
  obtain ⟨J, hJne, hJsum⟩ := hexistsJ
  -- Convert `J.val.map f` into a nonempty zero-sum sub-multiset of `(listS : Multiset G)`
  have hprefix_eq : (prefixL : Multiset G) = (Finset.univ : Finset (Fin L)).val.map f := by
    have hlist : prefixL = List.ofFn f := by
      apply List.ext_getElem
      · simp [hplen]
      · intro i hi1 hi2
        simp [f]
    rw [hlist]
    have hfin : (List.finRange L : Multiset (Fin L)) = (Finset.univ : Finset (Fin L)).val := rfl
    rw [← hfin]
    simp [List.ofFn_eq_map]
  have hJle : J.val.map f ≤ (listS : Multiset G) := by
    calc J.val.map f ≤ (Finset.univ : Finset (Fin L)).val.map f :=
          Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ J))
      _ = (prefixL : Multiset G) := hprefix_eq.symm
      _ ≤ (listS : Multiset G) := Multiset.coe_le.mpr (List.take_sublist L listS).subperm
  refine ⟨J.val.map f, hJle, ?_, ?_⟩
  · intro h0
    have hval0 : J.val = 0 := Multiset.map_eq_zero.mp h0
    have hJempty : J = ∅ := Finset.val_eq_zero.mp hval0
    exact hJne.ne_empty hJempty
  · exact hJsum

/-- Exact prime-factorization dispatch for every `n ≥ 2`. -/
private lemma davenport_rank3_upper_all (h1 : H1) (h2 : H2) (h3 : H3) (n : ℕ) (hn : 2 ≤ n) :
    davenportConstant (ZMod n × ZMod n × ZMod n) ≤ 3 * n - 2 := by
  have hn0 : n ≠ 0 := by omega
  by_cases hc3 : 3 ≤ n.primeFactors.card
  · exact h3 n hc3
  · have hcpos : 0 < n.primeFactors.card := by
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hn0⟩⟩
    have hc12 : n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by omega
    rcases hc12 with hc1 | hc2
    · -- `ω(n) = 1`: `n = p ^ a` (prime power) -> Olson's Theorem!
      obtain ⟨p, hpSet⟩ := Finset.card_eq_one.mp hc1
      have hpMem : p ∈ n.primeFactors := by rw [hpSet]; simp
      have hp : p.Prime := (Nat.mem_primeFactors.mp hpMem).1
      have hpdvd : p ∣ n := (Nat.mem_primeFactors.mp hpMem).2.1
      have ha : 1 ≤ n.factorization p := by
        have hne : n.factorization p ≠ 0 := (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hpMem))
        omega
      have hneq : n = p ^ (n.factorization p) := by
        have hprod := Nat.prod_factorization_pow_eq_self hn0
        rw [Finsupp.prod, Nat.support_factorization, hpSet, Finset.prod_singleton] at hprod
        exact hprod.symm
      rw [hneq]
      exact olson_rank3_prime_pow p (n.factorization p) hp ha
    · -- `ω(n) = 2`: `n = p ^ a * q ^ b` -> Pop-Rad-Turcas (`H1`) or 2-prime core (`H2`)
      obtain ⟨p, q, hpq, hpqSet⟩ := Finset.card_eq_two.mp hc2
      have hpMem : p ∈ n.primeFactors := by rw [hpqSet]; simp
      have hqMem : q ∈ n.primeFactors := by rw [hpqSet]; simp
      have hp : p.Prime := (Nat.mem_primeFactors.mp hpMem).1
      have hq : q.Prime := (Nat.mem_primeFactors.mp hqMem).1
      set a := n.factorization p
      set b := n.factorization q
      have ha : 1 ≤ a := by
        have hne : a ≠ 0 := Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hpMem)
        omega
      have hb : 1 ≤ b := by
        have hne : b ≠ 0 := Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hqMem)
        omega
      have hneq : n = p ^ a * q ^ b := by
        have hprod := Nat.prod_factorization_pow_eq_self hn0
        rw [Finsupp.prod, Nat.support_factorization, hpqSet, Finset.prod_pair hpq] at hprod
        exact hprod.symm
      have hpa2 : 2 ≤ p ^ a := by
        calc 2 ≤ p ^ 1 := by simpa using hp.two_le
          _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
      have hqb2 : 2 ≤ q ^ b := by
        calc 2 ≤ q ^ 1 := by simpa using hq.two_le
          _ ≤ q ^ b := Nat.pow_le_pow_right hq.pos hb
      rw [hneq]
      by_cases hpa4 : p ^ a ≤ 4
      · have hm : p ^ a = 2 ∨ p ^ a = 3 ∨ p ^ a = 4 := by omega
        have hndvd : ¬ q ∣ p ^ a := fun hd => hpq ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hd))
        exact h1 (p ^ a) q b hm hq hndvd hb
      · by_cases hqb4 : q ^ b ≤ 4
        · have hm : q ^ b = 2 ∨ q ^ b = 3 ∨ q ^ b = 4 := by omega
          have hndvd : ¬ p ∣ q ^ b := fun hd => hpq ((hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hd)).symm
          rw [mul_comm]
          exact h1 (q ^ b) p a hm hp hndvd ha
        · exact h2 p q a b hp hq hpq (by omega) (by omega)

end Helpers

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_davenport_constant_rank_three_cyclic_groups.main := by
  intro h1 h2 h3
  unfold C53
  have himg : ((fun n : ℕ =>
      ((davenportConstant (ZMod n × ZMod n × ZMod n) : ℝ) - 1) / ((n : ℝ) - 1)) '' Set.Ici 2) =
      {(3 : ℝ)} := by
    ext x
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hn, rfl⟩
      have hle := davenport_rank3_upper_all h1 h2 h3 n hn
      have hge := davenport_rank3_lower n hn
      have heq : davenportConstant (ZMod n × ZMod n × ZMod n) = 3 * n - 2 := le_antisymm hle hge
      rw [heq]
      have hcast : ((3 * n - 2 : ℕ) : ℝ) = 3 * (n : ℝ) - 2 := by
        have : 2 ≤ 3 * n := by omega
        rw [Nat.cast_sub this]
        push_cast
        ring
      have hden : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rw [hcast]
      field_simp [hden]
      ring
    · rintro rfl
      refine ⟨2, le_rfl, ?_⟩
      have hle := davenport_rank3_upper_all h1 h2 h3 2 le_rfl
      have hge := davenport_rank3_lower 2 le_rfl
      have heq : davenportConstant (ZMod 2 × ZMod 2 × ZMod 2) = 4 := by omega
      rw [heq]
      norm_num
  rw [himg, csSup_singleton]

end OMA.R_davenport_constant_rank_three_cyclic_groups_R1
