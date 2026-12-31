import OMAStatements.S_mse_4745174

-- Reduction mse-4745174.R1: every prime p >= 7 is primorial(m) - q for some prime q.
-- Credit: @ordinarybob (authored and signed this reduction; board notes #688129, #689037).
--   Ported and filed with credit; the signed source was never submitted upstream (board note #1900059).
-- Thanks: @thejaytang for the 60-digit Lucas certificate of the p = 41# - 1 case (board note #1174339).
-- main does the full finite+crossing work (Bertrand two-crossings, the exact sieve, consecutive
-- coprimality, and explicit Lucas certificates for every eligible p <= 1024); H1/H2 are the two
-- open later-prime hypotheses for p > 1024.

namespace OMA.R_mse_4745174_R1

def H1 : Prop :=
  ∀ prime first second : ℕ, prime.Prime → 1024 < prime → first.Prime → second.Prime →
    41 ≤ first → first < second → second < prime → primorial (first - 1) ≤ prime →
    primorial (second - 1) = primorial first → primorial first = prime + 1 →
    let later := primorial second - prime
    second < later.minFac → later.minFac ^ 2 ≤ later →
      ∃ index : ℕ, second < index ∧ index < prime ∧ (primorial index - prime).Prime

def H2 : Prop :=
  ∀ prime first second : ℕ, prime.Prime → 1024 < prime → first.Prime → second.Prime →
    first < second → second < prime → primorial (first - 1) ≤ prime →
    primorial (second - 1) = primorial first →
    let earlier := primorial first - prime
    let later := primorial second - prime
    1 < earlier → first < earlier.minFac → earlier.minFac ^ 2 ≤ earlier →
    second < later.minFac → later.minFac ^ 2 ≤ later → earlier.Coprime later →
      ∃ index : ℕ, second < index ∧ index < prime ∧ (primorial index - prime).Prime

section Certificates

private theorem prime_mem_product {prime : ℕ} (hp : prime.Prime) (parts : List ℕ)
    (primes : ∀ factor ∈ parts, factor.Prime) (divides : prime ∣ parts.prod) : prime ∈ parts := by
  induction parts with
  | nil => exact (hp.not_dvd_one (by simpa using divides)).elim
  | cons head tail induct =>
    rcases hp.dvd_mul.mp (by simpa only [List.prod_cons] using divides) with inHead | inTail
    · exact List.mem_cons.mpr (.inl (((primes head (by simp)).eq_one_or_self_of_dvd prime inHead).resolve_left hp.ne_one))
    · exact List.mem_cons_of_mem _ (induct (fun factor hf => primes factor (List.mem_cons_of_mem _ hf)) inTail)

private theorem certify (number root : ℕ) (parts : List ℕ) (product : parts.prod = number - 1)
    (unity : (root : ZMod number) ^ (number - 1) = 1)
    (checks : ∀ factor ∈ parts, factor.Prime ∧ (root : ZMod number) ^ ((number - 1) / factor) ≠ 1) :
    number.Prime := by
  apply lucas_primality number (root : ZMod number) unity
  intro factor hp hd
  have member := prime_mem_product hp parts (fun value hv => (checks value hv).1) (product.symm ▸ hd)
  exact (checks factor member).2

private theorem represent (index prime : ℕ) (difference : (primorial index - prime).Prime) :
    ∃ index other : ℕ, other.Prime ∧ primorial index = prime + other := by
  exact ⟨index, _, difference, by have := Nat.sub_pos_iff_lt.mp difference.pos; omega⟩

private theorem prime_136463 : Nat.Prime 136463 := by
  apply certify 136463 5 [2, 31, 31, 71]
  · decide
  · change (5 : ZMod 136463) ^ 136462 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 136463) ^ 68231 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 136463) ^ 4402 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 136463) ^ 1922 ≠ 1
      reduce_mod_char; decide

private theorem prime_138571 : Nat.Prime 138571 := by
  apply certify 138571 19 [2, 3, 5, 31, 149]
  · decide
  · change (19 : ZMod 138571) ^ 138570 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (19 : ZMod 138571) ^ 69285 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (19 : ZMod 138571) ^ 46190 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (19 : ZMod 138571) ^ 27714 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (19 : ZMod 138571) ^ 4470 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (19 : ZMod 138571) ^ 930 ≠ 1
      reduce_mod_char; decide

private theorem prime_140663 : Nat.Prime 140663 := by
  apply certify 140663 5 [2, 53, 1327]
  · decide
  · change (5 : ZMod 140663) ^ 140662 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 140663) ^ 70331 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 140663) ^ 2654 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 140663) ^ 106 ≠ 1
      reduce_mod_char; decide

private theorem prime_176497 : Nat.Prime 176497 := by
  apply certify 176497 5 [2, 2, 2, 2, 3, 3677]
  · decide
  · change (5 : ZMod 176497) ^ 176496 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 176497) ^ 88248 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 176497) ^ 58832 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 176497) ^ 48 ≠ 1
      reduce_mod_char; decide

private theorem prime_281327 : Nat.Prime 281327 := by
  apply certify 281327 5 [2, 140663]
  · decide
  · change (5 : ZMod 281327) ^ 281326 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 281327) ^ 140663 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_140663, ?_⟩
      change (5 : ZMod 281327) ^ 2 ≠ 1
      reduce_mod_char; decide

private theorem prime_404113 : Nat.Prime 404113 := by
  apply certify 404113 7 [2, 2, 2, 2, 3, 8419]
  · decide
  · change (7 : ZMod 404113) ^ 404112 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (7 : ZMod 404113) ^ 202056 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (7 : ZMod 404113) ^ 134704 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (7 : ZMod 404113) ^ 48 ≠ 1
      reduce_mod_char; decide

private theorem prime_1616533 : Nat.Prime 1616533 := by
  apply certify 1616533 6 [2, 2, 3, 23, 5857]
  · decide
  · change (6 : ZMod 1616533) ^ 1616532 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (6 : ZMod 1616533) ^ 808266 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (6 : ZMod 1616533) ^ 538844 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (6 : ZMod 1616533) ^ 70284 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (6 : ZMod 1616533) ^ 276 ≠ 1
      reduce_mod_char; decide

private theorem prime_1991893 : Nat.Prime 1991893 := by
  apply certify 1991893 5 [2, 2, 3, 7, 23, 1031]
  · decide
  · change (5 : ZMod 1991893) ^ 1991892 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 1991893) ^ 995946 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 1991893) ^ 663964 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 1991893) ^ 284556 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 1991893) ^ 86604 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 1991893) ^ 1932 ≠ 1
      reduce_mod_char; decide

private theorem prime_9669661 : Nat.Prime 9669661 := by
  apply certify 9669661 10 [2, 2, 3, 5, 7, 7, 11, 13, 23]
  · decide
  · change (10 : ZMod 9669661) ^ 9669660 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (10 : ZMod 9669661) ^ 4834830 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (10 : ZMod 9669661) ^ 3223220 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (10 : ZMod 9669661) ^ 1933932 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (10 : ZMod 9669661) ^ 1381380 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (10 : ZMod 9669661) ^ 879060 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (10 : ZMod 9669661) ^ 743820 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (10 : ZMod 9669661) ^ 420420 ≠ 1
      reduce_mod_char; decide

private theorem prime_9698713 : Nat.Prime 9698713 := by
  apply certify 9698713 5 [2, 2, 2, 3, 404113]
  · decide
  · change (5 : ZMod 9698713) ^ 9698712 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 9698713) ^ 4849356 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 9698713) ^ 3232904 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_404113, ?_⟩
      change (5 : ZMod 9698713) ^ 24 ≠ 1
      reduce_mod_char; decide

private theorem prime_9699149 : Nat.Prime 9699149 := by
  apply certify 9699149 2 [2, 2, 1213, 1999]
  · decide
  · change (2 : ZMod 9699149) ^ 9699148 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 9699149) ^ 4849574 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 9699149) ^ 7996 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 9699149) ^ 4852 ≠ 1
      reduce_mod_char; decide

private theorem prime_9699199 : Nat.Prime 9699199 := by
  apply certify 9699199 3 [2, 3, 1616533]
  · decide
  · change (3 : ZMod 9699199) ^ 9699198 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 9699199) ^ 4849599 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 9699199) ^ 3233066 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_1616533, ?_⟩
      change (3 : ZMod 9699199) ^ 6 ≠ 1
      reduce_mod_char; decide

private theorem prime_9699341 : Nat.Prime 9699341 := by
  apply certify 9699341 2 [2, 2, 5, 7, 29, 2389]
  · decide
  · change (2 : ZMod 9699341) ^ 9699340 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 9699341) ^ 4849670 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 9699341) ^ 1939868 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 9699341) ^ 1385620 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 9699341) ^ 334460 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 9699341) ^ 4060 ≠ 1
      reduce_mod_char; decide

private theorem prime_24194123 : Nat.Prime 24194123 := by
  apply certify 24194123 2 [2, 43, 281327]
  · decide
  · change (2 : ZMod 24194123) ^ 24194122 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 24194123) ^ 12097061 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 24194123) ^ 562654 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_281327, ?_⟩
      change (2 : ZMod 24194123) ^ 86 ≠ 1
      reduce_mod_char; decide

private theorem prime_223090561 : Nat.Prime 223090561 := by
  apply certify 223090561 23 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 11, 503]
  · decide
  · change (23 : ZMod 223090561) ^ 223090560 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (23 : ZMod 223090561) ^ 111545280 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (23 : ZMod 223090561) ^ 74363520 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (23 : ZMod 223090561) ^ 44618112 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (23 : ZMod 223090561) ^ 31870080 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (23 : ZMod 223090561) ^ 20280960 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (23 : ZMod 223090561) ^ 443520 ≠ 1
      reduce_mod_char; decide

private theorem prime_223092017 : Nat.Prime 223092017 := by
  apply certify 223092017 3 [2, 2, 2, 2, 7, 1991893]
  · decide
  · change (3 : ZMod 223092017) ^ 223092016 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 223092017) ^ 111546008 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 223092017) ^ 31870288 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_1991893, ?_⟩
      change (3 : ZMod 223092017) ^ 112 ≠ 1
      reduce_mod_char; decide

private theorem prime_223092073 : Nat.Prime 223092073 := by
  apply certify 223092073 5 [2, 2, 2, 3, 3, 7, 19, 23297]
  · decide
  · change (5 : ZMod 223092073) ^ 223092072 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 223092073) ^ 111546036 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 223092073) ^ 74364024 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 223092073) ^ 31870296 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 223092073) ^ 11741688 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 223092073) ^ 9576 ≠ 1
      reduce_mod_char; decide

private theorem prime_223092209 : Nat.Prime 223092209 := by
  apply certify 223092209 3 [2, 2, 2, 2, 79, 176497]
  · decide
  · change (3 : ZMod 223092209) ^ 223092208 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 223092209) ^ 111546104 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 223092209) ^ 2823952 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_176497, ?_⟩
      change (3 : ZMod 223092209) ^ 1264 ≠ 1
      reduce_mod_char; decide

private theorem prime_250421557 : Nat.Prime 250421557 := by
  apply certify 250421557 2 [2, 2, 3, 7, 7, 7, 11, 5531]
  · decide
  · change (2 : ZMod 250421557) ^ 250421556 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 250421557) ^ 125210778 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 250421557) ^ 83473852 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 250421557) ^ 35774508 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 250421557) ^ 22765596 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 250421557) ^ 45276 ≠ 1
      reduce_mod_char; decide

private theorem prime_6469692571 : Nat.Prime 6469692571 := by
  apply certify 6469692571 3 [2, 3, 3, 5, 11, 311, 21013]
  · decide
  · change (3 : ZMod 6469692571) ^ 6469692570 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 6469692571) ^ 3234846285 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 6469692571) ^ 2156564190 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 6469692571) ^ 1293938514 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 6469692571) ^ 588153870 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 6469692571) ^ 20802870 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 6469692571) ^ 307890 ≠ 1
      reduce_mod_char; decide

private theorem prime_6469692763 : Nat.Prime 6469692763 := by
  apply certify 6469692763 2 [2, 3, 13, 1069, 77591]
  · decide
  · change (2 : ZMod 6469692763) ^ 6469692762 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 6469692763) ^ 3234846381 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 6469692763) ^ 2156564254 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 6469692763) ^ 497668674 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 6469692763) ^ 6052098 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 6469692763) ^ 83382 ≠ 1
      reduce_mod_char; decide

private theorem prime_7512646711 : Nat.Prime 7512646711 := by
  apply certify 7512646711 13 [2, 3, 5, 250421557]
  · decide
  · change (13 : ZMod 7512646711) ^ 7512646710 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (13 : ZMod 7512646711) ^ 3756323355 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (13 : ZMod 7512646711) ^ 2504215570 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (13 : ZMod 7512646711) ^ 1502529342 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_250421557, ?_⟩
      change (13 : ZMod 7512646711) ^ 30 ≠ 1
      reduce_mod_char; decide

private theorem prime_200560489879 : Nat.Prime 200560489879 := by
  apply certify 200560489879 3 [2, 3, 7, 7, 4999, 136463]
  · decide
  · change (3 : ZMod 200560489879) ^ 200560489878 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 200560489879) ^ 100280244939 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 200560489879) ^ 66853496626 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 200560489879) ^ 28651498554 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 200560489879) ^ 40120122 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_136463, ?_⟩
      change (3 : ZMod 200560489879) ^ 1469706 ≠ 1
      reduce_mod_char; decide

private theorem prime_7858321551080267055878857 : Nat.Prime 7858321551080267055878857 := by
  apply certify 7858321551080267055878857 7 [2, 2, 2, 3, 13, 138571, 24194123, 7512646711]
  · decide
  · change (7 : ZMod 7858321551080267055878857) ^ 7858321551080267055878856 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (7 : ZMod 7858321551080267055878857) ^ 3929160775540133527939428 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (7 : ZMod 7858321551080267055878857) ^ 2619440517026755685292952 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (7 : ZMod 7858321551080267055878857) ^ 604486273160020542759912 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_138571, ?_⟩
      change (7 : ZMod 7858321551080267055878857) ^ 56709712357421589336 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_24194123, ?_⟩
      change (7 : ZMod 7858321551080267055878857) ^ 324802909825674072 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_7512646711, ?_⟩
      change (7 : ZMod 7858321551080267055878857) ^ 1046012391288696 ≠ 1
      reduce_mod_char; decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem initial_range (prime : ℕ) (hp : prime.Prime) (hstart : 7 ≤ prime)
    (hbound : prime ≤ 1024) : ∃ index other : ℕ, other.Prime ∧ primorial index = prime + other := by
  have chart : ∀ prime : Fin 1025, prime.val.Prime → 7 ≤ prime.val →
      (30 - prime.val).Prime ∨ (210 - prime.val).Prime ∨ (2310 - prime.val).Prime ∨ (30030 - prime.val).Prime ∨ (510510 - prime.val).Prime ∨ prime.val = 233 ∨ prime.val = 251 ∨ prime.val = 349 ∨ prime.val = 467 ∨ prime.val = 491 ∨ prime.val = 541 ∨ prime.val = 659 ∨ prime.val = 661 ∨ prime.val = 797 ∨ prime.val = 853 ∨ prime.val = 977 := by
    simp only [Nat.prime_def_minFac]
    decide +kernel
  have hit := chart ⟨prime, by omega⟩ hp hstart
  change (30 - prime).Prime ∨ (210 - prime).Prime ∨ (2310 - prime).Prime ∨ (30030 - prime).Prime ∨ (510510 - prime).Prime ∨ prime = 233 ∨ prime = 251 ∨ prime = 349 ∨ prime = 467 ∨ prime = 491 ∨ prime = 541 ∨ prime = 659 ∨ prime = 661 ∨ prime = 797 ∨ prime = 853 ∨ prime = 977 at hit
  rcases hit with hit | hit | hit | hit | hit | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact represent 5 prime hit
  · exact represent 7 prime hit
  · exact represent 11 prime hit
  · exact represent 13 prime hit
  · exact represent 17 prime hit
  · exact represent 67 233 prime_7858321551080267055878857
  · exact represent 31 251 prime_200560489879
  · exact represent 19 349 prime_9699341
  · exact represent 29 467 prime_6469692763
  · exact represent 19 491 prime_9699199
  · exact represent 19 541 prime_9699149
  · exact represent 29 659 prime_6469692571
  · exact represent 23 661 prime_223092209
  · exact represent 23 797 prime_223092073
  · exact represent 23 853 prime_223092017
  · exact represent 19 977 prime_9698713

set_option maxRecDepth 12000 in
theorem first_index_233 : (primorial 67 - 233).Prime ∧
    ∀ index < 67, ¬ (primorial index - 233).Prime := by
  refine ⟨prime_7858321551080267055878857, ?_⟩
  have table : ∀ index : Fin 67, primorial index.val ≤ 233 ∨
      [31,83,71,521,139,463,37,73,167,14221,4021,503,33711781].any (fun factor =>
        1 < factor && factor < primorial index.val - 233 && (primorial index.val - 233) % factor == 0) := by
    decide +kernel
  intro index before prime
  have row := table ⟨index, before⟩
  rcases row with small | divisor
  · have : primorial index - 233 = 0 := Nat.sub_eq_zero_of_le small
    exact prime.ne_zero this
  · obtain ⟨factor, _, hit⟩ := List.any_eq_true.mp divisor
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
    have hd := Nat.dvd_of_mod_eq_zero hit.2
    rcases prime.eq_one_or_self_of_dvd factor hd with one | self <;> omega

set_option maxRecDepth 12000 in
theorem first_unit_cases {prime index : ℕ} (hp : prime.Prime) (large : 1024 < prime)
    (early : index < 41) (gap : primorial index = prime + 1) :
    ∃ base other : ℕ, other.Prime ∧ primorial base = prime + other := by
  have table : ∀ step : Fin 41, primorial step.val ≤ 1025 ∨ primorial step.val = 2310 ∨
      primorial step.val = 30030 ∨ [61,53,37,79,228737,229].any (fun factor =>
        1 < factor && factor < primorial step.val - 1 && (primorial step.val - 1) % factor == 0) := by
    decide +kernel
  rcases table ⟨index, early⟩ with small | atEleven | atThirteen | divisor
  · change primorial index ≤ 1025 at small; omega
  · change primorial index = 2310 at atEleven
    have value : prime = 2309 := by omega
    subst prime
    exact represent 23 2309 prime_223090561
  · change primorial index = 30030 at atThirteen
    have value : prime = 30029 := by omega
    subst prime
    exact represent 19 30029 prime_9669661
  · obtain ⟨factor, _, hit⟩ := List.any_eq_true.mp divisor
    change (decide (1 < factor) && decide (factor < primorial index - 1) && ((primorial index - 1) % factor == 0)) = true at hit
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, gap, Nat.add_sub_cancel] at hit
    rcases hp.eq_one_or_self_of_dvd factor (Nat.dvd_of_mod_eq_zero hit.2) with one | self <;> omega

end Certificates

private theorem primorial_step (index : ℕ) : primorial (index + 1) =
    primorial index * (if (index + 1).Prime then index + 1 else 1) := by
  simp only [primorial, Finset.prod_filter, Finset.prod_range_succ]

theorem witness_index_lt {prime index other : ℕ} (hp : prime.Prime) (hseven : 7 ≤ prime)
    (hq : other.Prime) (equation : primorial index = prime + other) : index < prime := by
  by_contra! large
  have hd : prime ∣ other := by
    have hd := hp.dvd_primorial_iff.mpr large
    rw [equation] at hd
    exact (Nat.dvd_add_iff_right (dvd_refl prime)).mpr hd
  have eq := (hq.eq_one_or_self_of_dvd prime hd).resolve_left hp.ne_one
  have three : 3 ∣ primorial index := Nat.prime_three.dvd_primorial_iff.mpr (by omega)
  rw [equation, ← eq, ← two_mul] at three
  rcases Nat.prime_three.dvd_mul.mp three with bad | bad
  · exact (by decide : ¬ (3 ∣ 2)) bad
  · rcases hp.eq_one_or_self_of_dvd 3 bad with absurd | equal <;> omega

theorem gap_factor_gt {prime index factor : ℕ} (hp : prime.Prime) (before : index < prime)
    (crossed : prime ≤ primorial index) (hf : factor.Prime)
    (divides : factor ∣ primorial index - prime) : index < factor := by
  by_contra! small
  have hd := hf.dvd_primorial_iff.mpr small
  have back : factor ∣ prime := (Nat.dvd_sub_iff_right crossed hd).mp divides
  rcases hp.eq_one_or_self_of_dvd factor back with one | equal
  · exact hf.ne_one one
  · omega

theorem short_gap_prime {prime index : ℕ} (hp : prime.Prime) (before : index < prime)
    (notOne : 1 < primorial index - prime) (short : primorial index - prime < (index + 1) ^ 2) :
    (primorial index - prime).Prime := by
  by_contra composite
  have large := gap_factor_gt hp before (by omega) (Nat.minFac_prime (by omega : primorial index - prime ≠ 1))
    (Nat.minFac_dvd (primorial index - prime))
  have lower := Nat.pow_le_pow_left (by omega : index + 1 ≤ (primorial index - prime).minFac) 2
  exact (not_lt_of_ge (lower.trans (Nat.minFac_sq_le_self (by omega) composite))) short

theorem exact_sieve {prime : ℕ} (hp : prime.Prime) (seven : 7 ≤ prime) :
    (∃ index other : ℕ, other.Prime ∧ primorial index = prime + other) ↔
    ∃ index < prime, prime + 1 < primorial index ∧
      ∀ factor : ℕ, factor.Prime → index < factor → factor ^ 2 ≤ primorial index - prime →
        ¬ factor ∣ primorial index - prime := by
  constructor
  · rintro ⟨index, other, hq, sum⟩
    refine ⟨index, witness_index_lt hp seven hq sum, by have := hq.two_le; omega, ?_⟩
    have gap : primorial index - prime = other := by omega
    rw [gap]
    intro factor hf _ lower divides
    have same := (hq.eq_one_or_self_of_dvd factor divides).resolve_left hf.ne_one
    subst factor
    have := hq.two_le
    nlinarith
  · rintro ⟨index, before, crossed, sieve⟩
    apply represent index prime
    by_contra composite
    let gap := primorial index - prime
    have positive : 1 < gap := by dsimp [gap]; omega
    have hf := Nat.minFac_prime (ne_of_gt positive)
    have hd := Nat.minFac_dvd gap
    exact sieve gap.minFac hf (gap_factor_gt hp before (by omega) hf hd)
      (Nat.minFac_sq_le_self (by omega : 0 < gap) composite) hd

theorem consecutive_coprime {prime prior : ℕ} (hp : prime.Prime) (newPrime : (prior + 1).Prime)
    (before : prior + 1 < prime) (crossed : prime ≤ primorial prior) :
    (primorial prior - prime).Coprime (primorial (prior + 1) - prime) := by
  by_contra notCoprime
  obtain ⟨factor, hf, first, second⟩ := Nat.Prime.not_coprime_iff_dvd.mp notCoprime
  have increases := primorial_mono (Nat.le_succ prior)
  have large := gap_factor_gt hp before (crossed.trans increases) hf second
  have delta : (primorial (prior + 1) - prime) - (primorial prior - prime) = primorial prior * prior := by
    rw [primorial_step, if_pos newPrime, Nat.mul_add, Nat.mul_one]
    omega
  have diff := Nat.dvd_sub second first
  rw [delta] at diff
  rcases hf.dvd_mul.mp diff with old | multiplier
  · have := hf.dvd_primorial_iff.mp old; omega
  · have := Nat.le_of_dvd (by have := newPrime.two_le; omega : 0 < prior) multiplier; omega

private theorem two_crossings (prime : ℕ) (large : 1024 < prime) :
    ∃ late : ℕ, late.Prime ∧ late < prime ∧ prime < primorial (late - 1) := by
  obtain ⟨early, he, earlyLow, earlyHigh⟩ := Nat.exists_prime_lt_and_le_two_mul (prime / 6) (by omega)
  obtain ⟨late, hl, lateLow, lateHigh⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * (prime / 6)) (by omega)
  have six : 6 ∣ primorial (late - 1) :=
    (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
      (Nat.prime_two.dvd_primorial_iff.mpr (by omega)) (Nat.prime_three.dvd_primorial_iff.mpr (by omega))
  have divides := he.dvd_primorial_iff.mpr (by omega : early ≤ late - 1)
  have hc : early.Coprime 6 := he.coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 6) h; omega
  have lower := Nat.le_of_dvd (primorial_pos (late - 1)) (hc.symm.mul_dvd_of_dvd_of_dvd six divides)
  exact ⟨late, hl, by omega, by omega⟩

private theorem plateau {first last : ℕ} (order : first ≤ last)
    (empty : ∀ step, first < step → step ≤ last → ¬ step.Prime) : primorial last = primorial first := by
  induction last, order using Nat.le_induction with
  | base => rfl
  | succ last order induct =>
    rw [primorial_step, if_neg (empty _ (by omega) le_rfl), mul_one]
    exact induct fun step low high => empty step low (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_mse_4745174.main := by
  intro unitCase compositeCase prime hp seven
  by_cases small : prime ≤ 1024
  · exact initial_range prime hp seven small
  obtain ⟨late, hl, lateBelow, lateCross⟩ := two_crossings prime (by omega)
  have existsFirst : ∃ index, prime < primorial index := ⟨late - 1, lateCross⟩
  let first := Nat.find existsFirst
  have crosses : prime < primorial first := Nat.find_spec existsFirst
  have firstBelow : first ≤ late - 1 := Nat.find_min' existsFirst lateCross
  have firstPos : 0 < first := by
    by_contra! h
    have eq : first = 0 := by omega
    rw [eq, primorial_zero] at crosses; omega
  have predFirst : primorial (first - 1) ≤ prime := le_of_not_gt (Nat.find_min existsFirst (by omega : first - 1 < first))
  have firstPrime : first.Prime := by
    by_contra no
    have step := primorial_step (first - 1)
    rw [Nat.sub_add_cancel firstPos, if_neg no, mul_one] at step
    omega
  have existsSecond : ∃ index, first < index ∧ index.Prime := ⟨late, by have := hl.two_le; omega, hl⟩
  let second := Nat.find existsSecond
  obtain ⟨after, hs⟩ : first < second ∧ second.Prime := Nat.find_spec existsSecond
  have secondBound : second ≤ late := Nat.find_min' existsSecond ⟨by have := hl.two_le; omega, hl⟩
  have before : second < prime := by omega
  have secondPred := plateau (by omega : first ≤ second - 1) fun step low high hprime =>
    Nat.find_min existsSecond (by omega : step < second) ⟨low, hprime⟩
  have secondEq := primorial_step (second - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ second), if_pos hs, secondPred] at secondEq
  have laterLarge : 1 < primorial second - prime := by
    have twice := Nat.mul_le_mul_left (primorial first) hs.two_le
    omega
  by_cases left : (primorial first - prime).Prime
  · exact represent first prime left
  by_cases right : (primorial second - prime).Prime
  · exact represent second prime right
  have rightRough := gap_factor_gt hp before (by omega) (Nat.minFac_prime (by omega : primorial second - prime ≠ 1))
    (Nat.minFac_dvd (primorial second - prime))
  have rightSquare := Nat.minFac_sq_le_self (by omega) right
  by_cases unit : primorial first = prime + 1
  · by_cases early : first < 41
    · exact first_unit_cases hp (by omega) early unit
    obtain ⟨index, _, _, hit⟩ := unitCase prime first second hp (by omega) firstPrime hs (by omega) after before predFirst secondPred unit rightRough rightSquare
    exact represent index prime hit
  · have firstLarge : 1 < primorial first - prime := by omega
    have rough := gap_factor_gt hp (after.trans before) crosses.le (Nat.minFac_prime (by omega : primorial first - prime ≠ 1))
      (Nat.minFac_dvd (primorial first - prime))
    have hc := consecutive_coprime (prior := second - 1) hp (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ second)])
      (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ second)]) (secondPred.symm ▸ crosses.le)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ second), secondPred] at hc
    obtain ⟨index, _, _, hit⟩ := compositeCase prime first second hp (by omega) firstPrime hs after before predFirst secondPred firstLarge rough
      (Nat.minFac_sq_le_self (by omega) left) rightRough rightSquare hc
    exact represent index prime hit

end OMA.R_mse_4745174_R1
