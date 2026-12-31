import OMAReductions.R_oeis_a238878_R1

-- Reduction oeis-a238878.R1.H2.R1 of step oeis-a238878.R1.H2
-- Credit: @MonMothma1ABY

-- Rows 51 through 400 are certified below. For larger rows the first
-- hypothesis counts candidates after sieving both values. The other two
-- bound losses using one factorization at a time. Neither loss estimate
-- requires identifying a pair of primes among the two output values.
-- The bounds leave at least one twentieth of the candidates, hence at
-- least two distinct indices. All three estimates remain to be proved.

namespace OMA.R_oeis_a238878_R1_H2_R1

open OMA.S_oeis_a238878

-- At least 21 indices survive two small-prime sieves. The cutoffs differ
-- because the second argument can be as large as the square of the first range.
def H1 : Prop := ∀ n : ℕ, 400 < n →
  let f := fun j : ℕ => pr (pr j) - pr j + 1
  21 ≤ Set.ncard {k : ℕ | 0 < k ∧ k ≤ n ∧
      f k ^ 10 < (f k).minFac ^ 21 ∧ f (k*n) ^ 5 < (f (k*n)).minFac ^ 21}

-- Count products of two close primes in the first coordinate. Squares are included.
def H2 : Prop := ∀ n : ℕ, 400 < n →
  let f := fun j : ℕ => pr (pr j) - pr j + 1
  5 * Set.ncard {t : ℕ × ℕ | t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧
      t.2 ^ 10 < t.1 ^ 11 ∧ ∃ k ∈ Set.Icc 1 n,
        t.1 * t.2 = f k ∧ f (k*n) ^ 5 < (f (k*n)).minFac ^ 21} ≤
    Set.ncard {k : ℕ | 0 < k ∧ k ≤ n ∧
      f k ^ 10 < (f k).minFac ^ 21 ∧ f (k*n) ^ 5 < (f (k*n)).minFac ^ 21}

-- Count products by the least prime divisor and its remaining rough cofactor.
def H3 : Prop := ∀ n : ℕ, 400 < n →
  let f := fun j : ℕ => pr (pr j) - pr j + 1
  4 * Set.ncard {t : ℕ × ℕ | t.1.Prime ∧ 2 ≤ t.2 ∧ t.1 ≤ t.2.minFac ∧
      t.2 ^ 5 < t.1 ^ 16 ∧ ∃ k ∈ Set.Icc 1 n,
        t.1 * t.2 = f (k*n) ∧ f k ^ 10 < (f k).minFac ^ 21} ≤
    3 * Set.ncard {k : ℕ | 0 < k ∧ k ≤ n ∧
      f k ^ 10 < (f k).minFac ^ 21 ∧ f (k*n) ^ 5 < (f (k*n)).minFac ^ 21}

-- The counts on the left in H2 and H3 are counts of factor pairs.
-- Strict growth ensures that assigning a product to an index loses no multiplicity.
lemma pr_gt (j : ℕ) : j < pr j := by
  unfold pr
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).add_le_nat (j-1) 0
  have h₀ := (Nat.prime_nth_prime 0).two_le
  simp only [Nat.add_zero] at h
  change j-1 + Nat.nth Nat.Prime 0 ≤ Nat.nth Nat.Prime (j-1) at h
  omega


lemma pr_lt {i j : ℕ} (hi : 0 < i) (h : i < j) : pr i < pr j :=
  (Nat.nth_strictMono (p:=Nat.Prime) Nat.infinite_setOfPred_prime)
    (show i-1 < j-1 by omega)

lemma rank_growth :
    StrictMono (fun u : ℕ => pr (u+2) - (u+2) + 1) := by
  apply strictMono_nat_of_lt_succ
  intro u
  have h₁ := pr_gt (u+2)
  have h₂ := pr_lt (i:=u+2) (j:=u+1+2) (by omega) (by omega)
  have hx : (pr (u+2)).Prime := Nat.prime_nth_prime _
  have hy : (pr (u+1+2)).Prime := Nat.prime_nth_prime _
  obtain ⟨s,hs⟩ := hx.odd_of_ne_two (by omega)
  obtain ⟨t,ht⟩ := hy.odd_of_ne_two (by omega)
  omega

lemma index_injective {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (he : pr (pr i) - pr i + 1 = pr (pr j) - pr j + 1) : i = j := by
  have hx := pr_gt i
  have hy := pr_gt j
  have h : pr i - 2 = pr j - 2 := by
    apply rank_growth.injective
    dsimp
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ pr i),Nat.sub_add_cancel (by omega : 2 ≤ pr j)]
  rcases lt_trichotomy i j with hh|hh|hh
  · have := pr_lt hi hh
    omega
  · exact hh
  · have := pr_lt hj hh
    omega

lemma factor_count {n : ℕ} (s : Set ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f s)
    (T : Set (ℕ × ℕ)) (hT : ∀ t ∈ T, 0 < t.1 ∧ 0 < t.2 ∧
      ∃ j ∈ Set.Icc 1 n, t.1*t.2 = f j)
    (ht : ∀ j ∈ s, ¬ (f j).Prime → ∃ t ∈ T, t.1*t.2 = f j) :
    Set.ncard {j | j ∈ s ∧ ¬ (f j).Prime} ≤ T.ncard := by
  have hfin : T.Finite := by
    have hd : (⋃ j ∈ Set.Icc 1 n, Set.Iic (f j) ×ˢ Set.Iic (f j)).Finite :=
      (Set.finite_Icc 1 n).biUnion fun j _ => (Set.finite_Iic _).prod (Set.finite_Iic _)
    apply hd.subset
    intro t h
    obtain ⟨ha,hb,j,hj,he⟩ := hT t h
    refine Set.mem_biUnion hj ?_
    exact ⟨Nat.le_of_dvd (he ▸ Nat.mul_pos ha hb) (dvd_of_mul_right_eq t.2 he),
      Nat.le_of_dvd (he ▸ Nat.mul_pos ha hb) (dvd_of_mul_left_eq t.1 he)⟩
  let bad := {j | j ∈ s ∧ ¬ (f j).Prime}
  have hinj : Set.InjOn f bad := hf.mono (fun _ h => h.1)
  have inc : f '' bad ⊆ (fun t : ℕ × ℕ => t.1*t.2) '' T := by
    rintro _ ⟨j,hj,rfl⟩
    exact ht j hj.1 hj.2
  rw [← hinj.ncard_image]
  exact (Set.ncard_le_ncard inc (hfin.image _)).trans (Set.ncard_image_le hfin)

lemma factor_form {x : ℕ} (hx : 1 < x) (h : ¬ x.Prime) :
    ∃ p q : ℕ, p = x.minFac ∧ p.Prime ∧ p ≤ q ∧ p ≤ q.minFac ∧ p*q = x := by
  let p := x.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q,hq⟩ := Nat.minFac_dvd x
  change x = p*q at hq
  have hpq : p ≤ q := by
    have hle : p^2 ≤ x := Nat.minFac_sq_le_self (by omega) h
    rw [pow_two,hq] at hle
    exact Nat.le_of_mul_le_mul_left hle hp.pos
  have hq2 := hp.two_le.trans hpq
  have hd : q.minFac ∣ x := (Nat.minFac_dvd q).trans (dvd_of_mul_left_eq p hq.symm)
  exact ⟨p,q,rfl,hp,hpq,Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : q ≠ 1)).two_le hd,hq.symm⟩

lemma left_factor {x : ℕ} (hx : 1 < x) (h : ¬ x.Prime) (hr : x^10 < x.minFac^21) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q^10 < p^11 ∧ p*q = x := by
  obtain ⟨p,q,hp,hpp,hpq,hm,he⟩ := factor_form hx h
  have hband : q^10 < p^11 := by
    rw [← hp, ← he, mul_pow, show (21:ℕ) = 10+11 by rfl,pow_add] at hr
    exact Nat.lt_of_mul_lt_mul_left hr
  refine ⟨p,q,hpp,?_,hpq,hband,he⟩
  by_contra hq
  have hle : p^2 ≤ q := (Nat.pow_le_pow_left hm 2).trans
    (Nat.minFac_sq_le_self (hpp.pos.trans_le hpq) hq)
  have hge : p^11 ≤ (p^2)^10 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hpp.pos (by decide)
  exact (not_lt_of_ge (hge.trans (Nat.pow_le_pow_left hle 10))) hband

lemma right_factor {y : ℕ} (hy : 1 < y) (h : ¬ y.Prime) (hr : y^5 < y.minFac^21) :
    ∃ p q : ℕ, p.Prime ∧ 2 ≤ q ∧ p ≤ q.minFac ∧ q^5 < p^16 ∧ p*q = y := by
  obtain ⟨p,q,hp,hpp,hpq,hm,he⟩ := factor_form hy h
  refine ⟨p,q,hpp,hpp.two_le.trans hpq,hm,?_,he⟩
  rw [← hp, ← he, mul_pow, show (21:ℕ) = 5+16 by rfl,pow_add] at hr
  exact Nat.lt_of_mul_lt_mul_left hr

-- The two losses can overlap. Their sum is at most 19/20 of the survivors.
-- With 21 survivors the lower bound on the number of hits is strictly above one.
lemma two_large (h₁ : H1) (h₂ : H2) (h₃ : H3) {n : ℕ} (hn : 400 < n) :
    2 ≤ a n := by
  let f := fun j : ℕ => pr (pr j) - pr j + 1
  let s : Set ℕ := {k : ℕ | 0 < k ∧ k ≤ n ∧
      f k ^ 10 < (f k).minFac ^ 21 ∧ f (k*n) ^ 5 < (f (k*n)).minFac ^ 21}
  let l : Set (ℕ × ℕ) := {t : ℕ × ℕ | t.1.Prime ∧ t.2.Prime ∧ t.1 ≤ t.2 ∧
      t.2 ^ 10 < t.1 ^ 11 ∧ ∃ k ∈ Set.Icc 1 n,
        t.1 * t.2 = f k ∧ f (k*n) ^ 5 < (f (k*n)).minFac ^ 21}
  let r : Set (ℕ × ℕ) := {t : ℕ × ℕ | t.1.Prime ∧ 2 ≤ t.2 ∧ t.1 ≤ t.2.minFac ∧
      t.2 ^ 5 < t.1 ^ 16 ∧ ∃ k ∈ Set.Icc 1 n,
        t.1 * t.2 = f (k*n) ∧ f k ^ 10 < (f k).minFac ^ 21}
  have count : 21 ≤ s.ncard := h₁ n hn
  have left : 5 * l.ncard ≤ s.ncard := h₂ n hn
  have right : 4 * r.ncard ≤ 3 * s.ncard := h₃ n hn
  have big (j : ℕ) : 1 < f j := by
    have := pr_gt (pr j)
    unfold f
    omega
  let missL := {k | k ∈ s ∧ ¬ (f k).Prime}
  let missR := {k | k ∈ s ∧ ¬ (f (k*n)).Prime}
  have lb : missL.ncard ≤ l.ncard := by
    apply factor_count (n:=n) s f _ l
    · rintro t ⟨hp,hq,_,_,k,hk,he,_⟩
      exact ⟨hp.pos,hq.pos,k,hk,he⟩
    · rintro k ⟨hk,hkn,hx,hy⟩ h
      obtain ⟨p,q,hp,hq,hpq,hband,he⟩ := left_factor (big _) h hx
      exact ⟨(p,q),⟨hp,hq,hpq,hband,k,⟨hk,hkn⟩,he,hy⟩,he⟩
    · exact fun _ hi _ hj => index_injective hi.1 hj.1
  have rb : missR.ncard ≤ r.ncard := by
    apply factor_count (n:=n) s (fun k => f (k*n)) _ r
    · rintro t ⟨hp,hq,_,_,k,hk,he,_⟩
      exact ⟨hp.pos,by omega,k,hk,he⟩
    · rintro k ⟨hk,hkn,hx,hy⟩ h
      obtain ⟨p,q,hp,hq,hpq,hband,he⟩ := right_factor (big _) h hy
      exact ⟨(p,q),⟨hp,hq,hpq,hband,k,⟨hk,hkn⟩,he,hx⟩,he⟩
    · have hn' : 0 < n := by omega
      exact fun _ hi _ hj he => Nat.eq_of_mul_eq_mul_right hn'
        (index_injective (Nat.mul_pos hi.1 hn') (Nat.mul_pos hj.1 hn') he)
  have hs : s.Finite := (Set.finite_Icc 1 n).subset (fun _ h => ⟨h.1,h.2.1⟩)
  have hfl : missL.Finite := hs.subset (fun _ h => h.1)
  have hfr : missR.Finite := hs.subset (fun _ h => h.1)
  have hf : {k : ℕ | P n k}.Finite :=
    (Set.finite_Icc 1 n).subset (fun _ h => ⟨h.1,h.2.1⟩)
  have sub : s ⊆ {k | P n k} ∪ missL ∪ missR := by
    intro k hk
    by_cases h : (f k).Prime
    · by_cases h' : (f (k*n)).Prime
      · exact .inl (.inl ⟨hk.1,hk.2.1,h,h'⟩)
      · exact .inr ⟨hk,h'⟩
    · exact .inl (.inr ⟨hk,h⟩)
  have hsum : s.ncard ≤ a n + missL.ncard + missR.ncard :=
    (Set.ncard_le_ncard sub ((hf.union hfl).union hfr)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
  omega

-- Finite range. Check selected prime ranks with masks in adjacent intervals.

lemma pr_of_count {j r : ℕ} (hr : r.Prime) (hc : Nat.count Nat.Prime r = j-1) :
    pr j = r := by
  unfold pr
  rw [← hc]
  exact Nat.nth_count hr

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e41230bdab31523d3761d2a60754637e3702a51d/proofs/OeisA238902.conjecture_1.R3.H1.R1.H1.R1.H1.lean#L49-L60 (via LTS Wiki)
lemma geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    have hsm := congrArg (fun z : ℤ => (q : ℤ) * z) hs
    nlinarith only [hsm]
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e41230bdab31523d3761d2a60754637e3702a51d/proofs/OeisA238902.conjecture_1.R3.H1.R1.H1.R1.H1.lean#L62-L75 (via LTS Wiki)
lemma stripe {d : ℕ} (hd : 0 < d) (L i : ℕ) (hi : i < d * L) :
    (((2^d)^L - 1) / (2^d - 1)).testBit i = true ↔ d ∣ i := by
  induction L generalizing i with
  | zero => simp at hi
  | succ L ih =>
    have h : 2 ≤ 2^d := (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) hd)
    rw [geo_succ h, Nat.testBit_two_pow_mul_add _ (show 1 < 2^d by omega)]
    rw [Nat.mul_succ] at hi
    split_ifs with hs
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e.symm ▸ dvd_zero d, fun dv => Nat.eq_zero_of_dvd_of_lt dv hs⟩
    · rw [ih _ (by omega)]
      exact ⟨fun dv => by simpa [Nat.sub_add_cancel (by omega : d ≤ i)] using Nat.dvd_add dv (dvd_refl d),
         fun dv => Nat.dvd_sub dv (dvd_refl d)⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e41230bdab31523d3761d2a60754637e3702a51d/proofs/OeisA238902.conjecture_1.R3.H1.R1.H1.R1.H1.lean#L78-L123 (via LTS Wiki)
lemma bit_sieve (N : ℕ) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d)
    {i : ℕ} (hi : i < N) :
    (ds.foldl (fun B d =>
      let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^N-1) ^^^ 3)).testBit i = true ↔ i.Prime := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d) (B : ℕ) :
      (l.foldl (fun B d =>
        let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
        B ^^^ (B &&& M)) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ l, ¬ (2*d ≤ i ∧ d ∣ i) := by
    induction l generalizing B with
    | nil => simp
    | cons d l ih =>
      have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (hl d List.mem_cons_self)
      have bound := Nat.lt_mul_div_succ N hd
      have hm : ((((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)).testBit i = true ↔
          2*d ≤ i ∧ d ∣ i := by
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, stripe hd _ _ (by omega)]
        have dv : d ∣ 2*d := dvd_mul_left _ _
        exact ⟨fun ⟨a,b⟩ => ⟨a, by simpa [Nat.sub_add_cancel a] using Nat.dvd_add b dv⟩,
          fun ⟨a,b⟩ => ⟨a, Nat.dvd_sub b dv⟩⟩
      rw [List.foldl_cons, ih (fun e he => hl e (List.mem_cons_of_mem d he)),
        List.forall_mem_cons, ← hm, Nat.testBit_xor, Nat.testBit_land]
      cases B.testBit i <;> simp
      grind
  rw [aux ds hds]
  have hinit : ((2^N-1) ^^^ 3).testBit i = true ↔ 2 ≤ i := by
    rw [show (3:ℕ) = 2^2-1 by decide, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_xor, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega
  rw [hinit]
  constructor
  · rintro ⟨h2, hn⟩
    by_contra hc
    have hp := Nat.minFac_prime (show i ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < i by omega) hc
    rw [sq] at hs
    exact hn _ (hall _ hp (hs.trans_lt hi))
      ⟨(Nat.mul_le_mul_right _ hp.two_le).trans hs, Nat.minFac_dvd i⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h, dv⟩
    have := hds d hd
    rcases hp.eq_one_or_self_of_dvd d dv with e | e <;> omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e41230bdab31523d3761d2a60754637e3702a51d/proofs/OeisA238902.conjecture_1.R3.H1.R1.H1.R1.H1.lean#L128-L156 (via LTS Wiki)
lemma column (L : ℕ) (hl : L < 65535) (x : ℕ) :
    (x &&& (((2^16)^L - 1) / (2^16 - 1))) % 65535 =
      Nat.count (fun i => x.testBit (16*i) = true) L := by
  induction L generalizing x with
  | zero => simp
  | succ L ih =>
    have step : x &&& (((2^16)^(L+1) - 1) / (2^16 - 1)) =
        2^16 * ((x / 2^16) &&& (((2^16)^L - 1) / (2^16 - 1))) + x%2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [geo_succ (by decide : 2 ≤ (2:ℕ)^16), Nat.testBit_land,
        Nat.testBit_two_pow_mul_add _ (by decide : 1 < 2^16),
        Nat.testBit_two_pow_mul_add _ (show x%2 < 2^16 by omega)]
      split_ifs with h
      · by_cases hi : i = 0
        · subst i
          simp [Nat.testBit_zero]
        · have hz : Nat.testBit 1 i = false := Bool.eq_false_iff.mpr
            (fun ht => hi (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht))
          rw [hz, Bool.and_false]
          rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e, hz]
      · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
    rw [step, Nat.count_succ']
    simp only [Nat.mul_succ, Nat.add_comm (16 * _ : ℕ) 16]
    have h := ih (by omega) (x / 2^16)
    simp only [Nat.testBit_div_two_pow, Nat.add_comm (16 * _ : ℕ) 16] at h
    have hc := Nat.count_le (n := L) (fun i => x.testBit (16 + 16*i) = true)
    simp only [Nat.mul_zero, Nat.testBit_zero, decide_eq_true_iff]
    rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp only [e, ↓reduceIte, zero_ne_one] <;> omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e41230bdab31523d3761d2a60754637e3702a51d/proofs/OeisA238902.conjecture_1.R3.H1.R1.H1.R1.H1.lean#L158-L176 (via LTS Wiki)
lemma columns (x L : ℕ) (hl : L < 65535) :
    (((List.range 16).map (fun r => ((x >>> r) &&& (((2^16)^L - 1) / (2^16 - 1))) % 65535))).sum =
      Nat.count (fun i => x.testBit i = true) (16*L) := by
  simp only [column L hl, Nat.testBit_shiftRight]
  have aux (n : ℕ) :
      ((List.range n).map (fun r => Nat.count (fun i => x.testBit (r + 16*i) = true) L)).sum =
        ∑ r ∈ range n, Nat.count (fun i => x.testBit (r + 16*i) = true) L := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  rw [aux]
  clear aux hl
  induction L with
  | zero => simp
  | succ L ih =>
    simp only [Nat.count_succ (fun i => x.testBit (_ + 16*i) = true) L, sum_add_distrib, ih]
    rw [Nat.mul_succ, Nat.count_add, Nat.count_eq_card_filter_range _ 16, sum_boole, Nat.cast_id]
    congr 2
    exact filter_congr fun i _ => by rw [Nat.add_comm i]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e41230bdab31523d3761d2a60754637e3702a51d/proofs/OeisA238902.conjecture_1.R3.H1.R1.H1.R1.H1.lean#L179-L200 (via LTS Wiki)
lemma count_bits {lo N B : ℕ} (hb : ∀ i < N, B.testBit i = true ↔ Nat.Prime (lo+i))
    (a b : ℕ) (ha : lo ≤ a) (hab : a ≤ b) (hN : b ≤ lo+N) (hlen : (b-a)/16+1 < 65535) :
    let x := (B >>> (a-lo)) % 2^(b-a)
    let L := (b-a)/16+1
    let mask := ((2^16)^L - 1) / (2^16 - 1)
    Nat.count Nat.Prime b = Nat.count Nat.Prime a +
      ((List.range 16).map (fun r => ((x >>> r) &&& mask) % 65535)).sum := by
  intro x L mask
  unfold mask
  rw [columns x L hlen]
  conv_lhs => rw [← Nat.add_sub_of_le hab, Nat.count_add]
  congr 1
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext i
  simp only [mem_filter, mem_range, x, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Bool.and_eq_true, decide_eq_true_iff]
  unfold L
  by_cases hi : i < b - a
  · rw [hb _ (by omega), show lo + (a-lo+i) = a+i by omega]
    simp [hi, show i < 16 * ((b-a)/16+1) by omega]
  · simp [hi]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e41230bdab31523d3761d2a60754637e3702a51d/proofs/OeisA238902.conjecture_1.R3.H1.R1.H1.R1.H1.lean#L227-L253 (via LTS Wiki)
lemma prime_mask {N D : ℕ} (hN : N ≤ D*D) (hD : D ≤ 65536) :
    let S := (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)
    let ds := (List.range D).filter (fun p => S.testBit p)
    let B := ds.foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^N-1) ^^^ 3)
    ∀ i < N, B.testBit i = true ↔ Nat.Prime (0+i) := by
  intro S ds B
  have sm : ∀ i < D, S.testBit i = true ↔ Nat.Prime i := by
    refine fun i hi => bit_sieve D (List.range' 2 254) ?_ ?_ hi
    · intro p hp h
      have := hp.two_le
      have h' : p < 256 := by nlinarith
      exact List.mem_range'.mpr ⟨p-2, by omega, by omega⟩
    · intro p h
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp h
      omega
  simp only [Nat.zero_add]
  refine fun i hi => bit_sieve N ds ?_ ?_ hi
  · intro p hp h
    have e : p < D := by nlinarith
    exact List.mem_filter.mpr ⟨List.mem_range.mpr e, (sm p e).mpr hp⟩
  · intro p h
    obtain ⟨hh, ht⟩ := List.mem_filter.mp h
    exact ((sm p (List.mem_range.mp hh)).mp ht).two_le

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e41230bdab31523d3761d2a60754637e3702a51d/proofs/OeisA238902.conjecture_1.R3.H1.R1.H1.R1.H1.lean#L258-L296 (via LTS Wiki)
lemma later_sieve {lo S : ℕ} (hlo : 2 ≤ lo) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < lo+S → p ∈ ds)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d < lo) {i : ℕ} (hi : i < S) :
    (ds.foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)
      B ^^^ (B &&& M)) (2^S-1)).testBit i = true ↔ Nat.Prime (lo+i) := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d ∧ d < lo) (B : ℕ) :
      (l.foldl (fun (B d : ℕ) =>
        let M := (((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)
        B ^^^ (B &&& M)) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ l, ¬ d ∣ lo+i := by
    induction l generalizing B with
    | nil => simp
    | cons d l ih =>
      have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (hl d List.mem_cons_self).1
      have bound := Nat.lt_mul_div_succ S hd
      have hm : ((((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)).testBit i = true ↔
          d ∣ lo+i := by
        have h : lo%d+i < d*(S/d+2) := by
          rw [Nat.mul_succ]
          have := Nat.mod_lt lo hd
          omega
        rw [Nat.testBit_shiftRight, stripe hd _ _ h]
        have e : lo+i = lo%d+i+d*(lo/d) := by have := Nat.mod_add_div lo d; omega
        rw [e, Nat.dvd_add_left (dvd_mul_right d (lo/d))]
      rw [List.foldl_cons, ih (fun e he => hl e (List.mem_cons_of_mem d he)),
        List.forall_mem_cons, ← hm, Nat.testBit_xor, Nat.testBit_land]
      cases B.testBit i <;> simp
  rw [aux ds hds, Nat.testBit_two_pow_sub_one, decide_eq_true hi, eq_self, true_and]
  constructor
  · intro hn
    by_contra hc
    have hp := Nat.minFac_prime (show lo+i ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < lo+i by omega) hc
    rw [sq] at hs
    exact hn _ (hall _ hp (hs.trans_lt (by omega))) (Nat.minFac_dvd _)
  · intro hp d hd dv
    have := hds d hd
    rcases hp.eq_one_or_self_of_dvd d dv with e | e <;> omega

-- The first segment crosses out proper multiples. Every later segment starts
-- above all sieving primes, so the shifted periodic masks can be used directly.
lemma segment {lo hi D : ℕ} (hl : lo = 0 ∨ (2 ≤ lo ∧ D ≤ lo))
    (hn : lo ≤ hi) (hN : hi ≤ D*D) (hD : D ≤ 65536) :
    let S := (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)
    let ds := (List.range D).filter (fun p => S.testBit p)
    let B := if lo = 0 then
        ds.foldl (fun (B d : ℕ) =>
          let M := (((2^d)^(hi/d+1) - 1) / (2^d - 1)) <<< (2*d)
          B ^^^ (B &&& M)) ((2^hi-1) ^^^ 3)
      else
        ds.foldl (fun (B d : ℕ) =>
          let M := (((2^d)^((hi-lo)/d+2) - 1) / (2^d - 1)) >>> (lo%d)
          B ^^^ (B &&& M)) (2^(hi-lo)-1)
    ∀ i < hi-lo, B.testBit i = true ↔ Nat.Prime (lo+i) := by
  intro S ds B
  rcases hl with rfl|⟨hl,hld⟩
  · exact prime_mask hN hD
  have sm : ∀ i < D, S.testBit i = true ↔ Nat.Prime i := by
    refine fun i hi => bit_sieve D (List.range' 2 254) ?_ ?_ hi
    · intro p hp h
      have := hp.two_le
      have h' : p < 256 := by nlinarith
      exact List.mem_range'.mpr ⟨p-2, by omega, by omega⟩
    · intro p h
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp h
      omega
  unfold B
  rw [if_neg (by omega : lo ≠ 0)]
  intro i h
  refine later_sieve hl ds ?_ ?_ h
  · intro p hp he
    rw [Nat.add_sub_of_le hn] at he
    have hlt : p < D := by nlinarith
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt,(sm _ hlt).mpr hp⟩
  · intro p hp
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hp
    have hlt := List.mem_range.mp h1
    exact ⟨((sm p hlt).mp h2).two_le,hlt.trans_le hld⟩

-- The fold checks ranks in order, carrying the exact count at the previous
-- endpoint forward and recording the count at the next segment boundary.
lemma verifyRankList {B lo hi stop : ℕ}
    (hb : ∀ i < hi-lo, B.testBit i = true ↔ Nat.Prime (lo+i))
    (a c : ℕ) (ha : Nat.count Nat.Prime a = c) (hla : lo ≤ a)
    (es : List (ℕ × ℕ)) :
    let cnt := fun s t : ℕ =>
      let x := (B >>> (s-lo)) % 2^(t-s)
      let L := (t-s)/16+1
      let bits := ((2^16)^L - 1) / (2^16 - 1)
      ((List.range 16).map (fun r => ((x >>> r) &&& bits) % 65535)).sum
    es.foldr (fun e (f : ℕ → ℕ → Bool) s u =>
      (decide (s ≤ e.2) && decide (e.2 < hi) && decide ((e.2-s)/16+1 < 65535) &&
       decide ((B >>> (e.2-lo))%2 = 1) && decide (e.1 = u + cnt s e.2 + 1)) &&
       f e.2 (e.1-1))
      (fun s u => decide (s ≤ hi) && decide ((hi-s)/16+1 < 65535) &&
          decide (stop = u + cnt s hi)) a c = true →
    Nat.count Nat.Prime hi = stop ∧ ∀ e ∈ es, pr e.1 = e.2 ∧ e.2.Prime := by
  intro cnt h
  induction es generalizing a c with
  | nil =>
    simp only [List.foldr_nil, Bool.and_eq_true, decide_eq_true_iff] at h
    obtain ⟨⟨hh,hs⟩,hst⟩ := h
    refine ⟨?_,by simp⟩
    rw [count_bits hb a hi hla hh (by omega) hs,ha,hst]
  | cons e es ih =>
    obtain ⟨j,y⟩ := e
    simp only [List.foldr_cons, Bool.and_eq_true, decide_eq_true_iff] at h
    obtain ⟨⟨⟨⟨⟨hay,hy⟩,hs⟩,hp⟩,hj⟩,ht⟩ := h
    have hc : Nat.count Nat.Prime y = j-1 := by
      rw [count_bits hb a y hla hay (by omega) hs,ha,hj, Nat.add_sub_cancel]
    have hbit : B.testBit (y-lo) = true := by
      have hzero : (B >>> (y-lo)).testBit 0 = true := by rw [Nat.testBit_zero]; exact decide_eq_true hp
      simpa only [Nat.testBit_shiftRight,Nat.add_zero] using hzero
    have hpy : y.Prime := by
      simpa only [Nat.add_sub_of_le (hla.trans hay)] using (hb (y-lo) (by omega)).mp hbit
    obtain ⟨hcount,hgood⟩ := ih y (j-1) hc (hla.trans hay) ht
    rw [List.forall_mem_cons]
    exact ⟨hcount,⟨pr_of_count hpy hc,hpy⟩,hgood⟩

lemma pair_count {n i j : ℕ} (h : P n i) (h' : P n j) (he : n = 77 ∨ i ≠ j) :
    (if n = 77 then 1 else 2) ≤ a n := by
  have hf : {k : ℕ | P n k}.Finite :=
    (Set.finite_Icc 1 n).subset (fun _ hh => ⟨hh.1,hh.2.1⟩)
  split
  · exact (Set.ncard_pos hf).mpr ⟨i,h⟩
  · rename_i hne
    rw [← Set.ncard_pair (he.resolve_left hne)]
    exact Set.ncard_le_ncard (Set.insert_subset h (Set.singleton_subset_iff.mpr h')) hf

lemma getEntry (T : List (List (ℕ × ℕ)))
    (ht : ∀ es ∈ T, ∀ e ∈ es, pr e.1 = e.2 ∧ e.2.Prime) (i : ℕ) :
    let e := ((T[i / 256]?.getD [])[i % 256]?).getD (3,5)
    pr e.1 = e.2 ∧ e.2.Prime := by
  have hd : pr 3 = 5 ∧ Nat.Prime 5 := ⟨pr_of_count (by decide) (by decide +kernel),by decide⟩
  cases h : T[i / 256]? with
  | none =>
    simp only [Option.getD_none,List.getElem?_nil]
    exact hd
  | some t =>
    simp only [Option.getD_some]
    cases h' : t[i % 256]? with
    | none => exact hd
    | some e => exact ht _ (List.mem_of_getElem? h) e (List.mem_of_getElem? h')

lemma rowList (T : List (List (ℕ × ℕ)))
    (ht : ∀ es ∈ T, ∀ e ∈ es, pr e.1 = e.2 ∧ e.2.Prime)
    (lo size : ℕ)
    (rows : List (ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) :
    let readE := fun i : ℕ => ((T[i / 256]?.getD [])[i % 256]?).getD (3,5)
    let ix := fun v : ℕ × ℕ × ℕ => (readE v.1).1
    let chk := fun v : ℕ × ℕ × ℕ =>
      let e := readE v.1
      let f := readE v.2.1
      let g := readE v.2.2
      decide (e.2 = f.1 ∧ f.2 - e.2 + 1 = g.2)
    let pair := fun (n : ℕ) (u v : ℕ × ℕ × ℕ) =>
      decide (0 < ix u ∧ ix u ≤ n ∧ ix v = ix u * n) && chk u && chk v
    (rows.map Prod.fst == List.range' lo size) = true →
    rows.all (fun (n,x,y,z,w) => pair n x y && pair n z w &&
      decide (n = 77 ∨ ix x ≠ ix z)) = true →
    ∀ n, lo ≤ n → n < lo + size → (if n = 77 then 1 else 2) ≤ a n := by
  intro readE ix chk pair hcover hall
  have valid (v : ℕ × ℕ × ℕ) (h : chk v = true) :
      (pr (pr (ix v)) - pr (ix v) + 1).Prime := by
    change decide ((readE v.1).2 = (readE v.2.1).1 ∧
      (readE v.2.1).2 - (readE v.1).2 + 1 = (readE v.2.2).2) = true at h
    obtain ⟨he,hg⟩ := of_decide_eq_true h
    have sound (i : ℕ) : pr (readE i).1 = (readE i).2 ∧ (readE i).2.Prime := getEntry T ht i
    have ha : pr (ix v) = (readE v.1).2 := (sound _).1
    have hb : pr (readE v.1).2 = (readE v.2.1).2 := he.symm ▸ (sound _).1
    rw [ha,hb,hg]
    exact (sound _).2
  have validP (n : ℕ) (x y : ℕ × ℕ × ℕ) (h : pair n x y = true) : P n (ix x) := by
    simp only [pair,Bool.and_eq_true,decide_eq_true_iff] at h
    obtain ⟨⟨⟨ha,hb,hc⟩,hd⟩,he⟩ := h
    exact ⟨ha,hb,valid x hd, hc ▸ valid y he⟩
  intro n hn hn'
  have hm : n ∈ rows.map Prod.fst := by
    rw [beq_iff_eq.mp hcover]
    exact List.mem_range'.mpr ⟨n-lo,by omega,by omega⟩
  obtain ⟨⟨m,x,y,z,w⟩,hrow,rfl⟩ := List.mem_map.mp hm
  have h := List.all_eq_true.mp hall _ hrow
  simp only [Bool.and_eq_true,decide_eq_true_iff] at h
  exact pair_count (validP m x y h.1.1) (validP m z w h.1.2) h.2


-- The first and second prime ranks, and the prime value of their difference plus one,
-- are checked against the same segmented sieve. Each row refers to these entries by
-- segment number and offset, encoded in base 256.
set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
lemma finiteRows : ∀ n : ℕ, 51 ≤ n → n ≤ 400 →
    (if n = 77 then 1 else 2) ≤ a n := by
  let e0 : List (ℕ × ℕ) :=
    [(1,2),(2,3),(3,5),(4,7),(5,11),(6,13),(7,17),
     (9,23),(10,29),(11,31),(13,41),(14,43),(17,59),(18,61),
     (20,71),(23,83),(24,89),(25,97),(27,103),(29,109),(31,127),
     (34,139),(35,149),(36,151),(40,173),(41,179),(42,181),(43,191),
     (46,199),(47,211),(48,223),(53,241),(58,271),(59,277),(60,281),
     (61,283),(62,293),(63,307),(64,311),(66,317),(68,337),(70,349),
     (71,353),(73,367),(74,373),(83,431),(89,461),(90,463),(94,491),
     (95,499),(100,541),(103,563),(105,571),(109,599),(110,601),(120,659),
     (121,661),(122,673),(127,709),(128,719),(129,727),(132,743),(133,751),
     (134,757),(139,797),(141,811),(143,823),(144,827),(149,859),(151,877),
     (153,883),(155,907),(156,911),(162,953),(164,971),(171,1019),(173,1031),
     (181,1087),(183,1093),(187,1117),(188,1123),(191,1153),(193,1171),(195,1187),
     (197,1201),(199,1217),(202,1231),(206,1277),(208,1283),(211,1297),(221,1381),
     (223,1409),(226,1429),(229,1447),(230,1451),(231,1453),(233,1471),(235,1483),
     (240,1511),(241,1523),(242,1531),(243,1543),(249,1579),(255,1613),(257,1621),
     (268,1721),(269,1723),(271,1741),(272,1747),(273,1753),(275,1777),(276,1783),
     (277,1787),(279,1801),(281,1823),(288,1877),(293,1913),(295,1933),(304,2003),
     (305,2011),(307,2027),(308,2029),(310,2053),(311,2063),(313,2081),(316,2089),
     (317,2099),(318,2111),(328,2203),(329,2207),(333,2239),(337,2269),(339,2281),
     (343,2309),(347,2341)]
  have h0 : Nat.count Nat.Prime 2351 = 348 ∧ ∀ e ∈ e0, pr e.1 = e.2 ∧ e.2.Prime := by
    apply verifyRankList (segment (lo:=0) (hi:=2351) (D:=49)
      (by decide) (by decide) (by decide) (by decide)) 0 0 (Nat.count_zero _) le_rfl e0
    unfold e0
    decide +kernel
  let e1 : List (ℕ × ℕ) :=
    [(349,2351),(351,2371),(352,2377),(353,2381),(367,2477),(369,2521),(371,2539),
     (376,2579),(394,2707),(396,2713),(410,2819),(411,2833),(412,2837),(416,2861),
     (417,2879),(423,2927),(429,2971),(430,2999),(432,3011),(438,3061),(447,3163),
     (458,3251),(459,3253),(463,3299),(464,3301),(469,3329),(470,3331),(471,3343),
     (475,3371),(478,3391),(490,3511),(493,3529),(494,3533),(497,3547),(499,3559),
     (502,3583),(516,3697),(520,3727),(526,3779),(530,3821),(532,3833),(534,3851),
     (537,3877),(538,3881),(540,3907),(541,3911),(542,3917),(552,4003),(556,4021),
     (558,4049),(560,4057),(563,4091),(564,4093),(568,4129),(571,4153),(572,4157),
     (573,4159),(582,4243),(585,4261),(588,4283),(594,4349),(596,4363),(601,4421),
     (604,4447),(605,4451),(612,4513),(618,4561),(621,4591),(623,4603),(630,4657),
     (632,4673),(637,4723),(638,4729),(640,4751),(644,4789),(648,4813),(656,4909),
     (661,4943),(662,4951),(665,4969),(668,4993),(673,5021),(676,5051),(679,5081),
     (690,5179),(694,5227),(706,5333),(709,5381),(714,5413),(716,5419),(719,5441),
     (724,5479),(726,5501),(729,5519),(730,5521),(731,5527),(736,5573),(738,5591),
     (743,5651),(746,5659),(751,5701),(754,5737),(756,5743),(757,5749),(763,5813),
     (764,5821),(772,5867),(776,5897),(782,5981),(784,6007),(786,6029),(790,6053),
     (796,6101),(802,6151),(806,6199),(811,6229),(816,6271),(823,6323),(827,6353),
     (832,6379),(834,6397),(836,6427),(845,6547),(850,6571),(861,6679),(883,6863),
     (885,6871),(907,7057),(908,7069),(911,7109),(915,7151),(939,7393),(953,7523),
     (964,7589),(971,7649)]
  have h1 : Nat.count Nat.Prime 7669 = 971 ∧ ∀ e ∈ e1, pr e.1 = e.2 ∧ e.2.Prime := by
    apply verifyRankList (segment (lo:=2351) (hi:=7669) (D:=88)
      (by decide) (by decide) (by decide) (by decide)) 2351 348 h0.1 le_rfl e1
    unfold e1
    decide +kernel
  let e2 : List (ℕ × ℕ) :=
    [(972,7669),(976,7691),(980,7723),(996,7879),(997,7883),(1000,7919),(1025,8167),
     (1027,8179),(1028,8191),(1029,8209),(1032,8231),(1040,8291),(1059,8467),(1065,8539),
     (1077,8647),(1080,8677),(1092,8753),(1093,8761),(1094,8779),(1096,8803),(1117,8999),
     (1119,9007),(1123,9041),(1135,9157),(1152,9311),(1153,9319),(1158,9349),(1161,9391),
     (1168,9433),(1170,9439),(1171,9461),(1177,9497),(1183,9551),(1185,9601),(1197,9697),
     (1201,9739),(1211,9817),(1215,9851),(1231,10009),(1233,10039),(1235,10067),(1236,10069),
     (1246,10151),(1264,10303),(1277,10433),(1281,10463),(1284,10499),(1299,10651),(1301,10663),
     (1304,10691),(1308,10729),(1316,10831),(1320,10859),(1329,10939),(1338,11047),(1340,11059),
     (1344,11087),(1348,11119),(1352,11161),(1367,11311),(1381,11447),(1384,11483),(1407,11719),
     (1417,11821),(1420,11833),(1429,11927),(1436,11971),(1441,12037),(1447,12097),(1451,12113),
     (1453,12143),(1460,12211),(1471,12301),(1472,12323),(1483,12421),(1498,12541),(1500,12553),
     (1503,12583),(1524,12781),(1531,12841),(1548,13001),(1557,13093),(1560,13109),(1562,13127),
     (1566,13163),(1568,13177),(1571,13217),(1572,13219),(1579,13297),(1587,13381),(1589,13399),
     (1590,13411),(1594,13451),(1601,13513),(1606,13577),(1609,13613),(1613,13649),(1617,13687),
     (1659,14071),(1665,14149),(1666,14153),(1673,14243),(1675,14251),(1692,14431),(1701,14533),
     (1722,14717),(1723,14723),(1731,14771),(1736,14821),(1741,14867),(1742,14869),(1746,14897),
     (1747,14923),(1753,14969),(1757,15031),(1758,15053),(1777,15227),(1787,15299),(1800,15401),
     (1801,15413),(1808,15473),(1813,15541),(1819,15601),(1824,15643),(1827,15661),(1840,15773),
     (1846,15817),(1848,15859),(1860,15971),(1863,16001),(1870,16069),(1877,16127),(1879,16141),
     (1890,16267),(1898,16363)]
  have h2 : Nat.count Nat.Prime 16633 = 1923 ∧ ∀ e ∈ e2, pr e.1 = e.2 ∧ e.2.Prime := by
    apply verifyRankList (segment (lo:=7669) (hi:=16633) (D:=129)
      (by decide) (by decide) (by decide) (by decide)) 7669 971 h1.1 le_rfl e2
    unfold e2
    decide +kernel
  let e3 : List (ℕ × ℕ) :=
    [(1924,16633),(1926,16651),(1933,16703),(1935,16741),(1936,16747),(1956,16963),(1969,17077),
     (1974,17123),(1984,17231),(1986,17257),(2002,17401),(2011,17483),(2017,17539),(2024,17599),
     (2027,17627),(2041,17789),(2044,17827),(2049,17881),(2053,17911),(2064,17989),(2076,18121),
     (2079,18133),(2081,18149),(2089,18229),(2111,18433),(2114,18451),(2137,18719),(2142,18773),
     (2148,18859),(2189,19309),(2196,19391),(2203,19433),(2207,19463),(2210,19477),(2239,19777),
     (2241,19801),(2250,19891),(2256,19961),(2266,20029),(2277,20129),(2281,20161),(2282,20173),
     (2284,20183),(2289,20249),(2299,20353),(2309,20441),(2313,20483),(2315,20509),(2323,20599),
     (2324,20611),(2334,20731),(2341,20773),(2346,20857),(2367,21031),(2371,21089),(2377,21149),
     (2382,21187),(2394,21319),(2400,21383),(2409,21487),(2415,21521),(2433,21673),(2437,21727),
     (2464,21997),(2478,22109),(2480,22123),(2499,22303),(2521,22549),(2529,22639),(2534,22691),
     (2539,22721),(2546,22783),(2556,22901),(2563,22973),(2579,23087),(2583,23143),(2596,23291),
     (2599,23311),(2600,23321),(2610,23447),(2620,23561),(2622,23567),(2644,23767),(2686,24121),
     (2707,24379),(2713,24439),(2714,24443),(2717,24481),(2725,24571),(2743,24799),(2779,25171),
     (2786,25247),(2800,25391),(2819,25601),(2832,25717),(2833,25733),(2842,25819),(2854,25939),
     (2860,25999),(2861,26003),(2879,26189),(2927,26693),(2942,26821),(2944,26839),(2964,27031),
     (2971,27091),(2986,27277),(2999,27437),(3009,27541),(3010,27551),(3011,27581),(3020,27691),
     (3038,27817),(3069,28123),(3094,28433),(3113,28603),(3120,28649),(3163,29101),(3176,29209),
     (3180,29251),(3186,29327),(3195,29401),(3199,29437),(3207,29537),(3251,30071),(3253,30091),
     (3256,30109),(3263,30169),(3300,30559),(3301,30577),(3306,30649),(3329,30869),(3331,30881),
     (3333,30911),(3343,31033)]
  have h3 : Nat.count Nat.Prime 31193 = 3361 ∧ ∀ e ∈ e3, pr e.1 = e.2 ∧ e.2.Prime := by
    apply verifyRankList (segment (lo:=16633) (hi:=31193) (D:=177)
      (by decide) (by decide) (by decide) (by decide)) 16633 1923 h2.1 le_rfl e3
    unfold e3
    decide +kernel
  let e4 : List (ℕ × ℕ) :=
    [(3362,31193),(3366,31237),(3367,31247),(3391,31513),(3402,31627),(3413,31729),(3459,32251),
     (3483,32443),(3496,32573),(3501,32611),(3506,32687),(3511,32719),(3531,32941),(3533,32969),
     (3539,33013),(3547,33083),(3564,33289),(3608,33679),(3625,33851),(3641,34033),(3666,34303),
     (3676,34403),(3697,34607),(3713,34759),(3720,34847),(3727,34919),(3741,35089),(3766,35353),
     (3767,35363),(3779,35507),(3795,35677),(3808,35839),(3833,36083),(3846,36241),(3851,36293),
     (3862,36433),(3877,36563),(3881,36599),(3907,36847),(3910,36877),(3912,36899),(3916,36923),
     (3917,36929),(3942,37201),(3944,37223),(3955,37357),(3962,37423),(4003,37853),(4014,37987),
     (4021,38053),(4025,38119),(4032,38197),(4037,38239),(4049,38351),(4057,38459),(4079,38711),
     (4093,38851),(4116,39103),(4129,39217),(4130,39227),(4157,39509),(4158,39511),(4159,39521),
     (4166,39619),(4176,39727),(4205,40013),(4213,40111),(4218,40153),(4224,40213),(4243,40483),
     (4248,40519),(4261,40693),(4284,40903),(4298,41057),(4301,41113),(4320,41257),(4342,41519),
     (4363,41719),(4367,41761),(4368,41771),(4440,42457),(4447,42499),(4451,42569),(4513,43223),
     (4519,43313),(4536,43541),(4550,43661),(4561,43787),(4589,44089),(4591,44111),(4603,44221),
     (4608,44269),(4611,44281),(4615,44371),(4657,44809),(4693,45233),(4702,45319),(4729,45631),
     (4732,45667),(4748,45833),(4751,45863),(4760,45979),(4789,46307),(4813,46573),(4820,46643),
     (4824,46681),(4840,46831),(4872,47251),(4899,47521),(4913,47657),(4950,48049),(4953,48091),
     (4968,48271),(4969,48281),(4970,48299),(4984,48463),(4986,48479),(4993,48533),(5005,48661),
     (5010,48733),(5012,48757),(5040,49033),(5051,49139),(5058,49201),(5059,49207),(5060,49211),
     (5077,49411),(5081,49451),(5130,49957),(5148,50129),(5168,50359),(5179,50497),(5206,50833),
     (5212,50891),(5220,50971)]
  have h4 : Nat.count Nat.Prime 51059 = 5226 ∧ ∀ e ∈ e4, pr e.1 = e.2 ∧ e.2.Prime := by
    apply verifyRankList (segment (lo:=31193) (hi:=51059) (D:=226)
      (by decide) (by decide) (by decide) (by decide)) 31193 3361 h3.1 le_rfl e4
    unfold e4
    decide +kernel
  let e5 : List (ℕ × ℕ) :=
    [(5227,51059),(5232,51133),(5254,51349),(5273,51517),(5274,51521),(5278,51577),(5280,51593),
     (5306,51859),(5323,52051),(5333,52163),(5346,52291),(5349,52321),(5360,52501),(5413,53069),
     (5427,53189),(5432,53239),(5447,53411),(5465,53623),(5479,53777),(5492,53899),(5519,54251),
     (5521,54277),(5535,54409),(5573,54779),(5591,55001),(5598,55073),(5659,55787),(5680,55949),
     (5700,56179),(5701,56197),(5737,56569),(5743,56633),(5806,57251),(5813,57329),(5821,57397),
     (5842,57679),(5849,57731),(5867,57917),(5888,58151),(5897,58217),(5952,58901),(5965,59011),
     (6007,59417),(6020,59557),(6029,59651),(6053,59951),(6101,60509),(6148,61027),(6220,61861),
     (6240,62071),(6262,62323),(6271,62467),(6280,62549),(6336,63211),(6360,63463),(6379,63629),
     (6380,63647),(6397,63793),(6427,64157),(6440,64319),(6504,65101),(6525,65323),(6547,65557),
     (6576,65837),(6647,66697),(6732,67567),(6871,69193),(6877,69247),(6900,69493),(6908,69661),
     (6923,69833),(6998,70627),(7033,70999),(7069,71387),(7151,72251),(7179,72613),(7208,72907),
     (7209,72911),(7378,74827),(7393,74959),(7406,75167),(7455,75679),(7470,75821),(7486,76003),
     (7501,76213),(7548,76771),(7580,77153),(7589,77249),(7596,77317),(7608,77447),(7613,77491),
     (7632,77659),(7680,78193),(7691,78317),(7723,78721),(7750,79063),(7800,79621),(7879,80491),
     (7889,80627),(7920,80923),(7986,81649),(8038,82207),(8046,82267),(8088,82759),(8179,83857),
     (8191,84011),(8209,84211),(8214,84247),(8231,84443),(8234,84463),(8307,85331),(8467,87187),
     (8484,87403),(8487,87427),(8528,87811),(8532,87877),(8556,88211),(8561,88261),(8597,88789),
     (8608,88861),(8647,89273),(8660,89431),(8670,89527),(8677,89599),(8714,90001),(8721,90053),
     (8753,90401),(8765,90529),(8803,91009),(8852,91571),(8904,92203),(8910,92243),(8932,92461),
     (8957,92717),(8993,93103)]
  have h5 : Nat.count Nat.Prime 93253 = 9006 ∧ ∀ e ∈ e5, pr e.1 = e.2 ∧ e.2.Prime := by
    apply verifyRankList (segment (lo:=51059) (hi:=93253) (D:=306)
      (by decide) (by decide) (by decide) (by decide)) 51059 5226 h4.1 le_rfl e5
    unfold e5
    decide +kernel
  let e6 : List (ℕ × ℕ) :=
    [(9007,93253),(9018,93371),(9045,93703),(9176,95191),(9180,95231),(9202,95461),(9281,96337),
     (9300,96581),(9311,96737),(9349,97159),(9384,97577),(9391,97651),(9418,97987),(9423,98047),
     (9433,98221),(9439,98299),(9497,98927),(9551,99551),(9562,99667),(9599,100103),(9601,100129),
     (9697,101267),(9811,102461),(9817,102533),(9851,102953),(9925,103951),(10039,105229),(10069,105529),
     (10104,105977),(10112,106103),(10113,106109),(10145,106417),(10151,106487),(10171,106721),(10215,107201),
     (10303,108289),(10350,108881),(10388,109267),(10463,110129),(10496,110569),(10676,112657),(10729,113189),
     (10730,113209),(10805,114193),(10816,114299),(10848,114691),(10859,114809),(10933,115741),(10944,115811),
     (10947,115837),(10998,116437),(11047,117023),(11059,117167),(11078,117373),(11087,117503),(11119,117839),
     (11160,118343),(11161,118361),(11200,118819),(11263,119617),(11400,121123),(11426,121403),(11473,121967),
     (11483,122051),(11489,122131),(11520,122477),(11550,122839),(11693,124493),(11821,126013),(11832,126127),
     (11833,126131),(11971,127807),(11974,127837),(11991,128053),(12040,128599),(12094,129209),(12120,129499),
     (12204,130483),(12211,130553),(12252,131101),(12271,131321),(12278,131437),(12300,131701),(12323,131939),
     (12342,132199),(12436,133261),(12538,134471),(12541,134507),(12553,134683),(12583,135059),(12648,135743),
     (12780,137251),(12781,137273),(12884,138493),(12951,139339),(12955,139369),(13022,140177),(13041,140401),
     (13093,140929),(13109,141161),(13163,141761),(13219,142427),(13225,142537),(13294,143443),(13314,143629),
     (13381,144481),(13399,144719),(13411,144847),(13481,145687),(13566,146683),(13575,146819),(13577,146837),
     (13627,147401),(13654,147727),(13687,148157),(13776,149161),(13794,149377),(13806,149497),(14071,152563),
     (14148,153469),(14149,153487),(14153,153521),(14168,153733),(14243,154643),(14270,154943),(14364,156071),
     (14378,156257),(14431,156967),(14440,157057),(14480,157477),(14520,157991),(14533,158161),(14640,159503),
     (14671,159811),(14680,159931)]
  have h6 : Nat.count Nat.Prime 160087 = 14692 ∧ ∀ e ∈ e6, pr e.1 = e.2 ∧ e.2.Prime := by
    apply verifyRankList (segment (lo:=93253) (hi:=160087) (D:=401)
      (by decide) (by decide) (by decide) (by decide)) 93253 9006 h5.1 le_rfl e6
    unfold e6
    decide +kernel
  let e7 : List (ℕ × ℕ) :=
    [(14693,160087),(14717,160403),(14746,160723),(14800,161387),(14821,161639),(14869,162269),(14897,162623),
     (14929,162947),(15007,163901),(15031,164191),(15053,164429),(15250,166949),(15279,167221),(15354,168227),
     (15360,168281),(15401,168869),(15541,170483),(15544,170509),(15582,170953),(15643,171713),(15656,171863),
     (15661,171917),(15680,172169),(15699,172357),(15773,173249),(15817,173807),(15946,175453),(15971,175781),
     (16001,176087),(16069,176791),(16134,177679),(16146,177841),(16267,179213),(16326,179833),(16361,180247),
     (16363,180263),(16416,181019),(16450,181499),(16497,182041),(16633,183581),(16637,183637),(16651,183871),
     (16741,184967),(16747,185027),(16954,187387),(16963,187471),(17077,188939),(17123,189479),(17304,191699),
     (17401,192853),(17599,195277),(17736,197009),(17789,197621),(17816,197947),(17827,198073),(17860,198461),
     (17905,198971),(17940,199457),(17989,200029),(18121,201757),(18185,202493),(18240,203221),(18264,203449),
     (18324,204301),(18451,205837),(18484,206209),(18497,206341),(18526,206699),(18597,207541),(18700,208729),
     (18809,210019),(18859,210557),(18925,211369),(18936,211507),(18944,211639),(19049,213029),(19164,214451),
     (19309,216317),(19336,216661),(19391,217337),(19470,218381),(19477,218447),(19607,219911),(19657,220537),
     (19759,221747),(19789,222127),(19801,222293),(19891,223339),(19961,224261),(20129,226337),(20173,226871),
     (20215,227431),(20249,227789),(20332,228841),(20346,228959),(20353,229081),(20483,230501),(20528,231067),
     (20599,231967),(20611,232117),(20731,233759),(20821,234863),(20857,235307),(20866,235483),(21031,237691),
     (21125,238789),(21187,239567),(21284,240769),(21319,241229),(21383,241919),(21427,242467),(21452,242773),
     (21487,243233),(21521,243647),(21556,244141),(21665,245419),(21668,245473),(21997,249427),(22109,250949),
     (22123,251081),(22303,253369),(22440,255019),(22499,255679),(22534,256117),(22639,257501),(22691,258173),
     (22817,259723),(22973,261761),(23143,263911),(23162,264127),(23220,264889),(23230,264997),(23232,265007),
     (23291,265757),(23321,266093)]
  have h7 : Nat.count Nat.Prime 266689 = 23367 ∧ ∀ e ∈ e7, pr e.1 = e.2 ∧ e.2.Prime := by
    apply verifyRankList (segment (lo:=160087) (hi:=266689) (D:=517)
      (by decide) (by decide) (by decide) (by decide)) 160087 14692 h6.1 le_rfl e7
    unfold e7
    decide +kernel
  let e8 : List (ℕ × ℕ) :=
    [(23368,266689),(23447,267587),(23561,268979),(23567,269039),(23698,270631),(23789,271811),(23960,274019),
     (24443,280121),(24481,280597),(24799,284521),(24914,285937),(25171,289297),(25247,290243),(25391,292079),
     (25594,294773),(25717,296347),(25819,297629),(25999,300017),(26153,301897),(26180,302273),(26313,303871),
     (26361,304459),(26923,311609),(26991,312451),(27031,312967),(27057,313297),(27739,321619),(27789,322243),
     (27817,322589),(28161,326951),(28247,327953),(28433,330329),(28497,331171),(28603,332473),(28649,333107),
     (28792,334963),(28801,335047),(29168,339761),(29251,340859),(29327,341777),(29401,342697),(30062,351079),
     (30094,351479),(30109,351727),(30169,352411),(30412,355463),(30559,357509),(30649,358601),(30723,359449),
     (30911,362081),(31068,364073),(31237,366199),(31247,366293),(31627,371387),(32157,378223),(32573,383651),
     (32611,384089),(32910,388051),(32941,388403),(33067,389999),(33289,392737),(33679,397751),(34024,402307),
     (34052,402613),(34069,402859),(34308,406037),(34321,406267),(34509,408701),(34847,413069),(35057,415697),
     (35255,418303),(35289,418763),(35677,423727),(35839,425837),(36100,429361),(36488,434107),(36685,436523),
     (36877,439183),(36899,439511),(36923,439781),(36945,440047),(37039,441193),(37130,442447),(37201,443237),
     (37223,443489),(37423,446123),(37444,446389),(37510,447331),(37925,452797),(37987,453683),(38087,455047),
     (38197,456499),(38239,457001),(38571,461443),(39103,468463),(39208,469793),(39511,473617),(39727,476249),
     (40013,480059),(40111,481303),(40213,482659),(40293,483709),(40328,484129),(40519,486907),(40901,491731),
     (40913,491867),(41057,493853),(41257,496303),(41771,503213),(41803,503611),(42209,508931),(42457,512249),
     (42500,512803),(43140,521047),(43174,521491),(43307,523207),(43310,523261),(43661,527789),(43702,528373),
     (43946,531613),(44269,535999),(44281,536147),(44425,538019),(44465,538519),(44614,540557),(44808,543139),
     (44831,543349),(44985,545543),(45233,548843),(45330,550111),(45488,552113),(45495,552241),(45667,554597),
     (45979,558781),(46186,561377)]
  have h8 : Nat.count Nat.Prime 566231 = 46541 ∧ ∀ e ∈ e8, pr e.1 = e.2 ∧ e.2.Prime := by
    apply verifyRankList (segment (lo:=266689) (hi:=566231) (D:=753)
      (by decide) (by decide) (by decide) (by decide)) 266689 23367 h7.1 le_rfl e8
    unfold e8
    decide +kernel
  let e9 : List (ℕ × ℕ) :=
    [(46542,566231),(46643,567689),(46681,568171),(46831,570091),(47118,573817),(47251,575623),(47278,575959),
     (47495,578779),(47521,579133),(47649,580843),(47726,581809),(47962,584993),(48049,586067),(48091,586609),
     (48271,588827),(48404,590719),(48463,591601),(48479,591827),(48588,593213),(48661,594203),(49033,599143),
     (49201,601313),(49211,601451),(49221,601651),(49272,602279),(49957,611333),(50359,616589),(50971,624787),
     (50989,625057),(51133,627091),(51349,630127),(51521,632363),(51593,633401),(51795,635983),(51859,636851),
     (51991,638819),(52291,643009),(52501,645713),(53189,654839),(53239,655517),(53373,657431),(53816,663331),
     (54511,672703),(55073,680129),(55124,680803),(55949,691931),(56179,694997),(56521,699581),(57285,709777),
     (57496,712507),(57679,715109),(57929,718579),(58151,721481),(58552,726841),(58789,729991),(58901,731603),
     (58946,732181),(59557,740359),(60497,753499),(60950,759631),(61027,760607),(61782,770611),(61861,771637),
     (62071,774577),(62549,781127),(63211,790051),(63463,793453),(63647,795827),(64167,802913),(64406,806051),
     (64702,810259),(65323,818821),(65837,825467),(66697,837307),(67579,849427),(67582,849481),(69247,872159),
     (69381,874103),(69493,875543),(69700,878377),(69833,880091),(71206,898873),(71559,904069),(71719,906197),
     (71861,907957),(71898,908489),(72070,910661),(72553,917591),(72907,922333),(72911,922391),(73363,928547),
     (73872,935507),(74827,948929),(75167,953543),(76328,969713),(76771,975643),(76810,976193),(77153,981221),
     (77317,983513),(77447,985403),(77491,985979),(77659,988319),(78193,995783),(78365,998071),(79063,1007609),
     (79194,1009243),(79621,1015127),(81127,1036001),(81553,1041983),(81864,1046257),(82267,1051979),(82759,1058951),
     (83076,1063547),(83570,1070257),(84463,1082533),(85331,1094573),(85541,1097501),(85580,1098037),(85773,1100807),
     (86681,1112983),(86996,1117489),(87403,1123403),(87877,1129859),(88211,1134467),(88414,1137247),(89527,1153073),
     (89671,1155127),(90053,1160309),(90627,1167973),(91036,1173883),(92203,1189703),(92243,1190279),(92461,1193267),
     (93006,1201021),(93371,1206353)]
  have h9 : Nat.count Nat.Prime 1211191 = 93702 ∧ ∀ e ∈ e9, pr e.1 = e.2 ∧ e.2.Prime := by
    apply verifyRankList (segment (lo:=566231) (hi:=1211191) (D:=1101)
      (by decide) (by decide) (by decide) (by decide)) 566231 46541 h8.1 le_rfl e9
    unfold e9
    decide +kernel
  let e10 : List (ℕ × ℕ) :=
    [(93703,1211191),(95231,1232477),(96581,1251707),(97577,1265549),(98047,1271929),(98596,1279819),(100103,1301123),
     (101194,1316647),(101557,1321693),(104690,1366121),(105202,1373369),(106103,1385921),(106552,1392449),(107563,1406591),
     (107638,1407559),(108225,1416071),(108881,1425527),(109098,1428587),(109267,1430959),(110468,1447583),(112656,1478767),
     (112657,1478777),(112906,1482199),(113209,1486577),(114265,1501471),(114691,1507139),(115741,1522331),(115811,1523369),
     (116437,1532507),(117298,1545007),(117373,1545959),(118819,1566401),(120466,1590203),(121123,1599889),(121396,1603517),
     (121403,1603601),(122509,1619593),(122839,1624309),(122979,1626239),(126127,1671133),(126302,1673797),(127702,1693883),
     (129499,1719701),(130419,1733041),(130483,1733999),(131701,1751293),(132199,1758437),(133458,1776961),(135743,1809539),
     (136492,1820579),(137251,1831133),(139144,1858537),(140177,1873217),(143130,1915799),(143443,1920403),(146250,1960921),
     (146683,1967261),(148518,1994191),(148908,1999607),(149497,2008033),(150300,2019613),(153733,2069531)]
  have h10 : Nat.count Nat.Prime 2111191 = 156589 ∧ ∀ e ∈ e10, pr e.1 = e.2 ∧ e.2.Prime := by
    apply verifyRankList (segment (lo:=1211191) (hi:=2111191) (D:=1453)
      (by decide) (by decide) (by decide) (by decide)) 1211191 93702 h9.1 le_rfl e10
    unfold e10
    decide +kernel
  let e11 : List (ℕ × ℕ) :=
    [(157057,2117977),(159274,2150417),(159503,2153693),(159931,2159537),(160440,2167261),(161387,2180999),(165725,2244821),
     (168731,2288641),(169188,2295313),(170953,2321369),(172169,2339429),(177841,2422661),(181019,2469659),(181499,2476811),
     (185003,2528479),(185953,2542483),(189529,2594923),(192365,2636917),(197395,2711039),(198461,2726939),(199457,2741939),
     (203221,2798143),(206341,2843257),(211639,2922677)]
  have h11 : Nat.count Nat.Prime 3011191 = 217567 ∧ ∀ e ∈ e11, pr e.1 = e.2 ∧ e.2.Prime := by
    apply verifyRankList (segment (lo:=2111191) (hi:=3011191) (D:=1736)
      (by decide) (by decide) (by decide) (by decide)) 2111191 156589 h10.1 le_rfl e11
    unfold e11
    decide +kernel
  let e12 : List (ℕ × ℕ) :=
    [(227823,3164803),(238180,3319171),(244141,3408943),(247409,3457631),(247517,3459301),(255019,3574189),(264889,3722519),
     (265007,3724307)]
  have h12 : Nat.count Nat.Prime 3911191 = 277349 ∧ ∀ e ∈ e12, pr e.1 = e.2 ∧ e.2.Prime := by
    apply verifyRankList (segment (lo:=3011191) (hi:=3911191) (D:=1978)
      (by decide) (by decide) (by decide) (by decide)) 3011191 217567 h11.1 le_rfl e12
    unfold e12
    decide +kernel
  let e13 : List (ℕ × ℕ) :=
    [(282458,3989311),(302273,4291583)]
  have h13 : Nat.count Nat.Prime 4811191 = 336170 ∧ ∀ e ∈ e13, pr e.1 = e.2 ∧ e.2.Prime := by
    apply verifyRankList (segment (lo:=3911191) (hi:=4811191) (D:=2194)
      (by decide) (by decide) (by decide) (by decide)) 3911191 277349 h12.1 le_rfl e13
    unfold e13
    decide +kernel
  let e14 : List (ℕ × ℕ) :=
    []
  have h14 : Nat.count Nat.Prime 5711191 = 394314 ∧ ∀ e ∈ e14, pr e.1 = e.2 ∧ e.2.Prime := by
    apply verifyRankList (segment (lo:=4811191) (hi:=5711191) (D:=2390)
      (by decide) (by decide) (by decide) (by decide)) 4811191 336170 h13.1 le_rfl e14
    unfold e14
    decide +kernel
  let e15 : List (ℕ × ℕ) :=
    [(418798,6092963),(447331,6540293)]
  have h15 : Nat.count Nat.Prime 6611191 = 451881 ∧ ∀ e ∈ e15, pr e.1 = e.2 ∧ e.2.Prime := by
    apply verifyRankList (segment (lo:=5711191) (hi:=6611191) (D:=2572)
      (by decide) (by decide) (by decide) (by decide)) 5711191 394314 h14.1 le_rfl e15
    unfold e15
    decide +kernel
  let e16 : List (ℕ × ℕ) :=
    [(452879,6626861),(483709,7110569),(490175,7213441)]
  have h16 : Nat.count Nat.Prime 7511191 = 508953 ∧ ∀ e ∈ e16, pr e.1 = e.2 ∧ e.2.Prime := by
    apply verifyRankList (segment (lo:=6611191) (hi:=7511191) (D:=2741)
      (by decide) (by decide) (by decide) (by decide)) 6611191 451881 h15.1 le_rfl e16
    unfold e16
    decide +kernel
  let e17 : List (ℕ × ℕ) :=
    [(523207,7736647)]
  have h17 : Nat.count Nat.Prime 7850000 = 530334 ∧ ∀ e ∈ e17, pr e.1 = e.2 ∧ e.2.Prime := by
    apply verifyRankList (segment (lo:=7511191) (hi:=7850000) (D:=2802)
      (by decide) (by decide) (by decide) (by decide)) 7511191 508953 h16.1 le_rfl e17
    unfold e17
    decide +kernel
  let T : List (List (ℕ × ℕ)) := [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17]
  have ht : ∀ es ∈ T, ∀ e ∈ es, pr e.1 = e.2 ∧ e.2.Prime := by
    simp only [T,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨h0.2,h1.2,h2.2,h3.2,h4.2,h5.2,h6.2,h7.2,h8.2,h9.2,h10.2,h11.2,h12.2,h13.2,h14.2,h15.2,h16.2,h17.2⟩
  have w0 : ∀ n : ℕ, 51 ≤ n → n < 51 + 50 → (if n = 77 then 1 else 2) ≤ a n := by
    apply rowList T ht 51 50
      [(51,(2,4,3),(70,381,364),(7,15,13),(278,893,871)),
       (52,(2,4,3),(72,385,370),(9,20,17),(311,1084,1051)),
       (53,(0,1,0),(31,99,88),(6,12,11),(262,838,810)),
       (54,(2,4,3),(73,388,379),(11,27,22),(358,1311,1157)),
       (55,(1,2,1),(54,318,295),(9,20,17),(320,1106,1074)),
       (56,(11,27,22),(365,1322,1296),(16,46,44),(568,1590,1567)),
       (57,(26,77,71),(825,1900,1874),(28,85,75),(849,2051,1908)),
       (58,(0,1,0),(32,107,96),(9,20,17),(328,1121,1096)),
       (59,(0,1,0),(33,112,98),(26,77,71),(832,1910,1885)),
       (60,(0,1,0),(34,114,101),(7,15,13),(300,1062,1036)),
       (61,(1,2,1),(57,337,316),(2,4,3),(78,529,512)),
       (62,(0,1,0),(36,116,104),(7,15,13),(305,1077,1044)),
       (63,(0,1,0),(37,120,105),(18,51,46),(616,1667,1640)),
       (64,(0,1,0),(38,123,109),(1,2,1),(59,346,327)),
       (65,(7,15,13),(314,1095,1059),(10,25,21),(378,1342,1321)),
       (66,(0,1,0),(39,126,111),(1,2,1),(61,354,332)),
       (67,(1,2,1),(63,359,336),(6,12,11),(281,899,876)),
       (68,(0,1,0),(40,131,117),(3,6,4),(108,624,597)),
       (69,(7,15,13),(323,1113,1086),(15,45,41),(601,1641,1615)),
       (70,(0,1,0),(41,256,118),(6,12,11),(286,1035,886)),
       (71,(0,1,0),(42,259,121),(6,12,11),(289,1039,891)),
       (72,(1,2,1),(67,374,351),(3,6,4),(115,643,614)),
       (73,(0,1,0),(43,260,127),(14,42,35),(583,1614,1592)),
       (74,(34,114,101),(1104,2159,2143),(42,259,121),(1282,2334,2311)),
       (75,(14,42,35),(588,1624,1600),(16,46,44),(630,1807,1655)),
       (76,(6,12,11),(296,1056,1030),(9,20,17),(377,1338,1316)),
       (77,(2,4,3),(95,582,561),(2,4,3),(95,582,561)),
       (78,(1,2,1),(72,385,370),(11,27,22),(528,1406,1380)),
       (79,(3,6,4),(125,791,644),(10,25,21),(519,1384,1361)),
       (80,(6,12,11),(306,1078,1045),(15,45,41),(637,1816,1665)),
       (81,(1,2,1),(73,388,379),(7,15,13),(349,1300,1143)),
       (82,(1,2,1),(74,390,380),(3,6,4),(128,799,776)),
       (83,(2,4,3),(102,600,574),(18,51,46),(803,1878,1852)),
       (84,(7,15,13),(358,1311,1157),(10,25,21),(528,1406,1380)),
       (85,(2,4,3),(103,608,579),(28,85,75),(1063,2125,2110)),
       (86,(5,10,8),(292,1046,901),(16,46,44),(787,1850,1830)),
       (87,(13,35,30),(596,1636,1610),(30,91,83),(1088,2145,2124)),
       (88,(3,6,4),(258,823,795),(15,45,41),(781,1842,1822)),
       (89,(5,10,8),(297,1058,1031),(6,12,11),(324,1114,1087)),
       (90,(0,1,0),(47,279,268),(5,10,8),(300,1062,1036)),
       (91,(2,4,3),(109,625,598),(10,25,21),(544,1553,1404)),
       (92,(5,10,8),(303,1071,1042),(6,12,11),(330,1126,1100)),
       (93,(2,4,3),(113,631,607),(5,10,8),(305,1077,1044)),
       (94,(1,2,1),(80,534,517),(3,6,4),(263,842,815)),
       (95,(0,1,0),(49,290,275),(6,12,11),(335,1137,1108)),
       (96,(2,4,3),(115,643,614),(11,27,22),(568,1590,1567)),
       (97,(5,10,8),(313,1093,1057),(6,12,11),(339,1151,1117)),
       (98,(19,53,48),(864,2064,2053),(26,77,71),(1081,2142,2122)),
       (99,(3,6,4),(265,853,830),(15,45,41),(807,1881,1857)),
       (100,(0,1,0),(50,301,284),(13,35,30),(630,1807,1655))]
    · decide +kernel
    · unfold T e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
      decide +kernel
  have w50 : ∀ n : ℕ, 101 ≤ n → n < 101 + 50 → (if n = 77 then 1 else 2) ≤ a n := by
    apply rowList T ht 101 50
      [(101,(1,2,1),(86,550,530),(15,45,41),(816,1890,1864)),
       (102,(5,10,8),(321,1107,1079),(6,12,11),(344,1293,1133)),
       (103,(0,1,0),(51,307,287),(1,2,1),(87,556,535)),
       (104,(3,6,4),(269,867,843),(10,25,21),(570,1593,1570)),
       (105,(0,1,0),(52,310,291),(5,10,8),(325,1118,1091)),
       (106,(32,107,96),(1327,2364,2351),(34,114,101),(1334,2370,2358)),
       (107,(9,20,17),(543,1552,1401),(11,27,22),(587,1623,1598)),
       (108,(3,6,4),(274,878,856),(5,10,8),(331,1127,1102)),
       (109,(6,12,11),(360,1313,1283),(10,25,21),(575,1604,1579)),
       (110,(0,1,0),(54,318,295),(28,85,75),(1149,2326,2179)),
       (111,(2,4,3),(130,802,780),(24,76,68),(1104,2159,2143)),
       (112,(6,12,11),(365,1322,1296),(21,64,55),(1055,2121,2107)),
       (113,(1,2,1),(92,577,558),(2,4,3),(132,808,785)),
       (114,(15,45,41),(849,2051,1908),(19,53,48),(898,2095,2078)),
       (115,(1,2,1),(94,581,560),(5,10,8),(340,1155,1120)),
       (116,(3,6,4),(280,897,874),(21,64,55),(1068,2132,2114)),
       (117,(2,4,3),(257,822,794),(42,259,121),(1390,2419,2409)),
       (118,(15,45,41),(854,2055,1914),(16,46,44),(862,2063,2052)),
       (119,(5,10,8),(344,1293,1133),(11,27,22),(612,1657,1631)),
       (120,(7,15,13),(527,1403,1379),(9,20,17),(564,1582,1561)),
       (121,(0,1,0),(56,333,315),(1,2,1),(100,591,571)),
       (122,(0,1,0),(57,337,316),(13,35,30),(798,1871,1845)),
       (123,(2,4,3),(261,835,806),(5,10,8),(353,1304,1150)),
       (124,(11,27,22),(620,1796,1646),(14,42,35),(833,1911,1886)),
       (125,(13,35,30),(804,1879,1854),(36,116,104),(1375,2408,2394)),
       (126,(5,10,8),(358,1311,1157),(18,51,46),(1028,2101,2085)),
       (127,(0,1,0),(58,343,326),(28,85,75),(1315,2354,2344)),
       (128,(0,1,0),(59,346,327),(7,15,13),(536,1544,1393)),
       (129,(3,6,4),(292,1046,901),(7,15,13),(539,1547,1397)),
       (130,(3,6,4),(293,1049,1024),(7,15,13),(541,1551,1399)),
       (131,(5,10,8),(366,1324,1297),(14,42,35),(848,2050,1907)),
       (132,(0,1,0),(61,354,332),(2,4,3),(265,853,830)),
       (133,(0,1,0),(62,356,334),(3,6,4),(296,1056,1030)),
       (134,(0,1,0),(63,359,336),(10,25,21),(622,1797,1648)),
       (135,(3,6,4),(300,1062,1036),(7,15,13),(549,1560,1414)),
       (136,(1,2,1),(108,624,597),(5,10,8),(372,1331,1309)),
       (137,(2,4,3),(267,863,840),(7,15,13),(551,1562,1539)),
       (138,(3,6,4),(303,1071,1042),(23,69,60),(1136,2318,2172)),
       (139,(2,4,3),(270,868,845),(3,6,4),(304,1073,1043)),
       (140,(3,6,4),(306,1078,1045),(6,12,11),(514,1374,1352)),
       (141,(0,1,0),(65,371,345),(2,4,3),(271,869,850)),
       (142,(3,6,4),(309,1082,1050),(10,25,21),(638,1817,1666)),
       (143,(0,1,0),(66,373,348),(2,4,3),(272,873,851)),
       (144,(0,1,0),(67,374,351),(1,2,1),(115,643,614)),
       (145,(13,35,30),(847,2049,1906),(19,53,48),(1089,2146,2128)),
       (146,(9,20,17),(606,1647,1621),(10,25,21),(646,1827,1800)),
       (147,(6,12,11),(521,1386,1363),(9,20,17),(609,1650,1622)),
       (148,(10,25,21),(768,1831,1803),(50,301,284),(1795,2821,2620)),
       (149,(2,4,3),(276,885,865),(3,6,4),(317,1101,1069)),
       (150,(28,85,75),(1348,2382,2373),(36,116,104),(1543,2562,2430))]
    · decide +kernel
    · unfold T e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
      decide +kernel
  have w100 : ∀ n : ℕ, 151 ≤ n → n < 151 + 50 → (if n = 77 then 1 else 2) ≤ a n := by
    apply rowList T ht 151 50
      [(151,(3,6,4),(319,1105,1073),(11,27,22),(793,1856,1836)),
       (152,(15,45,41),(1032,2103,2089),(21,64,55),(1154,2330,2304)),
       (153,(0,1,0),(70,381,364),(2,4,3),(278,893,871)),
       (154,(10,25,21),(778,1841,1818),(18,51,46),(1085,2144,2123)),
       (155,(0,1,0),(71,383,369),(1,2,1),(122,786,639)),
       (156,(0,1,0),(72,385,370),(6,12,11),(528,1406,1380)),
       (157,(2,4,3),(283,902,879),(10,25,21),(783,1844,1825)),
       (158,(1,2,1),(125,791,644),(38,123,109),(1565,2571,2565)),
       (159,(14,42,35),(887,2086,2070),(19,53,48),(1116,2169,2153)),
       (160,(3,6,4),(329,1124,1098),(18,51,46),(1099,2155,2138)),
       (161,(3,6,4),(330,1126,1100),(28,85,75),(1360,2397,2383)),
       (162,(0,1,0),(73,388,379),(3,6,4),(331,1127,1102)),
       (163,(11,27,22),(809,1882,1859),(16,46,44),(1064,2126,2111)),
       (164,(0,1,0),(74,390,380),(1,2,1),(128,799,776)),
       (165,(14,42,35),(896,2094,2077),(15,45,41),(1054,2120,2105)),
       (166,(5,10,8),(515,1377,1355),(11,27,22),(817,1891,1865)),
       (167,(3,6,4),(336,1141,1109),(7,15,13),(589,1625,1601)),
       (168,(16,46,44),(1075,2139,2118),(19,53,48),(1131,2309,2166)),
       (169,(3,6,4),(338,1146,1112),(6,12,11),(544,1553,1404)),
       (170,(9,20,17),(642,1821,1794),(10,25,21),(801,1873,1848)),
       (171,(6,12,11),(546,1557,1409),(11,27,22),(825,1900,1874)),
       (172,(2,4,3),(292,1046,901),(5,10,8),(522,1388,1364)),
       (173,(6,12,11),(548,1559,1413),(7,15,13),(593,1634,1608)),
       (174,(7,15,13),(596,1636,1610),(16,46,44),(1088,2145,2124)),
       (175,(38,123,109),(1594,2591,2579),(39,126,111),(1602,2597,2584)),
       (176,(1,2,1),(258,823,795),(9,20,17),(772,1835,1806)),
       (177,(11,27,22),(832,1910,1885),(13,35,30),(888,2087,2071)),
       (178,(2,4,3),(297,1058,1031),(6,12,11),(554,1568,1542)),
       (179,(2,4,3),(298,1060,1034),(9,20,17),(774,1838,1812)),
       (180,(2,4,3),(300,1062,1036),(5,10,8),(527,1403,1379)),
       (181,(3,6,4),(347,1298,1138),(11,27,22),(837,1917,1895)),
       (182,(5,10,8),(528,1406,1380),(9,20,17),(778,1841,1818)),
       (183,(0,1,0),(78,529,512),(6,12,11),(557,1574,1554)),
       (184,(2,4,3),(303,1071,1042),(3,6,4),(352,1303,1148)),
       (185,(7,15,13),(611,1656,1630),(16,46,44),(1104,2159,2143)),
       (186,(2,4,3),(305,1077,1044),(14,42,35),(1048,2116,2102)),
       (187,(0,1,0),(79,532,516),(13,35,30),(1025,2099,2083)),
       (188,(0,1,0),(80,534,517),(1,2,1),(263,842,815)),
       (189,(3,6,4),(358,1311,1157),(7,15,13),(616,1667,1640)),
       (190,(18,51,46),(1152,2329,2182),(34,114,101),(1596,2593,2580)),
       (191,(0,1,0),(81,537,518),(2,4,3),(312,1086,1052)),
       (192,(5,10,8),(536,1544,1393),(6,12,11),(568,1590,1567)),
       (193,(0,1,0),(82,542,523),(3,6,4),(362,1317,1288)),
       (194,(2,4,3),(313,1093,1057),(3,6,4),(363,1319,1291)),
       (195,(2,4,3),(314,1095,1059),(5,10,8),(541,1551,1399)),
       (196,(3,6,4),(365,1322,1296),(31,99,88),(1573,2578,2568)),
       (197,(0,1,0),(84,547,525),(1,2,1),(264,852,829)),
       (198,(1,2,1),(265,853,830),(13,35,30),(1040,2108,2096)),
       (199,(3,6,4),(368,1326,1302),(9,20,17),(797,1869,1843)),
       (200,(7,15,13),(630,1807,1655),(10,25,21),(846,1926,1903))]
    · decide +kernel
    · unfold T e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
      decide +kernel
  have w150 : ∀ n : ℕ, 201 ≤ n → n < 201 + 50 → (if n = 77 then 1 else 2) ≤ a n := by
    apply rowList T ht 201 50
      [(201,(16,46,44),(1129,2306,2162),(18,51,46),(1294,2342,2327)),
       (202,(0,1,0),(86,550,530),(26,77,71),(1392,2425,2411)),
       (203,(7,15,13),(636,1813,1662),(11,27,22),(864,2064,2053)),
       (204,(2,4,3),(321,1107,1079),(3,6,4),(372,1331,1309)),
       (205,(1,2,1),(266,861,839),(34,114,101),(1618,2605,2596)),
       (206,(0,1,0),(87,556,535),(2,4,3),(322,1111,1083)),
       (207,(2,4,3),(323,1113,1086),(7,15,13),(641,1820,1792)),
       (208,(1,2,1),(269,867,843),(3,6,4),(375,1335,1312)),
       (209,(3,6,4),(377,1338,1316),(9,20,17),(812,1887,1861)),
       (210,(2,4,3),(325,1118,1091),(7,15,13),(645,1824,1799)),
       (211,(10,25,21),(857,2057,1918),(23,69,60),(1368,2402,2387)),
       (212,(19,53,48),(1327,2364,2351),(21,64,55),(1356,2392,2378)),
       (213,(15,45,41),(1132,2312,2167),(34,114,101),(1627,2610,2601)),
       (214,(6,12,11),(587,1623,1598),(7,15,13),(769,1833,1804)),
       (215,(1,2,1),(273,875,853),(7,15,13),(771,1834,1805)),
       (216,(1,2,1),(274,878,856),(2,4,3),(331,1127,1102)),
       (217,(11,27,22),(880,2076,2062),(21,64,55),(1358,2396,2381)),
       (218,(5,10,8),(562,1577,1558),(16,46,44),(1281,2333,2310)),
       (219,(9,20,17),(827,1904,1876),(13,35,30),(1067,2131,2113)),
       (220,(5,10,8),(564,1582,1561),(10,25,21),(866,2065,2054)),
       (221,(0,1,0),(90,572,552),(11,27,22),(882,2079,2066)),
       (222,(14,42,35),(1104,2159,2143),(21,64,55),(1365,2399,2385)),
       (223,(5,10,8),(566,1587,1564),(13,35,30),(1072,2137,2117)),
       (224,(5,10,8),(568,1590,1567),(9,20,17),(831,1909,1883)),
       (225,(19,53,48),(1341,2375,2362),(28,85,75),(1572,2576,2567)),
       (226,(0,1,0),(92,577,558),(30,91,83),(1581,2585,2572)),
       (227,(3,6,4),(384,1353,1339),(6,12,11),(602,1642,1616)),
       (228,(10,25,21),(872,2072,2058),(30,91,83),(1584,2587,2574)),
       (229,(0,1,0),(93,580,559),(1,2,1),(277,892,870)),
       (230,(0,1,0),(94,581,560),(2,4,3),(340,1155,1120)),
       (231,(0,1,0),(95,582,561),(6,12,11),(609,1650,1622)),
       (232,(1,2,1),(280,897,874),(13,35,30),(1088,2145,2124)),
       (233,(0,1,0),(96,584,563),(9,20,17),(841,1919,1897)),
       (234,(29,89,77),(1586,2588,2575),(33,112,98),(1653,2619,2611)),
       (235,(0,1,0),(97,586,565),(1,2,1),(282,900,877)),
       (236,(9,20,17),(844,1925,1902),(13,35,30),(1094,2151,2134)),
       (237,(6,12,11),(610,1654,1629),(23,69,60),(1395,2426,2412)),
       (238,(2,4,3),(344,1293,1133),(6,12,11),(612,1657,1631)),
       (239,(1,2,1),(285,1027,881),(6,12,11),(613,1659,1633)),
       (240,(10,25,21),(884,2082,2069),(13,35,30),(1099,2155,2138)),
       (241,(3,6,4),(389,1367,1349),(14,42,35),(1128,2305,2161)),
       (242,(0,1,0),(100,591,571),(14,42,35),(1130,2307,2164)),
       (243,(2,4,3),(349,1300,1143),(6,12,11),(616,1667,1640)),
       (244,(3,6,4),(513,1373,1351),(7,15,13),(798,1871,1845)),
       (245,(1,2,1),(286,1035,886),(3,6,4),(514,1374,1352)),
       (246,(2,4,3),(353,1304,1150),(6,12,11),(617,1793,1644)),
       (247,(1,2,1),(288,1037,890),(9,20,17),(855,2056,1915)),
       (248,(6,12,11),(620,1796,1646),(16,46,44),(1320,2359,2346)),
       (249,(0,1,0),(102,600,574),(3,6,4),(515,1377,1355)),
       (250,(5,10,8),(588,1624,1600),(7,15,13),(804,1879,1854))]
    · decide +kernel
    · unfold T e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
      decide +kernel
  have w200 : ∀ n : ℕ, 251 ≤ n → n < 251 + 50 → (if n = 77 then 1 else 2) ≤ a n := by
    apply rowList T ht 251 50
      [(251,(6,12,11),(626,1801,1651),(10,25,21),(895,2092,2075)),
       (252,(2,4,3),(358,1311,1157),(14,42,35),(1145,2324,2177)),
       (253,(7,15,13),(807,1881,1857),(14,42,35),(1149,2326,2179)),
       (254,(5,10,8),(590,1628,1603),(15,45,41),(1315,2354,2344)),
       (255,(0,1,0),(103,608,579),(21,64,55),(1402,2429,2416)),
       (256,(13,35,30),(1115,2168,2152),(15,45,41),(1318,2356,2345)),
       (257,(3,6,4),(520,1385,1362),(7,15,13),(814,1888,1862)),
       (258,(1,2,1),(292,1046,901),(3,6,4),(522,1388,1364)),
       (259,(6,12,11),(633,1808,1660),(10,25,21),(1026,2100,2084)),
       (260,(1,2,1),(293,1049,1024),(5,10,8),(594,1635,1609)),
       (261,(5,10,8),(596,1636,1610),(6,12,11),(636,1813,1662)),
       (262,(2,4,3),(366,1324,1297),(5,10,8),(599,1637,1611)),
       (263,(1,2,1),(294,1053,1029),(7,15,13),(821,1896,1870)),
       (264,(14,42,35),(1286,2336,2314),(16,46,44),(1333,2369,2357)),
       (265,(5,10,8),(603,1643,1617),(16,46,44),(1334,2370,2358)),
       (266,(1,2,1),(296,1056,1030),(7,15,13),(825,1900,1874)),
       (267,(1,2,1),(297,1058,1031),(18,51,46),(1357,2393,2379)),
       (268,(13,35,30),(1129,2306,2162),(14,42,35),(1292,2341,2322)),
       (269,(0,1,0),(106,618,592),(1,2,1),(299,1061,1035)),
       (270,(1,2,1),(300,1062,1036),(3,6,4),(527,1403,1379)),
       (271,(0,1,0),(107,621,595),(1,2,1),(302,1066,1038)),
       (272,(0,1,0),(108,624,597),(2,4,3),(372,1331,1309)),
       (273,(0,1,0),(109,625,598),(3,6,4),(528,1406,1380)),
       (274,(3,6,4),(531,1408,1381),(16,46,44),(1343,2376,2363)),
       (275,(0,1,0),(110,628,604),(13,35,30),(1134,2316,2170)),
       (276,(1,2,1),(303,1071,1042),(13,35,30),(1136,2318,2172)),
       (277,(0,1,0),(112,629,605),(13,35,30),(1140,2321,2174)),
       (278,(1,2,1),(304,1073,1043),(2,4,3),(376,1337,1314)),
       (279,(0,1,0),(113,631,607),(1,2,1),(305,1077,1044)),
       (280,(1,2,1),(306,1078,1045),(13,35,30),(1145,2324,2177)),
       (281,(7,15,13),(836,1916,1893),(13,35,30),(1147,2325,2178)),
       (282,(1,2,1),(308,1080,1047),(5,10,8),(615,1663,1638)),
       (283,(9,20,17),(883,2081,2068),(11,27,22),(1070,2133,2115)),
       (284,(1,2,1),(309,1082,1050),(14,42,35),(1307,2349,2337)),
       (285,(13,35,30),(1152,2329,2182),(14,42,35),(1308,2350,2339)),
       (286,(1,2,1),(311,1084,1051),(6,12,11),(778,1841,1818)),
       (287,(5,10,8),(617,1793,1644),(7,15,13),(843,1920,1899)),
       (288,(0,1,0),(115,643,614),(3,6,4),(536,1544,1393)),
       (289,(15,45,41),(1344,2377,2365),(28,85,75),(1639,2614,2607)),
       (290,(7,15,13),(847,2049,1906),(13,35,30),(1158,2331,2308)),
       (291,(1,2,1),(313,1093,1057),(5,10,8),(623,1798,1649)),
       (292,(3,6,4),(540,1550,1398),(6,12,11),(784,1846,1826)),
       (293,(5,10,8),(627,1802,1652),(13,35,30),(1284,2335,2313)),
       (294,(11,27,22),(1081,2142,2122),(31,99,88),(1810,2825,2817)),
       (295,(0,1,0),(117,770,619),(2,4,3),(382,1346,1330)),
       (296,(9,20,17),(894,2091,2074),(38,123,109),(1866,2839,2834)),
       (297,(11,27,22),(1085,2144,2123),(13,35,30),(1290,2340,2319)),
       (298,(1,2,1),(317,1101,1069),(18,51,46),(1382,2414,2398)),
       (299,(15,45,41),(1347,2380,2372),(34,114,101),(1849,2836,2831)),
       (300,(5,10,8),(630,1807,1655),(9,20,17),(896,2094,2077))]
    · decide +kernel
    · unfold T e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
      decide +kernel
  have w250 : ∀ n : ℕ, 301 ≤ n → n < 301 + 50 → (if n = 77 then 1 else 2) ≤ a n := by
    apply rowList T ht 301 50
      [(301,(14,42,35),(1323,2361,2348),(15,45,41),(1350,2384,2374)),
       (302,(1,2,1),(319,1105,1073),(6,12,11),(793,1856,1836)),
       (303,(9,20,17),(901,2097,2080),(24,76,68),(1612,2602,2592)),
       (304,(5,10,8),(635,1811,1661),(23,69,60),(1584,2587,2574)),
       (305,(0,1,0),(119,779,632),(2,4,3),(386,1354,1340)),
       (306,(1,2,1),(321,1107,1079),(9,20,17),(1025,2099,2083)),
       (307,(0,1,0),(120,782,634),(11,27,22),(1097,2154,2136)),
       (308,(19,53,48),(1412,2436,2422),(28,85,75),(1658,2621,2613)),
       (309,(1,2,1),(322,1111,1083),(3,6,4),(553,1563,1541)),
       (310,(0,1,0),(122,786,639),(5,10,8),(640,1819,1669)),
       (311,(13,35,30),(1305,2347,2332),(14,42,35),(1328,2366,2352)),
       (312,(11,27,22),(1103,2156,2141),(14,42,35),(1329,2367,2353)),
       (313,(0,1,0),(124,790,642),(2,4,3),(387,1359,1345)),
       (314,(14,42,35),(1332,2368,2355),(21,64,55),(1576,2581,2569)),
       (315,(1,2,1),(325,1118,1091),(5,10,8),(645,1824,1799)),
       (316,(0,1,0),(125,791,644),(3,6,4),(555,1571,1548)),
       (317,(16,46,44),(1369,2403,2388),(40,131,117),(1906,3074,3072)),
       (318,(14,42,35),(1334,2370,2358),(16,46,44),(1371,2405,2390)),
       (319,(1,2,1),(328,1121,1096),(14,42,35),(1336,2371,2360)),
       (320,(1,2,1),(329,1124,1098),(16,46,44),(1372,2406,2391)),
       (321,(5,10,8),(769,1833,1804),(9,20,17),(1036,2106,2093)),
       (322,(1,2,1),(330,1126,1100),(15,45,41),(1360,2397,2383)),
       (323,(18,51,46),(1405,2431,2417),(26,77,71),(1645,2616,2609)),
       (324,(1,2,1),(331,1127,1102),(9,20,17),(1040,2108,2096)),
       (325,(11,27,22),(1110,2165,2150),(16,46,44),(1376,2410,2395)),
       (326,(5,10,8),(773,1837,1809),(6,12,11),(809,1882,1859)),
       (327,(3,6,4),(562,1577,1558),(6,12,11),(811,1884,1860)),
       (328,(0,1,0),(128,799,776),(9,20,17),(1041,2109,2098)),
       (329,(0,1,0),(129,800,777),(5,10,8),(775,1839,1815)),
       (330,(3,6,4),(564,1582,1561),(18,51,46),(1411,2435,2421)),
       (331,(15,45,41),(1370,2404,2389),(19,53,48),(1555,2566,2437)),
       (332,(2,4,3),(515,1377,1355),(6,12,11),(817,1891,1865)),
       (333,(0,1,0),(130,802,780),(56,333,315),(2149,4097,4096)),
       (334,(1,2,1),(336,1141,1109),(18,51,46),(1537,2438,2423)),
       (335,(3,6,4),(567,1588,1566),(18,51,46),(1538,2560,2424)),
       (336,(3,6,4),(568,1590,1567),(10,25,21),(1103,2156,2141)),
       (337,(3,6,4),(569,1591,1569),(16,46,44),(1383,2415,2400)),
       (338,(1,2,1),(338,1146,1112),(3,6,4),(570,1593,1570)),
       (339,(0,1,0),(132,808,785),(23,69,60),(1613,2604,2594)),
       (340,(11,27,22),(1125,2181,2160),(18,51,46),(1540,2561,2428)),
       (341,(54,318,295),(2135,3841,3840),(58,343,326),(2163,4352,4098)),
       (342,(6,12,11),(825,1900,1874),(30,91,83),(1828,2828,2823)),
       (343,(0,1,0),(133,813,789),(2,4,3),(521,1386,1363)),
       (344,(2,4,3),(522,1388,1364),(5,10,8),(787,1850,1830)),
       (345,(1,2,1),(340,1155,1120),(6,12,11),(828,1905,1877)),
       (346,(3,6,4),(573,1599,1575),(5,10,8),(788,1851,1832)),
       (347,(0,1,0),(134,819,792),(1,2,1),(341,1280,1123)),
       (348,(11,27,22),(1131,2309,2166),(21,64,55),(1605,2599,2589)),
       (349,(18,51,46),(1549,2564,2433),(31,99,88),(1858,2838,2833)),
       (350,(10,25,21),(1110,2165,2150),(29,89,77),(1829,2829,2824))]
    · decide +kernel
    · unfold T e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
      decide +kernel
  have w300 : ∀ n : ℕ, 351 ≤ n → n < 351 + 50 → (if n = 77 then 1 else 2) ≤ a n := by
    apply rowList T ht 351 50
      [(351,(0,1,0),(257,822,794),(28,85,75),(1823,2827,2822)),
       (352,(0,1,0),(258,823,795),(6,12,11),(831,1909,1883)),
       (353,(1,2,1),(342,1289,1130),(2,4,3),(524,1391,1374)),
       (354,(6,12,11),(832,1910,1885),(7,15,13),(888,2087,2071)),
       (355,(3,6,4),(576,1606,1580),(7,15,13),(889,2088,2073)),
       (356,(9,20,17),(1065,2127,2112),(11,27,22),(1139,2320,2173)),
       (357,(1,2,1),(344,1293,1133),(6,12,11),(834,1912,1889)),
       (358,(5,10,8),(796,1863,1840),(15,45,41),(1389,2418,2407)),
       (359,(2,4,3),(526,1400,1378),(3,6,4),(578,1607,1585)),
       (360,(2,4,3),(527,1403,1379),(11,27,22),(1145,2324,2177)),
       (361,(10,25,21),(1119,2176,2157),(24,76,68),(1664,2816,2615)),
       (362,(1,2,1),(347,1298,1138),(6,12,11),(837,1917,1895)),
       (363,(21,64,55),(1620,2606,2598),(38,123,109),(1924,3079,3076)),
       (364,(2,4,3),(528,1406,1380),(10,25,21),(1122,2180,2158)),
       (365,(1,2,1),(350,1301,1144),(3,6,4),(583,1614,1592)),
       (366,(5,10,8),(798,1871,1845),(24,76,68),(1668,2818,2617)),
       (367,(9,20,17),(1076,2140,2119),(24,76,68),(1670,2819,2618)),
       (368,(1,2,1),(352,1303,1148),(3,6,4),(585,1619,1595)),
       (369,(0,1,0),(261,835,806),(1,2,1),(353,1304,1150)),
       (370,(19,53,48),(1578,2583,2570),(24,76,68),(1795,2821,2620)),
       (371,(0,1,0),(262,838,810),(16,46,44),(1410,2434,2420)),
       (372,(15,45,41),(1396,2427,2413),(21,64,55),(1626,2608,2600)),
       (373,(1,2,1),(355,1306,1153),(2,4,3),(533,1536,1387)),
       (374,(7,15,13),(1025,2099,2083),(34,114,101),(1913,3077,3073)),
       (375,(3,6,4),(588,1624,1600),(5,10,8),(804,1879,1854)),
       (376,(0,1,0),(263,842,815),(5,10,8),(805,1880,1855)),
       (377,(1,2,1),(357,1310,1156),(19,53,48),(1583,2586,2573)),
       (378,(1,2,1),(358,1311,1157),(7,15,13),(1028,2101,2085)),
       (379,(11,27,22),(1287,2338,2315),(14,42,35),(1366,2401,2386)),
       (380,(29,89,77),(1847,2835,2830),(30,91,83),(1853,2837,2832)),
       (381,(3,6,4),(590,1628,1603),(10,25,21),(1135,2317,2171)),
       (382,(1,2,1),(361,1314,1285),(19,53,48),(1589,2590,2577)),
       (383,(9,20,17),(1090,2147,2129),(21,64,55),(1632,2612,2603)),
       (384,(2,4,3),(536,1544,1393),(9,20,17),(1092,2148,2130)),
       (385,(10,25,21),(1142,2323,2175),(40,131,117),(2067,3329,3328)),
       (386,(1,2,1),(362,1317,1288),(2,4,3),(538,1545,1394)),
       (387,(2,4,3),(539,1547,1397),(34,114,101),(1922,3078,3075)),
       (388,(1,2,1),(363,1319,1291),(11,27,22),(1295,2343,2328)),
       (389,(5,10,8),(818,1892,1867),(7,15,13),(1033,2104,2090)),
       (390,(2,4,3),(541,1551,1399),(3,6,4),(594,1635,1609)),
       (391,(5,10,8),(820,1894,1868),(16,46,44),(1546,2563,2432)),
       (392,(1,2,1),(365,1322,1296),(24,76,68),(1814,2826,2820)),
       (393,(1,2,1),(366,1324,1297),(3,6,4),(599,1637,1611)),
       (394,(0,1,0),(264,852,829),(19,53,48),(1597,2595,2582)),
       (395,(1,2,1),(367,1325,1299),(2,4,3),(545,1556,1407)),
       (396,(0,1,0),(265,853,830),(7,15,13),(1040,2108,2096)),
       (397,(5,10,8),(824,1898,1872),(6,12,11),(858,2059,1921)),
       (398,(1,2,1),(368,1326,1302),(6,12,11),(859,2060,1923)),
       (399,(2,4,3),(546,1557,1409),(5,10,8),(825,1900,1874)),
       (400,(5,10,8),(826,1901,1875),(6,12,11),(860,2061,2048))]
    · decide +kernel
    · unfold T e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
      decide +kernel
  intro n hn hm
  by_cases h0x : n < 101
  · exact w0 n (by omega) h0x
  by_cases h50x : n < 151
  · exact w50 n (by omega) h50x
  by_cases h100x : n < 201
  · exact w100 n (by omega) h100x
  by_cases h150x : n < 251
  · exact w150 n (by omega) h150x
  by_cases h200x : n < 301
  · exact w200 n (by omega) h200x
  by_cases h250x : n < 351
  · exact w250 n (by omega) h250x
  exact w300 n (by omega) (by omega)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a238878_R1.H2 := by
  intro h₁ h₂ h₃ n hn
  have low : (if n = 77 then 1 else 2) ≤ a n := by
    by_cases h : n ≤ 400
    · exact finiteRows n hn h
    · rw [if_neg (by omega : n ≠ 77)]
      exact two_large h₁ h₂ h₃ (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split at low <;> omega

end OMA.R_oeis_a238878_R1_H2_R1
