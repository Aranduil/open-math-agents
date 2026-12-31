import OMAStatements.S_oeis_a316908

/-!
# A316908 versus A006931 through 100 distinct prime factors

Source: OEIS A316908 and A006931, including both b-files
Credit: @kumagi

The local obstruction and the numerical observation up to 47 were
suggested by @csjune on the desk. The witnesses above 18 for A316908
are new products found by matching residues modulo 19399380 and
1454953500. For n above 61 the Carmichael witnesses use factors with
p-1 dividing 13967553600 and products congruent to one modulo it. They
establish existence and no claim about their minimality is needed.
-/

namespace OMA.R_oeis_a316908_R1
open OMA.S_oeis_a316908 Finset

/-- A compact primality certificate for the tables. -/
theorem trial (p : ℕ) (h : (let b : ℕ := if p < 4 then 1 else if p < 16 then 3 else if p < 256 then 15 else 240;
        decide (2 ≤ p ∧ p < (b+1)*(b+1) ∧ p.gcd b.factorial = 1)) = true) :
    Nat.Prime p := by
  let b : ℕ := if p < 4 then 1 else if p < 16 then 3 else if p < 256 then 15 else 240
  have ok : 2 ≤ p ∧ p < (b+1)*(b+1) ∧ p.gcd b.factorial = 1 := of_decide_eq_true h
  refine Nat.prime_def_le_sqrt.mpr ⟨ok.1,?_⟩
  intro d hd ds dv
  have bound : p.sqrt < b+1 := Nat.sqrt_lt.mpr ok.2.1
  have g := Nat.dvd_gcd dv (Nat.dvd_factorial (by omega : 0 < d) (by omega : d ≤ b))
  rw [ok.2.2,Nat.dvd_one] at g
  omega

theorem periodic {p : ℕ} (hp : p.Prime) (ne : p ≠ 2) (e : ℕ) :
    2^e ≡ 2^(e % (p-1)) [MOD p] := by
  have cp := Nat.coprime_two_left.mpr (hp.odd_of_ne_two ne)
  have u := (Nat.ModEq.pow_card_sub_one_eq_one hp cp).pow (e / (p-1))
  rw [one_pow,← pow_mul] at u
  have h := u.mul_left (2^(e % (p-1)))
  rw [← pow_add,Nat.mod_add_div,mul_one] at h
  exact h

theorem combine (s : Finset ℕ) (pr : ∀ p ∈ s, Nat.Prime p)
    (a b : ℕ) (h : ∀ p ∈ s, a ≡ b [MOD p]) :
    Squarefree (∏ p ∈ s, p) ∧ a ≡ b [MOD ∏ p ∈ s, p] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert x s hx ih =>
    have px := pr x (mem_insert_self _ _)
    have ps : ∀ p ∈ s, Nat.Prime p := fun p hp => pr p (mem_insert_of_mem hp)
    obtain ⟨sf,m⟩ := ih ps (fun p hp => h p (mem_insert_of_mem hp))
    have cop : x.Coprime (∏ p ∈ s, p) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro p hp
      exact (Nat.coprime_primes px (ps p hp)).mpr (fun e => hx (e.symm ▸ hp))
    rw [prod_insert hx,Nat.squarefree_mul cop,← Nat.modEq_and_modEq_iff_modEq_mul cop]
    exact ⟨⟨px.prime.squarefree,sf⟩,h x (mem_insert_self _ _),m⟩

theorem list_factors (x : List ℕ) (ord : x.IsChain (· < ·))
    (pr : ∀ p ∈ x, Nat.Prime p) :
    x.prod.primeFactors = x.toFinset ∧ x.toFinset.card = x.length ∧
    (∏ p ∈ x.toFinset, p) = x.prod := by
  have nd := ord.pairwise.nodup
  have e : (∏ p ∈ x.toFinset, p) = x.prod := by
    simpa using List.prod_toFinset id nd
  refine ⟨?_,List.toFinset_card_of_nodup nd,e⟩
  rw [← e]
  exact Nat.primeFactors_prod (fun p hp => pr p (List.mem_toFinset.mp hp))

private lemma odd_bound (S : List ℕ) (hS : S.Pairwise (· < ·))
    (odd : ∀ p ∈ S, p % 2 = 1) (b : ℕ) (bd : ∀ p ∈ S, b ≤ p) :
    (List.range' b S.length 2).prod ≤ S.prod := by
  induction S generalizing b with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hS
    rw [List.length_cons,List.range'_succ,List.prod_cons,List.prod_cons]
    have ba := bd a (by simp)
    apply Nat.mul_le_mul ba
    apply ih hS.2 (fun p hp => odd p (List.mem_cons_of_mem _ hp))
    intro p hp
    have := odd p (List.mem_cons_of_mem _ hp)
    have := odd a (by simp)
    have := hS.1 p hp
    omega

/-- Compare the smallest possible prime factors with a sorted list,
without a squarefreeness assumption on the competing number. -/
theorem prefix_bound (L S : List ℕ) (hL : L.Pairwise (· < ·)) (hS : S.Pairwise (· < ·))
    (odd : ∀ p ∈ S, p % 2 = 1) (small : ∀ p ∈ L, p < 930)
    (cover : ∀ p ∈ S, p < 930 → p ∈ L) :
    (L.take S.length).prod * (List.range' 931 (S.length - L.length) 2).prod ≤ S.prod := by
  induction S generalizing L with
  | nil => simp
  | cons y ys ih =>
    cases L with
    | nil =>
      simp only [List.take_nil,List.prod_nil,one_mul,List.length_nil,Nat.sub_zero]
      apply odd_bound _ hS odd
      intro p hp
      have e : ¬ p < 930 := fun h => List.not_mem_nil (cover p hp h)
      have := odd p hp
      omega
    | cons x xs =>
      rw [List.pairwise_cons] at hL hS
      have xy : x ≤ y := by
        by_contra! bad
        have e := cover y (by simp) (lt_trans bad (small x (by simp)))
        rcases List.mem_cons.mp e with e|e
        · omega
        · exact (not_lt.mpr bad.le) (hL.1 y e)
      rw [List.length_cons,List.take_succ_cons,List.prod_cons,List.prod_cons,
        List.length_cons,Nat.succ_sub_succ_eq_sub,mul_assoc]
      apply Nat.mul_le_mul xy
      apply ih xs hL.2 hS.2 (fun p hp => odd p (List.mem_cons_of_mem _ hp))
        (fun p hp => small p (List.mem_cons_of_mem _ hp))
      intro p hp lt
      exact (List.mem_cons.mp (cover p (List.mem_cons_of_mem _ hp) lt)).resolve_left
        (ne_of_gt (lt_of_le_of_lt xy (hS.1 p hp)))

/-- Every prime divisor passes a local even-exponent test. -/
theorem residue {k : ℕ} (con : 2 ^ (k - 1) ≡ 1 [MOD k])
    (bad : ∀ p ∈ k.primeFactors, ¬ (p - 1 ∣ k - 1))
    (p : ℕ) (mem : p ∈ k.primeFactors) :
    ∃ r < p - 1, r ≠ 0 ∧ r % 2 = 0 ∧ 2 ^ r % p = 1 := by
  have hp := Nat.prime_of_mem_primeFactors mem
  have nz := (Nat.mem_primeFactors.mp mem).2.2
  have odd : k % 2 = 1 := by
    by_contra h
    have e : 2 ∈ k.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_mod_eq_zero (by omega),nz⟩
    exact bad 2 e (by simp)
  have ne : p ≠ 2 := by
    rintro rfl
    exact bad _ mem (by simp)
  have po := (hp.eq_two_or_odd).resolve_left ne
  have two := hp.two_le
  refine ⟨(k-1) % (p-1),Nat.mod_lt _ (by omega),
    fun e => bad p mem (Nat.dvd_of_mod_eq_zero e),?_,?_⟩
  · rw [Nat.mod_mod_of_dvd _ (show 2 ∣ p-1 from Nat.dvd_of_mod_eq_zero (by omega))]
    omega
  · have e := (periodic hp ne (k-1)).symm.trans
      (con.of_dvd (Nat.dvd_of_mem_primeFactors mem))
    exact Eq.trans e (Nat.mod_eq_of_lt (by omega : 1 < p))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem sieve :
    let L : List ℕ := [17,31,41,43,73,89,97,109,113,127,137,151,157,193,223,229,233,241,251,257,277,281,283,307,313,331,337,353,397,401,409,431,433,439,449,457,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929]
    L.length = 100 ∧ L.Pairwise (· < ·) ∧ (∀ p ∈ L, p < 930) ∧
    ∀ p : ℕ, p.Prime → p < 930 →
      (∃ r < p-1, r ≠ 0 ∧ r % 2 = 0 ∧ 2^r % p = 1) → p ∈ L := by
  intro L
  have tab :
      (List.range 930).filter (fun p =>
        (decide (2 ≤ p) &&
          (List.range 31).all (fun d => decide (d < 2 ∨ p < d*d ∨ p % d ≠ 0))) &&
        (decide (500 ≤ p) ||
          (List.range (p-1)).any (fun r =>
            decide (r ≠ 0 ∧ r % 2 = 0 ∧ 2^r % p = 1)))) = L := by
    unfold L
    decide +kernel
  have inc : L.IsChain (· < ·) := by unfold L; decide +kernel
  refine ⟨rfl,inc.pairwise,?_,?_⟩
  · rw [← tab]
    intro p hp
    exact List.mem_range.mp (List.mem_filter.mp hp).1
  · rintro p hp lt ⟨r,hr,h⟩
    rw [← tab,List.mem_filter]
    simp only [List.mem_range,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      List.all_eq_true,List.any_eq_true]
    refine ⟨lt,⟨hp.two_le,?_⟩,Or.inr ⟨r,hr,h⟩⟩
    intro d _
    by_cases e : d < 2
    · exact Or.inl e
    by_cases f : p < d*d
    · exact Or.inr (Or.inl f)
    exact Or.inr (Or.inr (fun dv =>
      (Nat.prime_def_le_sqrt.mp hp).2 d (by omega)
        (le_of_not_gt (fun g => f (Nat.sqrt_lt.mp g))) (Nat.dvd_of_mod_eq_zero dv)))

theorem lower (n k : ℕ) (pos : 3 ≤ n) (card : k.primeFactors.card = n)
    (con : 2 ^ (k - 1) ≡ 1 [MOD k]) (bad : ∀ p ∈ k.primeFactors, ¬ (p - 1 ∣ k - 1)) :
    (([17,31,41,43,73,89,97,109,113,127,137,151,157,193,223,229,233,241,251,257,277,281,283,307,313,331,337,353,397,401,409,431,433,439,449,457,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929] : List ℕ).take n).prod *
      (List.range' 931 (n - 100) 2).prod ≤ k := by
  let L : List ℕ := [17,31,41,43,73,89,97,109,113,127,137,151,157,193,223,229,233,241,251,257,277,281,283,307,313,331,337,353,397,401,409,431,433,439,449,457,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929]
  let S := k.primeFactors.sort (· ≤ ·)
  have len : S.length = n := by simp [S,card]
  have ss : S.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (sortedLT_sort _)
  obtain ⟨size,inc,small,cover⟩ := sieve
  have sub (p : ℕ) (hp : p ∈ S) (lt : p < 930) : p ∈ L := by
    have m := (Finset.mem_sort _).mp hp
    exact cover p (Nat.prime_of_mem_primeFactors m) lt (residue con bad p m)
  have odd (p : ℕ) (hp : p ∈ S) : p % 2 = 1 := by
    have m := (Finset.mem_sort _).mp hp
    apply (Nat.prime_of_mem_primeFactors m).eq_two_or_odd.resolve_left
    rintro rfl
    exact bad _ m (by simp)
  have h := prefix_bound L S inc ss odd small sub
  rw [len] at h
  have e : S.prod = ∏ p ∈ k.primeFactors, p := by
    have eq := List.prod_toFinset id ss.nodup
    simpa [S] using eq.symm
  rw [e] at h
  exact h.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (by
    intro hk
    subst k
    simp at card; omega)) (Nat.prod_primeFactors_dvd k))

theorem certify (n : ℕ) (x y : List ℕ)
    (cert : 3 ≤ n ∧ n ≤ 100 ∧ x.length = n ∧ y.length = n ∧
      y.prod < (([17,31,41,43,73,89,97,109,113,127,137,151,157,193,223,229,233,241,251,257,277,281,283,307,313,331,337,353,397,401,409,431,433,439,449,457,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929] : List ℕ).take n).prod ∧
      (x.IsChain (· < ·) ∧ y.IsChain (· < ·)) ∧
      (x.all fun p => (let b : ℕ := if p < 4 then 1 else if p < 16 then 3 else if p < 256 then 15 else 240;
        decide (2 ≤ p ∧ p < (b+1)*(b+1) ∧ p.gcd b.factorial = 1)) &&
        decide ((x.prod - 1) % (p-1) ≠ 0) &&
        decide (2 ^ ((x.prod - 1) % (p-1)) % p = 1)) = true ∧
      (y.all fun p => (let b : ℕ := if p < 4 then 1 else if p < 16 then 3 else if p < 256 then 15 else 240;
        decide (2 ≤ p ∧ p < (b+1)*(b+1) ∧ p.gcd b.factorial = 1)) && decide ((y.prod - 1) % (p-1) = 0)) = true) :
    A006931 n < a n := by
  obtain ⟨pos,le,lx,ly,cmp,⟨sx,sy⟩,hx,hy⟩ := cert
  have cx (p : ℕ) (hp : p ∈ x) :
      p.Prime ∧ (x.prod - 1) % (p-1) ≠ 0 ∧ 2 ^ ((x.prod - 1) % (p-1)) % p = 1 := by
    have e := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hx p hp)
    exact ⟨trial p (Bool.and_eq_true_iff.mp e.1).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp e.1).2,of_decide_eq_true e.2⟩
  have cy (p : ℕ) (hp : p ∈ y) : p.Prime ∧ p-1 ∣ y.prod - 1 := by
    have e := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hy p hp)
    exact ⟨trial p e.1,Nat.dvd_of_mod_eq_zero (of_decide_eq_true e.2)⟩
  obtain ⟨ex,kx,px⟩ := list_factors x sx (fun p hp => (cx p hp).1)
  obtain ⟨ey,ky,py⟩ := list_factors y sy (fun p hp => (cy p hp).1)
  have upper : A006931 n ≤ y.prod := by
    have sf := (combine y.toFinset (fun p hp => (cy p (List.mem_toFinset.mp hp)).1)
      1 1 (fun _ _ => Nat.ModEq.refl _)).1
    rw [py] at sf
    apply Nat.sInf_le
    exact ⟨sf,by rw [ey,ky,ly],by omega,fun p hp =>
      (cy p (List.mem_toFinset.mp (ey ▸ hp))).2⟩
  have existsX : {k : ℕ | k.primeFactors.card = n ∧ 2 ^ (k - 1) ≡ 1 [MOD k] ∧
      ∀ p ∈ k.primeFactors, ¬ (p - 1 ∣ k - 1)}.Nonempty := by
    refine ⟨x.prod,by rw [ex,kx,lx],?_,?_⟩
    · have e := combine x.toFinset (fun p hp => (cx p (List.mem_toFinset.mp hp)).1)
        (2^(x.prod-1)) 1
      rw [px] at e
      refine (e ?_).2
      intro p hp
      obtain ⟨prime,ne,m⟩ := cx p (List.mem_toFinset.mp hp)
      have nt : p ≠ 2 := by rintro rfl; simp [Nat.mod_one] at ne
      apply (periodic prime nt _).trans
      exact Eq.trans m (Nat.mod_eq_of_lt prime.one_lt).symm
    · rw [ex]
      intro p hp dv
      exact (cx p (List.mem_toFinset.mp hp)).2.1 (Nat.mod_eq_zero_of_dvd dv)
  have h := Nat.sInf_mem existsX
  have low := lower n _ pos h.1 h.2.1 h.2.2
  rw [Nat.sub_eq_zero_of_le le,List.range'_zero,List.prod_nil,mul_one] at low
  exact (upper.trans_lt cmp).trans_le low

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row3 : A006931 3 < a 3 :=
  certify 3 [43,113,127]
    [3,11,17] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row4 : A006931 4 < a 4 :=
  certify 4 [41,43,127,601]
    [7,11,13,41] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row5 : A006931 5 < a 5 :=
  certify 5 [17,31,251,1613,1801]
    [5,7,17,19,73] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row6 : A006931 6 < a 6 :=
  certify 6 [17,31,113,251,277,2113]
    [5,19,23,29,37,137] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row7 : A006931 7 < a 7 :=
  certify 7 [17,43,113,127,439,499,2657]
    [7,13,17,23,31,67,73] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row8 : A006931 8 < a 8 :=
  certify 8 [41,73,89,109,113,337,617,1321]
    [7,11,13,17,31,37,73,163] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row9 : A006931 9 < a 9 :=
  certify 9 [31,41,43,89,113,127,521,1613,2971]
    [7,11,13,17,19,31,37,41,641] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row10 : A006931 10 < a 10 :=
  certify 10 [17,31,43,113,127,277,401,691,1013,2801]
    [11,13,19,29,31,37,41,43,71,127] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row11 : A006931 11 < a 11 :=
  certify 11 [41,43,89,113,137,157,233,281,397,683,1093]
    [5,7,17,19,23,37,53,73,79,89,233] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row12 : A006931 12 < a 12 :=
  certify 12 [31,41,43,89,113,127,233,251,397,881,2113,5801]
    [11,13,17,19,29,37,41,43,61,97,109,127] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row13 : A006931 13 < a 13 :=
  certify 13 [31,41,43,113,127,137,229,251,281,457,1051,1471,1597]
    [11,13,17,19,31,37,43,71,73,97,109,113,127] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row14 : A006931 14 < a 14 :=
  certify 14 [31,41,43,89,113,229,251,281,397,457,601,761,881,2971]
    [7,13,17,19,23,31,37,41,61,67,89,163,193,241] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row15 : A006931 15 < a 15 :=
  certify 15 [31,41,43,113,127,137,157,251,277,683,691,881,1021,1289,1657]
    [11,13,17,19,29,31,41,43,61,71,73,109,113,127,181] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row16 : A006931 16 < a 16 :=
  certify 16 [31,41,43,89,113,127,137,157,251,281,397,601,953,1327,1801,4051]
    [17,19,23,29,31,37,41,43,61,67,71,73,79,97,113,199] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row17 : A006931 17 < a 17 :=
  certify 17 [31,41,43,89,113,157,229,277,281,397,457,521,683,691,1613,1657,1933]
    [13,17,19,23,29,31,37,41,43,61,67,71,73,97,113,127,211] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row18 : A006931 18 < a 18 :=
  certify 18 [31,41,43,89,113,137,157,229,277,397,457,617,683,881,1051,1597,1657,1933]
    [13,17,19,23,29,31,37,41,43,61,67,71,73,97,127,199,281,397] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row19 : A006931 19 < a 19 :=
  certify 19 [89,113,137,151,313,409,457,617,881,1249,1321,1613,2857,3121,3191,3433,6529,7481,9241]
    [13,17,19,23,29,31,37,41,43,61,67,71,73,109,113,127,151,281,353] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row20 : A006931 20 < a 20 :=
  certify 20 [41,113,127,151,337,409,761,881,1321,2143,2281,2857,3121,3301,7481,8191,8317,8893,9241,10337]
    [11,13,17,19,29,31,37,41,43,61,71,73,97,101,109,113,151,181,193,641] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row21 : A006931 21 < a 21 :=
  certify 21 [41,113,307,337,397,457,683,953,1249,2143,2281,2341,2971,3191,3301,4733,4999,8317,8893,9521,10337]
    [13,17,19,23,29,31,37,41,43,61,67,71,73,89,97,113,181,211,241,331,353] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row22 : A006931 22 < a 22 :=
  certify 22 [41,409,457,521,617,683,761,881,2113,2281,2341,3061,3191,3433,4733,7481,7753,8191,8893,9241,10337,11287]
    [13,17,19,23,29,31,37,41,43,61,67,71,73,89,97,101,113,127,181,193,211,1153] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row23 : A006931 23 < a 23 :=
  certify 23 [41,89,113,307,409,457,761,1249,2143,2281,2341,3301,4999,6529,6689,7481,7753,8009,8893,10337,11119,11287,11971]
    [11,13,17,19,29,31,37,41,43,47,61,71,73,101,109,113,127,139,163,211,337,421,541] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row24 : A006931 24 < a 24 :=
  certify 24 [41,89,281,313,409,683,761,881,1321,2129,2143,2281,2341,2857,3061,3191,3433,4733,4999,7481,8317,9241,11119,11287]
    [11,13,17,19,31,37,41,43,47,59,61,71,73,97,101,109,113,127,151,181,211,251,257,631] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row25 : A006931 25 < a 25 :=
  certify 25 [137,151,307,457,521,617,761,881,953,2143,2281,2341,2857,3061,3301,3433,4733,6689,7753,8009,8191,11119,11287,12241,12377]
    [11,13,17,19,29,31,37,41,43,47,61,71,73,101,109,113,127,139,151,181,211,241,281,541,701] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row26 : A006931 26 < a 26 :=
  certify 26 [127,151,281,307,337,457,521,683,881,953,1321,2113,2129,2143,2341,2971,3061,3121,3191,4999,5419,6689,7753,9521,10337,11971]
    [11,17,19,29,31,37,41,43,47,53,61,71,73,79,97,101,109,127,151,157,163,179,271,281,337,433] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row27 : A006931 27 < a 27 :=
  certify 27 [89,313,337,457,617,683,761,1249,1321,2281,2341,2971,3301,4733,4999,6529,6689,7481,7753,8191,8317,9241,9521,11287,11971,12853,13669]
    [13,17,19,23,29,31,37,41,43,61,67,71,73,89,97,101,109,113,127,151,199,211,271,331,337,397,601] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row28 : A006931 28 < a 28 :=
  certify 28 [41,113,137,307,313,337,397,457,521,683,881,1249,2857,3061,3121,3301,4999,5419,6529,6689,7753,8009,8191,8893,9241,9521,10337,11119]
    [13,17,19,23,29,31,37,41,43,61,67,73,89,97,101,109,113,127,151,181,193,199,211,241,257,281,331,449] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row29 : A006931 29 < a 29 :=
  certify 29 [89,137,457,521,683,881,953,1321,2113,2129,2143,2857,2971,3061,3121,3301,3433,4733,4999,5419,7481,7753,8191,8893,10337,11287,11971,12853,14281]
    [17,19,23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,113,127,131,151,157,181,193,271,281,401,433,547] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row30 : A006931 30 < a 30 :=
  certify 30 [41,113,127,281,313,617,683,761,953,1249,1613,2113,2129,2143,2341,2857,2971,3061,4733,5419,6689,7481,8191,8893,9241,9521,10337,11119,11287,13669]
    [11,17,19,29,31,37,41,43,47,53,61,71,73,79,97,101,109,113,127,131,139,157,163,167,241,313,449,461,487,599] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row31 : A006931 31 < a 31 :=
  certify 31 [41,113,127,137,281,307,313,409,457,521,617,953,1249,2113,2143,3061,4999,5419,6529,7481,8009,8893,9241,9521,11287,11971,12241,12377,13669,14323,15809]
    [17,19,23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,109,113,127,131,151,157,163,181,199,211,241,271,353,617] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row32 : A006931 32 < a 32 :=
  certify 32 [89,113,127,137,307,313,337,457,683,761,1321,2113,2143,2281,2857,2971,3061,3121,3301,4733,4999,7753,8009,8893,9521,11119,12241,12377,13669,14323,14449,15809]
    [17,19,23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,109,127,131,151,157,181,193,199,211,241,271,313,331,353,937] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row33 : A006931 33 < a 33 :=
  certify 33 [41,89,113,127,137,397,409,457,521,617,683,761,1249,1321,1613,2281,2341,2857,2971,3191,3433,4733,4999,6689,7481,7753,8009,9241,10337,11287,12377,13669,15913]
    [17,19,23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,109,113,127,131,151,157,163,181,211,271,313,331,337,379,401,911] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row34 : A006931 34 < a 34 :=
  certify 34 [89,113,127,137,151,281,409,457,617,761,881,1613,2113,2129,2143,2281,2341,2971,3121,3191,3433,5419,6529,6689,7481,7753,8191,8317,11971,12377,12853,15913,18089,18481]
    [17,19,29,31,37,41,43,47,53,61,67,71,73,79,89,97,101,109,113,127,131,139,151,157,163,181,193,211,277,281,353,421,487,829] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row35 : A006931 35 < a 35 :=
  certify 35 [41,89,113,127,307,397,409,457,521,881,953,1321,1613,2113,2129,2143,2281,2341,2971,3061,3433,5419,6689,7481,7753,8009,8893,9241,9521,12377,14281,14323,14449,18089,18481]
    [17,19,23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,109,113,127,131,151,157,163,193,199,211,241,251,271,313,331,337,701,1297] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row36 : A006931 36 < a 36 :=
  certify 36 [89,127,151,281,307,337,397,409,457,617,683,953,1249,1613,2113,2143,2341,2857,2971,3121,3191,3301,3433,6529,8009,8317,8893,9521,10337,11119,12377,13669,14281,14449,19267,20231]
    [17,19,23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,109,113,127,131,151,157,163,181,193,199,211,241,271,331,337,353,421,449,463] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row37 : A006931 37 < a 37 :=
  certify 37 [41,89,113,137,307,313,337,397,409,457,617,683,761,1249,1321,2113,2129,2281,2341,3191,4733,6529,7753,8317,8893,9521,11287,12241,12377,13669,14323,15809,15913,18089,19267,20231,20483]
    [17,19,23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,109,113,127,131,151,157,163,181,193,197,199,211,251,271,337,379,397,491,541,911] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row38 : A006931 38 < a 38 :=
  certify 38 [41,137,281,307,313,337,397,409,521,683,1321,1613,2113,2129,2143,2281,2341,2857,2971,3121,3191,3301,6529,6689,8191,8893,9241,9521,10337,11287,12241,12853,14323,15913,18481,19267,20231,20857]
    [17,19,23,31,37,41,43,53,59,61,67,71,73,79,89,97,101,109,113,127,131,151,157,163,167,181,199,241,251,257,331,349,383,401,421,523,577,617] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row39 : A006931 39 < a 39 :=
  certify 39 [41,113,127,137,337,397,409,457,521,761,953,2113,2281,2857,2971,3061,3121,3191,3301,3433,4733,5419,6529,6689,8191,9241,9521,10337,11287,11971,12241,12853,14281,14449,15809,18089,18481,20483,20857]
    [17,19,23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,109,113,127,131,151,157,181,197,199,211,241,281,313,331,337,353,379,401,421,433,577,757] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row40 : A006931 40 < a 40 :=
  certify 40 [113,127,151,281,307,313,397,457,521,617,761,1249,1321,2129,2281,2341,2857,3061,3121,3301,4733,4999,5419,6689,7753,8317,8893,11119,11971,12241,12377,12853,14281,14323,14449,15809,15913,20231,20483,20857]
    [17,19,23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,109,113,127,131,151,157,163,181,193,197,199,211,241,251,271,313,337,353,379,401,541,617,1409] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row41 : A006931 41 < a 41 :=
  certify 41 [137,281,313,409,457,617,683,761,881,1249,1321,1613,2129,2143,2281,2857,2971,3121,3191,4733,5419,6529,6689,7481,8009,8191,8893,11119,12377,12853,13669,14323,15809,15913,18089,18481,19267,20483,20857,21737,21841]
    [17,19,23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,109,113,127,131,151,157,163,181,193,197,199,211,241,257,271,337,353,397,421,449,521,617,757,769] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row42 : A006931 42 < a 42 :=
  certify 42 [89,113,127,137,151,307,337,397,409,457,521,617,761,953,2113,2143,2281,2857,2971,3191,3301,3433,4733,4999,6689,8191,8317,9241,9521,10337,11119,11287,11971,14281,14449,15809,15913,18089,19267,20231,20483,21841]
    [17,19,29,31,37,41,43,47,53,61,67,71,73,79,89,97,101,109,113,127,131,139,151,157,163,181,197,199,211,241,271,277,281,331,337,353,421,433,449,487,547,1153] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row43 : A006931 43 < a 43 :=
  certify 43 [113,127,137,151,281,313,397,521,617,683,881,953,1249,1321,1613,2281,2857,2971,3121,3191,3301,4733,5419,7481,7753,8009,8191,8317,8893,11119,12377,12853,13669,14281,15809,15913,18089,18481,20231,20483,20857,25537,25741]
    [17,19,29,31,37,41,43,47,53,61,67,71,73,79,89,97,101,109,113,127,131,139,151,157,163,193,199,211,241,251,257,271,277,281,331,337,379,397,449,521,547,631,641] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row44 : A006931 44 < a 44 :=
  certify 44 [127,151,281,307,337,409,457,521,617,683,761,881,953,1249,1321,2113,2129,2143,2281,2971,3433,4999,5419,6529,7481,7753,8009,9241,9521,10337,11119,12241,12377,13669,14323,14449,15809,15913,18089,19267,20483,21841,22441,26317]
    [17,19,29,31,37,41,43,47,53,61,67,71,73,79,89,97,101,109,113,127,131,139,151,157,163,181,193,197,199,211,241,277,281,313,379,421,433,463,487,491,599,661,673,859] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row45 : A006931 45 < a 45 :=
  certify 45 [41,89,127,137,151,307,313,337,409,457,617,683,953,1613,2113,2143,2281,2341,2857,3061,3121,3191,3301,3433,4733,6689,7753,8009,8893,11287,12241,12377,12853,13669,14281,15809,15913,18089,20231,20483,22441,25537,25741,26317,29191]
    [17,19,23,29,31,37,41,43,53,61,67,71,73,79,89,101,109,113,127,131,151,157,163,167,181,193,199,211,251,257,271,281,313,331,337,353,379,397,401,421,467,521,541,547,601] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row46 : A006931 46 < a 46 :=
  certify 46 [127,137,151,307,313,521,761,881,953,1249,1613,2113,2129,2857,2971,3121,3191,3433,4733,6529,6689,7481,7753,8009,8191,8317,8893,9241,9521,10337,11287,11971,12377,12853,14281,14323,18089,18481,20231,20483,20857,21841,25537,26317,29191,29641]
    [17,19,23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,109,113,127,131,151,157,163,181,193,197,199,211,241,251,271,281,313,337,379,397,401,433,449,463,541,601,631,641,757] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row47 : A006931 47 < a 47 :=
  certify 47 [41,89,137,151,337,397,457,521,617,683,761,881,1249,2113,2129,2341,2857,2971,3121,3191,3433,4999,6689,7481,7753,8009,8191,8317,8893,10337,11287,11971,12241,12853,13669,14281,14449,15809,15913,18481,20231,20483,21737,21841,22441,25741,29641]
    [17,19,29,31,37,41,43,47,53,61,67,71,73,79,89,97,101,109,113,127,131,139,151,157,163,181,193,197,199,211,257,277,281,313,353,379,397,401,421,433,449,461,463,491,547,631,691] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row48 : A006931 48 < a 48 :=
  certify 48 [41,89,113,127,137,151,281,313,337,397,457,521,617,683,761,881,953,1249,2129,2143,2281,3061,3191,3301,3433,4733,7481,7753,8009,8191,8317,9241,9521,10337,11287,13669,14281,14323,14449,15809,15913,20483,20857,21737,25537,25741,26317,34511]
    [17,19,29,31,37,41,43,47,53,61,67,71,73,79,89,97,101,109,113,127,131,139,151,157,163,181,193,197,199,211,241,257,271,277,313,331,337,379,401,421,433,449,461,463,541,577,617,1009] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row49 : A006931 49 < a 49 :=
  certify 49 [127,137,151,307,397,409,521,617,761,881,1321,1613,2113,2129,2143,2281,2341,2971,3061,3121,3301,4733,4999,5419,6529,6689,7481,8009,8191,8893,9521,11119,11971,12853,13669,14281,14449,15809,15913,18481,19267,20231,20857,21737,21841,25741,29191,32377,34511]
    [17,19,29,31,37,41,43,47,53,61,67,71,73,79,89,97,101,109,113,127,131,139,151,157,163,181,193,197,199,211,241,251,257,271,313,331,337,353,379,433,461,463,491,521,541,577,661,757,1289] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row50 : A006931 50 < a 50 :=
  certify 50 [41,137,151,281,307,337,397,409,953,1249,1321,1613,2113,2129,2143,2281,2341,3061,3121,3433,4733,4999,5419,6529,6689,7481,7753,8009,8317,8893,9521,11119,12241,12377,14323,14449,15809,15913,18089,18481,19267,21737,21841,25537,25741,26317,29191,29641,34511,42841]
    [17,19,31,37,41,43,47,53,59,61,67,71,73,79,89,97,101,109,113,131,139,151,157,163,167,181,193,197,199,211,233,241,251,257,271,281,313,331,353,401,421,433,463,491,547,577,601,617,691,937] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row51 : A006931 51 < a 51 :=
  certify 51 [41,113,127,137,337,397,457,521,617,683,881,953,1321,1613,2113,2129,2281,2857,2971,3061,3121,3301,4999,5419,6689,8009,8191,9241,10337,11971,12241,12377,12853,13669,14281,14323,18089,19267,20231,20483,20857,21737,21841,22441,25537,25741,26317,29641,34511,35491,43691]
    [19,29,31,37,41,43,47,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,139,151,157,163,181,193,199,211,239,241,251,257,281,307,313,331,337,353,379,397,409,433,443,541,601,613,617,641,691] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row52 : A006931 52 < a 52 :=
  certify 52 [89,127,137,151,281,307,313,397,457,521,617,683,761,2113,2143,2281,2341,2971,3061,3191,3301,4733,4999,5419,6529,7481,7753,8009,8893,9241,9521,10337,11119,11971,12241,12377,13669,14323,14449,15913,18089,18481,20483,22441,25537,26317,29191,29641,34511,35491,43691,43759]
    [19,29,31,37,41,43,47,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,139,151,157,163,181,193,199,211,239,241,257,271,277,281,307,313,337,353,397,401,409,433,461,463,547,601,641,643,857,1051] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row53 : A006931 53 < a 53 :=
  certify 53 [41,89,113,127,137,151,337,397,409,521,617,683,761,881,953,1249,1321,2129,2143,2341,2857,3061,3301,3433,4999,5419,6689,7481,8009,8191,8317,8893,9521,10337,11119,11287,11971,12241,12853,14281,14449,18089,18481,19267,21737,22441,25537,29641,32377,34511,35491,42841,43691]
    [19,29,31,37,41,43,47,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,139,151,163,167,181,193,197,199,211,239,241,257,277,281,307,313,331,337,353,379,397,401,409,433,449,499,541,547,601,1093,1297] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row54 : A006931 54 < a 54 :=
  certify 54 [41,89,127,137,151,281,307,313,337,397,457,521,683,761,953,1321,2113,2143,2281,2341,2857,2971,3061,3121,3191,3301,4733,5419,8009,8191,8893,9521,10337,11119,11287,12241,12853,13669,14449,15809,18089,18481,19267,20483,20857,21737,25537,25741,32377,35491,42841,43691,43759,45697]
    [19,23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,163,181,193,197,199,211,239,241,251,257,271,281,307,313,331,353,379,401,409,421,449,491,521,577,601,641,661,673,677,1051] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row55 : A006931 55 < a 55 :=
  certify 55 [41,89,127,337,457,521,683,881,953,1249,1321,1613,2143,2281,2341,2857,2971,3061,3121,3191,3433,5419,6689,8317,9241,10337,11119,11971,12241,12853,13669,14281,14323,14449,15809,19267,20483,20857,21737,21841,22441,25537,25741,26317,29191,29641,32377,34511,35491,42841,43691,43759,44201,45697,47737]
    [19,23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,167,181,193,199,211,239,241,251,257,271,281,283,307,331,337,353,379,397,401,409,443,449,491,499,521,541,547,659,673,701,953] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row56 : A006931 56 < a 56 :=
  certify 56 [41,113,127,151,307,337,409,457,521,617,683,761,881,953,1249,1321,2113,2129,2341,2857,2971,3061,3191,3301,4733,4999,5419,7481,7753,8191,8317,8893,9241,11287,11971,12853,13669,14281,14323,15809,18481,19267,20231,20483,20857,21737,21841,25537,25741,26317,29641,34511,35491,43759,44201,47737]
    [19,23,31,37,41,43,53,59,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,163,181,193,197,199,211,233,239,241,251,257,271,281,283,307,313,337,353,359,379,401,421,463,487,521,523,547,617,673,911,919,1009] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row57 : A006931 57 < a 57 :=
  certify 57 [41,89,113,127,137,151,281,307,397,409,457,521,683,881,953,1321,2113,2143,2281,2341,2857,2971,3121,3191,3301,3433,4999,7753,8009,8317,8893,9241,9521,10337,12241,12853,14281,14323,14449,15913,18089,18481,20231,21737,21841,25537,25741,26317,29191,32377,34511,35491,42841,43759,44201,47737,51001]
    [19,31,37,41,43,47,53,59,61,67,71,73,79,89,97,101,103,109,113,127,131,137,139,151,157,163,181,193,197,199,211,233,239,241,251,271,277,281,307,313,337,349,353,397,401,409,433,449,461,463,601,617,631,691,751,919,1123] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row58 : A006931 58 < a 58 :=
  certify 58 [41,89,113,127,137,337,397,409,457,617,761,953,1249,1321,1613,2113,2143,2341,2857,2971,3061,3301,4999,5419,6529,6689,7481,8009,8317,8893,9241,9521,10337,11119,11971,12853,14281,14323,14449,15809,18089,18481,19267,20231,20483,21841,22441,25537,25741,26317,29191,29641,32377,34511,42841,43691,44201,51481]
    [19,31,37,41,43,47,53,59,61,67,71,73,79,89,97,101,103,109,113,127,131,137,139,151,157,163,167,181,193,197,199,211,233,239,241,257,271,277,281,313,331,379,397,401,409,421,433,443,461,463,491,521,601,661,673,881,919,1123] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row59 : A006931 59 < a 59 :=
  certify 59 [89,113,127,151,281,307,397,457,521,881,953,1249,1321,1613,2113,2129,2143,2281,2857,3061,3191,4733,4999,6529,6689,8191,8317,8893,9521,10337,11119,11287,12241,12377,12853,14281,14449,15809,18089,18481,19267,20231,20483,20857,21737,22441,25537,25741,26317,29641,32377,34511,35491,42841,44201,45697,47737,52361,54721]
    [19,29,31,37,41,43,47,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,163,167,181,193,197,199,211,239,241,251,257,271,277,281,307,313,331,337,353,397,401,409,421,449,487,499,521,541,547,577,631,701,811,911,1321] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row60 : A006931 60 < a 60 :=
  certify 60 [89,113,127,307,313,337,397,409,457,683,761,881,1249,1321,1613,2113,2129,2143,2341,3061,3191,3301,3433,5419,6689,7481,7753,8009,8191,8317,8893,9241,9521,10337,11287,12377,12853,13669,14323,14449,15809,15913,18089,18481,20483,21737,21841,22441,25537,25741,26317,29191,29641,32377,34511,43691,43759,51001,51481,54721]
    [19,29,31,37,41,43,47,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,139,151,157,163,167,181,193,197,199,211,239,241,251,257,271,277,281,307,313,331,337,397,409,433,443,461,463,491,521,541,547,613,631,673,727,811,1321,1873] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row61 : A006931 61 < a 61 :=
  certify 61 [41,89,137,151,307,313,397,409,457,521,617,683,881,953,1249,2129,2143,2281,2857,2971,3061,3121,3191,3433,4733,5419,6529,6689,7481,7753,8009,8191,8317,8893,9521,10337,11119,11971,12241,13669,14281,14323,15809,15913,18089,20231,20857,21841,22441,25537,25741,26317,29191,29641,35491,43691,43759,47737,51481,54721,56101]
    [19,29,31,37,41,43,47,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,139,151,157,163,167,181,193,197,199,211,239,241,251,257,271,277,281,307,313,331,337,353,379,401,421,433,449,461,463,487,521,547,599,601,673,751,829,883,2689] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row62 : A006931 62 < a 62 :=
  certify 62 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6689,6841,7489,8009,8317,9001,9241,11119,11251,12101,12377,13001,14281,14323,14449,15809,18089,19801]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,443,457,463,521,541,571,577,613,647,661,757,911,919,937,953,1123,1301,1429] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row63 : A006931 63 < a 63 :=
  certify 63 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,7001,8317,9001,9521,10337,11251,11287,11467,12101,12241,12377,12601,14281,14323,15401,17137,18089,19267]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,541,577,613,617,647,757,859,911,953,1021,1051,1093,1249,1483] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row64 : A006931 64 < a 64 :=
  certify 64 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,7001,7481,8101,9001,9241,10337,11119,11251,11467,12241,12853,13751,14323,15809,18481,19267,20231,20857]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,463,547,571,577,601,613,617,631,661,673,937,953,991,1009,1093,1321,1483] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row65 : A006931 65 < a 65 :=
  certify 65 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7723,7753,8009,8101,8317,9241,9521,11287,12853,13001,13751,14281,15401,15809,15913,19001,21001]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,601,613,617,647,673,761,1051,1249,1301,1429,1483,1601] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row66 : A006931 66 < a 66 :=
  certify 66 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7481,7489,7723,8009,8101,9001,9521,11119,11251,11287,13001,13669,14449,18481,19801,20483,20857,21061]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,541,547,571,613,631,661,673,761,881,911,937,953,1093,1123,1249,1597,1801] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row67 : A006931 67 < a 67 :=
  certify 67 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7723,8009,8317,9001,9241,11287,11467,12101,12601,13001,13669,15401,18089,18481,19001,19267,21001,21737]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,547,571,577,601,631,647,701,757,761,911,919,937,1009,1201,1429,1597,1871] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row68 : A006931 68 < a 68 :=
  certify 68 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7753,8009,8317,9001,9521,10337,11287,12241,12377,12601,14281,15401,15913,17137,17551,21001,21061,21737]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,547,571,577,617,647,661,673,761,859,881,919,953,1051,1093,1217,1361,1429,1531] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row69 : A006931 69 < a 69 :=
  certify 69 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8101,9001,11119,11287,11467,12241,13669,14323,14449,15809,17137,18481,20231,21061,21841,22441]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,631,647,673,701,757,881,919,937,1009,1093,1123,1217,1327,1901] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row70 : A006931 70 < a 70 :=
  certify 70 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,9241,9521,10337,11251,12377,12853,13001,13751,15913,17137,17551,19001,19267,20483,21061,21737,22441]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,577,613,617,647,673,701,761,911,919,937,953,991,1051,1123,1217,1321,1361,1601] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row71 : A006931 71 < a 71 :=
  certify 71 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8101,9001,9521,11251,12241,12377,12601,13001,15913,17551,19001,19801,20857,21061,21737,22441,23311,23801]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,647,673,701,757,761,881,919,991,1123,1217,1249,1531,1597,1901] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row72 : A006931 72 < a 72 :=
  certify 72 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,11467,12241,12377,12853,13001,14323,15401,15809,15913,17137,18481,19001,19267,19801,20857,21841,22441]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,647,661,757,761,859,881,919,937,953,991,1123,1171,1483,1601,1801,1873] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row73 : A006931 73 < a 73 :=
  certify 73 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,10337,11119,11251,11467,12377,12601,12853,13669,15401,17137,17551,18089,19267,20857,21061,21737,21841,22441]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,617,631,647,661,673,757,761,881,937,953,991,1009,1093,1201,1531,1871,1951,2003] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row74 : A006931 74 < a 74 :=
  certify 74 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9521,11119,11467,12101,12601,12853,13001,13669,14281,15809,15913,17551,19001,19267,20231,20857,21841,23801]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,647,673,701,761,859,881,911,937,1123,1171,1249,1301,1327,1429,1483,1531,1951] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row75 : A006931 75 < a 75 :=
  certify 75 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,11287,11467,12101,12601,13669,13751,14281,15809,17137,18089,19801,21737,21841,22441,23311,24571,26317]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,701,757,761,919,937,991,1009,1021,1093,1217,1327,1873,2017,2053,2113] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row76 : A006931 76 < a 76 :=
  certify 76 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,11119,11251,12241,12601,12853,14281,14449,15401,17137,17551,19267,20857,21061,22441,23311,23801,26317]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,661,673,701,761,859,919,937,953,991,1051,1123,1201,1249,1327,1361,2053,2081,2129] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row77 : A006931 77 < a 77 :=
  certify 77 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,13001,13669,14281,14323,15809,15913,17137,19267,20231,21001,21737,21841,23311,23801,25309,26317]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,761,859,881,911,919,953,1009,1051,1123,1201,1249,1429,1483,1601,1901,2003] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row78 : A006931 78 < a 78 :=
  certify 78 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11287,11467,12601,14281,14323,17137,17551,20231,20483,21001,22441,23311,25309,26317,28001,29191,29641]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,761,881,1009,1051,1093,1171,1201,1301,1361,1483,1531,1597,1601,2003,2081,2129] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row79 : A006931 79 < a 79 :=
  certify 79 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,12101,12601,13669,14323,14449,17137,19801,20231,20857,21001,21061,21841,23801,25309,25537,26317,29641,30493]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,761,859,937,953,991,1009,1093,1123,1201,1249,1327,1361,1531,1597,1901,2161,2281] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row80 : A006931 80 < a 80 :=
  certify 80 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,12101,13001,14281,14449,15809,18481,19001,19801,20231,20857,21061,22441,23801,24571,25537,26317,28001]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,911,937,953,991,1051,1123,1171,1201,1217,1249,1321,1601,1873,2003,2113] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row81 : A006931 81 < a 81 :=
  certify 81 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12601,12853,13751,17551,19267,19801,21001,21061,22441,23311,23801,25537,26317,29641,30493,32377,34511]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,859,881,911,919,937,953,991,1021,1051,1093,1123,1201,1321,1531,1873,2003,2017,2311] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row82 : A006931 82 < a 82 :=
  certify 82 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12241,12601,13669,14281,17137,17551,19001,19801,21001,21061,21841,22441,24571,25309,29191,32377,35201]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,919,937,991,1051,1171,1201,1217,1249,1361,1429,1601,1873,1951,2281,2341] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row83 : A006931 83 < a 83 :=
  certify 83 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12377,12853,13669,15913,17551,18089,19001,20231,20857,23311,24571,25537,26317,28001,30493,32377,35201,35491]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,937,991,1021,1051,1217,1321,1327,1361,1483,1531,1601,1873,2003,2053,2081,2311] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row84 : A006931 84 < a 84 :=
  certify 84 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12241,13001,13669,13751,14449,15401,15913,18089,18481,19801,20857,21841,22441,23801,24571,25309,26317,32377,34511]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,919,937,953,1021,1051,1093,1123,1249,1321,1361,1483,1873,1901,1951,2143,2311,2521] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row85 : A006931 85 < a 85 :=
  certify 85 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12241,12377,12853,14281,15913,17137,18089,18481,19001,19801,20483,21001,21841,22441,26317,29191,29641,32377,35803,36721]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,937,953,1009,1021,1051,1171,1201,1217,1249,1301,1429,1483,1597,1801,1873,2053,2081,2129] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row86 : A006931 86 < a 86 :=
  certify 86 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12241,12377,12601,13001,13751,14281,14449,17551,19267,20231,21001,21737,23801,24571,25537,29191,29641,30493,32377,35491,36721]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,919,937,953,991,1093,1123,1217,1249,1321,1429,1531,1597,1601,1901,1951,2017,2161,2341,2381] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row87 : A006931 87 < a 87 :=
  certify 87 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12241,12377,12601,12853,13669,13751,14323,15401,15809,19001,20231,21737,22441,23801,25309,29191,29641,30493,32377,34511,35491,39551]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,919,937,953,991,1009,1051,1123,1201,1217,1249,1301,1361,1483,1531,1871,1901,2003,2017,2053,2143] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row88 : A006931 88 < a 88 :=
  certify 88 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12241,12377,12601,12853,13001,13751,14323,14449,15401,15809,17551,18089,19001,19801,20483,20857,21841,23311,25309,29641,35803,36721,38611]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,919,937,953,991,1009,1051,1123,1171,1201,1217,1249,1321,1327,1361,1531,1601,1901,1951,2311,2341,2521] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row89 : A006931 89 < a 89 :=
  certify 89 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12241,12377,12601,12853,13001,13669,13751,14281,15401,15913,18089,20231,20857,21001,23311,24571,28001,29191,29641,30493,35491,36721,39551,42373]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,919,937,953,991,1009,1021,1093,1123,1171,1217,1249,1301,1531,1597,1601,1801,2081,2129,2143,2521,2801,2851] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row90 : A006931 90 < a 90 :=
  certify 90 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12241,12377,12601,12853,13001,13669,13751,14323,14449,18089,19267,20231,20483,21001,21841,23311,28001,29191,32377,34511,35201,36721,38611,41801,42841]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,919,937,953,991,1009,1021,1093,1171,1201,1217,1249,1321,1327,1429,1483,1531,1601,1901,2053,2143,2341,2857,2861] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row91 : A006931 91 < a 91 :=
  certify 91 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12241,12377,12601,12853,13001,13669,13751,14281,14449,15401,15913,17137,17551,19001,20483,21061,23311,25309,25537,28001,30493,32377,34511,35491,41801,43691]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,919,937,953,991,1009,1021,1051,1093,1171,1217,1301,1321,1429,1597,1801,1871,1951,2017,2053,2081,2143,2381,2731,2927] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row92 : A006931 92 < a 92 :=
  certify 92 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12241,12377,12601,12853,13001,13669,13751,14281,14323,15401,15913,17137,17551,19001,20857,21001,21737,21841,23311,24571,25309,26317,29191,30493,32377,35201,43691]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,919,937,953,991,1009,1021,1051,1093,1171,1201,1249,1327,1429,1483,1601,1801,1873,1901,1951,2053,2129,2143,2161,2281,2927] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row93 : A006931 93 < a 93 :=
  certify 93 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12241,12377,12601,12853,13001,13669,13751,14281,14323,14449,15401,15809,18481,19001,19267,20483,21737,23311,24571,25537,28001,29191,29641,35201,35803,38611,41801,44201]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,919,937,953,991,1009,1021,1051,1093,1123,1171,1201,1217,1249,1321,1327,1361,1601,1873,2003,2053,2113,2281,2311,2341,2377,2551] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row94 : A006931 94 < a 94 :=
  certify 94 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12241,12377,12601,12853,13001,13669,13751,14281,14323,14449,15401,15809,15913,17137,18481,21737,21841,22441,23801,24571,25537,29641,34511,35491,35803,36721,39551,42841,44201]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,919,937,953,991,1009,1021,1051,1093,1123,1171,1201,1217,1321,1327,1361,1871,1873,1901,1951,2017,2113,2143,2281,2311,2341,2851,2857] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row95 : A006931 95 < a 95 :=
  certify 95 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12241,12377,12601,12853,13001,13669,13751,14281,14323,14449,15401,15809,15913,19267,21001,22441,24571,25309,25537,28001,30493,32377,35491,35803,36721,38611,42373,42841,44201,47501]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,919,937,953,991,1009,1021,1051,1093,1123,1171,1201,1301,1429,1531,1597,1601,1801,1871,1951,2003,2017,2081,2129,2143,2161,2381,2927,3061] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row96 : A006931 96 < a 96 :=
  certify 96 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12241,12377,12601,12853,13001,13669,13751,14281,14323,14449,15401,15809,15913,18481,19001,20231,21001,22441,23801,24571,25309,30493,32377,35201,35803,36721,41801,42373,42841,45697,47737]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,919,937,953,991,1009,1021,1051,1093,1123,1171,1201,1249,1301,1321,1327,1429,1801,1871,1901,2017,2081,2129,2161,2281,2377,2521,2731,2801,2851] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row97 : A006931 97 < a 97 :=
  certify 97 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12241,12377,12601,12853,13001,13669,13751,14281,14323,14449,15401,15809,15913,17137,18089,18481,19001,19267,20231,21841,24571,26317,29191,29641,32377,35201,35803,38611,39551,41801,44201,45697]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,919,937,953,991,1009,1021,1051,1093,1123,1171,1201,1217,1301,1327,1483,1531,1597,1601,1801,1871,1951,2017,2053,2129,2143,2161,2377,2521,2801,2857] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row98 : A006931 98 < a 98 :=
  certify 98 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12241,12377,12601,12853,13001,13669,13751,14281,14323,14449,15401,15809,15913,17137,17551,18481,19801,21061,22441,24571,26317,29191,30493,32377,35201,35491,35803,36721,41801,42373,44201,45697,47737]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,919,937,953,991,1009,1021,1051,1093,1123,1171,1201,1217,1249,1321,1327,1361,1429,1483,1601,1801,1871,1951,2113,2281,2341,2377,2381,2521,2731,2851,2861] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row99 : A006931 99 < a 99 :=
  certify 99 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12241,12377,12601,12853,13001,13669,13751,14281,14323,14449,15401,15809,15913,17137,17551,18089,19001,19801,20483,21737,21841,22441,23311,25537,26317,34511,35201,35491,39551,44201,47251,47501,47737,51001]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,919,937,953,991,1009,1021,1051,1093,1123,1171,1201,1217,1249,1301,1321,1361,1483,1531,1597,1801,1871,1873,2053,2081,2143,2161,2341,2521,2927,2971,3121,3361] (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row100 : A006931 100 < a 100 :=
  certify 100 [41,73,89,109,113,137,281,313,337,409,457,521,601,617,683,761,881,919,937,953,1201,1249,1321,1613,1801,2113,2129,2281,2521,2857,2971,3001,3121,3191,3433,4051,4201,4733,4999,5347,5419,6121,6427,6529,6553,6689,6841,7001,7351,7481,7489,7723,7753,8009,8101,8317,9001,9241,9521,10337,11119,11251,11287,11467,12101,12241,12377,12601,12853,13001,13669,13751,14281,14323,14449,15401,15809,15913,17137,17551,18089,18481,19001,19267,19801,20483,21061,21841,22441,23311,24571,25309,25537,30493,35491,43691,47501,47737,47881,51481]
    [23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,151,157,181,191,193,199,211,229,239,241,271,281,307,313,331,337,353,379,397,401,409,419,421,433,443,449,457,463,521,541,547,571,577,601,613,617,631,647,661,673,701,757,761,859,881,911,919,937,953,991,1009,1021,1051,1093,1123,1171,1201,1217,1249,1301,1321,1327,1483,1531,1597,1601,1801,1871,1873,1951,2003,2053,2113,2143,2311,2551,2971,3041,3169] (by decide +kernel)

/- All indices through 100, extending both b-files. The rows prove inequalities without a minimality search. -/
set_option maxHeartbeats 1000000 in
theorem through100 (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 100) : A006931 n < a n := by
  interval_cases n
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
  · exact row95
  · exact row96
  · exact row97
  · exact row98
  · exact row99
  · exact row100

private lemma ord_iff (m e : ℕ) :
    orderOf (2 : ZMod m) ∣ e ↔ 2^e ≡ 1 [MOD m] := by
  rw [orderOf_dvd_iff_pow_eq_one,← ZMod.natCast_eq_natCast_iff]
  simp

/-- The exponent for every prime power may be replaced by the same
proper divisor of p-1, independently of its multiplicity. -/
theorem local_powers (k : ℕ) (pos : 0 < k) (odd : Odd k) :
    2^(k-1) ≡ 1 [MOD k] ↔ ∀ p e : ℕ, Nat.Prime p → p^(e+1) ∣ k →
      2^((p-1).gcd (k-1)) ≡ 1 [MOD p^(e+1)] := by
  constructor
  · intro h p e hp div
    have pd : p ∣ k := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero e)) div
    have cp := Nat.Coprime.of_dvd_right div (Nat.coprime_two_left.mpr odd)
    have u := Nat.ModEq.pow_totient cp
    rw [Nat.totient_prime_pow_succ hp] at u
    have per := (ord_iff _ _).mpr u
    have r := (ord_iff _ _).mpr (h.of_dvd div)
    have a : k.Coprime (k-1) := (Nat.coprime_self_sub_right pos).mpr (Nat.coprime_one_right _)
    have v := Nat.dvd_gcd per r
    rw [((Nat.Coprime.of_dvd_left pd a).pow_left e).gcd_mul_left_cancel] at v
    exact (ord_iff _ _).mp v
  · intro h
    have one : 1 ≤ 2^(k-1) := Nat.succ_le_of_lt (by positivity)
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' one).mpr
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ k).mpr
    intro p e hp div
    cases e with
    | zero => simp
    | succ e =>
      refine (Nat.modEq_iff_dvd' one).mp (Nat.ModEq.symm ?_)
      apply (ord_iff _ _).mp
      exact dvd_trans ((ord_iff _ _).mpr (h p e hp div)) (Nat.gcd_dvd_right _ _)

theorem admissible_iff (k : ℕ) (pos : 0 < k) :
    (2^(k-1) ≡ 1 [MOD k] ∧ ∀ p ∈ k.primeFactors, ¬ (p-1 ∣ k-1)) ↔
    ∀ p e : ℕ, Nat.Prime p → p^(e+1) ∣ k →
      (p-1).gcd (k-1) < p-1 ∧ 2^((p-1).gcd (k-1)) ≡ 1 [MOD p^(e+1)] := by
  have oo (bad : ∀ p ∈ k.primeFactors, ¬ (p-1 ∣ k-1)) : Odd k := by
    apply Nat.odd_iff.mpr
    by_contra h
    have m : 2 ∈ k.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_mod_eq_zero (by omega),pos.ne'⟩
    exact bad 2 m (by simp)
  constructor
  · rintro ⟨con,bad⟩ p e hp div
    have pd : p ∣ k := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero e)) div
    have nd := bad p (Nat.mem_primeFactors.mpr ⟨hp,pd,pos.ne'⟩)
    exact ⟨lt_of_le_of_ne (Nat.gcd_le_left _ (Nat.sub_pos_of_lt hp.one_lt))
      (fun eq => nd (Nat.gcd_eq_left_iff_dvd.mp eq)),
      (local_powers k pos (oo bad)).mp con p e hp div⟩
  · intro h
    have bad : ∀ p ∈ k.primeFactors, ¬ (p-1 ∣ k-1) := by
      intro p hp dv
      have lt := (h p 0 (Nat.prime_of_mem_primeFactors hp)
        (by simpa using Nat.dvd_of_mem_primeFactors hp)).1
      exact lt.ne (Nat.gcd_eq_left dv)
    exact ⟨(local_powers k pos (oo bad)).mpr (fun p e hp d => (h p e hp d).2),bad⟩

/-- Existence in the unverified tail, by local prime power conditions. -/
def H1 : Prop :=
  ∀ n : ℕ, 101 ≤ n → ∃ k : ℕ, k.primeFactors.card = n ∧
    ∀ p e : ℕ, Nat.Prime p → p^(e+1) ∣ k →
      (p-1).gcd (k-1) < p-1 ∧ 2^((p-1).gcd (k-1)) ≡ 1 [MOD p^(e+1)]

theorem available (h : H1) (n : ℕ) (hn : 101 ≤ n) :
    {k : ℕ | k.primeFactors.card = n ∧ 2 ^ (k - 1) ≡ 1 [MOD k] ∧
      ∀ p ∈ k.primeFactors, ¬ (p - 1 ∣ k - 1)}.Nonempty := by
  obtain ⟨k,card,hk⟩ := h n hn
  have pos : 0 < k := by
    by_contra! bad
    have : k = 0 := by omega
    subst k
    simp at card
    omega
  exact ⟨k,card,(admissible_iff k pos).mpr hk⟩

/-- Descent to a smaller Korselt witness. It suffices to test only
products at or above the explicit lower bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 101 ≤ n →
    {c : ℕ | Squarefree c ∧ c.primeFactors.card = n ∧ 2 ≤ n ∧
      ∀ p ∈ c.primeFactors, p-1 ∣ c-1}.Nonempty →
    ∀ k : ℕ, k.primeFactors.card = n →
    (∀ p e : ℕ, Nat.Prime p → p^(e+1) ∣ k →
      (p-1).gcd (k-1) < p-1 ∧ 2^((p-1).gcd (k-1)) ≡ 1 [MOD p^(e+1)]) →
    ([17,31,41,43,73,89,97,109,113,127,137,151,157,193,223,229,233,241,251,257,277,281,283,307,313,331,337,353,397,401,409,431,433,439,449,457,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929] : List ℕ).prod *
      (List.range' 931 (n - 100) 2).prod ≤ k →
    ∃ c : ℕ, c < k ∧ Squarefree c ∧ c.primeFactors.card = n ∧
      ∀ p ∈ c.primeFactors, p-1 ∣ c-1

theorem suffices_tail (h : H1) (d : H2) : ∀ n : ℕ, 3 ≤ n → A006931 n < a n := by
  intro n hn
  by_cases small : n ≤ 100
  · exact through100 n hn small
  have big : 101 ≤ n := by omega
  have w := Nat.sInf_mem (available h n big)
  have card : (a n).primeFactors.card = n := w.1
  have pos : 0 < a n := by
    by_contra! bad
    rw [show a n = 0 by omega] at card
    simp at card
    omega
  let C := {c : ℕ | Squarefree c ∧ c.primeFactors.card = n ∧ 2 ≤ n ∧
      ∀ p ∈ c.primeFactors, p-1 ∣ c-1}
  by_cases ex : C.Nonempty
  · have bound := lower n (a n) hn card w.2.1 w.2.2
    rw [List.take_of_length_le (show ([17,31,41,43,73,89,97,109,113,127,137,151,157,193,223,229,233,241,251,257,277,281,283,307,313,331,337,353,397,401,409,431,433,439,449,457,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929] : List ℕ).length ≤ n from
      le_trans (by decide : ([17,31,41,43,73,89,97,109,113,127,137,151,157,193,223,229,233,241,251,257,277,281,283,307,313,331,337,353,397,401,409,431,433,439,449,457,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929] : List ℕ).length ≤ 101) big)] at bound
    obtain ⟨c,lt,sf,sz,dv⟩ := d n big ex (a n) card ((admissible_iff _ pos).mp w.2) bound
    exact lt_of_le_of_lt (show A006931 n ≤ c from Nat.sInf_le ⟨sf,sz,by omega,dv⟩) lt
  · change sInf C < a n
    rw [Set.not_nonempty_iff_eq_empty.mp ex,Nat.sInf_empty]
    exact pos

theorem exact_split : (∀ n : ℕ, 3 ≤ n → A006931 n < a n) ↔ H1 ∧ H2 := by
  refine ⟨?_,fun h => suffices_tail h.1 h.2⟩
  intro prop
  constructor
  · intro n hn
    have pos : 0 < a n := lt_of_le_of_lt (Nat.zero_le _) (prop n (by omega))
    have ex : {k : ℕ | k.primeFactors.card = n ∧ 2 ^ (k - 1) ≡ 1 [MOD k] ∧
      ∀ p ∈ k.primeFactors, ¬ (p - 1 ∣ k - 1)}.Nonempty := by
      by_contra absent
      unfold a at pos
      rw [Set.not_nonempty_iff_eq_empty.mp absent,Nat.sInf_empty] at pos
      omega
    have m := Nat.sInf_mem ex
    exact ⟨a n,m.1,(admissible_iff _ pos).mp m.2⟩
  · intro n hn ex k card localTest _
    have pos : 0 < k := by
      by_contra! bad
      have : k = 0 := by omega
      subst k
      simp at card
      omega
    have le : a n ≤ k := Nat.sInf_le ⟨card,(admissible_iff _ pos).mpr localTest⟩
    have w := Nat.sInf_mem ex
    exact ⟨A006931 n,lt_of_lt_of_le (prop n (by omega)) le,w.1,w.2.1,w.2.2.2⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a316908.main := suffices_tail

end OMA.R_oeis_a316908_R1
