import OMAReductions.R_oeis_a352233_R1

-- Reduction oeis-a352233.R1.H2.R1 of step oeis-a352233.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a352233_R1_H2_R1

open OMA.S_oeis_a352233 Finset
/-- Lower bound for the number of two-position survivors of the sieve
by primes up to floor(n^(2/5)). The product accounts for one forbidden
class at odd primes dividing n and two classes at the other odd primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 524288 ≤ n → n%2=0 →
    let z := Nat.nthRoot 5 (n^2)
    let S := (Ioo z (n-z)).filter (fun x => x.Coprime z.factorial ∧ (n-x).Coprime z.factorial)
    let V : ℚ := ∏ i ∈ range ((z-1)/2),
      let p := 2*i+3
      if p.Prime then (p-(if p ∣ n then 1 else 2) : ℚ) / p else 1
    3 * ((n : ℚ)/2 * V) ≤ 4 * (S.card : ℚ)

/-- An upper bound for a sum of sifted progression counts. At each
prime q in the next range, sieve y and n-qy in the interval q ≤ y < (n-z)/q. -/
def H2 : Prop :=
  ∀ n : ℕ, 524288 ≤ n → n%2=0 →
    let z := Nat.nthRoot 5 (n^2)
    let Q := (Ioc z n.sqrt).filter Nat.Prime
    let T := fun q : ℕ => (Icc q ((n-z-1)/q)).filter
      (fun y => y.Coprime z.factorial ∧ (n-q*y).Coprime z.factorial)
    let V : ℚ := ∏ i ∈ range ((z-1)/2),
      let p := 2*i+3
      if p.Prime then (p-(if p ∣ n then 1 else 2) : ℚ) / p else 1
    3 * ((∑ q ∈ Q, (T q).card : ℕ) : ℚ) ≤ (n : ℚ)/2 * V

-- A deliberately coarse cutoff bound suffices for the absolute count.
theorem rough_cutoff {n z : ℕ} (hn : 524288 ≤ n) (hz : z^5 ≤ n^2) :
    512*(z+1) ≤ n := by
  by_cases h : z < 1024
  · omega
  have hh : (32*z^2)^2 ≤ n^2 := by
    calc
      _ = 1024*z^4 := by ring
      _ ≤ z*z^4 := Nat.mul_le_mul_right _ (by omega)
      _ = z^5 := by ring
      _ ≤ n^2 := hz
  have hx : 32*z^2 ≤ n := by
    by_contra! hlt
    exact not_lt.mpr hh (Nat.pow_lt_pow_left hlt (by decide))
  nlinarith

-- Replacing each odd local factor at p by (p-2)/p, even for
-- nonprimes, leaves a telescoping product.
theorem product_floor (n k : ℕ) :
    1 ≤ (2*(k : ℚ)+1) * ∏ i ∈ range k,
      let p := 2*i+3
      if p.Prime then (p-(if p ∣ n then 1 else 2) : ℚ) / p else 1 := by
  let f := fun i : ℕ =>
    let p := 2*i+3
    if p.Prime then (p-(if p ∣ n then 1 else 2) : ℚ) / p else 1
  change 1 ≤ (2*(k : ℚ)+1) * ∏ i ∈ range k, f i
  induction k with
  | zero => simp
  | succ k ih =>
    let a := (∏ i ∈ range k, f i)
    have ha : 0 ≤ a := by
      by_contra! h
      have hx := mul_neg_of_pos_of_neg (by positivity : (0 : ℚ)<2*k+1) h
      change 1 ≤ (2*(k : ℚ)+1)*a at ih
      linarith
    have hf : 2*(k : ℚ)+1 ≤ (2*(k : ℚ)+3)*f k := by
      unfold f
      dsimp only
      split
      · push_cast
        rw [mul_div_cancel₀ _ (by positivity)]
        split <;> linarith
      · linarith
    rw [prod_range_succ,Nat.cast_succ]
    exact ih.trans (by
      convert mul_le_mul_of_nonneg_right hf ha using 1
      ring)

theorem scale_floor {n z : ℕ} (hn : 524288 ≤ n) (hz : z^5 ≤ n^2) :
    256 ≤ (n : ℚ)/2 * ∏ i ∈ range ((z-1)/2),
      let p := 2*i+3
      if p.Prime then (p-(if p ∣ n then 1 else 2) : ℚ) / p else 1 := by
  let k := (z-1)/2
  let V : ℚ := ∏ i ∈ range k,
    let p := 2*i+3
    if p.Prime then (p-(if p ∣ n then 1 else 2) : ℚ) / p else 1
  change 256 ≤ (n : ℚ)/2 * V
  have h : 1 ≤ (2*(k : ℚ)+1)*V := product_floor n k
  have hV : 0 ≤ V := by
    by_contra! hh
    linarith [mul_neg_of_pos_of_neg (by positivity : (0 : ℚ)<2*k+1) hh]
  have hu := rough_cutoff hn hz
  have hx : 512*(2*(k : ℚ)+1) ≤ n := by
    exact_mod_cast (show 512*(2*k+1) ≤ n by unfold k; omega)
  nlinarith [mul_le_mul_of_nonneg_right hx hV]

theorem odd_bound {n : ℕ} (hn : n%2=1) : (goldbachReps n).card ≤ 1 := by
  have sub : goldbachReps n ⊆ {2} := by
    intro p h
    obtain ⟨_,hp,hq,hpq⟩ := mem_filter.mp h
    rw [mem_singleton]
    rcases hp.eq_two_or_odd with h|h
    · exact h
    have h0 := hp.two_le
    rcases hq.eq_two_or_odd with g|g <;> omega
  exact (card_le_card sub).trans (by simp)

-- An surviving composite x has a prime factor q above the cutoff.
-- Use its least prime factor to write x=qy with the cofactor y≥q.
theorem comp_factor {n z x : ℕ} (hz : 0 < z) (hl : z < x) (hu : x < n-z)
    (hc : x.Coprime z.factorial) (hr : (n-x).Coprime z.factorial)
    (h : ¬ x.Prime) :
    ∃ q : ℕ, q ∈ (Ioc z n.sqrt).filter Nat.Prime ∧
      x ∈ (((Icc q ((n-z-1)/q)).filter
        (fun y => y.Coprime z.factorial ∧ (n-q*y).Coprime z.factorial)).image (q*·)) := by
  let q := x.minFac
  have hp : q.Prime := Nat.minFac_prime (by omega)
  have hq : 2 ≤ q := hp.two_le
  have hd : q ∣ x := Nat.minFac_dvd _
  have hsq : q*q ≤ x := by rw [← sq]; exact Nat.minFac_sq_le_self (by omega) h
  have hzp : z < q := by
    by_contra! hle
    have hdiv := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hle)
    rw [hc.gcd_eq_one] at hdiv
    exact hp.not_dvd_one hdiv
  refine ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hzp,Nat.le_sqrt.mpr (by omega)⟩,hp⟩,?_⟩
  obtain ⟨y,hy⟩ := hd
  have hlo : q ≤ y := Nat.le_of_mul_le_mul_left (c := q) (by omega) (by omega)
  have hhi : y ≤ (n-z-1)/q := by
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    omega
  have hcy : y.Coprime z.factorial :=
    Nat.Coprime.of_dvd_left (by rw [hy]; exact dvd_mul_left _ _) hc
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo,hhi⟩, hcy, hy ▸ hr⟩,hy.symm⟩

-- Cover every surviving position by an unordered prime pair, a
-- counted multiple, or its reflection. Diagonal coincidences only help.
theorem cover_both (n z : ℕ) (hz : 0 < z) :
    let S := (Ioo z (n-z)).filter (fun x => x.Coprime z.factorial ∧ (n-x).Coprime z.factorial)
    let Q := (Ioc z n.sqrt).filter Nat.Prime
    let T := fun q : ℕ => (Icc q ((n-z-1)/q)).filter
      (fun y => y.Coprime z.factorial ∧ (n-q*y).Coprime z.factorial)
    S.card ≤ 2*(goldbachReps n).card + 2*∑ q ∈ Q, (T q).card := by
  intro S Q T
  let G := goldbachReps n
  let B := Q.biUnion (fun q => (T q).image (q*·))
  let R := fun x : ℕ => n-x
  have flip : ∀ x ≤ n, R (R x) = x := fun x h => Nat.sub_sub_self h
  have sub : S ⊆ (G ∪ G.image R) ∪ (B ∪ B.image R) := by
    intro x hx
    obtain ⟨hm,hc,hr⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ioo.mp hm
    have hflip : n-(n-x) = x := by omega
    by_cases hp : x.Prime
    · by_cases hq : (n-x).Prime
      · refine mem_union.mpr (.inl (mem_union.mpr ?_))
        rcases le_total x (n-x) with h|h
        · exact .inl (mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hq,h⟩)
        · refine .inr (mem_image.mpr ⟨n-x,?_,flip x (by omega)⟩)
          exact mem_filter.mpr ⟨mem_range.mpr (by omega),hq,by rwa [hflip],by omega⟩
      · refine mem_union.mpr (.inr (mem_union.mpr (.inr (mem_image.mpr ⟨n-x,?_,flip x (by omega)⟩))))
        exact mem_biUnion.mpr (comp_factor hz (by omega) (by omega) hr (by rwa [hflip]) hq)
    · exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_biUnion.mpr
        (comp_factor hz hl hu hc hr hp)))))
  have hB : B.card ≤ ∑ q ∈ Q, (T q).card :=
    card_biUnion_le.trans (sum_le_sum fun q _ => card_image_le)
  have twice (U : Finset ℕ) : (U ∪ U.image R).card ≤ 2*U.card :=
    (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _)
  have h := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (twice G) (twice B)))
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hB) _)

-- If E=nV/2 then S-2 sum T ≥ (3/4-2/3) E = E/12 > 20.
theorem many_large (h1 : H1) (h2 : H2) {n : ℕ} (hn : 524288 ≤ n)
    (he : n%2=0) : 11 ≤ (goldbachReps n).card := by
  let z := Nat.nthRoot 5 (n^2)
  let S := (Ioo z (n-z)).filter (fun x => x.Coprime z.factorial ∧ (n-x).Coprime z.factorial)
  let Q := (Ioc z n.sqrt).filter Nat.Prime
  let T := fun q : ℕ => (Icc q ((n-z-1)/q)).filter
    (fun y => y.Coprime z.factorial ∧ (n-q*y).Coprime z.factorial)
  let V : ℚ := ∏ i ∈ range ((z-1)/2),
    let p := 2*i+3
    if p.Prime then (p-(if p ∣ n then 1 else 2) : ℚ) / p else 1
  have h5 : z^5 ≤ n^2 := Nat.pow_nthRoot_le_iff.mpr (.inl (by decide))
  have hz : 1 ≤ z := (Nat.le_nthRoot_iff (by decide : 5 ≠ 0)).mpr (by norm_num; nlinarith)
  have h0 : 256 ≤ (n : ℚ)/2 * V := scale_floor hn h5
  have lo : 3 * ((n : ℚ)/2 * V) ≤ 4 * (S.card : ℚ) := h1 n hn he
  have hi : 3 * ((∑ q ∈ Q, (T q).card : ℕ) : ℚ) ≤ (n : ℚ)/2 * V := h2 n hn he
  have total : S.card ≤ 2*(goldbachReps n).card + 2*∑ q ∈ Q, (T q).card := cover_both n z hz
  by_contra! h
  have hh : S.card ≤ 20 + 2*∑ q ∈ Q, (T q).card := by omega
  have hh' : (S.card : ℚ) ≤ 20 + 2*((∑ q ∈ Q, (T q).card : ℕ) : ℚ) := by exact_mod_cast hh
  linarith

-- Use the binary geometric sum with bits at multiples of d. Starting
-- the mask at 2d leaves d itself unmarked.
theorem repunit {d : ℕ} (hd : 0 < d) (m : ℕ) :
    (2^(d*(m+1))-1)/(2^d-1) = 1 + (((2^(d*m)-1)/(2^d-1)) <<< d) := by
  have h1 : 1 < 2^d := Nat.one_lt_two_pow hd.ne'
  have h2 : 1 ≤ 2^(d*m) := Nat.one_le_pow _ _ (by omega)
  have hdiv : 2^d-1 ∣ 2^(d*m)-1 := by
    simpa only [← pow_mul, one_pow] using Nat.sub_dvd_pow_sub_pow (2^d) 1 m
  apply Nat.div_eq_of_eq_mul_right (by omega)
  rw [Nat.shiftLeft_eq, Nat.mul_succ, pow_add, Nat.mul_add, Nat.mul_one,
    ← Nat.mul_assoc, Nat.mul_div_cancel' hdiv]
  rw [Nat.sub_mul,one_mul]
  have h3 := Nat.mul_le_mul_right (2^d) h2
  omega

theorem every_d {d m j : ℕ} (hd : 0 < d) (hj : j < m) :
    ((2^(d*m)-1)/(2^d-1)).testBit (d*j) = true := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [repunit hd]
    let a := ((2^(d*m)-1)/(2^d-1)) <<< d
    have ha : a % 2 = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      unfold a
      rw [Nat.shiftLeft_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ hd.ne') _
    cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.testBit_zero]
      change decide ((1+a)%2=1) = true
      exact decide_eq_true (by omega)
    | succ j =>
      have ht : a.testBit (d*(j+1)) = true := by
        unfold a
        rw [Nat.testBit_shiftLeft, Nat.mul_succ, Nat.add_sub_cancel, ih (by omega)]
        simp
      change (1+a).testBit (d*(j+1)) = true
      have hy : 0 < d*(j+1) := by positivity
      obtain ⟨t, he⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
      rw [he,Nat.testBit_succ] at ht ⊢
      rwa [show (1+a)/2 = a/2 by omega]

theorem multiple_mark {d N x : ℕ} (hd : 2 ≤ d) (hx : x < N)
    (h : d ∣ x) (hm : d^2 ≤ x) :
    ((((2^(d*(N/d+1))-1)/(2^d-1)) <<< (2*d))).testBit x = true := by
  obtain ⟨k, rfl⟩ := h
  have hk : 2 ≤ k := by
    by_contra! hh
    nlinarith
  have hq : k ≤ N/d := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  rw [Nat.testBit_shiftLeft, show d*k-2*d=d*(k-2) by rw [Nat.mul_sub]; ring_nf]
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by nlinarith, every_d (by omega) (by omega)⟩

theorem marked {l : List ℕ} {F : ℕ → ℕ} {d x : ℕ}
    (hd : d ∈ l) (h : (F d).testBit x = true) :
    (l.foldr (fun i ac => F i ||| ac) 3).testBit x = true := by
  induction l with
  | nil => simp at hd
  | cons a l ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hd with hh|hh
    · exact Or.inl (hh ▸ h)
    · exact Or.inr (ih hh)

theorem sieve {L N : ℕ} (hle : N ≤ (L+1)^2) {x : ℕ}
    (h : (let F := fun d : ℕ => ((2^(d*(N/d+1))-1)/(2^d-1)) <<< (2*d)
          let C := ((List.range (L+1)).filter (fun i => decide i.Prime)).foldr
            (fun d ac => F d ||| ac) 3
          ((2^N-1) &&& ((2^N-1) ^^^ C)).testBit x = true)) :
    x.Prime := by
  let F := fun d : ℕ => ((2^(d*(N/d+1))-1)/(2^d-1)) <<< (2*d)
  let l := (List.range (L+1)).filter (fun i => decide i.Prime)
  let C := l.foldr (fun d ac => F d ||| ac) 3
  change ((2^N-1) &&& ((2^N-1) ^^^ C)).testBit x = true at h
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq] at h
  have hnot : C.testBit x ≠ true := by
    intro hh
    have h1 := h.2
    rw [hh,decide_eq_true h.1] at h1
    contradiction
  have small (j : ℕ) (hj : j < 2) (w : List ℕ) :
      (w.foldr (fun d ac => F d ||| ac) 3).testBit j = true := by
    induction w with
    | nil => change (3 : ℕ).testBit j = true; interval_cases j <;> decide
    | cons a w ih =>
      rw [List.foldr_cons,Nat.testBit_or,ih]
      simp
  have hx : 2 ≤ x := by
    by_contra! hn
    exact hnot (small _ hn _)
  by_contra hh
  have h2 := Nat.minFac_sq_le_self (by omega) hh
  have h3 := Nat.minFac_prime (by omega : x ≠ 1)
  have h4 : x.minFac < L+1 := by
    by_contra! hb
    have h5 := Nat.pow_le_pow_left hb 2
    omega
  have hmem : x.minFac ∈ l :=
    List.mem_filter.mpr ⟨List.mem_range.mpr h4, decide_eq_true h3⟩
  exact hnot (marked (F := F) hmem (multiple_mark h3.two_le h.1 (Nat.minFac_dvd x) h2))

-- Row j keeps a bit at total n only if there are j distinct smaller
-- primes giving pairs at n. Shifting right first drops complements below p,
-- so a pair is used once even when the two primes are equal.
theorem count_bits {P N : ℕ} (prime : ∀ x, P.testBit x = true → x.Prime)
    (n : ℕ) {l : List ℕ} (hn : l.Nodup) (hp : ∀ p ∈ l, p.Prime) (j : ℕ)
    (hit : ((l.foldr (fun (p : ℕ) (f : ℕ → ℕ) (k : ℕ) =>
      if k = 0 then f 0 else f k ||| (f (k-1) &&& ((P >>> p) <<< (2*p))))
      (fun k => if k = 0 then 2^N-1 else 0)) j).testBit n = true) :
    j ≤ (l.toFinset ∩ goldbachReps n).card := by
  induction l generalizing j with
  | nil =>
    by_cases h : j = 0
    · omega
    simp [h] at hit
  | cons p l ih =>
    obtain ⟨hnew,hnd⟩ := List.nodup_cons.mp hn
    specialize ih hnd (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    cases j with
    | zero => omega
    | succ j =>
      rw [List.foldr_cons] at hit
      rw [if_neg (Nat.succ_ne_zero j),Nat.testBit_or, Bool.or_eq_true,
        Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq, Nat.testBit_shiftRight, Nat.succ_sub_one] at hit
      rw [List.toFinset_cons]
      rcases hit with h|⟨h,hle,hq⟩
      · apply le_trans (ih _ h)
        exact Finset.card_le_card (by
          intro x hx
          obtain ⟨hx1,hx2⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx1,hx2⟩)
      · have hq' := prime _ hq
        rw [show p+(n-2*p)=n-p by omega] at hq'
        have hmem : p ∈ goldbachReps n := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_,hq',by omega⟩
          exact hp _ (by simp)
        have heq : insert p l.toFinset ∩ goldbachReps n =
            insert p (l.toFinset ∩ goldbachReps n) := by
          ext i
          by_cases h : i=p
          · simp [h,hmem]
          · simp [h]
        rw [heq, Finset.card_insert_of_notMem (by simp [hnew])]
        exact Nat.succ_le_succ (ih _ h)

theorem mask_read {A N n : ℕ} (hl : 634 ≤ n) (hu : n < N) (he : n%2=0) (hN : N%2=0)
    (h : (A &&& (((2^(N-634)-1)/3) <<< 634)) = ((2^(N-634)-1)/3) <<< 634) :
    A.testBit n = true := by
  have hm : (((2^(N-634)-1)/3) <<< 634).testBit n = true := by
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hl,?_⟩
    rw [show N-634 = 2*((N-634)/2) by omega,show n-634 = 2*((n-634)/2) by omega]
    exact every_d (d:=2) (by decide) (by omega)
  have eq := congrArg (fun x : ℕ => x.testBit n) h
  simp only [Nat.testBit_and,hm,Bool.and_true] at eq
  exact eq

-- The outer certificate masks just the even totals starting at 634.
-- Restricting the smaller prime to at most 1549 suffices for this range.
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem finite_range {n : ℕ} (hl : 634 ≤ n) (hu : n < 524288) (he : n%2=0) :
    11 ≤ (goldbachReps n).card := by
  let N : ℕ := 524288
  let F := fun d : ℕ => ((2^(d*(N/d+1))-1)/(2^d-1)) <<< (2*d)
  let C := ((List.range (725+1)).filter (fun i => decide i.Prime)).foldr
    (fun d ac => F d ||| ac) 3
  let P := (2^N-1) &&& ((2^N-1) ^^^ C)
  let l := (List.range 1550).filter (fun i => P.testBit i)
  let A := l.foldr (fun (p : ℕ) (f : ℕ → ℕ) (k : ℕ) =>
    if k = 0 then f 0 else f k ||| (f (k-1) &&& ((P >>> p) <<< (2*p))))
    (fun k => if k = 0 then 2^N-1 else 0)
  let M := ((2^(N-634)-1)/3) <<< 634
  have cert : A 11 &&& M = M := by
    unfold M A l P C F N
    decide +kernel
  have sound : ∀ x, P.testBit x = true → x.Prime := by
    intro x h
    exact sieve (L:=725) (N:=N) (by decide) h
  have ha : (A 11).testBit n = true := mask_read (N:=N) hl hu he (by decide) cert
  have hn : l.Nodup := List.nodup_range.filter _
  have hp : ∀ p ∈ l, p.Prime := fun p h => sound p (List.mem_filter.mp h).2
  exact le_trans (count_bits (N:=N) sound n hn hp 11 ha) (Finset.card_le_card Finset.inter_subset_right)

theorem main : H1 → H2 → OMA.R_oeis_a352233_R1.H2 := by
  intro h1 h2 n hn
  change (goldbachReps n).card = 10 at hn
  by_contra! h
  have he : n%2=0 := by
    by_contra! hodd
    have := odd_bound (n:=n) (by omega)
    omega
  by_cases hlarge : 524288 ≤ n
  · have := many_large h1 h2 hlarge he
    omega
  · have := finite_range (n:=n) (by omega) (by omega) he
    omega

end OMA.R_oeis_a352233_R1_H2_R1
