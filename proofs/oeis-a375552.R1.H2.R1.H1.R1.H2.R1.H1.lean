import OMAReductions.R_oeis_a375552_R1_H2_R1_H1_R1_H2_R1

-- Credit: @s618392 (step oeis-a375552.R1.H2.R1.H1.R1.H2.R1.H1 has the same statement; proof copied from merged proofs/oeis-a375552.R2.H1.R1.H2.R1.H1.lean, credit lines of its authors kept below)

-- Credit: @Falcury (AI-assisted). Original statement by @max-otc.
-- Source: https://oeis.org/A375552
-- Source: https://oeis.org/A375553
/- For every input prime p < 10000, certify the existence of the LEAST
   working prime q. Record its first appearances in order. This computes
   the first 30 terms of A375552 including the two prepended primes.
   The search bound q ≤ 139 is attained. -/
namespace FirstSuffix

def sieve (U : ℕ) : ℕ :=
    let V := (1 <<< U : ℕ) - 1
    let stripe := fun d : ℕ => ((1 <<< (d * ((U-1)/d + 1)) : ℕ) - 1) / ((1 <<< d : ℕ) - 1)
    let keep := fun d : ℕ => (List.range 55).all fun k =>
      decide (d = k+2 ∨ d % (k+2) ≠ 0)
    let strike := fun (x i : ℕ) =>
      let d := 2*i+3
      if keep d then x ||| (stripe d <<< (d + (i+1))) else x
    (List.range 1599).foldl strike 1 ^^^ V


def bit (P i : ℕ) : Bool :=
  ((P >>> (i / 32768 * 32768)) % (1 <<< 32768)).testBit (i % 32768)

def readBit (P i : ℕ) := i == 2 || (i % 2 == 1 && bit P (i/2))

def candidate (P p q : ℕ) : Bool :=
  readBit P q && readBit P ((p+q)*(if q < 10 then 10 else if q < 100 then 100 else 1000) + q)

def least (P p : ℕ) := ((List.range 140).find? (candidate P p)).getD 0

def insertNew (s : List ℕ) (q : ℕ) := if s.contains q then s else s ++ [q]

def scan (P : ℕ) : ℕ → ℕ × List ℕ
  | 0 => (0,[])
  | p+1 =>
    let s := scan P p
    if readBit P p then (s.1 + 1, insertNew s.2 (least P p)) else s

def recorded : List ℕ := [3,7,19,31,11,17,13,29,23,41,47,139,61,37,53,67,59,43,89,103,109,83,73,97,79,101,71,131]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 4500000 in
theorem computation : scan (sieve 5070000) 10000 = (1229,recorded) := by
  decide +kernel

-- Credit: @Cube-Oakley. The geometric mask and union lemmas below are adapted from
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404475
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404290
-- Our new prime sieve stores odd numbers only and starts each strike at 3d.
-- See also the larger all-integer sieve in our A111677 proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406995
lemma stripe_bit {U d i : ℕ} (hd : 0 < d) (hi : i < U) :
    let stripe := fun d : ℕ => ((1 <<< (d * ((U-1)/d + 1)) : ℕ) - 1) / ((1 <<< d : ℕ) - 1)
    (stripe d).testBit i = true ↔ d ∣ i := by
  intro stripe
  let g := fun k : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun _ t => 2^d * t + 1) k
  have gs (k : ℕ) : g (k+1) = 2^d * g k + 1 := rfl
  have gb (k j : ℕ) : (g k).testBit j = true ↔ ∃ t < k, j = d * t := by
    induction k generalizing j with
    | zero => change (0 : ℕ).testBit j = true ↔ _; simp
    | succ k ih =>
      have h : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
      rw [gs, Nat.testBit_two_pow_mul_add _ h]
      split
      next hj =>
        rw [show (1:ℕ) = 2^0 by decide, Nat.testBit_two_pow, decide_eq_true_eq]
        constructor
        · rintro rfl
          exact ⟨0, by omega, by simp⟩
        · rintro ⟨_|t, _, ht⟩
          · simpa using ht.symm
          · rw [Nat.mul_succ] at ht
            omega
      next hj =>
        rw [ih]
        constructor
        · rintro ⟨t, ht, e⟩
          exact ⟨t+1, by omega, by rw [Nat.mul_succ]; omega⟩
        · rintro ⟨_|t, ht, e⟩
          · simp at e
            omega
          · exact ⟨t, by omega, by rw [Nat.mul_succ] at e; omega⟩
  have ge (k : ℕ) : (2^d-1) * g k + 1 = 2^(d*k) := by
    induction k with
    | zero => simp [g]
    | succ k ih =>
      rw [gs, Nat.mul_succ d k, pow_add, ← ih]
      have h : 2^d - 1 + 1 = (2:ℕ)^d := Nat.sub_add_cancel
        (Nat.succ_le_of_lt (pow_pos (by decide : (0 : ℕ) < 2) d))
      calc
        _ = ((2^d - 1) * g k) * 2^d + (2^d - 1 + 1) := by ring
        _ = _ := by rw [h]; ring
  have h : 0 < (2:ℕ)^d-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hd.ne')
  simp only [stripe, Nat.shiftLeft_eq, one_mul]
  rw [← ge, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ h]
  rw [gb ((U - 1) / d + 1) i]
  constructor
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr
      (by rw [Nat.mul_comm]; omega)), rfl⟩

/-- A union of masks constructed by traversing the first k indices. -/
lemma union_bit (op : ℕ → ℕ → ℕ) (i : ℕ) (Q : ℕ → Prop) (init : ℕ)
    (h : ∀ x j, (op x j).testBit i = true ↔ x.testBit i = true ∨ Q j) (k : ℕ) :
    ((List.range k).foldl op init).testBit i = true ↔
      init.testBit i = true ∨ ∃ j < k, Q j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h, ih]
    constructor
    · rintro ((h₀ | ⟨j,hj,hq⟩) | hk)
      · exact .inl h₀
      · exact .inr ⟨j, by omega, hq⟩
      · exact .inr ⟨k, by omega, hk⟩
    · rintro (h₀ | ⟨j,hj,hq⟩)
      · exact .inl (.inl h₀)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact .inl (.inr ⟨j, hlt, hq⟩)
      · exact .inr hq


lemma bit_ok (P i : ℕ) : bit P i = P.testBit i := by
  have general (k : ℕ) (hk : 0 < k) :
      ((P >>> (i / k * k)) % (1 <<< k)).testBit (i % k) = P.testBit i := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow,
      decide_eq_true (Nat.mod_lt i hk), Bool.true_and, Nat.testBit_shiftRight, Nat.div_add_mod' i k]
  exact general 32768 (by decide)

/-- At position m the candidate is 2m+1. The odd multiples of d starting at
3d have positions d+(d-1)/2, 2d+(d-1)/2, ... . -/
lemma odd_sieve {U m : ℕ} (hU : U ≤ 5120000) (hm : m < U) :
    (sieve U).testBit m = true ↔ Nat.Prime (2*m+1) := by
  unfold sieve
  let V := (1 <<< U : ℕ) - 1
  let stripe := fun d : ℕ => ((1 <<< (d * ((U-1)/d + 1)) : ℕ) - 1) / ((1 <<< d : ℕ) - 1)
  let keep := fun d : ℕ => (List.range 55).all fun k =>
    decide (d = k+2 ∨ d % (k+2) ≠ 0)
  let strike := fun (x i : ℕ) =>
    let d := 2*i+3
    if keep d then x ||| (stripe d <<< (d + (i+1))) else x
  change (((List.range 1599).foldl strike 1) ^^^ V).testBit m = true ↔ _
  have hv : V.testBit m = true := by
    simp [V, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hm]
  have safe {d : ℕ} (hp : d.Prime) : keep d = true := by
    unfold keep
    refine List.all_eq_true.mpr ?_
    intro k _
    apply decide_eq_true
    by_cases h : d = k+2
    · exact .inl h
    · apply Or.inr
      intro hdiv
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hdiv) with h1 | h1
      · omega
      · exact h h1.symm
  have step (x i : ℕ) :
      (strike x i).testBit m = true ↔ x.testBit m = true ∨
        (keep (2*i+3) = true ∧ 2*i+3+(i+1) ≤ m ∧ 2*i+3 ∣ m - (2*i+3+(i+1))) := by
    have hd : (stripe (2*i+3)).testBit (m - (2*i+3+(i+1))) = true ↔
        2*i+3 ∣ m - (2*i+3+(i+1)) := stripe_bit (by omega) (by omega : m - (2*i+3+(i+1)) < U)
    by_cases hk : keep (2*i+3) = true
    · simp [strike, hk, Nat.testBit_shiftLeft,hd]
    · simp [strike, hk]
  have h := union_bit strike m (fun i => keep (2*i+3) = true ∧
    2*i+3+(i+1) ≤ m ∧ 2*i+3 ∣ m - (2*i+3+(i+1))) 1 step 1599
  have init : (1 : ℕ).testBit m = true ↔ m = 0 := by
    rw [show (1:ℕ) = 2^1-1 by decide, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  rw [init] at h
  rw [Nat.testBit_xor, hv, Bool.xor_true, Bool.not_eq_true', ← Bool.not_eq_true, h]
  constructor
  · intro hn
    by_contra hc
    let d := Nat.minFac (2*m+1)
    have hm0 : m ≠ 0 := fun h0 => hn (.inl h0)
    have hp : d.Prime := Nat.minFac_prime (by omega)
    have hl : d ^ 2 ≤ 2*m+1 := Nat.minFac_sq_le_self (by omega) hc
    have hd : d ∣ 2*m+1 := Nat.minFac_dvd _
    have ho : ¬ 2 ∣ d := fun h2 => (by omega : ¬ 2 ∣ 2*m+1) (h2.trans hd)
    have h2 := hp.two_le
    have h3 : 3 ≤ d := by omega
    have h4 : 3*d ≤ 2*m+1 := by nlinarith
    have hu : d ≤ 3199 := by nlinarith
    let i := d/2-1
    have he : 2*i+3 = d := by omega
    apply hn
    refine .inr ⟨i, by omega, ?_⟩
    rw [he]
    refine ⟨safe hp, by omega, ?_⟩
    apply (hp.coprime_iff_not_dvd.mpr (by intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega : ¬ d ∣ 2)).dvd_of_dvd_mul_left
    rw [show 2 * (m - (d+(i+1))) = 2*m + 1 - 3*d by omega]
    exact Nat.dvd_sub hd (dvd_mul_left _ _)
  · rintro hp (rfl | ⟨i,_,_,hle,hd⟩)
    · exact (by decide : ¬ Nat.Prime (2*0+1)) hp
    have hd' : 2*i+3 ∣ 2*m+1 := by
      rw [show 2*m+1 = 2*(m-(2*i+3+(i+1))) + 3*(2*i+3) by omega]
      exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_left _ _)
    exact (Nat.prime_def_lt'.mp hp).2 (2*i+3) (by omega) (by omega) hd'

lemma prime_ok {n : ℕ} (hn : n < 10140000) :
    readBit (sieve 5070000) n = true ↔ n.Prime := by
  rw [readBit, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, bit_ok,
    odd_sieve (by decide) (by omega)]
  constructor
  · rintro (rfl | ⟨ho,hp⟩)
    · exact Nat.prime_two
    · rwa [show 2*(n/2)+1 = n by omega] at hp
  · intro hp
    rcases hp.eq_two_or_odd with h|h
    · exact .inl h
    · refine .inr ⟨h,?_⟩
      rwa [show 2*(n/2)+1 = n by omega]

open OMA.S_oeis_a375552
open scoped Classical

lemma decimal {q : ℕ} (h : q < 140) (hp : q.Prime) :
    (if q < 10 then 10 else if q < 100 then 100 else 1000) =
      10 ^ (Nat.digits 10 q).length := by
  have h₀ := (Nat.lt_digits_length_iff (k := 0) (by decide : 1 < 10) q).mpr
    (by rw [pow_zero]; exact hp.pos)
  have h₁ := Nat.digits_length_le_iff (k := 1) (by decide : 1 < 10) q
  have h₂ := Nat.digits_length_le_iff (k := 2) (by decide : 1 < 10) q
  have h₃ := (Nat.digits_length_le_iff (k := 3) (by decide : 1 < 10) q).mpr
    (by norm_num; omega)
  norm_num at h₁ h₂
  split_ifs
  · rw [show (Nat.digits 10 q).length = 1 by omega]
    rfl
  · rw [show (Nat.digits 10 q).length = 2 by omega]
    rfl
  · rw [show (Nat.digits 10 q).length = 3 by omega]
    rfl

lemma candidate_ok {p q : ℕ} (hp : p < 10000) (hq : q < 140) :
    candidate (sieve 5070000) p q = true ↔ q.Prime ∧ (cat (p+q) q).Prime := by
  rw [candidate,Bool.and_eq_true,prime_ok (by omega),prime_ok (by split_ifs <;> omega)]
  exact and_congr_right fun h => by rw [decimal hq h,cat]

lemma least_ok {p : ℕ} (hp : p < 10000) (hprime : p.Prime)
    (h : least (sieve 5070000) p ≠ 0) :
    let q := least (sieve 5070000) p
    q.Prime ∧ (cat (p+q) q).Prime ∧ q = b (Nat.count Nat.Prime p) := by
  unfold least at *
  cases he : (List.range 140).find? (candidate (sieve 5070000) p) with
  | none => exact (h (by rw [he]; rfl)).elim
  | some q =>
    have hq := List.mem_range.mp (List.mem_of_find?_eq_some he)
    have hit := (candidate_ok hp hq).mp (List.find?_some he)
    refine ⟨hit.1,hit.2,?_⟩
    rw [b,Nat.nth_count hprime]
    let T := {r : ℕ | r.Prime ∧ (cat (p+r) r).Prime}
    change q = sInf T
    exact le_antisymm (by
      have hm := Nat.sInf_mem (show T.Nonempty from ⟨q,hit⟩)
      obtain ⟨_,i,hi,eq,no⟩ := List.find?_eq_some_iff_getElem.mp he
      simp only [List.getElem_range] at eq no
      by_contra! hlt
      have er := no (sInf T) (by omega)
      rw [(candidate_ok hp (hlt.trans hq)).mpr hm] at er
      exact Bool.false_ne_true er) (Nat.sInf_le (show q ∈ T from hit))

def Valid (n : ℕ) (s : List ℕ) : Prop :=
  (∀ i < n, (b i).Prime ∧ (cat (Nat.nth Nat.Prime i + b i) (b i)).Prime) ∧
  (∀ q : ℕ, q ∈ s ↔ ∃ i < n, b i = q) ∧
  s.length = Nat.count (fun i => i ∈ firstIdx) n ∧
  ∀ j (hj : j < s.length), c (j+2) = s[j]

lemma extend {n : ℕ} {s : List ℕ} (h : Valid n s)
    (good : (b n).Prime ∧ (cat (Nat.nth Nat.Prime n + b n) (b n)).Prime) :
    Valid (n+1) (insertNew s (b n)) := by
  obtain ⟨old,mem,len,order⟩ := h
  have fresh : n ∈ firstIdx ↔ b n ∉ s := by
    rw [mem]
    simp [firstIdx]
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · exact good
    · exact old j lt
  · intro q
    have hu : q ∈ insertNew s (b n) ↔ q ∈ s ∨ q = b n := by
      by_cases hb : b n ∈ s
      · simp [insertNew,hb]; exact fun hq => hq.symm ▸ hb
      · simp [insertNew,hb]
    rw [hu,mem]
    constructor
    · rintro (⟨j,hj,e⟩|rfl)
      · exact ⟨j,by omega,e⟩
      · exact ⟨n,by omega,rfl⟩
    · rintro ⟨j,hj,e⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
      · exact .inr e.symm
      · exact .inl ⟨j,lt,e⟩
  · rw [Nat.count_succ]
    by_cases hb : b n ∈ s <;> simp [insertNew,hb,fresh,len]
  · unfold insertNew
    split
    · exact order
    next hn =>
      have hn' := fresh.mpr (mt List.contains_iff_mem.mpr hn)
      intro j hj
      by_cases hlt : j < s.length
      · rw [List.getElem_append_left hlt]
        exact order j hlt
      · simp only [List.length_append,List.length_cons,List.length_nil] at hj
        have eq : j = s.length := by omega
        subst j
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        change c (s.length+2) = b n
        rw [len,c,Nat.nth_count hn']

/-- Zero is a sentinel for failure. Once inserted, it cannot disappear. -/
lemma invariant (p : ℕ) (hp : p ≤ 10000) :
    let t := scan (sieve 5070000) p
    t.1 = Nat.count Nat.Prime p ∧ (0 ∉ t.2 → Valid t.1 t.2) := by
  induction p with
  | zero => simp [scan,Valid]
  | succ p ih =>
    obtain ⟨len,old⟩ := ih (by omega)
    simp only [scan,Nat.count_succ,prime_ok (by omega : p < 10140000)]
    by_cases h : p.Prime
    · simp only [if_pos h]
      refine ⟨congrArg (· + 1) len, ?_⟩
      intro hz
      let s := (scan (sieve 5070000) p).2
      let q := least (sieve 5070000) p
      change 0 ∉ insertNew s q at hz
      have hh : 0 ∉ s ∧ q ≠ 0 := by
        by_cases hq : q ∈ s
        · simp [insertNew,hq] at hz
          exact ⟨hz,fun he => hz (he ▸ hq)⟩
        · simpa [insertNew,hq,eq_comm] using hz
      have ho := old hh.1
      obtain ⟨h₁,h₂,eq⟩ := least_ok hp h hh.2
      rw [len] at ho ⊢
      rw [eq]
      apply extend ho
      rw [Nat.nth_count h, ← eq]
      exact ⟨h₁,h₂⟩
    · simp only [if_neg h,Nat.add_zero]
      exact ⟨len,old⟩

theorem certified : Valid 1229 recorded := by
  have inv := invariant 10000 le_rfl
  rw [computation] at inv
  exact inv.2 (by decide)

theorem first_appearances (j : ℕ) (h : j < 28) : c (j+2) = recorded[j] :=
  certified.2.2.2 j h

theorem range_iff (q : ℕ) : (∃ i < 1229, b i = q) ↔ q ∈ recorded :=
  (certified.2.1 q).symm

theorem sharp : (∀ i < 1229, b i ≤ 139) ∧ ∃ i < 1229, b i = 139 := by
  refine ⟨?_,(range_iff _).mpr (by decide)⟩
  intro i hi
  have h : ∀ q ∈ recorded, q ≤ 139 := by decide
  exact h _ ((range_iff _).mp ⟨i,hi,rfl⟩)

/-- The least prime still missing after adjoining 2 and 5 is 107. -/
theorem first_gap :
    (∀ q < 107, Nat.Prime q → q = 2 ∨ q = 5 ∨ ∃ i < 1229, b i = q) ∧
    Nat.Prime 107 ∧ ¬ ∃ i < 1229, b i = 107 := by
  simp only [range_iff]
  have h : ∀ q : Fin 107, Nat.Prime q.val → q.val = 2 ∨ q.val = 5 ∨ q.val ∈ recorded := by
    decide +kernel
  exact ⟨fun q hq => h ⟨q,hq⟩,by decide,by decide⟩

end FirstSuffix

theorem OMA.solution : OMA.R_oeis_a375552_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n _ hu
  exact ⟨OMA.S_oeis_a375552.b n, FirstSuffix.certified.1 n (by omega)⟩

