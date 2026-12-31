import OMAStatements.S_oeis_a280406

-- Credit: @dchaplinsky

/-!
# An overlap threshold for the strict records in A280406

For s = 6m+2a-3 with a = 1 or 2, the representations correspond to
intersections of two prime masks of length m. If their sizes are A and
B, use 8AB/(7m) as the threshold. This separates a preceding benchmark
problem from the pointwise upper bound on the intersection.

The finite prefix uses packed prime masks. This draws on the trial and
digit ideas in the public notes of @vubui on this problem. Each
residue class uses a separate product with the same second factor.
-/

namespace OMA.R_oeis_a280406_R2
open OMA.S_oeis_a280406 (r IsTerm OddSemiprime)
open Finset

lemma coordinates {s : ℕ} (ho : Odd s) (h3 : ¬ 3 ∣ s) :
    ∃ m a : ℕ, (a = 1 ∨ a = 2) ∧ 2*a + 6*m = s+3 := by
  obtain ⟨k,hk⟩ := ho
  by_cases h : s%6 = 1
  · exact ⟨s/6,2,Or.inr rfl,by omega⟩
  have h0 : s % 3 ≠ 0 := fun e => h3 (Nat.dvd_of_mod_eq_zero e)
  have h5 : s % 6 = 5 := by omega
  exact ⟨s/6+1,1,Or.inl rfl,by omega⟩

theorem overlap {s m a : ℕ} (ha : a = 1 ∨ a = 2) (hs : 2*a + 6*m = s+3) :
    r s = ((range m).filter fun i => (3*i+a).Prime ∧ (2*(m-1-i)+1).Prime).card := by
  symm
  unfold r
  refine card_bij (fun i _ => (3*i+a,2*(m-1-i)+1)) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter,mem_range] at hi
    simp only [mem_filter,mem_product,mem_range]
    exact ⟨⟨by omega,by omega⟩,hi.2.1,hi.2.2,by omega⟩
  · intro i _ j _ e
    have h : 3*i+a = 3*j+a := congrArg Prod.fst e
    omega
  · rintro ⟨p,q⟩ h
    simp only [mem_filter,mem_product,mem_range] at h
    have lo := h.2.1.two_le
    have low := h.2.2.1.two_le
    let i := (p-a)/3
    have e : 3*i+a = p := by unfold i; omega
    have k : i < m := by omega
    have f : 2*(m-1-i)+1 = q := by omega
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr k,by rw [e,f]; exact ⟨h.2.1,h.2.2.1⟩⟩,Prod.ext e f⟩

lemma primeProduct {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp' : Odd p) (oq : Odd q) :
    OddSemiprime (p*q) := by
  refine ⟨hp'.mul oq, ?_⟩
  rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq,
    Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]
  rfl

lemma multiples {s : ℕ} (h : 3 ∣ s) : r s ≤ 1 := by
  apply Finset.card_le_one.mpr
  have fix (x : ℕ × ℕ) (e : x.1.Prime ∧ x.2.Prime ∧ 2*x.1+3*x.2 = s) : x.1 = 3 := by
    have d : 3 ∣ x.1 := by omega
    exact (e.1.eq_one_or_self_of_dvd 3 d).resolve_left (by decide) |>.symm
  intro x hx y hy
  have ex := (mem_filter.mp hx).2
  have ey := (mem_filter.mp hy).2
  have a := fix x ex
  have b := fix y ey
  exact Prod.ext (a.trans b.symm) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6d5987ffc13c396492d361c681c2abc9e36599fa/reductions/oeis-a085105.R2.lean#L221-L232 (via LTS Wiki)
lemma trial (x : ℕ) :
    (decide (2 ≤ x) && (List.range (x.sqrt-1)).all
      (fun d => x % (d+2) != 0)) = true ↔ x.Prime := by
  rw [Nat.prime_def_le_sqrt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro check m hm hx hd
    have h := check (m-2) (List.mem_range.mpr (by omega))
    simp [Nat.sub_add_cancel hm, Nat.dvd_iff_mod_eq_zero.mp hd] at h
  · intro h d hd
    rw [List.mem_range] at hd
    exact bne_iff_ne.mpr (fun hz => h (d+2) (by omega) (by omega)
      (Nat.dvd_iff_mod_eq_zero.mpr hz))

/-- Extract a coefficient without any carry from the lower block. -/
lemma packedDigit (P Q : Finset ℕ) {b k : ℕ} (size : P.card * Q.card < b) (pos : 0 < k) :
    ((∑ i ∈ P, b^i)*(∑ j ∈ Q, b^j)) / b^k % b =
      ((P ×ˢ Q).filter fun z => z.1+z.2 = k).card := by
  let S := P ×ˢ Q
  let f := fun z : ℕ × ℕ => b^(z.1+z.2)
  have eq : (∑ i ∈ P, b^i)*(∑ j ∈ Q, b^j) = ∑ z ∈ S, f z := by
    rw [Finset.sum_mul,Finset.sum_product]
    simp only [f,pow_add,Finset.mul_sum]
  have hb : 0 < b := by omega
  let T := S.filter fun z => ¬ z.1+z.2 < k
  let U := S.filter fun z => z.1+z.2 < k
  let V := T.filter fun z => z.1+z.2 = k
  let W := T.filter fun z => ¬ z.1+z.2 = k
  have us : U.card < b := lt_of_le_of_lt (card_filter_le _ _) (by rwa [show S = P ×ˢ Q by rfl,card_product])
  have vs : V.card < b := by
    have ts : T.card ≤ S.card := card_filter_le _ _
    exact lt_of_le_of_lt ((card_filter_le _ _).trans ts) (by rwa [show S = P ×ˢ Q by rfl,card_product])
  have low : (∑ z ∈ U, f z) < b^k := by
    calc
      _ ≤ ∑ _z ∈ U, b^(k-1) := by
        apply sum_le_sum
        intro z hz
        have h := (mem_filter.mp hz).2
        exact Nat.pow_le_pow_right hb (show z.1+z.2 ≤ k-1 by omega)
      _ = U.card * b^(k-1) := by simp
      _ < b * b^(k-1) := Nat.mul_lt_mul_of_pos_right us (by positivity)
      _ = b^k := by rw [← pow_succ',Nat.sub_add_cancel pos]
  have mid : (∑ z ∈ V, f z) = V.card*b^k := by
    rw [← Nat.nsmul_eq_mul,← Finset.sum_const]
    apply sum_congr rfl
    intro z hz
    exact congrArg (b ^ ·) (mem_filter.mp hz).2
  have high : b^(k+1) ∣ ∑ z ∈ W, f z := by
    apply Finset.dvd_sum
    intro z hz
    obtain ⟨ht,ne⟩ := mem_filter.mp hz
    have ge := (mem_filter.mp ht).2
    exact pow_dvd_pow b (show k+1 ≤ z.1+z.2 by omega)
  have h1 : (∑ z ∈ S, f z) = (∑ z ∈ U, f z) + ∑ z ∈ T, f z :=
    (sum_filter_add_sum_filter_not S (fun z => z.1+z.2 < k) f).symm
  have h2 : (∑ z ∈ T, f z) = (∑ z ∈ V, f z) + ∑ z ∈ W, f z :=
    (sum_filter_add_sum_filter_not T (fun z => z.1+z.2 = k) f).symm
  have vset : V = S.filter fun z => z.1+z.2 = k := by
    ext z
    simp only [V,T,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
  obtain ⟨c,hc⟩ := high
  rw [eq,h1,h2,mid,hc,pow_succ,mul_assoc (b^k),Nat.mul_comm V.card,← Nat.mul_add,
    Nat.add_mul_div_left _ _ (by positivity : 0 < b^k),Nat.div_eq_of_lt low,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt vs,vset]

lemma encoded (n b : ℕ) (g : ℕ → ℕ) :
    (∑ i ∈ (range n).filter (fun i => (g i).Prime), b^i) =
      ((List.range n).map fun i =>
        if (decide (2 ≤ g i) && (List.range ((g i).sqrt-1)).all
            (fun d => g i % (d+2) != 0)) then b^i else 0).sum := by
  rw [Finset.sum_filter,← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range,trial]

set_option maxRecDepth 8192 in
lemma productCount {s m a : ℕ} (ha : a = 1 ∨ a = 2)
    (hs : 2*a + 6*m = s+3) (lo : 2 ≤ m) (up : m ≤ 2000) :
    r s =
    (((List.range 2000).map fun i =>
        if (decide (2 ≤ 3*i+a) && (List.range ((3*i+a).sqrt-1)).all
            (fun d => (3*i+a) % (d+2) != 0)) then (4194304:ℕ)^i else 0).sum *
      ((List.range 2000).map fun i =>
        if (decide (2 ≤ 2*i+1) && (List.range ((2*i+1).sqrt-1)).all
            (fun d => (2*i+1) % (d+2) != 0)) then (4194304:ℕ)^i else 0).sum) / 4194304^(m-1) % 4194304 := by
  let P := (range 2000).filter fun i => (3*i+a).Prime
  let Q := (range 2000).filter fun i => (2*i+1).Prime
  have hp : P.card ≤ 2000 := (card_filter_le _ _).trans (by rw [card_range])
  have hq : Q.card ≤ 2000 := (card_filter_le _ _).trans (by rw [card_range])
  have size : P.card * Q.card < 4194304 :=
    lt_of_le_of_lt (Nat.mul_le_mul hp hq) (by decide)
  have dig := packedDigit P Q size (show 0 < m-1 by omega)
  unfold P Q at dig
  rw [encoded _ _ (fun i => 3*i+a),encoded _ _ (fun i => 2*i+1)] at dig
  rw [overlap ha hs,dig]
  refine card_bij (fun i _ => (i,m-1-i)) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter,mem_range] at hi
    simp only [mem_filter,mem_range,mem_product]
    exact ⟨⟨⟨by omega,hi.2.1⟩,⟨by omega,hi.2.2⟩⟩,by omega⟩
  · intro i _ j _ e
    exact (Prod.mk.inj e).1
  · rintro ⟨i,j⟩ h
    simp only [mem_filter,mem_range,mem_product] at h
    have e : m-1-i = j := by omega
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),h.1.1.2,by rw [e]; exact h.1.2.2⟩,
      Prod.ext rfl e⟩

lemma readCount :
  let Q := ((List.range 2000).map fun i =>
        if (decide (2 ≤ 2*i+1) && (List.range ((2*i+1).sqrt-1)).all
            (fun d => (2*i+1) % (d+2) != 0)) then (4194304:ℕ)^i else 0).sum
  let C := ((List.range 2000).map fun i =>
        if (decide (2 ≤ 3*i+1) && (List.range ((3*i+1).sqrt-1)).all
            (fun d => (3*i+1) % (d+2) != 0)) then (4194304:ℕ)^i else 0).sum * Q
  let D := ((List.range 2000).map fun i =>
        if (decide (2 ≤ 3*i+2) && (List.range ((3*i+2).sqrt-1)).all
            (fun d => (3*i+2) % (d+2) != 0)) then (4194304:ℕ)^i else 0).sum * Q
  let R := fun s : ℕ => (if s%6 = 1 then D else C) / 4194304 ^ ((s+1)/6 - 1) % 4194304
  ∀ s : ℕ, 1963 ≤ s → s < 12000 → Odd s → ¬ 3 ∣ s → r s = R s := by
  intro Q C D R s lo up odd h3
  obtain ⟨m,a,ha,e⟩ := coordinates odd h3
  have hm : (s+1)/6 = m := by omega
  change r s = (if s%6 = 1 then D else C) / 4194304^((s+1)/6-1) % 4194304
  rw [hm]
  rcases ha with rfl | rfl
  · rw [if_neg (by omega : s%6 ≠ 1)]
    exact productCount (Or.inl rfl) e (by omega) (by omega)
  · rw [if_pos (by omega : s%6 = 1)]
    exact productCount (Or.inr rfl) e (by omega) (by omega)

lemma benchmark : OddSemiprime 1963 := by
  exact primeProduct (p := 13) (q := 151) (by decide) (by decide)
    (by decide) (by decide)

lemma noSkip :
    [2023,3157,3773,3913,4543,4823,6307,6391,7007,11011,11473,11627].all
      (fun s : ℕ => s.primeFactorsList.length != 2) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5400000 in
theorem prefixBound :
    r 1963 = 36 ∧ ∀ s : ℕ, IsTerm s → 1963 < s → s < 12000 → 5 ∣ s := by
  let Q := ((List.range 2000).map fun i =>
        if (decide (2 ≤ 2*i+1) && (List.range ((2*i+1).sqrt-1)).all
            (fun d => (2*i+1) % (d+2) != 0)) then (4194304:ℕ)^i else 0).sum
  let C := ((List.range 2000).map fun i =>
        if (decide (2 ≤ 3*i+1) && (List.range ((3*i+1).sqrt-1)).all
            (fun d => (3*i+1) % (d+2) != 0)) then (4194304:ℕ)^i else 0).sum * Q
  let D := ((List.range 2000).map fun i =>
        if (decide (2 ≤ 3*i+2) && (List.range ((3*i+2).sqrt-1)).all
            (fun d => (3*i+2) % (d+2) != 0)) then (4194304:ℕ)^i else 0).sum * Q
  let R := fun s : ℕ => (if s%6 = 1 then D else C) / 4194304 ^ ((s+1)/6 - 1) % 4194304
  let best := fun s : ℕ =>
    if s ≤ 2095 then 1963 else
    if s ≤ 2155 then 2095 else
    if s ≤ 2335 then 2155 else
    if s ≤ 2395 then 2335 else
    if s ≤ 2615 then 2395 else
    if s ≤ 2815 then 2615 else
    if s ≤ 2995 then 2815 else
    if s ≤ 3235 then 2995 else
    if s ≤ 3295 then 3235 else
    if s ≤ 3635 then 3295 else
    if s ≤ 3935 then 3635 else
    if s ≤ 3985 then 3935 else
    if s ≤ 4295 then 3985 else
    if s ≤ 4415 then 4295 else
    if s ≤ 4435 then 4415 else
    if s ≤ 4735 then 4435 else
    if s ≤ 4855 then 4735 else
    if s ≤ 4915 then 4855 else
    if s ≤ 5095 then 4915 else
    if s ≤ 5515 then 5095 else
    if s ≤ 5815 then 5515 else
    if s ≤ 6415 then 5815 else
    if s ≤ 6835 then 6415 else
    if s ≤ 7135 then 6835 else
    if s ≤ 7195 then 7135 else
    if s ≤ 7415 then 7195 else
    if s ≤ 8035 then 7415 else
    if s ≤ 8135 then 8035 else
    if s ≤ 8605 then 8135 else
    if s ≤ 9235 then 8605 else
    if s ≤ 9385 then 9235 else
    if s ≤ 10055 then 9385 else
    if s ≤ 10195 then 10055 else
    if s ≤ 10655 then 10195 else
    if s ≤ 11855 then 10655 else
    if s ≤ 11995 then 11855 else 11995
  let trialP := fun x : ℕ => decide (2 ≤ x) &&
    (List.range (x.sqrt-1)).all (fun d => x % (d+2) != 0)
  let skip : List ℕ := [2023,3157,3773,3913,4543,4823,6307,6391,7007,11011,11473,11627]
  have data :
    R 1963 = 36 ∧
    (List.range' 327 (2000-327)).all (fun m => [6*m+1,6*m+5].all (fun s =>
      decide (1963 < s → s%5 ≠ 0 → s ∉ skip →
        let t := best s
        1963 ≤ t ∧ t < s ∧ t%2 = 1 ∧ t%3 ≠ 0 ∧
          (t = 1963 ∨ (t = 5*(t/5) ∧ trialP (t/5) = true)) ∧ R s ≤ R t))) = true := by decide +kernel
  have link : ∀ s : ℕ, 1963 ≤ s → s < 12000 → Odd s → ¬ 3 ∣ s → r s = R s := readCount
  have count : r 1963 = 36 := (link 1963 le_rfl (by decide) (by decide) (by decide)).trans data.1
  refine ⟨count,?_⟩
  intro s term lo hi
  by_contra nf
  have high := term.2.2 1963 lo benchmark
  have n3 : ¬ 3 ∣ s := by
    intro h
    have := multiples h
    omega
  have safe : s ∉ skip := by
    intro h
    exact (bne_iff_ne.mp (List.all_eq_true.mp noSkip s h)) term.1.2
  obtain ⟨u,eu⟩ := term.1.1
  have pair : s ∈ [6*(s/6)+1,6*(s/6)+5] := by simp only [List.mem_cons,List.not_mem_nil]; omega
  have found := List.all_eq_true.mp data.2 (s/6) (List.mem_range'_1.mpr (by omega))
  have good := of_decide_eq_true (List.all_eq_true.mp found s pair)
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := good lo (by omega) safe
  let t := best s
  change 1963 ≤ t at h0
  change t < s at h1
  change t%2 = 1 at h2
  change t%3 ≠ 0 at h3
  change t = 1963 ∨ (t = 5*(t/5) ∧ trialP (t/5) = true) at h4
  change R s ≤ R t at h5
  have ht : OddSemiprime t := by
    rcases h4 with e | ⟨e,pr⟩
    · rw [e]; exact benchmark
    have pt := (trial _).mp pr
    have hq : Odd (t/5) := ⟨(t/5)/2,by omega⟩
    rw [e]
    exact primeProduct (by decide : Nat.Prime 5) pt (by decide) hq
  have bound := term.2.2 t h1 ht
  rw [link t h0 (by omega) ht.1 (fun h => h3 (Nat.mod_eq_zero_of_dvd h)),link s lo.le hi term.1.1 n3] at bound
  exact bound.not_ge h5

/-- Earlier lower benchmark. The two counts on the left are marginal
prime counts, so the benchmark does not depend on the unknown overlap. -/
def H1 : Prop :=
  ∀ m a : ℕ, 2000 ≤ m → (a = 1 ∨ a = 2) →
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ 5*q + 3 < 6*m + 2*a ∧
      8 * ((range m).filter fun i => (3*i+a).Prime).card *
        ((range m).filter fun j => (2*j+1).Prime).card ≤ 7*m*r (5*q)

/-- A one-sided bound on the overlap of two prime masks, the second
read in reverse order. No comparison to an earlier term is required. -/
def H2 : Prop :=
  ∀ m a : ℕ, 2000 ≤ m → (a = 1 ∨ a = 2) →
    OddSemiprime (6*m + 2*a - 3) → ¬ 5 ∣ (6*m + 2*a - 3) →
    7*m*((range m).filter fun i => (3*i+a).Prime ∧ (2*(m-1-i)+1).Prime).card ≤
      8 * ((range m).filter fun i => (3*i+a).Prime).card *
        ((range m).filter fun j => (2*j+1).Prime).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a280406.main := by
  intro lower upper s term lo
  by_cases hi : s < 12000
  · exact prefixBound.2 s term lo hi
  by_contra nf
  have high := term.2.2 1963 lo benchmark
  rw [prefixBound.1] at high
  have n3 : ¬ 3 ∣ s := by
    intro h
    have := multiples h
    omega
  obtain ⟨m,a,ha,e⟩ := coordinates term.1.1 n3
  have hm : 2000 ≤ m := by omega
  have eq : 6*m + 2*a - 3 = s := by omega
  obtain ⟨q,hq,odd,size,bound⟩ := lower m a hm ha
  have cap := upper m a hm ha (eq.symm ▸ term.1) (by rwa [eq])
  rw [← overlap ha e] at cap
  have early := term.2.2 (5*q) (by omega)
    (primeProduct (by decide : Nat.Prime 5) hq (by decide) odd)
  exact (Nat.mul_lt_mul_of_pos_left early (show 0 < 7*m by omega)).not_ge (cap.trans bound)

end OMA.R_oeis_a280406_R2

