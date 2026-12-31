import OMAReductions.R_oeis_a085331_R2

-- Reduction oeis-a085331.R2.H2.R1 of step oeis-a085331.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a085331_R2_H2_R1

/-!
For a Boolean word w of length t, reflect its block order to form w ++ w.reverse.
Read the blocks as 9999 or 7821 in base 10000, least significant first, and
append a final decimal 7 to get m. The corresponding x has outer digits 1
and 2 and interior decimal blocks 9999 and 5643. This extends the repeated
block example of F. Firoozbakht at https://oeis.org/A085331 to independent
choices in the first half. The parent reduction is due to @MBimrose.

The two open estimates are signed averages over all 2^t words. The cutoff 2^t equals the row size.
For each divisor d the weight is μ(d) log d. The first bound concerns
7 < d ≤ 2^t. The second controls the upper
tail along arbitrarily large multiples of six. The offsets cancel.

The total weight over all divisors is minus the von Mangoldt function.
Among d ≤ 7 only d = 7 can give nonzero weight, and its sign is negative.
For t ≥ 42 with 6 ∣ t a modular extension produces at least 2^(t-42)
multiples of 7. For t = 2n the proper prime powers occur at most 2^n (64n+4) times.
The resulting strict gap forces a prime for unbounded t.
-/

open OMA.S_oeis_a085331

-- Average over the small moduli by counting the zero residue class.
def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let f := fun (b : Bool) => if b then 7821 else 9999
    let V := fun (l : List Bool) => Nat.ofDigits 10000 (l.map f)
    let m := fun (l : List Bool) => 10 * V (l ++ l.reverse) + 7
    let W := fun (k : ℕ) => (Finset.univ : Finset (Fin k → Bool)).image List.ofFn
    (∑ d ∈ Finset.Ioc 7 (2^t),
      (((W t).filter (fun w => m w % d = 0)).card : ℝ) *
        ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.log d)) ≤
        -(2 * ((W t).card : ℝ))

-- An upper bound suffices along an unbounded sequence of lengths divisible by six.
def H2 : Prop :=
  ∀ U : ℕ, ∃ j : ℕ, U ≤ j ∧
    let t := 6*j
    let f := fun (b : Bool) => if b then 7821 else 9999
    let V := fun (l : List Bool) => Nat.ofDigits 10000 (l.map f)
    let m := fun (l : List Bool) => 10 * V (l ++ l.reverse) + 7
    let W := fun (k : ℕ) => (Finset.univ : Finset (Fin k → Bool)).image List.ofFn
    (∑ w ∈ W t, ∑ d ∈ (m w).divisors.filter (fun d => 2^t < d),
      (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.log d) ≤
        2 * ((W t).card : ℝ)

-- Two block identities hold for arbitrary words, before imposing reflection.
lemma block_values (v : List Bool) :
    let d := fun (b : Bool) => if b then [3,4,6,5] else [9,9,9,9]
    let f := fun (b : Bool) => if b then 7821 else 9999
    let z := Nat.ofDigits 10000 (v.map f)
    (v.flatMap d).length = 4 * v.length ∧
    10000 ^ v.length + Nat.ofDigits 10 (v.flatMap d) = 2*z+1 ∧
    Nat.ofDigits 10 (v.flatMap (List.reverse ∘ d)) + 2 * 10000 ^ v.length = 3*z+2 := by
  intro d f
  induction v with
  | nil => decide
  | cons b v ih =>
    dsimp only at ih ⊢
    rcases ih with ⟨hl,hx,hr⟩
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons,
      Nat.ofDigits_append, Nat.ofDigits_cons, pow_succ]
    cases b <;> norm_num [d, f, Function.comp_def,Nat.ofDigits_cons] at * <;>
      constructor
    all_goals omega

-- The outside digits certify both endpoints for decimal expansion and reversal.
lemma mirrored (v : List Bool) (hv : v.reverse = v) :
    let f := fun (b : Bool) => if b then 7821 else 9999
    let m := 10 * Nat.ofDigits 10000 (v.map f) + 7
    ∃ x : ℕ, x+2 = 2*m ∧ rev10 x = 3*m ∧ 10 ^ (4*v.length+1) ≤ x := by
  intro f m
  let d := fun (b : Bool) => if b then [3,4,6,5] else [9,9,9,9]
  let D := v.flatMap d
  let xs := (2 :: D) ++ [1]
  have hd : ∀ i ∈ xs, i < 10 := by
    intro i hi
    simp [xs] at hi
    rcases hi with rfl|hi|rfl
    · decide
    · obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hi
      cases b <;> simp [d] at hb <;> omega
    · decide
  have hz : ∀ h : xs ≠ [], xs.getLast h ≠ 0 := by
    intro h
    simp [xs]
  have dig := Nat.digits_ofDigits 10 (by decide) xs hd hz
  obtain ⟨hl,hx,hr⟩ := block_values v
  have he : 10^(4 * v.length + 1) = 10000 ^ v.length * 10 := by
    rw [pow_succ, pow_mul, show (10:ℕ)^4 = 10000 by decide]
  have hr' : D.reverse = v.flatMap (List.reverse ∘ d) := by
    simp only [D, List.reverse_flatMap, hv]
  have hlen : D.length = 4 * v.length := hl
  refine ⟨Nat.ofDigits 10 xs, ?_, ?_, ?_⟩
  · simp only [xs,Nat.ofDigits_append,List.length_cons,hlen,he,Nat.ofDigits_cons,Nat.ofDigits_nil]
    unfold m
    change 10000^v.length + Nat.ofDigits 10 D = 2 * Nat.ofDigits 10000 (v.map f)+1 at hx
    omega
  · unfold rev10
    rw [dig]
    have er : xs.reverse = (1 :: D.reverse) ++ [2] := by simp [xs]
    rw [er,Nat.ofDigits_append,List.length_cons,List.length_reverse,hlen,he,hr']
    simp only [Nat.ofDigits_cons,Nat.ofDigits_nil]
    unfold m
    change Nat.ofDigits 10 (v.flatMap (List.reverse ∘ d)) + 2*10000^v.length =
      3 * Nat.ofDigits 10000 (v.map f)+2 at hr
    omega
  · simp only [xs,Nat.ofDigits_append,List.length_cons,hlen,he,Nat.ofDigits_cons,Nat.ofDigits_nil]
    omega

-- Reading the base 10000 digits recovers the original half word.
lemma blocks_injective :
    let f := fun (b : Bool) => if b then 7821 else 9999
    Function.Injective (fun v : List Bool =>
      10 * Nat.ofDigits 10000 ((v ++ v.reverse).map f) + 7) := by
  intro f
  have hf : Function.Injective f := by
    intro a b
    cases a <;> cases b <;> decide
  have he (v : List Bool) : Nat.digits 10000 (Nat.ofDigits 10000 (v.map f)) = v.map f := by
    apply Nat.digits_ofDigits _ (by decide)
    · intro i hi
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
      cases b <;> decide
    · intro h
      obtain ⟨b,_,h'⟩ := List.mem_map.mp (List.getLast_mem h)
      rw [← h']
      cases b <;> decide
  intro v w h
  have hd : Nat.ofDigits 10000 ((v ++ v.reverse).map f) =
      Nat.ofDigits 10000 ((w ++ w.reverse).map f) := by dsimp only at h; omega
  apply_fun Nat.digits 10000 at hd
  rw [he,he] at hd
  have hw := (List.map_injective_iff.mpr hf) hd
  have hn := congrArg List.length hw
  simp only [List.length_append,List.length_reverse] at hn
  exact List.append_inj_left hw (by omega)

-- Opposite places of an even palindrome have total weight divisible by 10001.
lemma pair_dvd (n : ℕ) : 10001 ∣ 10000^(2*n+1) + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega,pow_add]
    omega

-- Each block is divisible by 99. Pairing it with its reflection gives the extra factor 10001.
lemma residue (w : List Bool) :
    let f := fun (b : Bool) => if b then 7821 else 9999
    let V := fun (l : List Bool) => Nat.ofDigits 10000 (l.map f)
    let m := fun (l : List Bool) => 10 * V (l ++ l.reverse) + 7
    ∃ k : ℕ, m w = 7+9900990*k := by
  intro f V m
  have h (v : List Bool) : 990099 ∣ Nat.ofDigits 10000 ((v ++ v.reverse).map f) := by
    induction v with
    | nil => simp
    | cons b v ih =>
      rw [List.reverse_cons,List.cons_append,← List.append_assoc,List.map_cons,
          List.map_append,Nat.ofDigits_cons,Nat.ofDigits_append,List.length_map,
          List.length_append,List.length_reverse]
      simp only [List.map_cons,List.map_nil,Nat.ofDigits_cons,Nat.ofDigits_nil,mul_zero,add_zero]
      have hf : 99 ∣ f b := by cases b <;> decide
      have hf' : 990099 ∣ (10000^(2*v.length+1)+1)*f b := by
        exact Nat.mul_dvd_mul (pair_dvd _) hf
      rw [show v.length+v.length = 2*v.length by omega]
      rw [pow_succ] at hf'
      rw [show f b + 10000 * (Nat.ofDigits 10000 ((v ++ v.reverse).map f) +
          10000^(2*v.length)*f b) =
          10000 * Nat.ofDigits 10000 ((v ++ v.reverse).map f) +
          (10000^(2*v.length)*10000+1)*f b by ring]
      exact dvd_add (dvd_mul_of_dvd_right ih _) hf'
  obtain ⟨k,hk⟩ := h w
  refine ⟨k, ?_⟩
  simp only [m,V,hk]
  omega

-- All primes dividing the adjustment coefficient are automatically avoided.
lemma fixed_primes (w : List Bool) :
    let f := fun (b : Bool) => if b then 7821 else 9999
    let V := fun (l : List Bool) => Nat.ofDigits 10000 (l.map f)
    let m := fun (l : List Bool) => 10 * V (l ++ l.reverse) + 7
    Nat.Coprime 217821780 (m w) := by
  intro f V m
  obtain ⟨k,hk⟩ : ∃ k, m w = 7+9900990*k := residue w
  have hc : Nat.Coprime 9900990 (m w) := by
    rw [hk, Nat.coprime_add_mul_left_right]
    decide
  exact Nat.Coprime.of_dvd_left (by decide : 217821780 ∣ 9900990 ^ 2) (hc.pow_left 2)

lemma append_word (u v : List Bool) :
    let f := fun (b : Bool) => if b then 7821 else 9999
    let V := fun (l : List Bool) => Nat.ofDigits 10000 (l.map f)
    V (u ++ v) = V u + 10000^u.length * V v := by
  intro f V
  simp only [V,List.map_append,Nat.ofDigits_append,List.length_map]

-- A string of 9999 blocks has value one less than the next power of the base.
lemma nines (k : ℕ) :
    let f := fun (b : Bool) => if b then 7821 else 9999
    let V := fun (l : List Bool) => Nat.ofDigits 10000 (l.map f)
    V (List.replicate k false) + 1 = 10000 ^ k := by
  intro f V
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, pow_succ]
    change 9999 + 10000 * V (List.replicate k false) + 1 = _
    omega

-- Vary one digit of a base 10000 word consisting otherwise of nines.
lemma packet (b : Bool) (k : ℕ) :
    let f := fun (b : Bool) => if b then 7821 else 9999
    let V := fun (l : List Bool) => Nat.ofDigits 10000 (l.map f)
    let u := b :: List.replicate k false
    let c := if b then 2178 else 0
    V u + V u.reverse + (1 + 10000^k)*c + 2 = 2*10000^(k+1) := by
  intro f V u c
  have hn : V (List.replicate k false) + 1 = 10000^k := nines k
  have hl : V u = f b + 10000*V (List.replicate k false) := by
    simp only [V,u,List.map_cons,Nat.ofDigits_cons]
  have hr : V u.reverse = V (List.replicate k false) + 10000^k * f b := by
    rw [show u.reverse = List.replicate k false ++ [b] by simp [u]]
    simpa only [List.length_replicate,List.map_cons,List.map_nil,Nat.ofDigits_cons,
      Nat.ofDigits_nil,mul_zero,add_zero] using append_word (List.replicate k false) [b]
  rw [hl,hr,pow_succ]
  cases b <;> simp only [c,f,Bool.false_eq_true,if_false,if_true] <;> omega

-- Wrap an arbitrary middle word with a block sequence and its reflection.
lemma wrap (M : ℕ) (u v : List Bool)
    (hu : 10000^u.length ≡ 1 [MOD M]) (hv : 10000^v.length ≡ 1 [MOD M]) :
    let f := fun (b : Bool) => if b then 7821 else 9999
    let V := fun (l : List Bool) => Nat.ofDigits 10000 (l.map f)
    let m := fun (l : List Bool) => 10 * V (l ++ l.reverse) + 7
    m (u++v) ≡ m v + 10*(V u+V u.reverse) [MOD M] := by
  intro f V m
  have h2 : 10000^(v++v.reverse).length ≡ 1 [MOD M] := by
    rw [List.length_append,List.length_reverse,pow_add]
    simpa using hv.mul hv
  have hh : V ((u++v)++(u++v).reverse) =
      V u + 10000^u.length * (V (v++v.reverse) + 10000^(v++v.reverse).length*V u.reverse) := by
    rw [List.reverse_append, List.append_assoc u v, ←List.append_assoc v]
    have h1 : V (u ++ ((v ++ v.reverse) ++ u.reverse)) = _ := append_word u ((v++v.reverse)++u.reverse)
    have h3 : V ((v++v.reverse)++u.reverse) = _ := append_word (v++v.reverse) u.reverse
    exact h1.trans (congrArg (fun x => V u + 10000^u.length*x) h3)
  unfold m
  rw [hh]
  have h' := (hu.mul ((h2.mul_right (V u.reverse)).add_left (V (v++v.reverse)))).add_left (V u)
  refine ((h'.mul_left 10).add_right 7).trans ?_
  unfold Nat.ModEq
  congr 1
  ring

-- Multiplication by a unit permutes residues, even over a composite modulus.
lemma adjust (M : ℕ) (hM : 0 < M) (c : ℕ) (hc : M.Coprime c) (r s : ℕ) :
    ∃ i < M, r + i*c ≡ s [MOD M] := by
  let F : Fin M → Fin M := fun i => ⟨(r+i.val*c)%M, Nat.mod_lt _ hM⟩
  have hi : Function.Injective F := by
    intro i j h
    have he : r + i.val*c ≡ r + j.val*c [MOD M] := congrArg Fin.val h
    have hd := Nat.ModEq.cancel_right_of_coprime hc (Nat.ModEq.add_left_cancel (Nat.ModEq.refl r) he)
    apply Fin.ext
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using hd
  obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective.mp hi) ⟨s%M,Nat.mod_lt _ hM⟩
  exact ⟨i,i.isLt,congrArg Fin.val hi⟩

-- A period of blocks preserves the previous residue or gives a fixed translation.
lemma adjust_one (M k : ℕ) (hk : 10000^(k+1) ≡ 1 [MOD M])
    (v : List Bool) (hv : 10000^v.length ≡ 1 [MOD M]) (b : Bool) :
    let f := fun (b : Bool) => if b then 7821 else 9999
    let V := fun (l : List Bool) => Nat.ofDigits 10000 (l.map f)
    let m := fun (l : List Bool) => 10 * V (l ++ l.reverse) + 7
    let u := b :: List.replicate k false
    10000*m (u++v) + (if b then 217821780 else 0) ≡ 10000*m v [MOD M] := by
  intro f V m u
  let c := if b then 2178 else 0
  have hu : 10000^u.length ≡ 1 [MOD M] := by simpa only [u,List.length_cons,List.length_replicate] using hk
  have hs : V u + V u.reverse + (1+10000^k)*c + 2 = 2*10000^(k+1) := packet b k
  have hr : V u + V u.reverse + (1+10000^k)*c ≡ 0 [MOD M] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 2)
    rw [hs]
    exact hk.mul_left 2
  have ht : 10000 * (1+10000^k) ≡ 10001 [MOD M] := by
    rw [mul_add,mul_one,←pow_succ']
    exact hk.add_left 10000
  have hw : m (u++v) ≡ m v + 10*(V u+V u.reverse) [MOD M] := wrap M u v hu hv
  have eq : (if b then 217821780 else 0) = 10*(10001*c) := by cases b <;> rfl
  rw [eq]
  refine ((hw.mul_left 10000).add ((ht.symm.mul_right c).mul_left 10)).trans ?_
  have temp := ((hr.mul_left 10).mul_left 10000).add_left (10000*m v)
  rw [mul_zero,mul_zero,add_zero] at temp
  convert temp using 1
  ring

-- Choose exactly i translated periods among r periods of the same length.
lemma adjust_many (M k : ℕ) (hk : 10000^(k+1) ≡ 1 [MOD M])
    (v : List Bool) (hv : 10000^v.length ≡ 1 [MOD M]) (r i : ℕ) (hi : i ≤ r) :
    let f := fun (b : Bool) => if b then 7821 else 9999
    let V := fun (l : List Bool) => Nat.ofDigits 10000 (l.map f)
    let m := fun (l : List Bool) => 10 * V (l ++ l.reverse) + 7
    ∃ z : List Bool, z.length = r*(k+1) ∧
      10000*m (z++v) + i*217821780 ≡ 10000*m v [MOD M] := by
  intro f V m
  induction r generalizing i with
  | zero =>
    have h : i = 0 := by omega
    exact ⟨[], by simp, by simp [h]; exact Nat.ModEq.rfl⟩
  | succ r ih =>
    let b := decide (r < i)
    let a := if b then 1 else 0
    have ht : i-a ≤ r ∧ i = i-a+a := by
      by_cases h : r < i <;> simp [a,b,h] <;> omega
    obtain ⟨z,hz,he⟩ := ih (i-a) ht.1
    let u := b :: List.replicate k false
    have hh : 10000^(z++v).length ≡ 1 [MOD M] := by
      rw [List.length_append,hz,pow_add,Nat.mul_comm r,pow_mul]
      simpa using (hk.pow r).mul hv
    have hu : 10000*m (u++(z++v)) + (if b then 217821780 else 0) ≡
        10000*m (z++v) [MOD M] := adjust_one M k hk (z++v) hh b
    refine ⟨u++z,?_,?_⟩
    · simp only [u,List.length_append,List.length_cons,List.length_replicate,hz]
      ring
    · have ha : (if b then 217821780 else 0) = a*217821780 := by
        simp only [a]
        split <;> rfl
      rw [ha] at hu
      have ha' : i*217821780 = a*217821780+(i-a)*217821780 := by omega
      rw [List.append_assoc,ha',←add_assoc]
      exact (hu.add_right _).trans he

-- For every inner word whose length is a multiple of the totient, all residues occur with the same extra length.
lemma full_residues (M : ℕ) (hM : 0 < M) (hc : M.Coprime 217821780) (v : List Bool)
    (hv : M.totient ∣ v.length) (s : ℕ) :
    let f := fun (b : Bool) => if b then 7821 else 9999
    let V := fun (l : List Bool) => Nat.ofDigits 10000 (l.map f)
    let m := fun (l : List Bool) => 10 * V (l ++ l.reverse) + 7
    ∃ z : List Bool, z.length = M*M.totient ∧ m (z++v) ≡ s [MOD M] := by
  intro f V m
  have h10 : M.Coprime 10000 :=
    Nat.Coprime.of_dvd_right (by decide : 10000 ∣ 217821780^4) (hc.pow_right 4)
  have hh := Nat.ModEq.pow_totient h10.symm
  have hv' : 10000^v.length ≡ 1 [MOD M] := by
    obtain ⟨q,hq⟩ := hv
    rw [hq,pow_mul]
    simpa using hh.pow q
  obtain ⟨i,hi,hi'⟩ := adjust M hM _ hc (10000*s) (10000*m v)
  have hm := Nat.totient_pos.mpr hM
  obtain ⟨k,hk⟩ : ∃ k, M.totient = k+1 := ⟨M.totient-1,by omega⟩
  rw [hk] at hh
  obtain ⟨z,hz,he⟩ := adjust_many M k hh v hv' M i hi.le
  exact ⟨z, by rw [hk]; exact hz, Nat.ModEq.cancel_left_of_coprime h10
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (he.trans hi'.symm))⟩

-- In particular no fixed finite set of primes covers this family.
lemma small_primes (L : ℕ) :
    let f := fun (b : Bool) => if b then 7821 else 9999
    let V := fun (l : List Bool) => Nat.ofDigits 10000 (l.map f)
    let m := fun (l : List Bool) => 10 * V (l ++ l.reverse) + 7
    ∃ M : ℕ, 0 < M ∧ ∀ v : List Bool, M.totient ∣ v.length →
      ∃ z : List Bool, z.length = M*M.totient ∧
        ∀ d : ℕ, 2 ≤ d → d ≤ L → ¬ d ∣ m (z++v) := by
  intro f V m
  let P := (Finset.range (L+1)).filter fun p => p.Prime ∧ ¬p ∣ 217821780
  let M := ∏ p ∈ P, p
  have hpos : 0 < M := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
  have hco : M.Coprime 217821780 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    obtain ⟨_,hprime,hnd⟩ := Finset.mem_filter.mp hp
    exact hprime.coprime_iff_not_dvd.mpr hnd
  refine ⟨M,hpos,?_⟩
  intro v hv
  obtain ⟨z,hz,he⟩ := full_residues M hpos hco v hv 1
  refine ⟨z,hz,?_⟩
  intro d hd hd' hdiv
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hl : p ≤ d := Nat.minFac_le (by omega)
  have hm : p ∣ m (z++v) := dvd_trans (Nat.minFac_dvd d) hdiv
  by_cases h : p ∣ 217821780
  · have hc : p.Coprime (m (z++v)) := Nat.Coprime.of_dvd_left h (fixed_primes _)
    exact hp.coprime_iff_not_dvd.mp hc hm
  · have hmem : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp,h⟩
    have hM : p ∣ M := Finset.dvd_prod_of_mem (fun t : ℕ => t) hmem
    exact hp.not_dvd_one ((he.dvd_iff hM).mp hm)

-- Squares fail modulo 5, cubes modulo 9 and fifth powers modulo 11.
lemma exponent_info {p e k : ℕ} (he : 1 < e) (h : p^e = 7+9900990*k) :
    5 ≤ e ∧ e.Coprime 10 ∧ p.Coprime 10 := by
  have exclude (q t : ℕ) (hq : q ∣ 9900990) (hq' : 0 < q)
      (ht : ∀ z : ℕ, z < q → z^t % q ≠ 7%q) : ¬t ∣ e := by
    rintro ⟨a,rfl⟩
    rw [Nat.mul_comm t a,pow_mul] at h
    have hmod : (p^a)^t ≡ 7 [MOD q] := by
      rw [h, add_comm]
      obtain ⟨b,hb⟩ := hq
      rw [hb,mul_assoc]
      exact Nat.ModEq.modulus_mul_add
    exact ht _ (Nat.mod_lt _ hq') ((Nat.pow_mod _ _ _).symm.trans hmod)
  have h2 : ¬ 2 ∣ e := exclude 5 2 (by decide) (by decide) (by intro z hz; interval_cases z <;> decide)
  have h3 : ¬ 3 ∣ e := exclude 9 3 (by decide) (by decide) (by intro z hz; interval_cases z <;> decide)
  have h5 : ¬ 5 ∣ e := exclude 11 5 (by decide) (by decide) (by intro z hz; interval_cases z <;> decide)
  refine ⟨by omega, ?_, ?_⟩
  · rw [show 10=2*5 by decide,Nat.coprime_mul_iff_right]
    exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm,
      ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5).symm⟩
  · have hc : Nat.Coprime 10 (p^e) := by
      rw [h, show 9900990 * k = 10 * (990099*k) by ring,Nat.coprime_add_mul_left_right]
      decide
    exact ((Nat.coprime_pow_right_iff (by omega : 0 < e) _ _).mp hc).symm

lemma phi_decimal (n : ℕ) : Nat.totient (10^(n+1)) = 4*10^n := by
  rw [show 10=2*5 by decide,mul_pow,Nat.totient_mul
    (((by decide : Nat.Coprime 2 5).pow_left _).pow_right _),
    Nat.totient_prime_pow Nat.prime_two (by omega),
    Nat.totient_prime_pow (by decide : Nat.Prime 5) (by omega)]
  simp only [Nat.add_sub_cancel,mul_pow]
  norm_num
  ring

-- The exponent is invertible modulo the totient of every decimal modulus.
lemma decimal_roots {a b e n : ℕ} (hc : e.Coprime 10) (he : 0 < e)
    (ha : a.Coprime 10) (hb : b.Coprime 10)
    (hl : a < 10^(n+1)) (hr : b < 10^(n+1))
    (hd : a^e ≡ b^e [MOD 10^(n+1)]) : a = b := by
  let M := 10^(n+1)
  have hc' : e.Coprime M.totient := by
    unfold M
    rw [phi_decimal]
    exact Nat.Coprime.mul_right ((hc.of_dvd_right (by decide : 2 ∣ 10)).pow_right 2)
      (hc.pow_right n)
  have hp : 0 < M.totient := Nat.totient_pos.mpr (by unfold M; positivity)
  let i := M.totient.totient - 1
  have hf : 1 ≡ e*(e^i) [MOD M.totient] := by
    rw [← pow_succ',show i+1 = M.totient.totient by
      have hx := Nat.totient_pos.mpr hp
      unfold i
      omega]
    exact (Nat.ModEq.pow_totient hc').symm
  have hpos : 1 ≤ e*(e^i) := Nat.mul_pos he (Nat.pow_pos he)
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hpos).mp hf
  have hpow (z : ℕ) (h : z.Coprime 10) : (z^e)^(e^i) ≡ z [MOD M] := by
    have hz : z^M.totient ≡ 1 [MOD M] := Nat.ModEq.pow_totient (h.pow_right _)
    rw [←pow_mul,show e * (e^i) = 1+M.totient*j by omega,pow_add,pow_one,pow_mul]
    simpa using (hz.pow j).mul_left z
  have hab := (hpow a ha).symm.trans ((hd.pow (e^i)).trans (hpow b hb))
  change a % 10^(n+1) = b % 10^(n+1) at hab
  simpa only [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] using hab

-- Represent words as lists while retaining the cardinality of a Boolean function space.
lemma word_set (n : ℕ) :
    let W := fun (k : ℕ) => (Finset.univ : Finset (Fin k → Bool)).image List.ofFn
    (W n).card = 2^n ∧ ∀ v : List Bool, v ∈ W n ↔ v.length = n := by
  intro W
  constructor
  · simp only [W,Finset.card_image_of_injective _ List.ofFn_injective,
      Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  · intro v
    constructor
    · intro h
      obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
      exact List.length_ofFn
    · intro h
      subst n
      exact Finset.mem_image.mpr ⟨v.get,Finset.mem_univ _,List.ofFn_get _⟩

lemma m_size (n : ℕ) (w : List Bool) (hw : w.length = 2*n) :
    let f := fun (b : Bool) => if b then 7821 else 9999
    let V := fun (l : List Bool) => Nat.ofDigits 10000 (l.map f)
    let m := fun (l : List Bool) => 10 * V (l ++ l.reverse) + 7
    1 < m w ∧ m w < 10^(16*n+1) := by
  intro f V m
  have ht : V (w++w.reverse) < 10000^((w++w.reverse).map f).length := by
    apply Nat.ofDigits_lt_base_pow_length (by decide)
    intro x hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    cases b <;> decide
  rw [List.length_map,List.length_append,List.length_reverse,hw] at ht
  rw [show 16*n+1 = 4*(2*n+2*n)+1 by omega, pow_succ, pow_mul,
    show (10:ℕ)^4 = 10000 by decide]
  unfold m
  omega

-- The first n blocks determine the candidate modulo 10^(4n+1).
lemma low_digits (w : List Bool) (n : ℕ) (hn : n ≤ w.length) :
    let f := fun (b : Bool) => if b then 7821 else 9999
    let V := fun (l : List Bool) => Nat.ofDigits 10000 (l.map f)
    let m := fun (l : List Bool) => 10 * V (l ++ l.reverse) + 7
    m w ≡ 10*V (w.take n)+7 [MOD 10^(4*n+1)] := by
  intro f V m
  have ht : w++w.reverse = w.take n ++ (w.drop n ++ w.reverse) := by
    rw [←List.append_assoc,List.take_append_drop]
  have hw : V (w++w.reverse) = V (w.take n)+10000^n*V (w.drop n ++ w.reverse) := by
    rw [ht]
    have hx : V (w.take n ++ (w.drop n ++ w.reverse)) =
        V (w.take n)+10000^(w.take n).length*V (w.drop n ++ w.reverse) :=
      append_word _ _
    simpa only [List.length_take,Nat.min_eq_left hn] using hx
  unfold m
  rw [hw, pow_succ,pow_mul,show (10:ℕ)^4=10000 by decide]
  rw [show 10 * (V (w.take n)+10000^n*V (w.drop n ++ w.reverse))+7 =
      10000^n*10*V (w.drop n ++ w.reverse)+(10*V (w.take n)+7) by ring]
  exact Nat.ModEq.modulus_mul_add

-- In a proper power the root is smaller than the modulus given by the first half.
lemma power_shape {n y p e : ℕ} (hp : p.Prime) (he : 1 < e) (hy : p^e = y)
    (hk : ∃ k : ℕ, y = 7+9900990*k) (hs : y < 10^(16*n+1)) :
    e < 4*(16*n+1) ∧ p < 10^(4*n+1) ∧ e.Coprime 10 ∧ p.Coprime 10 := by
  obtain ⟨k,hk⟩ := hk
  obtain ⟨h5,hc,hd⟩ := exponent_info he (hy.trans hk)
  refine ⟨?_,?_,hc,hd⟩
  · by_contra! hl
    apply hs.not_ge
    calc
      10^(16*n+1) ≤ (2^4)^(16*n+1) := Nat.pow_le_pow_left (by decide) _
      _ = 2^(4*(16*n+1)) := (pow_mul _ _ _).symm
      _ ≤ 2^e := Nat.pow_le_pow_right (by decide) hl
      _ ≤ p^e := Nat.pow_le_pow_left hp.two_le _
      _ = y := hy
  · by_contra! hl
    apply hs.not_ge
    calc
      10^(16*n+1) ≤ 10^((4*n+1)*5) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (10^(4*n+1))^5 := pow_mul _ _ _
      _ ≤ p^5 := Nat.pow_le_pow_left hl _
      _ ≤ p^e := Nat.pow_le_pow_right hp.pos h5
      _ = y := hy

-- Encode each proper prime power by its first n blocks and its exponent.
open Classical in
lemma few_powers (n : ℕ) :
    let f := fun (b : Bool) => if b then 7821 else 9999
    let V := fun (l : List Bool) => Nat.ofDigits 10000 (l.map f)
    let m := fun (l : List Bool) => 10 * V (l ++ l.reverse) + 7
    let W := fun (k : ℕ) => (Finset.univ : Finset (Fin k → Bool)).image List.ofFn
    ((W (2*n)).filter (fun v => IsPrimePow (m v) ∧ ¬(m v).Prime)).card ≤
      2^n * (4*(16*n+1)) := by
  classical
  intro f V m W
  let S := (W (2*n)).filter (fun v => IsPrimePow (m v) ∧ ¬(m v).Prime)
  have hlen (v : List Bool) (hv : v ∈ S) : v.length = 2*n :=
    ((word_set (2*n)).2 v).mp (Finset.mem_filter.mp hv).1
  have hpow (v : List Bool) (hv : v ∈ S) :
      ∃ p e : ℕ, p.Prime ∧ 1 < e ∧ p^e = m v := by
    obtain ⟨_,⟨p,e,hp,he,hy⟩,hcom⟩ := Finset.mem_filter.mp hv
    have hp' := Nat.prime_iff.mpr hp
    refine ⟨p,e,hp',?_,hy⟩
    by_contra! h
    have he' : e = 1 := by omega
    rw [he',pow_one] at hy
    exact hcom (hy ▸ hp')
  choose! P E hPe using hpow
  have hb (v) (hv : v ∈ S) :
      E v < 4*(16*n+1) ∧ P v < 10^(4*n+1) ∧ (E v).Coprime 10 ∧ (P v).Coprime 10 :=
    power_shape (hPe v hv).1 (hPe v hv).2.1 (hPe v hv).2.2 (residue v)
      (m_size n v (hlen v hv)).2
  suffices S.card ≤ ((W n) ×ˢ (Finset.range (4*(16*n+1)))).card by
    rw [Finset.card_product,Finset.card_range,show (W n).card = 2^n from (word_set n).1] at this
    exact this
  apply Finset.card_le_card_of_injOn (fun v => (v.take n,E v))
  · intro v hv
    refine Finset.mem_product.mpr ⟨((word_set n).2 _).mpr ?_,Finset.mem_range.mpr (hb v hv).1⟩
    rw [List.length_take, hlen v hv]
    omega
  · intro u hu v hv heq
    have hu' := hlen u hu
    have hv' := hlen v hv
    obtain ⟨ht,he⟩ : u.take n = v.take n ∧ E u = E v := Prod.mk.inj heq
    have hx : m u ≡ m v [MOD 10^(4*n+1)] := by
      have hl : m u ≡ 10*V (u.take n)+7 [MOD 10^(4*n+1)] := low_digits u n (by omega)
      rw [ht] at hl
      exact hl.trans (low_digits v n (by omega)).symm
    have ha := (hPe u hu).2.2
    have hd := (hPe v hv).2.2
    rw [he] at ha
    rw [←ha,←hd] at hx
    have ep := (hPe v hv).2.1
    have hroot := decimal_roots (hb v hv).2.2.1 (by omega) (hb u hu).2.2.2
      (hb v hv).2.2.2 (hb u hu).2.1 (hb v hv).2.1 hx
    rw [hroot] at ha
    exact blocks_injective (ha.symm.trans hd)

-- Each free suffix admits a 42-block prefix giving a multiple of 7.
lemma lots_of_sevens (n : ℕ) (hn : 21 ≤ n) (hd : 3 ∣ n) :
    let f := fun (b : Bool) => if b then 7821 else 9999
    let V := fun (l : List Bool) => Nat.ofDigits 10000 (l.map f)
    let m := fun (l : List Bool) => 10 * V (l ++ l.reverse) + 7
    let W := fun (k : ℕ) => (Finset.univ : Finset (Fin k → Bool)).image List.ofFn
    2^(2*n-42) ≤ ((W (2*n)).filter (fun w => 7 ∣ m w)).card := by
  classical
  intro f V m W
  let T := W (2*n-42)
  have hl (v : List Bool) (hv : v ∈ T) : v.length = 2*n-42 :=
    ((word_set (2*n-42)).2 v).mp hv
  have liftOne (v : List Bool) (hv : v ∈ T) :
      ∃ z : List Bool, z.length = 42 ∧ 7 ∣ m (z++v) := by
    have hp : Nat.totient 7 = 6 := by decide +kernel
    have hv' : Nat.totient 7 ∣ v.length := by
      rw [hp,hl v hv]
      obtain ⟨k,hk⟩ := hd
      omega
    obtain ⟨z,hz,he⟩ := full_residues 7 (by decide) (by decide) v hv' 0
    rw [hp] at hz
    exact ⟨z,hz,Nat.modEq_zero_iff_dvd.mp he⟩
  choose! Z hZ using liftOne
  rw [← show T.card = 2^(2*n-42) from (word_set _).1]
  apply Finset.card_le_card_of_injOn (fun v => Z v ++ v)
  · intro v hv
    refine Finset.mem_filter.mpr ⟨((word_set _).2 _).mpr ?_,(hZ v hv).2⟩
    rw [List.length_append,(hZ v hv).1,hl v hv]
    omega
  · intro u hu v hv heq
    exact List.append_inj_right heq ((hZ u hu).1.trans (hZ v hv).1.symm)

-- Only 7 contributes to the signed sum below the two open divisor ranges.
open ArithmeticFunction in
lemma small_weight (x : ℕ) (hx : ∃ k : ℕ, x = 7+9900990*k) :
    ∑ d ∈ x.divisors.filter (fun d => d ≤ 7), (moebius d : ℝ) * ArithmeticFunction.log d =
      -(if 7 ∣ x then Real.log 7 else 0) := by
  obtain ⟨k,hk⟩ := hx
  have hx0 : x ≠ 0 := by omega
  trans ∑ d ∈ x.divisors.filter (fun d => d ≤ 7), (if d = 7 then -Real.log 7 else 0)
  · apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hmem,hle⟩ := Finset.mem_filter.mp hd
    have hdiv := Nat.dvd_of_mem_divisors hmem
    by_cases h : d = 7
    · subst d
      simp [moebius_apply_prime Nat.prime_seven, ArithmeticFunction.log_apply]
    · have hi : d = 1 := by
        interval_cases d <;> omega
      subst d
      simp [ArithmeticFunction.log_apply]
  · by_cases h7 : 7 ∣ x <;> simp [Nat.mem_divisors,hx0,h7]

-- Separate the two open sums from the known small-divisor contribution.
open ArithmeticFunction in
lemma split_mass (x R : ℕ) (hx : ∃ k : ℕ, x = 7+9900990*k) (hR : 7 ≤ R) :
    let F := fun d => (moebius d : ℝ) * ArithmeticFunction.log d
    vonMangoldt x +
      (∑ d ∈ x.divisors.filter (fun d => 7 < d ∧ d ≤ R), F d) +
      (∑ d ∈ x.divisors.filter (fun d => R < d), F d) =
        if 7 ∣ x then Real.log 7 else 0 := by
  intro F
  let S := x.divisors
  have hm : ∑ d ∈ S, F d = -vonMangoldt x := sum_moebius_mul_log_eq
  have hs : ∑ d ∈ S.filter (fun d => d ≤ 7), F d =
      -(if 7 ∣ x then Real.log 7 else 0) := small_weight x hx
  have h := Finset.sum_filter_add_sum_filter_not S (fun d => d ≤ 7) F
  have h' := Finset.sum_filter_add_sum_filter_not (S.filter fun d => ¬d ≤ 7) (fun d => d ≤ R) F
  have hu : ((S.filter fun d => ¬d ≤ 7).filter fun d => ¬d ≤ R) =
      S.filter (fun d => R < d) := by
    ext d
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,by have ho := h.2; omega⟩,
      fun h => ⟨⟨h.1,by have ho := h.2; omega⟩,by have ho := h.2; omega⟩⟩
  rw [hu, Finset.filter_filter] at h'
  simp only [not_le] at h h'
  change vonMangoldt x + (∑ d ∈ S.filter (fun d => 7 < d ∧ d ≤ R), F d) +
    (∑ d ∈ S.filter (fun d => R < d), F d) = _
  linarith

-- The lower bound from 7 eventually dominates twice the mass of all proper powers.
lemma power_margin {n : ℕ} (hn : 100 ≤ n) :
    2 * (2^n * (4*(16*n+1)) * (10*(16*n+1))) < (2:ℕ)^(2*n-42) := by
  have h : 80 * (16*n+1)^2 < (2:ℕ)^(n-42) := by
    induction n, hn using Nat.le_induction with
    | base => decide +kernel
    | succ n hn ih =>
      rw [show n+1-42 = (n-42)+1 by omega,pow_succ (2:ℕ)]
      nlinarith [Nat.mul_self_le_mul_self hn]
  rw [show 2*n-42 = n+(n-42) by omega,pow_add]
  convert Nat.mul_lt_mul_of_pos_left h (by positivity : (0:ℕ)<2^n) using 1
  ring

-- The opposite offsets in the two estimates cancel after summing over the row.
open ArithmeticFunction in
lemma average_gap (W : Finset (List Bool)) (m : List Bool → ℕ) (R : ℕ)
    (hR : 7 ≤ R) (hm : ∀ w, ∃ k : ℕ, m w = 7 + 9900990*k)
    (h1 : (∑ w ∈ W, ∑ d ∈ (m w).divisors.filter (fun d => 7 < d ∧ d ≤ R),
      (moebius d : ℝ) * ArithmeticFunction.log d) ≤ -(2 * (W.card : ℝ)))
    (h2 : (∑ w ∈ W, ∑ d ∈ (m w).divisors.filter (fun d => R < d),
      (moebius d : ℝ) * ArithmeticFunction.log d) ≤ 2 * (W.card : ℝ)) :
    ((W.filter (fun w => 7 ∣ m w)).card : ℝ) ≤
      2 * (∑ w ∈ W, vonMangoldt (m w)) := by
  have h : (∑ w ∈ W, (vonMangoldt (m w) +
        (∑ d ∈ (m w).divisors.filter (fun d => 7 < d ∧ d ≤ R),
            (moebius d : ℝ) * ArithmeticFunction.log d) +
        (∑ d ∈ (m w).divisors.filter (fun d => R < d),
            (moebius d : ℝ) * ArithmeticFunction.log d))) =
      ∑ w ∈ W, (if 7 ∣ m w then Real.log 7 else 0) :=
    Finset.sum_congr rfl (fun w _ => split_mass (m w) R (hm w) hR)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at h
  have hl : (1:ℝ) / 2 ≤ Real.log 7 :=
    le_trans (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) (by norm_num))
  have hh := mul_le_mul_of_nonneg_left hl
    (show (0:ℝ) ≤ ((W.filter (fun w => 7 ∣ m w)).card : ℝ) by positivity)
  linarith

-- If the row has no primes, only proper prime powers can contribute to this sum.
open Classical ArithmeticFunction in
lemma upper_mass (n : ℕ) :
    let f := fun (b : Bool) => if b then 7821 else 9999
    let V := fun (l : List Bool) => Nat.ofDigits 10000 (l.map f)
    let m := fun (l : List Bool) => 10 * V (l ++ l.reverse) + 7
    let W := fun (k : ℕ) => (Finset.univ : Finset (Fin k → Bool)).image List.ofFn
    (∀ v ∈ W (2*n), ¬(m v).Prime) →
    (∑ v ∈ W (2*n), vonMangoldt (m v)) ≤
      ↑(2^n * (4*(16*n+1)) * (10*(16*n+1)) : ℕ) := by
  classical
  intro f V m W h
  let S := (W (2*n)).filter fun w => IsPrimePow (m w) ∧ ¬(m w).Prime
  have he : (∑ v ∈ S, vonMangoldt (m v)) = ∑ v ∈ W (2*n), vonMangoldt (m v) := by
    refine Finset.sum_filter_of_ne ?_
    intro v hv he'
    exact ⟨Classical.byContradiction fun h' => he' (vonMangoldt_eq_zero_iff.mpr h'), h v hv⟩
  have hc : S.card ≤ 2^n * (4*(16*n+1)) := few_powers n
  have hb (v : List Bool) (hv : v ∈ S) :
      vonMangoldt (m v) ≤ ((10*(16*n+1) : ℕ) : ℝ) := by
    have hl : v.length = 2*n := ((word_set _).2 _).mp (Finset.mem_filter.mp hv).1
    have hm : 1 < m v ∧ m v < 10^(16*n+1) := m_size n v hl
    have hm' : (0:ℝ) < (m v : ℝ) := by exact_mod_cast (zero_lt_one.trans hm.1)
    have ht : (m v : ℝ) ≤ (10:ℝ)^(16*n+1) := by exact_mod_cast hm.2.le
    apply ArithmeticFunction.vonMangoldt_le_log.trans
    apply (Real.log_le_log hm' ht).trans
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, mul_comm (10:ℝ)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (by norm_num)) (by positivity)
  rw [←he]
  exact (Finset.sum_le_card_nsmul S (fun v => vonMangoldt (m v)) _ hb).trans
    (by rw [nsmul_eq_mul, Nat.cast_mul (2^n * (4*(16*n+1)) : ℕ)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

-- The first estimate uses only frequencies of the zero class at bounded moduli.
lemma frequency_sum (W : Finset (List Bool)) (m : List Bool → ℕ)
    (hm : ∀ w, m w ≠ 0) (R : ℕ) (F : ℕ → ℝ) :
    (∑ w ∈ W, ∑ d ∈ (m w).divisors.filter (fun d => 7 < d ∧ d ≤ R), F d) =
      ∑ d ∈ Finset.Ioc 7 R, ((W.filter (fun w => m w % d = 0)).card : ℝ) * F d := by
  have h (w : List Bool) : (m w).divisors.filter (fun d => 7 < d ∧ d ≤ R) =
      (Finset.Ioc 7 R).filter (fun d => m w % d = 0) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors,
      Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,hm w⟩,h.1⟩⟩
  simp only [h, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem main : H1 → H2 → OMA.R_oeis_a085331_R2.H2 := by
  classical
  intro h1 h2
  obtain ⟨T, ht⟩ := h1
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨j, hj, hu⟩ := h2 (a+T+100)
  let n := 3*j
  have hn : 100 ≤ n := by unfold n; omega
  have ha : a < n := by unfold n; omega
  have hd : 3 ∣ n := ⟨j, rfl⟩
  have ht' : T ≤ 2*n := by unfold n; omega
  have hj' : 6*j = 2*n := by unfold n; omega
  rw [hj'] at hu
  let f := fun (b : Bool) => if b then 7821 else 9999
  let V := fun (l : List Bool) => Nat.ofDigits 10000 (l.map f)
  let m := fun (l : List Bool) => 10 * V (l ++ l.reverse) + 7
  let W := fun (k : ℕ) => (Finset.univ : Finset (Fin k → Bool)).image List.ofFn
  have hR : 7 ≤ (2:ℕ)^(2*n) :=
    le_trans (by decide : 7 ≤ 2^3) (Nat.pow_le_pow_right (by decide) (by omega))
  have hm0 (v : List Bool) : m v ≠ 0 := by
    unfold m
    omega
  have hL := average_gap (W (2*n)) m (2^(2*n)) hR residue
    (by rw [frequency_sum _ _ hm0]; exact ht _ ht') hu
  have hZ : 2^(2*n-42) ≤ ((W (2*n)).filter (fun w => 7 ∣ m w)).card :=
    lots_of_sevens n (by omega) hd
  have hit : ∃ w ∈ W (2*n), (m w).Prime := by
    by_contra! h
    have hlo : (↑(2^(2*n-42) : ℕ) : ℝ) ≤
        2 * (∑ w ∈ W (2*n), ArithmeticFunction.vonMangoldt (m w)) :=
      le_trans (by exact_mod_cast hZ) hL
    have hhi := mul_le_mul_of_nonneg_left (upper_mass n h) (by norm_num : (0:ℝ) ≤ 2)
    have hb : 2 * (2^n * (4*(16*n+1)) * (10*(16*n+1))) ≥ (2:ℕ)^(2*n-42) := by
      exact_mod_cast hlo.trans hhi
    exact (power_margin hn).not_ge hb
  obtain ⟨w, hw, hp⟩ := hit
  have hw' := ((word_set (2*n)).2 w).mp hw
  obtain ⟨x,hx,hr,hl⟩ := mirrored (w++w.reverse) (by simp)
  change x + 2 = 2 * m w at hx
  change rev10 x = 3 * m w at hr
  have hm : (x+2)/2 = m w := by omega
  refine ⟨x, ⟨hm.symm ▸ hp, by omega⟩, ?_⟩
  rw [List.length_append,List.length_reverse,hw'] at hl
  have ht'' : 4*(2*n+2*n)+1 < 10^(4*(2*n+2*n)+1) := Nat.lt_pow_self (by decide)
  omega

end OMA.R_oeis_a085331_R2_H2_R1
