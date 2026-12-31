import OMAStatements.S_oeis_a158521

-- Reduction oeis-a158521.R1 of A158521: Primes which yield primes when "13" is prefixed or appended.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a158521_R1

/-
Work on each interval of (k + 1)-digit integers. A counts the points
surviving trial division on all three forms through w. We prove that
for k ≥ 13 there are at least 2 ^ k of them, uniformly in the shift.

R y means every prime divisor of y exceeds y ^ (2/5), for y > 1.
This allows both primes and products of two primes. The first estimate
is a lower bound for the simultaneous sift. Each subsequent estimate
is an upper bound on a sum over two prime variables a ≤ b, including
a = b. They apply in order to the input, prefix and suffix. In the
last two sums the inverse is checked by substitution into the form.

Write W = A.card times the cube of the primorial. The factor W / D
adjusts for the small primes already removed and the three digit scales.
All four estimates are conjectural. The margin 2/9 − 3/14 = 1/126
allows us to count a point against every form on which it is composite.
-/

def H1 : Prop :=
  ∀ L : ℕ, ∃ k ≥ L,
  let w := max k 13
  let u := fun n : ℕ => 13 * 10 ^ (k + 1) + n
  let v := fun n : ℕ => 100 * n + 13
  let I := Finset.Ico (10 ^ k) (10 ^ (k + 1))
  let A := I.filter fun n => w < n.minFac ∧ w < (u n).minFac ∧ w < (v n).minFac
  let D := (k + 1) * (k + 2) * (k + 3) * (∏ q ∈ w.primesLE, (q - 1)) ^ 3
  let R := fun y : ℕ => y ^ 2 < y.minFac ^ 5
  let B := I.filter fun n => R n ∧ R (u n) ∧ R (v n)
  2 * (A.card * (primorial w) ^ 3) ≤ 9 * D * B.card

def H2 : Prop :=
  ∃ L : ℕ, ∀ k ≥ L,
  let w := max k 13
  let u := fun n : ℕ => 13 * 10 ^ (k + 1) + n
  let v := fun n : ℕ => 100 * n + 13
  let I := Finset.Ico (10 ^ k) (10 ^ (k + 1))
  let A := I.filter fun n => w < n.minFac ∧ w < (u n).minFac ∧ w < (v n).minFac
  let D := (k + 1) * (k + 2) * (k + 3) * (∏ q ∈ w.primesLE, (q - 1)) ^ 3
  let R := fun y : ℕ => y ^ 2 < y.minFac ^ 5
  let N : ℕ := 10 ^ (k + 1)
  let U := fun n : ℕ => n ∈ I ∧ R (u n) ∧ R (v n)
  let pairs := ((Nat.primesLE (Nat.sqrt N)).product (Nat.primesLE N)).filter fun z =>
    z.1 ≤ z.2 ∧ z.2 ^ 2 < z.1 ^ 3 ∧ U (z.1 * z.2)
  14 * D * pairs.card ≤ A.card * (primorial w) ^ 3

def H3 : Prop :=
  ∃ L : ℕ, ∀ k ≥ L,
  let w := max k 13
  let u := fun n : ℕ => 13 * 10 ^ (k + 1) + n
  let v := fun n : ℕ => 100 * n + 13
  let I := Finset.Ico (10 ^ k) (10 ^ (k + 1))
  let A := I.filter fun n => w < n.minFac ∧ w < (u n).minFac ∧ w < (v n).minFac
  let D := (k + 1) * (k + 2) * (k + 3) * (∏ q ∈ w.primesLE, (q - 1)) ^ 3
  let R := fun y : ℕ => y ^ 2 < y.minFac ^ 5
  let N : ℕ := 14 * 10 ^ (k + 1)
  let g : ℕ → ℕ := fun y : ℕ => y - 13 * 10 ^ (k + 1)
  let U := fun n : ℕ => n ∈ I ∧ R n ∧ R (v n)
  let pairs := ((Nat.primesLE (Nat.sqrt N)).product (Nat.primesLE N)).filter fun z =>
    z.1 ≤ z.2 ∧ z.2 ^ 2 < z.1 ^ 3 ∧ u (g (z.1 * z.2)) = z.1 * z.2 ∧ U (g (z.1 * z.2))
  14 * D * pairs.card ≤ A.card * (primorial w) ^ 3

def H4 : Prop :=
  ∃ L : ℕ, ∀ k ≥ L,
  let w := max k 13
  let u := fun n : ℕ => 13 * 10 ^ (k + 1) + n
  let v := fun n : ℕ => 100 * n + 13
  let I := Finset.Ico (10 ^ k) (10 ^ (k + 1))
  let A := I.filter fun n => w < n.minFac ∧ w < (u n).minFac ∧ w < (v n).minFac
  let D := (k + 1) * (k + 2) * (k + 3) * (∏ q ∈ w.primesLE, (q - 1)) ^ 3
  let R := fun y : ℕ => y ^ 2 < y.minFac ^ 5
  let N : ℕ := 100 * 10 ^ (k + 1) + 13
  let g : ℕ → ℕ := fun y : ℕ => y / 100
  let U := fun n : ℕ => n ∈ I ∧ R n ∧ R (u n)
  let pairs := ((Nat.primesLE (Nat.sqrt N)).product (Nat.primesLE N)).filter fun z =>
    z.1 ≤ z.2 ∧ z.2 ^ 2 < z.1 ^ 3 ∧ v (g (z.1 * z.2)) = z.1 * z.2 ∧ U (g (z.1 * z.2))
  14 * D * pairs.card ≤ A.card * (primorial w) ^ 3

lemma blockDigits {k p : ℕ} (h : 10 ^ k ≤ p) (h' : p < 10 ^ (k + 1)) :
    (Nat.digits 10 p).length = k + 1 := by
  have hpos : 0 < 10 ^ k := by positivity
  rw [Nat.length_digits 10 p (by decide) (by omega), Nat.log_eq_of_pow_le_of_lt_pow h h']

-- For q > 3 each concatenation can exclude at most one of 1, 2, 3.
lemma avoidLocal (k q : ℕ) (hq : q.Prime) :
    ∃ r : ℕ, ¬ q ∣ r ∧ ¬ q ∣ 13 * 10 ^ (k + 1) + r ∧ ¬ q ∣ 100 * r + 13 := by
  by_cases h2 : q = 2
  · subst q
    exact ⟨1, by decide, by rw [pow_succ]; omega, by decide⟩
  by_cases h3 : q = 3
  · subst q
    have ht : 10 ^ (k + 1) ≡ 1 [MOD 3] := by
      simpa using (show 10 ≡ 1 [MOD 3] by decide).pow (k + 1)
    refine ⟨1, by decide, ?_, by decide⟩
    exact mt (((ht.mul_left 13).add_right 1).dvd_iff (dvd_refl 3)).mp (by decide)
  have hq4 : 3 < q := by have := hq.two_le; omega
  have h1 : ¬ q ∣ 1 := hq.not_dvd_one
  have h2' : ¬ q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h3' : ¬ q ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) hq4
  let b := 13 * 10 ^ (k + 1)
  have hp12 (ha : q ∣ b + 1) (hb : q ∣ b + 2) : False :=
    h1 (by simpa using Nat.dvd_sub hb ha)
  have hp13 (ha : q ∣ b + 1) (hb : q ∣ b + 3) : False :=
    h2' (by simpa using Nat.dvd_sub hb ha)
  have hp23 (ha : q ∣ b + 2) (hb : q ∣ b + 3) : False :=
    h1 (by simpa using Nat.dvd_sub hb ha)
  have hs12 (ha : q ∣ 113) (hb : q ∣ 213) : False :=
    h1 (by simpa using Nat.dvd_gcd ha hb)
  have hs13 (ha : q ∣ 113) (hb : q ∣ 313) : False :=
    h1 (by simpa using Nat.dvd_gcd ha hb)
  have hs23 (ha : q ∣ 213) (hb : q ∣ 313) : False :=
    h1 (by simpa using Nat.dvd_gcd ha hb)
  by_contra hn
  have he1 := fun h h' => hn ⟨1, h1, h, h'⟩
  have he2 := fun h h' => hn ⟨2, h2', h, h'⟩
  have he3 := fun h h' => hn ⟨3, h3', h, h'⟩
  change (¬ q ∣ b + 1) → (¬ q ∣ 113) → False at he1
  change (¬ q ∣ b + 2) → (¬ q ∣ 213) → False at he2
  change (¬ q ∣ b + 3) → (¬ q ∣ 313) → False at he3
  tauto

lemma wheel (k : ℕ) :
    ∃ r < primorial k, ∀ t q : ℕ, q ≤ k → q.Prime →
      ¬ q ∣ t * primorial k + r ∧
      ¬ q ∣ 13 * 10 ^ (k + 1) + (t * primorial k + r) ∧
      ¬ q ∣ 100 * (t * primorial k + r) + 13 := by
  have hs : ∀ q ∈ k.primesLE, q ≠ 0 :=
    fun _ h => (Nat.mem_primesLE.mp h).2.ne_zero
  have hp : (k.primesLE : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun _ ha _ hb hab => (Nat.coprime_primes (Nat.mem_primesLE.mp ha).2
      (Nat.mem_primesLE.mp hb).2).mpr hab
  let a := fun q : ℕ => if hq : q.Prime then (avoidLocal k q hq).choose else 0
  let c := Nat.chineseRemainderOfFinset a id k.primesLE hs hp
  refine ⟨c.val, Nat.chineseRemainderOfFinset_lt_prod a id hs hp, ?_⟩
  intro t q hq hpr
  have hmem := Nat.mem_primesLE.mpr ⟨hq, hpr⟩
  have hdiv : q ∣ primorial k := Finset.dvd_prod_of_mem id hmem
  have he : t * primorial k + c.val ≡ a q [MOD q] := by
    have h : t * primorial k ≡ 0 [MOD q] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdiv _)
    simpa only [zero_add] using (h.add (show c.val ≡ a q [MOD q] from c.property q hmem))
  simp only [a, dif_pos hpr] at he
  obtain ⟨ha, hb, hd⟩ := (avoidLocal k q hpr).choose_spec
  exact ⟨mt (he.dvd_iff (dvd_refl _)).mp ha,
         mt ((he.add_left _).dvd_iff (dvd_refl _)).mp hb,
         mt (((he.mul_left _).add_right _).dvd_iff (dvd_refl _)).mp hd⟩

-- Take consecutive representatives starting with the first full period.
lemma wheelInterval (k r j : ℕ) (hr : r < primorial k) (hj : j < 2 ^ k) :
    let n := (10 ^ k / primorial k + 1 + j) * primorial k + r
    10 ^ k ≤ n ∧ n < 10 ^ (k + 1) := by
  have hu : 2 ^ k * primorial k ≤ 10 ^ k := by
    calc
      _ ≤ 2 ^ k * 4 ^ k := Nat.mul_le_mul_left _ (primorial_le_four_pow k)
      _ = 8 ^ k := (mul_pow 2 4 k).symm
      _ ≤ _ := Nat.pow_le_pow_left (by decide) _
  have hm : primorial k ≤ 10 ^ k :=
    (primorial_le_four_pow k).trans (Nat.pow_le_pow_left (by decide) _)
  have hj' := (Nat.mul_le_mul_right (primorial k) (show 1 + j ≤ 2 ^ k by omega)).trans hu
  have hl := Nat.lt_div_mul_add (a := 10 ^ k) (primorial_pos k)
  have hh := Nat.div_mul_le_self (10 ^ k) (primorial k)
  dsimp only
  rw [add_assoc, add_mul, pow_succ]
  rw [add_mul, one_mul] at hj'
  rw [add_mul, one_mul]
  omega

lemma rough_of_avoid {n k : ℕ} (hn : 1 < n)
    (h : ∀ q ≤ k, Nat.Prime q → ¬ q ∣ n) : k < n.minFac := by
  by_contra! hle
  exact h _ hle (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)

lemma roughCount (k : ℕ) (hk : 0 < k) :
    2 ^ k ≤ ((Finset.Ico (10 ^ k) (10 ^ (k + 1))).filter fun n : ℕ =>
      k < n.minFac ∧ k < (13 * 10 ^ (k + 1) + n).minFac ∧ k < (100 * n + 13).minFac).card := by
  obtain ⟨r, hr, H⟩ := wheel k
  let f := fun j : ℕ => (10 ^ k / primorial k + 1 + j) * primorial k + r
  apply le_trans (Finset.card_range (2 ^ k)).symm.le
  apply Finset.card_le_card_of_injOn f
  · intro j hj
    obtain ⟨h, h'⟩ : 10 ^ k ≤ f j ∧ f j < 10 ^ (k + 1) :=
      wheelInterval k r j hr (Finset.mem_range.mp hj)
    have hn : 1 < f j := lt_of_lt_of_le (one_lt_pow₀ (by decide) hk.ne') h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h, h'⟩,
      rough_of_avoid hn (fun q hq hpr => (H _ q hq hpr).1),
      rough_of_avoid (by omega) (fun q hq hpr => (H _ q hq hpr).2.1),
      rough_of_avoid (by omega) (fun q hq hpr => (H _ q hq hpr).2.2)⟩
  · intro i _ j _ he
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right (primorial_pos k)
      (Nat.add_right_cancel he))

lemma splitComposite {m : ℕ} (hm : 1 < m) (h : m < m.minFac ^ 3)
    (hc : ¬m.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a = m.minFac ∧ a * b = m := by
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  obtain ⟨b, hb⟩ := Nat.minFac_dvd m
  have hle : m.minFac ≤ b := by
    apply le_of_mul_le_mul_left _ hp.pos
    rw [←hb, ← sq]
    exact Nat.minFac_sq_le_self (by omega) hc
  have h2 : 1 < b := hp.two_le.trans hle
  refine ⟨_, b, hp, ?_, hle, rfl, hb.symm⟩
  by_contra hbc
  have hd : b ∣ m := ⟨m.minFac, hb.trans (mul_comm _ _)⟩
  have hl : m.minFac ≤ b.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le (dvd_trans (Nat.minFac_dvd b) hd)
  have hsq := (Nat.pow_le_pow_left hl 2).trans (Nat.minFac_sq_le_self (by omega) hbc)
  apply h.not_ge
  rw [pow_succ']
  exact (Nat.mul_le_mul_left m.minFac hsq).trans_eq hb.symm

lemma balancedFactors {m : ℕ} (hm : 1 < m)
    (hr : m ^ 2 < m.minFac ^ 5) (hc : ¬m.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b ^ 2 < a ^ 3 ∧ a * b = m := by
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hs : m < m.minFac ^ 3 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul]
    exact lt_trans hr (Nat.pow_lt_pow_right hp.one_lt (by decide))
  obtain ⟨a, b, ha, hb, hle, he, hab⟩ := splitComposite hm hs hc
  refine ⟨a, b, ha, hb, hle, ?_, hab⟩
  apply (Nat.mul_lt_mul_left (pow_pos ha.pos 2)).mp
  rw [← mul_pow, hab, ← pow_add, he]
  exact hr

-- Recover the input by applying g to the product, so this map is injective.
lemma countLoss (s : Finset ℕ) (N : ℕ) (f g : ℕ → ℕ)
    (U : ℕ → Prop) [DecidablePred U]
    (hs : ∀ n ∈ s, 1 < f n ∧ f n < N ∧ (f n) ^ 2 < (f n).minFac ^ 5 ∧
      g (f n) = n ∧ U n) :
    (s.filter fun n => ¬ (f n).Prime).card ≤
    (((Nat.primesLE (Nat.sqrt N)).product (Nat.primesLE N)).filter fun z =>
      z.1 ≤ z.2 ∧ z.2 ^ 2 < z.1 ^ 3 ∧ f (g (z.1 * z.2)) = z.1 * z.2 ∧ U (g (z.1 * z.2))).card := by
  classical
  let t := s.filter fun n => ¬ (f n).Prime
  have aux : ∀ n ∈ t, ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b ^ 2 < a ^ 3 ∧ a * b = f n := by
    intro n hn
    obtain ⟨h, h'⟩ := Finset.mem_filter.mp hn
    exact balancedFactors (hs n h).1 (hs n h).2.2.1 h'
  choose! a b hab using aux
  apply Finset.card_le_card_of_injOn (fun n => (a n, b n))
  · intro n hn
    obtain ⟨_, hu, _, hg, hU⟩ := hs n (Finset.mem_filter.mp hn).1
    obtain ⟨ha, hb, hle, hbal, he⟩ := hab n hn
    have ha' : a n ≤ Nat.sqrt N := Nat.le_sqrt.mpr
      ((Nat.mul_le_mul_left _ hle).trans (he.le.trans hu.le))
    have hb' : b n ≤ N :=
      (Nat.le_mul_of_pos_left _ ha.pos).trans (he.le.trans hu.le)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨ha', ha⟩,
      Nat.mem_primesLE.mpr ⟨hb', hb⟩⟩, hle, hbal, ?_⟩
    rw [he, hg]
    exact ⟨rfl, hU⟩
  · intro n hn m hm he
    have hen := (hab n hn).2.2.2.2
    have hem := (hab m hm).2.2.2.2
    have hn' := (hs n (Finset.mem_filter.mp hn).1).2.2.2.1
    have hm' := (hs m (Finset.mem_filter.mp hm).1).2.2.2.1
    have hh : a n * b n = a m * b m := congrArg (fun z : ℕ × ℕ => z.1 * z.2) he
    rw [hen, hem] at hh
    exact hn'.symm.trans ((congrArg g hh).trans hm')

lemma leavePrimes (s : Finset ℕ) (u v : ℕ → ℕ) (W D : ℕ)
    (h0 : 2 * W ≤ 9 * D * s.card)
    (h1 : 14 * D * (s.filter fun n => ¬ n.Prime).card ≤ W)
    (h2 : 14 * D * (s.filter fun n => ¬ (u n).Prime).card ≤ W)
    (h3 : 14 * D * (s.filter fun n => ¬ (v n).Prime).card ≤ W) :
    W ≤ 126 * D * (s.filter fun n => n.Prime ∧ (u n).Prime ∧ (v n).Prime).card := by
  let a := s.filter fun n => ¬ n.Prime
  let b := s.filter fun n => ¬ (u n).Prime
  let c := s.filter fun n => ¬ (v n).Prime
  let t := s.filter fun n => n.Prime ∧ (u n).Prime ∧ (v n).Prime
  have hsub : s ⊆ ((a ∪ b) ∪ c) ∪ t := by
    intro n hn
    simp only [a, b, c, t, Finset.mem_union, Finset.mem_filter, hn, true_and]
    tauto
  have hcard : s.card ≤ a.card + b.card + c.card + t.card := by
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have he := Nat.mul_le_mul_left D hcard
  change 14 * D * a.card ≤ W at h1
  change 14 * D * b.card ≤ W at h2
  change 14 * D * c.card ≤ W at h3
  change W ≤ 126 * D * t.card
  simp only [mul_add, mul_assoc] at he h0 h1 h2 h3 ⊢
  omega

lemma normalizeCount {k a t : ℕ} (ha : 2 ^ k ≤ a)
    (h : a * (primorial k) ^ 3 ≤
      126 * ((k + 1) * (k + 2) * (k + 3) * (∏ q ∈ k.primesLE, (q - 1)) ^ 3) * t) :
    2 ^ k ≤ 126 * ((k + 1) * (k + 2) * (k + 3)) * t := by
  have hprod : (∏ q ∈ k.primesLE, (q - 1)) ≤ primorial k := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.prod_le_prod' (fun _ _ => Nat.sub_le _ _)
  apply le_of_mul_le_mul_right _ (pow_pos (primorial_pos k) 3)
  calc
    _ ≤ a * primorial k ^ 3 := Nat.mul_le_mul_right _ ha
    _ ≤ _ := h
    _ ≤ 126 * ((k + 1) * (k + 2) * (k + 3) * (primorial k) ^ 3) * t := by gcongr
    _ = _ := by ring

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a158521.main := by
  rintro hB ⟨L₁, h₁⟩ ⟨L₂, h₂⟩ ⟨L₃, h₃⟩
  rw [Set.infinite_iff_exists_gt]
  intro bound
  obtain ⟨k, hk, hlow⟩ := hB (bound + 13 + L₁ + L₂ + L₃)
  specialize h₁ k (by omega)
  specialize h₂ k (by omega)
  specialize h₃ k (by omega)
  let w := max k 13
  let u := fun n : ℕ => 13 * 10 ^ (k + 1) + n
  let v := fun n : ℕ => 100 * n + 13
  let I := Finset.Ico (10 ^ k) (10 ^ (k + 1))
  let A := I.filter fun n => w < n.minFac ∧ w < (u n).minFac ∧ w < (v n).minFac
  let D := (k + 1) * (k + 2) * (k + 3) * (∏ q ∈ w.primesLE, (q - 1)) ^ 3
  let R := fun y : ℕ => y ^ 2 < y.minFac ^ 5
  let B := I.filter fun n => R n ∧ R (u n) ∧ R (v n)
  let W := A.card * (primorial w) ^ 3
  have hn : ∀ n ∈ B, 1 < n ∧ n < 10 ^ (k + 1) := by
    intro n hn
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    exact ⟨lt_of_lt_of_le (one_lt_pow₀ (by decide) (by omega : k ≠ 0)) hl, hu⟩
  have hc₁ : 14 * D * (B.filter fun n => ¬ n.Prime).card ≤ W := by
    have h := countLoss B (10 ^ (k + 1)) id id
      (fun n => n ∈ I ∧ R (u n) ∧ R (v n)) (by
        intro n hmem
        obtain ⟨hi, hr, hrest⟩ := Finset.mem_filter.mp hmem
        exact ⟨(hn n hmem).1, (hn n hmem).2, hr, rfl, hi, hrest⟩)
    simp only [id_eq, true_and] at h
    exact (Nat.mul_le_mul_left _ h).trans h₁
  have hc₂ : 14 * D * (B.filter fun n => ¬ (u n).Prime).card ≤ W := by
    have h := countLoss B (14 * 10 ^ (k + 1)) u (fun y => y - 13 * 10 ^ (k + 1))
      (fun n => n ∈ I ∧ R n ∧ R (v n)) (by
        intro n hmem
        obtain ⟨hi, hr, hu, hv⟩ := Finset.mem_filter.mp hmem
        obtain ⟨hl, hh⟩ := hn n hmem
        dsimp only [u]
        exact ⟨by omega, by omega, hu, by omega, hi, hr, hv⟩)
    exact (Nat.mul_le_mul_left _ h).trans h₂
  have hc₃ : 14 * D * (B.filter fun n => ¬ (v n).Prime).card ≤ W := by
    have h := countLoss B (100 * 10 ^ (k + 1) + 13) v (fun y => y / 100)
      (fun n => n ∈ I ∧ R n ∧ R (u n)) (by
        intro n hmem
        obtain ⟨hi, hr, hu, hv⟩ := Finset.mem_filter.mp hmem
        obtain ⟨hl, hh⟩ := hn n hmem
        dsimp only [v]
        exact ⟨by omega, by omega, hv, by omega, hi, hr, hu⟩)
    exact (Nat.mul_le_mul_left _ h).trans h₃
  have hmain := leavePrimes B u v W D hlow hc₁ hc₂ hc₃
  let T := B.filter fun n => n.Prime ∧ (u n).Prime ∧ (v n).Prime
  have hw : w = k := max_eq_left (by omega)
  have hA : 2 ^ k ≤ A.card := by
    unfold A
    rw [hw]
    exact roughCount k (by omega)
  have hT : 2 ^ k ≤ 126 * ((k + 1) * (k + 2) * (k + 3)) * T.card := by
    apply normalizeCount hA
    unfold W D at hmain
    rw [hw] at hmain
    exact hmain
  have hpos : 0 < T.card := by
    by_contra! ht
    rw [Nat.eq_zero_of_le_zero ht, mul_zero] at hT
    exact (not_le_of_gt (by positivity : 0 < 2 ^ k)) hT
  obtain ⟨n, hnt⟩ := Finset.card_pos.mp hpos
  obtain ⟨hnb, hp, hu, hv⟩ := Finset.mem_filter.mp hnt
  obtain ⟨hl, hh⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hnb).1
  have hl' : bound < n := lt_of_lt_of_le
    (lt_trans (by omega : bound < k) (Nat.lt_pow_self (by decide : 1 < 10))) hl
  have hpre : (OMA.S_oeis_a158521.prefix13 n).Prime := by
    unfold OMA.S_oeis_a158521.prefix13
    rw [blockDigits hl hh]
    exact hu
  exact ⟨n, ⟨hp, hpre, hv⟩, hl'⟩

end OMA.R_oeis_a158521_R1
