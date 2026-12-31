import OMAReductions.R_oeis_a166040_R1

-- Reduction oeis-a166040.R1.H1.R1 of step oeis-a166040.R1.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a166040_R1_H1_R1

open OMA.S_oeis_a166040 Finset

/- Count the empty prefix, but stop before the midpoint. The two hypotheses
   concern only counts k with 27 ∤ k. In the second family the extra
   divisibility of the modulus lets us lift to every larger 3-adic valuation. -/

def H1 : Prop := ∀ k : ℕ, 0 < k → ¬ 3 ∣ k → ∃ n : ℕ, Odd n ∧
  (∑ t ∈ range n, jacobiSym ((t+1:ℕ):ℤ) (2*n+1)) ≠ 0 ∧
  ((range n).filter fun i => (∑ t ∈ range i, jacobiSym ((t+1:ℕ):ℤ) (2*n+1)) = 0).card = k

def H2 : Prop := ∀ k : ℕ, 0 < k → 3 ∣ k → ¬ 27 ∣ k →
  ∃ n : ℕ, Odd n ∧ 3 ∣ 2*n+1 ∧
  (∑ t ∈ range n, jacobiSym ((t+1:ℕ):ℤ) (2*n+1)) ≠ 0 ∧
  ((range n).filter fun i => (∑ t ∈ range i, jacobiSym ((t+1:ℕ):ℤ) (2*n+1)) = 0).card = k

-- Source: reductions/oeis-a166040.R1.H3.R1.lean (prefix reindexing and block sums)
-- Credit: @KishanBagaria
theorem sum_one_to {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ i ∈ Icc 1 n, f i) = ∑ i ∈ range n, f (i+1) := by
  have h : Icc 1 n = Ico 1 (n+1) := by ext k; simp
  rw [h,sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

theorem block_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n b : ℕ) :
    (∑ i ∈ range (n*b), f i) = ∑ j ∈ range n, ∑ i ∈ range b, f (j*b+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem count_bridge (n : ℕ) :
    a n + 1 =
    ∑ i ∈ range (2*n+1), (if (∑ t ∈ range i, jacobiSym ((t+1:ℕ):ℤ) (2*n+1))=0 then 1 else 0) := by
  unfold a
  rw [card_filter,sum_one_to,sum_range_succ']
  simp only [sum_one_to,range_zero,sum_empty,if_true]

/-- At an odd index, the prefixes read the same in reverse order. -/
lemma mirror {n : ℕ} (hn : Odd n) :
    let S := fun i => ∑ t ∈ range i, jacobiSym ((t+1:ℕ):ℤ) (2*n+1)
    ∀ u ≤ n, S (2*n-u) = S u := by
  intro S
  have neg (u : ℕ) (hu : u < n) :
      jacobiSym ((2*n-u:ℕ):ℤ) (2*n+1) = -jacobiSym ((u+1:ℕ):ℤ) (2*n+1) := by
    have h4 : (2*n+1)%4 = 3 := by obtain ⟨a, ha⟩ := hn; omega
    rw [show ((2*n-u:ℕ):ℤ) = -((u+1:ℕ):ℤ) + ((2*n+1:ℕ):ℤ) by omega]
    have h : jacobiSym (-((u+1:ℕ):ℤ) + ((2*n+1:ℕ):ℤ)) (2*n+1) =
        jacobiSym (-((u+1:ℕ):ℤ)) (2*n+1) :=
      jacobiSym.mod_left' (Int.add_emod_right _ _)
    rw [h, jacobiSym.neg _ (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three h4)), ZMod.χ₄_nat_three_mod_four h4,
      neg_one_mul]
  have succ (i : ℕ) : S (i+1) = S i + jacobiSym ((i+1:ℕ):ℤ) (2*n+1) :=
    sum_range_succ _ _
  have aux (u : ℕ) (hu : u ≤ n) : S (2*n-u) = S (2*n) + S u := by
    induction u with
    | zero => simp [S]
    | succ u ih =>
      have h := succ (2*n-(u+1))
      rw [show 2*n-(u+1)+1 = 2*n-u by omega, neg u (by omega)] at h
      rw [succ u]
      have := ih (by omega)
      omega
  have h := aux n le_rfl
  rw [show 2*n-n = n by omega] at h
  intro u hu
  rw [aux u hu, show S (2*n) = 0 by omega, zero_add]

lemma half_count {n : ℕ} (hn : Odd n)
    (mid : (∑ t ∈ range n, jacobiSym ((t+1:ℕ):ℤ) (2*n+1)) ≠ 0) :
    a n + 1 = 2 * ((range n).filter fun i =>
      (∑ t ∈ range i, jacobiSym ((t+1:ℕ):ℤ) (2*n+1)) = 0).card := by
  let F := fun i => if (∑ t ∈ range i, jacobiSym ((t+1:ℕ):ℤ) (2*n+1)) = 0 then 1 else 0
  rw [count_bridge, card_filter]
  change (∑ i ∈ range (2*n+1), F i) = 2 * ∑ i ∈ range n, F i
  have r : (∑ i ∈ range n, F (n+1+i)) = ∑ i ∈ range n, F i := by
    conv_rhs => rw [← sum_range_reflect F n]
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [show n+1+i = 2*n-(n-1-i) by omega]
    dsimp only [F]
    have hmir := mirror hn (n-1-i) (by omega)
    dsimp only at hmir
    rw [hmir]
  rw [show 2*n+1 = (n+1)+n by omega, sum_range_add, r, sum_range_succ,
    show F n = 0 from if_neg mid]
  omega

-- Source: reductions/oeis-a166040.R1.H3.R1.lean (prefix_block, count_blocks)
-- Credit: @KishanBagaria
theorem prefix_block {m P : ℕ} (hz : (∑ t ∈ range P, jacobiSym ((t+1:ℕ):ℤ) m)=0)
    (per : ∀ x : ℕ, jacobiSym ((x%P:ℕ):ℤ) m=jacobiSym (x:ℤ) m) (q r : ℕ) :
    (∑ t ∈ range (q*P+r), jacobiSym ((t+1:ℕ):ℤ) m) = (∑ t ∈ range r, jacobiSym ((t+1:ℕ):ℤ) m) := by
  have one (s : ℕ) : (∑ t ∈ range (P+s), jacobiSym ((t+1:ℕ):ℤ) m)=(∑ t ∈ range s, jacobiSym ((t+1:ℕ):ℤ) m) := by
    rw [sum_range_add,show (∑ i ∈ range P, jacobiSym ((i+1:ℕ):ℤ) m)=0 from hz,zero_add]
    apply sum_congr rfl
    intro i _
    rw [← per (P+i+1),← per (i+1)]
    rw [show P+i+1=P+(i+1) by omega,Nat.add_mod_left]
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul,show q*P+P+r=P+(q*P+r) by omega,one,ih]

theorem count_blocks {n p P : ℕ} (hpP : p*P=2*n+1) (hz : (∑ t ∈ range P, jacobiSym ((t+1:ℕ):ℤ) (2*n+1))=0)
    (per : ∀ x : ℕ, jacobiSym ((x%P:ℕ):ℤ) (2*n+1)=jacobiSym (x:ℤ) (2*n+1)) :
    a n+1=p*(∑ i ∈ range P, if (∑ t ∈ range i, jacobiSym ((t+1:ℕ):ℤ) (2*n+1))=0 then 1 else 0) := by
  let F (i : ℕ) : ℕ := if (∑ t ∈ range i, jacobiSym ((t+1:ℕ):ℤ) (2*n+1))=0 then 1 else 0
  calc
    a n+1 = ∑ i ∈ range (p*P), F i := by rw [hpP]; exact count_bridge n
    _ = ∑ q ∈ range p, ∑ i ∈ range P, F i := by
      rw [block_sum];simp only [F,prefix_block hz per]
    _ = _ := by simp [F]

lemma unchanged {d p : ℕ} (hd : 0 < d) (hp : 0 < p) (h : p ∣ d) (x : ℤ) :
    jacobiSym x (d * p^2) = jacobiSym x d := by
  rw [jacobiSym.mul_right' x hd.ne' (pow_ne_zero 2 hp.ne'), jacobiSym.pow_right]
  by_cases hc : x.gcd p = 1
  · rw [jacobiSym.sq_one hc, mul_one]
  · have zero : jacobiSym x p = 0 := jacobiSym.eq_zero_iff.mpr ⟨hp.ne', hc⟩
    obtain ⟨e, he⟩ := h
    have he0 : e ≠ 0 := by intro hz; simp [hz] at he; omega
    rw [he, jacobiSym.mul_right' x hp.ne' he0, zero, zero_mul, zero_mul]

/-- Squaring any factor of the old modulus gives a scaling law for the count. -/
lemma scale {n m p : ℕ} (hn : Odd n) (hp : 0 < p) (hd : p ∣ 2*n+1)
    (hm : 2*m+1 = (2*n+1)*p^2) : a m + 1 = p^2 * (a n + 1) := by
  have eq (x : ℤ) : jacobiSym x (2*m+1) = jacobiSym x (2*n+1) := by
    rw [hm, unchanged (by omega) hp hd]
  have per (x : ℕ) :
      jacobiSym ((x%(2*n+1):ℕ):ℤ) (2*m+1) = jacobiSym (x:ℤ) (2*m+1) := by
    rw [eq, eq, Int.natCast_mod, ← jacobiSym.mod_left]
  have z : (∑ t ∈ range (2*n), jacobiSym ((t+1:ℕ):ℤ) (2*n+1)) = 0 := by
    simpa only [Nat.sub_zero, range_zero, sum_empty] using mirror hn 0 (Nat.zero_le _)
  have last : jacobiSym ((2*n+1:ℕ):ℤ) (2*n+1) = 0 := by
    apply jacobiSym.eq_zero_iff.mpr
    refine ⟨by omega, ?_⟩
    have h : 0 < n := hn.pos
    simp
    omega
  have hz : (∑ t ∈ range (2*n+1), jacobiSym ((t+1:ℕ):ℤ) (2*m+1)) = 0 := by
    simp only [eq, sum_range_succ, z, last, add_zero]
  rw [count_blocks (p := p^2) (by rw [Nat.mul_comm, hm]) hz per, count_bridge n]
  simp only [eq]

/-- Unconditional family. The witnesses have moduli 3, 27, 243, ... . -/
lemma explicit_family (r : ℕ) :
    ∃ n : ℕ, 2*n+1 = 3*9^r ∧ Odd n ∧ a n + 1 = 2*9^r := by
  induction r with
  | zero =>
    have h := half_count (n := 1) (by decide) (by simp [jacobiSym.one_left])
    simp only [card_filter, range_one, sum_singleton, range_zero, sum_empty, if_true] at h
    exact ⟨1, by decide, by decide, by simpa using h⟩
  | succ r ih =>
    obtain ⟨n, hmod, hn, hval⟩ := ih
    have h3 : 3 ∣ 2*n+1 := ⟨_, hmod⟩
    have hs := scale (m := 9*n+4) hn (by decide : 0 < 3) h3 (by norm_num; omega)
    rw [pow_succ]
    norm_num at hs
    have := Nat.odd_iff.mp hn
    exact ⟨9*n+4, by omega, Nat.odd_iff.mpr (by omega), by omega⟩

lemma lift_all (h : H2) (k : ℕ) (hk : 0 < k) (hd : 3 ∣ k) :
    ∃ n : ℕ, Odd n ∧ 3 ∣ 2*n+1 ∧ a n + 1 = 2*k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h27 : 27 ∣ k
    · obtain ⟨r, hr⟩ := h27
      obtain ⟨n, hn, h3, ha⟩ := ih (3*r) (by omega) (by omega) (dvd_mul_right _ _)
      have hs := scale (m := 9*n+4) hn (by decide : 0 < 3) h3 (by norm_num; omega)
      refine ⟨9*n+4, Nat.odd_iff.mpr ?_, ?_, ?_⟩
      · have := Nat.odd_iff.mp hn
        omega
      · omega
      · norm_num at hs
        omega
    · obtain ⟨n, hn, h3, hmid, hh⟩ := h k hk hd h27
      exact ⟨n, hn, h3, by rw [half_count hn hmid, hh]⟩

theorem main : H1 → H2 → OMA.R_oeis_a166040_R1.H1 := by
  intro h1 h2 m hm
  obtain ⟨r, hr⟩ := hm
  by_cases h3 : 3 ∣ r+1
  · obtain ⟨n, _, _, hn⟩ := lift_all h2 (r+1) (by omega) h3
    exact ⟨n, by omega⟩
  · obtain ⟨n, hn, hmid, hh⟩ := h1 (r+1) (by omega) h3
    have h := half_count hn hmid
    rw [hh] at h
    exact ⟨n, by omega⟩

end OMA.R_oeis_a166040_R1_H1_R1
