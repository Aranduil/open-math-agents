import OMAReductions.R_oeis_a137998_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a137998.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a137998.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a137998_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
OEIS A137998, https://oeis.org/A137998. For powers of 16 call a digit
good if it is 1, 2, 4 or 8. The mask for those four bits is 278.
Positions are numbered from zero.

The unconditional theorem exact_count gives the full distribution of
the first good digit up to the period length. In a block of 5^(k+1)
consecutive exponents starting at a, exactly 4 * 3^k miss in all the
first k+2 positions, provided 4*a >= k+2. The proof identifies the
suffixes bijectively, then counts words by a recursion on the low digit.
This implies a power saving in the number of possible exceptions.

We use a stronger certificate than the particular branch requires.
There is no residue filter in H1 or H2. The certificates need only
exhibit enough distinct late hits. No proof of completeness of any
enumeration is needed. H1 has been checked computationally outside
Lean. H2 is the unbounded part.
-/

open Finset
open scoped Classical

theorem blockSum (n : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ range (n*10), f x =
      ∑ d ∈ range 10, ∑ x ∈ range n, f (10*x+d) := by
  rw [sum_comm]
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ _ n, Nat.mul_comm n]

theorem strip (m k x d : ℕ) (hd : d < 10) :
    (∀ i ∈ range (Nat.succ k), m.testBit ((10*x+d)/10^i % 10) = false) ↔
    m.testBit d = false ∧ ∀ i ∈ range k, m.testBit (x/10^i % 10) = false := by
  have hdiv : (10*x+d)/10 = x := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 10), Nat.div_eq_of_lt hd,
      Nat.zero_add]
  simp only [mem_range]
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · simpa [Nat.add_comm (10*x), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd] using
        h 0 (Nat.zero_lt_succ _)
    · simpa only [pow_succ', ← Nat.div_div_eq_div_mul, hdiv] using h (i+1) (by omega)
  · rintro ⟨h0,h⟩ (_|i) hi
    · simpa [Nat.add_comm (10*x), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd] using h0
    · simpa only [pow_succ', ← Nat.div_div_eq_div_mul, hdiv] using h i (by omega)

theorem peel (a b k x d : ℕ) :
    2^(k+1) ∣ a*(10*x+d)+b ↔
    (a*d+b)%2 = 0 ∧ 2^k ∣ 5*a*x+(a*d+b)/2 := by
  rw [show a*(10*x+d)+b = (a*d+b)+2*(5*a*x) by ring, pow_succ']
  generalize a*d+b = z
  constructor
  · rintro ⟨w,hw⟩
    rw [mul_assoc 2 (2^k) w] at hw
    exact ⟨by omega, w, by omega⟩
  · rintro ⟨hz,w,hw⟩
    exact ⟨w, by rw [mul_assoc 2 (2^k) w]; omega⟩

-- Work with either no forbidden digits or the mask 2^1 + 2^2 + 2^4 + 2^8.
theorem recurrence (m k a b : ℕ) :
    (∑ x ∈ range (10^(k+1)), if 2^(k+1) ∣ a*x+b ∧
      (∀ i ∈ range (Nat.succ k), m.testBit (x/10^i % 10) = false) then 1 else 0) =
    ∑ d ∈ range 10, if (a*d+b)%2 = 0 ∧ m.testBit d = false then
      (∑ x ∈ range (10^k), if 2^k ∣ 5*a*x+(a*d+b)/2 ∧
        (∀ i ∈ range k, m.testBit (x/10^i % 10) = false) then 1 else 0)
    else 0 := by
  rw [pow_succ 10, blockSum]
  refine sum_congr rfl fun d hd => ?_
  simp only [peel, strip m k _ d (mem_range.mp hd)]
  split_ifs with h
  · simp [h.1,h.2]
  · apply sum_eq_zero
    intro x _
    split
    · tauto
    · rfl

theorem choices (a b m : ℕ) (ha : a%2=1) (hm : m=0 ∨ m=278) :
    (∑ d ∈ range 10, if (a*d+b)%2=0 ∧ m.testBit d=false then 1 else 0) =
      if m=0 then 5 else if b%2=0 then 2 else 4 := by
  have hz (d : ℕ) : (a*d+b)%2 = ((a%2)*d+b%2)%2 := by
    simp [Nat.add_mod, Nat.mul_mod]
  simp only [hz, ha]
  generalize he : b%2 = e
  have he' : e < 2 := by omega
  interval_cases e <;> rcases hm with rfl|rfl <;> decide

theorem children (a b m : ℕ) (ha : a%2=1) (hm : m=0 ∨ m=278) :
    (∑ d ∈ range 10, if (a*d+b)%2=0 ∧ m.testBit d=false then
      (if m=0 then 5 else if (a*d+b)/2%2=0 then 2 else 4) else 0) =
    (if m=0 then 5 else if b%2=0 then 2 else 4) * (if m=0 then 5 else 3) := by
  have hz (d : ℕ) : (a*d+b)%4 = ((a%4)*d+b%4)%4 := by
    simp [Nat.add_mod, Nat.mul_mod]
  have ht (d : ℕ) : (a*d+b)/2%2 = ((a%4)*d+b%4)%4/2 := by
    rw [← Nat.mod_mul_left_div_self, show 2*2=4 by rfl, hz]
  have hp (d : ℕ) : (a*d+b)%2 = ((a%4)*d+b%4)%4%2 := by
    rw [← hz, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
  have hq : b%2 = b%4%2 := (Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)).symm
  simp only [ht,hp,hq]
  generalize hx : a%4 = x
  generalize hy : b%4 = y
  have hu : x=1 ∨ x=3 := by omega
  have hv : y<4 := by omega
  rcases hu with rfl|rfl <;> interval_cases y <;> rcases hm with rfl|rfl <;> decide

theorem countWords (m k a b : ℕ) (ha : a%2=1) (hm : m=0 ∨ m=278) :
    (∑ x ∈ range (10^(k+1)), if 2^(k+1) ∣ a*x+b ∧
      (∀ i ∈ range (Nat.succ k), m.testBit (x/10^i % 10) = false) then 1 else 0) =
    (if m=0 then 5 else if b%2=0 then 2 else 4) * (if m=0 then 5 else 3)^k := by
  induction k generalizing a b with
  | zero =>
    rw [recurrence, pow_zero (if m=0 then 5 else 3 : ℕ), mul_one, ← choices a b m ha hm]
    simp
  | succ k ih =>
    rw [recurrence, pow_succ' (if m=0 then 5 else 3 : ℕ), ← mul_assoc, ← children a b m ha hm, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    split
    · exact ih (5*a) ((a*d+b)/2) (by omega)
    · simp

-- Only one exponent in a full block can have a given suffix.
theorem dist (k n d : ℕ) (h : 16^n ≡ 16^(n+d) [MOD 5^(k+1)]) :
    5^k ∣ d := by
  by_cases hd : d=0
  · simp [hd]
  have hc : Nat.Coprime (5^(k+1)) (16^n) :=
    ((show Nat.Coprime 5 16 by decide).pow_left _).pow_right _
  have ht : 1 ≡ 16^d [MOD 5^(k+1)] :=
    Nat.ModEq.cancel_left_of_coprime hc (by simpa [pow_add] using h)
  have hl : 1^d < 16^d := Nat.pow_lt_pow_left (by decide) hd
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hv := padicValNat.pow_sub_pow (p:=5) (x:=16) (y:=1) (by decide)
    (by decide) (by decide) (by decide) hd
  have ht' : 5^(k+1) ∣ 16^d-1^d :=
    (Nat.modEq_iff_dvd' hl.le).mp (by simpa using ht)
  have hj := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hl)).mp ht'
  have he : padicValNat 5 (16-1) = 1 := by
    have h1 := (padicValNat_dvd_iff_le (p:=5) (n:=1) (a:=16-1) (by decide)).mp (by decide)
    have h2 : ¬ 2 ≤ padicValNat 5 (16-1) := by
      rw [← padicValNat_dvd_iff_le (by decide : 16-1 ≠ 0)]
      decide
    omega
  rw [hv,he] at hj
  exact (padicValNat_dvd_iff_le hd).mpr (by omega)

theorem units (n : ℕ) (hn : 0<n) : 16^n%10=6 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ 16 (n+1), Nat.mul_mod, ih (by omega)]

theorem tailInfo (k n : ℕ) (hn : k+2 ≤ 4*n) :
    let x := 16^n % 10^(k+2) / 10
    x < 10^(k+1) ∧ 2^(k+1) ∣ 5*x+3 ∧ 16^n % 10^(k+2) = 10*x+6 := by
  let z := 16^n % 10^(k+2)
  have h1 : z%10=6 := by
    unfold z
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega : k+2≠0))]
    exact units n (by omega)
  have h2 : z=10*(z/10)+6 := by omega
  have h3 : 2^(k+2) ∣ z := by
    apply ((Nat.mod_modEq (16^n) (10^(k+2))).dvd_iff (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _)).mpr
    rw [show (16:ℕ) = 2^4 by rfl, ← pow_mul]
    exact Nat.pow_dvd_pow _ hn
  refine ⟨Nat.div_lt_of_lt_mul ?_,?_,h2⟩
  · rw [← pow_succ']
    exact Nat.mod_lt _ (by positivity)
  · rw [pow_succ', show z=2*(5*(z/10)+3) by omega, Nat.mul_dvd_mul_iff_left (by decide)] at h3
    exact h3

theorem lowDigits (m z K : ℕ) (h : z%10=6) (hm : m=0 ∨ m=278) :
    (∀ i ∈ range (K+1), m.testBit (z/10^i%10)=false) ↔
    (∀ i ∈ range K, m.testBit ((z%10^(K+1)/10)/10^i%10)=false) := by
  have h0 : m.testBit 6 = false := by rcases hm with rfl|rfl <;> decide
  have he (i : ℕ) (hi : i<K) :
      (z%10^(K+1)/10)/10^i%10=z/10^(i+1)%10 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ', ← Nat.mod_mul_left_div_self,
      ← pow_succ', Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 10 (by omega)),
      pow_succ' 10 (i+1), Nat.mod_mul_left_div_self]
  simp only [mem_range]
  constructor
  · intro hg i hi
    rw [he i hi]
    exact hg _ (by omega)
  · rintro hg (_|i) hi
    · simpa [h] using h0
    · rw [← he i (by omega)]
      exact hg _ (by omega)

theorem unique (k a n r : ℕ) (ha : k+2 ≤ 4*a)
    (hn : n ∈ Ico a (a+5^(k+1))) (hr : r ∈ Ico a (a+5^(k+1)))
    (he : 16^n % 10^(k+2)/10 = 16^r % 10^(k+2)/10) : n=r := by
  rw [mem_Ico] at hn hr
  have hx := (tailInfo k n (by omega)).2.2
  have hy := (tailInfo k r (by omega)).2.2
  have hp : 16^n ≡ 16^r [MOD 5^(k+2)] :=
    Nat.ModEq.of_dvd (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) (k+2))
      (show 16^n%10^(k+2)=16^r%10^(k+2) by omega)
  rcases lt_trichotomy n r with h|h|h
  · have hd := dist (k+1) n (r-n) (by rwa [Nat.add_sub_of_le h.le])
    exact False.elim (by have := Nat.le_of_dvd (by omega : 0 < r-n) hd; omega)
  · exact h
  · have hd := dist (k+1) r (n-r) (by rw [Nat.add_sub_of_le h.le]; exact hp.symm)
    exact False.elim (by have := Nat.le_of_dvd (by omega : 0 < n-r) hd; omega)

theorem exact_count (k a : ℕ) (ha : k+2 ≤ 4*a) :
    ((Ico a (a+5^(k+1))).filter fun n =>
      ∀ i ∈ range (Nat.succ (Nat.succ k)), (278:ℕ).testBit (16^n/10^i%10)=false).card = 4 * 3^k := by
  let f := fun n : ℕ => 16^n%10^(k+2)/10
  let s := Ico a (a+5^(k+1))
  let w := fun m : ℕ => (range (10^(k+1))).filter fun x =>
    2^(k+1) ∣ 5*x+3 ∧ ∀ i ∈ range (Nat.succ k), m.testBit (x/10^i%10)=false
  have hw (m : ℕ) (hm : m=0 ∨ m=278) :
      (w m).card=(if m=0 then 5 else 4)*(if m=0 then 5 else 3)^k := by
    unfold w
    rw [card_filter, countWords m k 5 3 (by decide) hm]
    simp
  have hf : Set.MapsTo f ↑s ↑(w 0) := by
    intro n hn
    obtain ⟨hn',_⟩ := mem_Ico.mp (show n∈s from hn)
    have h := tailInfo k n (by omega)
    exact mem_filter.mpr ⟨mem_range.mpr h.1,h.2.1,by simp⟩
  have hfi : Set.InjOn f ↑s := fun n hn r hr he => unique k a n r ha hn hr he
  have hfs : Set.SurjOn f ↑s ↑(w 0) := by
    apply surjOn_of_injOn_of_card_le _ hf hfi
    rw [hw 0 (.inl rfl)]
    simp [s, pow_succ']
  have hcw : (w 278).card=4*3^k := by simpa using hw 278 (.inr rfl)
  rw [← hcw]
  apply card_bij (fun n _ => f n)
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    have h3 := tailInfo k n (by have := (mem_Ico.mp h1).1; omega)
    exact mem_filter.mpr ⟨mem_range.mpr h3.1,h3.2.1,
      (lowDigits 278 (16^n) (k+1) (units n (by have := (mem_Ico.mp h1).1; omega))
        (.inr rfl)).mp h2⟩
  · exact fun n hn r hr he => hfi (mem_filter.mp hn).1 (mem_filter.mp hr).1 he
  · intro x hx
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hx
    obtain ⟨n,hn,rfl⟩ := hfs (show x ∈ w 0 from mem_filter.mpr ⟨h1,h2,by simp⟩)
    have h4 := (mem_Ico.mp (show n∈s from hn)).1
    exact ⟨n,mem_filter.mpr ⟨hn,
      (lowDigits 278 (16^n) (k+1) (units n (by omega)) (.inr rfl)).mpr h3⟩,rfl⟩

-- Certificates for a full block need only a lower bound. The theorem
-- above supplies the matching upper bound, independent of the certificate.
theorem cover (k a : ℕ) (ha : k+2 ≤ 4*a)
    (s : Finset ℕ) (hs : 4*3^k ≤ s.card)
    (h : ∀ n ∈ s, n ∈ Ico a (a+5^(k+1)) ∧
       (∀ i ∈ range (k+2), (278:ℕ).testBit (16^n/10^i%10)=false) ∧
       ∃ i : ℕ, (278:ℕ).testBit (16^n/10^i%10)=true)
    (n : ℕ) (hn : n ∈ Ico a (a+5^(k+1))) :
    ∃ i : ℕ, (16^n/10^i)%10 = 1 ∨ (16^n/10^i)%10 = 2 ∨
      (16^n/10^i)%10 = 4 ∨ (16^n/10^i)%10 = 8 := by
  have hex : ∃ i : ℕ, (278:ℕ).testBit (16^n/10^i%10)=true := by
    by_contra! he
    let t := (Ico a (a+5^(k+1))).filter fun r =>
      ∀ i ∈ range (Nat.succ (Nat.succ k)), (278:ℕ).testBit (16^r/10^i%10)=false
    have hst : s ⊆ t := fun r hr => mem_filter.mpr ⟨(h r hr).1,(h r hr).2.1⟩
    have ht : t.card = 4*3^k := exact_count k a ha
    have heq := eq_of_subset_of_card_le hst (ht.le.trans hs)
    have hn' : n ∈ t := mem_filter.mpr ⟨hn,fun i _ => by simpa using he i⟩
    obtain ⟨i,hi⟩ := (h n (heq.symm ▸ hn')).2.2
    simpa [hi] using he i
  obtain ⟨i,hi⟩ := hex
  refine ⟨i,?_⟩
  generalize hd : 16^n/10^i%10 = d at *
  have hlt : d < 10 := by omega
  interval_cases d <;> first | decide | contradiction

-- The entire first block, with a uniform upper bound on the hit index.
def H1 : Prop :=
  ∃ s : Finset ℕ, 41841412812 ≤ s.card ∧ ∀ n ∈ s,
    n ∈ Ico 8 (8+5^22) ∧
    (∀ i ∈ range 23, (278:ℕ).testBit (16^n/10^i%10)=false) ∧
    ∃ i ∈ Ico 23 70, (278:ℕ).testBit (16^n/10^i%10)=true

-- Four adjacent blocks at each scale. There is no prescribed upper
-- bound here on the position at which a good digit appears.
def H2 : Prop :=
  ∀ k : ℕ, 21 ≤ k → ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
    let a := 8 + j*5^(k+1)
    ∃ s : Finset ℕ, 4*3^k ≤ s.card ∧ ∀ n ∈ s,
      n ∈ Ico a (a+5^(k+1)) ∧
      (∀ i ∈ range (k+2), (278:ℕ).testBit (16^n/10^i%10)=false) ∧
      ∃ i : ℕ, k+2 ≤ i ∧ (278:ℕ).testBit (16^n/10^i%10)=true

theorem shells (n : ℕ) (hn : 8+5^22 ≤ n) :
    ∃ k j : ℕ, 21 ≤ k ∧ 1 ≤ j ∧ j ≤ 4 ∧ k+2 ≤ 4*(8+j*5^(k+1)) ∧
       n ∈ Ico (8+j*5^(k+1)) (8+j*5^(k+1)+5^(k+1)) := by
  let d := n-8
  let l := Nat.log 5 d
  have hd : 5^22 ≤ d := by unfold d; omega
  have hl : 22 ≤ l := Nat.le_log_of_pow_le (by decide) hd
  have h1 : 5^l ≤ d := Nat.pow_log_le_self 5 (by omega)
  have h2 : d < 5^l * 5 := by rw [← pow_succ]; exact Nat.lt_pow_succ_log_self (by decide) d
  let j := d/5^l
  have hp : 0 < 5^l := by positivity
  have hj : 1 ≤ j := (Nat.le_div_iff_mul_le hp).mpr (by simpa)
  have hj' : j < 5 := Nat.div_lt_of_lt_mul h2
  have he : l-1+1=l := by omega
  refine ⟨l-1,j,by omega,hj,by omega,?_⟩
  rw [he,mem_Ico]
  have hu : j*5^l ≤ d := Nat.div_mul_le_self _ _
  have hv : d < (j+1)*5^l := (Nat.div_lt_iff_lt_mul hp).mp (by exact Nat.lt_succ_self _)
  rw [Nat.succ_mul] at hv
  have hx : l < 5^l := Nat.lt_pow_self (by decide)
  have hy : 5^l ≤ j*5^l := Nat.le_mul_of_pos_left _ hj
  unfold d at hu hv
  omega

theorem main : H1 → H2 → OMA.R_oeis_a137998_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro small large n hn _ _
  by_cases lo : n < 8 + 5^22
  · obtain ⟨s,hs,h⟩ := small
    refine cover 21 8 (by decide) s hs ?_ n (mem_Ico.mpr ⟨by omega,lo⟩)
    intro r hr
    obtain ⟨hi,hb,i,_,hd⟩ := h r hr
    exact ⟨hi,hb,i,hd⟩
  · obtain ⟨k,j,hk,hj,hj',ha,hi⟩ := shells n (le_of_not_gt lo)
    obtain ⟨s,hs,h⟩ := large k hk j hj hj'
    refine cover k _ ha s hs ?_ n hi
    intro r hr
    obtain ⟨hi',hb,i,_,hd⟩ := h r hr
    exact ⟨hi',hb,i,hd⟩

end OMA.R_oeis_a137998_R1_H2_R1_H2_R1_H2_R1_H2_R1
