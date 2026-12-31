import OMAStatements.S_oeis_a229974_c2
import Mathlib

-- Reduction oeis-a229974-c2.R1 of A229974: Number of ways to write n = x + y + z (x, y, z > 0) with the six numbers 2*x-1, 2*x+1, 2*x*y-1, 2*x*y+1, 2*x*y*z-1, 2*x*y*z+1 all 
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a229974_c2_R1

-- A retains a candidate if none of the four values t has a prime
-- factor at most t^(4/9). A retained value need not be prime.
def H1 : Prop :=
  ∀ n : ℕ, 4096 < n →
    let rough := fun t : ℕ => t ^ 4 < t.minFac ^ 9
    let A := (({2, 3, 6} : Finset ℕ) ×ˢ Finset.Icc 1 n).filter fun a =>
      let u := 2 * a.1 * a.2
      let v := u * (n - (a.1 + a.2))
      a.1 + a.2 < n ∧ rough (u-1) ∧ rough (u+1) ∧ rough (v-1) ∧ rough (v+1)
    0 < A.card

-- Count divisors from 2 through the square root, separately by position.
-- The first moment is at most 11/10 of the population.
def H2 : Prop :=
  ∀ n : ℕ, 4096 < n →
    let rough := fun t : ℕ => t ^ 4 < t.minFac ^ 9
    let A := (({2, 3, 6} : Finset ℕ) ×ˢ Finset.Icc 1 n).filter fun a =>
      let u := 2 * a.1 * a.2
      let v := u * (n - (a.1 + a.2))
      a.1 + a.2 < n ∧ rough (u-1) ∧ rough (u+1) ∧ rough (v-1) ∧ rough (v+1)
    let D := fun t : ℕ => ((Finset.Icc 2 t.sqrt).filter fun d => d ∣ t).card
    let T := fun a : ℕ × ℕ =>
      let u := 2 * a.1 * a.2
      let v := u * (n - (a.1 + a.2))
      D (u-1) + D (u+1) + D (v-1) + D (v+1)
    10 * (∑ a ∈ A, T a) ≤ 11 * A.card

-- The sum of the squared deviations of T from 1 is at least card A / 3.
-- Expand the squares before working in the natural numbers.
def H3 : Prop :=
  ∀ n : ℕ, 4096 < n →
    let rough := fun t : ℕ => t ^ 4 < t.minFac ^ 9
    let A := (({2, 3, 6} : Finset ℕ) ×ˢ Finset.Icc 1 n).filter fun a =>
      let u := 2 * a.1 * a.2
      let v := u * (n - (a.1 + a.2))
      a.1 + a.2 < n ∧ rough (u-1) ∧ rough (u+1) ∧ rough (v-1) ∧ rough (v+1)
    let D := fun t : ℕ => ((Finset.Icc 2 t.sqrt).filter fun d => d ∣ t).card
    let T := fun a : ℕ × ℕ =>
      let u := 2 * a.1 * a.2
      let v := u * (n - (a.1 + a.2))
      D (u-1) + D (u+1) + D (v-1) + D (v+1)
    6 * (∑ a ∈ A, T a) ≤ 3 * (∑ a ∈ A, (T a)^2) + 2 * A.card

lemma no_three {t : ℕ} (ht : 2 ≤ t) (hr : t ^ 4 < t.minFac ^ 9) :
    t < t.minFac ^ 3 := by
  have hp := (Nat.minFac_prime (show t ≠ 1 by omega)).one_lt
  by_contra! h
  have h₁ : t.minFac ^ 9 ≤ (t.minFac ^ 3) ^ 4 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  exact (not_le_of_gt hr) (h₁.trans (Nat.pow_le_pow_left h 4))

lemma factor_prime {t d e : ℕ} (hr : t < t.minFac ^ 3)
    (hd : 2 ≤ d) (he : 2 ≤ e) (hde : d*e = t) : e.Prime := by
  by_contra hc
  have h₁ := Nat.minFac_le_of_dvd hd (show d ∣ t from ⟨e,hde.symm⟩)
  have h₂ := Nat.minFac_le_of_dvd (Nat.minFac_prime (show e ≠ 1 by omega)).two_le
    ((Nat.minFac_dvd e).trans (show e ∣ t from ⟨d, by rw [mul_comm,hde]⟩))
  have h₃ := Nat.minFac_sq_le_self (by omega : 0 < e) hc
  have hh := Nat.mul_le_mul h₁ ((Nat.pow_le_pow_left h₂ 2).trans h₃)
  rw [hde, ← pow_succ'] at hh
  exact (not_le_of_gt hr) hh

lemma only_small_divisor {t d : ℕ} (ht : 2 ≤ t) (hr : t < t.minFac ^ 3)
    (hd : 2 ≤ d) (hd2 : d ≤ t.sqrt) (hdt : d ∣ t) : d = t.minFac := by
  obtain ⟨e, he⟩ := hdt
  have hle : d ≤ e := by
    have h := Nat.le_sqrt.mp hd2
    rw [he] at h
    exact Nat.le_of_mul_le_mul_left h (by omega)
  have hd' := factor_prime hr (show 2 ≤ e by omega) hd (by rw [mul_comm, ← he])
  have he' := factor_prime hr hd (show 2 ≤ e by omega) he.symm
  have hp := Nat.minFac_prime (show t ≠ 1 by omega)
  have hdiv : t.minFac ∣ d*e := by rw [← he]; exact Nat.minFac_dvd t
  have hl := Nat.minFac_le_of_dvd hd (show d ∣ t from ⟨e,he⟩)
  rcases hp.dvd_mul.mp hdiv with h | h
  · rcases (Nat.dvd_prime hd').mp h with h'|h' <;> have := hp.one_lt <;> omega
  · rcases (Nat.dvd_prime he').mp h with h'|h' <;> have := hp.one_lt <;> omega


lemma div_count {t : ℕ} (ht : 2 ≤ t) (hr : t ^ 4 < t.minFac ^ 9) :
    ((Finset.Icc 2 t.sqrt).filter fun d => d ∣ t).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
  have h := no_three ht hr
  exact (only_small_divisor ht h ha.1.1 ha.1.2 ha.2).trans
    (only_small_divisor ht h hb.1.1 hb.1.2 hb.2).symm

lemma prime_of_clear {t : ℕ} (ht : 2 ≤ t)
    (h : ((Finset.Icc 2 t.sqrt).filter fun d => d ∣ t).card = 0) : t.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨ht, ?_⟩
  intro d hd hs hdt
  have hmem : d ∈ (Finset.Icc 2 t.sqrt).filter fun a => a ∣ t :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd,hs⟩,hdt⟩
  rw [Finset.card_eq_zero.mp h] at hmem
  exact Finset.notMem_empty _ hmem

-- A second moment gives a quantitative saving even when the mean
-- number of divisors is slightly above one.
lemma clear_many {ι : Type} (A : Finset ι) (T : ι → ℕ)
    (h4 : ∀ i ∈ A, T i ≤ 4)
    (hs : 10 * (∑ i ∈ A, T i) ≤ 11 * A.card)
    (hq : 6 * (∑ i ∈ A, T i) ≤ 3 * (∑ i ∈ A, (T i)^2) + 2 * A.card) :
    A.card ≤ 120 * (A.filter fun i => T i = 0).card := by
  have point : ∀ i ∈ A, (T i)^2 + 4 ≤ 5*T i + 4 * (if T i = 0 then 1 else 0) := by
    intro i hi
    have ht := h4 i hi
    generalize T i = k at ht ⊢
    interval_cases k <;> decide
  have bound := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at bound
  rw [Finset.card_filter]
  omega

set_option maxHeartbeats 1200000 in
lemma large_case (h₁ : H1) (h₂ : H2) (h₃ : H3) (n : ℕ) (hn : 4096 < n) :
    ∃ x y z : ℕ, x ∈ ({2, 3, 6} : Finset ℕ) ∧
      0 < y ∧ 0 < z ∧ x + y + z = n ∧ OMA.S_oeis_a229974_c2.TwinCenter (2 * x * y) ∧ OMA.S_oeis_a229974_c2.TwinCenter (2 * x * y * z) := by
  let rough := fun t : ℕ => t ^ 4 < t.minFac ^ 9
  let A := (({2, 3, 6} : Finset ℕ) ×ˢ Finset.Icc 1 n).filter fun a =>
    let u := 2 * a.1 * a.2
    let v := u * (n - (a.1 + a.2))
    a.1 + a.2 < n ∧ rough (u-1) ∧ rough (u+1) ∧ rough (v-1) ∧ rough (v+1)
  let D := fun t : ℕ => ((Finset.Icc 2 t.sqrt).filter fun d => d ∣ t).card
  let T := fun a : ℕ × ℕ =>
    let u := 2 * a.1 * a.2
    let v := u * (n - (a.1 + a.2))
    D (u-1) + D (u+1) + D (v-1) + D (v+1)
  have hA : 0 < A.card := h₁ n hn
  have slots : ∀ a ∈ A, T a ≤ 4 ∧ (T a = 0 →
      ∃ x y z : ℕ, x ∈ ({2, 3, 6} : Finset ℕ) ∧
      0 < y ∧ 0 < z ∧ x + y + z = n ∧ OMA.S_oeis_a229974_c2.TwinCenter (2 * x * y) ∧ OMA.S_oeis_a229974_c2.TwinCenter (2 * x * y * z)) := by
    rintro ⟨x,y⟩ ha
    obtain ⟨hmem,hs,ra,rb,rc,rd⟩ := Finset.mem_filter.mp ha
    obtain ⟨hx,hy'⟩ := Finset.mem_product.mp hmem
    have hy : 0 < y := (Finset.mem_Icc.mp hy').1
    have hx₂ : 2 ≤ x := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    change x+y < n at hs
    let z := n-(x+y)
    have hz : 0 < z := by unfold z; omega
    let u := 2*x*y
    let v := u*z
    have hu : 4 ≤ u := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hx₂) hy
      exact this
    have hv : 4 ≤ v := by
      exact Nat.mul_le_mul hu hz
    have a₁ : 2 ≤ u-1 := by omega
    have b₁ : 2 ≤ u+1 := by omega
    have c₁ : 2 ≤ v-1 := by omega
    have d₁ : 2 ≤ v+1 := by omega
    change D (u-1) + D (u+1) + D (v-1) + D (v+1) ≤ 4 ∧
      (D (u-1) + D (u+1) + D (v-1) + D (v+1) = 0 → _)
    constructor
    · have ha' : D (u-1) ≤ 1 := div_count a₁ ra
      have hb' : D (u+1) ≤ 1 := div_count b₁ rb
      have hc' : D (v-1) ≤ 1 := div_count c₁ rc
      have hd' : D (v+1) ≤ 1 := div_count d₁ rd
      omega
    · intro hzero
      refine ⟨x,y,z,hx,hy,hz,by unfold z; omega, ?_, ?_⟩
      · exact ⟨prime_of_clear a₁ (show D (u-1) = 0 by omega),
          prime_of_clear b₁ (show D (u+1) = 0 by omega)⟩
      · exact ⟨prime_of_clear c₁ (show D (v-1) = 0 by omega),
          prime_of_clear d₁ (show D (v+1) = 0 by omega)⟩
  have hc := clear_many A T (fun a ha => (slots a ha).1) (h₂ n hn) (h₃ n hn)
  have hpos : 0 < (A.filter fun a => T a = 0).card := by omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hpos
  obtain ⟨ha',ht⟩ := Finset.mem_filter.mp ha
  exact (slots a ha').2 ht

lemma checked_prime {t k : ℕ} (ht : 1 < t) (hk : t < (k+1)*(k+1))
    (hc : t.gcd k.factorial = 1) : t.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨ht, ?_⟩
  intro d hd hs hdt
  have hd' : d ≤ k := by
    by_contra! h
    exact hk.not_ge ((Nat.mul_le_mul h h).trans (Nat.le_sqrt.mp hs))
  have hdiv := Nat.dvd_gcd hdt (Nat.dvd_factorial (by omega) hd')
  rw [hc] at hdiv
  have := Nat.eq_one_of_dvd_one hdiv
  omega

-- The i-th 16-bit digit is x + 8*y. All inequalities and four primality
-- certificates are verified by the kernel, independently of how digits were chosen.
lemma check_pack (b len w : ℕ)
    (h : (List.range len).all (fun i =>
      let a := (w >>> (16*i)) % 65536
      let x := a % 8
      let y := a / 8
      let z := b + i - (x + y)
      let u := 2*x*y
      let v := u*z
      let ok := fun t : ℕ =>
        let k : ℕ := if t < 9 then 2 else if t < 81 then 8 else if t < 1089 then 32
          else if t < 16641 then 128 else if t < 263169 then 512
          else if t < 1050625 then 1024 else if t < 4198401 then 2048 else 4096
        decide (1 < t ∧ t < (k+1)*(k+1) ∧ t.gcd k.factorial = 1)
      decide ((x=2 ∨ x=3 ∨ x=6) ∧ 0 < y ∧ x+y < b+i) &&
        ok (u-1) && ok (u+1) && ok (v-1) && ok (v+1)) = true) :
    ∀ n : ℕ, b ≤ n → n < b + len → ∃ x y z : ℕ, x ∈ ({2, 3, 6} : Finset ℕ) ∧
      0 < y ∧ 0 < z ∧ x + y + z = n ∧ OMA.S_oeis_a229974_c2.TwinCenter (2 * x * y) ∧ OMA.S_oeis_a229974_c2.TwinCenter (2 * x * y * z) := by
  intro n lo hi
  let i := n - b
  have hi' : i < len := by omega
  have e : b+i = n := by omega
  have h' := (List.all_eq_true.mp h) i (List.mem_range.mpr hi')
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  let a := (w >>> (16*i)) % 65536
  let x := a % 8
  let y := a / 8
  let z := b+i-(x+y)
  obtain ⟨⟨⟨⟨⟨hx,hy,hs⟩,⟨ha,ha',ha''⟩⟩,⟨hb,hb',hb''⟩⟩,⟨hc,hc',hc''⟩⟩,⟨hd,hd',hd''⟩⟩ := h'
  change x + y < b + i at hs
  refine ⟨x,y,z,?_,hy,by unfold z; omega,by unfold z; omega,
    ⟨checked_prime ha ha' ha'', checked_prime hb hb' hb''⟩,
    checked_prime hc hc' hc'', checked_prime hd hd' hd''⟩
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hx


lemma join_ranges {a m b : ℕ}
    (h₁ : ∀ n : ℕ, a ≤ n → n < m → ∃ x y z : ℕ, x ∈ ({2, 3, 6} : Finset ℕ) ∧
      0 < y ∧ 0 < z ∧ x + y + z = n ∧ OMA.S_oeis_a229974_c2.TwinCenter (2 * x * y) ∧ OMA.S_oeis_a229974_c2.TwinCenter (2 * x * y * z))
    (h₂ : ∀ n : ℕ, m ≤ n → n < b → ∃ x y z : ℕ, x ∈ ({2, 3, 6} : Finset ℕ) ∧
      0 < y ∧ 0 < z ∧ x + y + z = n ∧ OMA.S_oeis_a229974_c2.TwinCenter (2 * x * y) ∧ OMA.S_oeis_a229974_c2.TwinCenter (2 * x * y * z)) :
    ∀ n : ℕ, a ≤ n → n < b → ∃ x y z : ℕ, x ∈ ({2, 3, 6} : Finset ℕ) ∧
      0 < y ∧ 0 < z ∧ x + y + z = n ∧ OMA.S_oeis_a229974_c2.TwinCenter (2 * x * y) ∧ OMA.S_oeis_a229974_c2.TwinCenter (2 * x * y * z) := by
  intro n ha hb
  rcases lt_or_ge n m with h|h
  · exact h₁ n ha h
  · exact h₂ n h hb

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
lemma checked_base : ∀ n : ℕ, 4 ≤ n → n < 4097 → ∃ x y z : ℕ, x ∈ ({2, 3, 6} : Finset ℕ) ∧
      0 < y ∧ 0 < z ∧ x + y + z = n ∧ OMA.S_oeis_a229974_c2.TwinCenter (2 * x * y) ∧ OMA.S_oeis_a229974_c2.TwinCenter (2 * x * y * z) :=
  join_ranges (m := 2052)
    (join_ranges (m := 1028)
      (join_ranges (m := 516)
        (join_ranges (m := 260)
          (join_ranges (m := 132)
            (join_ranges (m := 68)
              (check_pack 4 64 0x7a002e001b003b000a000b003b000a0063007e000e000b001a008b00da001b000a002e000b000a00860092008b000b000e000b001a001a007a002e000b000b001b000b000e00bb001a000a000b002b000b000e001a001a000e000b000a001a004e000a001b000b002e000b000e000e000b001a000b000e000b000a000b000a (by decide +kernel))
              (check_pack 68 64 0xe007a001a000e002e001a001b001a007a001b002b002b002b002b000e002e001a000b01e2002b000a001b003b000a000b0063007a000b000e007a001a0143000b000e007a001a00da003b000e000e000b000a0092007a0093002b002b007a00f3002e000a0053002b002e001b000b003b000b002b007a0092001b007a0053 (by decide +kernel)))
            (join_ranges (m := 196)
              (check_pack 132 64 0x7e001a0086002b001b003b01030053001b000b003b002b000e001b000b002e000b002b0086000b002b000b002e00bb001b0053004e000a007a001a002e007a000e0086001a003b0092002e0233000e003b001a000a00bb000b001b002b002e000b000e0092001a002b000b000b001a000b007e002e001b026b0143007a001b (by decide +kernel))
              (check_pack 196 64 0x3b000a000e003b001a0063002b000b000b01e2003b0143001b000b007a01030036000b001b002b002e00da001b01e201ca002b000e052a001a002b001a00da002b007a0182000b000e0053000b001b000b002b000b007a002e004e00cb007a002b000a000b005300bb003b001b002b002b000e0086001a0053007a002e000b (by decide +kernel))))
          (join_ranges (m := 388)
            (join_ranges (m := 324)
              (check_pack 260 64 0x86002b000e001b001a007a000b000b00530053000e002e001a007a0092002b001b0053004e002e01ca000b000e001a001a016a0133000e003b001a0036007e000a008b002b000e000b001a001a00da01be000b009e001a016a000e0036000a002b000b002b000b000e0093001a0233000e0036001a004e0086034a000a002b (by decide +kernel))
              (check_pack 324 64 0x10b000e00da001a0036000b003b002b009200da000b001b000a003b005302de001b001b01e2007a00bb000a002b003b000e000e000b000a000b002b0053000b002e003b016b000b000b0093001a000e01d3001a008b00630036000b003b001a002b02ae000b003b007a002e000a001b001b002e000b000e01e2000b001b007e (by decide +kernel)))
            (join_ranges (m := 452)
              (check_pack 388 64 0x1b000a00630036000b003b001a01a3000e052a001a003b00da016a001b000b009200cb007e000e003b001a000b01430036001b004e003b00f3001b000e000a001a000e01e2001a007e002e0143001b016a026b0103000a000e000e000a001a011e001b000b023300a6002b0053007a002e000b002b001b002b0053000b002e (by decide +kernel))
              (check_pack 452 64 0x7a016a007a034a0053000a0053043b007a001b0063000b00530036002e00f3000b0143000e000e001a001a002b0773043600530092002e01e2000a016b0063002b009300360182003b000e000e001a001a008b00cb001b000a002e000b007a000e00cb001a002b007e007a0053052a000b00530133000b0092009203ce000b (by decide +kernel)))))
        (join_ranges (m := 772)
          (join_ranges (m := 644)
            (join_ranges (m := 580)
              (check_pack 516 64 0x8120086007a000e007e001a000e000e001a000a000b01e201d3000b0092000b002b000e009e001a000b0086003602fb00da000b000e0093001a00da002b01ca000b000b008b00da0e3b0093001b017b007a0143000e003b001a00da002e000b000a001a002e037300530063000a000b003600bb00a6002b002b000e002b001a (by decide +kernel))
              (check_pack 580 64 0x16b016a000b0093016b01e2000e000e001a001a0053000b000e007a001a00530036001b01a3002e00da01e2001b00bb003b000e011e000b003b001a067a002b001b002b0092000e0036001a002b0063007e010b000b0092001a011e000b00cb0063000b00f3000b001b09020373000a000e000e001a001a007e000b000b001b (by decide +kernel)))
            (join_ranges (m := 708)
              (check_pack 644 64 0xb000e0053001a002e0126003b00da008b000e000b001a01ca009e000e000b001a001a024303730086000b003b003b00360093000a007e000b00cb00530036000a000b050e00f3000b00f301e2016a0053007e002e01e2016a00a600bb0063000b007a000b001b00a6002b007e002e000a003b00f300da016b000b0143002b (by decide +kernel))
              (check_pack 708 64 0x4e002b007a00da00a6001b0053002e002e000b003b009201a3000e000b001a001a003b000a0036000b003b002e034a001b00f3002b008b0126000e000b001a007a016b010b002b00530063002e007a007a00630182002b000b000e002e001a008600930182007a007e00da0093000b0182000b007a016a000b002b000b00cb (by decide +kernel))))
          (join_ranges (m := 900)
            (join_ranges (m := 836)
              (check_pack 772 64 0x3b01030053000b002e007a016a000a00cb000b007a002e0036002b000e002e001a052a000e000a001a002b002e007a0036003b00920053034a002e002b000b007e000b0036003b017b0143002b008b000a0143000e000e000b001a003b00da002b004e002e007e000a0036004e001b000b00d6000b002b001a004e02330133 (by decide +kernel))
              (check_pack 836 64 0x2b002b08b3003600bb0053043b002e0086007e0063000a0133003b000a000b002b000e00bb001a007a00d6007e000b001b001a002e057b007a000a002e000e0053001a002e0053000e002e001a00f3004e007a002b003b002b000b02ba000e0086001a007a000e001b000a0053001a000a0053000b002e000b0036007a008b (by decide +kernel)))
            (join_ranges (m := 964)
              (check_pack 900 64 0xd6001b000b00da00a6003600a600bb002b017b000e001b001a06ab02720053000b000b000a000b00da01d3001b005300cb000e000e001a001a01ca002b0093001b001b009200d60093002b0063000b01ca0053000a001b007e002e000b002b001b016a00cb000e000b001a008b00d6000b0063003b002b003600f3005300f3 (by decide +kernel))
              (check_pack 964 64 0xe000a001a005300cb001b002b001b000b00a6002b000e00bb001a000e00bb001a0133003b000a00a601330092002b0b1b000e001b001a0092002e001b003b00920063000e001b001a00630182002b001b00f3002e000b01be000b0092001a000b00530233002e003b00da0036001b008b009e008b023301e2000a00cb01a3 (by decide +kernel))))))
      (join_ranges (m := 1540)
        (join_ranges (m := 1284)
          (join_ranges (m := 1156)
            (join_ranges (m := 1092)
              (check_pack 1028 64 0xe008b001a00d6002b0093001b007e016a016a002b004e000b0086007a003b002e007a00530196000a005300f3000a002b001b034a000b01ca00a60103016a0063000e001b001a003b000b066b000e0182001a000b016a016a00530063002b007a003600bb007a0053016b000b001b000a002e00f3007a0233003b0092000e (by decide +kernel))
              (check_pack 1092 64 0x7a0092023300930053002b000b000e000e001a001a017b0a2b000b004e000a003b00da001b000b002b000b002b0053000b001b0063002b00bb0092003b004e007a0233000b0063000b0036002e016b001b000b002b007a001b007a007a0053002b002b002b002e002e007a003b0093000b0053034a000b002b0063002e00a6 (by decide +kernel)))
            (join_ranges (m := 1220)
              (check_pack 1156 64 0xda00da00cb0092007a008b007e0e03000e0093001a0036016b000b004e001a000a0053003b000a002b11ab016b00530053007a002e000b007e007a00a6002e007a003b033b002b00530053002e002e00f3008600d6001b008b009e00da01330063007e003b000e001b001a007a000b002b000b002b001b002e002b001b007e (by decide +kernel))
              (check_pack 1220 64 0xda002e000e0063001a000a0036001b0093003b014300530092002e000b00da001b0063003b000b007a000b002b001b0053016a002e010b001b004e007a000b007e00cb0053002b000b000e000a001a00da002b00530143002b002b001b000a0093002b00cb007e0143003b000b00cb0143000b0063001a000e000b001a008b (by decide +kernel))))
          (join_ranges (m := 1412)
            (join_ranges (m := 1348)
              (check_pack 1284 64 0x16b000e0182001a007a00bb003b0323000b000e002e001a016a0272016a0453000e001b000b008601d3007a001b002e000a001b001b002e0063000e000b001a001b01a310430143000a0063001a067a003601d300f3007e00cb00bb0093001b009e0306000b003b001b01ca007e01e2008b002b003b007a000e001b001a0053 (by decide +kernel))
              (check_pack 1348 64 0x7a00a6000b00da007a007a002e007a002b000b002e002b0272000e0036001a002b0092000e002b001a0092005301ca002e000b0063009e000a007a01a3002e0092000e00f3000b003b000b019600bb0036013301ca0a52057b02b6003b008b00da016a010b001b002b00cb00a6000e0093001a0143000b0133001a003b00f3 (by decide +kernel)))
            (join_ranges (m := 1476)
              (check_pack 1412 64 0x53000b000a000e002b000a007a03230036003b001b002e002b00f3009e003b006302330586000e0093001a067a002b0063007e008b000e0126001a01a3007a002b000b000e0053001a002b000b002b00da08fb005300cb002e004e010302fb000b000e0092001a016b000e001b001a008b007a0036000a003b002b000a001b (by decide +kernel))
              (check_pack 1476 64 0x26b00da01be000a007a0812000e0053001a003b001a000e0126001a008b003b003601be02ae003b0063000e000e001a001a002b01e2000e000b001a001a002e007e000b0053000b002e0086009e001b000b002b007a00860093014300530086001b001b0092007a0143000e004e001a007a002e000b01d3002b00da000b007a (by decide +kernel)))))
        (join_ranges (m := 1796)
          (join_ranges (m := 1668)
            (join_ranges (m := 1604)
              (check_pack 1540 64 0x86000e00f3001a0272002b000e001b001a0092000a001b007a003b0053016b00530036002e003b000e0036000b016a0092000a000b000b003b000b02ba02fb007a003b002b00cb001b00f3002e002b008600d6000b003b016b007a001b002b002e007a002b000e000b001a034a002e001b035b00bb000b002b02ae003b00bb (by decide +kernel))
              (check_pack 1604 64 0xcb001b0063004e043b0036007a0093000b0323005300d6002b008b000e0133001a003b016a002b000b003b00930053016a007a000a007a00630053002b005300bb002b0086000b016a013300f300a600cb000e01e2000b007e000e00f3001a003b0376000b0053003b002e00a6002b034a00f3000b000e00a6001a007e003b (by decide +kernel)))
            (join_ranges (m := 1732)
              (check_pack 1668 64 0x6300da017b0036000e000b001a002b034a002b000b001b0362007a007a000b0092001a0053002e002e000a009200a6002b00bb007a0063007a007e000a001b0053000a007a018200cb000b000e016b001a002b00ee0d0a016a000b0362001a02fb000b003b003b002b00da000b017b003b0092000e000b001a00920063000a (by decide +kernel))
              (check_pack 1732 64 0x2b007a002b002e0126003b000b002e001b017b000a002b002e052a003b006300cb0143003600f300bb008b000e007e001a002b0053016a002e008b002b0063007a000e0036001a000b000e002e001a0553000b03230086002b001b003b02ba000b001b003b002e000a000b000e000a001a000e002b001a001b001a0086002b (by decide +kernel))))
          (join_ranges (m := 1924)
            (join_ranges (m := 1860)
              (check_pack 1796 64 0x2e002e000b002b003b009200da00f3008b0182000b000e000b001a0093007a002b034a00920053004e002e007a000a003b01e2007a0053002e000a002b02b6000b002b001a00da016a002b004e0182000b0323057b0093001b000b01ca01e2000e004e001a000e000e000a001a001a0086007a004e0063008b000e0036001a (by decide +kernel))
              (check_pack 1860 64 0x53002e001b0143000b007e002b0036027200f3007a000e003b001a005300da002e003b002b0092007a000e007a001a007a007e0053000b0053004e000a000e0182000a0103000e00f3001a017b010302ba001b001b003b008b002b052a002b000a002e00da001b000e00da001a003600a6000b007a000b000e002b001a0053 (by decide +kernel)))
            (join_ranges (m := 1988)
              (check_pack 1924 64 0x10b004e00f3006302ae002b000e001b001a00d60053000b002b001a007e0053007a002e088a02fb000b001b002e009201ca007e0103003b0063034a000b002b001b000b00f3007a00d6007a002b000e002b001a002b005300f3001b007e0092003b002b001b00930053007a002e0036001b0053000b007a000e000e001a001a (by decide +kernel))
              (check_pack 1988 64 0x7a001b016b067a0053000b002e000b016b000e007a001a01ca000e0053001a002e007a0036001b000b002b0063002e00930036000a00da00da000b0092001a0233011e0196000b0093001a0036001b000b00da00630053047b002e010301a300cb007a008b00da000b0053001b002e001b000b000e0093001a00530092002e (by decide +kernel)))))))
    (join_ranges (m := 3076)
      (join_ranges (m := 2564)
        (join_ranges (m := 2308)
          (join_ranges (m := 2180)
            (join_ranges (m := 2116)
              (check_pack 2052 64 0xda001a034a061e007a0093002b01e2002b000b001b007a0c0b02de004e000a007e002e01e200530272000b000e001b001a00bb016a007e00cb0063003b007e003600d6002b02ae002b014302ae000a00f3002b052a00f3009201a30272034a000b003b008b016a003600a6000a002b017b000a002b001b0092002b0053011e (by decide +kernel))
              (check_pack 2116 64 0x3b002b00cb016a001b026b01be000b000b00bb003b000e00a6001a0053007e002e0053000e000a001a01ca000b007a001a01e2002e0053001b002e00da057b01330092003b008b057b001b000b0092002e0036007e002b007a01e200da0036002b004e002e002b010b0133009300630a52002b002b0373004e00da00f3000e (by decide +kernel)))
            (join_ranges (m := 2244)
              (check_pack 2180 64 0x7fa0133003b0182007a0086000b003b0053007e000e000e001a001a016a02de000b00630092043b00360143003b002b016a00f30036007a00f3003b01960053007a003b00da000a000b007e002e01e2007e00cb001b010b002b002b0093003b004e002b007e002b004e005300a6007a007a001b01430053000e002e001a003b (by decide +kernel))
              (check_pack 2244 64 0xbb007a008b002b00da000e000e001a001a007a000b0063001a00530036002e000b0103000b014300d6000b0133000b00da01d301a3026b007a01be000e00d6001a003b0053034a002e016b00630196001b000e0092001a016b000e003b001a00f300d6007a000a002b01a3000a001b001a007a0603000e000e001a001a002e (by decide +kernel))))
          (join_ranges (m := 2436)
            (join_ranges (m := 2372)
              (check_pack 2308 64 0x1b007a016a02330093000e001b001a007a001b000a01030053000a002e004e001b002b0233010b000b00a60103002b0086002b01a3014300f301d30323003b000b01e2000b0086003b003b005300cb001b010b026b00da00a6000b017b008b000e00d6000b007a0182034a000b0053002e002e000a057b0063016b000b0036 (by decide +kernel))
              (check_pack 2372 64 0x16b016a000a01d3000b0143000b007e001b007a001b016b014300530053002e002e0c92001b0103007a007e00a6000b002b003b002e007e003600a60182002b000e000b001a007a007e00cb00f300530093002e002b000e000b001a004e000e016b001a00bb001a007a06bb006300da000b0036002e00bb001b002b002b002b (by decide +kernel)))
            (join_ranges (m := 2500)
              (check_pack 2436 64 0x2b007a000e002e001a00530233002e00360092023302fb000e003b001a01030053000b002e001b00da002b0093009e00da023300da01e2000e02bb001a034a0093001b0093002b00cb05530036010b007a0196000e000e001a001a002e001b006300bb00cb003601d307fa000a018201ca000b000e003b001a0143002b000b (by decide +kernel))
              (check_pack 2500 64 0x2b0053007a003b000b007a0053009e002e005300f3000b007a002b000b000e0053001a002e001a03730093002b007a003b000a03730053007e002e007a013300cb008b00530126000b000a001b0092034a007a002b000a006300530233001b002b0436003600360b5a0093007a000e043e001a000a008b007a007a007e002b (by decide +kernel)))))
        (join_ranges (m := 2820)
          (join_ranges (m := 2692)
            (join_ranges (m := 2628)
              (check_pack 2564 64 0xb000b002b007a000e07fa001a003b0092007a000e003b001a00530b2a000b000b000a001a016a001b00530063003b000e0036000b00a601820caa000e0063001a007a002b06e3002b00530092002e0caa000a007a003b01430093001b0093002e000e000e001a001a004e00860133000a004e002b01ca016a007a00a6000b (by decide +kernel))
              (check_pack 2628 64 0x2b001b00da002e007e0362007a03730126000b000b01a3002e01ca00bb000e004e001a007e00530036002e00da00d600cb000b01820092007a001b000e002b001a00a6002e001b00da02fb043b000b000e003b001a0c0b009301e201ca008b007a00cb003b018200530233002e01e20093002b000e007a001a016a004e000a (by decide +kernel)))
            (join_ranges (m := 2756)
              (check_pack 2692 64 0xf301a3002b000e001b001a007e007a010b000b009e0053000e002e001a003b002b002b04b202fb001b007a011e0126000b001b003b002e00cb010b00da006300cb007e001b02ba003b000a0093001a007a016a016a0133007a017b000b000e0053001a002b003b043e000b003b002e00920143002b010b035b000b067a01d3 (by decide +kernel))
              (check_pack 2756 64 0x1a016a00cb0086003b002b019601e20086002b000b0143000e000e001a001a016b005300cb002e016a052a02b6000a02bb003b000a0053001b002e034a002b00d6000b001b001a02b6002b000e010b000b0036052a000b0053017b002e000e002b001a003b00cb007a0092016a0092000e124a001a002b002b0036002b0092 (by decide +kernel))))
          (join_ranges (m := 2948)
            (join_ranges (m := 2884)
              (check_pack 2820 64 0xe000e001a001a004e00da0036007a009e00da0036000b000e002e000b016a0086001b01a3004e007a000e0182001a003b000e002e001a008b00f300cb007a000e0b5a001a002b00bb002e00cb0182000e000b000a009e007a06bb002b0092002b000b002e007a00630133002b0053007a000e0093001a00530233000b00bb (by decide +kernel))
              (check_pack 2884 64 0xb007e001a043b00a60086009e002b00cb016a000b016a007a000b011e002b0053034a002b000a0086001a001b003b00da016a008b004e000b00a600f3003b001b002b002b002b000e007e001a0036000b003b001b008b016a000b008b006301e200da0036016a003b008b00da0126007a0092003b01ca002b000b002e004e (by decide +kernel)))
            (join_ranges (m := 3012)
              (check_pack 2948 64 0xb007a00ee000e00a6001a003b002e0036000b016b0092017b007e000b008b006300a6007a002b000b0b2a000b000a0053026b002e003b067a002e001b007e01e200cb000b088a002e01ca000e016a001a0182000b000e0133001a00da001a02b6000b000a001b001a007a002b003b01820053007a002e000b002b00530126 (by decide +kernel))
              (check_pack 3012 64 0x57b00cb000e000e001a001a00cb0053052a000a01ca0182000a010b007a03be0a520036001b000b002e01a30373000b000e003b001a00530133000b00bb001a0086007a001b00da003b0053007a001b01d3006300530093002e000a00920086010b000b004e000b00f30053000a007a00da11ba007a000e002e000b0053000b (by decide +kernel))))))
      (join_ranges (m := 3588)
        (join_ranges (m := 3332)
          (join_ranges (m := 3204)
            (join_ranges (m := 3140)
              (check_pack 3076 64 0xcb000a0093001a002b001a01e2001b008b002e034a012602b6009e007a002b0143007a0053003b002e00530233000e003b001a04e6034a0093003b0373002e000e00f3001a01ca050e0373002b008b022e00a6002b001b0092000b02ba000e000b001a007e002b0036001b018200cb0373000e003b001a007e016b00d6008b (by decide +kernel))
              (check_pack 3140 64 0x36001b000b003b001a016a0086003b0063000b007e001b001b008b0182016a0453004e001b000b007e016a002b0182007e01ca00f3009200bb008b000e007e001a00cb01be00360773007a007e00da002b001b00f3002b002b000e000b000a00da003b002b0086034a004e003b000e0093001a001b0063011e00bb003600bb (by decide +kernel)))
            (join_ranges (m := 3268)
              (check_pack 3204 64 0xbb003b003b00da002b04b2000b007e0103002b01960093000a002b043b00860103001b000b007a002b003b01820053016b000b000b007a02330086010b000e0092000b000e0036001a0063008b000e0036001a018201ca00d6034a000e004e001a011e0086016a008b002b02fb000e000e001a001a007a00cb000b008b0053 (by decide +kernel))
              (check_pack 3268 64 0xb013300cb0053000e000e001a001a008600bb001b0773000b02ba00930182016a0103057b0086000b001b0362016a001b007a002b01ca007a005300cb003b002b007e002e000b01d300f3016a007a010b0092007e000e000b001a001b009201ca0036026b003b00630126000e000e001a001a01e2001b010b002b009e0143 (by decide +kernel))))
          (join_ranges (m := 3460)
            (join_ranges (m := 3396)
              (check_pack 3332 64 0x8b02ba003601d300d6003b00cb00f3043b00d600cb002b057b01e2011e002b003b00cb0143000b0092001a011e003601d30063007a002b003600f30053003b002e000b010b00a6008b02ba009300d600da0092000e011e001a00da001a01ca0093007a001b011e01be007a000b002e01ca00530126000b0272017b00cb002b (by decide +kernel))
              (check_pack 3396 64 0x92000e000b001a007a001a00da057b002b003b002e0036034a016b0093000b000e00d6001a016a002b00d6010b008b00ee010302ba06ab00920092000b043b007a000a0063052a000a000b001b02ba0053002b000b001b007e007e00da00a6000b002b001a002b016b007a003b005302b600530092002e004e0376000b0063 (by decide +kernel)))
            (join_ranges (m := 3524)
              (check_pack 3460 64 0x7a000e002e001a00530233001b0133003b000b000e01be001a007a0196002e000b000b001b002e002b001b000b002b00f3066b01e2008b045300ee002b007a008b016a01430053000b000a001a024301be00530182002e007a00cb02ae00f3007a002b002e000b007a00bb002e07fa000e000b001a007a00da000b001b0053 (by decide +kernel))
              (check_pack 3524 64 0x2e000b007e01030143000e0092001a008b002b000e0092001a016a007a001b003b001b00530036000b00a60ba2037300cb002b00bb003b003b04e6000b003b00cb009e02ba002b003b00da01e2007e007e00cb003b0143011e001b000e00da001a00530196000b00cb0063016a00930036014301e200cb007a003b00bb034a (by decide +kernel)))))
        (join_ranges (m := 3844)
          (join_ranges (m := 3716)
            (join_ranges (m := 3652)
              (check_pack 3588 64 0xa007a003b002b001b001b007e000b007a001b000e002b001a0086007a0093004e00920053001b003b003b00630053000b0053010b002e00360773017b009300cb016b000e00cb000a004e0c33000b003b01a301ca007a011e000b001b000b0376000b0306000a0092016b000b008b00920063007a011e000b0063005301ca (by decide +kernel))
              (check_pack 3652 64 0x8b004e00cb002b01e200da002b007e007a043b0812002b0053002b002e0092002b007a000b000e001a001a00cb002e008b0063000b01e20036000b047b007a00da01e2000e0053001a002e000b000e0063001a01e20036016a017b002b01be03230092003b01ca007e002b0092000a008b007a001b000e057b001a0036002e (by decide +kernel)))
            (join_ranges (m := 3780)
              (check_pack 3716 64 0x8b034a000b002b010b000b00f3000e0092001a01ca0373000e000b001a003b00361862000b00da032301be047b00bb00cb008b0196001b000b008b007a02ba0143004e007a01ca002e01d3007a001b002e000e002b001a002e002b00da000b007a001a009e00da00530133002e009207fa00bb003b000a0063000e000b000b (by decide +kernel))
              (check_pack 3780 64 0xa000b001b00cb017b016b02de00cb003b008b007a00f3000b002b0053002b002e0182000a007a00cb007a00f30053003b0053010b002e00bb000b00f30553001b00ee00920036011e000e00cb001a11ba011e0036002b016b008601d3017b009e000b07fa03230272001b011e02de000b005300bb002e0053007e002e001b (by decide +kernel))))
          (join_ranges (m := 3972)
            (join_ranges (m := 3908)
              (check_pack 3844 64 0x376001b001b016a007a00cb002b0182000b0323000e01be001a003b03ce02fb001b00f300f30306001b000b003b009201e20086002b0373002e002b000e0036001a002b00860086000b002b002e01ca001b000e004e001a000e0053001a002e007e02fb002b007a00bb009200d6002b0196001b0063000e000b001a010b000b (by decide +kernel))
              (check_pack 3908 64 0x63033b00da002b00bb004e001b007e1a42002b000b00da002e0053007e000e002b001a000e000b001a0143000b00d6002b001b00cb008b0086000b002b009200a600cb0053000a002b001a007a0036000b008b00530126000b002b003b043e00f3001b011e002e002b05530086001b000a0dfa016a00530053002e002e06bb (by decide +kernel)))
            (join_ranges (m := 4036)
              (check_pack 3972 64 0xf3000b000e001b001a007e009201ca037300cb003b0063016a000b001b000a00cb01e2000e00a6001a00cb0126007e001b009200f300da00a6010b0063009e002b0036003b0093007a002b007e000a0053004e002b0086000e001b000b034a00bb008b007a00cb000e000e001a001a002b002b0093000b000a01e200cb001b (by decide +kernel))
              (check_pack 4036 61 0x233002b0053000e002e001a007a017b002b0133005300da002e057b02ae0182016b008b01e20093002b088a000b002b000e004e001a007a000e04b2000b001b0092002e0a52000e003b001a032300d6002b003b00cb002b000e0182000a007a02ae000e0053001a002e007a001b000e0373001a000a002e0103 (by decide +kernel)))))))

lemma both_clauses
    (h : ∀ n : ℕ, 3 < n → ∃ x y z : ℕ, x ∈ ({2, 3, 6} : Finset ℕ) ∧
      0 < y ∧ 0 < z ∧ x + y + z = n ∧ OMA.S_oeis_a229974_c2.TwinCenter (2 * x * y) ∧ OMA.S_oeis_a229974_c2.TwinCenter (2 * x * y * z)) :
    ∀ n : ℕ, 3 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (2 * x - 1).Prime ∧ (2 * x + 1).Prime ∧ (2 * x * y - 1).Prime ∧ (2 * x * y + 1).Prime ∧
      (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime := by
  intro n hn
  obtain ⟨x,y,z,hx,hy,hz,hs,⟨hm,hp⟩,hzz⟩ := h n hn
  have hsmall : 0 < x ∧ (2*x-1).Prime ∧ (2*x+1).Prime := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  exact ⟨x,y,z,hsmall.1,hy,hz,hs,hsmall.2.1,hsmall.2.2,hm,hp,hzz⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a229974_c2.main := by
  intro h₁ h₂ h₃
  have h : ∀ n : ℕ, 3 < n → ∃ x y z : ℕ, x ∈ ({2, 3, 6} : Finset ℕ) ∧
      0 < y ∧ 0 < z ∧ x + y + z = n ∧ OMA.S_oeis_a229974_c2.TwinCenter (2 * x * y) ∧ OMA.S_oeis_a229974_c2.TwinCenter (2 * x * y * z) := by
    intro n hn
    by_cases hsmall : n ≤ 4096
    · exact checked_base n hn (by omega)
    · exact large_case h₁ h₂ h₃ n (by omega)
  exact ⟨both_clauses h, h⟩

end OMA.R_oeis_a229974_c2_R1
