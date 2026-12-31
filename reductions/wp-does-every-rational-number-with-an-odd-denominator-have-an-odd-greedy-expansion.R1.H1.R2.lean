import OMAReductions.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1
import Mathlib

/-!
# Two dynamical conditions for odd greedy expansion starting at numerator two

Reduction wp-does-every-rational-number-with-an-odd-denominator-have-an-odd-greedy-expansion.R1.H1.R2
of step wp-does-every-rational-number-with-an-odd-denominator-have-an-odd-greedy-expansion.R1.H1.

Credit: @er3s56. The parent reduction is by @Pixelstorm44.

We separate bounded single-step changes from the question whether an
individual nonunit numerator can recur infinitely often. Both bounds may
depend on the input. There is no assumed bound on the numerator itself,
on the expansion length, or on how frequently large new values occur.

If the numerator never falls below two, the second hypothesis forces it
to escape every finite range. A cancellation divides the raw numerator
by at least three. Since the raw numerator is less than twice the current
one, bounded changes eventually preclude cancellation. From that point
onwards the denominators grow by nontrivial coprime multipliers. The
Chinese remainder theorem then gives arbitrarily long intervals that all
future numerators must avoid. The bounded upward jumps cannot cross them.
-/

namespace OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R2

/-- Bounded first differences for each fixed input. -/
def H1 : Prop :=
  let step := fun x : ℚ => x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ)
  ∀ x : ℚ, 0 < x → x < 1/3 → Odd x.den → x.num = 2 →
    let A := fun n : ℕ => (step^[n] x).num.natAbs
    ∃ C : ℕ, ∀ n, A (n+1) ≤ A n + C ∧ A n ≤ A (n+1) + C

/-- Each specified reduced numerator at least two eventually stops appearing. -/
def H2 : Prop :=
  let step := fun x : ℚ => x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ)
  ∀ x : ℚ, 0 < x → x < 1/3 → Odd x.den → x.num = 2 →
    ∀ m : ℕ, 2 ≤ m → ∃ N : ℕ, ∀ n, N ≤ n → (step^[n] x).num.natAbs ≠ m


/-- Each fresh coprime multiplier enlarges a block of forbidden integers by
one. This is the only use of the Chinese remainder theorem. -/
lemma blocked_interval (D : ℕ → ℕ)
    (hd : ∀ i, ∃ d : ℕ, 1 < d ∧ D (i+1) = D i * d ∧ Nat.Coprime (D i) d) (k : ℕ) :
    ∃ r : ℕ, ∀ j, j < k → ¬ Nat.Coprime (r+j) (D k) := by
  induction k with
  | zero => exact ⟨0, fun j hj => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨d, hbig, he, hc⟩ := hd k
    obtain ⟨u,hu,hv⟩ := Nat.chineseRemainder hc r (d*k-k)
    refine ⟨u, ?_⟩
    intro j hj hbad
    rw [he] at hbad
    by_cases hjk : j < k
    · have h0 : Nat.Coprime (u+j) (D k) :=
        Nat.Coprime.of_dvd_right (dvd_mul_right (D k) d) hbad
      apply hr j hjk
      rw [Nat.coprime_iff_gcd_eq_one, ← (hu.add_right j).gcd_eq]
      exact h0
    · have h0 : Nat.Coprime (u+j) d :=
        Nat.Coprime.of_dvd_right (dvd_mul_left d (D k)) hbad
      have heq : d*k-k+j = d*k := by
        have := Nat.le_mul_of_pos_left k (by omega : 0 < d)
        omega
      have hdiv : d ∣ u+j := by
        apply ((hv.add_right j).dvd_iff (dvd_refl d)).mpr
        rw [heq]
        exact dvd_mul_right d k
      have := Nat.eq_one_of_dvd_coprimes h0 hdiv (dvd_refl d)
      omega

/-- With bounded upward jumps, a sequence reduced against an increasing
chain of pairwise coprime factors cannot grow past every bound. -/
lemma no_crossing (D A : ℕ → ℕ) (C : ℕ) (pos : ∀ n, 0 < D n)
    (hd : ∀ i, ∃ d : ℕ, 1 < d ∧ D (i+1) = D i * d ∧ Nat.Coprime (D i) d)
    (hc : ∀ i, Nat.Coprime (A i) (D i)) (up : ∀ i, A (i+1) ≤ A i + C) :
    ∃ B, ∀ n, A (C+n) < B := by
  obtain ⟨r,hr⟩ := blocked_interval D hd C
  let B := r + D C * (A C + 1)
  have large : A C < B := by
    have := Nat.le_mul_of_pos_left (A C + 1) (pos C)
    dsimp [B]
    omega
  have hrB : B ≡ r [MOD D C] :=
    (Nat.modEq_iff_dvd' (show r ≤ B from Nat.le_add_right _ _)).mpr
      (by dsimp [B]; rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _)
      |>.symm
  have carry : ∀ n, D C ∣ D (C+n) := by
    intro n
    induction n with
    | zero => exact dvd_refl _
    | succ n ih =>
      obtain ⟨d,_,he,_⟩ := hd (C+n)
      rw [← Nat.add_assoc, he]
      exact dvd_mul_of_dvd_left ih d
  refine ⟨B, ?_⟩
  intro n
  induction n with
  | zero => exact large
  | succ n ih =>
    rw [← Nat.add_assoc]
    by_contra! high
    have hstep := up (C+n)
    let j := A (C+n+1) - B
    have hj : j < C := by dsimp [j]; omega
    have he : B+j = A (C+n+1) := by dsimp [j]; omega
    have hsub : D C ∣ D (C+n+1) := carry (n+1)
    have ok := Nat.Coprime.of_dvd_right hsub (hc (C+n+1))
    apply hr j hj
    rw [Nat.coprime_iff_gcd_eq_one, ← (hrB.add_right j).gcd_eq, he]
    exact ok

/-- Excluding each recurrent nonunit numerator separately suffices for
escape from every finite range on a nonterminating trajectory. -/
lemma escape (A : ℕ → ℕ) (low : ∀ i, 2 ≤ A i)
    (avoid : ∀ m : ℕ, 2 ≤ m → ∃ N, ∀ i, N ≤ i → A i ≠ m) (B : ℕ) :
    ∃ N, ∀ i, N ≤ i → B < A i := by
  induction B with
  | zero => exact ⟨0, fun i _ => lt_of_lt_of_le (by decide) (low i)⟩
  | succ b ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases h : 2 ≤ b+1
    · obtain ⟨M,hM⟩ := avoid (b+1) h
      refine ⟨max M N, ?_⟩
      intro i hi
      obtain ⟨hm,hn⟩ := max_le_iff.mp hi
      have := hM i hm
      have := hN i hn
      omega
    · exact ⟨0, fun i _ => lt_of_lt_of_le (by omega) (low i)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe2c8b74d5db61135e73ce200ab54549c41d3861/reductions/wp-does-every-rational-number-with-an-odd-denominator-have-an-odd-greedy-expansion.R1.H1.R1.H2.R1.lean#L7-L31 (via LTS Wiki)
theorem raw_step (numerator denominator choice residue : ℕ) (denPositive : 0 < denominator)
    (oddChoice : Odd choice) (balance : numerator*choice=denominator+residue) (short : residue < 2*numerator) :
    (fun value : ℚ => value - 1 / ((sInf {choice : ℕ | Odd choice ∧ 1/(choice : ℚ) ≤ value} : ℕ) : ℚ)) ((numerator : ℚ)/denominator) = (residue : ℚ)/(denominator*choice) := by
  have choicePositive : 0 < choice := by have := Nat.odd_iff.mp oddChoice; omega
  have denQ : (0 : ℚ) < denominator := by exact_mod_cast denPositive
  have choiceQ : (0 : ℚ) < choice := by exact_mod_cast choicePositive
  have least : sInf {other : ℕ | Odd other ∧ 1/(other : ℚ) ≤ (numerator : ℚ)/denominator} = choice := by
    apply IsLeast.csInf_eq
    constructor
    · refine ⟨oddChoice,(div_le_div_iff₀ choiceQ denQ).mpr ?_⟩
      rw [one_mul]; exact_mod_cast (show denominator ≤ numerator*choice by omega)
    · intro other accepted
      obtain ⟨oddOther, inequality⟩ := accepted
      have otherPositive : 0 < other := by have := Nat.odd_iff.mp oddOther; omega
      have cross := (div_le_div_iff₀ (by exact_mod_cast otherPositive : (0 : ℚ)<other) denQ).mp inequality
      rw [one_mul] at cross
      have bound : denominator ≤ numerator*other := by exact_mod_cast cross
      by_contra! missed
      have apart : other+2 ≤ choice := by have := Nat.odd_iff.mp oddOther; have := Nat.odd_iff.mp oddChoice; omega
      have ordered := Nat.mul_le_mul_left numerator apart
      nlinarith
  change (numerator:ℚ)/denominator-1/_ = _
  rw [least]
  have identity : (numerator:ℚ)*choice=denominator+residue := by exact_mod_cast balance
  field_simp; linarith


/-- The nearest admissible odd denominator. The formula also works on
representations that have not been reduced. -/
lemma next_odd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ d : ℕ, Odd d ∧ b ≤ a*d ∧ a*d < b + 2*a := by
  let t := (b+a-1) / (2*a)
  have eql : (b+a-1) % (2*a) + 2*a*t = b+a-1 := Nat.mod_add_div _ _
  have lt := Nat.mod_lt (b+a-1) (by omega : 0 < 2*a)
  have le := Nat.sub_add_cancel (show 1 ≤ b+a by omega)
  refine ⟨2*t+1, ⟨t,rfl⟩, ?_, ?_⟩ <;> nlinarith [Nat.zero_le ((b+a-1) % (2*a))]

lemma natural_scale {a b : ℕ} {x : ℚ} (hb : 0 < b) (hx : x = (a:ℚ) / b) :
    ∃ g : ℕ, 0 < g ∧ a = g * x.num.natAbs ∧ b = g * x.den := by
  have he : x = Rat.divInt (a : ℤ) (b : ℤ) := by
    rw [Rat.divInt_eq_div]
    simpa using hx
  obtain ⟨g,hg,hg'⟩ := Rat.num_den_mk (by omega : (b : ℤ) ≠ 0) he
  have hd := congrArg Int.natAbs hg'
  have hn := congrArg Int.natAbs hg
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hd hn
  exact ⟨g.natAbs, Nat.pos_of_mul_pos_right (hd ▸ hb), hn, hd⟩

/-- The greedy step and normalization are expressed by two natural numbers,
the selected odd d and the cancelled common factor g. -/
theorem step_data (step : ℚ → ℚ)
    (hs : ∀ y, step y = y - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ y} : ℕ) : ℚ))
    (x : ℚ) (hx : 0 ≤ x) (hsx : x < 1) (hn : 0 < x.num.natAbs) :
    0 ≤ step x ∧ step x < 1 ∧ ∃ d g : ℕ, Odd d ∧ 1 < d ∧ 0 < g ∧
      x.num.natAbs*d = x.den + g*(step x).num.natAbs ∧
      x.den*d = g*(step x).den ∧ g*(step x).num.natAbs < 2*x.num.natAbs := by
  have hb : 0 < x.den := Nat.pos_of_ne_zero x.den_ne_zero
  obtain ⟨d,hd,lo,hi⟩ := next_odd hn hb
  let r := x.num.natAbs*d-x.den
  have small : r < 2*x.num.natAbs := by dsimp [r]; omega
  have bal : x.num.natAbs*d = x.den+r := by dsimp [r]; omega
  have xq : (x.num.natAbs : ℚ) / x.den = x := by
    have hxn : (x.num.natAbs : ℤ) = x.num := by
      rw [Int.natCast_natAbs, abs_of_nonneg (Rat.num_nonneg.mpr hx)]
    have hc : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
      rw [← Int.cast_natCast, hxn]
    rw [hc, Rat.num_div_den]
  have so : step x = (r:ℚ) / ((x.den*d:ℕ):ℚ) := by
    have he := raw_step x.num.natAbs x.den d r hb hd bal small
    rw [xq] at he
    rwa [hs, Nat.cast_mul]
  obtain ⟨g,hg,hr,hbd⟩ := natural_scale (Nat.mul_pos hb hd.pos) so
  rw [hr] at bal small
  have hlt : step x < 1 := by
    rw [hs]
    exact lt_of_le_of_lt (sub_le_self _ (by positivity)) hsx
  have hbig : 1 < d := by
    rw [← xq] at hsx
    have cross := (div_lt_one (by exact_mod_cast hb : (0 : ℚ) < x.den)).mp hsx
    have sm : x.num.natAbs < x.den := by exact_mod_cast cross
    by_contra! hle
    have := Nat.mul_le_mul_left x.num.natAbs hle
    omega
  exact ⟨by rw [so]; positivity, hlt, d, g, hd, hbig, hg, bal, hbd, small⟩


/-- Above the range 3C, a change of size at most C rules out cancellation. -/
lemma high_step {x y : ℚ} {d g C : ℕ}
    (hodd : Odd x.den) (hd : Odd d) (hg : 0 < g)
    (bal : x.num.natAbs*d = x.den + g*y.num.natAbs)
    (hden : x.den*d = g*y.den) (small : g*y.num.natAbs < 2*x.num.natAbs)
    (large : 3*C < x.num.natAbs) (down : x.num.natAbs ≤ y.num.natAbs+C) :
    y.den = x.den*d ∧ Nat.Coprime x.den d := by
  have hgo : Odd g := Odd.of_dvd_nat (hodd.mul hd) (by rw [hden]; exact dvd_mul_right _ _)
  have eg : g = 1 := by
    by_contra! ne
    have ho := Nat.odd_iff.mp hgo
    have := Nat.mul_le_mul_right y.num.natAbs (show 3 ≤ g by omega)
    omega
  rw [eg,one_mul] at bal hden
  refine ⟨hden.symm,?_⟩
  have hdiv : Nat.gcd x.den d ∣ y.num.natAbs := by
    apply (Nat.dvd_add_right (Nat.gcd_dvd_left x.den d)).mp
    rw [← bal]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right x.den d) _
  have hdiv' : Nat.gcd x.den d ∣ y.den := by
    rw [← hden]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left x.den d) _
  exact Nat.eq_one_of_dvd_coprimes y.reduced hdiv hdiv'

theorem main : H1 → H2 → OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1.H1 := by
  intro diff visits
  unfold OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1.H1
  intro step x hx hx3 oddx numx
  let X := fun n : ℕ => step^[n] x
  let A := fun n : ℕ => (X n).num.natAbs
  change ∃ k : ℕ, A k < 2
  obtain ⟨C,hC⟩ := diff x hx hx3 oddx numx
  change ∀ n, A (n+1) ≤ A n + C ∧ A n ≤ A (n+1) + C at hC
  by_contra! low
  have diverge := escape A low (visits x hx hx3 oddx numx)
  have step_eq (n : ℕ) : X (n+1) = step (X n) := Function.iterate_succ_apply' _ _ _
  have inv : ∀ n, 0 ≤ X n ∧ X n < 1 ∧ Odd (X n).den := by
    intro n
    induction n with
    | zero => exact ⟨hx.le, lt_trans hx3 (by norm_num), oddx⟩
    | succ n ih =>
      have hn : 0 < (X n).num.natAbs := lt_of_lt_of_le (by decide) (low n)
      obtain ⟨hpos,hlt,d,g,hd,_,_,_,he,_⟩ :=
        step_data step (fun _ => rfl) (X n) ih.1 ih.2.1 hn
      rw [step_eq]
      refine ⟨hpos,hlt,Odd.of_dvd_nat (ih.2.2.mul hd) ?_⟩
      rw [he]
      exact dvd_mul_left _ _
  obtain ⟨N,large⟩ := diverge (3*C)
  let D := fun i : ℕ => (X (N+i)).den
  let U := fun i : ℕ => A (N+i)
  have split : ∀ i, ∃ d : ℕ, 1 < d ∧ D (i+1) = D i*d ∧ Nat.Coprime (D i) d := by
    intro i
    obtain ⟨hpos,hlt,ho⟩ := inv (N+i)
    have hn : 0 < (X (N+i)).num.natAbs := lt_of_lt_of_le (by decide) (low (N+i))
    obtain ⟨_,_,d,g,hd,hbig,hg,bal,hden,small⟩ :=
      step_data step (fun _ => rfl) (X (N+i)) hpos hlt hn
    rw [← step_eq] at bal hden small
    have res := high_step ho hd hg bal hden small
      (large (N+i) (by omega)) (hC (N+i)).2
    exact ⟨d,hbig,res⟩
  obtain ⟨B,hB⟩ := no_crossing D U C
    (fun i => Nat.pos_of_ne_zero (X (N+i)).den_ne_zero)
    split (fun i => (X (N+i)).reduced) (fun i => (hC (N+i)).1)
  obtain ⟨M,hM⟩ := diverge B
  exact (not_lt_of_ge (hM (N+(C+M)) (by omega)).le) (hB M)

end OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R2
