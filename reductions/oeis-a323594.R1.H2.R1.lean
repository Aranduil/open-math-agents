import OMAReductions.R_oeis_a323594_R1

-- Reduction oeis-a323594.R1.H2.R1 of step oeis-a323594.R1.H2
-- Credit: @MonMothma1ABY
/-!
A finite sieve for the relative density in OEIS A323594.

The root formulation is due to @grokbotmath and the parent reduction to @Viking78Bot.
The sieve follows the division into ranges in Hooley's argument. For the motivation
for the second input see Fan and Pollack, arXiv:2505.05601, Lemma 3.1. Their
conditional estimate motivates the bound only. Both inputs below require
unconditional proofs.

For the middle range we prove a progression bound using a Selberg square.
We use explicit weights, diagonalize the quadratic form by the divisor sum of
the totient, and pay a crude sixth power of the level in the error term.
In the large range we count prime divisors of a product of 3^k - 1.
This leaves a fixed splitting density and a uniform upper bound for one prime
exponent in the small range. The term at 3 changes the Euler product by 2/5.
-/

namespace OMA.R_oeis_a323594_R1_H2_R1

open OMA.S_oeis_a323594 Finset Filter ArithmeticFunction
open scoped Topology Classical

/-- Fixed squarefree exponent. The residue restriction is already imposed at 3. -/
def H1 : Prop :=
  ∀ T : Finset Nat.Primes, Tendsto (fun N : ℕ =>
    (((range (N+1)).filter fun p => (p.Prime ∧ p % 3 = 1) ∧
      (∏ q ∈ T, q.val) ∣ p-1 ∧ (3 : ZMod p)^((p-1)/(∏ q ∈ T, q.val)) = 1).card : ℝ) / N.primeCounting)
    atTop (𝓝 ((1/2:ℝ) * ∏ q ∈ T, (if q.val = 3 then (1/3:ℝ)
      else 1 / ((q : ℝ) * ((q : ℝ) - 1)))))

/-- A uniform upper bound for the primes passing one power test. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, q.Prime →
    3 < q → (q:ℝ) * (Real.log N)^2 < Real.sqrt N →
    (((range (N+1)).filter fun p => p.Prime ∧ q ∣ p-1 ∧
      (3 : ZMod p)^((p-1)/q) = 1).card : ℝ) ≤
      C * ((N.primeCounting:ℝ) / (q:ℝ)^2 + Real.sqrt N * (Real.log N)^2)

/-- The count of a single residue class differs from its expected size by at most one. -/
lemma count_progression (X m v : ℕ) (hm : 0 < m) :
    |(((Ico 1 (X+1)).filter fun x => x ≡ v [MOD m]).card:ℝ) - X / (m:ℝ)| ≤ 1 := by
  have h := Nat.Ico_filter_modEq_card 1 (X+1) hm v
  let a := ((1:ℚ)-v)/m
  let b := (((X:ℚ)+1)-v)/m
  have hab : a ≤ b := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [Nat.cast_nonneg (α:=ℚ) X]
  have hh : (((Ico 1 (X+1)).filter fun x => x ≡ v [MOD m]).card:ℤ) = ⌈b⌉ - ⌈a⌉ := by
    rw [h]
    push_cast
    exact max_eq_left (sub_nonneg.mpr (Int.ceil_mono hab))
  let t := ((Ico 1 (X+1)).filter fun x => x ≡ v [MOD m]).card
  have hh' : (t:ℚ) = (⌈b⌉:ℚ) - ⌈a⌉ := by exact_mod_cast hh
  have hb : b - a = X / (m:ℚ) := by
    dsimp [a,b]
    ring
  have hz : |(t:ℚ) - X / (m:ℚ)| ≤ 1 := by
    rw [hh', ← hb, abs_le]
    constructor <;> linarith [Int.le_ceil a, Int.le_ceil b, Int.ceil_lt_add_one a,Int.ceil_lt_add_one b]
  have hr := (Rat.cast_le (K := ℝ)).mpr hz
  push_cast at hr
  exact hr

lemma count_lcm (X q m : ℕ) (hm : 0 < m) (hc : Nat.Coprime q m) :
    |(((Ico 1 (X+1)).filter fun x => m ∣ q*x+1).card:ℝ) - X / (m:ℝ)| ≤ 1 := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let v := (-(q : ZMod m)⁻¹).val
  have hu := (ZMod.isUnit_iff_coprime q m).mpr hc
  have hv : (q : ZMod m) * v = -1 := by
    dsimp only [v]
    rw [ZMod.natCast_zmod_val,mul_neg,ZMod.mul_inv_of_unit _ hu]
  have h : (Ico 1 (X+1)).filter (fun x => m ∣ q*x+1) =
      (Ico 1 (X+1)).filter (fun x => x ≡ v [MOD m]) := by
    ext x
    rw [mem_filter,mem_filter,← ZMod.natCast_eq_natCast_iff,
      ← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
      ← eq_neg_iff_add_eq_zero, ← hv]
    exact and_congr_right fun _ => ⟨hu.mul_left_cancel, congrArg ((q : ZMod m) * ·)⟩
  rw [h]
  exact count_progression X m v hm

/-- Estimate the cost of a pair of terms after expanding the sieve square. -/
lemma one_pair (L X q r s : ℕ) (hp : q.Prime) (hL : L < q)
    (hr : r ∈ Icc 1 L) (hs : s ∈ Icc 1 L)
    (w : ℕ → ℝ) (hw : ∀ r ∈ Icc 1 L, |w r| ≤ (L:ℝ)^2) :
    (∑ x ∈ Ico 1 (X+1), (if r ∣ q*x+1 then w r else 0) *
                        (if s ∣ q*x+1 then w s else 0)) ≤
      X * (w r * w s / (r.lcm s : ℝ)) + (L:ℝ)^4 := by
  have ht : ∀ t ∈ Icc 1 L, q.Coprime t := by
    intro t h
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    exact hp.coprime_iff_not_dvd.mpr fun hd =>
      (not_lt_of_ge (Nat.le_of_dvd h1 hd)) (h2.trans_lt hL)
  have hc := (ht r hr).mul_right (ht s hs)
  have h := count_lcm X q (r.lcm s) (Nat.lcm_pos (mem_Icc.mp hr).1 (mem_Icc.mp hs).1)
    (Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul _ _) hc)
  have hu : |w r * w s| ≤ (L:ℝ)^4 := by
    rw [abs_mul]
    exact (mul_le_mul (hw r hr) (hw s hs) (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  let V := (Ico 1 (X+1)).filter fun x => r.lcm s ∣ q*x+1
  have h' : ((V.card:ℝ)-X/(r.lcm s:ℝ)) * (w r * w s) ≤ (L:ℝ)^4 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul h hu (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  calc
    _ = ∑ _x ∈ V, w r * w s := by
      dsimp only [V]
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hr' : r ∣ q*x+1 <;> by_cases hs' : s ∣ q*x+1 <;> simp [Nat.lcm_dvd_iff,hr',hs']
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      simp only [div_eq_mul_inv] at h' ⊢
      linarith only [h']

lemma majorize (L X q : ℕ) (hL : L < q) (hl : 1 ≤ L)
    (w : ℕ → ℝ) :
    ((((Ico 1 (X+1)).filter fun x => (q*x+1).Prime).card : ℝ) * (w 1)^2) ≤
      (∑ r ∈ Icc 1 L, ∑ s ∈ Icc 1 L, ∑ x ∈ Ico 1 (X+1),
        (if r ∣ q*x+1 then w r else 0) * (if s ∣ q*x+1 then w s else 0)) := by
  let I := Icc 1 L
  let J := Ico 1 (X+1)
  let f := fun r x => if r ∣ q*x+1 then w r else 0
  let V := J.filter fun x => (q*x+1).Prime
  calc
    _ = ∑ _x ∈ V, (w 1)^2 := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ x ∈ V, (∑ r ∈ I, f r x)^2 := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨hx,hpr⟩ := mem_filter.mp hx
      have he : ∑ r ∈ I, f r x = w 1 := by
        rw [sum_eq_single 1]
        · simp [f]
        · intro r hr hn
          have hx1 := (mem_Ico.mp hx).1
          have hxr : r < q*x+1 := by
            have h := Nat.mul_le_mul_left q hx1
            have := (mem_Icc.mp hr).2
            omega
          exact if_neg (fun h => hxr.ne ((hpr.eq_one_or_self_of_dvd r h).resolve_left hn))
        · exact fun h => (h (mem_Icc.mpr ⟨le_rfl,hl⟩)).elim
      rw [he]
    _ ≤ ∑ x ∈ J, (∑ r ∈ I, f r x)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ = _ := by
      calc
        _ = ∑ x ∈ J, ∑ r ∈ I, ∑ s ∈ I, f r x * f s x := by
          apply sum_congr rfl
          intro x _
          rw [sq,Finset.sum_mul]
          simp only [Finset.mul_sum]
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro r _
          exact sum_comm

/-- Möbius inversion on the interval of divisors between d and t. -/
lemma divisor_sum (L d t : ℕ) (ht : t ∈ Icc 1 L) :
    (∑ r ∈ Icc 1 L, if d ∣ r ∧ r ∣ t then (moebius (t/r) : ℝ) else 0) =
      if t = d then 1 else 0 := by
  have ht' : 0 < t := (mem_Icc.mp ht).1
  by_cases hd : d ∣ t
  · have hx : 0 < t/d := Nat.div_pos (Nat.le_of_dvd ht' hd) (Nat.pos_of_dvd_of_pos hd ht')
    have he : (∑ r ∈ Icc 1 L, if d ∣ r ∧ r ∣ t then (moebius (t/r) : ℝ) else 0) =
        ∑ k ∈ (t/d).divisors, (moebius k : ℝ) := by
      rw [← sum_filter]
      refine sum_bij (fun r _ => t/r) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r hr
        obtain ⟨_,hdr,hrt⟩ := mem_filter.mp hr
        refine Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hd).mpr ?_,hx.ne'⟩
        exact (mul_dvd_mul_right hdr _).trans (Nat.mul_div_cancel' hrt).dvd
      · intro r hr s hs he
        have hr' := (mem_filter.mp hr).2.2
        have hs' := (mem_filter.mp hs).2.2
        exact (Nat.div_div_self hr' ht'.ne').symm.trans
          ((congrArg (t / ·) he).trans (Nat.div_div_self hs' ht'.ne'))
      · intro k hk
        have hkd := (Nat.mem_divisors.mp hk).1
        have hkt := hkd.trans (Nat.div_dvd_of_dvd hd)
        have hkpos := Nat.pos_of_dvd_of_pos hkt ht'
        have htk := Nat.div_pos (Nat.le_of_dvd ht' hkt) hkpos
        refine ⟨t/k,mem_filter.mpr ⟨mem_Icc.mpr ⟨htk,
          (Nat.div_le_self t k).trans (mem_Icc.mp ht).2⟩,?_,Nat.div_dvd_of_dvd hkt⟩,
          Nat.div_div_self hkt ht'.ne'⟩
        rw [Nat.dvd_div_iff_mul_dvd hkt,mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hd).mp hkd
    rw [he,← Int.cast_sum,← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
    have hiff : t/d = 1 ↔ t = d := by
      constructor
      · intro h1
        simpa [h1] using (Nat.div_mul_cancel hd).symm
      · rintro rfl
        exact Nat.div_self ht'
    simp [hiff]
  · have hh : t ≠ d := fun e => hd (e.symm ▸ dvd_refl d)
    rw [if_neg hh]
    exact sum_eq_zero fun r _ => if_neg (fun h => hd (h.1.trans h.2))

/-- Choose the weights so their divisor sums are the prescribed diagonal coordinates. -/
lemma choose_weights (L : ℕ) :
    ∃ w : ℕ → ℝ,
      (∀ r ∈ Icc 1 L, |w r| ≤ (L:ℝ)^2) ∧
      w 1 = ∑ d ∈ Icc 1 L, (moebius d:ℝ)^2 / d ∧
      ∀ d ∈ Icc 1 L, (∑ r ∈ Icc 1 L, if d ∣ r then w r / r else 0) =
        (moebius d:ℝ) / d := by
  let I := Icc 1 L
  let a := fun t : ℕ => (moebius t : ℝ) / t
  let f := fun r t : ℕ => if r ∣ t then (moebius (t/r):ℝ) * a t else 0
  let w := fun r : ℕ => (r:ℝ) * ∑ t ∈ I, f r t
  refine ⟨w,?_,?_,?_⟩
  · intro r hr
    have hμ : ∀ d : ℕ, |(moebius d : ℝ)| ≤ 1 := by
      intro d
      exact_mod_cast (abs_moebius_le_one (n:=d))
    have h : |∑ t ∈ I, f r t| ≤ (L:ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _t ∈ I, (1:ℝ) := by
          apply sum_le_sum
          intro t ht
          dsimp [f]
          split
          · rw [abs_mul]
            have ht1 : 1 ≤ (t:ℝ) := by exact_mod_cast (mem_Icc.mp ht).1
            have ha : |a t| ≤ 1 := by
              rw [show a t = (moebius t:ℝ) / t from rfl, abs_div,
                show |(t:ℝ)| = t from abs_of_nonneg (Nat.cast_nonneg t)]
              exact (div_le_one (by linarith : 0 < (t:ℝ))).mpr ((hμ t).trans ht1)
            exact (mul_le_mul (hμ _) ha (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
          · norm_num
        _ = _ := by simp [I,Nat.card_Icc]
    dsimp only [w]
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg r),sq]
    exact mul_le_mul (by exact_mod_cast (mem_Icc.mp hr).2) h (abs_nonneg _) (by positivity)
  · dsimp only [w]
    rw [Nat.cast_one,one_mul]
    apply Finset.sum_congr rfl
    intro t _
    simp only [f,one_dvd,if_true,Nat.div_one,a]
    ring
  intro d hd
  have he : (∑ r ∈ I, if d ∣ r then w r / r else 0) =
      ∑ r ∈ I, ∑ t ∈ I, ((if d ∣ r ∧ r ∣ t then (moebius (t/r) : ℝ) else 0) * a t) := by
    apply sum_congr rfl
    intro r hr
    have hp : (r:ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by have := (mem_Icc.mp hr).1; omega)
    by_cases h : d ∣ r
    · rw [if_pos h, show w r = (r:ℝ) * ∑ t ∈ I, f r t from rfl,mul_div_cancel_left₀ _ hp]
      apply sum_congr rfl
      intro t ht
      simp [h,f,ite_mul]
    simp [h]
  rw [he,Finset.sum_comm]
  calc
    _ = ∑ t ∈ I, (if t = d then a t else 0) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [← Finset.sum_mul, divisor_sum L d t ht]
      split <;> simp
    _ = _ := by simp only [a, Finset.sum_ite_eq', if_pos (show d ∈ I from hd)]

/-- Use the totient sum for the gcd to separate the two indices. -/
lemma divisors_lcm (L r s : ℕ) (hr : r ∈ Icc 1 L) (hs : s ∈ Icc 1 L)
    (w : ℕ → ℝ) :
    w r * w s / (r.lcm s : ℝ) =
      ∑ d ∈ Icc 1 L, (d.totient : ℝ) * (if d ∣ r then w r / r else 0) *
        (if d ∣ s then w s / s else 0) := by
  have hrp : 0 < r := (mem_Icc.mp hr).1
  have hsp : 0 < s := (mem_Icc.mp hs).1
  have hg := Nat.gcd_pos_of_pos_left s hrp
  have hd : (Icc 1 L).filter (fun d => d ∣ r ∧ d ∣ s) = (r.gcd s).divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors,Nat.dvd_gcd_iff]
    constructor
    · exact fun h => ⟨h.2,hg.ne'⟩
    intro h
    exact ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.1.1 hrp,
      (Nat.le_of_dvd hrp h.1.1).trans (mem_Icc.mp hr).2⟩,h.1⟩
  have H : (∑ d ∈ (Icc 1 L).filter (fun d => d ∣ r ∧ d ∣ s), (d.totient : ℝ)) =
      (r.gcd s : ℝ) := by rw [hd]; exact_mod_cast Nat.sum_totient (r.gcd s)
  have ht : ((r.gcd s):ℝ) * r.lcm s = (r:ℝ) * s := by exact_mod_cast Nat.gcd_mul_lcm r s
  have hl : (0:ℝ) < r.lcm s := by exact_mod_cast Nat.lcm_pos hrp hsp
  calc
    _ = (r.gcd s : ℝ) * (w r / r) * (w s / s) := by
      field_simp
      linear_combination - (w r * w s) * ht
    _ = _ := by
      rw [← H,Finset.sum_filter,sum_mul,sum_mul]
      apply sum_congr rfl
      intro d _
      by_cases h₁ : d ∣ r <;> by_cases h₂ : d ∣ s <;> simp [h₁,h₂]

lemma quadratic_bound (L : ℕ) (w : ℕ → ℝ)
    (hw : ∀ d ∈ Icc 1 L, (∑ r ∈ Icc 1 L, if d ∣ r then w r / r else 0) =
        (moebius d:ℝ) / d) :
    (∑ r ∈ Icc 1 L, ∑ s ∈ Icc 1 L, w r * w s / (r.lcm s:ℝ)) ≤
      ∑ d ∈ Icc 1 L, (moebius d:ℝ)^2 / d := by
  let I := Icc 1 L
  let f := fun d r : ℕ => if d ∣ r then w r / r else 0
  calc
    _ = ∑ r ∈ I, ∑ d ∈ I, ∑ s ∈ I, (d.totient:ℝ) * f d r * f d s := by
      apply sum_congr rfl
      intro r hr
      rw [Finset.sum_comm (s:=I) (t:=I) (f:=fun d s => (d.totient:ℝ) * f d r * f d s)]
      exact sum_congr rfl fun s hs => divisors_lcm L r s hr hs w
    _ = ∑ d ∈ I, (d.totient:ℝ) * ((moebius d:ℝ)/d)^2 := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← hw d hd,sq,← mul_assoc,Finset.mul_sum]
      simp only [f,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1)
      have ht : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
      refine (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans_eq ?_
      field_simp

lemma reciprocals (L : ℕ) :
    (∑ b ∈ Icc 1 L, 1 / (b:ℝ)^2) ≤ 2 - 1/(L:ℝ) := by
  induction L with
  | zero => norm_num
  | succ n ih =>
    have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext b; simp; omega
    rw [h,sum_insert (by simp)]
    by_cases hn : n = 0
    · subst n; norm_num
    have hp : 0 < (n:ℝ) := by positivity
    have ht : 1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ)-1/(n+1:ℝ) := by
      field_simp
      linarith
    push_cast
    linarith

/-- Writing every integer as a square times a squarefree part gives a harmonic lower bound. -/
lemma mass_lower (L : ℕ) (hL : 1 ≤ L) :
    let S := ∑ d ∈ Icc 1 L, (moebius d:ℝ)^2 / d
    1 ≤ S ∧ Real.log (L:ℝ) ≤ 2 * S := by
  let I := Icc 1 L
  let w := fun a : ℕ => (moebius a:ℝ)^2 / a
  let A := I.filter Squarefree
  let g := fun t : ℕ × ℕ => t.1^2 * t.2
  have hp : ∀ n ∈ I, 0 < n := fun n h => (mem_Icc.mp h).1
  have hS : 1 ≤ ∑ d ∈ I, w d := by
    have h := single_le_sum (s := I) (f:=w) (fun i _ => by dsimp [w]; positivity)
      (show 1 ∈ I by simp [I,hL])
    simpa [w] using h
  refine ⟨hS,?_⟩
  have hsub : I ⊆ (I ×ˢ A).image g := by
    intro n hn
    obtain ⟨a,b,hab,hs⟩ := Nat.sq_mul_squarefree_of_pos' (hp n hn)
    have hle : n ≤ L := (mem_Icc.mp hn).2
    have ha : a+1 ≤ n := Nat.le_of_dvd (hp n hn) (hab ▸ dvd_mul_left _ _)
    have hb : b+1 ≤ n := Nat.le_of_dvd (hp n hn) (by
      rw [← hab]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
    exact mem_image.mpr ⟨(b+1,a+1),mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,hb.trans hle⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,ha.trans hle⟩,hs⟩⟩,hab⟩
  have h₁ : Real.log (L:ℝ) ≤ ∑ n ∈ I, 1/(n:ℝ) := by
    have h := log_add_one_le_harmonic L
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simp only [one_div]
    apply le_trans _ h
    exact Real.log_le_log (by positivity) (by linarith)
  have hA : ∑ a ∈ A, w a ≤ ∑ a ∈ I, w a :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by dsimp [w]; positivity
  change Real.log (L:ℝ) ≤ 2 * ∑ a ∈ I, w a
  calc
    _ ≤ ∑ n ∈ (I ×ˢ A).image g, 1/(n:ℝ) :=
      h₁.trans (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity))
    _ ≤ ∑ t ∈ I ×ˢ A, 1 / (g t : ℝ) := sum_image_le_of_nonneg (by intros; positivity)
    _ = (∑ b ∈ I, 1 / (b:ℝ)^2) * ∑ a ∈ A, w a := by
      rw [sum_product,sum_mul]
      apply sum_congr rfl
      intro b hb
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      have hm : (moebius a : ℝ)^2 = 1 := by
        exact_mod_cast moebius_sq_eq_one_of_squarefree (mem_filter.mp ha).2
      simp only [w,g,hm,Nat.cast_mul,Nat.cast_pow]
      ring
    _ ≤ _ := mul_le_mul ((reciprocals L).trans (sub_le_self _ (by positivity))) hA
      (by dsimp [w]; positivity) (by norm_num)

/-- Apply the square and sum the pairwise errors. The level L is below the prime modulus. -/
lemma progression_limit (L X q : ℕ) (hp : q.Prime) (hL : L < q) (hl : 1 ≤ L) :
    ((((Ico 1 (X+1)).filter fun x => (q*x+1).Prime).card : ℝ) * Real.log L) ≤
      2 * ((X:ℝ) + (L:ℝ)^6) := by
  obtain ⟨w,hw,h1,hw'⟩ := choose_weights L
  let S := ∑ d ∈ Icc 1 L, (moebius d:ℝ)^2 / d
  let B := ((Ico 1 (X+1)).filter fun x => (q*x+1).Prime).card
  have hmass : 1 ≤ S ∧ Real.log (L:ℝ) ≤ 2*S := mass_lower L hl
  have hpos : 0 < S := lt_of_lt_of_le zero_lt_one hmass.1
  have hu : (B:ℝ) * S^2 ≤ X * S + (L:ℝ)^6 := by
    have h := majorize L X q hL hl w
    rw [h1] at h
    refine le_trans h ?_
    calc
      _ ≤ ∑ r ∈ Icc 1 L, ∑ s ∈ Icc 1 L,
          (X * (w r * w s / (r.lcm s : ℝ)) + (L:ℝ)^4) :=
        sum_le_sum fun r hr => sum_le_sum fun s hs => one_pair L X q r s hp hL hr hs w hw
      _ = X * (∑ r ∈ Icc 1 L, ∑ s ∈ Icc 1 L, w r * w s / (r.lcm s : ℝ)) +
          (L:ℝ)^6 := by
        simp only [sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,
          Nat.card_Icc,Nat.add_sub_cancel]
        ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (quadratic_bound L w hw')
        (Nat.cast_nonneg X)) _
  have hb : (B:ℝ) * S ≤ X + (L:ℝ)^6 := by
    apply le_of_mul_le_mul_right _ hpos
    linarith only [hu,mul_le_mul_of_nonneg_left hmass.1 (by positivity : 0 ≤ (L:ℝ)^6)]
  change (B:ℝ) * Real.log L ≤ _
  linarith only [hb,mul_le_mul_of_nonneg_left hmass.2 (Nat.cast_nonneg B)]

lemma progression_card (N q : ℕ) (hp : q.Prime) :
    ((range (N+1)).filter fun p => p.Prime ∧ q ∣ p-1).card ≤
      ((Ico 1 (N/q+1)).filter fun x => (q*x+1).Prime).card := by
  have h : ∀ p ∈ ((range (N+1)).filter fun p => p.Prime ∧ q ∣ p-1),
      q*((p-1)/q)+1 = p := by
    intro p h
    obtain ⟨_,hpr,hd⟩ := mem_filter.mp h
    rw [Nat.mul_div_cancel' hd,Nat.sub_add_cancel hpr.pos]
  apply card_le_card_of_injOn (fun p => (p-1)/q)
  · intro p ha
    have he := h p ha
    obtain ⟨hr,hpr,hd⟩ := mem_filter.mp ha
    have ht := hpr.one_lt
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd)
      hp.pos,?_⟩,he.symm ▸ hpr⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right
      ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hr))))
  · intro p ha p' ha' he
    exact (h p ha).symm.trans ((congrArg (fun x => q*x+1) he).trans (h p' ha'))

/-- In the central band take L = 2^(j/32). Its sixth power is cheap even after multiplying by q. -/
lemma useful_progression (N q j : ℕ) (hp : q.Prime) (hj : 64 ≤ j)
    (hl : 2^(j-j.sqrt) ≤ q) (hu : q < 2^(j+j.sqrt))
    (hπ : N ≤ 8*j*N.primeCounting) (hN : 4^j ≤ N)
    (he : 32*((j.sqrt+1)*(j.sqrt+1)) ≤ 4^j.sqrt) :
    (((range (N+1)).filter fun p => p.Prime ∧ q ∣ p-1).card:ℝ) ≤
      4096 * N.primeCounting / q := by
  let L := 2^(j/32)
  have hk : 8 ≤ j.sqrt := Nat.le_sqrt.mpr hj
  have hs := Nat.sqrt_le j
  have ha : j/32 < j-j.sqrt := by
    have : 8*j.sqrt ≤ j := by nlinarith
    omega
  have hL : 1 ≤ L := Nat.one_le_pow _ _ (by decide)
  have hq : L < q := (Nat.pow_lt_pow_right (by decide : 1 < 2) ha).trans_le hl
  have hE : q * L^6 * (8*j) ≤ N := by
    have hj' : 8*j ≤ 4^j.sqrt := by
      have hh : j < (j.sqrt+1)*(j.sqrt+1) := Nat.lt_succ_sqrt j
      omega
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right (L^6) hu.le) hj') ?_
    apply le_trans _ hN
    dsimp only [L]
    rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have : 8*j.sqrt ≤ j := by nlinarith
    omega
  have hlog : (j:ℝ) ≤ 128 * Real.log L := by
    dsimp only [L]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hj' : (j:ℝ) ≤ 64 * (↑(j/32:ℕ):ℝ) :=
      by exact_mod_cast (show j ≤ 64*(j/32) by omega)
    linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (α:=ℝ) (j/32))]
  let A := ((range (N+1)).filter fun p => p.Prime ∧ q ∣ p-1).card
  have hB : (A:ℝ) * Real.log L ≤ 2 * ((↑(N/q:ℕ):ℝ) + (L:ℝ)^6) := by
    refine (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg L)).trans
      (progression_limit L (N/q) q hp hq hL)
    exact_mod_cast progression_card N q hp
  have h0 : (q:ℝ)*(↑(N/q:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.mul_div_le N q
  have h1 : (q:ℝ)*(L:ℝ)^6 ≤ (N:ℝ) := by
    exact_mod_cast (Nat.le_trans (Nat.le_mul_of_pos_right (q*L^6)
      (by omega : 0<8*j)) hE)
  have h2 : (N:ℝ) ≤ 8*j*(N.primeCounting:ℝ) := by exact_mod_cast hπ
  have hr : 0 < (q:ℝ) := by exact_mod_cast hp.pos
  have h3 : 0 < (j:ℝ) := by positivity
  change (A:ℝ) ≤ _
  apply (le_div_iff₀ hr).mpr
  apply le_of_mul_le_mul_right _ h3
  linarith only [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (A:ℝ) * q),
    mul_le_mul_of_nonneg_left hB hr.le,h0,h1,h2,Nat.cast_nonneg (α:=ℝ) N]

/-- Chebyshev's theta bound controls the reciprocal mass in each dyadic interval. -/
lemma dyadic (i : ℕ) (S : Finset ℕ)
    (h : ∀ q ∈ S, q.Prime ∧ 2^i ≤ q ∧ q < 2^(i+1)) :
    (i : ℝ) * (∑ q ∈ S, 1 / (q : ℝ)) ≤ 4 := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hsum : (∑ q ∈ S, Real.log (q : ℝ)) ≤ Real.log 4 * (↑(2^(i+1) : ℕ) : ℝ) := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _))
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      exact Nat.mem_primesLE.mpr ⟨(h q hq).2.2.le,(h q hq).1⟩
    exact fun q _ _ => Real.log_natCast_nonneg q
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^i * Real.log 2 by positivity)
  calc
    _ = ∑ q ∈ S, ((2:ℝ)^i * Real.log 2) * (i * (1 / (q : ℝ))) := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
    _ ≤ ∑ q ∈ S, Real.log (q : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      have hq2 : (2:ℝ)^i ≤ (q : ℝ) := by exact_mod_cast (h q hq).2.1
      have hp : 0 < (q : ℝ) := lt_of_lt_of_le (by positivity) hq2
      calc
        _ = ((2:ℝ)^i / q) * Real.log ((2:ℝ)^i) := by rw [Real.log_pow]; ring
        _ ≤ Real.log ((2:ℝ)^i) := mul_le_of_le_one_left
          (by rw [Real.log_pow]; positivity) ((div_le_one hp).mpr hq2)
        _ ≤ _ := Real.log_le_log (by positivity) hq2
    _ ≤ _ := by
      refine hsum.trans ?_
      push_cast
      rw [show Real.log 4 = 2 * Real.log 2 by
        rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]; norm_num, pow_succ]
      exact le_of_eq (by ring)

/-- The window consists of 2k such intervals with j at least k squared. -/
lemma middle (j k : ℕ) (hk : 2 ≤ k) (hj : k*k ≤ j) (Q : Finset ℕ)
    (hq : ∀ q ∈ Q, q.Prime ∧ 2^(j-k) ≤ q ∧ q < 2^(j+k)) :
    (∑ q ∈ Q, 1 / (q : ℝ)) ≤ 16 / (k : ℝ) := by
  have hjk : k ≤ j := by nlinarith
  have hm : ∀ q ∈ Q, Nat.log 2 q ∈ Ico (j-k) (j+k) := by
    intro q h
    obtain ⟨hp, hlo, hhi⟩ := hq q h
    refine mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by decide) hlo, ?_⟩
    exact lt_of_not_ge (fun hc => hhi.not_ge ((Nat.le_log_iff_pow_le
      (by decide : 1 < 2) hp.ne_zero).mp hc))
  have h : ((j-k : ℕ) : ℝ) * (∑ q ∈ Q, 1 / (q : ℝ)) ≤ 8 * (k : ℝ) := by
    rw [← sum_fiberwise_of_maps_to hm, Finset.mul_sum]
    calc
      _ ≤ ∑ _i ∈ Ico (j-k) (j+k), (4:ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        apply le_trans (mul_le_mul_of_nonneg_right
          (show ((j-k : ℕ) : ℝ) ≤ i by exact_mod_cast (mem_Ico.mp hi).1)
          (by positivity))
        apply dyadic
        intro q h
        obtain ⟨hQ,hlog⟩ := mem_filter.mp h
        have hp := (hq q hQ).1
        rw [← hlog]
        exact ⟨hp,Nat.pow_log_le_self 2 hp.ne_zero,Nat.lt_pow_succ_log_self (by decide) q⟩
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show j+k-(j-k)=2*k by omega]
        push_cast
        ring
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hj' : (k:ℝ) * k ≤ 2 * (↑(j-k : ℕ) : ℝ) := by
    exact_mod_cast (show k*k ≤ 2*(j-k) by nlinarith [Nat.sub_add_cancel hjk])
  apply (le_div_iff₀ hk').mpr
  apply le_of_mul_le_mul_left _ hk'
  have hnn : 0 ≤ ∑ q ∈ Q, 1 / (q : ℝ) := by positivity
  linarith [mul_le_mul_of_nonneg_right hj' hnn]

lemma square_tail (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : Finset ℕ, ∀ Q : Finset ℕ, Disjoint Q T →
      ∑ q ∈ Q, 1 / (q:ℝ)^2 ≤ δ := by
  let f := fun q : ℕ => 1 / (q:ℝ)^2
  have hs : Summable f := by
    simpa only [f, one_div] using (Real.summable_nat_pow_inv.mpr (by decide : 1<2))
  have ht : Tendsto (fun T : Finset ℕ => ∑ q ∈ T, f q) atTop (𝓝 (∑' q, f q)) :=
    hs.hasSum
  obtain ⟨T,hT⟩ := (ht.eventually_const_lt (show (∑' q, f q) - δ < ∑' q, f q by linarith)).exists
  refine ⟨T,fun Q hd => ?_⟩
  have h := hs.sum_le_tsum (Q ∪ T) (fun i _ => by dsimp [f]; positivity)
  rw [sum_union hd] at h
  change ∑ q ∈ Q, f q ≤ δ
  change (∑' q, f q) - δ < ∑ q ∈ T, f q at hT
  linarith

lemma small_error (j k : ℕ) (hk : 1 ≤ k) (hj : k ≤ j)
    (hu : j < (k+1)*(k+1)) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q < 2^(j-k)) :
    (Q.card:ℝ) * (((j:ℝ)+1)^3 / 2^j) ≤ 64*((k:ℝ)^6 / 2^k) := by
  have hq : Q.card ≤ 2^(j-k) := by
    simpa only [card_range] using card_le_card
      (show Q ⊆ range (2^(j-k)) from fun q h => mem_range.mpr (hQ q h))
  have hq' : (Q.card:ℝ)* 2^k ≤ (2:ℝ)^j := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (Q.card : ℝ) ≤ (2:ℝ)^(j-k) by exact_mod_cast hq) (by positivity))
    rw [← pow_add,Nat.sub_add_cancel hj]
  have hr : (j:ℝ)+1 ≤ 4 * (k:ℝ)^2 := by
    exact_mod_cast (show j+1 ≤ 4*k^2 by nlinarith)
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (Q.card * (2:ℝ)^k) * ((j:ℝ)+1)^3 := by ring
    _ ≤ (2:ℝ)^j * (4*(k:ℝ)^2)^3 :=
      mul_le_mul hq' (pow_le_pow_left₀ (by positivity) hr 3) (by positivity) (by positivity)
    _ = _ := by ring

lemma union_bound (Q : Finset ℕ) (F : ℕ → Finset ℕ) (w : ℕ → ℝ) (c : ℝ)
    (h : ∀ q ∈ Q, ((F q).card : ℝ) ≤ c * w q) :
    ((Q.biUnion F).card : ℝ) ≤ c * ∑ q ∈ Q, w q := by
  rw [Finset.mul_sum]
  refine le_trans ?_ (sum_le_sum h)
  exact_mod_cast (Finset.card_biUnion_le (s := Q) (t := F))

/-- Sum the single-prime input over all remaining small primes. -/
lemma low_bound (Q : Finset ℕ) (F : ℕ → Finset ℕ) (N j k : ℕ) (c δ : ℝ)
    (hc : 0 ≤ c) (hx : 4^j ≤ N) (hk : 1 ≤ k) (hj : k ≤ j)
    (hu : j < (k+1)*(k+1))
    (hQ : ∀ q ∈ Q, q.Prime ∧ q < 2^(j-k))
    (h : ∀ q : ℕ, q.Prime → q^2 ≤ N → ((F q).card : ℝ) ≤ c *
      (1 / (q:ℝ)^2 + ((j:ℝ)+1)^3 / 2^j))
    (hs : ∑ q ∈ Q, 1 / (q:ℝ)^2 ≤ δ)
    (he : 64*((k:ℝ)^6 / 2^k) ≤ δ) :
    ((Q.biUnion F).card : ℝ) ≤ c * (δ + δ) := by
  refine (union_bound Q F (fun q => 1 / (q:ℝ)^2 + ((j:ℝ)+1)^3 / 2^j) c ?_).trans ?_
  · intro q hq
    obtain ⟨hp,hlt⟩ := hQ q hq
    apply h q hp
    have hqj := hlt.le.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le j k))
    apply le_trans (Nat.pow_le_pow_left hqj 2)
    rw [pow_right_comm]
    exact hx
  · apply mul_le_mul_of_nonneg_left _ hc
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    exact add_le_add hs ((small_error j k hk hj hu Q (fun q h => (hQ q h).2)).trans he)

lemma pi_lower (N j : ℕ) (hj : 1 ≤ j) (hx : N < 4^(j+1))
    (hp : 1 ≤ N.primeCounting) :
    N ≤ 8 * j * N.primeCounting := by
  have hn : 1 ≤ N := by
    by_contra! h
    have e : N = 0 := by omega
    rw [e] at hp
    exact (by decide : ¬ 1 ≤ Nat.primeCounting 0) hp
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hl : Real.log (N+1:ℝ) ≤ (2*(j:ℝ)+2) * Real.log 2 := by
    have hh : (N:ℝ)+1 ≤ (4:ℝ)^(j+1) := by exact_mod_cast hx
    refine (Real.log_le_log (by positivity) hh).trans_eq ?_
    rw [Real.log_pow,show Real.log 4 = 2 * Real.log 2 by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num]
    push_cast
    ring
  have hl' : Real.log (N:ℝ) ≤ (2*(j:ℝ)+2) * Real.log 2 :=
    (Real.log_le_log (by positivity) (by linarith : (N:ℝ) ≤ N+1)).trans hl
  have hp' := (Chebyshev.psi_ge N).trans (Chebyshev.psi_le_primeCounting_mul_log N)
  have h : (N:ℝ) ≤ ((N.primeCounting : ℝ)+1) * (2*(j:ℝ)+2) := by
    apply le_of_mul_le_mul_right _ h2
    linarith [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg N.primeCounting)]
  have ht : N ≤ (N.primeCounting + 1) * (2*j+2) := by exact_mod_cast h
  exact ht.trans ((Nat.mul_le_mul (show N.primeCounting+1 ≤ 2*N.primeCounting by omega)
    (show 2*j+2 ≤ 4*j by omega)).trans_eq (by ring))

lemma exp_dom (k : ℕ) (h : 6 ≤ k) : 32 * ((k+1)*(k+1)) ≤ 4^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

/-- When q is large, the exponent d = (p-1)/q is at most the square root of the prime count. -/
lemma large_cut (N j k q d : ℕ) (hk : 6 ≤ k)
    (hj : k*k ≤ j) (hj' : j < (k+1)*(k+1))
    (hx : N < 4^(j+1)) (hp : 1 ≤ N.primeCounting)
    (hq : 2^(j+k) ≤ q) (hd : d*q ≤ N) :
    d*d ≤ N.primeCounting := by
  have hl := pi_lower N j (by nlinarith) hx hp
  have hb : 32*j ≤ 4^k := (Nat.mul_le_mul_left 32 hj'.le).trans (exp_dom k hk)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 4^(j+k))
  calc
    d*d * 4^(j+k) = (d * 2^(j+k)) * (d * 2^(j+k)) := by
      rw [show (4:ℕ)=2^2 by decide,pow_right_comm]
      ring
    _ ≤ N*N := Nat.mul_self_le_mul_self ((Nat.mul_le_mul_left d hq).trans hd)
    _ ≤ 8 * j * N.primeCounting * 4^(j+1) := Nat.mul_le_mul hl hx.le
    _ = N.primeCounting * (4^j * (32*j)) := by rw [pow_succ]; ring
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)

lemma divisor {k p : ℕ} (hk : 0 < k) (hp : (3 : ZMod p)^k = 1) :
    p ∣ 3^k - 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  have hk' : 1 ≤ (3:ℕ)^k := (Nat.one_lt_pow hk.ne' (by decide : 1 < 3)).le
  rw [Nat.cast_sub hk', Nat.cast_pow]
  norm_num [hp]

/-- Each prime divides a factor of the same nonzero product. Compare products in base two. -/
lemma short_count (A : Finset ℕ) (m L : ℕ)
    (ha : ∀ p ∈ A, p.Prime ∧ 2 ^ m ≤ p ∧
      ∃ k : ℕ, 0 < k ∧ k ≤ L ∧ (3 : ZMod p)^k = 1) :
    m * A.card ≤ 2 * (L * L) := by
  let D := ∏ k ∈ Icc 1 L, (3^k - 1 : ℕ)
  have hD : 0 < D := by
    apply Finset.prod_pos
    intro k hk
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow (by have := (mem_Icc.mp hk).1; omega) (by decide))
  have hdvd : ∏ p ∈ A, p ∣ D := by
    apply Finset.prod_primes_dvd D (fun p hp => (ha p hp).1.prime)
    intro p hp
    obtain ⟨k, hk, hL, he⟩ := (ha p hp).2.2
    exact (divisor hk he).trans (Finset.dvd_prod_of_mem
      (fun i : ℕ => (3^i - 1 : ℕ)) (mem_Icc.mpr ⟨hk, hL⟩))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ (m * A.card) = ∏ _p ∈ A, (2 ^ m : ℕ) := by rw [prod_const,pow_mul]
    _ ≤ ∏ p ∈ A, p := Finset.prod_le_prod' (fun p hp => (ha p hp).2.1)
    _ ≤ D := Nat.le_of_dvd hD hdvd
    _ ≤ ∏ _k ∈ Icc 1 L, (4 ^ L : ℕ) := by
      apply Finset.prod_le_prod'
      intro k hk
      exact le_trans (Nat.sub_le _ _)
        ((Nat.pow_le_pow_right (by decide : 0 < 3) (mem_Icc.mp hk).2).trans
        (Nat.pow_le_pow_left (by decide : 3 ≤ 4) L))
    _ = 2 ^ (2 * (L * L)) := by
      rw [prod_const,Nat.card_Icc,Nat.add_sub_cancel,← pow_mul,pow_mul (2:ℕ) 2]
      rfl

lemma small_density (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
      (∀ p ∈ A, p.Prime ∧ ∃ k : ℕ, 0 < k ∧ k*k ≤ N.primeCounting ∧ (3 : ZMod p)^k = 1) →
      (A.card : ℝ) ≤ ε * (N.primeCounting : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / ε)
  have hm' : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hm'' : 4 < (m : ℝ) * ε := (div_lt_iff₀ he).mp hm
  have hpi : Tendsto (fun N : ℕ => (N.primeCounting : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  filter_upwards [hpi.eventually (eventually_ge_atTop ((2:ℝ)^(m+1) / ε))] with N hN
  intro A hA
  let B := A.filter (fun p => 2^m ≤ p)
  have hB : m * B.card ≤ 2 * N.primeCounting := by
    refine le_trans (short_count B m N.primeCounting.sqrt ?_)
      (Nat.mul_le_mul_left 2 (Nat.sqrt_le _))
    intro p hp
    obtain ⟨hp, hl⟩ := mem_filter.mp hp
    obtain ⟨hpr,k,hk,hs,hpow⟩ := hA p hp
    exact ⟨hpr,hl,k,hk,Nat.le_sqrt.mpr hs,hpow⟩
  have hu : A.card ≤ 2^m + B.card := by
    calc
      _ ≤ ((range (2^m)) ∪ B).card := by
        apply card_le_card
        intro p hp
        rcases lt_or_ge p (2^m) with h|h
        · exact mem_union.mpr (.inl (mem_range.mpr h))
        · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hp,h⟩))
      _ ≤ _ := by simpa only [card_range] using card_union_le (range (2^m)) B
  have hbr : (m : ℝ) * B.card ≤ 2 * (N.primeCounting : ℝ) := by exact_mod_cast hB
  have hb2 : (B.card : ℝ) ≤ ε * (N.primeCounting : ℝ) / 2 := by
    apply le_of_mul_le_mul_left _ hm'
    nlinarith [mul_le_mul_of_nonneg_right hm''.le (Nat.cast_nonneg (α := ℝ) N.primeCounting)]
  have hA' : (A.card : ℝ) ≤ (2:ℝ)^m + B.card := by exact_mod_cast hu
  have hn' := (div_le_iff₀ he).mp hN
  rw [pow_succ] at hn'
  linarith

/-- Uniformly discard the small, middle and large ranges outside a fixed finite set. -/
lemma discard (F : ℕ → ℕ → Finset ℕ)
    (hl : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, q.Prime → q^2 ≤ N →
      ((F N q).card : ℝ) ≤ C * N.primeCounting *
        (1 / (q:ℝ)^2 + ((Nat.log 4 N:ℝ)+1)^3 / 2^(Nat.log 4 N)))
    (ε : ℝ) (he : 0 < ε) :
    ∃ T : Finset ℕ, ∀ᶠ N : ℕ in atTop, ∀ X : Finset ℕ,
    (∀ p ∈ X, p.Prime ∧ p ≤ N ∧ ∃ q : ℕ, q.Prime ∧ q ∉ T ∧ q ∣ p-1 ∧
      (3 : ZMod p)^((p-1)/q) = 1 ∧ p ∈ F N q) →
      (X.card : ℝ) ≤ ε * N.primeCounting := by
  obtain ⟨C,hC,hF⟩ := hl
  let D : ℝ := 4096
  have hD : 0 < D := by norm_num [D]
  let δ := ε / (1+2*C+D)
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨T,hT⟩ := square_tail δ hd
  refine ⟨T,?_⟩
  have ht : Tendsto (fun N : ℕ => (Nat.log 4 N).sqrt) atTop atTop := by
    refine tendsto_atTop.mpr (fun b => ?_)
    filter_upwards [eventually_ge_atTop (4^(b*b))] with N hN
    exact Nat.le_sqrt.mpr (Nat.le_log_of_pow_le (by decide) hN)
  have h₁ : Tendsto (fun k : ℕ => 64*((k:ℝ)^6 / 2^k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt 6 (by norm_num : (1:ℝ) < 2)).const_mul 64
  have h₂ : Tendsto (fun k : ℕ => 16 / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 16
  filter_upwards [hF,small_density δ hd,ht.eventually (eventually_ge_atTop 8),
    ht.eventually (h₁.eventually_lt_const hd),ht.eventually (h₂.eventually_lt_const hd),
    Nat.tendsto_primeCounting.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1]
    with N hFN hshort hk hlow hmid hp hN
  intro X hX
  let j := Nat.log 4 N
  let k := j.sqrt
  let A := (range (2^(j-k))).filter fun q => q.Prime ∧ q ∉ T
  let B := (Ico (2^(j-k)) (2^(j+k))).filter Nat.Prime
  let Y := X.filter fun p => ∃ d : ℕ, 0 < d ∧ d*d ≤ N.primeCounting ∧ (3 : ZMod p)^d = 1
  have hj : k*k ≤ j := Nat.sqrt_le j
  have hu : j < (k+1)*(k+1) := Nat.lt_succ_sqrt j
  have hx : 4^j ≤ N := Nat.pow_log_le_self 4 (by omega)
  have hx' : N < 4^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  change 8 ≤ k at hk
  have hk6 : 6 ≤ k := by omega
  let G := fun q : ℕ => (range (N+1)).filter fun p => p.Prime ∧ q ∣ p-1
  have ha : ((A.biUnion (F N)).card : ℝ) ≤ C * N.primeCounting * (δ + δ) := by
    refine low_bound A (F N) N j k _ δ (by positivity) hx (by omega) (by nlinarith)
      hu ?_ hFN (hT A ?_) hlow.le
    · intro q hq
      obtain ⟨hq,hpr,_⟩ := mem_filter.mp hq
      exact ⟨hpr,mem_range.mp hq⟩
    · exact disjoint_left.mpr fun _ h => (mem_filter.mp h).2.2
  have hb : ((B.biUnion G).card : ℝ) ≤ D * N.primeCounting * δ := by
    refine (union_bound B G (fun q => 1 / (q:ℝ)) (D*N.primeCounting) ?_).trans
      (mul_le_mul_of_nonneg_left ((middle j k (by omega) hj B ?_).trans hmid.le) (by positivity))
    · intro q hq
      obtain ⟨hq,hpr⟩ := mem_filter.mp hq
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hq
      rw [← mul_div_assoc,mul_one]
      exact useful_progression N q j hpr (by nlinarith) hlo hhi
        (pi_lower N j (by nlinarith) hx' hp) hx (exp_dom k hk6)
    · intro q hq
      obtain ⟨hq,hpr⟩ := mem_filter.mp hq
      exact ⟨hpr,mem_Ico.mp hq⟩
  have hy : (Y.card : ℝ) ≤ δ * N.primeCounting := by
    apply hshort
    intro p h
    exact ⟨(hX p (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
  have sub : X ⊆ (A.biUnion (F N) ∪ B.biUnion G) ∪ Y := by
    intro p h
    obtain ⟨hpr,hpN,q,hq,hqt,hdiv,hpow,hf⟩ := hX p h
    rcases lt_or_ge q (2^(j-k)) with hlo|hlo
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl
        (mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_range.mpr hlo,hq,hqt⟩,hf⟩))))
    have hg : p ∈ G q := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpN),hpr,hdiv⟩
    rcases lt_or_ge q (2^(j+k)) with hm|hm
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr
        (mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo,hm⟩,hq⟩,hg⟩))))
    have heq := Nat.div_mul_cancel hdiv
    have hpos : 0 < p-1 := Nat.sub_pos_of_lt hpr.one_lt
    have hc := large_cut N j k q ((p-1)/q) hk6 hj hu hx' hp hm
      (heq.le.trans ((Nat.sub_le p 1).trans hpN))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨h,_,Nat.div_pos (Nat.le_of_dvd hpos hdiv)
      hq.pos,hc,hpow⟩))
  have hcard := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have heq : (1+2*C+D)*δ = ε := mul_div_cancel₀ ε (by positivity : 1+2*C+D ≠ 0)
  calc
    (X.card:ℝ) ≤ ((A.biUnion (F N)).card : ℝ) + ((B.biUnion G).card : ℝ) +
        (Y.card:ℝ) := by exact_mod_cast hcard
    _ ≤ _ := by linarith [congrArg (fun z : ℝ => z * N.primeCounting) heq]

lemma basic_prod : HasProd (fun q : Nat.Primes => 1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))
    (∏' q : Nat.Primes, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))) := by
  have hs := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective
    Nat.Primes.coe_nat_injective
  have hw : Summable (fun q : Nat.Primes => 1 / ((q : ℝ) * ((q : ℝ) - 1))) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (hs.mul_left 2)
    · intro q
      have h : (2 : ℝ) ≤ q := by exact_mod_cast q.property.two_le
      have : 0 < (q : ℝ) - 1 := by linarith
      positivity
    intro q
    have h : (2 : ℝ) ≤ q := by exact_mod_cast q.property.two_le
    have hp : 0 < (q : ℝ) := by linarith
    have hp' : 0 < (q : ℝ) - 1 := by linarith
    change 1 / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 2 * ((q : ℝ) ^ 2)⁻¹
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  apply Multipliable.hasProd
  simpa only [Pi.neg_apply, sub_eq_add_neg] using Real.multipliable_one_add_of_summable hw.neg

/-- At 3 the local surviving fraction is 2/3. Replacing 5/6 and including 1/2 gives 2/5. -/
lemma special_prod :
    Tendsto (fun S : Finset Nat.Primes => (1 / 2 : ℝ) *
      ∏ q ∈ S, (1 - if q.val = 3 then 1 / 3 else 1 / ((q : ℝ) * ((q : ℝ) - 1))))
      atTop (𝓝 ((2 / 5 : ℝ) * (∏' q : Nat.Primes, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1)))))) := by
  let a : Nat.Primes := ⟨3, by decide⟩
  let g := fun q : Nat.Primes => 1 - 1 / ((q : ℝ) * ((q : ℝ) - 1))
  let f := fun q : Nat.Primes => (1:ℝ) -
    (if q.val = 3 then 1 / 3 else 1 / ((q : ℝ) * ((q : ℝ) - 1)))
  have h : Tendsto (fun S : Finset Nat.Primes => S.prod g) atTop (𝓝 (∏' q, g q)) := basic_prod
  refine (h.const_mul (2 / 5 : ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop ({a} : Finset Nat.Primes)] with S hS
  have ha : a ∈ S := Finset.singleton_subset_iff.mp hS
  have hfg : (S.erase a).prod f = (S.erase a).prod g := by
    apply prod_congr rfl
    intro q hq
    have h3 : q.val ≠ 3 := fun e => (mem_erase.mp hq).1 (Subtype.ext e)
    simp only [f, if_neg h3, g]
  change 2 / 5 * S.prod g = 1 / 2 * S.prod f
  rw [← S.prod_erase_mul g ha, ← S.prod_erase_mul f ha, hfg]
  have hf : f a = 2/3 := by norm_num [a,f]
  have hg : g a = 5/6 := by norm_num [a,g]
  rw [hf,hg]
  ring

lemma residue (p : ℕ) (hp : p.Prime) (h : orderOf (3 : ZMod p) = p-1) :
    orderOf (27 : ZMod p) ≠ p-1 ↔ p % 3 = 1 := by
  rw [show (27 : ZMod p) = 3 ^ 3 by norm_num, orderOf_pow' _ (by decide), h, ne_eq,
    Nat.div_eq_self]
  have hp2 := hp.two_le
  by_cases h3 : 3 ∣ p-1
  · rw [Nat.gcd_eq_right h3]
    omega
  have hg : Nat.gcd (p-1) 3 = 1 :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm).gcd_eq_one
  rw [hg]
  omega

lemma witness (p : ℕ) (hp : p.Prime) (hr : p % 3 = 1) :
    orderOf (3 : ZMod p) = p - 1 ↔
      ∀ q : Nat.Primes, ¬(q.val ∣ p-1 ∧ (3 : ZMod p)^((p-1)/q.val) = 1) := by
  have hp2 := hp.two_le
  have hp1 : 0 < p-1 := by omega
  constructor
  · intro h q hq
    have d := orderOf_dvd_of_pow_eq_one hq.2
    rw [h] at d
    exact (Nat.div_lt_self hp1 q.property.one_lt).not_ge
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hp1 hq.1) q.property.pos) d)
  intro h
  have hn : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using hz)
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  have hd := ZMod.orderOf_dvd_card_sub_one hn
  by_contra hne
  have hx : (p-1) / orderOf (3 : ZMod p) ≠ 1 := by
    intro ht
    apply hne
    simpa [ht] using Nat.div_mul_cancel hd
  obtain ⟨q, hq, hdq⟩ := Nat.exists_prime_and_dvd hx
  have hprod := (Nat.dvd_div_iff_mul_dvd hd).mp hdq
  have hq1 : q ∣ p-1 := (dvd_mul_left q _).trans hprod
  apply h ⟨q,hq⟩
  refine ⟨hq1, orderOf_dvd_iff_pow_eq_one.mp ?_⟩
  apply (Nat.dvd_div_iff_mul_dvd hq1).mpr
  rwa [mul_comm]

/-- Induct on the excluded primes, retaining disjoint additional positive conditions. -/
lemma sieve_finite (U : ℕ → Prop) (B : Nat.Primes → ℕ → Prop) (w : Nat.Primes → ℝ)
    [DecidablePred U] [∀ q, DecidablePred (B q)]
    (h : ∀ T : Finset Nat.Primes, Tendsto (fun N : ℕ =>
      (((range (N+1)).filter fun p => U p ∧ ∀ q ∈ T, B q p).card : ℝ) / N.primeCounting)
      atTop (𝓝 ((1 / 2 : ℝ) * T.prod w)))
    (S T : Finset Nat.Primes) (hd : Disjoint S T) :
    Tendsto (fun N : ℕ =>
      (((range (N+1)).filter fun p => (U p ∧ ∀ q ∈ T, B q p) ∧ ∀ q ∈ S, ¬ B q p).card : ℝ) /
        N.primeCounting)
      atTop (𝓝 ((1 / 2 : ℝ) * T.prod w * ∏ q ∈ S, (1 - w q))) := by
  induction S using Finset.induction_on generalizing T with
  | empty => simpa using h T
  | @insert a S ha ih =>
    obtain ⟨hat, dst⟩ := disjoint_insert_left.mp hd
    have H := (ih T dst).sub (ih (insert a T) (disjoint_insert_right.mpr ⟨ha,dst⟩))
    rw [prod_insert ha]
    rw [prod_insert hat] at H
    rw [show 1 / 2 * T.prod w * ((1 - w a) * ∏ q ∈ S, (1 - w q)) =
      1 / 2 * T.prod w * (∏ q ∈ S, (1 - w q)) -
      1 / 2 * (w a * T.prod w) * (∏ q ∈ S, (1 - w q)) by ring]
    refine H.congr' (Eventually.of_forall fun N => ?_)
    dsimp
    rw [← sub_div]
    let R := (range (N+1)).filter fun p =>
      (U p ∧ ∀ q ∈ T, B q p) ∧ ∀ q ∈ S, ¬ B q p
    have H₁ : ((range (N+1)).filter fun p =>
        (U p ∧ ∀ q ∈ insert a T, B q p) ∧ ∀ q ∈ S, ¬B q p) =
        R.filter (B a) := by
      ext p
      simp only [R, mem_filter, Finset.forall_mem_insert]
      tauto
    have H₂ : ((range (N+1)).filter fun p =>
        (U p ∧ ∀ q ∈ T, B q p) ∧ ∀ q ∈ insert a S, ¬B q p) =
        (R.filter fun p => ¬ B a p) := by
      ext p
      simp only [R, mem_filter, Finset.forall_mem_insert]
      tauto
    rw [H₁,H₂]
    apply congrArg (fun z : ℝ => z / (N.primeCounting : ℝ))
    rw [sub_eq_iff_eq_add', eq_comm]
    exact_mod_cast card_filter_add_card_filter_not (s := R) (B a)

/-- Coprimality compresses a finite family of divisibility conditions into one power test. -/
lemma simultaneous (p : ℕ) (hp : p.Prime) (hr : p % 3 = 1) (T : Finset Nat.Primes) :
    (∀ q ∈ T, q.val ∣ p-1 ∧ (3 : ZMod p)^((p-1)/q.val) = 1) ↔
    (∏ q ∈ T, q.val) ∣ p-1 ∧ (3 : ZMod p)^((p-1)/(∏ q ∈ T, q.val)) = 1 := by
  have hn : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using hz)
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  have hd := ZMod.orderOf_dvd_card_sub_one hn
  let z := (p-1)/orderOf (3 : ZMod p)
  have h (d : ℕ) : (d ∣ p-1 ∧ (3 : ZMod p)^((p-1)/d) = 1) ↔ d ∣ z := by
    rw [← orderOf_dvd_iff_pow_eq_one,show z = (p-1)/orderOf (3 : ZMod p) from rfl,Nat.dvd_div_iff_mul_dvd hd,mul_comm (orderOf _)]
    exact ⟨fun h => (Nat.dvd_div_iff_mul_dvd h.1).mp h.2,fun h =>
      let hd' := (dvd_mul_right d _).trans h
      ⟨hd',(Nat.dvd_div_iff_mul_dvd hd').mpr h⟩⟩
  simp only [h]
  refine ⟨?_,fun h q hq => (Finset.dvd_prod_of_mem (fun q : Nat.Primes => q.val) hq).trans h⟩
  intro Hall
  have hp' : ∀ a ∈ T.image Subtype.val, Prime a := by
    intro a ha
    obtain ⟨q,_,rfl⟩ := mem_image.mp ha
    exact q.property.prime
  have hD : ∀ a ∈ T.image Subtype.val, a ∣ z := by
    intro a ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    exact Hall q hq
  have he := Finset.prod_primes_dvd z hp' hD
  have heq : (∏ n ∈ T.image Subtype.val, n) = ∏ q ∈ T, q.val := by
    apply Finset.prod_image (f := fun n : ℕ => n)
    exact Subtype.val_injective.injOn
  rw [← heq]
  exact he

lemma normalize (N j : ℕ) (hj : 1 ≤ j) (hN : 4 ≤ N) (hp : 1 ≤ N.primeCounting)
    (hx : 4^j ≤ N) (hx' : N < 4^(j+1)) :
    Real.sqrt N * (Real.log N)^2 ≤
      32 * (N.primeCounting:ℝ) * (((j:ℝ)+1)^3 / 2^j) := by
  have hπ : (N:ℝ) ≤ 8 * (j:ℝ) * N.primeCounting := by
    exact_mod_cast pi_lower N j hj hx' hp
  have hlog : Real.log N ≤ 2*((j:ℝ)+1) := by
    have h1 : (0:ℝ) < N := by positivity
    have h2 : (N:ℝ) ≤ (4:ℝ)^(j+1) := by exact_mod_cast hx'.le
    refine (Real.log_le_log h1 h2).trans ?_
    rw [Real.log_pow,show Real.log 4 = 2 * Real.log 2 by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num]
    push_cast
    have hu : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) j)]
  have hs : (2:ℝ)^j ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by positivity) (by positivity),pow_right_comm]
    exact_mod_cast (show ((2:ℕ)^2)^j ≤ N from hx)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ = Real.sqrt N * (2:ℝ)^j * (Real.log N)^2 := by ring
    _ ≤ (N:ℝ) * (2*((j:ℝ)+1))^2 := by
      apply mul_le_mul _ (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 2)
        (sq_nonneg _) (by positivity)
      exact (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt (by positivity))
    _ ≤ (8 * ((j:ℝ)+1) * N.primeCounting) * (2*((j:ℝ)+1))^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact hπ.trans (by linarith [Nat.cast_nonneg (α:=ℝ) N.primeCounting])
    _ = _ := by ring

/-- The very small primes and the top of the range need only counting. -/
lemma eligible_bound (N q : ℕ) (hq : q.Prime)
    (extreme : q ≤ 3 ∨ Real.sqrt N ≤ q * (Real.log N)^2) :
    (((range (N+1)).filter fun p => p.Prime ∧ q ∣ p-1 ∧
      (3 : ZMod p)^((p-1)/q) = 1).card : ℝ) ≤
      9 * ((N.primeCounting:ℝ) / (q:ℝ)^2 + Real.sqrt N * (Real.log N)^2) := by
  let A := (range (N+1)).filter fun p => p.Prime ∧ q ∣ p-1 ∧ (3 : ZMod p)^((p-1)/q) = 1
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have h₁ : 0 ≤ (N.primeCounting:ℝ) / (q:ℝ)^2 := by positivity
  have h₂ : 0 ≤ Real.sqrt N * (Real.log N)^2 := by positivity
  change (A.card:ℝ) ≤ _
  rcases extreme with h|h
  · have ha : A.card ≤ N.primeCounting := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      apply card_le_card
      intro p hm
      obtain ⟨hr,hp,_⟩ := mem_filter.mp hm
      exact Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ (mem_range.mp hr),hp⟩
    have ht : (q:ℝ)^2 ≤ 9 := by exact_mod_cast (show q^2 ≤ 9 by nlinarith)
    have hu : (N.primeCounting:ℝ) ≤ 9 * (N.primeCounting / (q:ℝ)^2) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring)
    exact le_trans (by exact_mod_cast ha : (A.card:ℝ) ≤ N.primeCounting) (by linarith)
  have ha : A.card ≤ N/q := by
    have hh : A ⊆ ((range (N+1)).filter fun p => p.Prime ∧ q ∣ p-1) :=
      fun p hh => mem_filter.mpr ⟨(mem_filter.mp hh).1,(mem_filter.mp hh).2.1,(mem_filter.mp hh).2.2.1⟩
    exact (card_le_card hh).trans ((progression_card N q hq).trans
      ((Finset.card_filter_le _ _).trans_eq (by simp [Nat.card_Ico])))
  have hc : (q:ℝ) * A.card ≤ (N:ℝ) :=
    by exact_mod_cast ((Nat.mul_le_mul_left q ha).trans (Nat.mul_div_le N q))
  have hh : (A.card:ℝ) ≤ Real.sqrt N * (Real.log N)^2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hc,mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg N),
      Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) N)]
  linarith

lemma extend_bound (h₂ : H2) :
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, q.Prime → q^2 ≤ N →
    (((range (N+1)).filter fun p => p.Prime ∧ q ∣ p-1 ∧
      (3 : ZMod p)^((p-1)/q) = 1).card : ℝ) ≤
      C * ((N.primeCounting:ℝ) / (q:ℝ)^2 + Real.sqrt N * (Real.log N)^2) := by
  obtain ⟨C,hC,hf⟩ := h₂
  refine ⟨C+9,by positivity,?_⟩
  filter_upwards [hf] with N hN
  intro q hq _
  by_cases h : q ≤ 3 ∨ Real.sqrt N ≤ (q:ℝ) * (Real.log N)^2
  · exact (eligible_bound N q hq h).trans
      (mul_le_mul_of_nonneg_right (by linarith : (9:ℝ) ≤ C+9) (by positivity))
  push Not at h
  exact (hN q hq h.1 h.2).trans
    (mul_le_mul_of_nonneg_right (by linarith : C ≤ C+9) (by positivity))

/-- Use a finite sieve containing the primes furnished by both tail estimates. -/
lemma limit_aux (h₁ : H1) (h₂ : H2) :
    Tendsto (fun N : ℕ => (count N : ℝ) / N.primeCounting)
      atTop (𝓝 ((2/5 : ℝ)*ArtinConstant)) := by
  let U := fun p : ℕ => p.Prime ∧ p % 3 = 1
  let B := fun (q : Nat.Primes) (p : ℕ) => q.val ∣ p-1 ∧ (3 : ZMod p)^((p-1)/q.val) = 1
  let w := fun q : Nat.Primes =>
    if q.val = 3 then (1/3:ℝ) else 1 / ((q : ℝ) * ((q : ℝ) - 1))
  let F := fun (N q : ℕ) => (range (N+1)).filter fun p =>
    p.Prime ∧ q ∣ p-1 ∧ (3 : ZMod p)^((p-1)/q) = 1
  let V := fun (S : Finset Nat.Primes) (N : ℕ) =>
    (range (N+1)).filter fun p => U p ∧ ∀ q ∈ S, ¬ B q p
  let D := fun S : Finset Nat.Primes => (1/2:ℝ) * ∏ q ∈ S, (1 - w q)
  have hd : Tendsto D atTop (𝓝 ((2/5 : ℝ)*ArtinConstant)) := special_prod
  have ht : ∀ S : Finset Nat.Primes, Tendsto
      (fun N => ((V S N).card:ℝ) / N.primeCounting) atTop (𝓝 (D S)) := by
    intro S
    let _ : DecidablePred U := fun p => by unfold U; infer_instance
    let _ : ∀ q, DecidablePred (B q) := fun q p => by unfold B; infer_instance
    have hint : ∀ T : Finset Nat.Primes, Tendsto (fun N : ℕ =>
        (((range (N+1)).filter fun p => U p ∧ ∀ q ∈ T, B q p).card : ℝ) / N.primeCounting)
        atTop (𝓝 ((1 / 2 : ℝ) * T.prod w)) := by
      intro T
      refine (h₁ T).congr' (Eventually.of_forall fun N => ?_)
      congr 3
      ext p
      simp only [mem_filter,U,B]
      exact and_congr_right fun _ => and_congr_right
        (fun h => (simultaneous p h.1 h.2 T).symm)
    have h := sieve_finite U B w hint S ∅ (disjoint_empty_right _)
    simpa [V,D,U,B] using h
  have charac : ∀ p, IsTerm p ↔ U p ∧ ∀ q, ¬ B q p := by
    intro p
    constructor
    · rintro ⟨hp,h,h'⟩
      have hr := (residue p hp h).mp h'
      exact ⟨⟨hp,hr⟩,(witness p hp hr).mp h⟩
    rintro ⟨⟨hp,hr⟩, hh⟩
    have h := (witness p hp hr).mpr hh
    exact ⟨hp,h,(residue p hp h).mpr hr⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε/4 := by positivity
  have hFn : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, q.Prime → q^2 ≤ N →
      ((F N q).card : ℝ) ≤ C * N.primeCounting *
        (1 / (q:ℝ)^2 + ((Nat.log 4 N:ℝ)+1)^3 / 2^(Nat.log 4 N)) := by
    obtain ⟨C,hC,hf⟩ := extend_bound h₂
    refine ⟨32*C,by positivity,?_⟩
    filter_upwards [hf,eventually_ge_atTop 4,Nat.tendsto_primeCounting.eventually
      (eventually_ge_atTop 1)] with N hN hx hp
    intro q hq hq'
    have ht := normalize N (Nat.log 4 N) (Nat.log_pos (by decide) hx) hx hp
      (Nat.pow_log_le_self 4 (by omega)) (Nat.lt_pow_succ_log_self (by decide) _)
    refine (hN q hq hq').trans ?_
    simp only [div_eq_mul_inv] at ht ⊢
    have hnn : 0 ≤ C * (N.primeCounting:ℝ) * ((q:ℝ)^2)⁻¹ := by positivity
    linarith only [mul_le_mul_of_nonneg_left ht hC.le,hnn]
  obtain ⟨T,hT⟩ := discard F hFn (ε/4) he'
  obtain ⟨S₀,hs⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hd (ε/4) he')
  let S := S₀ ∪ T.subtype Nat.Prime
  have hs' := hs S subset_union_left
  filter_upwards [hT,Metric.tendsto_nhds.mp (ht S) (ε/4) he',
    Nat.tendsto_primeCounting.eventually (eventually_ge_atTop 1)] with N hTN hV hpi
  let A := (range (N+1)).filter IsTerm
  have sub : A ⊆ V S N := by
    intro p hp
    obtain ⟨hr,h⟩ := mem_filter.mp hp
    obtain ⟨hu,hb⟩ := (charac p).mp h
    exact mem_filter.mpr ⟨hr,hu,fun q _ => hb q⟩
  have hmiss : (((V S N) \ A).card : ℝ) ≤ ε/4 * N.primeCounting := by
    apply hTN
    intro p hp
    obtain ⟨hmem,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hr,hu,hb⟩ := mem_filter.mp hmem
    have hbad : ¬ ∀ q, ¬B q p := fun hg =>
      hn (mem_filter.mpr ⟨hr,(charac p).mpr ⟨hu,hg⟩⟩)
    push Not at hbad
    obtain ⟨q,hq⟩ := hbad
    have hqt : q.val ∉ T := fun h => hb q (mem_union.mpr (.inr (mem_subtype.mpr h))) hq
    exact ⟨hu.1,Nat.le_of_lt_succ (mem_range.mp hr),q.val,q.property,hqt,hq.1,hq.2,
      mem_filter.mpr ⟨hr,hu.1,hq⟩⟩
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)] at hmiss
  have hp : 0 < (N.primeCounting:ℝ) := by exact_mod_cast hpi
  have hab : (count N:ℝ) / N.primeCounting ≤ ((V S N).card:ℝ) / N.primeCounting :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_le_card sub) hp.le
  have hba : ((V S N).card:ℝ) / N.primeCounting - (count N:ℝ) / N.primeCounting ≤ ε/4 := by
    rw [← sub_div]
    exact (div_le_iff₀ hp).mpr hmiss
  rw [Real.dist_eq,abs_lt] at hs' hV ⊢
  constructor <;> linarith

theorem main : H1 → H2 → OMA.R_oeis_a323594_R1.H2 := by
  intro h₁ h₂
  exact (limit_aux h₁ h₂).comp (tendsto_add_atTop_nat 8)

end OMA.R_oeis_a323594_R1_H2_R1
