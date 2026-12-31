import OMAStatements.S_oeis_a372212

/- Copyright 2026 The Formal Conjectures Authors and Wentao Li.
Adapted under the Apache License 2.0. See ATTRIBUTION_Li.txt and LICENSE_Li_Apache2.txt. -/

/-! The proof below replaces the coefficient estimates by a pairing
of indices. For a+b=7, split ai+bj=M according as i>j or i<j.
Subtracting the smaller index changes one weight to 7. The difference
of the two reciprocal products has a factor M. Multiplication by a
unit handles the diagonal squares. The exponential expansion and the
elementary divisibility lemmas follow the approach in A333715. -/

namespace Paired372212

open PowerSeries
/-! ### Part 1: Elementary `p`-adic divisibility on `ℚ` -/

/-- `pDiv p k q` means `q = p^k * a / b` for some `a : ℤ`, `b : ℕ` with `b ≠ 0` and `¬ (p ∣ b)`. -/
private def pDiv (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), b ≠ 0 ∧ ¬ (p ∣ b) ∧ q = (p : ℚ) ^ k * (a : ℚ) / (b : ℚ)

private lemma pDiv_zero (p k : ℕ) (hp : p.Prime) : pDiv p k 0 := by
  refine ⟨0, 1, one_ne_zero, ?_, by simp⟩
  exact mt Nat.dvd_one.mp hp.ne_one

private lemma pDiv_of_int (p : ℕ) (hp : p.Prime) (z : ℤ) : pDiv p 0 (z : ℚ) := by
  refine ⟨z, 1, one_ne_zero, ?_, by simp⟩
  exact mt Nat.dvd_one.mp hp.ne_one

private lemma pDiv_of_int_dvd (p k : ℕ) (hp : p.Prime) (z : ℤ) (h : (p : ℤ) ^ k ∣ z) :
    pDiv p k (z : ℚ) := by
  rcases h with ⟨a, rfl⟩
  refine ⟨a, 1, one_ne_zero, mt Nat.dvd_one.mp hp.ne_one, ?_⟩
  push_cast
  simp

private lemma pDiv_mono {p k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {q : ℚ} (hq : pDiv p k₂ q) :
    pDiv p k₁ q := by
  rcases hq with ⟨a, b, hb0, hpb, rfl⟩
  refine ⟨a * (p : ℤ) ^ (k₂ - k₁), b, hb0, hpb, ?_⟩
  push_cast
  have hpow : (p : ℚ) ^ k₂ = (p : ℚ) ^ k₁ * (p : ℚ) ^ (k₂ - k₁) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hpow]
  ring

private lemma pDiv_add {p k : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : pDiv p k q₁) (h₂ : pDiv p k q₂) : pDiv p k (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, hpb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hpb₂, rfl⟩
  refine ⟨a₁ * (b₂ : ℤ) + a₂ * (b₁ : ℤ), b₁ * b₂, mul_ne_zero hb₁ hb₂,
    fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂, ?_⟩
  have h1 : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁
  have h2 : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂
  push_cast
  field_simp

private lemma pDiv_sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (g : ι → ℚ)
    (hg : ∀ i ∈ s, pDiv p k (g i)) : pDiv p k (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using pDiv_zero p k hp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact pDiv_add hp (hg x (Finset.mem_insert_self x s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma pDiv_mul {p k₁ k₂ : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : pDiv p k₁ q₁) (h₂ : pDiv p k₂ q₂) : pDiv p (k₁ + k₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, hpb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hpb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂,
    fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂, ?_⟩
  push_cast
  rw [pow_add]
  ring

private lemma pDiv_pow {p k : ℕ} (hp : p.Prime) {q : ℚ} (hq : pDiv p k q) :
    ∀ j : ℕ, pDiv p (j * k) (q ^ j) := by
  intro j
  induction j with
  | zero =>
    simpa using pDiv_of_int p hp 1
  | succ j ih =>
    rw [pow_succ, Nat.succ_mul]
    exact pDiv_mul hp ih hq

private lemma pDiv_int_dvd {p k : ℕ} (hp : p.Prime) (z : ℤ) (hz : pDiv p k (z : ℚ)) :
    (p : ℤ) ^ k ∣ z := by
  rcases hz with ⟨a, b, hb0, hpb, heq⟩
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hq : (z : ℚ) * (b : ℚ) = (p : ℚ) ^ k * (a : ℚ) := by
    rw [heq]; field_simp
  have hz_eq : z * (b : ℤ) = (p : ℤ) ^ k * a := by exact_mod_cast hq
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have hc : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hpb
    have hc' : Nat.Coprime (p ^ k) b := hc.pow_left k
    exact_mod_cast hc'.isCoprime
  have hdvd : (p : ℤ) ^ k ∣ z * (b : ℤ) := ⟨a, hz_eq⟩
  exact hcop.dvd_of_dvd_mul_right hdvd

private lemma pDiv_div_nat {p k n : ℕ} (hp : p.Prime) (hn : n ≠ 0) {q : ℚ}
    (hq : pDiv p k q) (hv : padicValNat p n ≤ k) :
    pDiv p (k - padicValNat p n) (q / (n : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set s := padicValNat p n
  have hs_dvd : p ^ s ∣ n := pow_padicValNat_dvd
  rcases hs_dvd with ⟨u, hu⟩
  have hu0 : u ≠ 0 := by
    intro h; rw [h, mul_zero] at hu; exact hn hu
  have hpu : ¬ (p ∣ u) := by
    intro hdiv
    rcases hdiv with ⟨w, rfl⟩
    have hdvd1 : p ^ (s + 1) ∣ n := ⟨w, by rw [hu, pow_succ]; ring⟩
    have hle : s + 1 ≤ padicValNat p n :=
      (padicValNat_dvd_iff_le hn).mp hdvd1
    omega
  rcases hq with ⟨a, b, hb0, hpb, rfl⟩
  refine ⟨a, b * u, mul_ne_zero hb0 hu0,
    fun h => (hp.dvd_mul.mp h).elim hpb hpu, ?_⟩
  have hpow : (p : ℚ) ^ k = (p : ℚ) ^ (k - s) * (p : ℚ) ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hv]
  have hnq : (n : ℚ) = (p : ℚ) ^ s * (u : ℚ) := by exact_mod_cast hu
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hb0q : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hu0q : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
  rw [hpow, hnq]
  push_cast
  field_simp

private lemma pDiv_pow_div_factorial {p r j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hj : 3 ≤ j) (m : ℕ) :
    pDiv p (3 * r) (((m : ℚ) * (p : ℚ) ^ r) ^ j / (j.factorial : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hb : 4 * padicValNat p j.factorial < j :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 4 ≤ p-1 by omega))
      (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (by omega))
  have hval : padicValNat p j.factorial ≤ j * r - 3 * r := by
    rw [← Nat.sub_mul]
    exact le_trans (show padicValNat p j.factorial ≤ j-3 by omega)
      (Nat.le_mul_of_pos_right _ hr)
  have hnum : pDiv p (j * r) (((m : ℚ) * (p : ℚ) ^ r) ^ j) := by
    have hbase : pDiv p r ((m : ℚ) * (p : ℚ) ^ r) := by
      refine ⟨m, 1, one_ne_zero, mt Nat.dvd_one.mp hp.ne_one, ?_⟩
      simp [mul_comm]
    exact pDiv_pow hp hbase j
  have h3j : 3 * r ≤ j * r := Nat.mul_le_mul_right r hj
  have hdiv := pDiv_div_nat hp (Nat.factorial_ne_zero j) hnum (by omega)
  exact pDiv_mono (by omega) hdiv


open Finset hiding mk

noncomputable section
private def V (p a : ℕ) : ℚ⟦X⟧ := mk fun i =>
  if p ∣ i ∨ ¬a ∣ i then (0:ℚ) else (a:ℚ)^2/i

/-- In a product with logarithmic series V_b, sum over the second
index j=b*m. -/
private lemma index_mul (p M : ℕ) {b : ℕ} (hb : 0 < b) (g : ℕ → ℕ → ℚ) :
    (∑ t ∈ antidiagonal M, g t.1 t.2 * coeff t.2 (V p b)) =
    ∑ m ∈ range (M+1), if b*m ≤ M then g (M-b*m) (b*m) * coeff (b*m) (V p b) else 0 := by
  rw [← Finset.Nat.sum_antidiagonal_swap,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← sum_filter, ← sum_image (f:=fun j => g (M-j) j * coeff j (V p b))
      (g:=fun m => b*m) (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hb h)]
  symm
  apply sum_subset
  · exact image_subset_iff.mpr fun m hm => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hm).2)
  intro j hj hj'
  have v : ¬b ∣ j := by
    rintro ⟨m,rfl⟩
    have u := mem_range.mp hj
    exact hj' (mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_range.mpr ((Nat.le_mul_of_pos_left m hb).trans_lt u),
      Nat.le_of_lt_succ u⟩,rfl⟩)
  simp [V,v]

private def half (p M a b : ℕ) :=
  ∑ t ∈ antidiagonal M,
    (if a*t.2 < b*t.1 then coeff t.1 (V p a) else 0) * coeff t.2 (V p b)

private lemma decompose {p M a b : ℕ} (hp : p.Prime) (hd : p ∣ M)
    (ha : 0 < a) (hc : a+b < p) :
    coeff M (V p a * V p b) = half p M a b + half p M b a := by
  rw [coeff_mul,half,half]
  conv_rhs => rhs; rw [← Finset.Nat.sum_antidiagonal_swap]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun ⟨i,j⟩ hij => ?_
  have e : i+j=M := HasAntidiagonal.mem_antidiagonal.mp hij
  rcases lt_trichotomy (a*j) (b*i) with h|h|h
  · simp [h,not_lt_of_ge h.le]
  · have v : p ∣ i := by
      have u : p ∣ (a+b)*i := by
        rw [add_mul,← h,← mul_add,e]; exact dvd_mul_of_dvd_right hd _
      exact (hp.dvd_mul.mp u).resolve_left (Nat.not_dvd_of_pos_of_lt (by omega) hc)
    simp [V,v]
  · simp [h,not_lt_of_ge h.le,mul_comm]

/-- Subtract the contribution with b replaced by a+b. Modulo the p-part
of M the two summands agree, since their difference has numerator −a³M. -/
private lemma half_dvd {p M a b : ℕ} (hp : p.Prime) (hd : p ∣ M)
    (ha : 0 < a) (hb : 0 < b) (hc : a+b < p) :
    pDiv p (padicValNat p M) (half p M a b - coeff M (V p a * V p (a+b))) := by
  rw [half,index_mul p M hb (fun i j => if a*j < b*i then coeff i (V p a) else 0),coeff_mul,
    index_mul p M (by omega : 0 < a+b) (fun i _ => coeff i (V p a)),← sum_sub_distrib]
  refine pDiv_sum hp _ _ fun m _ => ?_
  have z := pDiv_zero p (padicValNat p M) hp
  have eq : a*(b*m) < b*(M-b*m) ↔ (a+b)*m < M := by
    rw [mul_left_comm, Nat.mul_lt_mul_left hb, add_mul]
    omega
  simp only [eq]
  by_cases h : (a+b)*m ≤ M
  case neg =>
    simp [h,not_lt_of_ge (not_le.mp h).le,z]
  have l : b*m ≤ M := le_trans (Nat.mul_le_mul_right _ (by omega : b ≤ a+b)) h
  rw [if_pos h, if_pos l]
  by_cases d : p ∣ m
  · simp [V,dvd_mul_of_dvd_right d,z]
  have u : ¬ p ∣ b*m := (hp.dvd_mul.not.mpr (not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt hb (by omega),d⟩))
  have v : ¬ p ∣ (a+b)*m := (hp.dvd_mul.not.mpr (not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (show 0 < a+b by omega) hc,d⟩))
  have u' := (Nat.dvd_sub_iff_right l hd).not.mpr u
  have v' := (Nat.dvd_sub_iff_right h hd).not.mpr v
  have lt := lt_of_le_of_ne h (by rintro e; exact v (e.symm ▸ hd))
  have e : M-b*m = M-(a+b)*m + a*m := by rw [add_mul] at h ⊢; omega
  have w : a ∣ M-b*m ↔ a ∣ M-(a+b)*m := by
    rw [e,Nat.dvd_add_left (dvd_mul_right a m)]
  simp only [if_pos lt,V,coeff_mk,u,v,u',v',false_or,dvd_mul_right,not_true_eq_false,
    if_false,w]
  split_ifs
  swap
  · simpa using z
  have nz : ∀ j : ℕ, ¬ p ∣ j → (j:ℚ) ≠ 0 :=
    fun j r => Nat.cast_ne_zero.mpr (fun e => r (e ▸ dvd_zero _))
  have den : ¬p ∣ (M-b*m)*(M-(a+b)*m)*m :=
    fun y => (hp.dvd_mul.mp y).elim (fun t => (hp.dvd_mul.mp t).elim u' v') d
  obtain ⟨t,ht⟩ : p^padicValNat p M ∣ M := pow_padicValNat_dvd
  refine ⟨-(a:ℤ)^3*t,(M-b*m)*(M-(a+b)*m)*m,fun e => den (e ▸ dvd_zero _),den,?_⟩
  have x := nz _ u'
  have y := nz _ v'
  have j := nz _ d
  have k : (0:ℚ) < b := by exact_mod_cast hb
  have s : (0:ℚ) < a+b := by positivity
  have t' := congrArg (Nat.cast : ℕ → ℚ) ht
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Int.cast_neg, Int.cast_mul, Int.cast_natCast,
    Int.cast_pow] at t' ⊢
  field_simp
  rw [Nat.cast_sub l,Nat.cast_sub h]
  push_cast
  rw [t']
  ring

/-- A unit modulo M which acts on the p-part like 2. -/
private lemma multiplier {p M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : M ≠ 0) :
    ∃ c, M.Coprime c ∧ ¬ p ∣ c^2-1 := by
  have := Fact.mk hp
  obtain ⟨u,hu⟩ : p^padicValNat p M ∣ M := pow_padicValNat_dvd
  have co : p.Coprime u := by
    rw [hp.coprime_iff_not_dvd]
    rintro ⟨z,hz⟩
    have := (padicValNat_dvd_iff_le hm).mp (show p^(padicValNat p M + 1) ∣ M from
      ⟨z,by rw [pow_succ, mul_assoc, ← hz, ← hu]⟩)
    omega
  obtain ⟨c,hc,hd⟩ := Nat.chineseRemainder co 2 1
  have h : c.Coprime p := by
    rw [Nat.coprime_iff_gcd_eq_one, hc.gcd_eq]
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))).symm
  have h' : c.Coprime u := by rw [Nat.coprime_iff_gcd_eq_one, hd.gcd_eq, Nat.gcd_one_left]
  refine ⟨c,by rw [hu, Nat.coprime_comm, Nat.coprime_mul_iff_right]; exact ⟨h.pow_right _,h'⟩, ?_⟩
  have cp : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
  have v := (hc.pow 2).sub (one_le_pow₀ cp) (by decide : 1 ≤ 2^2) (Nat.ModEq.refl 1)
  exact fun x => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2^2-1) (by omega)
    ((v.dvd_iff (dvd_refl p)).mp x)

/-- Multiply the summation index by c modulo M. This permutes the
units supported on multiples of d and scales the reciprocal products by c⁻² modulo p^v_p(M). -/
private lemma V_sq (d : ℕ) {p M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hd : p ∣ M) (hm : M ≠ 0) :
    pDiv p (padicValNat p M) (coeff M (V p d ^ 2)) := by
  have := Fact.mk hp
  let e := padicValNat p M
  let F (i : ℕ) := coeff i (V p d)*coeff (M-i) (V p d)
  let s := range M
  have hsum : coeff M (V p d ^ 2) = ∑ i ∈ s, F i := by
    rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ]
    simp [s, F, V]
  rw [hsum]
  by_cases ev : d ∣ M
  case neg =>
    have zero : ∑ i ∈ s, F i = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have l := mem_range.mp hi
      have o : ¬d ∣ i ∨ ¬d ∣ M-i := by
        by_contra! h
        exact ev (by simpa [Nat.add_sub_of_le l.le] using dvd_add h.1 h.2)
      rcases o with a|a <;> simp [F,V,a]
    rw [zero]; exact pDiv_zero _ _ hp
  obtain ⟨c,co,hc⟩ := multiplier hp hp5 hm
  let f i := c*i%M
  have lt i : f i < M := Nat.mod_lt _ (Nat.pos_of_ne_zero hm)
  have inj : Set.InjOn f ↑s := by
    intro i hi j hj eq
    exact (Nat.ModEq.cancel_left_of_coprime co (show c*i ≡ c*j [MOD M] from eq)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have perm : s.image f = s := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i _ => mem_range.mpr (lt i)) (card_image_of_injOn inj).ge
  have aux i (hi : i ∈ s) : pDiv p e ((c:ℚ)^2 * F (f i) - F i) := by
    have li := mem_range.mp hi
    have l := lt i
    have dvd (d : ℕ) (h : d ∣ M) : d ∣ f i ↔ d ∣ i := by
      rw [((Nat.mod_modEq (c*i) M).dvd_iff h)]
      exact ⟨(co.of_dvd_left h).dvd_of_dvd_mul_left, fun x => dvd_mul_of_dvd_right x _⟩
    by_cases b : p ∣ i ∨ ¬d ∣ i
    · have v : p ∣ f i ∨ ¬d ∣ f i := by rwa [dvd p hd, dvd d ev]
      simpa [F,V,b,v] using pDiv_zero p e hp
    have term (j : ℕ) (lj : j < M) (bj : ¬(p ∣ j ∨ ¬d ∣ j)) :
        F j = ((d:ℚ)^2)^2/((j*(M-j):ℕ):ℚ) ∧ ¬p ∣ j*(M-j) := by
      have a : ¬p ∣ M-j := fun h => bj (.inl ((Nat.dvd_sub_iff_right lj.le hd).mp h))
      have z : d ∣ M-j := Nat.dvd_sub ev (not_not.mp (fun x => bj (.inr x)))
      refine ⟨?_,fun h => (hp.dvd_mul.mp h).elim (fun x => bj (.inl x)) a⟩
      simp [F, V, bj, a, z, div_mul_div_comm]
      ring
    obtain ⟨j,bj⟩ := term (f i) l (by rwa [dvd p hd, dvd d ev])
    obtain ⟨k,bk⟩ := term i li b
    rw [j,k]
    have eq : f i*(M-f i) ≡ c^2*(i*(M-i)) [MOD M] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_sub l.le, Nat.cast_mul,
        Nat.cast_mul, Nat.cast_sub li.le]
      simp [f]
      ring
    obtain ⟨v,hv⟩ := (eq.of_dvd (show p^e ∣ M from pow_padicValNat_dvd)).dvd
    have nz : ∀ a : ℕ, ¬p ∣ a → a ≠ 0 := fun _ h z => h (z ▸ dvd_zero _)
    refine ⟨((d:ℤ)^2)^2*v, (f i*(M-f i))*(i*(M-i)), mul_ne_zero (nz _ bj) (nz _ bk),
      fun h => (hp.dvd_mul.mp h).elim bj bk, ?_⟩
    have u := congrArg (Int.cast : ℤ → ℚ) hv
    have r : ((f i*(M-f i):ℕ):ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (nz _ bj)
    have w : ((i*(M-i):ℕ):ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (nz _ bk)
    rw [Nat.cast_mul (f i*(M-f i))]
    field_simp
    push_cast at u ⊢
    linear_combination (d:ℚ)^4*u
  have h := pDiv_sum hp s _ aux
  rw [sum_sub_distrib, ← Finset.mul_sum, ← sum_image inj, perm, ← sub_one_mul] at h
  have one : 1 ≤ c^2 := Nat.pos_of_ne_zero (by intro z; apply hc; simp [z])
  have x := pDiv_div_nat hp (n:=c^2-1) (fun z => hc (z ▸ dvd_zero _)) h
    (by rw [padicValNat.eq_zero_of_not_dvd hc]; omega)
  rw [padicValNat.eq_zero_of_not_dvd hc, Nat.sub_zero, Nat.cast_sub one, Nat.cast_pow, Nat.cast_one] at x
  have v : (c:ℚ)^2-1 ≠ 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R:=ℚ), ← Nat.cast_sub one]
    exact Nat.cast_ne_zero.mpr (fun z => hc (z ▸ dvd_zero _))
  rwa [mul_div_cancel_left₀ _ v] at x


private lemma mixed {p M a b : ℕ} (hp : p.Prime) (hd : p ∣ M)
    (ha : 0 < a) (hb : 0 < b) (hc : a+b < p) :
    pDiv p (padicValNat p M) (coeff M
      (V p a * V p b - V p a * V p (a+b) - V p b * V p (a+b))) := by
  have h := half_dvd hp hd hb ha (by omega)
  rw [add_comm b a] at h
  rw [map_sub, map_sub, decompose hp hd ha hc]
  convert pDiv_add hp (half_dvd hp hd ha hb hc) h using 1
  ring

private def psi (p : ℕ) := V p 2 + V p 5 - V p 7
private lemma psi_sq {p M : ℕ} (hp : p.Prime) (h5 : 11 ≤ p) (hd : p ∣ M) (hm : M ≠ 0) :
    pDiv p (padicValNat p M) (coeff M (psi p ^ 2)) := by
  have h := mixed (a:=2) (b:=5) hp hd (by decide) (by decide) (by omega)
  have u (d : ℕ) := V_sq d hp (by omega) hd hm
  convert pDiv_add hp (pDiv_add hp (pDiv_add hp (u 2) (u 5)) (u 7)) (pDiv_add hp h h) using 1
  simp only [← map_add,show 2+5=7 by decide]
  congr 1
  unfold psi
  ring

private noncomputable def th {R : Type} [CommRing R] (f : R⟦X⟧) := X*d⁄dX R f

private lemma ct {R : Type} [CommRing R] (n : ℕ) (f : R⟦X⟧) :
    coeff n (th f) = n * coeff n f := by
  cases n <;> simp [th, coeff_derivative, mul_comm]

private lemma th_exp {R : Type} [CommRing R] (p : ℕ) (h : p ≠ 0) (f : R⟦X⟧) :
    th (expand p h f) = p • expand p h (th f) := by
  ext n
  rw [ct, map_nsmul, coeff_expand, coeff_expand]
  split_ifs with e
  · obtain ⟨m,rfl⟩ := e
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h), ct, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  · simp

private lemma unique_eq (F G V : ℚ⟦X⟧)
    (hF : th F = F * V) (hG : th G = G * V)
    (h0 : constantCoeff F = constantCoeff G) (hV : coeff 0 V = 0) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · subst n; simpa using h0
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℚ) |>.mpr h)
    rw [← ct, ← ct, hF, hG, coeff_mul, coeff_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases l : x.1 < n
    · rw [ih _ l]
    · rw [show x.2 = 0 by omega, hV, mul_zero, mul_zero]

/-- The Euler logarithmic derivative of (1-X^d)^(-d) is supported
on the positive multiples of d. -/
private def H (d : ℕ) : ℚ⟦X⟧ := mk fun i =>
  if i=0 ∨ ¬d ∣ i then 0 else (d:ℚ)^2

private def L := H 2 + H 5 - H 7

private def Q (R : Type) [CommRing R] (d : ℕ) : R⟦X⟧ := (1-X^d)^d

private lemma geom {R : Type} [CommRing R] (d : ℕ) (hd : d ≠ 0) :
    expand d hd (mk 1 : R⟦X⟧) * (1-X^d) = 1 := by
  rw [← expand_X d hd,← map_one (expand d hd),← map_sub,← map_mul,
    mk_one_mul_one_sub_eq_one,map_one]

private def F : ℤ⟦X⟧ := Q ℤ 7 *
  (expand 2 (by decide) (mk 1)^2 * expand 5 (by decide) (mk 1)^5)
private def P := PowerSeries.map (Int.castRingHom ℚ) F
private lemma map_F : PowerSeries.map (Int.castRingHom ℚ) F = P := rfl

private lemma pe : P*(Q ℚ 2 * Q ℚ 5) = Q ℚ 7 := by
  have u : F*(Q ℤ 2 * Q ℤ 5) = Q ℤ 7 := by
    unfold F Q
    rw [mul_assoc,mul_mul_mul_comm,← mul_pow,← mul_pow,geom,geom,one_pow,one_pow,mul_one,mul_one]
  simpa [P,Q] using congrArg (PowerSeries.map (Int.castRingHom ℚ)) u

private lemma p0 : constantCoeff P = 1 := by
  simpa [Q] using congrArg constantCoeff pe

private lemma th_Q (d : ℕ) (hd : d ≠ 0) : th (Q ℚ d) = -(Q ℚ d*H d) := by
  have u : H d = d^2 • (expand d hd (mk 1) - 1 : ℚ⟦X⟧) := by
    ext i
    rw [H, coeff_mk, map_nsmul,map_sub,coeff_expand,coeff_mk,coeff_one]
    by_cases h : i = 0
    · simp [h]
    simp [h, nsmul_eq_mul]
  have j : (1-X^d) * H d = (d:ℚ⟦X⟧)^2*X^d := by
    rw [u,nsmul_eq_mul,Nat.cast_pow]
    linear_combination (d:ℚ⟦X⟧)^2 * geom (R:=ℚ) d hd
  have x : (X:ℚ⟦X⟧)^(d-1)*X = X^d := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have y : (1-(X:ℚ⟦X⟧)^d)^(d-1)*(1-X^d) = (1-X^d)^d := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [th,Q,derivative_pow, map_sub,derivative_pow,derivative_X]
  simp only [PowerSeries.derivative_one,zero_sub,mul_one]
  linear_combination (1-X^d)^(d-1)*j - (d:ℚ⟦X⟧)^2*(1-X^d)^(d-1)*x - H d*y

private lemma th_prod (f g : ℚ⟦X⟧) : th (f*g) = f*th g + g*th f := by
  simp only [th, Derivation.leibniz,smul_eq_mul]; ring

private lemma th_P (n : ℕ) : th (P^n) = P^n * (n • L) := by
  have b : th P = P*L := by
    apply mul_left_cancel₀ (show Q ℚ 2 * Q ℚ 5 ≠ 0 from
      fun h => by simpa [Q] using congrArg constantCoeff h)
    have h := congrArg th pe
    rw [th_prod,th_prod,th_Q 2 (by decide),th_Q 5 (by decide),th_Q 7 (by decide),← pe] at h
    unfold L
    linear_combination h
  induction n with
  | zero => simp [th]
  | succ n ih => rw [pow_succ,th_prod,ih,b,add_smul,one_smul]; simp only [nsmul_eq_mul]; ring

private lemma th_V {d p : ℕ} (hp : p.Prime) (hd : 0 < d) (h : d < p) :
    th (V p d) = H d - expand p hp.ne_zero (H d) := by
  ext i
  rw [ct,map_sub,coeff_expand,H,V,coeff_mk,coeff_mk,coeff_mk]
  by_cases l : p ∣ i
  · obtain ⟨j,rfl⟩ := l
    have co := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd h)).symm
    have e : d ∣ p*j ↔ d ∣ j :=
      ⟨co.dvd_of_dvd_mul_left,fun z => dvd_mul_of_dvd_right z _⟩
    simp [Nat.mul_div_cancel_left _ hp.pos,mul_eq_zero,hp.ne_zero,e]
  · have z : i ≠ 0 := fun v => l (v ▸ dvd_zero _)
    by_cases m : d ∣ i <;> simp [l,z,m]
    field_simp

private lemma th_psi {p : ℕ} (hp : p.Prime) (h5 : 11 ≤ p) :
    th (psi p) = L - expand p hp.ne_zero L := by
  have add (u v : ℚ⟦X⟧) : th (u+v) = th u + th v := by simp [th,mul_add]
  have sub (u v : ℚ⟦X⟧) : th (u-v) = th u - th v := by simp [th,mul_sub]
  rw [psi, sub, add, th_V hp (by decide) (by omega), th_V hp (by decide) (by omega),
    th_V hp (by decide) (by omega), L, map_sub,map_add]
  ring

private lemma valid (p n : ℕ) : HasSubst (n • psi p) :=
  HasSubst.of_constantCoeff_zero (by
    change constantCoeff (n • psi p) = 0
    simp [psi,V, -nsmul_eq_mul])

/-- Integrating the terms not indexed by multiples of p gives exactly
the correction between two consecutive powers. -/
private lemma split_pow {p : ℕ} (hp : p.Prime) (h5 : 11 ≤ p) (n : ℕ) :
    P^(p*n) = expand p hp.ne_zero (P^n) * (exp ℚ).subst ((p*n) • psi p) := by
  let E := (exp ℚ).subst ((p*n) • psi p)
  let B := expand p hp.ne_zero (P^n)
  let J := expand p hp.ne_zero L
  have d : th E = E * ((p*n) • (L - J)) := by
    rw [show L - J = th (psi p) from (th_psi hp h5).symm]
    unfold E th
    rw [derivative_subst (valid p _), derivative_exp, map_nsmul]
    simp only [nsmul_eq_mul]; ring
  have b : th B = B * ((p*n) • J) := by
    unfold B J
    rw [th_exp, th_P, map_mul, map_nsmul]
    simp only [nsmul_eq_mul, Nat.cast_mul]; ring
  refine unique_eq _ (B*E) _ (th_P _) ?_ ?_ (by simp [L,H,-nsmul_eq_mul])
  · simp only [th, Derivation.leibniz, smul_eq_mul, nsmul_eq_mul] at d b ⊢
    linear_combination B*d+E*b
  · have h : constantCoeff E = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, show E = _ from rfl, coeff_subst' (valid p _)]
      rw [finsum_eq_single _ 0 (by
        intro i hi
        rw [coeff_zero_eq_constantCoeff_apply, map_pow]
        simp [psi,V, hi, -nsmul_eq_mul])]
      simp
    simp [h,B,p0]

private lemma psi_int {p : ℕ} (hp : p.Prime) (k m : ℕ) :
    pDiv p 0 (coeff m (psi p ^ k)) := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, coeff_one]
    split
    · simpa using pDiv_of_int p hp 1
    · exact pDiv_zero _ _ hp
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    apply pDiv_sum hp
    intro i _
    refine pDiv_mul (k₂:=0) hp (ih _) ?_
    have u (a : ℕ) : pDiv p 0 (coeff i.2 (V p a)) := by
      rw [V,coeff_mk]
      split_ifs with h
      · exact pDiv_zero _ _ hp
      exact ⟨(a:ℤ)^2,i.2,by rintro he; simp [he] at h,fun d => h (.inl d), by simp⟩
    rw [psi,map_sub,map_add,sub_eq_add_neg]
    refine pDiv_add hp (pDiv_add hp (u _) (u _)) ?_
    simpa using pDiv_mul hp (pDiv_of_int p hp (-1)) (u 7)

private lemma exp_term {p m r M : ℕ} (hp : p.Prime) (h5 : 11 ≤ p) (hr : 1 ≤ r)
    (hM : p ∣ M) (z : ℤ) (hz : (p:ℤ)^r ∣ M*z) :
    pDiv p (3*r) ((z:ℚ)*(coeff M ((exp ℚ).subst ((m*p^r) • psi p)) - coeff M 1)) := by
  classical
  have hs := valid p (m*p^r)
  let g (d : ℕ) := coeff d (exp ℚ) • coeff M (((m*p^r) • psi p)^d)
  have hf : (Function.support g).Finite := coeff_subst_finite' hs (exp ℚ) M
  let s := insert 0 hf.toFinset
  have h : Function.support g ⊆ ↑s := fun i hi =>
    mem_insert_of_mem (Set.Finite.mem_toFinset hf |>.mpr hi)
  have a : g 0 = coeff M 1 := by simp [g]
  rw [coeff_subst' hs, finsum_eq_sum_of_support_subset g h,
    ← add_sum_erase s g (mem_insert_self _ _), a, add_sub_cancel_left, Finset.mul_sum]
  refine pDiv_sum hp _ _ fun j hj => ?_
  have cj : g j = ((m:ℚ)*p^r)^j/j.factorial * coeff M (psi p ^ j) := by
    simp only [g, coeff_exp, Algebra.algebraMap_self_apply, smul_eq_mul, nsmul_eq_mul,
      ← map_natCast (C (R:=ℚ)), mul_pow (C _), ← map_pow, coeff_C_mul]
    push_cast
    ring
  rw [cj]
  have ne := (mem_erase.mp hj).1
  rcases show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega with rfl|rfl|e
  · simpa [psi,V,hM] using pDiv_zero p (3*r) hp
  · by_cases b : M = 0
    · subst M; simpa [psi,V] using pDiv_zero p (3*r) hp
    have hq := pDiv_div_nat hp b (psi_sq hp h5 hM b) le_rfl
    rw [Nat.sub_self] at hq
    have f : pDiv p (2*r) (((m:ℚ)*p^r)^2/2) := by
      refine ⟨(m:ℤ)^2,2,by decide,Nat.not_dvd_of_pos_of_lt (by decide) (by omega),?_⟩
      push_cast
      ring
    have u := pDiv_mul hp f (pDiv_mul hp (pDiv_of_int_dvd _ _ hp _ hz) hq)
    rw [Nat.add_zero, show 2*r+r = 3*r by omega] at u
    convert u using 1
    push_cast
    norm_num
    field_simp
  · have u := pDiv_mul hp (pDiv_of_int p hp z)
      (pDiv_mul hp (pDiv_pow_div_factorial hp (by omega) hr e m) (psi_int hp j M))
    simpa only [Nat.add_zero,Nat.zero_add] using u

/-- In the quadratic term, the missing p-power comes from the product
M [X^i] H. Indeed both M+i and the Euler derivative of H vanish modulo p^r. -/
private lemma master (p : ℕ) (hp : p.Prime) (h5 : 11 ≤ p) (m s D : ℕ) :
    (p:ℤ)^(3*(s+1)) ∣
    coeff (D*(m*p^(s+1))) (F^(m*p^(s+1))) - coeff (D*(m*p^s)) (F^(m*p^s)) := by
  let n := m*p^s
  let K := m*p^(s+1)
  let H := expand p hp.ne_zero (F^n)
  let E : ℚ⟦X⟧ := (exp ℚ).subst (K • psi p)
  have kn : K = p*n := by unfold K n; ring
  have deriv (j : ℕ) : (p:ℤ)^(s+1) ∣ j * coeff j H := by
    rw [← ct, show H = _ from rfl, th_exp, map_nsmul]
    have v : th (F^n) = n • (X*F^(n-1)*d⁄dX ℤ F) := by
      rw [th, derivative_pow, nsmul_eq_mul]; ring
    rw [v, map_nsmul, map_nsmul, smul_smul, nsmul_eq_mul, ← kn]
    exact dvd_mul_of_dvd_left (by simp [K]) _
  let B := PowerSeries.map (Int.castRingHom ℚ) H
  have b : B = expand p hp.ne_zero (P^n) := by
    ext i
    simp only [B, H, coeff_map, coeff_expand, apply_ite, map_zero, ← map_F, ← map_pow]
    split_ifs <;> rfl
  have d : PowerSeries.map (Int.castRingHom ℚ) (F^K) = B*E := by
    rw [map_pow, map_F,b]
    unfold E
    rw [kn,split_pow hp h5]
  have small : coeff (D*K) H = coeff (D*(m*p^s)) (F^(m*p^s)) := by
    rw [show D*K = p*(D*n) by rw [kn]; ring]
    rw [show H = _ from rfl, coeff_expand, if_pos (dvd_mul_right p _), Nat.mul_div_cancel_left _ hp.pos]
  change (p:ℤ)^(3*(s+1)) ∣ coeff (D*K) (F^K) - _
  rw [← small]
  apply pDiv_int_dvd hp
  rw [Int.cast_sub]
  change pDiv p _ (Int.castRingHom ℚ (coeff (D*K) (F^K)) - Int.castRingHom ℚ (coeff (D*K) H))
  rw [← coeff_map, ← coeff_map, d]
  change pDiv p _ (coeff (D*K) (B*E) - coeff (D*K) B)
  rw [← map_sub, ← mul_sub_one, coeff_mul]
  apply pDiv_sum hp
  intro ij hij
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  rw [map_sub]
  by_cases hi : p ∣ ij.1
  · have hm : p ∣ ij.2 := (Nat.dvd_add_right hi).mp (by rw [hij,kn]; exact dvd_mul_of_dvd_right (dvd_mul_right p _) _)
    have v : (p:ℤ)^(s+1) ∣ ij.2 * coeff ij.1 H := by
      have e : (p:ℤ)^(s+1) ∣ ((ij.1:ℤ)+ij.2)*coeff ij.1 H := by
        rw [← Nat.cast_add,hij, Nat.cast_mul]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simp [K]) _) _
      rw [add_mul] at e
      exact (dvd_add_right (deriv ij.1)).mp e
    rw [show B = _ from rfl,coeff_map,eq_intCast]
    exact exp_term (m:=m) hp h5 (by omega) hm _ v
  · rw [b, coeff_expand, if_neg hi, zero_mul]
    exact pDiv_zero _ _ hp

private lemma identify : OMA.S_oeis_a372212.f = P := by
  change Q ℚ 7 * (Q ℚ 2 * Q ℚ 5)⁻¹ = P
  rw [← pe,mul_assoc,PowerSeries.mul_inv_cancel _ (by simp [Q]),mul_one]

end
end Paired372212

open Paired372212 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a372212.main := by
  rintro p hp h5 n (_|s) _ hr
  · omega
  obtain ⟨z,hz⟩ := master p hp h5 n s 1
  refine ⟨z, ?_⟩
  simp only [OMA.S_oeis_a372212.a,identify,← map_F,← map_pow,coeff_map,eq_intCast,
    Nat.add_sub_cancel]
  simpa only [one_mul,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast] using
    congrArg (Int.cast : ℤ → ℚ) hz
