import OMAReductions.R_mo_203696_R1
import Mathlib

/-!
# Primitive characters and a signed sum over proper divisors

For a block of k low digits, fix a positive high word v. The sum over all
characters counts representations of zero modulo q, scaled by q.
H1 controls the primitive terms in absolute value outside a sparse set.
H2 asks only about the remaining signed sum, including the trivial character.
When q is prime this sum has just one term and v = 1 works.
-/

namespace OMA.R_mo_203696_R1_H2_R2

open Finset ZMod AddChar OMA.S_mo_203696

/-- A uniform estimate for characters of exact order q. -/
def H1 : Prop :=
  ∀ p : ℕ, 5 ≤ p → ∃ a : ℕ, ∀ T : ℕ, 2 ≤ T →
    ∃ (k : ℕ) (E : Finset ℕ), p^k ≤ T^a ∧ E.card ≤ T^3 ∧
      ∀ q : ℕ, 2 ≤ q → q ≤ T^4 → p.Coprime q → q ∉ E →
        ∀ z : ℂ, ‖z‖ = 1 → orderOf z = q →
          (T:ℝ)^6 * (∏ i ∈ range k, (‖1 + z^(p^i)‖ / 2)) ≤ 1

/-- The sum over characters of proper order admits a short high word.
The word may depend on q and the estimate keeps all phases. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ a : ℕ, ∃ b T₀ : ℕ, ∀ T ≥ T₀,
    ∀ k : ℕ, p^k ≤ T^a → ∃ E : Finset ℕ, E.card ≤ T^3 ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ T^4 → p.Coprime q → q ∉ E →
        ∃ v : ℕ, 0 < v ∧ v ≤ T^b ∧ ZeroOneDigits p v ∧
          (2:ℝ)^k ≤ 2 * ‖∑ t ∈ (univ : Finset (ZMod q)).filter
            (fun t => orderOf (stdAddChar t) ≠ q),
            (stdAddChar t)^(p^k * v) * ∏ i ∈ range k, (1 + (stdAddChar t)^(p^i))‖

open Finset

private lemma join {p k u v : ℕ} (hp : 1 < p) (hv : 0 < v) (hu : u < p^k)
    (du : ZeroOneDigits p u) (dv : ZeroOneDigits p v) :
    ZeroOneDigits p (u + p^k * v) := by
  have hlen := (Nat.digits_length_le_iff hp u).2 hu
  have heq := Nat.digits_append_zeroes_append_digits
    (n := u) (m := v) (k := k - (p.digits u).length) hp hv
  rw [Nat.add_sub_of_le hlen] at heq
  intro x hx
  rw [← heq] at hx
  simp only [List.mem_append, List.mem_replicate] at hx
  rcases hx with ((hh | ⟨_,rfl⟩) | hh)
  · exact du _ hh
  · decide
  · exact dv _ hh

private lemma digits_subset {p : ℕ} (hp : 1 < p) (k : ℕ) (s : Finset ℕ) (hs : s ⊆ range k) :
    (∑ i ∈ s, p^i) < p^k ∧ ZeroOneDigits p (∑ i ∈ s, p^i) := by
  induction k generalizing s with
  | zero =>
    have : s = ∅ := by simpa using hs
    simp [this,ZeroOneDigits]
  | succ k ih =>
    have he : s.erase k ⊆ range k := by
      intro i hi
      obtain ⟨hne,hm⟩ := mem_erase.mp hi
      have := mem_range.mp (hs hm)
      exact mem_range.mpr (by omega)
    obtain ⟨ha,hb⟩ := ih _ he
    by_cases hh : k ∈ s
    · rw [← sum_erase_add _ _ hh]
      have h1 : ZeroOneDigits p 1 := by
        intro x hx
        have : x = 1 := by simpa [Nat.digits_of_lt p 1 one_ne_zero hp] using hx
        exact this.le
      refine ⟨?_,by simpa using join hp one_pos ha hb h1⟩
      rw [pow_succ]
      exact (Nat.add_lt_add_right ha _).trans_le
        (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hp)
    · rw [erase_eq_of_notMem hh] at ha hb
      exact ⟨ha.trans_le (Nat.pow_le_pow_right (by omega) (by omega)),hb⟩

set_option maxHeartbeats 1200000 in
private lemma combine {p q k v T : ℕ} [NeZero q] (hp : 1 < p) (ht : 2 ≤ T)
    (hqT : q ≤ T^4) (hv : 0 < v) (dv : ZeroOneDigits p v)
    (prim : ∀ z : ℂ, ‖z‖ = 1 → orderOf z = q →
      (T:ℝ)^6 * (∏ i ∈ range k, (‖1 + z^(p^i)‖ / 2)) ≤ 1)
    (low : (2:ℝ)^k ≤ 2 * ‖∑ t ∈ (univ : Finset (ZMod q)).filter
        (fun t => orderOf (stdAddChar t) ≠ q),
        (stdAddChar t)^(p^k * v) * ∏ i ∈ range k, (1 + (stdAddChar t)^(p^i))‖) :
    ∃ M : ℕ, 0 < M ∧ M ≤ p^k * (v+1) ∧ ZeroOneDigits p M ∧ q ∣ M := by
  classical
  let F (t : ZMod q) : ℂ := (stdAddChar t)^(p^k * v) *
    ∏ i ∈ range k, (1 + (stdAddChar t)^(p^i))
  let P (t : ZMod q) := orderOf (stdAddChar t) ≠ q
  let S := (univ : Finset (ZMod q)).filter (fun t => ¬ P t)
  have bound (t : ZMod q) (ht' : t ∈ S) : (T:ℝ)^6 * ‖F t‖ ≤ 2^k := by
    have hh := prim (stdAddChar t) (Circle.norm_coe (toCircle t))
      (not_not.mp (mem_filter.mp ht').2)
    have hz : ‖stdAddChar t‖ = 1 := Circle.norm_coe (toCircle t)
    rw [prod_div_distrib,prod_const,card_range,← mul_div_assoc,div_le_iff₀ (by positivity),
      one_mul] at hh
    simpa only [F,norm_mul,norm_pow,hz,one_pow,one_mul,norm_prod] using hh
  have hsum : (∑ t, F t) ≠ 0 := by
    intro he
    have eq := sum_filter_add_sum_filter_not (s := univ) P F
    rw [he] at eq
    have eq' : (∑ t ∈ univ.filter P, F t) = -(∑ t ∈ S, F t) :=
      eq_neg_of_add_eq_zero_left eq
    change (2:ℝ)^k ≤ 2 * ‖∑ t ∈ univ.filter P, F t‖ at low
    rw [eq',norm_neg] at low
    have hb := sum_le_sum bound
    rw [← mul_sum,sum_const,nsmul_eq_mul] at hb
    have hu := (mul_le_mul_of_nonneg_left (norm_sum_le S F)
      (show 0 ≤ (T:ℝ)^6 by positivity)).trans hb
    have hc : 2 * (S.card:ℝ) < (T:ℝ)^6 := by
      have hsc : S.card ≤ T^4 := by
        have hh := card_le_univ S
        rw [ZMod.card] at hh
        exact hh.trans hqT
      have ht' : (2:ℝ) ≤ T := by exact_mod_cast ht
      calc
        _ ≤ 2 * (T:ℝ)^4 := by exact_mod_cast Nat.mul_le_mul_left 2 hsc
        _ < (T:ℝ)^2 * (T:ℝ)^4 :=
          mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
        _ = _ := by ring
    have hk := mul_lt_mul_of_pos_right hc (show 0 < (2:ℝ)^k by positivity)
    linarith [mul_le_mul_of_nonneg_left low (show 0 ≤ (T:ℝ)^6 by positivity)]
  by_contra! bad
  apply hsum
  simp only [F,prod_one_add,mul_sum,prod_pow_eq_pow_sum,← pow_add]
  rw [sum_comm]
  apply sum_eq_zero
  intro s hs
  obtain ⟨hl,hd⟩ := digits_subset hp k s (mem_powerset.mp hs)
  let M := p^k * v + ∑ i ∈ s, p^i
  have pos : 0 < M := Nat.add_pos_left (Nat.mul_pos (pow_pos (by omega) _) hv) _
  have lt : M ≤ p^k * (v+1) := by
    rw [mul_add,mul_one]
    exact Nat.add_le_add_left hl.le _
  have dig : ZeroOneDigits p M := by
    unfold M
    rw [add_comm]
    exact join hp hv hl hd dv
  have ne : (M : ZMod q) ≠ 0 := fun he =>
    bad M pos lt dig ((ZMod.natCast_eq_zero_iff _ _).mp he)
  change (∑ t : ZMod q, stdAddChar t ^ M) = 0
  simp only [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
  exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar q ne)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_mo_203696_R1.H2 := by
  intro h₁ h₂ p hp hp5
  obtain ⟨a,ha⟩ := h₁ p hp5
  obtain ⟨b,T₀,hb⟩ := h₂ p hp hp5 a
  refine ⟨2*(a+(b+1)),7,max T₀ 2,?_⟩
  intro T ht
  have ht2 : 2 ≤ T := (le_max_right _ _).trans ht
  have ht' : T ≤ T^2 := by nlinarith
  obtain ⟨k,E,hk,hE,hprim⟩ := ha (T^2) (ht2.trans ht')
  obtain ⟨D,hD,hlo⟩ := hb (T^2) (((le_max_left _ _).trans ht).trans ht') k hk
  refine ⟨E ∪ D,?_,?_⟩
  · calc
      _ ≤ E.card + D.card := card_union_le _ _
      _ ≤ (T^2)^3 + (T^2)^3 := Nat.add_le_add hE hD
      _ = T^6 * 2 := by ring
      _ ≤ T^7 := by rw [pow_succ T 6]; exact Nat.mul_le_mul_left _ ht2
  intro q hq hqT hc hout
  right
  rcases eq_or_lt_of_le (show 1 ≤ q by omega) with rfl|hq2
  · refine ⟨1,one_pos,one_le_pow₀ (by omega),?_,dvd_rfl⟩
    intro d hd
    have : d = 1 := by simpa [Nat.digits_of_lt p 1 one_ne_zero hp.one_lt] using hd
    exact this.le
  have hqT' : q ≤ (T^2)^4 := by rw [← pow_mul]; exact hqT
  have hn := not_or.mp (mt mem_union.mpr hout)
  let _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨v,hv,hvb,dv,hl⟩ := hlo q hq2 hqT' hc hn.2
  obtain ⟨M,hm,hmv,hd,hdv⟩ := combine hp.one_lt (ht2.trans ht') hqT' hv dv
    (hprim q hq2 hqT' hc hn.1) hl
  refine ⟨M,hm,hmv.trans ?_,hd,hdv⟩
  rw [pow_mul T 2,pow_add,pow_succ]
  apply Nat.mul_le_mul hk
  have ho : 1 ≤ (T^2)^b := one_le_pow₀ (by omega)
  exact (Nat.add_le_add hvb ho).trans
    (by rw [← mul_two]; exact Nat.mul_le_mul_left _ (ht2.trans ht'))

end OMA.R_mo_203696_R1_H2_R2
