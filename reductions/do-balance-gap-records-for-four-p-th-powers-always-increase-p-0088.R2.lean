import OMAStatements.S_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

-- Reduction do-balance-gap-records-for-four-p-th-powers-always-increase-p-0088.R2 of Do balance-gap records for four p-th powers always increase by one for p ≥ 4?
-- Credit: @minimumnz

namespace OMA.R_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088_R2

open OMA.S_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088
open scoped Classical

/-!
The interval before the first possible height h+1 suffices. Its right endpoint is
(h+m+1)^p, with m minimal such that (h+m+1)^p ≤ 4m^p. A skip forces simultaneous
failure of every admissible offset at roots h+k, 1 ≤ k ≤ m. In particular at
least 1+floor(p/2) consecutive pure powers at the end must all have replacements.

Micic, revised question dated 16 December 2026. Compare @survexman PR 353965,
@vavo LTS #3399088 on full intervals and @thatoneguy006 #3401194 on thin shells.
A proposed paper proof of H1 is in LTS notes #3404726 to #3404728. H1 and H2
are hypotheses here. No analytic lattice estimate is assumed as a Lean theorem.
-/

/-- A local comparison of counts of distinct sums. It suffices to beat the smaller
roots in just one initial portion of the interval, with a freely chosen width. -/
def H1 : Prop := ∀ p : ℕ, 21 ≤ p → ∀ e : ℕ, 0 < e → e^p ≤ 4*(e-1)^p →
    ∃ w : ℕ, e^p + w < (e+1)^p ∧
      ((Finset.range (w+1)).filter (fun i => ∃ d < e, HasRep p (e^p+i) d)).card <
      ((Finset.range (w+1)).filter (fun i => HasRep p (e^p+i) e)).card

/-- Below 21, consider only aligned intervals with a long run of obstructed pure
powers. One successful offset at any eligible root in the interval suffices. -/
def H2 : Prop := ∀ p : ℕ, 4 ≤ p → p ≤ 20 → ∀ h m : ℕ, 0 < h → 0 < m →
    (h+m+1)^p ≤ 4*m^p → 4*(m-1)^p < (h+m)^p →
    (∀ j : ℕ, 2*j ≤ p → ∃ d < h+m-j, HasRep p ((h+m-j)^p) d) →
    ∃ k n : ℕ, 0 < k ∧ k ≤ m ∧ n < (h+m+1)^p ∧ n ≤ 4*k^p ∧
      HasRep p n (h+k) ∧ ∀ d < h+k, ¬ HasRep p n d

lemma binomial_two_terms (j n : ℕ) : (j+n)*j^n ≤ j*(j+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc
      _ ≤ ((j+n)*j^n)*(j+1) := by
        have : 0 ≤ n * j ^ n := Nat.zero_le _
        nlinarith only [this]
      _ ≤ (j*(j+1)^n)*(j+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

lemma double_power {p j : ℕ} (hp : 0 < p) (hj : 2*j ≤ p) :
    4*j^p ≤ (j+1)^p := by
  by_cases hj0 : j = 0
  · simp [hj0, zero_pow hp.ne']
  have h : 2*j^j ≤ (j+1)^j := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hj0)
    calc
      _ = (j+j)*j^j := by ring
      _ ≤ _ := binomial_two_terms _ _
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.mul_comm 2 j, pow_add, pow_add, pow_mul, pow_mul]
  calc
    _ = (2*j^j)^2*j^t := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left h 2)
      (Nat.pow_le_pow_left (Nat.le_succ j) t)

/-- At a crossing, all the indicated consecutive roots still allow height h. -/
theorem eligible_run {p h m j : ℕ} (hp : 0 < p) (hh : 0 < h) (hm : 0 < m)
    (hy : (h+m+1)^p ≤ 4*m^p) (hj : 2*j ≤ p) :
    j < m ∧ (h+(m-j))^p ≤ 4*(m-j)^p := by
  have hc : (h+m+1)*j ≤ m*(j+1) := by
    have hc' : ((h+m+1)*j)^p ≤ (m*(j+1))^p := by
      rw [mul_pow, mul_pow]
      calc
        _ ≤ 4*m^p*j^p := Nat.mul_le_mul_right _ hy
        _ = m^p*(4*j^p) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (double_power hp hj)
    exact le_of_not_gt (fun hgt => (Nat.pow_lt_pow_left hgt hp.ne').not_ge hc')
  have hsmall : j < m := by nlinarith [Nat.zero_le (h*j)]
  refine ⟨hsmall, ?_⟩
  have hscale : m*(h+(m-j)) ≤ (m-j)*(h+m+1) := by
    have he : m-j+j = m := Nat.sub_add_cancel hsmall.le
    nlinarith only [hc, congrArg (fun a => a*(h+m+1)) he,
      congrArg (fun a => m*a) he]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hm p)
  calc
    _ = (m*(h+(m-j)))^p := (mul_pow _ _ _).symm
    _ ≤ ((m-j)*(h+m+1))^p := Nat.pow_le_pow_left hscale _
    _ = (m-j)^p*(h+m+1)^p := mul_pow _ _ _
    _ ≤ (m-j)^p*(4*m^p) := Nat.mul_le_mul_left _ hy
    _ = _ := by ring

lemma power_bracket {p n d : ℕ} (hn : HasRep p n d) :
    d^p ≤ n ∧ n ≤ 4*d^p := by
  obtain ⟨a,b,c,hab,hbc,hcd,he⟩ := hn
  have ha := Nat.pow_le_pow_left (hab.trans (hbc.trans hcd)) p
  have hb := Nat.pow_le_pow_left (hbc.trans hcd) p
  have hc := Nat.pow_le_pow_left hcd p
  omega

lemma pure {p d : ℕ} (hp : 0 < p) : HasRep p (d^p) d := by
  exact ⟨0,0,0,le_rfl,le_rfl,Nat.zero_le _,by simp [zero_pow hp.ne']⟩

lemma optimal {p n : ℕ} (hn : InR p n) : HasRep p n (M p n) :=
  Nat.sInf_mem (show {d | HasRep p n d}.Nonempty from hn.2)

lemma nonnegative {p n : ℕ} (hn : InR p n) : 0 ≤ gap p n := by
  have h : L p n ≤ M p n := Nat.sInf_le (power_bracket (optimal hn)).2
  unfold gap
  omega

/-- The least crossing preceding a gap greater than h, with both adjacent bounds. -/
theorem first_crossing {p h n : ℕ} (hp : 0 < p) (hn : InR p n)
    (hg : (h : ℤ) < gap p n) :
    ∃ m : ℕ, 0 < m ∧ (h+m+1)^p ≤ 4*m^p ∧ 4*(m-1)^p < (h+m)^p ∧
      (h+m+1)^p ≤ n := by
  classical
  have hL : n ≤ 4*(L p n)^p :=
    Nat.sInf_mem (show {i | n ≤ 4*i^p}.Nonempty from ⟨_, (power_bracket (optimal hn)).2⟩)
  have htop : (h+L p n+1)^p ≤ n := by
    unfold gap at hg
    exact (Nat.pow_le_pow_left (show h+L p n+1 ≤ M p n by omega) p).trans
      (power_bracket (optimal hn)).1
  have hex : ∃ m : ℕ, (h+m+1)^p ≤ 4*m^p := ⟨_, htop.trans hL⟩
  let m := Nat.find hex
  have hym : (h+m+1)^p ≤ 4*m^p := Nat.find_spec hex
  have hm : 0 < m := by
    by_contra! h0
    have hm0 : m = 0 := by omega
    rw [hm0, zero_pow hp.ne', mul_zero] at hym
    exact (pow_pos (by omega : 0 < h+0+1) p).not_ge hym
  refine ⟨m,hm,hym,?_,?_⟩
  · have hj : m-1 < Nat.find hex := show m-1 < m by omega
    have hh : ¬ (h+(m-1)+1)^p ≤ 4*(m-1)^p := Nat.find_min hex hj
    rw [show h+(m-1)+1 = h+m by omega] at hh
    exact lt_of_not_ge hh
  · have hl : m ≤ L p n := Nat.find_min' hex (htop.trans hL)
    exact (Nat.pow_le_pow_left (show h+m+1 ≤ h+L p n+1 by omega) p).trans htop

/-- The previous record dominates every earlier representable value before s. -/
lemma previous {p r s : ℕ} (hr : IsRecord p r)
    (hbetween : ∀ t, r < t → t < s → ¬ IsRecord p t) :
    ∀ n, InR p n → n < s → gap p n ≤ gap p r := by
  classical
  intro n hn hnlt
  by_contra! hhigh
  have hex : ∃ t, InR p t ∧ gap p r < gap p t := ⟨n,hn,hhigh⟩
  let t := Nat.find hex
  obtain ⟨ht, hhi⟩ : InR p t ∧ gap p r < gap p t := Nat.find_spec hex
  have hrec : IsRecord p t := by
    refine ⟨ht, fun i hi hil => lt_of_le_of_lt ?_ hhi⟩
    exact le_of_not_gt (fun h => Nat.find_min hex hil ⟨hi,h⟩)
  have hlt : r < t := by
    rcases lt_trichotomy r t with h|h|h
    · exact h
    · exact False.elim (hhi.ne (congrArg (gap p) h))
    · exact False.elim ((hr.2 t ht h).not_ge hhi.le)
  exact hbetween t hlt ((Nat.find_min' hex ⟨hn,hhigh⟩).trans_lt hnlt) hrec

/-- One skipped level would simultaneously obstruct all these local tests. -/
theorem obstruction {p r s h : ℕ} (hp : 0 < p) (hr : IsRecord p r) (hs : IsRecord p s)
    (hbetween : ∀ t, r < t → t < s → ¬ IsRecord p t)
    (hrh : gap p r < h) (hhs : (h : ℤ) < gap p s) :
    ∃ m : ℕ, 0 < m ∧ (h+m+1)^p ≤ 4*m^p ∧ 4*(m-1)^p < (h+m)^p ∧
      ∀ k n : ℕ, 0 < k → k ≤ m → n < (h+m+1)^p → n ≤ 4*k^p →
        HasRep p n (h+k) → ∃ d < h+k, HasRep p n d := by
  obtain ⟨m,hm,hy,hlo,ht⟩ := first_crossing hp hs.1 hhs
  refine ⟨m,hm,hy,hlo,?_⟩
  intro k n hk _hn hb hnk hrep
  have hn : InR p n :=
    ⟨(pow_pos (by omega : 0 < h+k) p).trans_le (power_bracket hrep).1,_,hrep⟩
  have hgap := (previous hr hbetween n hn (hb.trans_le ht)).trans_lt hrh
  have hL : L p n ≤ k := Nat.sInf_le hnk
  refine ⟨M p n, ?_, optimal hn⟩
  unfold gap at hgap
  omega

/-- In particular a skipped height needs a consecutive run of replacements of pure powers.
This conclusion uses neither counting nor the two open hypotheses. -/
theorem consecutive_powers {p h m : ℕ} (hp : 0 < p) (hh : 0 < h) (hm : 0 < m)
    (hy : (h+m+1)^p ≤ 4*m^p)
    (hb : ∀ k n : ℕ, 0 < k → k ≤ m → n < (h+m+1)^p → n ≤ 4*k^p →
      HasRep p n (h+k) → ∃ d < h+k, HasRep p n d) :
    ∀ j : ℕ, 2*j ≤ p → ∃ d < h+m-j, HasRep p ((h+m-j)^p) d := by
  intro j hj
  obtain ⟨hjm,hcut⟩ := eligible_run hp hh hm hy hj
  rw [show h+m-j = h+(m-j) by omega]
  exact hb (m-j) _ (by omega) (by omega)
    (Nat.pow_lt_pow_left (by omega) hp.ne') hcut (pure hp)

/-- A stand-alone necessary condition for a skip, in terms of pure powers alone. -/
theorem run_of_replacements {p r s : ℕ} (hp : 0 < p) (hr : IsRecord p r)
    (hs : IsRecord p s) (hbetween : ∀ t, r < t → t < s → ¬ IsRecord p t)
    (hskip : gap p r + 1 < gap p s) :
    ∃ e : ℕ, ∀ j : ℕ, 2*j ≤ p → ∃ d < e-j, HasRep p ((e-j)^p) d := by
  let h := (gap p r).toNat + 1
  have h0 := nonnegative hr.1
  obtain ⟨m,hm,hy,_,hb⟩ := obstruction (h := h) hp hr hs hbetween
    (by dsimp [h]; omega) (by dsimp [h]; omega)
  exact ⟨h+m, consecutive_powers hp (by dsimp [h]; omega) hm hy hb⟩

lemma excess_forbids_cover {p e : ℕ} (hc : H1) (hp : 21 ≤ p) (he : 0 < e)
    (hall : ∀ n : ℕ, n < (e+1)^p → HasRep p n e → ∃ d < e, HasRep p n d) : False := by
  obtain ⟨d,hd,hdrep⟩ := hall (e^p)
    (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)) (pure (by omega))
  have hsmall := (power_bracket hdrep).2.trans (Nat.mul_le_mul_left 4
    (Nat.pow_le_pow_left (show d ≤ e-1 by omega) p))
  obtain ⟨w,hw,hcnt⟩ := hc p hp e he hsmall
  apply hcnt.not_ge
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hiw,hirep⟩ := Finset.mem_filter.mp hi
  have hil := Finset.mem_range.mp hiw
  exact Finset.mem_filter.mpr ⟨hiw, hall _ (by omega) hirep⟩

theorem main : H1 → H2 → type_of% @OMA.S_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088.main := by
  intro hc ha p hp r s hrs hr hs hbetween
  have hpos : 0 < p := by omega
  have h0 := nonnegative hr.1
  have hlt := hs.2 r hr.1 hrs
  by_contra hne
  let h := (gap p r).toNat + 1
  have hh : 0 < h := by dsimp [h]; omega
  obtain ⟨m,hm,hy,hlo,hb⟩ := obstruction (h := h) hpos hr hs hbetween
    (by dsimp [h]; omega) (by dsimp [h]; omega)
  by_cases hlarge : 21 ≤ p
  · apply excess_forbids_cover (e := h+m) hc hlarge (by omega)
    intro n hlt' hn
    exact hb m n hm le_rfl hlt' (hlt'.le.trans hy) hn
  · obtain ⟨k,n,hk,hkm,hlt',hnk,hn,hbest⟩ :=
      ha p hp (by omega) h m hh hm hy hlo (consecutive_powers hpos hh hm hy hb)
    obtain ⟨d,hd,hdrep⟩ := hb k n hk hkm hlt' hnk hn
    exact hbest d hd hdrep

end OMA.R_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088_R2
