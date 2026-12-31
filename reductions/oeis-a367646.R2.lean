import OMAStatements.S_oeis_a367646

-- Credit: @planet-poler-egion, with Codex (GPT-6.3 Astra Persistent Standard).
-- A367646 by Scott R. Shannon. Statement by @romechenko (PR 91663).
-- Adapted from @holoiii's PR 125366, reductions/oeis-a367646.R1.lean,
-- cd1327cccf14de4a854be3bb367189715e4207e4, under Apache-2.0:
-- initial digit, escape, bounded ascent and arithmetic cut lemmas.
-- The parity argument, count of long drops, moment estimates and reduction are new.

/-!
# Quadratic variation of the generalized comma walk

Write d for the downward displacement, w for its landing, and u for the
least integer still unseen just before the step. Zero displacement covers
all ascents. We prove unconditionally that the prefix mean of d^2 tends
to infinity.

Fix k > 0 and T = 10^k. Consider the band with leading digits 2, then k-1
zeros, then 1. A short move of length at most 2T cannot change parity.
At each upward launch the cut using one left digit and k+1 right digits
requires an earlier value of opposite parity at most 92T+1 below.
Progress in height therefore requires parity changes or lower exits.
Short exits have distinct fresh landings in just 2T possible positions.

Within every fixed decimal width, summing over the disjoint bands gives
a factor growing linearly in the width in the squared cost relative to
the peak. A second bound charges every non-increasing step to a fresh
vertex and controls the elapsed time. See divergent_mean below.

Two open upper estimates concern the squared parts (d-w)_+ and
(min(d,w)-u)_+. H1 concerns only exceptionally large returns. H2 is a
local comparison of the capped length with the initial interval covered.
If an integer m were permanently missed, the remainder would be at most
m, contradicting divergent_mean. These are sufficient conditions. Neither
estimate, nor the original conjecture, is claimed here.
-/

open OMA.S_oeis_a367646
open scoped Classical
namespace Comma367646

theorem digit_bounds {b : ℕ} (hb : 0 < b) :
    0 < (decimal b).headD 0 ∧ (decimal b).headD 0 < 10 := by
  have hnil : Nat.digits 10 b ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hb.ne'
  have hd : (decimal b).headD 0 = (Nat.digits 10 b).getLast hnil := by
    simp [decimal, Nat.ne_of_gt hb, List.getLast?_eq_some_getLast hnil]
  rw [hd]
  exact ⟨Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hb.ne'),
    Nat.digits_lt_base (by decide) (List.getLast_mem hnil)⟩

theorem step_cases (a b : ℕ) (seen : Set ℕ) (hb : 0 < b) :
    (nextTerm a b seen ∉ seen ∧ nextTerm a b seen ≤ b) ∨
    (b < nextTerm a b seen ∧ nextTerm a b seen ≤ b+99) := by
  classical
  by_cases h : {k : ℕ | CommaStep a b k ∧ k ≤ b ∧ b-k ∉ seen}.Nonempty
  · simp only [nextTerm, if_pos h]
    have fin : {k : ℕ | CommaStep a b k ∧ k ≤ b ∧ b-k ∉ seen}.Finite :=
      (Set.finite_le_nat b).subset fun _ hk => hk.2.1
    have hm := h.csSup_mem fin
    exact Or.inl ⟨hm.2.2, Nat.sub_le ..⟩
  · simp only [nextTerm, if_neg h]
    have bounds := digit_bounds hb
    exact Or.inr ⟨by omega, by omega⟩

theorem positive {a : ℕ → ℕ} (hs : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (i : ℕ) : 0 < a (i+1) := by
  induction i with
  | zero => simp [hs.2.1]
  | succ i ih =>
    rw [show i.succ+1=i+2 by omega, hs.2.2 i]
    rcases step_cases (a i) (a (i+1)) (({v | ∃ j < i+2, a j = v} : Set ℕ)) ih with h | h
    · by_contra! hz
      exact h.1 ⟨0,by omega, hs.1.trans (by omega)⟩
    · omega

theorem progress {a : ℕ → ℕ} (h : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (i : ℕ) :
    (a (i+2) ∉ ({v | ∃ j < i+2, a j = v} : Set ℕ) ∧ a (i+2) ≤ a (i+1)) ∨
      (a (i+1) < a (i+2) ∧ a (i+2) ≤ a (i+1)+99) := by
  simpa only [h.2.2 i] using step_cases (a i) (a (i+1)) (({v | ∃ j < i+2, a j = v} : Set ℕ)) (positive h i)

/-- Every bounded interval is eventually left for good. An arrival from above
can occur only at a previously unused value. All other arrivals come from below. -/
theorem escape {a : ℕ → ℕ} (h : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (B : ℕ) :
    ∃ T, ∀ i ≥ T, B < a i := by
  induction B with
  | zero =>
    refine ⟨1, fun i hi => ?_⟩
    exact (show i-1+1=i by omega) ▸ positive h (i-1)
  | succ B ih =>
    obtain ⟨T,hT⟩ := ih
    by_cases hv : ∃ r ≥ T, a r = B+1
    · obtain ⟨r,hr,he⟩ := hv
      refine ⟨r+2,fun j hj => ?_⟩
      let i := j-2
      have hi : i+2=j := by dsimp [i]; omega
      have hprev := hT (i+1) (by omega)
      have hj' := hT j (by omega)
      rcases progress h i with hc|hc
      · rw [hi] at hc
        by_contra! hbad
        exact hc.1 ⟨r,by omega,by omega⟩
      · rw [hi] at hc
        omega
    · refine ⟨T,fun j hj => ?_⟩
      have hgt := hT j hj
      by_contra! hbad
      exact hv ⟨j,hj,by omega⟩

/-- Ascent adds at most 99, independently of the lengths of the two terms. -/
theorem ascent_bound {a : ℕ → ℕ} (h : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (i : ℕ) : a (i+1) ≤ a i + 99 := by
  cases i with
  | zero => simp [h.1, h.2.1]
  | succ i =>
    change a (i+2) ≤ a (i+1)+99
    rcases progress h i with hc|hc <;> omega


theorem offer_bound {a b k : ℕ} {seen : Set ℕ}
    (hc : CommaStep a b k) (hk : k ≤ b) (hu : b-k ∉ seen) :
    nextTerm a b seen ≤ b-k := by
  classical
  let E : Set ℕ := {v | CommaStep a b v ∧ v ≤ b ∧ b-v ∉ seen}
  have hm : k ∈ E := ⟨hc,hk,hu⟩
  have he : E.Nonempty := ⟨k,hm⟩
  have hb : BddAbove E := ⟨b,fun _ h => h.2.1⟩
  change (if E.Nonempty then b-sSup E else _) ≤ b-k
  rw [if_pos he]
  exact Nat.sub_le_sub_left (le_csSup hb hm) b

/-- A forward move certifies that every backward proposal was visited earlier. -/
theorem ascent_captures {a : ℕ → ℕ} (h : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (i k : ℕ)
    (hc : CommaStep (a i) (a (i+1)) k) (hk : k ≤ a (i+1))
    (hf : a (i+1) < a (i+2)) : a (i+1)-k ∈ ({v | ∃ j < i+2, a j = v} : Set ℕ) := by
  by_contra hu
  have hu' := offer_bound hc hk hu
  rw [← h.2.2 i] at hu'
  omega


theorem cut_value {a b i j : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hj : j ≤ (decimal b).length) :
    Nat.ofDigits 10 (((decimal a).drop i ++ (decimal b).take j).reverse) =
      (a % 10^((decimal a).length-i))*10^j+b/10^((decimal b).length-j) := by
  simp only [decimal, if_neg ha, if_neg hb, List.length_reverse] at hj ⊢
  rw [List.reverse_append, Nat.ofDigits_append]
  simp only [List.reverse_take, List.reverse_drop, List.reverse_reverse, List.length_reverse,
    List.length_drop]
  rw [show (Nat.digits 10 b).length-((Nat.digits 10 b).length-j)=j by omega]
  rw [← Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide),
      ← Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide)]
  ac_rfl

/-- Decimal arithmetic description of the two-sided cuts in a large transition. -/
theorem comma_iff_cut {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) :
    CommaStep a b k ↔ ∃ u v : ℕ, 0 < u ∧ u ≤ (decimal a).length ∧
      0 < v ∧ v ≤ (decimal b).length ∧
      k = (a % 10^u)*10^v+b/10^((decimal b).length-v) := by
  constructor
  · rintro ⟨i,j,hi,hj,hjb,hk⟩
    exact ⟨_,j, Nat.sub_pos_of_lt hi, Nat.sub_le .., hj,hjb,
      hk.trans (cut_value ha.ne' hb.ne' hjb)⟩
  · rintro ⟨u,v,hu,hua,hv,hvb,hk⟩
    refine ⟨(decimal a).length-u,v,by omega,hv,hvb,?_⟩
    rw [cut_value ha.ne' hb.ne' hvb,show (decimal a).length-((decimal a).length-u)=u by omega]
    exact hk

/-- The actual direction, distance and freshness of a step at a genuine term. -/
theorem choices {a : ℕ → ℕ} (ha : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (i : ℕ) :
    (∃ k, CommaStep (a i) (a (i+1)) k ∧ k ≤ a (i+1) ∧
      a (i+2) = a (i+1) - k ∧ a (i+2) ∉ ({v | ∃ j < i+2, a j = v} : Set ℕ)) ∨
    a (i+2) = a (i+1) + (10*(a i%10) + (decimal (a (i+1))).headD 0) := by
  classical
  let E := {k | CommaStep (a i) (a (i+1)) k ∧ k ≤ a (i+1) ∧ a (i+1)-k ∉ ({v | ∃ j < i+2, a j = v} : Set ℕ)}
  by_cases h : E.Nonempty
  · have fin : E.Finite := (Set.finite_le_nat (a (i+1))).subset fun _ hk => hk.2.1
    have hm := h.csSup_mem fin
    have e : a (i+2) = a (i+1)-sSup E := by
      rw [ha.2.2 i]
      exact if_pos h
    exact Or.inl ⟨_,hm.1,hm.2.1,e,e.symm ▸ hm.2.2⟩
  · rw [ha.2.2 i]
    exact Or.inr (if_neg h)

theorem lead_as_div {b : ℕ} (hb : 0 < b) :
    (decimal b).headD 0 = b/10^((decimal b).length-1) := by
  have hnb : (Nat.digits 10 b) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hb.ne'
  simp [decimal,hb.ne',List.getLast?_eq_some_getLast hnb,
    Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2≤10),List.drop_length_sub_one hnb]

theorem decimal_length {b k : ℕ} (lo : 10^k ≤ b) (hi : b < 10^(k+1)) :
    (decimal b).length = k+1 := by
  have pos : 0 < b := lt_of_lt_of_le (by positivity) lo
  simp only [decimal,if_neg pos.ne',List.length_reverse,Nat.length_digits 10 b (by decide) pos.ne',
             Nat.log_eq_of_pow_le_of_lt_pow lo hi]

end Comma367646

open Finset
namespace Comma367646
variable {a : ℕ → ℕ} {L H G K n i j : ℕ}

/- Count lower exits and parity changes by their launch indices. -/
lemma tally_mono (a : ℕ → ℕ) (L : ℕ) (hle : i ≤ n) :
    ((range i).filter (fun idx => (L ≤ a idx ∧ (a (idx+1) < L ∨ a (idx+1)%2 ≠ a idx%2)))) ⊆ ((range n).filter (fun idx => (L ≤ a idx ∧ (a (idx+1) < L ∨ a (idx+1)%2 ≠ a idx%2)))) :=
  filter_subset_filter _ (range_mono hle)

lemma tally_strict (hle : j ≤ n) (hj : L ≤ a j) (hp : a j%2 ≠ a n%2) :
    (((range j).filter (fun idx => (L ≤ a idx ∧ (a (idx+1) < L ∨ a (idx+1)%2 ≠ a idx%2))))).card < (((range n).filter (fun idx => (L ≤ a idx ∧ (a (idx+1) < L ∨ a (idx+1)%2 ≠ a idx%2))))).card := by
  apply card_lt_card
  refine ⟨tally_mono a L hle,?_⟩
  intro sub
  suffices L ≤ a n ∧ a n%2 = a j%2 from hp this.2.symm
  have keep : ∀ t, j ≤ t → t ≤ n → L ≤ a t ∧ a t%2 = a j%2 := by
    intro t ht
    induction t,ht using Nat.le_induction with
    | base => exact fun _ => ⟨hj,rfl⟩
    | succ t ht ih =>
      intro h
      obtain ⟨g,e⟩ := ih (by omega)
      have nt : ¬ (L ≤ a t ∧ (a (t+1) < L ∨ a (t+1)%2 ≠ a t%2)) := by
        intro bad
        have tt := sub (show t ∈ ((range n).filter (fun idx => (L ≤ a idx ∧ (a (idx+1) < L ∨ a (idx+1)%2 ≠ a idx%2)))) from mem_filter.mpr
          ⟨mem_range.mpr (by omega),bad⟩)
        exact (not_lt_of_ge ht) (mem_range.mp (mem_filter.mp tt).1)
      omega
  exact keep n hle le_rfl

/-- On every upward launch inside the band, suppose some earlier value is
at most G below the launch and has opposite parity. Then each successive
increase of G+99 above the lower boundary needs a new break. -/
theorem band_height (ha : a 0 ≤ L) (hb : ∀ i, a (i+1) ≤ a i+99)
    (hc : ∀ i < n, L ≤ a i → a i < a (i+1) →
      ∃ j < i, a i ≤ a j + G ∧ a j%2 ≠ a i%2) :
    a n ≤ L + (G+99)*((((range n).filter (fun idx => (L ≤ a idx ∧ (a (idx+1) < L ∨ a (idx+1)%2 ≠ a idx%2))))).card+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ha.trans (Nat.le_add_right _ _)
    | succ i =>
      have top := hb i
      have tr : G+99 ≤ (G+99)*((((range (i+1)).filter (fun idx => (L ≤ a idx ∧ (a (idx+1) < L ∨ a (idx+1)%2 ≠ a idx%2))))).card+1) := by
        rw [Nat.mul_succ];omega
      have smaller : ∀ j ≤ i, a j ≤ L+(G+99)*((((range j).filter (fun idx => (L ≤ a idx ∧ (a (idx+1) < L ∨ a (idx+1)%2 ≠ a idx%2))))).card+1) := by
        intro j hj
        exact ih j (by omega) (fun t ht => hc t (by omega))
      by_cases lo : a i < L
      · omega
      by_cases up : a i < a (i+1)
      · obtain ⟨j,hj,hy,hd⟩ := hc i (by omega) (by omega) up
        by_cases ly : a j < L
        · omega
        have st := tally_strict (show j ≤ i by omega) (le_of_not_gt ly) hd
        have mo := card_le_card (tally_mono a L (show i ≤ i+1 by omega))
        have m := Nat.mul_le_mul_left (G+99) (show (((range j).filter (fun idx => (L ≤ a idx ∧ (a (idx+1) < L ∨ a (idx+1)%2 ≠ a idx%2))))).card+1 ≤
          (((range (i+1)).filter (fun idx => (L ≤ a idx ∧ (a (idx+1) < L ∨ a (idx+1)%2 ≠ a idx%2))))).card by omega)
        have q := smaller j (by omega)
        rw [Nat.mul_succ (G+99) (((range (i+1)).filter (fun idx => (L ≤ a idx ∧ (a (idx+1) < L ∨ a (idx+1)%2 ≠ a idx%2))))).card]
        omega
      · have m := card_le_card (tally_mono a L (show i ≤ i+1 by omega))
        exact (le_of_not_gt up).trans ((smaller i le_rfl).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right m _)) _))

/-- Short breaks can be charged injectively to a band of K previously
unseen values immediately below L. -/
theorem tally_bound
    (short : ∀ i < n, (L ≤ a i ∧ (a (i+1) < L ∨ a (i+1)%2 ≠ a i%2)) → a i ≤ a (i+1)+K →
      a (i+1)<L ∧ ∀ t ≤ i, a t ≠ a (i+1)) :
    (((range n).filter (fun idx => (L ≤ a idx ∧ (a (idx+1) < L ∨ a (idx+1)%2 ≠ a idx%2))))).card ≤ (((range n).filter (fun idx => L ≤ a idx ∧ a (idx+1)+K < a idx))).card + K := by
  classical
  let s := ((range n).filter (fun idx => (L ≤ a idx ∧ (a (idx+1) < L ∨ a (idx+1)%2 ≠ a idx%2)))) \ ((range n).filter (fun idx => L ≤ a idx ∧ a (idx+1)+K < a idx))
  have aux : ∀ i ∈ s, L-K ≤ a (i+1) ∧ a (i+1)<L ∧ ∀ t ≤ i, a t ≠ a (i+1) := by
    intro i hi
    obtain ⟨hh,nd⟩ := mem_sdiff.mp hi
    obtain ⟨ii,hb⟩ := mem_filter.mp hh
    have dist : a i ≤ a (i+1)+K := le_of_not_gt fun g =>
      nd (mem_filter.mpr ⟨ii,hb.1,g⟩)
    exact ⟨by have := hb.1;omega,short i (mem_range.mp ii) hb dist⟩
  have sm : s.card ≤ (Ico (L-K) L).card := by
    apply card_le_card_of_injOn (fun i => a (i+1))
    · intro i hi
      exact mem_Ico.mpr ⟨(aux i hi).1,(aux i hi).2.1⟩
    · intro i hi j hj eq
      rcases lt_trichotomy i j with lt|e|gt
      · exact False.elim ((aux j hj).2.2 (i+1) lt eq)
      · exact e
      · exact False.elim ((aux i hi).2.2 (j+1) gt eq.symm)
  rw [Nat.card_Ico] at sm
  have sub : ((range n).filter (fun idx => (L ≤ a idx ∧ (a (idx+1) < L ∨ a (idx+1)%2 ≠ a idx%2)))) ⊆ ((range n).filter (fun idx => L ≤ a idx ∧ a (idx+1)+K < a idx)) ∪ s := by
    intro i hi
    by_cases p : i ∈ ((range n).filter (fun idx => L ≤ a idx ∧ a (idx+1)+K < a idx))
    · exact mem_union_left _ p
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,p⟩)
  have b := (card_le_card sub).trans (card_union_le _ _)
  omega

end Comma367646

open OMA.S_oeis_a367646
namespace Comma367646
variable {k r b u v : ℕ}

/-- A long band whose first k+1 digits are 2, k−1 zeros, then 1 (k>0). -/
lemma band_digits (lo : (2*10^k+1)*10^r ≤ b) (hi : b < (2*10^k+2)*10^r) :
    (decimal b).length = k+r+1 ∧ b/10^r=2*10^k+1 := by
  have p : 0 < (10:ℕ)^k := by positivity
  have low := (Nat.mul_le_mul_right (10^r) (show 10^k ≤ 2*10^k+1 by omega)).trans lo
  have high := hi.trans_le (Nat.mul_le_mul_right (10^r) (show 2*10^k+2 ≤ 10^k*10 by omega))
  rw [←pow_add] at low
  rw [Nat.mul_right_comm,←pow_add,←pow_succ] at high
  exact ⟨decimal_length low high,Nat.div_eq_of_lt_le lo hi⟩

lemma band_lead (hk : 0 < k) (lo : (2*10^k+1)*10^r ≤ b) (hi : b < (2*10^k+2)*10^r) :
    (decimal b).headD 0 = 2 := by
  obtain ⟨e,z⟩ := band_digits lo hi
  have p : 10 ≤ (10:ℕ)^k := Nat.le_self_pow hk.ne' _
  rw [lead_as_div (lt_of_lt_of_le (by positivity) lo),e, Nat.add_sub_cancel,
    Nat.add_comm k r,pow_add,← Nat.div_div_eq_div_mul,z]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

lemma band_even (lo : (2*10^k+1)*10^r ≤ b) (hi : b < (2*10^k+2)*10^r)
    (hu : 0 < u) (hc : CommaStep u b v) (hs : v ≤ 2*10^k) : v%2 = 0 := by
  obtain ⟨e,z⟩ := band_digits lo hi
  have bp : 0 < b := lt_of_lt_of_le (by positivity) lo
  obtain ⟨i,j,_,_,hj,_,eq⟩ := (comma_iff_cut hu bp).mp hc
  rw [e] at eq
  have small : j ≤ k := by
    by_contra! g
    have pw : (10:ℕ)^(k+r+1-j) ≤ 10^r := Nat.pow_le_pow_right (by decide) (by omega)
    have d : b/10^r ≤ b/10^(k+r+1-j) := Nat.div_le_div_left pw (by positivity)
    omega
  have hq : b/10^(k+r+1-j) = 2*10^(j-1) := by
    rw [show k+r+1-j = r+(k+1-j) by omega,pow_add, ←Nat.div_div_eq_div_mul,z]
    have h : 1 < (10:ℕ)^(k+1-j) := Nat.one_lt_pow (by omega) (by decide)
    have fac : 10^k = 10^(j-1)*(10:ℕ)^(k+1-j) := by
      rw [←pow_add,show j-1+(k+1-j)=k by omega]
    apply Nat.div_eq_of_lt_le
    · rw [mul_assoc,←fac];omega
    · rw [Nat.add_mul,Nat.one_mul,mul_assoc,←fac];omega
  rw [hq,show (10:ℕ)^j = 10^(j-1)*10 by rw [←pow_succ,show j-1+1=j by omega],
    ←mul_assoc] at eq
  omega

/-- The suffix of length one and the prefix of length k+1 give a bounded
odd cut, independent of how the current number was reached. -/
lemma band_odd (lo : (2*10^k+1)*10^r ≤ b) (hi : b < (2*10^k+2)*10^r)
    (hu : 0 < u) : ∃ g, CommaStep u b g ∧ g%2 = 1 ∧ g ≤ 92*10^k+1 := by
  obtain ⟨e,z⟩ := band_digits lo hi
  have bp : 0 < b := lt_of_lt_of_le (by positivity) lo
  have hnu : Nat.digits 10 u ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hu.ne'
  have sl : 0 < (decimal u).length := by
    simpa [decimal,hu.ne'] using List.length_pos_iff.mpr hnu
  refine ⟨(u%10)*10^(k+1)+(2*10^k+1),(comma_iff_cut hu bp).mpr
    ⟨1,k+1,by decide,sl,by omega,by omega,?_⟩,?_,?_⟩
  · rw [pow_one,e,show k+r+1-(k+1)=r by omega,z]
  · rw [pow_succ,←mul_assoc];omega
  · have m := Nat.mul_le_mul_right (10^(k+1)) (show u%10 ≤ 9 by omega)
    rw [pow_succ] at m ⊢
    omega

end Comma367646

open OMA.S_oeis_a367646 Finset
namespace Comma367646
variable {k r i n : ℕ} {a : ℕ → ℕ}

lemma inside_band (ha : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (hr : 2 ≤ r)
    (lo : (2*10^k+1)*10^r ≤ a i) : 2 ≤ i ∧ 92*10^k+1 ≤ a i := by
  have h : 100 ≤ (10:ℕ)^r := Nat.pow_le_pow_right (n:=10) (by decide) hr
  have z := (Nat.mul_le_mul_left (2*10^k+1) h).trans lo
  have : 0 < (10:ℕ)^k := by positivity
  refine ⟨?_,by omega⟩
  by_contra! g
  rcases (show i=0 ∨ i=1 by omega) with e|e
  · rw [e,ha.1] at z;omega
  · rw [e,ha.2.1] at z;omega

lemma ascent_opposite (ha : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (hr : 2 ≤ r)
    (lo : (2*10^k+1)*10^r ≤ a i) (hi : a i < (2*10^k+2)*10^r)
    (up : a i < a (i+1)) :
    ∃ j < i, a i ≤ a j+(92*10^k+1) ∧ a j%2 ≠ a i%2 := by
  have h := inside_band ha hr lo
  obtain ⟨s,rfl⟩ : ∃ s, i=s+1 := ⟨i-1,by omega⟩
  have hu : 0 < a s := by
    have := positive ha (s-1)
    rwa [show s-1+1=s by omega] at this
  obtain ⟨g,step,odd,lim⟩ := band_odd lo hi hu
  obtain ⟨j,hj,eq⟩ := ascent_captures ha s g step (by omega) up
  have ne : j ≠ s+1 := by intro e;rw [e] at eq;omega
  exact ⟨j,by omega,by omega,by omega⟩

lemma exit_fresh (ha : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (hk : 0 < k) (hr : 2 ≤ r)
    (hi : a i < (2*10^k+2)*10^r)
    (hb : (((2*10^k+1)*10^r) ≤ a i ∧ (a (i+1) < ((2*10^k+1)*10^r) ∨ a (i+1)%2 ≠ a i%2)))
    (hs : a i ≤ a (i+1)+2*10^k) :
    a (i+1)<(2*10^k+1)*10^r ∧ ∀ t ≤ i, a t ≠ a (i+1) := by
  obtain ⟨lo,br⟩ := hb
  have h := inside_band ha hr lo
  obtain ⟨s,rfl⟩ : ∃ s, i=s+1 := ⟨i-1,by omega⟩
  have hu : 0 < a s := by
    have := positive ha (s-1)
    rwa [show s-1+1=s by omega] at this
  rw [show s+1+1=s+2 by omega] at hs br ⊢
  rcases choices ha s with ⟨g,step,le,eq,fresh⟩|up
  · have hess : g ≤ 2*10^k := by omega
    have ev := band_even lo hi hu step hess
    exact ⟨by omega,fun t ht e => fresh ⟨t,by omega,e⟩⟩
  · rw [band_lead hk lo hi] at up
    omega

theorem band_bound (ha : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (hk : 0 < k) (hr : 2 ≤ r)
    (first : ∀ i < n, a i < (2*10^k+2)*10^r)
    (reached : (2*10^k+2)*10^r ≤ a n) :
    10^r ≤ (92*10^k+100)*
      ((((range n).filter (fun idx => ((2*10^k+1)*10^r) ≤ a idx ∧ a (idx+1)+(2*10^k) < a idx))).card+2*10^k+1) := by
  let L := (2*10^k+1)*10^r
  have cnt : (((range n).filter (fun idx => (L ≤ a idx ∧ (a (idx+1) < L ∨ a (idx+1)%2 ≠ a idx%2))))).card ≤ (((range n).filter (fun idx => L ≤ a idx ∧ a (idx+1)+(2*10^k) < a idx))).card+2*10^k :=
    tally_bound fun i hi => exit_fresh ha hk hr (first i hi)
  have ht : a n ≤ L+(92*10^k+1+99)*((((range n).filter (fun idx => (L ≤ a idx ∧ (a (idx+1) < L ∨ a (idx+1)%2 ≠ a idx%2))))).card+1) :=
    band_height (by rw [ha.1];exact Nat.zero_le _) (ascent_bound ha)
      (fun i hi lo => ascent_opposite ha hr lo (first i hi))
  have m := Nat.mul_le_mul_left (92*10^k+100) (Nat.add_le_add_right cnt 1)
  have p : (2*10^k+2)*10^r = L+10^r := by unfold L;ring
  rw [p] at reached
  rw [show 92*10^k+1+99=92*10^k+100 by omega] at ht
  exact (Nat.le_of_add_le_add_left (reached.trans ht)).trans m

theorem first_time (ha : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (H : ℕ) :
    ∃ n, (∀ i<n, a i < H) ∧ H ≤ a n := by
  classical
  obtain ⟨N,h⟩ := escape ha H
  have e : ∃ n, H ≤ a n := ⟨N,(h N le_rfl).le⟩
  exact ⟨Nat.find e,fun i hi => lt_of_not_ge (Nat.find_min e hi),Nat.find_spec e⟩

/-- Arbitrarily many genuinely long drops, before the first crossing, in
each prescribed band. The source indices are counted, without repetitions. -/
theorem many_long (ha : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (k s : ℕ) (hk : 0 < k) :
    ∃ n, (∀ i<n, a i < (2*10^k+2)*10^(k+k+3+s)) ∧
    (2*10^k+2)*10^(k+k+3+s) ≤ a n ∧
    7*10^k*10^s ≤ (((range n).filter (fun idx => ((2*10^k+1)*10^(k+k+3+s)) ≤ a idx ∧ a (idx+1)+(2*10^k) < a idx))).card := by
  obtain ⟨n,f,h⟩ := first_time ha ((2*10^k+2)*10^(k+k+3+s))
  refine ⟨n,f,h,?_⟩
  have low := band_bound (k:=k) (r:=k+k+3+s) ha hk (by omega) f h
  let t := (10:ℕ)^k
  let z := (10:ℕ)^s
  let c := (((range n).filter (fun idx => ((2*10^k+1)*10^(k+k+3+s)) ≤ a idx ∧ a (idx+1)+(2*10^k) < a idx))).card
  have t0 : 10 ≤ t := Nat.le_self_pow hk.ne' _
  have z0 : 1 ≤ z := by unfold z;exact Nat.one_le_pow _ _ (by decide)
  have tz : t ≤ t*z := Nat.le_mul_of_pos_right _ z0
  have qq : (10:ℕ)^(k+k+3+s) = 1000*t*(t*z) := by
    unfold t z;rw [pow_add,pow_add,pow_add];ring
  change 10^(k+k+3+s) ≤ (92*t+100)*(c+2*t+1) at low
  rw [qq] at low
  change 7*t*z ≤ c
  by_contra! lt
  have n1 : 92*t+100 ≤ 102*t := by omega
  have n2 : c+2*t+1 ≤ 9*(t*z) := by rw [mul_assoc] at lt;omega
  have m := low.trans (Nat.mul_le_mul n1 n2)
  have pos : 0 < t*(t*z) := by positivity
  nlinarith only [m,pos]

end Comma367646

open Finset
namespace Comma367646
variable {a : ℕ → ℕ} {k p n : ℕ}

/-- One band of a fixed total width gives a fixed lower bound on the sum
of squared drops, independently of the location of the first odd digit. -/
theorem one_band (ha : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (hk : 0 < k) (hp : k+k+k ≤ p)
    (h : 10^(p+4) ≤ a n) :
    ∃ S : Finset ℕ, S ⊆ range n ∧
      (∀ i ∈ S, 2000*10^p + 10^(p+3-k) ≤ a i ∧ a i < 2000*10^p + 2*10^(p+3-k)) ∧
      28*10^p ≤ ∑ i ∈ S, (a i - a (i+1))^2 := by
  let s := p-(k+k+k)
  let r := k+k+3+s
  let b := (10:ℕ)^p
  let t := (10:ℕ)^k
  let q := (10:ℕ)^r
  have er : r=p+3-k := by unfold r s;omega
  have qt : t*q = 1000*b := by
    unfold t q b
    rw [←pow_add, show k+r=p+3 by omega,pow_add];ring
  have q0 : q ≤ t*q := Nat.le_mul_of_pos_left _ (by unfold t;positivity)
  have htop : (2*t+2)*q ≤ a n := by
    apply le_trans _ h
    rw [pow_add]
    change (2*t+2)*q ≤ b*10000
    rw [add_mul,mul_assoc]
    omega
  obtain ⟨j,before,_,many⟩ := many_long ha k s hk
  have hj : j ≤ n := le_of_not_gt fun lt => (not_lt_of_ge htop) (before n lt)
  let S := ((range j).filter (fun idx => ((2*t+1)*q) ≤ a idx ∧ a (idx+1)+(2*t) < a idx))
  change 7*t*10^s ≤ S.card at many
  have prop : ∀ i ∈ S, i<j ∧ (2*t+1)*q ≤ a i ∧ a (i+1)+2*t < a i := by
    intro i hi
    exact ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  refine ⟨S,fun i hi => mem_range.mpr ((prop i hi).1.trans_le hj),?_,?_⟩
  · intro i hi
    obtain ⟨ii,low,_⟩ := prop i hi
    have up : a i < (2*t+2)*q := before i ii
    rw [←er]
    change 2000*b+q ≤ a i ∧ a i < 2000*b+2*q
    rw [add_mul,mul_assoc,one_mul] at low
    rw [add_mul,mul_assoc] at up
    omega
  · have lb : 28*10^p = (7*t*10^s)*(2*t)^2 := by
      have ps : 10^p=t*t*t*10^s := by
        unfold t
        rw [←pow_add,←pow_add,←pow_add,show k+k+k+s=p by unfold s;omega]
      rw [ps];ring
    rw [lb]
    apply le_trans (Nat.mul_le_mul_right _ many)
    have small : ∑ _i ∈ S, (2*t)^2 = S.card*(2*t)^2 := by simp
    rw [←small]
    apply sum_le_sum
    intro i hi
    have := (prop i hi).2.2
    exact Nat.pow_le_pow_left (by omega) 2

theorem bands (ha : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (hp : k+k+k ≤ p)
    (h : 10^(p+4) ≤ a n) :
    ∃ S : Finset ℕ, S ⊆ range n ∧
      (∀ i ∈ S, 2000*10^p + 10^(p+3-k) ≤ a i) ∧
      28*k*10^p ≤ ∑ i ∈ S, (a i - a (i+1))^2 := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨S,ss,zs,hs⟩ := ih (by omega)
    obtain ⟨T,tt,zt,ht⟩ := one_band ha (Nat.succ_pos k) hp h
    rw [Nat.succ_eq_add_one] at zt
    have cut : 2*10^(p+3-(k+1)) ≤ (10:ℕ)^(p+3-k) := by
      rw [show p+3-k=p+3-(k+1)+1 by omega,pow_succ];omega
    have dis : Disjoint S T := by
      apply disjoint_left.mpr
      intro i iS iT
      have := zs i iS
      have := (zt i iT).2
      omega
    refine ⟨S ∪ T,union_subset ss tt,?_,?_⟩
    · intro i hi
      rcases mem_union.mp hi with g|g
      · have := zs i g;omega
      · exact (zt i g).1
    · rw [sum_union dis]
      exact (show 28*(k+1)*10^p = 28*k*10^p + 28*10^p by ring).le.trans (Nat.add_le_add hs ht)

theorem energy_bound (ha : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (hp : k+k+k ≤ p)
    (h : 10^(p+4) ≤ a n) :
    28*k*10^p ≤ ∑ i ∈ range n, (a i - a (i+1))^2 := by
  obtain ⟨S,sub,_,energy⟩ := bands ha hp h
  exact energy.trans (sum_le_sum_of_subset sub)

end Comma367646

open Finset

namespace Comma367646
variable {a : ℕ → ℕ} {k p n : ℕ}

lemma tangent_nat (d m : ℕ) : 2*m*d ≤ d^2 + m^2 := by
  rcases le_total d m with l|l
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    nlinarith [Nat.zero_le (r^2)]
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    nlinarith [Nat.zero_le (r^2)]

lemma fresh_if_down (ha : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (h : a (n+1) ≤ a n) :
    a (n+1) ∉ (range (n+1)).image a := by
  cases n with
  | zero => rw [ha.1,ha.2.1] at h;omega
  | succ n =>
    rw [show n+1+1=n+2 by omega] at h ⊢
    rcases progress ha n with ⟨ne,_⟩|⟨up,_⟩
    · intro z
      obtain ⟨i,hi,e⟩ := mem_image.mp z
      exact ne ⟨i,mem_range.mp hi,e⟩
    · omega

/-- Time is controlled by squared drops plus the number of distinct
vertices. A down-step uses a fresh vertex, an up-step advances by at least one. -/
lemma time_bound (ha : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (m n : ℕ) :
    2*m*n ≤ 2*m*a n + (∑ i ∈ range n, (a i - a (i+1))^2) +
      (m^2+2*m)*((range (n+1)).image a).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ (2*m) n, sum_range_succ,
      range_add_one,image_insert]
    by_cases h : a (n+1) ≤ a n
    · rw [card_insert_of_notMem (fresh_if_down ha h),Nat.mul_succ (m^2+2*m)]
      have u := tangent_nat (a n-a (n+1)) m
      have shift : 2*m*a (n+1)+2*m*(a n-a (n+1)) = 2*m*a n := by
        rw [←mul_add,Nat.add_sub_of_le h]
      omega
    · have c := card_le_card (subset_insert (a (n+1)) ((range (n+1)).image a))
      have c' := Nat.mul_le_mul_left (m^2+2*m) c
      have adv := Nat.mul_le_mul_left (2*m) (show a n+1 ≤ a (n+1) by omega)
      rw [Nat.mul_succ] at adv
      omega

lemma max_index (a : ℕ → ℕ) (n : ℕ) :
    ∃ j ≤ n, ∀ i ≤ n, a i ≤ a j := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i h => by rw [show i=0 by omega]⟩
  | succ n ih =>
    obtain ⟨j,hj,v⟩ := ih
    rcases le_total (a (n+1)) (a j) with l|l
    · refine ⟨j,by omega,fun i hi => ?_⟩
      rcases hi.eq_or_lt with rfl|ii
      · exact l
      · exact v i (by omega)
    · refine ⟨n+1,le_rfl,fun i hi => ?_⟩
      rcases hi.eq_or_lt with rfl|ii
      · exact le_rfl
      · exact (v i (by omega)).trans l

theorem large_peak (ha : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (m k n : ℕ)
    (cost : (m^2+4*m)*100000 ≤ 28*k)
    (peak : 10^(k+k+k+4) ≤ a n) :
    m*n ≤ ∑ i ∈ range n, (a i - a (i+1))^2 := by
  obtain ⟨j,hj,mx⟩ := max_index a n
  let p := Nat.log 10 (a j) - 4
  have reached := peak.trans (mx n le_rfl)
  have l : k+k+k+4 ≤ Nat.log 10 (a j) :=
    Nat.le_log_of_pow_le (by decide) reached
  have lp : Nat.log 10 (a j)=p+4 := by unfold p;omega
  have hg : a j ≠ 0 := (lt_of_lt_of_le (by positivity) reached).ne'
  have lo := Nat.pow_log_le_self 10 hg
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 10) (a j)
  rw [lp] at lo hi
  have col := energy_bound ha (show k+k+k ≤ p by omega) lo
  let E := ∑ i ∈ range n, (a i - a (i+1))^2
  let U := (100000:ℕ)*10^p
  have ceil : 10^(p+4+1)=U := by
    unfold U
    rw [show p+4+1=p+5 by omega,pow_add];ring
  rw [ceil] at hi
  have bound : (m^2+4*m)*U ≤ E := by
    unfold U E
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right _ cost).trans (col.trans (sum_le_sum_of_subset (range_mono hj)))
  have seen : ((range (n+1)).image a).card ≤ U := by
    have sub : (range (n+1)).image a ⊆ range U := by
      intro x hx
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
      exact mem_range.mpr ((mx i (Nat.le_of_lt_succ (mem_range.mp hi'))).trans_lt hi)
    exact (card_le_card sub).trans_eq (card_range _)
  have t := time_bound ha m n
  have q1 := Nat.mul_le_mul_left (m^2+2*m) seen
  have q2 := Nat.mul_le_mul_left (2*m) ((mx n le_rfl).trans hi.le)
  have share : (m^2+2*m)*U + 2*m*U = (m^2+4*m)*U := by ring
  change m*n ≤ E
  change 2*m*n ≤ 2*m*a n + E + (m^2+2*m)*((range (n+1)).image a).card at t
  rw [mul_assoc] at t
  omega

/-- The mean squared backward jump diverges to positive infinity. This
integer formulation is uniform over all sufficiently late prefixes. -/
theorem divergent_mean (ha : (a 0=0 ∧ a 1=1 ∧ ∀ t : ℕ, a (t+2) =
    nextTerm (a t) (a (t+1)) {v | ∃ j < t+2, a j = v})) (m : ℕ) :
    ∃ N, ∀ n ≥ N, m*n ≤ ∑ i ∈ range n, (a i - a (i+1))^2 := by
  let k := (m^2+4*m)*100000
  obtain ⟨N,hN⟩ := escape ha (10^(k+k+k+4))
  exact ⟨N,fun n hn => large_peak ha m k n (by unfold k;omega) (hN n hn).le⟩

end Comma367646

open OMA.S_oeis_a367646 Finset
namespace OMA.R_oeis_a367646_R2
open Comma367646

/-- Quadratic control of the excess of a downward jump over its landing value.
This condition does not test coverage or prescribe any value of the sequence. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 0 → a 1 = 1 →
    (∀ i : ℕ, a (i+2) =
      nextTerm (a i) (a (i+1)) {v | ∃ j < i+2, a j = v}) →
    ∃ C : ℕ, ∀ n : ℕ, (∑ i ∈ range n, (a i - 2*a (i+1))^2) ≤ C*n

/-- Stop measuring a downward jump once its length reaches the landing
value. The squared excess of this capped length over the size of the
initial interval already seen should have bounded mean along an unbounded
sequence of horizons. No fixed horizon or exceptional set is stipulated. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 0 → a 1 = 1 →
    (∀ i : ℕ, a (i+2) =
      nextTerm (a i) (a (i+1)) {v | ∃ j < i+2, a j = v}) →
    let missing := fun i : ℕ => sInf {m : ℕ | ∀ t ≤ i, a t ≠ m}
    ∃ C : ℕ, ∀ N : ℕ, ∃ n ≥ N,
      (∑ i ∈ range n, (min (a i - a (i+1)) (a (i+1)) - missing i)^2) ≤ C*n

lemma three_squares (d x y m : ℕ) (h : d ≤ x+y+m) :
    d^2 ≤ 3*x^2 + 3*y^2 + 3*m^2 := by
  refine (Nat.pow_le_pow_left h 2).trans ?_
  nlinarith only [tangent_nat y x,tangent_nat m x,tangent_nat m y]

theorem missing_budget (a : ℕ → ℕ) (m : ℕ)
    (omitted : ∀ t, a t ≠ m) (n : ℕ) :
    let missing := fun i : ℕ => sInf {m : ℕ | ∀ t ≤ i, a t ≠ m}
    (∑ i ∈ range n, (a i - a (i+1))^2) ≤
      3*(∑ i ∈ range n, (a i - 2*a (i+1))^2) +
      3*(∑ i ∈ range n, (min (a i-a (i+1)) (a (i+1)) - missing i)^2) +
      n*(3*m^2) := by
  intro missing
  have h (i : ℕ) : missing i ≤ m := Nat.sInf_le (show m ∈ {y : ℕ | ∀ t ≤ i, a t ≠ y}
    from fun t _ => omitted t)
  rw [mul_sum,mul_sum,←sum_add_distrib,
    show n*(3*m^2) = ∑ _i ∈ range n, 3*m^2 by simp,←sum_add_distrib]
  exact sum_le_sum fun i _ => three_squares _ _ _ _ (by have := h i;omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a367646.main := by
  intro h1 h2 a z o rule m
  by_contra! absent
  obtain ⟨D,big⟩ := h1 a z o rule
  obtain ⟨C,low⟩ := h2 a z o rule
  obtain ⟨N,g⟩ := divergent_mean (a:=a) ⟨z,o,rule⟩ (3*D+3*C+3*m^2+1)
  obtain ⟨n,hn,small⟩ := low (N+1)
  have f := g n (by omega)
  have u := missing_budget a m absent n
  have ext := big n
  simp only [add_mul,one_mul,mul_assoc] at f
  rw [mul_comm n (3*m^2),mul_assoc 3 (m^2) n] at u
  omega

end OMA.R_oeis_a367646_R2
