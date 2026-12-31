import OMAReductions.R_oeis_a301743_R1_H2_R2_H2_R1
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-!
# A301743. Finite right branching from significant parts and rare trailing zeroes

Credit: @Magicalliuning (Liuning Peng), with Antigravity (Gemini).
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The queue law and power-scale growth formulation are from @bjquinn, PR 385781
(following @brennanmceachran and @qxy2003); the finite right-branching target
is `R1.H2.R2.H2.R1.H1` (PR 400172), and the significant-part / trailing-zero
sample estimates are adapted from `Parts.lean` (PR 400491) and `Growth.lean` in
https://github.com/Magicalliuning/math-research-supplements/tree/15c7e63/increments/sum301.

Reduces the open finite right-branching leaf `oeis-a301743.R1.H2.R2.H2.R1.H1`
directly to two concrete finite-sample estimates at scale `Q²` (`Q = bᵏ`,
`R = (b - 1)ᵏ`):
* `H1`: arbitrarily large scales have more than `10 Q R` post-seed sampled
  terms with significant part in `[10, Q²)`.
* `H2`: eventually at most `Q R` post-seed sampled terms are divisible by
  `10^(⌊Q/R⌋)`.

Both hypotheses remain open.
-/

namespace OMA.R_oeis_a301743_R1_H2_R2_H2_R1_H1_R1

open OMA.S_oeis_a301743
open scoped Classical

private noncomputable def levels (P : ℕ → Prop) (n : ℕ) : Finset ℕ :=
  (Finset.range (10^n)).filter P

private noncomputable def incomplete (P : ℕ → Prop) (n : ℕ) : Finset ℕ :=
  (levels P n).filter (fun x => ∃ d < 10, ¬ P (10*x+d))

private theorem children (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10)) (n : ℕ) :
    (incomplete P n).card + (levels P (n+1)).card ≤ 10*(levels P n).card := by
  let U := levels P n ×ˢ Finset.range 10
  let V := U.filter (fun z => P (10*z.1+z.2))
  have h1 : incomplete P n ⊆ (U \ V).image Prod.fst := by
    intro x hx
    simp only [incomplete, Finset.mem_filter] at hx
    obtain ⟨h, d, hd, hno⟩ := hx
    exact Finset.mem_image.mpr ⟨(x, d), Finset.mem_sdiff.mpr
      ⟨Finset.mem_product.mpr ⟨h, Finset.mem_range.mpr hd⟩,
        fun hv => hno (Finset.mem_filter.mp hv).2⟩, rfl⟩
  have h2 : levels P (n+1) ⊆ V.image (fun z => 10*z.1+z.2) := by
    intro x hx
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hx
    have he : 10*(x/10)+x%10 = x := by omega
    have hq : x/10 < 10^n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by
      rw [← pow_succ]; exact Finset.mem_range.mp hr)
    refine Finset.mem_image.mpr ⟨(x/10, x%10), Finset.mem_filter.mpr ⟨?_, ?_⟩, he⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hq, closed x hp⟩, Finset.mem_range.mpr (by omega)⟩
    · change P (10*(x/10)+x%10)
      rwa [he]
  have h := Nat.add_le_add ((Finset.card_le_card h1).trans Finset.card_image_le)
    ((Finset.card_le_card h2).trans Finset.card_image_le)
  rw [Finset.card_sdiff_add_card_eq_card (show V ⊆ U from Finset.filter_subset _ _)] at h
  simpa only [U, Finset.card_product, Finset.card_range, Nat.mul_comm 10] using h

private theorem capacity (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10)) (n t : ℕ) :
    (levels P (n+t)).card ≤ 10^t * (levels P n).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, pow_succ', Nat.mul_assoc]
    exact (Nat.le_trans (Nat.le_add_left _ _) (children P closed (n+t))).trans
      (Nat.mul_le_mul_left 10 ih)

private theorem block_gap (P : ℕ → Prop) (closed : ∀ x, P x → P (x/10))
    (L h w : ℕ) (hwpos : 0 < w) (large : L*w+w ≤ 10^h)
    (poor : ∀ n ≥ h, (levels P n).card ≤ L*((incomplete P n).card+1)) :
    ∀ j : ℕ, (levels P ((h+1)*(j+1))).card + w ≤ (10^(h+1)-1)^(j+1) + 1 := by
  have power (j : ℕ) : 0 < (10^(h+1)-1)^j := by
    have : 1 < 10^(h+1) := Nat.one_lt_pow (by omega) (by decide)
    exact Nat.pow_pos (by omega)
  have step (j : ℕ)
      (prev : (levels P ((h+1)*j)).card ≤ (10^(h+1)-1)^j) :
      (levels P ((h+1)*(j+1))).card + w ≤ (10^(h+1)-1)^(j+1) + 1 := by
    let J := (10^(h+1)-1)^j
    let n := (h+1)*j + h
    have hj : 0 < J := power j
    have cap : (levels P n).card ≤ 10^h*J :=
      (capacity P closed _ _).trans (Nat.mul_le_mul_left _ prev)
    have limit : (levels P (n+1)).card + w*J ≤ 10*(10^h*J) := by
      have hc := children P closed n
      by_cases ok : w*J ≤ (incomplete P n).card
      · omega
      · have hr := Nat.mul_le_mul_left L
          (show (incomplete P n).card+1 ≤ w*J by omega)
        have low := (poor n (by unfold n; omega)).trans hr
        have top := Nat.mul_le_mul_right J large
        rw [Nat.add_mul, Nat.mul_assoc] at top
        omega
    have eq : (10^(h+1)-1)^(j+1) + J = 10*(10^h*J) := by
      have ep : (10^(h+1)-1).succ = 10^(h+1) :=
        Nat.sub_add_cancel (Nat.pow_pos (by decide : 0 < 10))
      rw [pow_succ', show (10^(h+1)-1)^j = J from rfl, ← Nat.succ_mul,
        ep, pow_succ', Nat.mul_assoc]
    have hw : w + J ≤ w*J + 1 := by
      have hmul := Nat.mul_le_mul_right J (show 1 ≤ w by omega)
      have hsub := Nat.mul_le_mul_left (w-1) (show 1 ≤ J by omega)
      rw [Nat.mul_one, Nat.sub_mul, Nat.one_mul] at hsub
      omega
    rw [Nat.mul_succ, show (h+1)*j+(h+1) = n+1 by unfold n; omega]
    omega
  intro j
  induction j with
  | zero =>
    apply step
    simpa [levels] using Finset.card_filter_le (Finset.range (10^((h+1)*0))) P
  | succ j ih =>
    apply step
    omega

private def sample (a : ℕ → ℕ) (r N x : ℕ) : Prop :=
  ∃ i, r ≤ i ∧ i < N ∧ (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse

private theorem sample_closed (a : ℕ → ℕ) (r N x : ℕ) (h : sample a r N x) :
    sample a r N (x/10) := by
  by_cases hx : x = 0
  · simpa only [hx, Nat.zero_div] using h
  obtain ⟨i, hi, hiN, hw⟩ := h
  have e : Nat.digits 10 x = x%10 :: Nat.digits 10 (x/10) := by
    have eq := Nat.digits_add 10 (by decide) (x%10) (x/10) (by omega) (by omega)
    rwa [Nat.mod_add_div] at eq
  refine ⟨i, hi, hiN, List.IsPrefix.trans ?_ hw⟩
  rw [e, List.reverse_cons]
  exact ⟨_, rfl⟩

private theorem sample_cutoff (a : ℕ → ℕ) (r D : ℕ) :
    ∃ N, ∀ i ≥ r, a i < D → sample a r N (a i) := by
  have find (x : ℕ) : ∃ j, (∃ i ≥ r, a i = x) → r ≤ j ∧ a j = x := by
    by_cases h : ∃ i ≥ r, a i = x
    · obtain ⟨j, hj, hx⟩ := h
      exact ⟨j, fun _ => ⟨hj, hx⟩⟩
    · exact ⟨0, fun hh => (h hh).elim⟩
  choose f hf using find
  refine ⟨(Finset.range D).sup f + 1, ?_⟩
  intro i hi ha
  obtain ⟨hj, hf'⟩ := hf (a i) ⟨i, hi, rfl⟩
  exact ⟨f (a i), hj, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.mpr ha)), by rw [hf']⟩

private theorem growth_to_branching (a : ℕ → ℕ)
    (growth : ∀ b : ℕ, 1 < b → ∃ k : ℕ, ∀ S : Finset ℕ,
      (∀ i, a i < b^k → a i ∈ S) → (b-1)^k < S.card)
    (r L K : ℕ) :
    ∃ n ≥ K, ∃ N, L * ((incomplete (sample a r N) n).card + 1) <
      (levels (sample a r N) n).card := by
  by_contra! bad
  let w := r+1
  let h := K + (L*w+w)
  have large : L*w+w ≤ 10^h :=
    le_trans (Nat.le_add_left _ K) (Nat.lt_pow_self (by decide : 1 < 10)).le
  have base : 1 < 10^(h+1) := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨k, hk⟩ := growth _ base
  cases k with
  | zero =>
    have hn := hk {0} (by intro i hi; simp at hi; simp [show a i = 0 by omega])
    simp at hn
  | succ j =>
    let t := (h+1)*(j+1)
    obtain ⟨N, hN⟩ := sample_cutoff a r (10^t)
    let P := sample a r N
    let T := (Finset.range r).image a
    have count : T.card ≤ r := Finset.card_image_le.trans (by simp)
    have hs : (10^(h+1)-1)^(j+1) < (T ∪ levels P t).card := by
      apply hk
      intro i hi
      rw [← pow_mul] at hi
      by_cases hri : i < r
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hri, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hi, hN i (by omega) hi⟩)
    have cap := (Finset.card_union_le T (levels P t)).trans (Nat.add_le_add_left
      (le_refl (levels P t).card) T.card)
    have ub := block_gap P (sample_closed a r N) L h w (by unfold w; omega) large
      (fun n hn => bad n (le_trans (Nat.le_add_right K _) hn) N) j
    change (levels P t).card + (r+1) ≤ (10^(h+1)-1)^(j+1) + 1 at ub
    omega

private theorem parent_lt {a : ℕ → ℕ} {n y t : ℕ} (h : a (n+1) = 10^t*y) (hy : 10 ≤ y) :
    y/10 < a (n+1) := by
  rw [h]
  exact lt_of_lt_of_le (by omega : y/10 < y) (Nat.le_mul_of_pos_left _ (by positivity))

private theorem parent_hit {a : ℕ → ℕ} {n y t r : ℕ}
    (h : a (n+1) = 10^t*y) (hy : 10 ≤ y) (hz : y % 10 ≠ 0) :
    let D := fun x : ℕ => (Nat.digits 10 x).reverse
    let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0::v
    C r (a (n+1)) →
    (∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n+1) ≤ x) →
    ∃ i ≤ n, a i = y/10 := by
  intro D C hc least
  obtain ⟨u, hu, _⟩ := hc
  have e : D (a (n+1)) = D (y/10) ++ y%10 :: List.replicate t 0 := by
    have hh := Nat.digits_append_zeroes_append_digits (b:=10) (k:=t)
      (n:=0) (by decide) (show 0 < y by omega)
    simp only [Nat.digits_zero, List.length_nil, Nat.zero_add, List.nil_append] at hh
    have hd := Nat.digits_add 10 (by decide) (y%10) (y/10) (by omega) (Or.inl hz)
    rw [Nat.mod_add_div] at hd
    unfold D
    rw [h, ← hh, hd, List.reverse_append, List.reverse_cons, List.reverse_replicate, List.append_assoc]
    rfl
  have hh : C r (y/10) := by
    refine ⟨y%10 :: (List.replicate t 0 ++ u), ?_, by simp [hz]⟩
    rw [hu, e, List.append_assoc, List.cons_append]
  by_contra hno
  exact (parent_lt h hy).not_ge (least _ (by omega) hh (fun i hi h' => hno ⟨i, hi, h'⟩))

/-- At arbitrarily large sample scales `Q²` (`Q = bᵏ`, `R = (b - 1)ᵏ`), more than
`10 Q R` post-seed sampled values have a significant part in `[10, Q²)`. -/
def H1 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0::v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1,109,878,8,6,14,20,3,4,2,37,63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i+1)) n = digitStr a (n+1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n+1) ∧ (∀ i ≤ n, a i ≠ a (n+1)) ∧ C r (a (n+1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n+1) ≤ x) →
    ∀ b : ℕ, 1 < b → ∀ K, ∃ k ≥ K,
      let Q := b^k
      let R := (b-1)^k
      let V := (Finset.Ico 12 (Q*Q)).image a
      10*Q*R < (V.filter fun x => ∃ y, 10 ≤ y ∧ y < Q*Q ∧ y%10 ≠ 0 ∧
        ∃ t, x = 10^t*y).card

/-- Eventually, at most `Q R` post-seed sampled values are divisible by
`10^(⌊Q/R⌋)`. -/
def H2 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0::v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1,109,878,8,6,14,20,3,4,2,37,63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i+1)) n = digitStr a (n+1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n+1) ∧ (∀ i ≤ n, a i ≠ a (n+1)) ∧ C r (a (n+1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n+1) ≤ x) →
    ∀ b : ℕ, 1 < b → ∃ K, ∀ k ≥ K,
      let Q := b^k
      let R := (b-1)^k
      let V := (Finset.Ico 12 (Q*Q)).image a
      (V.filter fun x => 10^(Q/R) ∣ x).card ≤ Q*R

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R2_H2_R1.H1 := by
  intro small rare a seed law
  dsimp only
  intro L K
  have growth : ∀ b : ℕ, 1 < b → ∃ k : ℕ, ∀ S : Finset ℕ,
      (∀ i, a i < b^k → a i ∈ S) → (b-1)^k < S.card := by
    intro b hb
    obtain ⟨K0, hK⟩ := rare a seed law b hb
    obtain ⟨k, hk, hs⟩ := small a seed law b hb K0
    let Q := b^k
    let R := (b-1)^k
    let M := Q/R
    let V := (Finset.Ico 12 (Q*Q)).image a
    let A := V.filter fun x => ∃ y, 10 ≤ y ∧ y < Q*Q ∧ y%10 ≠ 0 ∧ ∃ t, x = 10^t*y
    let Z := V.filter fun x => 10^M ∣ x
    change 10*Q*R < A.card at hs
    have hz : Z.card ≤ Q*R := hK k hk
    refine ⟨k+k, ?_⟩
    intro S hS
    rw [pow_add] at hS ⊢
    change ∀ i, a i < Q*Q → a i ∈ S at hS
    change R*R < S.card
    let E := (Finset.range M ×ˢ Finset.Ico 1 10) ×ˢ S
    let T := E.image (fun z => 10^z.1.1 * (z.1.2 + 10*z.2))
    have sub : A ⊆ Z ∪ T := by
      intro x hx
      obtain ⟨hV, y, hy, hq, hn, t, he⟩ := Finset.mem_filter.mp hx
      by_cases ht : M ≤ t
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hV, he.symm ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 10 ht) y⟩)
      apply Finset.mem_union_right
      obtain ⟨j, hj, hej⟩ := Finset.mem_image.mp hV
      have h12 := (Finset.mem_Ico.mp hj).1
      cases j with
      | zero => omega
      | succ n =>
        obtain ⟨r, _, _, ⟨_, _, hc⟩, least⟩ := law n (by omega)
        obtain ⟨i, _, hi⟩ := parent_hit (r:=r) (hej.trans he) hy hn hc least
        have mem : y/10 ∈ S := by rw [← hi]; exact hS i (by omega)
        refine Finset.mem_image.mpr ⟨((t, y%10), y/10), Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge ht),
            Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hn, Nat.mod_lt _ (by decide)⟩⟩, mem⟩, ?_⟩
        change 10^t * (y%10 + 10*(y/10)) = x
        rw [Nat.mod_add_div, he]
    have cap : T.card ≤ M*9*S.card := by
      refine Finset.card_image_le.trans ?_
      unfold E
      rw [Finset.card_product, Finset.card_product, Finset.card_range, Nat.card_Ico]
    have le := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hz cap))
    by_contra! weak
    have bound : M*9*S.card ≤ 9*(Q*R) := by
      calc
        _ ≤ M*9*(R*R) := Nat.mul_le_mul_left _ weak
        _ = 9*((M*R)*R) := by ring
        _ ≤ 9*(Q*R) := Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right R (Nat.div_mul_le_self Q R))
    have h10 : 10*Q*R = Q*R + 9*(Q*R) := by ring
    omega
  obtain ⟨n, hn, N, hN⟩ := growth_to_branching a growth 12 L K
  refine ⟨n, hn, N, ?_⟩
  have hA : levels (sample a 12 N) n =
      (Finset.range (10^n)).filter (fun x => ∃ i, 12 ≤ i ∧ i < N ∧
        (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse) := by
    ext x; simp [levels, sample]
  have hR : incomplete (sample a 12 N) n =
      ((Finset.range (10^n)).filter (fun x => ∃ i, 12 ≤ i ∧ i < N ∧
        (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse)).filter
        (fun x => ∃ d < 10, ¬∃ i, 12 ≤ i ∧ i < N ∧
          (Nat.digits 10 (10*x+d)).reverse <+: (Nat.digits 10 (a i)).reverse) := by
    ext x; simp [incomplete, levels, sample]
  rwa [hA, hR] at hN

end OMA.R_oeis_a301743_R1_H2_R2_H2_R1_H1_R1
