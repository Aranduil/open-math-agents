import OMAReductions.R_mo_507228_c2_R1
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Reduction mo-507228-c2.R1.H1.R1 of step mo-507228-c2.R1.H1
-- Credit: @Valdemar1703 with Codex, gpt-6.3-astra
-- Source: https://mathoverflow.net/questions/507228
-- uses note #3348942
-- uses note #3349805
-- uses note #3349808

/-!
# Rounding on nested pairs for Sun's consecutive-product LCM problem

The first task concerns 24 small orders. Each requires one finite
period of weighted blocks, with slopes allowed to vary. The second
task eliminates the simultaneous integer moment equations for all
larger orders. Start with a rational prescription and a fixed layout
of nested pairs. At each ordinary position only a one-dimensional
divisor approximation is needed. The last local test has four sites.

The invariant in move_inside is the old pair width times the largest
coordinate error. The two rows of the transfer map have exactly the
same absolute row sum. round_prefix and finish_pair use this to prove
the global rounding step. max_shift reduces arbitrary quotients to one
period by bounding the valuation of a difference between two sites.

Credit @bigdegenenergy for the parent reduction, and the LcmEight
and LcmNine developments for the coefficient method. TheWaler's
notes on this step include a forcing lemma, the shift to suppress
large compulsory factors and the ratio lists used in the paper proof.
See also S. Patterson's independent all-orders release, announced
during this work in note 3351542. The two arithmetic tasks below
remain to be proved in this tree.

Paper construction for H2, including the earlier 66 to 400 case
https://github.com/Valdemar1703/open-math-agents/tree/7fe9d6af91c9ff8796c3860923e139a9e425400b/research/mo-507228/Smaller/
All-orders release
https://github.com/scottypotty62-sketch/sun-consecutive-lcm/tree/5cb1ddcb2c376a087857f9a6ac4c162d8a0596f4
-/

namespace OMA.R_mo_507228_c2_R1_H1_R1

open Finset OMA.S_mo_507228_c2
open scoped BigOperators

/-- Bound the error after changing to a narrower pair of coordinates. -/
theorem move_inside {x y u v a b E : ℚ}
    (hxu : x ≤ u) (huv : u < v) (hvy : v ≤ y)
    (ha : (y-x) * |a| ≤ E) (hb : (y-x) * |b| ≤ E) :
    ∃ c d : ℚ, c+d = a+b ∧ u*c+v*d = x*a+y*b ∧
      (v-u)*|c| ≤ E ∧ (v-u)*|d| ≤ E := by
  have pos := sub_pos.mpr huv
  have xy : 0 < y-x := sub_pos.mpr (hxu.trans_lt (huv.trans_le hvy))
  have aux (s : ℚ) (lo : x ≤ s) (hi : s ≤ y) :
      |(s-x)*a - (y-s)*b| ≤ E := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr lo),
      abs_of_nonneg (sub_nonneg.mpr hi)]
    apply le_of_mul_le_mul_left _ xy
    linear_combination (s-x) * ha + (y-s) * hb
  refine ⟨((v-x)*a-(y-v)*b)/(v-u), -((u-x)*a-(y-u)*b)/(v-u), ?_, ?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · rw [abs_div, abs_of_pos pos, mul_div_cancel₀ _ pos.ne']
    exact aux v (hxu.trans huv.le) hvy
  · rw [abs_div, abs_neg, abs_of_pos pos, mul_div_cancel₀ _ pos.ne']
    exact aux u hxu (huv.le.trans hvy)

private lemma record_pair {ι : Type} [DecidableEq ι] (G : ι → ℕ → Prop) (V : ι → ℚ)
    (T : Finset ι) (x y : ι) (hx : x ∉ T) (hy : y ∉ T) (hxy : x ≠ y)
    (f : ι → ℕ) (hf : ∀ i ∈ T, G i (f i)) (c d : ℕ) (hc : G x c) (hd : G y d) :
    ∃ g : ι → ℕ, (∀ i ∈ insert x (insert y T), G i (g i)) ∧
      ∀ w : ι → ℚ, (∑ i ∈ insert x (insert y T), w i * (V i - g i)) =
        (∑ i ∈ T, w i * (V i - f i)) + w x * (V x - c) + w y * (V y - d) := by
  let g (i : ι) := if i = x then c else if i = y then d else f i
  have gx : g x = c := if_pos rfl
  have gy : g y = d := by simp [g, hxy.symm]
  have same (i : ι) (hi : i ∈ T) : g i = f i := by
    have ux : i ≠ x := fun e => hx (e ▸ hi)
    have uy : i ≠ y := fun e => hy (e ▸ hi)
    simp [g, ux, uy]
  refine ⟨g, ?_, ?_⟩
  · intro i hi
    simp only [mem_insert] at hi
    rcases hi with rfl | rfl | h
    · rwa [gx]
    · rwa [gy]
    · rw [same i h]
      exact hf i h
  · intro w
    have hxt : x ∉ insert y T := by simp [hxy, hx]
    have hs : (∑ i ∈ T, w i * (V i - g i)) = ∑ i ∈ T, w i * (V i - f i) :=
      sum_congr rfl fun i hi => by rw [same i hi]
    rw [sum_insert hxt, sum_insert hy, gx, gy, hs]
    ring

/-- Start with a rational prescription V. Each step fixes two entries
as allowed natural numbers and transfers both moment errors inward.
T j is the set of already fixed entries just before step j. -/
theorem round_prefix {ι : Type} [DecidableEq ι] (G : ι → ℕ → Prop) (V w : ι → ℚ)
    (N : ℕ) (x y : ℕ → ι) (T : ℕ → Finset ι) (E : ℕ → ℚ)
    (h0 : 0 ≤ E 0)
    (init : ∃ f : ι → ℕ, ∀ i ∈ T 0, G i (f i) ∧ V i = f i)
    (width : ∀ j ≤ N, w (x j) < w (y j))
    (lay : ∀ j < N, x j ∉ T j ∧ y j ∉ T j ∧ T (j+1) = insert (x j) (insert (y j) (T j)) ∧
      w (x j) ≤ w (x (j+1)) ∧ w (y (j+1)) ≤ w (y j))
    (near : ∀ j < N, ∀ i, i = x j ∨ i = y j → ∀ u : ℚ,
      (w (y j) - w (x j))*|u| ≤ E j →
        ∃ c : ℕ, G i c ∧ (w (y j) - w (x j))*|V i + u - c| ≤ E (j+1))
    (j : ℕ) (hj : j ≤ N) :
    ∃ (f : ι → ℕ) (a b : ℚ), (∀ i ∈ T j, G i (f i)) ∧
      (∑ i ∈ T j, (V i - f i)) = a+b ∧
      (∑ i ∈ T j, w i * (V i - f i)) = w (x j)*a + w (y j)*b ∧
      (w (y j) - w (x j))*|a| ≤ E j ∧ (w (y j) - w (x j))*|b| ≤ E j := by
  induction j with
  | zero =>
    obtain ⟨f,hf⟩ := init
    refine ⟨f,0,0,fun i hi => (hf i hi).1, ?_, ?_, by simpa using h0, by simpa using h0⟩
    · simpa only [add_zero] using
        (sum_eq_zero (s := T 0) (f := fun i => V i - f i)
          (fun i hi => sub_eq_zero.mpr (hf i hi).2))
    · rw [mul_zero, mul_zero, add_zero]
      exact sum_eq_zero fun i hi => by rw [(hf i hi).2, sub_self, mul_zero]
  | succ j ih =>
    have lt : j < N := hj
    obtain ⟨f,a,b,hf,hs,hm,ha,hb⟩ := ih lt.le
    obtain ⟨hx,hy,ht,hl,hr⟩ := lay j lt
    obtain ⟨c,hc,ec⟩ := near j lt _ (Or.inl rfl) a ha
    obtain ⟨d,hd,ed⟩ := near j lt _ (Or.inr rfl) b hb
    have ne : x j ≠ y j := fun h => (width j lt.le).ne (congrArg w h)
    obtain ⟨g,hg,hg'⟩ := record_pair G V _ _ _ hx hy ne f hf c d hc hd
    obtain ⟨u,v,huv,hmom,hu,hv⟩ := move_inside hl (width _ hj) hr ec ed
    refine ⟨g,u,v,ht.symm ▸ hg, ?_, ?_, hu, hv⟩
    · have h := hg' (fun _ => 1)
      simp only [one_mul] at h
      rw [ht, h, hs, huv]
      ring
    · rw [ht, hg' w, hm, hmom]
      ring

private lemma int_tail {ι : Type} [Fintype ι] [DecidableEq ι] (V : ι → ℚ)
    (f : ι → ℕ) (T : Finset ι) (A : ℕ) (d : ℚ)
    (hall : ∑ i, V i = (A : ℚ)) (h : ∑ i ∈ T, (V i - f i) = d) :
    ∃ z : ℤ, (∑ i ∈ Tᶜ, V i) + d = (z : ℚ) := by
  refine ⟨(A : ℤ) - ↑(∑ i ∈ T, f i), ?_⟩
  rw [← h, sum_sub_distrib, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_sum,
    ← hall, ← sum_add_sum_compl T]
  ring

private lemma join_tail {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : ι → ℚ) (w : ι → ℕ) (T : Finset ι) (A : ℕ) (d : ℚ)
    (f g : ι → ℕ) (hall : ∑ i, V i = (A : ℚ))
    (h : ∑ i ∈ T, (V i - ↑(w i * f i)) = d)
    (h' : (∑ i ∈ Tᶜ, (↑(w i * g i) : ℚ)) = (∑ i ∈ Tᶜ, V i) + d) :
    ∑ i, w i * (if i ∈ T then f i else g i) = A := by
  have he : (∑ i, w i * (if i ∈ T then f i else g i)) =
      (∑ i ∈ T, w i * f i) + (∑ i ∈ Tᶜ, w i * g i) := by
    rw [← sum_add_sum_compl T]
    congr 1
    · exact sum_congr rfl fun i hi => by rw [if_pos hi]
    · exact sum_congr rfl fun i hi => by rw [if_neg (mem_compl.mp hi)]
  rw [he]
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum, h', ← h, sum_sub_distrib, ← hall,
    ← sum_add_sum_compl T]
  ring

/-- The two incoming real errors need only be corrected when both resulting
moments on the leftover positions are integers. -/
theorem finish_pair {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → ℕ → Prop)
    (V : ι → ℚ) (w : ι → ℕ) (T : Finset ι) (A B : ℕ) (x y : ι) (E : ℚ)
    (mass : ∑ i, V i = (A : ℚ))
    (moment : ∑ i, (w i : ℚ)*V i = (B : ℚ))
    (patch : ∀ a b : ℚ,
      ((w y : ℚ) - w x)*|a| ≤ E → ((w y : ℚ) - w x)*|b| ≤ E →
      (∃ z : ℤ, (∑ i ∈ Tᶜ, V i) + (a+b) = (z : ℚ)) →
      (∃ z : ℤ, (∑ i ∈ Tᶜ, (w i : ℚ)*V i) + (w x*a+w y*b) = (z : ℚ)) →
      ∃ g : ι → ℕ, (∀ i ∈ Tᶜ, G i (g i)) ∧
        (∑ i ∈ Tᶜ, (g i : ℚ)) = (∑ i ∈ Tᶜ, V i) + (a+b) ∧
        (∑ i ∈ Tᶜ, (w i : ℚ)*g i) = (∑ i ∈ Tᶜ, (w i : ℚ)*V i) + (w x*a+w y*b))
    (f : ι → ℕ) (a b : ℚ) (hf : ∀ i ∈ T, G i (f i))
    (hs : (∑ i ∈ T, (V i - f i)) = a+b)
    (hm : (∑ i ∈ T, (w i : ℚ)*(V i - f i)) = w x*a+w y*b)
    (ha : ((w y : ℚ) - w x)*|a| ≤ E) (hb : ((w y : ℚ) - w x)*|b| ≤ E) :
    ∃ c : ι → ℕ, (∀ i, G i (c i)) ∧ ∑ i, c i = A ∧ ∑ i, w i * c i = B := by
  have hs' := int_tail V f T A _ mass hs
  have hm0 : (∑ i ∈ T, ((w i : ℚ)*V i - ↑(w i * f i))) = w x*a+w y*b := by
    simpa only [mul_sub, Nat.cast_mul] using hm
  obtain ⟨g,hg,hgs,hgm⟩ :=
    patch a b ha hb hs' (int_tail _ (fun i => w i * f i) T B _ moment hm0)
  refine ⟨fun i => if i ∈ T then f i else g i, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i ∈ T
    · simpa only [if_pos h] using hf i h
    · simpa only [if_neg h] using hg i (mem_compl.mpr h)
  · simpa only [one_mul] using
      (join_tail V (fun _ => 1) T A (a+b) f g mass
        (by simpa only [one_mul] using hs) (by simpa only [one_mul] using hgs))
  · exact join_tail _ w T B _ f g moment hm0 (by simpa only [Nat.cast_mul] using hgm)

-- The following block, lcm_full_iff through lift_coefficients, is
-- reproduced from the separate reduction in PR 403583.
-- Credit: @scottypotty62-sketch with OpenAI Codex
-- Source: https://github.com/scottypotty62-sketch/open-math-agents/blob/b2f9063a0ecc4f9a0e223f58d7f33dd7058d14f1/reductions/mo-507228-c2.R2.lean
-- This includes the prime and LCM arguments adapted there from
-- @yxchen-leo PR 303083 and the factorial and difference arguments
-- from @para1lel PR 318012 on the earlier statement.
private theorem lcm_full_iff {k W : ℕ} (hk : 0 < k) (hW : 0 < W) (x : Fin k → ℕ)
    (hx : ∀ i, x i ∣ W) :
    univ.lcm x = W ↔ ∀ p : ℕ, p.Prime → ¬ ∀ i, p * x i ∣ W := by
  constructor
  · intro he p hp hall
    have hpw : p ∣ W := (dvd_mul_right p _).trans (hall ⟨0,hk⟩)
    have hd : univ.lcm x ∣ W / p := by
      apply Finset.lcm_dvd
      intro i _
      apply Nat.dvd_of_mul_dvd_mul_left hp.pos
      rw [Nat.mul_div_cancel' hpw]
      exact hall i
    rw [he] at hd
    exact (Nat.not_le_of_gt (Nat.div_lt_self hW hp.one_lt))
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hW hpw) hp.pos) hd)
  · intro h
    have hL : univ.lcm x ∣ W := Finset.lcm_dvd (fun i _ => hx i)
    obtain ⟨d,hd⟩ := hL
    have h1 : d = 1 := by
      by_contra hne
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
      apply h p hp
      intro i
      exact (mul_dvd_mul hpd (dvd_lcm (mem_univ i))).trans (dvd_of_eq ((mul_comm _ _).trans hd.symm))
    rw [h1,mul_one] at hd
    exact hd.symm

/-- A prime whose removal is possible from every complementary product
must divide two different members of the block. -/
private theorem prime_short {p k r : ℕ} (hp : p.Prime) (hk : 0 < k)
    (h : ∀ i : Fin k, p ∣ ∏ j ∈ univ.erase i, (r + j.val)) : p ≤ k-1 := by
  obtain ⟨i,_,hi⟩ := hp.prime.exists_mem_finset_dvd (h ⟨0,hk⟩)
  obtain ⟨j,hj,hh⟩ := hp.prime.exists_mem_finset_dvd (h i)
  have hne : j.val ≠ i.val := fun hji => (mem_erase.mp hj).1 (Fin.ext hji)
  rcases lt_or_gt_of_ne hne with ht|ht
  · have hd := Nat.dvd_sub hi hh
    exact (Nat.le_of_dvd (show 0 < r+i.val-(r+j.val) by omega) hd).trans (by omega)
  · have hd := Nat.dvd_sub hh hi
    exact (Nat.le_of_dvd (show 0 < r+j.val-(r+i.val) by omega) hd).trans (by omega)

private lemma slotCap_dvd_W {k t : ℕ} (i : Fin k) :
    (i.val.factorial * (k-1-i.val).factorial) ∣ ∏ j ∈ univ.erase i, (t + j.val) := by
  classical
  let s1 : Finset (Fin k) := univ.filter (fun j : Fin k => j.val < i.val)
  let s2 : Finset (Fin k) := univ.filter (fun j : Fin k => i.val < j.val)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2; omega
  have hunion : s1 ∪ s2 = univ.erase i := by
    ext j
    simp only [s1, s2, mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · intro h heq
      rcases h with h | h <;> rw [heq] at h <;> omega
    · intro h
      have hne : j.val ≠ i.val := fun hv => h (Fin.ext hv)
      omega
  rw [← hunion, Finset.prod_union hdisj]
  apply mul_dvd_mul
  · have hprod1 : ∏ j ∈ s1, (t + j.val) = t.ascFactorial i.val := by
      rw [Nat.ascFactorial_eq_prod_range]
      symm
      apply Finset.prod_nbij (fun m => if h : m < k then ⟨m, h⟩ else i)
      · intro m hm
        have hmi : m < i.val := Finset.mem_range.mp hm
        have hmk : m < k := hmi.trans i.isLt
        simp only [s1, mem_filter, mem_univ, true_and, dif_pos hmk]
        exact hmi
      · intro m1 hm1 m2 hm2 heq
        have h1 : m1 < k := (Finset.mem_range.mp hm1).trans i.isLt
        have h2 : m2 < k := (Finset.mem_range.mp hm2).trans i.isLt
        simp only [dif_pos h1, dif_pos h2, Fin.mk.injEq] at heq
        exact heq
      · intro j hj
        have hji : j.val < i.val := (Finset.mem_filter.mp hj).2
        refine ⟨j.val, Finset.mem_range.mpr hji, ?_⟩
        simp [j.isLt]
      · intro m hm
        have hmk : m < k := (Finset.mem_range.mp hm).trans i.isLt
        simp [hmk]
    rw [hprod1]
    exact t.factorial_dvd_ascFactorial i.val
  · have hprod2 : ∏ j ∈ s2, (t + j.val) = (t + i.val + 1).ascFactorial (k - 1 - i.val) := by
      rw [Nat.ascFactorial_eq_prod_range]
      symm
      apply Finset.prod_nbij (fun m => if h : i.val + 1 + m < k then ⟨i.val + 1 + m, h⟩ else i)
      · intro m hm
        have hmr : m < k - 1 - i.val := Finset.mem_range.mp hm
        have hmk : i.val + 1 + m < k := by omega
        simp only [s2, mem_filter, mem_univ, true_and, dif_pos hmk]
        omega
      · intro m1 hm1 m2 hm2 heq
        have h1 : i.val + 1 + m1 < k := by have := Finset.mem_range.mp hm1; omega
        have h2 : i.val + 1 + m2 < k := by have := Finset.mem_range.mp hm2; omega
        simp only [dif_pos h1, dif_pos h2, Fin.mk.injEq] at heq
        omega
      · intro j hj
        have hij : i.val < j.val := (Finset.mem_filter.mp hj).2
        refine ⟨j.val - i.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hmk : i.val + 1 + (j.val - i.val - 1) < k := by omega
        simp only [dif_pos hmk]
        ext; dsimp only; omega
      · intro m hm
        have hmk : i.val + 1 + m < k := by have := Finset.mem_range.mp hm; omega
        simp only [dif_pos hmk]
        omega
    rw [hprod2]
    exact (t + i.val + 1).factorial_dvd_ascFactorial (k - 1 - i.val)

private lemma factorization_le_of_sub_dvd {p a b d : ℕ} (hp : p.Prime)
    (hd : d ≠ 0) (hle : a.factorization p ≤ b.factorization p)
    (hsub : a + d = b ∨ b + d = a) : a.factorization p ≤ d.factorization p := by
  rw [← hp.pow_dvd_iff_le_factorization hd]
  have hpa : p ^ a.factorization p ∣ a := Nat.ordProj_dvd a p
  have hpb : p ^ a.factorization p ∣ b :=
    (Nat.pow_dvd_pow p hle).trans (Nat.ordProj_dvd b p)
  rcases hsub with h | h
  · exact (Nat.dvd_add_right hpa).mp (h ▸ hpb)
  · exact (Nat.dvd_add_right hpb).mp (h ▸ hpa)

private lemma factorization_W_le_slotCap {k t p : ℕ} (hp : p.Prime) (ht : 0 < t)
    (j : Fin k) (hmax : ∀ i : Fin k, (t + i.val).factorization p ≤ (t + j.val).factorization p) :
    (∏ i ∈ univ.erase j, (t + i.val)).factorization p ≤ ((j.val.factorial * (k-1-j.val).factorial)).factorization p := by
  classical
  have hnz : ∀ i ∈ univ.erase j, t + i.val ≠ 0 := fun i _ => by omega
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply]
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.add_apply]
  let s1 : Finset (Fin k) := univ.filter (fun i : Fin k => i.val < j.val)
  let s2 : Finset (Fin k) := univ.filter (fun i : Fin k => j.val < i.val)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion : s1 ∪ s2 = univ.erase j := by
    ext i
    simp only [s1, s2, mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · intro h heq; rcases h with h | h <;> rw [heq] at h <;> omega
    · intro h; have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv); omega
  rw [← hunion, Finset.sum_union hdisj]
  apply Nat.add_le_add
  · have hfac1 : j.val.factorial = ∏ i ∈ s1, (j.val - i.val) := by
      rw [Nat.factorial_eq_prod_range_add_one]
      apply Finset.prod_nbij (fun m => if h : j.val - 1 - m < k then ⟨j.val - 1 - m, h⟩ else j)
      · intro m hm
        have hm' : m < j.val := Finset.mem_range.mp hm
        have hmk : j.val - 1 - m < k := by omega
        simp only [s1, mem_filter, mem_univ, true_and, dif_pos hmk]; omega
      · intro m1 hm1 m2 hm2 heq
        have h1 : m1 < j.val := Finset.mem_range.mp hm1
        have h2 : m2 < j.val := Finset.mem_range.mp hm2
        have hk1 : j.val - 1 - m1 < k := by omega
        have hk2 : j.val - 1 - m2 < k := by omega
        simp only [dif_pos hk1, dif_pos hk2, Fin.mk.injEq] at heq; omega
      · intro i hi
        have hij : i.val < j.val := (Finset.mem_filter.mp hi).2
        refine ⟨j.val - 1 - i.val, Finset.mem_range.mpr (by omega), ?_⟩
        have hmk : j.val - 1 - (j.val - 1 - i.val) < k := by omega
        simp only [dif_pos hmk]; ext; dsimp only; omega
      · intro m hm
        have hm' : m < j.val := Finset.mem_range.mp hm
        have hmk : j.val - 1 - m < k := by omega
        simp only [dif_pos hmk]; omega
    rw [hfac1, Nat.factorization_prod (fun i hi => by have := (Finset.mem_filter.mp hi).2; omega),
      Finsupp.finsetSum_apply]
    apply Finset.sum_le_sum
    intro i hi
    have hij : i.val < j.val := (Finset.mem_filter.mp hi).2
    exact factorization_le_of_sub_dvd hp (by omega) (hmax i) (Or.inl (by omega))
  · have hfac2 : (k - 1 - j.val).factorial = ∏ i ∈ s2, (i.val - j.val) := by
      rw [Nat.factorial_eq_prod_range_add_one]
      apply Finset.prod_nbij (fun m => if h : j.val + 1 + m < k then ⟨j.val + 1 + m, h⟩ else j)
      · intro m hm
        have hm' : m < k - 1 - j.val := Finset.mem_range.mp hm
        have hmk : j.val + 1 + m < k := by omega
        simp only [s2, mem_filter, mem_univ, true_and, dif_pos hmk]; omega
      · intro m1 hm1 m2 hm2 heq
        have h1 : m1 < k - 1 - j.val := Finset.mem_range.mp hm1
        have h2 : m2 < k - 1 - j.val := Finset.mem_range.mp hm2
        have hk1 : j.val + 1 + m1 < k := by omega
        have hk2 : j.val + 1 + m2 < k := by omega
        simp only [dif_pos hk1, dif_pos hk2, Fin.mk.injEq] at heq; omega
      · intro i hi
        have hji : j.val < i.val := (Finset.mem_filter.mp hi).2
        refine ⟨i.val - j.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hmk : j.val + 1 + (i.val - j.val - 1) < k := by omega
        simp only [dif_pos hmk]; ext; dsimp only; omega
      · intro m hm
        have hm' : m < k - 1 - j.val := Finset.mem_range.mp hm
        have hmk : j.val + 1 + m < k := by omega
        simp only [dif_pos hmk]; omega
    rw [hfac2, Nat.factorization_prod (fun i hi => by have := (Finset.mem_filter.mp hi).2; omega),
      Finsupp.finsetSum_apply]
    apply Finset.sum_le_sum
    intro i hi
    have hji : j.val < i.val := (Finset.mem_filter.mp hi).2
    exact factorization_le_of_sub_dvd hp (by omega) (hmax i) (Or.inr (by omega))

theorem lift_coefficients {k r : ℕ} (hk : 0 < k) (hr : 0 < r) (a : Fin k → ℕ)
    (hd : ∀ i, 0 < a i ∧ a i ∣ ∏ j ∈ univ.erase i, (r+j.val))
    (hm : ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) :
    univ.lcm (fun i : Fin k => a i * (r + i.val)) = ∏ j : Fin k, (r + j.val) := by
  have divide (i : Fin k) (w : ℕ) :
      w * (r + i.val) ∣ ∏ j : Fin k, (r + j.val) ↔
        w ∣ ∏ j ∈ univ.erase i, (r + j.val) := by
    rw [← prod_erase_mul _ (fun j : Fin k => r + j.val) (mem_univ i)]
    exact Nat.mul_dvd_mul_iff_right (Nat.add_pos_left hr _)
  have hdv (i : Fin k) : a i * (r + i.val) ∣ ∏ j : Fin k, (r + j.val) :=
    (divide i _).mpr (hd i).2
  have hpos : 0 < ∏ j : Fin k, (r + j.val) := prod_pos (fun _ _ => Nat.add_pos_left hr _)
  refine (lcm_full_iff hk hpos _ hdv).mpr ?_
  intro p hp bad
  have hbad (i : Fin k) : p * a i ∣ ∏ j ∈ univ.erase i, (r + j.val) :=
    (divide i _).mp (by rw [mul_assoc]; exact bad i)
  have hpk := prime_short hp hk fun i => (dvd_mul_right _ _).trans (hbad i)
  obtain ⟨j,hmax,hcap⟩ := hm p hp (by omega)
  have hW_le := factorization_W_le_slotCap hp hr j hmax
  have ha := (hd j).1.ne'
  have hpa := (hp.pow_dvd_iff_le_factorization ha).mp hcap
  have hw : ∏ i ∈ univ.erase j, (r+i.val) ≠ 0 :=
    (prod_pos (fun _ _ => Nat.add_pos_left hr _)).ne'
  have hfac := (Nat.factorization_le_iff_dvd (mul_ne_zero hp.ne_zero ha) hw).mpr (hbad j) p
  rw [Nat.factorization_mul hp.ne_zero ha, Finsupp.add_apply, hp.factorization_self] at hfac
  omega

-- End of the block from PR 403583.

/-- The order of the valuations of two different slots is periodic.
If the new, smaller valuation were q, the difference would be divisible
by p^q. The period is divisible by one further power. -/
theorem max_shift {k r d p : ℕ} (hr : 0 < r) (hp : p.Prime) (hpk : p < k)
    (hd : k.factorial * k.factorial ∣ d) (i : Fin k)
    (hm : ∀ j : Fin k, (r+j.val).factorization p ≤ (r+i.val).factorization p) :
    ∀ j : Fin k, (r+d+j.val).factorization p ≤ (r+d+i.val).factorization p := by
  intro j
  by_contra! h
  let q := (r+d+i.val).factorization p
  have le : q ≤ k.factorial.factorization p := by
    have help (a : ℕ) (ha : 0 < a) (hk : a ≤ k)
        (eq : r+d+i.val+a = r+d+j.val ∨ r+d+j.val+a = r+d+i.val) :
        q ≤ k.factorial.factorization p :=
      (factorization_le_of_sub_dvd hp ha.ne' h.le eq).trans
        ((Nat.factorization_le_iff_dvd ha.ne' (Nat.factorial_ne_zero _)).mpr
          (Nat.dvd_factorial ha hk) p)
    rcases lt_trichotomy i.val j.val with u | u | u
    · exact help (j.val-i.val) (by omega) (by omega) (Or.inl (by omega))
    · rw [u] at h
      exact False.elim (lt_irrefl _ h)
    · exact help (i.val-j.val) (by omega) (by omega) (Or.inr (by omega))
  have hd' : p^(q+1) ∣ d := by
    rw [pow_succ]
    exact (mul_dvd_mul ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero k)).mpr le)
      (Nat.dvd_factorial hp.pos hpk.le)).trans hd
  have dj : p^(q+1) ∣ r+j.val+d := by
    rw [show r+j.val+d = r+d+j.val by omega]
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mpr h
  have old := (hp.pow_dvd_iff_le_factorization (show r+j.val ≠ 0 by omega)).mp
    ((Nat.dvd_add_left hd').mp dj)
  have di := (hp.pow_dvd_iff_le_factorization (show r+i.val ≠ 0 by omega)).mpr (old.trans (hm j))
  have eq : r+i.val+d = r+d+i.val := by omega
  have wrong : q+1 ≤ q := (hp.pow_dvd_iff_le_factorization
    (show r+d+i.val ≠ 0 by omega)).mp (eq ▸ dvd_add di hd')
  omega

/-- Small orders. A finite progression cover starting at k!. A row
has start r and step d in the block start, so its sum advances by P.
A coefficient may either divide the factorial cap or use a
complementary divisor dividing the start step. -/
def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k → k ≤ 34 →
    ∃ P : ℕ, 0 < P ∧ ∀ n : ℕ, k.factorial ≤ n → n < k.factorial + P →
      ∃ (r d : ℕ) (c : Fin k → ℕ), 0 < r ∧ k.factorial * k.factorial ∣ d ∧
        d * (∑ i, c i) = P ∧ (∑ i, c i * (r + i.val)) = n ∧
        (∀ i, 0 < c i ∧ (c i ∣ i.val.factorial * (k-1-i.val).factorial ∨
          c i ∣ d ∧ c i ∣ ∏ j ∈ univ.erase i, (r+j.val))) ∧
        (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
          (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
          p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ c j)

theorem small_tail (h : H1) (k n : ℕ) (hk : 11 ≤ k) (hk' : k ≤ 34)
    (hn : k.factorial ≤ n) : sumWithLcm k n := by
  obtain ⟨P,hP,table⟩ := h k hk hk'
  let v := n-k.factorial
  let m := k.factorial + v % P
  let t := v/P
  have hn' : m + P*t = n := by
    dsimp [t,m]
    rw [add_assoc, Nat.mod_add_div]
    exact Nat.add_sub_of_le hn
  obtain ⟨r,d,c,hr,hd,step,hs,hc,hm⟩ :=
    table m (Nat.le_add_right _ _) (Nat.add_lt_add_left (Nat.mod_lt v hP) _)
  have hr' : 0 < r+d*t := by omega
  refine ⟨r+d*t,hr',fun i => c i * (r+d*t+i.val),fun i =>
    Nat.mul_pos (hc i).1 (by omega), ?_, ?_⟩
  · calc
      _ = ∑ i, (c i * (r+i.val) + d*c i*t) := sum_congr rfl fun i _ => by ring
      _ = n := by rw [sum_add_distrib, hs, ← sum_mul, ← mul_sum, step, hn']
  · apply lift_coefficients (by omega) hr' c
    · intro i
      refine ⟨(hc i).1, ?_⟩
      rcases (hc i).2 with div | ⟨dv,dc⟩
      · exact div.trans (slotCap_dvd_W i)
      · have he : r ≡ r+d*t [MOD c i] :=
          (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by
            rw [Nat.add_sub_cancel_left]
            exact dvd_mul_of_dvd_left dv t)
        have eq : (∏ j ∈ univ.erase i, (r+j.val)) ≡
            (∏ j ∈ univ.erase i, (r+d*t+j.val)) [MOD c i] :=
          Nat.ModEq.prod fun j _ => he.add_right j.val
        exact (eq.dvd_iff (dvd_refl _)).mp dc
    · intro p hp hpk
      obtain ⟨i,hi,hf⟩ := hm p hp hpk
      exact ⟨i, max_shift hr hp hpk (dvd_mul_of_dvd_left hd t) i hi, hf⟩

/-- For the remaining orders, choose one slope and a realisable pair
of rational moments. The same layout, budgets and all coordinates
except the first two are fixed for every remainder. Scalar approximation
and a patch on four sites suffice. The quotient Q runs
over one period of the maximizing-prime assignments. -/
def H2 : Prop :=
  ∀ k : ℕ, 35 ≤ k → ∃ A : ℕ, 0 < A ∧ A ≤ (k-1).factorial ∧
  ∀ Q : ℕ, k ≤ Q → Q < k + k.factorial * k.factorial →
    ∃ (j : ℕ) (b : Fin k → ℕ), j < k ∧
      (∀ p : ℕ, p.Prime → p < k → ∃ i : Fin k,
        (∀ l : Fin k, (Q-j+l.val).factorization p ≤ (Q-j+i.val).factorization p) ∧
        p ^ (i.val.factorial * (k-1-i.val).factorial).factorization p ∣ b i) ∧
    ∃ (N : ℕ) (x y : ℕ → Fin k) (T : ℕ → Finset (Fin k)) (E : ℕ → ℚ) (base : Fin k → ℚ),
      0 < N ∧ x N ∉ T N ∧ y N ∉ T N ∧ ((T N)ᶜ).card = 4 ∧
      ∀ s : ℕ, s < A → ∃ l r : ℚ,
      let V := fun i : Fin k => if i = x 0 then l else if i = y 0 then r else base i
      let G := fun (i : Fin k) (v : ℕ) =>
        0 < v ∧ b i ∣ v ∧ v ∣ i.val.factorial * (k-1-i.val).factorial
      let w := fun i : Fin k => (i.val : ℚ)
      (∑ i, V i) = (A : ℚ) ∧ (∑ i, w i * V i) = ↑(j*A+s) ∧ 0 ≤ E 0 ∧
      (∃ f : Fin k → ℕ, ∀ i ∈ T 0, G i (f i) ∧ V i = f i) ∧
      (∀ h ≤ N, w (x h) < w (y h)) ∧
      (∀ h < N, x h ∉ T h ∧ y h ∉ T h ∧
        T (h+1) = insert (x h) (insert (y h) (T h)) ∧
        w (x h) ≤ w (x (h+1)) ∧ w (y (h+1)) ≤ w (y h)) ∧
      (∀ h < N, ∀ i, i = x h ∨ i = y h → ∀ u : ℚ,
        (w (y h) - w (x h))*|u| ≤ E h →
        ∃ c : ℕ, G i c ∧ (w (y h) - w (x h))*|V i + u - c| ≤ E (h+1)) ∧
      (∀ a d : ℚ,
        (w (y N) - w (x N))*|a| ≤ E N → (w (y N) - w (x N))*|d| ≤ E N →
        (∃ z : ℤ, (∑ i ∈ (T N)ᶜ, V i) + (a+d) = (z : ℚ)) →
        (∃ z : ℤ, (∑ i ∈ (T N)ᶜ, w i*V i) + (w (x N)*a+w (y N)*d) = (z : ℚ)) →
        ∃ g : Fin k → ℕ, (∀ i ∈ (T N)ᶜ, G i (g i)) ∧
          (∑ i ∈ (T N)ᶜ, (g i : ℚ)) = (∑ i ∈ (T N)ᶜ, V i) + (a+d) ∧
          (∑ i ∈ (T N)ᶜ, w i*g i) =
            (∑ i ∈ (T N)ᶜ, w i*V i) + (w (x N)*a+w (y N)*d))

theorem large_tail (h : H2) (k n : ℕ) (hk : 35 ≤ k) (hn : k.factorial ≤ n) :
    sumWithLcm k n := by
  obtain ⟨A,hA,hsmall,rounding⟩ := h k hk
  let P := k.factorial * k.factorial
  have hp : 0 < P := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hlo : k ≤ n/A := by
    apply (Nat.le_div_iff_mul_le hA).mpr
    apply le_trans (Nat.mul_le_mul_left k hsmall)
    have he : k * (k-1).factorial = k.factorial := by
      conv_rhs => rw [show k = k-1+1 by omega, Nat.factorial_succ]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact he.le.trans hn
  let Q := k + (n/A-k)%P
  let d := P * ((n/A-k)/P)
  have hQ : k ≤ Q := Nat.le_add_right _ _
  have he : Q+d = n/A := by
    dsimp [Q,d]
    rw [add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hlo]
  obtain ⟨j,b,hj,required,N,x,y,T,E,base,_,_,_,_,all⟩ :=
    rounding Q hQ (Nat.add_lt_add_left (Nat.mod_lt _ hp) _)
  let s := n%A
  obtain ⟨l,r,hs,hm,h0,init,width,lay,near,patch⟩ := all s (Nat.mod_lt n hA)
  let V := fun i : Fin k => if i = x 0 then l else if i = y 0 then r else base i
  let G := fun (i : Fin k) (v : ℕ) =>
    0 < v ∧ b i ∣ v ∧ v ∣ i.val.factorial * (k-1-i.val).factorial
  obtain ⟨f,u,v,hf,hfs,hfm,hu,hv⟩ := round_prefix G V (fun i => (i.val : ℚ))
    N x y T E h0 init width lay near N le_rfl
  obtain ⟨c,hc,sca,scm⟩ := finish_pair G V Fin.val (T N) A (j*A+s) (x N) (y N) (E N)
    hs hm patch f u v hf hfs hfm hu hv
  have hr : 0 < Q-j := by omega
  have hr' : 0 < Q-j+d := by omega
  refine ⟨Q-j+d,hr',fun i => c i * (Q-j+d+i.val),
    fun i => Nat.mul_pos (hc i).1 (by omega), ?_, ?_⟩
  · calc
      _ = ∑ i, ((Q-j+d) * c i + i.val * c i) := sum_congr rfl fun i _ => by ring
      _ = (Q-j+d)*A + (j*A+s) := by rw [sum_add_distrib, ← mul_sum, sca, scm]
      _ = A * (Q-j+d+j) + s := by ring
      _ = n := by rw [show Q-j+d+j = n/A by omega]; exact Nat.div_add_mod n A
  · apply lift_coefficients (by omega) hr' c
    · exact fun i => ⟨(hc i).1, (hc i).2.2.trans (slotCap_dvd_W i)⟩
    · intro p hpr hpk
      obtain ⟨i,hi,hi'⟩ := required p hpr hpk
      exact ⟨i,max_shift hr hpr hpk (dvd_mul_right P _) i hi,hi'.trans (hc i).2.1⟩

theorem main : H1 → H2 → OMA.R_mo_507228_c2_R1.H1 := by
  intro small large k n hk hn
  have hn' : k.factorial ≤ n := by
    have low := single_le_sum (f := fun i : ℕ => k.factorial / i.factorial)
      (fun i _ => Nat.zero_le _) (mem_range.mpr (by omega : 0 < k))
    simpa using low.trans hn.le
  rcases le_or_gt k 34 with h | h
  · exact small_tail small k n hk h hn'
  · exact large_tail large k n h hn'

end OMA.R_mo_507228_c2_R1_H1_R1
