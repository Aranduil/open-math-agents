import OMAReductions.R_arxiv_2402_15886_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @iKzN with OpenAI Codex.
-- Source: Berkovich and Dhar, arXiv:2402.15886, Conjecture 2.1.
-- This continues the interior step of #403856, building on the
-- Gaussian comparison and q-Pascal recurrences of @MattGaiser (#401344).

/-!
Pair each noncentral positive translate P(j) with the next negative
translate going away from the origin. H1 implies all those differences
are nonnegative. Subtract the costs of both central negatives from P(0)
and count the two nearest differences first. Only a strictly positive
remaining deficit E needs any work. For H2 we may choose any subset
of at most E outer differences that covers it. In particular we need
not evaluate a full alternating sum to certify one coefficient.
-/

open OMA.S_arxiv_2402_15886 OMA.R_arxiv_2402_15886_R1_H2_R1_H2_R1_H2_R1 Polynomial Finset

namespace OMA.R_arxiv_2402_15886_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Shifted coefficient comparison for the three surviving Pascal branches. -/
def H1 : Prop :=
  ∀ (L : ℕ), 2 ≤ L → ∀ (r m p q : ℤ), r ≤ m → m+r < L → p ≤ q →
    q-p ≤ (m-r)*((L:ℤ)-m-r-1) →
    let T := fun x : ℤ => gaussianAt (L-1) x +
      X ^ ((L:ℤ)-x).toNat * gaussianAt (L-2) (x-2)
    ∀ d : ℕ, (X^q.toNat * T r).coeff d ≤ (X^p.toNat * T m).coeff d

/-- Only a positive deficit after both nearest pairs needs a certificate.
It suffices to select at most E strictly positive outer differences. -/
def H2 : Prop :=
  ∀ K i N M a b u v : ℕ, 4 ≤ K → 0 < i → i < K → K < N + i → i < M →
    M + 2 ≤ N + i → 2 * (N + i) ≤ K + 2 * M →
    u * K = a * i → v * K = b * i → K ≤ a + b →
    (K = 4 → i = 2 → K < a + b) →
    0 < a → a < K → 0 < b → b < K →
    let L := M+N
    let B : ℤ := N + (M:ℤ) + 1
    let T := fun r : ℤ => gaussianAt (L-1) r +
      X ^ ((L:ℤ)-r).toNat * gaussianAt (L-2) (r-2)
    ∀ d : ℕ,
    let P := fun t : ℤ => (X^(t*(((a:ℤ)+b)*t+b-(u+(v:ℤ)))).toNat * T (M-(K:ℤ)*t)).coeff d
    let Q := fun t : ℤ => (X^(((a:ℤ)+b)*t^2+(b+(u+(v:ℤ)))*t+v).toNat * T (M-(K:ℤ)*t-i)).coeff d
    let D := fun j : ℤ => P j - Q (if j < 0 then j-1 else j)
    let S := (Icc (-B) B).erase 0
    let A := S.filter (fun j => -1 ≤ j ∧ j ≤ 1)
    let E := Q 0 + Q (-1) - P 0 - ∑ j ∈ A, D j
    0 < E → ∃ U ⊆ S \ A, (U.card:ℤ) ≤ E ∧ (∀ j ∈ U, 0 < D j) ∧ E ≤ ∑ j ∈ U, D j

lemma reflect (L : ℕ) (hl : 2 ≤ L) (r : ℤ) :
    let T := fun x : ℤ => gaussianAt (L-1) x +
      X ^ ((L:ℤ)-x).toNat * gaussianAt (L-2) (x-2)
    T r = T (L-r) := by
  intro T
  have E := peel L r hl
  have F := peel L (L-r) hl
  rw [← mirror L r, mirror (L-2) (L-r-1),
    show ((L-2:ℕ):ℤ)-(L-r-1) = r-1 by omega] at F
  exact add_right_cancel (E.symm.trans F)

lemma step_bound (K s i t v k : ℤ) (hk : 4 ≤ K) (hs : 2 ≤ s)
    (hi : 0 < i) (ht : 0 ≤ t) (ht' : t ≤ 2*i) (hv : 0 ≤ v) (hv' : v ≤ i)
    (hv0 : 0 ≤ k) :
    0 ≤ 2*t*k+v ∧ 2*t*k+v ≤ i*(s+2*K*k-1) := by
  have hh : t ≤ i*K := by nlinarith
  exact ⟨by nlinarith,by nlinarith [mul_le_mul_of_nonneg_right hh hv0]⟩

lemma pairwise_dom (cmp : H1) (L : ℕ) (hl : 2 ≤ L)
    (K i N M a b u v : ℤ) (size : (L:ℤ) = M+N)
    (hk : 4 ≤ K) (hi : 0 < i) (hik : i < K)
    (g : M + 2 ≤ N+i) (g' : 2*(N+i) ≤ K + 2*M)
    (hu : 0 ≤ u) (hu' : u ≤ i) (hv : 0 ≤ v) (hv' : v ≤ i)
    (ha : 0 ≤ a-u) (ha' : a-u ≤ K-i) (hb : 0 ≤ b-v) (hb' : b-v ≤ K-i)
    (d : ℕ) (j : ℤ) :
    let T := fun x : ℤ => gaussianAt (L-1) x +
      X ^ ((L:ℤ)-x).toNat * gaussianAt (L-2) (x-2)
    let P := fun t : ℤ => (X^(t*((a+b)*t+b-(u+v))).toNat * T (M-K*t)).coeff d
    let Q := fun t : ℤ => (X^((a+b)*t^2+(b+(u+v))*t+v).toNat * T (M-K*t-i)).coeff d
    Q (if j < 0 then j-1 else j) ≤ P j := by
  intro T P Q
  by_cases hj : j < 0
  · rw [if_pos hj]
    let m := M-K*j
    let r := M-K*(j-1)-i
    have e := step_bound K (M+K-i-N) (K-i) (a+b-u-v) (a-u) (-j)
      hk (by omega) (by omega) (by omega) (by omega) ha ha' (by omega)
    have hneg : K*j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hj.le
    let p := j*((a+b)*j+b-(u+v))
    let q := (a+b)*(j-1)^2+(b+(u+v))*(j-1)+v
    have gap : q-p = 2*(a+b-u-v)*(-j)+(a-u) := by unfold p q; ring
    change (X^q.toNat * T r).coeff d ≤ (X^p.toNat * T m).coeff d
    have flip (x : ℤ) : T x = T (L-x) := reflect L hl x
    rw [flip r, flip m]
    have hr : r = m+K-i := by unfold r m; ring
    apply cmp L hl (L-r) (L-m) p q (by omega) _ (by omega) _ d
    · unfold m at *; omega
    · rw [gap, show ((L:ℤ)-m)-(L-r) = K-i by omega,
        show (L:ℤ)-(L-m)-(L-r)-1 = M+K-i-N+2*K*(-j)-1 by
          rw [hr,size]; unfold m; ring]
      exact e.2
  rw [if_neg hj]
  have e := step_bound K (N+i-M) i (u+v) v j hk (by omega) hi
    (by omega) (by omega) hv hv' (by omega)
  have hpos : 0 ≤ K*j := mul_nonneg (by omega) (by omega)
  let p := j*((a+b)*j+b-(u+v))
  let q := (a+b)*j^2+(b+(u+v))*j+v
  have gap : q-p = 2*(u+v)*j+v := by unfold p q; ring
  apply cmp L hl (M-K*j-i) (M-K*j) p q (by omega) (by omega) (by omega) _ d
  rw [gap,show M-K*j-(M-K*j-i) = i by ring,
    show (L:ℤ)-(M-K*j)-(M-K*j-i)-1 = N+i-M+2*K*j-1 by rw [size]; ring]
  exact e.2

lemma rearrange (P Q : ℤ → ℤ) (B : ℤ) (hb : 1 ≤ B) :
    let D := fun j : ℤ => P j - Q (if j < 0 then j-1 else j)
    (∑ j ∈ Icc (-B) B, (P j - Q j)) =
      (∑ j ∈ (Icc (-B) B).erase 0, D j) -
        (Q 0 + Q (-1) - P 0) + Q (-B-1) := by
  intro D
  let s := Icc (-B) B
  let R (j : ℤ) := Q (if j < 0 then j-1 else j)
  have he : ∑ j ∈ s.erase (-B), R j = ∑ j ∈ s.erase (-1), Q j := by
    refine sum_bij' (fun j _ => if j < 0 then j-1 else j)
      (fun j _ => if j < 0 then j+1 else j) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals
      intro j hj
      simp only [s,mem_erase,mem_Icc] at *
      split_ifs <;> omega
  have hn : -B ∈ s := mem_Icc.mpr (by omega)
  have h1 : -1 ∈ s := mem_Icc.mpr (by omega)
  have h0 : 0 ∈ s := mem_Icc.mpr (by omega)
  rw [sum_erase_eq_sub hn, sum_erase_eq_sub h1] at he
  rw [show R (-B) = Q (-B-1) by simp only [R,if_pos (show -B < 0 by omega)]] at he
  change (∑ j ∈ s, (P j - Q j)) = (∑ j ∈ s.erase 0, (P j - R j)) - _ + _
  rw [sum_erase_eq_sub h0,sum_sub_distrib,sum_sub_distrib,
      show R 0 = Q 0 by simp [R]]
  linarith

lemma suffice (P Q : ℤ → ℤ) (B : ℤ) (hb : 1 ≤ B)
    (endpt : Q (-B-1) = 0)
    (pairs : ∀ j : ℤ, Q (if j < 0 then j-1 else j) ≤ P j) :
    let D := fun j : ℤ => P j - Q (if j < 0 then j-1 else j)
    let T := (Icc (-B) B).erase 0
    let A := T.filter (fun j => -1 ≤ j ∧ j ≤ 1)
    let C := Q 0 + Q (-1) - P 0
    let E := C - ∑ j ∈ A, D j
    (0 < E →
      ∃ U ⊆ T \ A, (U.card:ℤ) ≤ E ∧ (∀ j ∈ U, 0 < D j) ∧ E ≤ ∑ j ∈ U, D j) →
    0 ≤ ∑ j ∈ Icc (-B) B, (P j - Q j) := by
  intro D T A C E step
  have order (U : Finset ℤ) (h : U ⊆ T) :
      ∑ j ∈ U, D j ≤ ∑ j ∈ T, D j :=
    sum_le_sum_of_subset_of_nonneg h (fun j _ _ => sub_nonneg.mpr (pairs j))
  rw [rearrange P Q B hb,endpt,add_zero,sub_nonneg]
  by_cases h : (∑ j ∈ A, D j) < C
  · obtain ⟨U,hu,_,_,hc⟩ := step (sub_pos.mpr h)
    have dis : Disjoint U A := disjoint_left.mpr fun _ hj => (mem_sdiff.mp (hu hj)).2
    have ht : U ∪ A ⊆ T :=
      union_subset (hu.trans sdiff_subset) (filter_subset _ _)
    have o := order _ ht
    rw [sum_union dis] at o
    exact (sub_le_iff_le_add.mp hc).trans o
  exact (le_of_not_gt h).trans (order A (filter_subset _ _))

lemma endpoint (L : ℕ) (hl : 2 ≤ L) (N M K i : ℤ) (p : ℕ) (d : ℕ)
    (size : (L:ℤ) = M+N) (hk : 4 ≤ K) (hi : i < K) (hm : 0 ≤ M) :
    let B := N + M + 1
    let r := M - K*(-B-1)-i
    (X^p * (gaussianAt (L-1) r +
      X ^ ((L:ℤ)-r).toNat * gaussianAt (L-2) (r-2))).coeff d = 0 := by
  intro B r
  have far : (L:ℤ) < r := by
    unfold r B
    nlinarith [mul_nonneg (show 0 ≤ K-1 by omega) (show 0 ≤ M+N by omega)]
  rw [outside (L:=L-1) (r:=r) (by omega), outside (L:=L-2) (r:=r-2) (by omega)]
  simp

theorem main : H1 → H2 → OMA.R_arxiv_2402_15886_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro cmp cert K i N M a b u v hk hi hik hn hm g g' hu hv hs hex ha ha' hb hb' L B T d
  let P := fun t : ℤ => (X^(t*(((a:ℤ)+b)*t+b-(u+(v:ℤ)))).toNat * T (M-(K:ℤ)*t)).coeff d
  let Q := fun t : ℤ => (X^(((a:ℤ)+b)*t^2+(b+(u+(v:ℤ)))*t+v).toNat * T (M-(K:ℤ)*t-i)).coeff d
  have hl : 2 ≤ L := by unfold L; omega
  have eq : (L:ℤ) = M+(N:ℤ) := by unfold L; omega
  have hB : 1 ≤ B := by unfold B; omega
  have q0 : Q (-B-1) = 0 :=
    endpoint L hl N M K i _ d eq (by omega) (by omega) (by omega)
  rw [finsetSum_coeff]
  simp only [coeff_sub]
  apply suffice P Q B hB q0
  · have f := shift_sizes K i a b u v hi hik hu hv hs hex ha ha' hb hb'
    have h := shift_sizes K i b a v u hi hik hv hu (by omega)
      (fun z w => by have := hex z w; omega) hb hb' ha ha'
    intro j
    exact pairwise_dom cmp L hl K i N M a b u v eq (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) d j
  · exact cert K i N M a b u v hk hi hik hn hm g g' hu hv hs hex ha ha' hb hb' d

end OMA.R_arxiv_2402_15886_R1_H2_R1_H2_R1_H2_R1_H2_R1
