import OMAReductions.R_OeisA71524_conjecture2_R1
import Mathlib

/-!
# A quadratic waiting bound for Sun's odd-order blocks (OEIS A071524)

At exponent one, the block is Hankel on the indicators of primes 2i+5.
Sample at stride p starting with a prime p. All later sampled entries vanish.
A recurrence of length k valid on too long an interval would propagate
a dependence among the sampled windows backwards, contradicting this.
Bertrand's postulate makes the interval quadratic in k.
-/
-- Reduction OeisA71524.conjecture2.R1.H2.R1 of step OeisA71524.conjecture2.R1.H2
-- Credit: @kumagi

namespace OMA.R_OeisA71524_conjecture2_R1_H2_R1

open Finset Matrix

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402992
-- Credit: @kumagi
-- lastIndex and jump are shared with the even-order argument.
lemma lastIndex {F : ℕ → ℕ → ℤ} {k n : ℕ} (hkn : k ≤ n)
    (hk : Matrix.det (fun i j : Fin k => F i.val j.val) ≠ 0)
    (v : Fin n → ℤ) (hv : v ≠ 0)
    (hz : ∀ i : ℕ, i < n → ∑ j : Fin n, F i j.val * v j = 0) :
    ∃ j : Fin n, k ≤ j.val ∧ v j ≠ 0 ∧ ∀ l : Fin n, j.val < l.val → v l = 0 := by
  let S := univ.filter (fun j => v j ≠ 0)
  have hs : S.Nonempty := by
    by_contra h
    exact hv (funext fun j => by
      change v j = 0
      by_contra hj
      exact h ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
  let j := S.max' hs
  have hj := (mem_filter.mp (show j ∈ S from S.max'_mem hs)).2
  have htail (l : Fin n) (h : j.val < l.val) : v l = 0 := by
    by_contra hh
    exact (not_le.mpr (show j < l from h)) (S.le_max' l (mem_filter.mpr ⟨mem_univ _,hh⟩))
  refine ⟨j,?_,hj,htail⟩
  by_contra! h
  let e : Fin k → Fin n := Fin.castLE hkn
  apply hk
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v ∘ e,fun he => hj (congrFun he ⟨j.val,h⟩),funext fun i => ?_⟩
  change ∑ l : Fin k, F i.val l.val * v (e l) = 0
  rw [← hz i.val (lt_of_lt_of_le i.isLt hkn)]
  refine Fintype.sum_of_injective e (fun a b hab => Fin.ext (congrArg (@Fin.val n) hab)) _ _ ?_ (fun _ => rfl)
  intro l hl
  have hl' : k ≤ l.val := le_of_not_gt fun h' => hl ⟨⟨l.val,h'⟩,rfl⟩
  rw [htail l (lt_of_lt_of_le h hl'),mul_zero]

/-- A discrepancy at t with all previous discrepancies zero implies
nonsingularity at order t+1, provided the initial order k is good. -/
lemma jump {a : ℕ → ℤ} {k t : ℕ} (hkt : k ≤ t)
    (hk : Matrix.det (fun i j : Fin k => a (i.val+j.val)) ≠ 0)
    (w : Fin (k+1) → ℤ)
    (hpre : ∀ i : ℕ, i < t → ∑ s : Fin (k+1), a (i+s.val) * w s = 0)
    (ht : ∑ s : Fin (k+1), a (t+s.val) * w s ≠ 0) :
    Matrix.det (fun i j : Fin (t+1) => a (i.val+j.val)) ≠ 0 := by
  intro h
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have rows (i : ℕ) (hi : i < t+1) : ∑ j : Fin (t+1), a (i+j.val) * v j = 0 :=
    congrFun hz ⟨i,hi⟩
  obtain ⟨j,hj,hvj,tail⟩ := lastIndex (F := fun i j => a (i+j)) (by omega) hk v hv rows
  have hh : ∑ l : Fin (t+1), (∑ s : Fin (k+1), a (t-j.val+l.val+s.val) * w s) * v l = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s _
    rw [← zero_mul (w s),← rows (t-j.val+s.val) (by omega),Finset.sum_mul]
    apply sum_congr rfl
    intro l _
    rw [show t-j.val+l.val+s.val = t-j.val+s.val+l.val by omega,mul_right_comm]
  rw [sum_eq_single j] at hh
  · rw [Nat.sub_add_cancel (by omega)] at hh
    exact mul_ne_zero ht hvj hh
  · intro l _ hne
    rcases lt_or_gt_of_ne hne with hl|hl
    · rw [hpre _ (by omega),zero_mul]
    · rw [tail l hl,mul_zero]
  · simp

/-- Every interval (B, (2B+1)(2B+5)+1] contains a good order. -/
def H1 : Prop := ∀ B : ℕ, ∃ k : ℕ, B < k ∧ k ≤ (2*B+1)*(2*B+5)+1 ∧
  Matrix.det (fun i j : Fin k => if (2*(i.val+j.val)+5).Prime then (1:ℤ) else 0) ≠ 0

/-- Cofinal perfect matching sign imbalance for the higher powers. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → ∀ B : ℕ, ∃ k : ℕ, B ≤ k ∧
  (∑ σ : Equiv.Perm (Fin k),
    if ∀ j : Fin k, ((2*(σ j).val+3)^(2^m)+(2*j.val+2)^(2^m)).Prime
    then (Equiv.Perm.sign σ : ℤ) else 0) ≠ 0

/-- Eventually, no weighting using the newest column can vanish on
all earlier rows and still vanish at the new row. -/
def H3 : Prop := ∀ m : ℕ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
  ∀ w : Fin (k+1) → ℤ, w (Fin.last k) ≠ 0 →
    (∀ i : ℕ, i < k →
      (∑ j : Fin (k+1), if ((2*i+3)^(2^m)+(2*j.val+2)^(2^m)).Prime then w j else 0) = 0) →
    (∑ j : Fin (k+1), if ((2*k+3)^(2^m)+(2*j.val+2)^(2^m)).Prime then w j else 0) ≠ 0

/-- A nonzero recurrence vector need not start with a nonzero entry.
Use its first nonzero coefficient and the last nonzero value before
the given zero block. -/
lemma backwards {k r b : ℕ} (hb : r ≤ b)
    (w : Fin (k+1) → ℤ) (hw : w ≠ 0) (hr : k ≤ r ∨ w 0 ≠ 0) (g : ℕ → ℤ)
    (hrec : ∀ i : ℕ, i ≤ b → ∑ s : Fin (k+1), g (i+s.val) * w s = 0)
    (hblock : ∀ i : ℕ, i < k → g (b+i) = 0) : g r = 0 := by
  by_contra h
  let S := univ.filter (fun j => w j ≠ 0)
  have hs : S.Nonempty := by
    by_contra hn
    exact hw (funext fun j => by
      change w j = 0
      by_contra hj
      exact hn ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
  let d := S.min' hs
  have hd := (mem_filter.mp (show d ∈ S from S.min'_mem hs)).2
  have hdr : d.val ≤ r := by
    rcases hr with hr|hr
    · omega
    · have hh : d ≤ 0 := S.min'_le _ (mem_filter.mpr ⟨mem_univ _,hr⟩)
      exact le_trans (show d.val ≤ 0 from hh) (Nat.zero_le r)
  let T := (range (b+1)).filter (fun i => g i ≠ 0)
  have ht : T.Nonempty := ⟨r,mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩⟩
  let u := T.max' ht
  obtain ⟨hu,hu'⟩ := mem_filter.mp (show u ∈ T from T.max'_mem ht)
  have hur : r ≤ u := T.le_max' r (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
  have hub := mem_range.mp hu
  have hstop : k = 0 ∨ u < b := by
    by_contra! hh
    exact hu' (by simpa only [Nat.add_zero,show u = b by omega] using hblock 0 (by omega))
  have hh := hrec (u-d.val) (by omega)
  rw [sum_eq_single d] at hh
  · rw [Nat.sub_add_cancel (by omega)] at hh
    exact mul_ne_zero hu' hd hh
  · intro j _ hj
    by_cases hz : w j = 0
    · rw [hz,mul_zero]
    have hlt : d < j := lt_of_le_of_ne
      (S.min'_le _ (mem_filter.mpr ⟨mem_univ _,hz⟩)) (Ne.symm hj)
    let x := u-d.val+j.val
    have hux : u < x := by unfold x; omega
    suffices hx : g x = 0 by rw [show g (u-d.val+j.val) = 0 from hx,zero_mul]
    by_cases hx : x < b
    · by_contra hne
      exact (not_le.mpr hux) (T.le_max' x (mem_filter.mpr ⟨mem_range.mpr (by omega),hne⟩))
    · rw [← Nat.add_sub_of_le (le_of_not_gt hx)]
      apply hblock
      unfold x at *
      omega
  · simp

/-- A single isolated value along a progression rules out *every*
order-k recurrence in a finite prefix. The window dependence is obtained
over the integers by appending a zero row. -/
lemma stride {k r p : ℕ} {a : ℕ → ℤ} 
    (hone : a r = 1) (hzero : ∀ j : ℕ, 0 < j → a (r+j*p) = 0)
    (w : Fin (k+1) → ℤ) (hw : w ≠ 0) (hr : k ≤ r ∨ w 0 ≠ 0) :
    ∃ i : ℕ, i ≤ r+k*p ∧ (∑ s : Fin (k+1), a (i+s.val)*w s) ≠ 0 := by
  by_contra! h
  let M : Matrix (Fin (k+1)) (Fin (k+1)) ℤ :=
    fun i j => if i.val < k then a (r+i.val+j.val*p) else 0
  have hm : M.det = 0 := det_eq_zero_of_row_eq_zero (Fin.last k) (by simp [M])
  obtain ⟨c,hc,hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hm
  let S := univ.filter (fun j => c j ≠ 0)
  have hs : S.Nonempty := by
    by_contra hn
    exact hc (funext fun j => by
      change c j = 0
      by_contra hj
      exact hn ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
  let d := S.min' hs
  have hd := (mem_filter.mp (show d ∈ S from S.min'_mem hs)).2
  have hle (j : Fin (k+1)) (hj : c j ≠ 0) : d.val ≤ j.val :=
    S.min'_le _ (mem_filter.mpr ⟨mem_univ _,hj⟩)
  let g := fun i : ℕ => ∑ j : Fin (k+1), a (i+(j.val-d.val)*p) * c j
  have g0 : g r ≠ 0 := by
    unfold g
    rw [sum_eq_single d]
    · simpa only [Nat.sub_self,zero_mul,add_zero,hone,one_mul] using hd
    · intro j _ hj
      by_cases hz : c j = 0
      · rw [hz,mul_zero]
      have hlt : d.val < j.val := lt_of_le_of_ne (hle j hz) (fun e => hj (Fin.ext e.symm))
      rw [hzero _ (Nat.sub_pos_of_lt hlt),zero_mul]
    · simp
  apply g0
  apply backwards (Nat.le_add_right r (d.val*p)) w hw hr
  · intro i hi
    unfold g
    simp_rw [Finset.sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    by_cases hj : c j = 0
    · simp [hj]
    have hb : i+(j.val-d.val)*p ≤ r+k*p := by
      have hh := Nat.add_le_add_right hi ((j.val-d.val)*p)
      have he : r+d.val*p+(j.val-d.val)*p = r+j.val*p := by
        rw [add_assoc,← add_mul,Nat.add_sub_of_le (hle j hj)]
      rw [he] at hh
      exact le_trans hh (Nat.add_le_add_left (Nat.mul_le_mul_right p (by omega)) _)
    rw [← zero_mul (c j),← h _ hb,Finset.sum_mul]
    apply sum_congr rfl
    intro s _
    rw [show i+s.val+(j.val-d.val)*p = i+(j.val-d.val)*p+s.val by omega,mul_right_comm]
  · intro i hi
    have eq : ∑ j : Fin (k+1), M ⟨i,by omega⟩ j * c j = 0 := congrFun hMc ⟨i,by omega⟩
    unfold g
    rw [← eq]
    apply sum_congr rfl
    intro j _
    by_cases hj : c j = 0
    · simp [hj]
    simp only [M,hi,if_true]
    rw [show r+d.val*p+i+(j.val-d.val)*p = r+i+j.val*p by
      rw [add_right_comm r,add_assoc,← add_mul,Nat.add_sub_of_le (hle j hj)]]

/-- Bertrand gives an odd prime of the form 2r+c. Every later
term in the sampled progression is a proper multiple of that prime. -/
lemma primeWindow {B k c : ℕ} (hc : Odd c) (hc3 : 3 ≤ c) (hk : k ≤ B) (w : Fin (k+1) → ℤ) (hw : w ≠ 0) :
    ∃ i : ℕ, i ≤ (2*B+1)*(2*B+c) ∧
      (∑ s : Fin (k+1), (if (2*(i+s.val)+c).Prime then (1:ℤ) else 0)*w s) ≠ 0 := by
  obtain ⟨v,hv⟩ := hc
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2*B+c) (by omega)
  obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
  let r := u-v
  have he : 2*r+c = p := by unfold r; omega
  let a : ℕ → ℤ := fun n => if (2*n+c).Prime then 1 else 0
  have hone : a r = 1 := if_pos (by rwa [he])
  have hz (j : ℕ) (hj : 0 < j) : a (r+j*p) = 0 := by
    apply if_neg
    have heq : 2*(r+j*p)+c = p*(1+2*j) := by rw [← he]; ring
    apply Nat.not_prime_of_dvd_of_lt (m := p) _ hp.two_le
    · rw [heq]
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < 1+2*j by omega) hp.pos
    · rw [heq]
      exact dvd_mul_right _ _
  obtain ⟨i,hi,hw'⟩ := stride hone hz w hw (Or.inl (by omega))
  refine ⟨i,hi.trans ?_,hw'⟩
  have hkp := Nat.mul_le_mul hk hhi
  nlinarith

lemma jumpWithin {a : ℕ → ℤ} {k L : ℕ}
    (hk : Matrix.det (fun i j : Fin k => a (i.val+j.val)) ≠ 0)
    (w : Fin (k+1) → ℤ)
    (hz : (fun i j : Fin (k+1) => a (i.val+j.val) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) *ᵥ w = 0)
    (hex : ∃ i : ℕ, i ≤ L ∧ (∑ s : Fin (k+1), a (i+s.val)*w s) ≠ 0) :
    ∃ n : ℕ, k < n ∧ n ≤ L+1 ∧ Matrix.det (fun i j : Fin n => a (i.val+j.val)) ≠ 0 := by
  classical
  let t := Nat.find hex
  have ht : t ≤ L ∧
      (∑ s : Fin (k+1), a (t+s.val)*w s) ≠ 0 := Nat.find_spec hex
  have hkt : k ≤ t := by
    by_contra! hlt
    exact ht.2 (congrFun hz ⟨t,by omega⟩)
  have hp (i : ℕ) (hi : i < t) : ∑ s : Fin (k+1), a (i+s.val)*w s = 0 := by
    by_contra hne
    exact Nat.find_min hex hi ⟨hi.le.trans ht.1,hne⟩
  have hg := jump (a := a) hkt hk w hp ht.2
  exact ⟨t+1,by omega,Nat.succ_le_succ ht.1,hg⟩

/-- A second good section at offset c+2 forces the initial coefficient
of every failed border relation to be nonzero. For prime c this improves
the quadratic bound to k*c+1 by using stride c from the very start. -/
theorem twoOffsets {c k : ℕ} (hc : c.Prime)
    (hk : Matrix.det (fun i j : Fin k =>
      if (2*(i.val+j.val)+c).Prime then (1:ℤ) else 0) ≠ 0)
    (hs : Matrix.det (fun i j : Fin k =>
      if (2*(i.val+j.val)+(c+2)).Prime then (1:ℤ) else 0) ≠ 0) :
    ∃ n : ℕ, k < n ∧ n ≤ k*c+1 ∧ Matrix.det (fun i j : Fin n =>
      if (2*(i.val+j.val)+c).Prime then (1:ℤ) else 0) ≠ 0 := by
  let a : ℕ → ℤ := fun n => if (2*n+c).Prime then 1 else 0
  by_cases h : Matrix.det (fun i j : Fin (k+1) => a (i.val+j.val)) = 0
  · obtain ⟨w,hw,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have hw0 : w 0 ≠ 0 := by
      intro he
      apply hs
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      refine ⟨fun j => w j.succ,?_,?_⟩
      · intro hh
        apply hw
        funext j
        exact Fin.cases he (fun l => congrFun hh l) j
      · funext i
        have heq : ∑ j : Fin (k+1), a (i.val+j.val) * w j = 0 :=
          congrFun hz i.castSucc
        rw [Fin.sum_univ_succ,he,mul_zero,zero_add] at heq
        change (∑ j : Fin k, (if (2*(i.val+j.val)+(c+2)).Prime then (1:ℤ) else 0) * w j.succ) = 0
        refine Eq.trans ?_ heq
        apply sum_congr rfl
        intro j _
        unfold a
        rw [show 2*(i.val+j.succ.val)+c = 2*(i.val+j.val)+(c+2) by rw [Fin.val_succ]; omega]
    have hone : a 0 = 1 := if_pos (by simpa using hc)
    have hzero (j : ℕ) (hj : 0 < j) : a (0+j*c) = 0 := by
      apply if_neg
      have eq : 2*(0+j*c)+c = c*(1+2*j) := by ring
      rw [eq]
      apply Nat.not_prime_of_dvd_of_lt (dvd_mul_right c _) hc.two_le
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < 1+2*j by omega) hc.pos
    have hex := stride hone hzero w hw (Or.inr hw0)
    rw [zero_add] at hex
    exact jumpWithin (a := a) hk w hz hex
  · exact ⟨k+1,by omega,Nat.succ_le_succ (by simpa using Nat.mul_le_mul_left k hc.pos),h⟩

/-- Take the largest good order k up to B. If its next border is
singular, the discrepancy must first occur inside the quadratic window.
The jump lemma supplies a new good order, necessarily beyond B. -/
theorem oddOffset {c : ℕ} (hc : Odd c) (hc3 : 3 ≤ c) (B : ℕ) :
    ∃ k : ℕ, B < k ∧ k ≤ (2*B+1)*(2*B+c)+1 ∧
      Matrix.det (fun i j : Fin k => if (2*(i.val+j.val)+c).Prime then (1:ℤ) else 0) ≠ 0 := by
  let a : ℕ → ℤ := fun n => if (2*n+c).Prime then 1 else 0
  let good : ℕ → Prop := fun n => Matrix.det (fun i j : Fin n => a (i.val+j.val)) ≠ 0
  classical
  let S := (range (B+1)).filter good
  have h0 : good 0 := by unfold good; erw [Matrix.det_fin_zero]; exact one_ne_zero
  have hs : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),h0⟩⟩
  let k := S.max' hs
  obtain ⟨hb,hk⟩ := mem_filter.mp (show k ∈ S from S.max'_mem hs)
  have hkb : k ≤ B := Nat.le_of_lt_succ (mem_range.mp hb)
  have after (n : ℕ) (hn : k < n) (hg : good n) : B < n := by
    by_contra! h
    exact (not_le.mpr hn) (S.le_max' n (mem_filter.mpr ⟨mem_range.mpr (by omega),hg⟩))
  by_cases h : good (k+1)
  · exact ⟨k+1,after _ (by omega) h,by nlinarith,h⟩
  unfold good at h
  obtain ⟨w,hw,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (not_not.mp h)
  obtain ⟨n,hn,hl,hg⟩ := jumpWithin (a := a) hk w hz (primeWindow hc hc3 hkb w hw)
  exact ⟨n,after _ hn hg,hl,hg⟩

theorem quadratic : H1 := oddOffset (show Odd 5 from ⟨2,rfl⟩) (by decide)

-- The remaining signed-count and extension arguments adapt the even-order
-- proof in https://github.com/lefttosolve2/open-math-agents/pull/402992.
-- Credit: @kumagi
lemma signedCount (m k : ℕ) :
    Matrix.det (fun i j : Fin k =>
      if ((2*i.val+3)^(2^m)+(2*j.val+2)^(2^m)).Prime then (1:ℤ) else 0) =
    ∑ σ : Equiv.Perm (Fin k),
      if ∀ j : Fin k, ((2*(σ j).val+3)^(2^m)+(2*j.val+2)^(2^m)).Prime
      then (Equiv.Perm.sign σ : ℤ) else 0 := by
  erw [Matrix.det_apply']
  apply sum_congr rfl
  intro σ _
  simp only [Fintype.prod_ite_zero,prod_const_one,Int.cast_id,mul_ite,mul_one,mul_zero]

lemma weighted (m k i : ℕ) (w : Fin (k+1) → ℤ) :
    (∑ j : Fin (k+1), if ((2*i+3)^(2^m)+(2*j.val+2)^(2^m)).Prime then w j else 0) =
    ∑ j : Fin (k+1), (if ((2*i+3)^(2^m)+(2*j.val+2)^(2^m)).Prime then (1:ℤ) else 0) * w j := by
  simp only [ite_mul,one_mul,zero_mul]

theorem main : H1 → H2 → H3 → OMA.R_OeisA71524_conjecture2_R1.H2 := by
  intro h1 h2 h3 m
  let F : ℕ → ℕ → ℤ := fun i j =>
    if ((2*i+3)^(2^m)+(2*j+2)^(2^m)).Prime then 1 else 0
  let good : ℕ → Prop := fun k => Matrix.det (fun i j : Fin k => F i.val j.val) ≠ 0
  obtain ⟨N,hN⟩ := h3 m
  have start : ∃ b : ℕ, N ≤ b ∧ good b := by
    by_cases hm : m = 0
    · obtain ⟨b,hb,_,h⟩ := h1 N
      refine ⟨b,hb.le,?_⟩
      have he : (fun i j : Fin b => F i.val j.val) =
          (fun i j : Fin b => if (2*(i.val+j.val)+5).Prime then (1:ℤ) else 0) := by
        funext i j
        simp only [F,hm,pow_zero,pow_one]
        rw [show 2*i.val+3+(2*j.val+2) = 2*(i.val+j.val)+5 by omega]
      unfold good
      rwa [he]
    · obtain ⟨b,hb,h⟩ := h2 m (by omega) N
      exact ⟨b,hb,by unfold good F; rwa [signedCount]⟩
  obtain ⟨b,hb,hgood⟩ := start
  have step (k : ℕ) (hk : b ≤ k) (hg : good k) : good (k+1) := by
    intro h
    obtain ⟨w,hw,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have rows (i : ℕ) (hi : i < k+1) : ∑ j : Fin (k+1), F i j.val * w j = 0 :=
      congrFun hz ⟨i,hi⟩
    obtain ⟨j,hj,hwj,_⟩ := lastIndex (F := F) (Nat.le_succ k) hg w hw rows
    have hwlast : w (Fin.last k) ≠ 0 := by
      rwa [show Fin.last k = j by ext; simp; omega]
    apply hN k (le_trans hb hk) w hwlast
    · intro i hi
      rw [weighted]
      exact rows i (by omega)
    · rw [weighted]
      exact rows k (by omega)
  refine ⟨b,fun k hk => ?_⟩
  exact Nat.le_induction hgood step k (le_of_lt hk)

/-- Neither remaining condition strengthens the original target. -/
theorem necessary (h : OMA.R_OeisA71524_conjecture2_R1.H2) : H2 ∧ H3 := by
  constructor
  · intro m _ B
    obtain ⟨N,hN⟩ := h m
    refine ⟨N+B+1,by omega,?_⟩
    rw [← signedCount]
    exact hN _ (by omega)
  · intro m
    obtain ⟨N,hN⟩ := h m
    refine ⟨N,?_⟩
    intro k hk w hlast hpre hnew
    apply hN (k+1) (by omega)
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨w,fun e => hlast (congrFun e _),funext fun i => ?_⟩
    change (∑ j : Fin (k+1), (if ((2*i.val+3)^(2^m)+(2*j.val+2)^(2^m)).Prime
      then (1:ℤ) else 0) * w j) = 0
    rw [← weighted]
    by_cases hi : i.val < k
    · exact hpre _ hi
    · rwa [show i.val = k by omega]

theorem criterion : OMA.R_OeisA71524_conjecture2_R1.H2 ↔ H2 ∧ H3 :=
  ⟨necessary,fun ⟨h2,h3⟩ => main quadratic h2 h3⟩

end OMA.R_OeisA71524_conjecture2_R1_H2_R1
