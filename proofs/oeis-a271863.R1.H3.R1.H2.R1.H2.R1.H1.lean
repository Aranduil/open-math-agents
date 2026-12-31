import OMAReductions.R_oeis_a271863_R1_H3_R1_H2_R1_H2_R1

-- Credit: @StarrySky123123
-- Source: https://oeis.org/A271863 (Max Barrentine)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/407725 (@jdehorty)
-- The backward involutions and finite width certificate adapt the earlier
-- block proof, following @moussan and @rongou. The boundary test below
-- is an equivalence for arbitrary prefix and width bounds.

namespace ReversalWindow

open OMA.S_oeis_a271863

private def tri (r : ℕ) := r * (r+1) / 2

-- Only a guess. Both defining inequalities are verified at each step.
private def row (n : ℕ) := ((8*n+1).sqrt+1)/2

private def slot (n : ℕ) := tri (row n) - (n+1)

-- First 51 proposed labels, six bits per label, least significant first.
private def early (i : ℕ) : ℕ :=
  (0x2ae29ef3b30aed565ba4c627a38689949db7da7205dd3582516563d23904cb14c2871880c4081 >>> (6*i)) % 64

private def width (n : ℕ) := early (slot n)

private def flipAt (n w j : ℕ) :=
  if n < j ∧ j ≤ n+w then n+n+w+1-j else j

private def back : ℕ → ℕ → ℕ
  | 0, j => j+1
  | n+1, j => back n (flipAt n (width n) j)

private def valid (n : ℕ) : Bool :=
  decide (tri (row n - 1) ≤ n ∧ n < tri (row n) ∧ slot n ≤ n ∧
    width n ≤ 59 ∧ width n = back (slot n) (slot n))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
private theorem entries : (List.range 1321).all valid = true := by decide +kernel

private lemma dataAt {n : ℕ} (h : n < 1321) :
    tri (row n - 1) ≤ n ∧ n < tri (row n) ∧ slot n ≤ n ∧
    width n ≤ 59 ∧ width n = back (slot n) (slot n) := by
  exact of_decide_eq_true (List.all_eq_true.mp entries n (List.mem_range.mpr h))

private lemma slot_correct {n : ℕ} (h : n < 1321) :
    reversalIndex n = slot n := by
  obtain ⟨lo,hi,_⟩ := dataAt h
  let S := {s : ℕ | n < tri s}
  have hmem : row n ∈ S := hi
  have e : sInf S = row n := by
    refine le_antisymm (Nat.sInf_le hmem) ?_
    have hm : n < tri (sInf S) := Nat.sInf_mem ⟨_,hmem⟩
    by_contra! hlt
    have le : sInf S ≤ row n - 1 := by omega
    have mono : tri (sInf S) ≤ tri (row n - 1) :=
      Nat.div_le_div_right (Nat.mul_le_mul le (Nat.succ_le_succ le))
    exact hm.not_ge (mono.trans lo)
  change tri (sInf S) - (n+1) = tri (row n) - (n+1)
  rw [e]

private lemma invol (n w : ℕ) : Function.Involutive (flipAt n w) := by
  intro i
  unfold flipAt
  split_ifs <;> omega

/-- The true reversal length at stage n. -/
private noncomputable def len (n : ℕ) := arrangement n (reversalIndex n)

private lemma update (n j : ℕ) :
    arrangement (n+1) j = arrangement n (flipAt n (len n) j) := by
  rw [arrangement]
  dsimp only [flipAt,len]
  split <;> rfl

private lemma injective (n : ℕ) : Function.Injective (arrangement n) := by
  induction n with
  | zero => exact Nat.succ_injective
  | succ n ih =>
    intro i j h
    rw [update,update] at h
    exact (invol n (len n)).injective (ih h)

private lemma locate (n : ℕ) {m : ℕ} (h : 0 < m) : ∃ j, arrangement n j = m := by
  induction n with
  | zero => exact ⟨m-1,by rw [arrangement]; exact Nat.sub_add_cancel h⟩
  | succ n ih =>
    obtain ⟨j,hj⟩ := ih
    exact ⟨flipAt n (len n) j, by rw [update,invol n (len n) j,hj]⟩

private lemma printed {i n : ℕ} (h : i ≤ n) : arrangement n i = a i := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n le ih => rw [update,flipAt,if_neg (fun e => le.not_gt e.1),ih]

private lemma untouched {n b j : ℕ} (h : ∀ s < n, len s ≤ b) (hj : n+b ≤ j) :
    arrangement n j = j+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := h n (by omega)
    rw [update,flipAt,if_neg (by omega)]
    exact ih (fun s hs => h s (by omega)) (by omega)

def Covers (n m : ℕ) : Prop := ∀ v, 0 < v → v ≤ m → ∃ i < n, a i = v

/-- An exact test for any prefix. The infinite part of the unused tail
beyond the b tested positions still has its original labels. -/
theorem boundary_iff (n b m : ℕ) (h : ∀ s < n, arrangement s (reversalIndex s) ≤ b) :
    Covers n m ↔ m ≤ n+b ∧ ∀ j < b, m < arrangement n (n+j) := by
  have missing {j : ℕ} (hj : n ≤ j) (all : Covers n m) : m < arrangement n j := by
    by_contra! small
    have pos (k i : ℕ) : 0 < arrangement k i := by
      induction k generalizing i with
      | zero => simp [arrangement]
      | succ k ih => rw [update];exact ih _
    obtain ⟨i,hi,e⟩ := all _ (pos _ _) small
    have := injective n ((printed hi.le).trans e)
    omega
  constructor
  · intro all
    have low := missing (Nat.le_add_right n b) all
    rw [untouched (n:=n) (b:=b) h le_rfl] at low
    exact ⟨by omega,fun j _ => missing (by omega) all⟩
  · rintro ⟨cap,block⟩ v hv hs
    obtain ⟨i,e⟩ := locate n hv
    have hi : i < n := by
      by_contra! late
      by_cases far : n+b ≤ i
      · rw [untouched h far] at e
        omega
      have := block (i-n) (by omega)
      rw [Nat.add_sub_of_le late,e] at this
      omega
    exact ⟨i,hi,(printed hi.le).symm.trans e⟩

private lemma correct (n : ℕ) (h : n ≤ 1321) (j : ℕ) : arrangement n j = back n j := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨_,_,hs,_,hw⟩ := dataAt (n := n) h
      have length_eq : len n = width n := by
        rw [len,slot_correct h,printed hs,a,ih _ (by omega) (by omega),hw]
      rw [update,back,length_eq]
      exact ih n (by omega) (by omega) _

private theorem bounded (i : ℕ) (hi : i < 1321) :
    arrangement i (reversalIndex i) ≤ 59 := by
  obtain ⟨_,_,hs,hw,he⟩ := dataAt hi
  rw [slot_correct hi,printed hs,a,correct _ (by omega),←he]
  exact hw

/-- A label at least b positions beyond this stage is already final
in the backward search. This cut substantially reduces the certificate. -/
private def shortBack : ℕ → ℕ → ℕ
  | 0, j => j+1
  | n+1, j =>
    if n+1+59 ≤ j then j+1 else shortBack n (flipAt n (width n) j)

private theorem short_eq (n : ℕ) (hn : n ≤ 1321) (i : ℕ) : arrangement n i = shortBack n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [shortBack]
    split
    · exact untouched (b:=59) (fun s h => bounded s (by omega)) (by omega)
    · have w : len n = width n := by
        obtain ⟨_,_,hs,_,hw⟩ := dataAt (n:=n) hn
        rw [len,slot_correct hn,printed hs,a,correct _ (by omega),hw]
      rw [update,w,ih (by omega)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9000000 in
private theorem edge :
    (List.range 59).all (fun k => decide (1258 < shortBack 1321 (1321+k))) = true ∧
    shortBack 1321 1320 = 1189 ∧ shortBack 1321 1335 = 1259 := by decide +kernel

/-- The largest complete initial interval in the first 1321 entries. -/
theorem exact_cover (m : ℕ) : Covers 1321 m ↔ m ≤ 1258 := by
  rw [boundary_iff 1321 59 m bounded]
  constructor
  · rintro ⟨_,h⟩
    have u := h 14 (by decide)
    rw [short_eq _ le_rfl,show 1321+14 = 1335 by rfl,edge.2.2] at u
    omega
  · intro hm
    refine ⟨by omega, fun j hj => ?_⟩
    rw [short_eq _ le_rfl]
    have q : 1258 < shortBack 1321 (1321+j) := of_decide_eq_true
      (List.all_eq_true.mp edge.1 j (List.mem_range.mpr hj))
    exact lt_of_le_of_lt hm q

/-- 1189 is the last needed label, so no shorter prefix suffices. -/
theorem least_prefix :
    IsLeast {n : ℕ | ∀ m : ℕ, 600 < m → m ≤ 1200 → ∃ i < n, a i = m} 1321 := by
  constructor
  · exact fun m lo hi => (exact_cover 1258).mpr le_rfl m (by omega) (by omega)
  · intro n hn
    obtain ⟨j,hj,he⟩ := hn 1189 (by decide) (by decide)
    by_contra! lt
    have e : arrangement 1321 1320 = 1189 := (short_eq 1321 le_rfl _).trans edge.2.1
    have := injective 1321 (((printed (i:=j) (n:=1321) (by omega)).trans he).trans e.symm)
    omega

end ReversalWindow

theorem OMA.solution : OMA.R_oeis_a271863_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi
  obtain ⟨i,_,e⟩ := ReversalWindow.least_prefix.1 m lo hi
  exact ⟨i,e⟩
