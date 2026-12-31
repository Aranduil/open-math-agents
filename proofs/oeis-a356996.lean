import OMAStatements.S_oeis_a356996
import Mathlib

/- The Narayana ramp formula through a_eq and start_eq is adapted from Squee451,
Left to Solve PR 34958, commit 1f71a7f1e370cbdd42b018607c8b254af1f630bb.
That proof determines A356989. The derived sequence A356996 is classified below. -/
open OMA.S_oeis_a356996

namespace NarayanaRamp

abbrev C := A000930

lemma C_rec (j : ℕ) : C (j + 3) = C (j + 2) + C j := by rfl


-- Use the interval invariant from the repository proof for A356989.
open OMA.S_oeis_a356996 renaming A000930→A,nestedPrefix→P,A179070→S
def H (f : ℕ → ℕ) r n := ∀ k, ∀ i ≤ n, A (k+r+3) ≤ i → i ≤ A (k+r+4) → f i = A (k+2)+min (i-A (k+r+3)) (A k)
theorem m k : 0 < A k ∧ A k ≤ A (k+1) ∧ A (k+1) ≤ A (k+2) ∧ S (k+4) = A (k+3)+A k  := by
  fun_induction A k <;> grind [A,S]
set_option maxHeartbeats 1200000 in
theorem K n : (P n).length = n+1 ∧ H ((P n).getD · 0) 0 n := by
  induction' n with n h
  · grind [P,m,H]
  use by grind [P]
  have t := h.2
  generalize e : ((P n).getD · 0) = f at t
  have p : H f^[3] 2 n := by
    intro k
    simp
    grind (splits:=20) [A,m k,t k,t (k+1),t (k+2)]
  rintro k i (_|_) b c
  · obtain _|_|_|k := k
    iterate 3
      simp [A] at b c
      interval_cases n <;> rfl
    grind (splits:=30) [P,f.iterate_succ_apply 3,A,m k,p k,p (k+1),t (k+2),t (k+3)]
  grind [P,H]

lemma C_pos (k : ℕ) : 1 ≤ C k := (m k).1
lemma C_mono : Monotone C := monotone_nat_of_le_succ fun k => (m k).2.1
lemma start_eq (k : ℕ) : A179070 (k+4) = C (k+3)+C k := (m k).2.2.2
lemma F_offset (j t : ℕ) (ht : t ≤ C (j + 1)) :
    base (C (j + 3) + t) = C (j + 2) + min t (C j) := by
  have h : C (j+4) = C (j+3) + C (j+1) := rfl
  simpa only [Nat.add_zero, Nat.add_sub_cancel_left,C,base] using
    (K (C (j+3)+t)).2 j _ le_rfl (Nat.le_add_right _ _) (by change _ ≤ C (j+4); omega)

end NarayanaRamp

namespace NarayanaBinary
open OMA.S_oeis_a356996

def count (n : ℕ) (f : List Bool → Bool) := (words n).countP f

lemma count_succ (n : ℕ) (f : List Bool → Bool) :
    count (n+1) f=count n (fun w=>f (true::w))+count n (fun w=>f (false::w)) := by
  simp [count,words,List.countP_map,Function.comp_def]

lemma clean_true (w : List Bool) : allowed (true::w)=allowed w := by
  cases w with
  | nil => rfl
  | cons a xs => cases xs <;> simp [allowed]

lemma count_no (n : ℕ) : count n (fun _=>false)=0 := by simp [count]

lemma avoids_rec (n : ℕ) : A164316 (n+3)=A164316 (n+2)+A164316 n := by
  change count ((n+2)+1) allowed=count (n+2) allowed+count n allowed
  rw [count_succ]
  simp only [clean_true]
  congr 1
  rw [count_succ,count_succ n,count_succ n]
  simp only [allowed,Bool.false_or,Bool.true_and,Bool.false_and,clean_true,count_no,Nat.add_zero]

end NarayanaBinary

namespace BalaDerived
open OMA.S_oeis_a356996 NarayanaRamp NarayanaBinary

lemma rb (k t : ℕ) (ht : t ≤ C (k+4)) :
    derived (C (k+6)+t) =
      ((min t (C (k+3)):ℕ):ℤ) - (min t (C (k+2)):ℕ) - (min (t-C (k+3)) (C k):ℕ) := by
  have r0:=C_rec k
  have r1:=C_rec (k+1); have r2:=C_rec (k+2); have r3:=C_rec (k+3)
  simp only [Nat.add_assoc,Nat.reduceAdd] at r1 r2 r3
  have B := F_offset (k+3) t (by simpa [Nat.add_assoc] using ht)
  simp only [Nat.add_assoc,Nat.reduceAdd] at B
  have U : min t (C (k+3)) ≤ C (k+3) := min_le_right .. 
  have BB:= F_offset (k+2) (min t (C (k+3))) (by simp [Nat.add_assoc])
  simp only [Nat.add_assoc,Nat.reduceAdd] at BB
  have V : C (k+6)+t - (C (k+5)+min t (C (k+3)))=C (k+3)+(t-C (k+3)) := by omega
  have Vb := F_offset k (t-C (k+3)) (by omega)
  unfold derived; rw [B,BB,V,Vb]
  have mm : min (min t (C (k+3))) (C (k+2))=min t (C (k+2)) := by omega
  rw [mm]; push_cast; omega

lemma length_eq (k : ℕ) : A164316 (k+2)=C (k+4)+C k := by
  induction k using A000930.induct <;> first | decide | grind [A000930,avoids_rec]

lemma starts_len (k : ℕ) : rowStart (k+1)=rowStart k+A164316 (k+2) := by
  rw [length_eq]
  grind [rowStart,A000930]

lemma room (k : ℕ) : 2*C k+1 ≤ A164316 (k+2) := by
  rw [length_eq]
  have u := NarayanaRamp.m k
  have v := NarayanaRamp.m (k+1)
  dsimp only [C]
  grind [A000930]

lemma shape (k t : ℕ) (ht : t < A164316 (k+2)) :
    derived (rowStart k+t)=((if t<C k then t+1 else 2*C k-1-t:ℕ):ℤ) := by
  have h0:=C_rec k; have h1:=C_rec (k+1); have h4:=C_rec (k+4)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h1 h4
  have p:=C_pos k
  have mono:=C_mono (show k ≤ k+1 by omega)
  rw [length_eq] at ht
  let v:=C (k+2)+1+t
  have he : rowStart k+t=C (k+6)+v := by unfold rowStart v;dsimp only [C];omega
  rw [he]
  by_cases hv : v ≤ C (k+4)
  · rw [rb k v hv]; dsimp [v]
    split <;> omega
  · let u:=v-C (k+4)
    have le : u ≤ C (k+5) := by dsimp [u,v]; have := C_mono (show k+3 ≤ k+5 by omega);omega
    have h := rb (k+1) u (by simpa only [Nat.add_assoc,Nat.reduceAdd] using le)
    simp only [Nat.add_assoc,Nat.reduceAdd] at h
    have eq : C (k+6)+v=C (k+7)+u := by dsimp [u];omega
    rw [eq,h]; dsimp [u,v] at *; split <;> omega

end BalaDerived

namespace BalaDerived
open OMA.S_oeis_a356996 NarayanaRamp NarayanaBinary

def tent (h t : ℕ) := if t<h then t+1 else 2*h-1-t

lemma shape' (k t : ℕ) (h : t<A164316 (k+2)) :
    derived (rowStart k+t)=(tent (C k) t:ℤ) := shape k t h

lemma initial {n : ℕ} (hn : 3 ≤ n) (hu : n<8) : derived n=0 := by
  interval_cases n <;> decide

lemma grows (k : ℕ) : k+8 ≤ rowStart k := by
  induction k with
  | zero => decide
  | succ k ih => rw [starts_len]; have := room k;omega

lemma row_cover {n : ℕ} (hn : 8 ≤ n) :
    ∃ k t : ℕ, n=rowStart k+t ∧ t<A164316 (k+2) := by
  induction n,hn using Nat.le_induction with
  | base => exact ⟨0,0,rfl,by decide⟩
  | succ n _ ih =>
    obtain ⟨k,t,rfl,h⟩ := ih
    by_cases a : t+1<A164316 (k+2)
    · exact ⟨k,t+1,rfl,a⟩
    · exact ⟨k+1,0,by rw [starts_len];omega,by have := room (k+1);omega⟩

lemma row_first (k : ℕ) : derived (rowStart k)=1 := by
  have h := shape' k 0 (by have := room k;omega)
  simpa [tent,show 0<C k by have := C_pos k;omega] using h

lemma row_before (k : ℕ) : derived (rowStart k-1)=0 := by
  cases k with
  | zero => decide
  | succ k =>
    have r:=room k
    have e : rowStart (k+1)-1=rowStart k+(A164316 (k+2)-1) := by rw [starts_len];omega
    rw [e,shape' k _ (by omega)]
    unfold tent;split <;> omega

lemma row_previous (k t : ℕ) (ht : t<A164316 (k+2)) :
    derived (rowStart k+t-1) = ((if t=0 then 0 else tent (C k) (t-1):ℕ):ℤ) := by
  by_cases z : t=0
  · subst t;simpa using row_before k
  · rw [if_neg z,show rowStart k+t-1=rowStart k+(t-1) by omega,shape' k _ (by omega)]

lemma row_next (k t : ℕ) (ht : t<A164316 (k+2)) :
    derived (rowStart k+t+1) = ((if t+1<A164316 (k+2) then tent (C k) (t+1) else 1:ℕ):ℤ) := by
  by_cases small : t+1<A164316 (k+2)
  · rw [if_pos small,Nat.add_assoc,shape' k _ small]
  · rw [if_neg small,show rowStart k+t+1=rowStart (k+1) by rw [starts_len];omega,row_first];rfl

lemma at_peak (k t : ℕ) (ht : t<A164316 (k+2)) :
    strictPeak (rowStart k+t) ↔ t+1=C k := by
  have g:=grows k;have r:=room k;have pos:=C_pos k
  unfold strictPeak;rw [row_previous k t ht,row_next k t ht,shape' k t ht]
  unfold tent;split_ifs <;> omega

lemma abscissa (k : ℕ) : A179070 (k+7)=rowStart k+(C k-1) := by
  have h:=start_eq (k+3);have v:=C_rec k;have p:=C_pos k
  simp only [Nat.add_assoc,Nat.reduceAdd] at h
  unfold rowStart;dsimp only [C] at *;omega

lemma exact_peaks (n : ℕ) :
    strictPeak n ↔ ∃ k : ℕ, n=A179070 (k+7) ∧ derived n=(C k:ℤ) := by
  constructor
  · intro H
    have hn : 8 ≤ n := by
      by_contra! h
      have h4:=H.1;have hlt:=H.2.1
      rw [initial (by omega) h,initial (n:=n-1) (by omega) (by omega)] at hlt
      omega
    obtain ⟨k,t,rfl,ht⟩ := row_cover hn
    have peak:=(at_peak k t ht).mp H
    refine ⟨k,by rw [abscissa];omega,?_⟩
    rw [shape' k t ht];unfold tent;split <;> omega
  · rintro ⟨k,rfl,_⟩
    have p:=C_pos k; have r:=room k
    rw [abscissa,at_peak k _ (by omega)];omega

lemma step (n : ℕ) (hn : 3 ≤ n) :
    -1 ≤ derived (n+1)-derived n ∧ derived (n+1)-derived n ≤ 1 := by
  by_cases h : n<8
  · interval_cases n <;> decide
  obtain ⟨k,t,rfl,ht⟩ := row_cover (n:=n) (by omega)
  have pos:=C_pos k; have r:=room k
  rw [row_next k t ht,shape' k t ht]
  unfold tent;split_ifs <;> omega

theorem result : OMA.S_oeis_a356996.Statement :=
  ⟨fun _ => initial,fun k=>⟨starts_len k,shape k⟩,exact_peaks,step⟩

end BalaDerived

theorem OMA.solution : type_of% @OMA.S_oeis_a356996.main := BalaDerived.result
