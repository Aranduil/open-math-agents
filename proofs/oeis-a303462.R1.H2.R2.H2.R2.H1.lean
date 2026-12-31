import OMAReductions.R_oeis_a303462_R1_H2_R2_H2_R2
import Mathlib

-- Step oeis-a303462.R1.H2.R2.H2.R2.H1
-- Credit: @Falcury
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403604 (row-counting idea)

/-!
Before m occurs, every (r+1)-digit word with nonzero last digit can be
shortened to a word of length r at an earlier start of the SAME parity.
We overwrite the free positions up to the end of m so that if the new word
had occurred at the other parity, then m would already have occurred.
Saving only the overwritten digits and the last digit gives the stronger
estimate below for both parities, including when par+r is odd.
-/

-- The following Erasure and Suffix303 lemmas are from the checked proof
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c1f8a4ffd3beed0df534349b719b74a73f878096/proofs/oeis-a303462.R1.H2.R3.H1.lean (via LTS Wiki)
-- Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex
-- Source: https://oeis.org/A303462
-- Parent board https://lefttosolve.com/api/desk/board?problem=oeis-a303462&since=2662933
-- The eligibility, word and divergence lemmas in Erasure are due to @Ho2ru.
-- uses note #2662934
-- uses note #2662943
-- uses note #2662947
-- uses note #2662958
-- uses note #2662963
-- uses note #2663208
open OMA.S_oeis_a303462
namespace Erasure

def word (m : ℕ) := (Nat.digits 10 m).reverse
def tape (l : List ℕ) := (l.map word).flatten
def next (s : List ℕ) :=
  if 0 < s.length ∧ s.length % 2 = 0 then s.getD (s.length / 2) 0 else 1
def Basic (l : List ℕ) := l.Nodup ∧ (∀ m ∈ l, 0 < m) ∧ SelfSimilar (tape l)
def Good (l : List ℕ) := Basic l ∧ next (tape l) ≠ 0

@[simp] lemma tape_add (l r) : tape (l ++ r) = tape l ++ tape r := by
  simp [tape]

@[simp] lemma tape_single (m) : tape [m] = word m := by simp [tape]
lemma tape_mem {l : List ℕ} {x} (h : x ∈ tape l) : x < 10 := by
  obtain ⟨u,hu,hx⟩ := List.mem_flatten.mp h
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hu
  exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx)

lemma size {l : List ℕ} {m} (h : m ∈ l) : (word m).length ≤ (tape l).length := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem h
  simp [tape]; omega

lemma lead {n : ℕ} (h : 0 < n) : (word n).getD 0 0 ≠ 0 := by
  have he : (Nat.digits 10 n) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr h.ne'
  have hne : word n ≠ [] := by simpa [word] using he
  rw [List.getD_eq_getElem _ _ (List.length_pos_iff.mpr hne)]
  simpa [word, List.getElem_reverse, List.getLast_eq_getElem] using Nat.getLast_digit_ne_zero 10 h.ne'

lemma headsize {n : ℕ} (h : 0 < n) : 0 < (word n).length := by
  exact List.length_pos_iff.mpr (by simpa [word] using (Nat.digits_ne_nil_iff_ne_zero (b:=10)).mpr h.ne')

lemma encode {d : ℕ} {r : List ℕ} (h : d ≠ 0) (hd : ∀ c ∈ d :: r, c < 10) :
    ∃ n, 0 < n ∧ word n = d :: r := by
  let n := Nat.ofDigits 10 (d :: r).reverse
  have he : word n = d :: r := by
    unfold word n
    rw [Nat.digits_ofDigits 10 (by decide) _ (fun x hx => hd x (List.mem_reverse.mp hx))
      (by intro hv; rw [List.getLast_reverse]; exact h),List.reverse_reverse]
  exact ⟨n, Nat.pos_of_ne_zero (fun z => by rw [z] at he; simp [word] at he), he⟩

lemma next_lt {s : List ℕ} (h : ∀ d ∈ s, d < 10) : next s < 10 := by
  unfold next
  split
  · have hi : s.length / 2 < s.length := by omega
    rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · decide

lemma fill_one {s : List ℕ} (h : SelfSimilar s) : SelfSimilar (s ++ [next s]) := by
  intro i hi
  simp only [List.length_append,List.length_singleton] at hi
  by_cases hl : 2*i < s.length
  · rw [List.getD_append _ _ _ _ hl,List.getD_append _ _ _ _ (show i < s.length by omega)]
    exact h i hl
  by_cases hz : i = 0
  · simp [hz]
  have e : 2*i = s.length := by omega
  rw [e,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self,List.getD_cons_zero,
    List.getD_append _ _ _ _ (show i < s.length by omega)]
  unfold next
  rw [if_pos (by omega), show s.length / 2 = i by omega]
lemma fill_more (k : ℕ) {s : List ℕ} (h : SelfSimilar s) (d : ∀ x ∈ s, x < 10) :
    ∃ r : List ℕ, r.length = k ∧ (∀ x ∈ r, x < 10) ∧ SelfSimilar (s ++ r) := by
  induction k generalizing s with
  | zero => exact ⟨[],rfl,by simp,by simpa using h⟩
  | succ k ih =>
    have hd := next_lt d
    obtain ⟨r,hl,hr,hs⟩ := ih (fill_one h) (by simpa [or_imp,forall_and] using And.intro d hd)
    exact ⟨next s :: r,by simp [hl],by simpa using And.intro hd hr,by simpa using hs⟩

theorem grow {l : List ℕ} (h : Good l) : ∃ m, Good (l ++ [m]) := by
  let s := tape l
  have d : ∀ x ∈ s, x < 10 := fun _ hx => tape_mem hx
  have hd := next_lt d
  obtain ⟨r,hl,hr,hs⟩ := fill_more s.length (fill_one h.1.2.2)
    (by change ∀ x ∈ s ++ [next s], x < 10; simpa [or_imp,forall_and] using And.intro d hd)
  obtain ⟨m,hm,hw⟩ := encode (r:=r) h.2 (by simpa using And.intro hd hr)
  have H : tape (l ++ [m]) = (s ++ [next s]) ++ r := by simp [hw,s]
  refine ⟨m,⟨?_,?_,by rw [H]; exact hs⟩,?_⟩
  · refine List.nodup_append.mpr ⟨h.1.1, by simp, ?_⟩
    intro a ha b hb he
    have e : b = m := by simpa using hb
    have hm' : m ∈ l := by rwa [← e,← he]
    have le := size hm'
    rw [hw,List.length_cons,hl] at le
    exact Nat.not_succ_le_self _ le
  · simpa [or_imp,forall_and] using And.intro h.1.2.1 hm
  · rw [H]
    have hj : ((s ++ [next s]) ++ r).length = 2*s.length + 1 := by simp [hl]; omega
    rw [next,if_neg (by rw [hj]; omega)]
    decide
end Erasure

-- Limit.lean part A

open OMA.S_oeis_a303462
namespace Erasure

def seg (f : ℕ → ℕ) (n : ℕ) := (List.range n).map f
lemma seglen (f n) : (seg f n).length = n := by simp [seg]
lemma atSeg (f) {n i} (hi : i < n) : (seg f n).getD i 0 = f i := by
  rw [List.getD_eq_getElem _ _ (show i < (seg f n).length by rw [seglen]; exact hi)]
  simp [seg]
lemma str_eq (f n) : digitStr f n = tape (seg f n) := by
  simp [digitStr,tape,seg,word,Function.comp_def]
lemma fixed_seg {l : List ℕ} {f : ℕ → ℕ} (h : ∀ i < l.length, f i = l.getD i 0) :
    seg f l.length = l := by
  apply List.ext_getElem (seglen f l.length)
  intro i h1 h2
  rw [←List.getD_eq_getElem _ 0 h1,←List.getD_eq_getElem _ 0 h2,atSeg _ h2,h i h2]

lemma basic_prefix {u v} (p : u <+: v) (h : Basic v) : Basic u := by
  refine ⟨p.nodup h.1, fun x hx => h.2.1 x (p.subset hx), ?_⟩
  obtain ⟨w,rfl⟩ := p
  intro i hi
  have e := h.2.2 i (by rw [tape_add,List.length_append]; omega)
  rw [tape_add,List.getD_append _ _ _ _ hi,
    List.getD_append _ _ _ _ (show i < (tape u).length by omega)] at e
  exact e

lemma basic_seg {f : ℕ → ℕ} (h : Valid f) (k) : Basic (seg f k) := by
  refine ⟨List.nodup_range.map h.1, ?_,by rw [←str_eq]; exact h.2.2 k⟩
  intro m hm
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  exact h.2.1 i

lemma needs {l : List ℕ} (h : Extendable l) : Good l := by
  obtain ⟨f,hf,hl⟩ := h
  have a := basic_seg hf l.length
  rw [fixed_seg hl] at a
  refine ⟨a,?_⟩
  let n := f l.length
  have hn := hf.2.1 l.length
  have w : SelfSimilar (tape l ++ word n) := by
    have z := (basic_seg hf (l.length+1)).2.2
    rw [show seg f (l.length+1) = seg f l.length ++ [n] by simp [seg,List.range_succ,n],
      fixed_seg hl,tape_add,tape_single] at z
    exact z
  unfold next
  split
  · rename_i h
    have e : 2*((tape l).length / 2) = (tape l).length := by omega
    have he := w ((tape l).length / 2) (by
      rw [List.length_append,e]
      exact Nat.lt_add_of_pos_right (headsize hn))
    rw [e,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self,
      List.getD_append _ _ _ _ (show (tape l).length/2 < (tape l).length by omega)] at he
    exact he ▸ lead hn
  · decide
noncomputable def growAt (l : {l // Good l}) : {l // Good l} :=
  ⟨l.val ++ [(grow l.property).choose],(grow l.property).choose_spec⟩

theorem ext_iff (l) : Extendable l ↔ Good l := by
  refine ⟨needs,fun h => ?_⟩
  let L (n : ℕ) := (growAt^[n] ⟨l,h⟩).val
  have st (n) : L (n+1) = L n ++ [(grow (growAt^[n] ⟨l,h⟩).property).choose] := by
    simp only [L,Function.iterate_succ_apply',growAt]
  have lg (n) : (L n).length = l.length+n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [st,List.length_append,List.length_singleton,ih,Nat.add_assoc]
  have pre {n m} (e : n ≤ m) : L n <+: L m := by
    induction m,e using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ m _ ih => rw [st];exact ih.trans (List.prefix_append _ _)
  let f i := (L (i+1)).getD i 0
  have matchL (i n) (hi : i < (L n).length) : f i = (L n).getD i 0 := by
    have mono {x y} (hu : i < (L x).length) (xy : x ≤ y) :
        (L x).getD i 0 = (L y).getD i 0 := by
      obtain ⟨w,hw⟩ := pre xy
      rw [←hw,List.getD_append _ _ _ _ hu]
    unfold f
    rcases le_total (i+1) n with e|e
    · exact mono (by rw [lg]; omega) e
    · exact (mono hi e).symm
  have all (n) : Basic (seg f n) := by
    have g : Good (L n) := (growAt^[n] ⟨l,h⟩).property
    apply basic_prefix _ g.1
    conv_rhs => rw [←fixed_seg (f:=f) (l:=L n) (fun i hi => matchL i n hi)]
    have r : ∀ m, n ≤ m → List.range n <+: List.range m := by
      intro m e
      induction m,e using Nat.le_induction with
      | base => exact List.prefix_rfl
      | succ m _ ih => rw [List.range_succ]; exact ih.trans (List.prefix_append _ _)
    exact (r _ (by rw [lg]; omega)).map f
  refine ⟨f,⟨?_,?_,?_⟩, fun i hi => matchL i 0 hi⟩
  · intro i j e
    let n := i+j+1
    have hi : i < n := by unfold n;omega
    have hj : j < n := by unfold n;omega
    rw [←atSeg f hi,←atSeg f hj,List.getD_eq_getElem _ _ (by rw [seglen]; exact hi),
      List.getD_eq_getElem _ _ (by rw [seglen];exact hj)] at e
    exact (all n).1.getElem_inj_iff.mp e
  · intro i
    exact (all (i+1)).2.1 _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)
  · intro n
    rw [str_eq]
    exact (all n).2.2
end Erasure

-- Choice.lean part A

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1
namespace Erasure

def Fits (s : List ℕ) (m : ℕ) : Prop :=
  SelfSimilar (s ++ word m) ∧ next (s ++ word m) ≠ 0

def Fresh (l : List ℕ) (m : ℕ) : Prop := 0 < m ∧ m ∉ l ∧ Fits (tape l) m

lemma allowed {l : List ℕ} (h : Good l) (m : ℕ) :
    Extendable (l ++ [m]) ↔ Fresh l m := by
  rw [ext_iff]
  simp only [Good,Basic,List.nodup_append_comm (l₁:=l) (l₂:=[m]),List.singleton_append,
    List.nodup_cons,List.mem_append,List.mem_singleton,tape_add,tape_single,
    h.1.1,Fresh,Fits,and_true]
  constructor
  · rintro ⟨⟨hn,hp,hs⟩,hg⟩
    exact ⟨hp m (.inr rfl),hn,hs,hg⟩
  · rintro ⟨hp,hn,hs,hg⟩
    exact ⟨⟨hn,by rintro x (hx|rfl);exact h.1.2.1 _ hx; exact hp,hs⟩,hg⟩

lemma good (k : ℕ) : Good (terms k) := by
  induction k with
  | zero =>
    change Good []
    simp [Good,Basic,tape,SelfSimilar,Erasure.next]
  | succ k ih =>
    obtain ⟨x,hx⟩ := grow ih
    rw [terms]
    exact (ext_iff _).mp (Nat.sInf_mem (s := {m | Extendable (terms k ++ [m])})
      ⟨x,(ext_iff _).mpr hx⟩)

lemma unroll (k : ℕ) :
    a (k+1) = sInf {m | Extendable (terms k ++ [m])} := by
  unfold a
  rw [terms,Nat.add_sub_cancel,List.getD_append_right _ _ _ _ (by rw [terms_length])]
  simp [terms_length]

theorem step (k : ℕ) : IsLeast {m | Fresh (terms k) m} (a (k+1)) := by
  rw [unroll]
  have e : {m | Fresh (terms k) m} = {m | Extendable (terms k ++ [m])} :=
    Set.ext fun _ => (allowed (good k) _).symm
  rw [e]
  have hx := grow (good k)
  obtain ⟨m,hm⟩ := hx
  exact ⟨Nat.sInf_mem ⟨m,(ext_iff _).mpr hm⟩,fun _ h => Nat.sInf_le h⟩
lemma earlier {m k : ℕ} (hp : 0 < m) (hf : Fits (tape (terms k)) m) (h : m < a (k+1)) :
    m ∈ terms k := by
  by_contra hn
  exact (not_le.mpr h) ((step k).2 (show Fresh _ _ from ⟨hp,hn,hf⟩))
noncomputable def stream (k : ℕ) := tape (terms k)
lemma word_bound (m j : ℕ) : (word m).getD j 0 < 10 := by
  by_cases h : j < (word m).length
  · rw [List.getD_eq_getElem _ _ h]
    exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp (List.getElem_mem h))
  rw [List.getD_eq_default _ _ (by omega)]
  decide
end Erasure
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

def cut (k : ℕ) := (stream k).length
def W (k : ℕ) := word (a (k+1))

theorem shorter {x y : ℕ} (h : (word x).length < (word y).length) : x < y := by
  simp only [word, List.length_reverse] at h
  by_contra! hn
  exact h.not_ge ((Nat.digits_length_le_iff (by decide : 1 < 10) y).mpr
    (lt_of_le_of_lt hn (Nat.lt_base_pow_length_digits (by decide))))

theorem cap (k : ℕ) : (W k).length ≤ cut k + 1 := by
  let s := stream k
  have h := good k
  have d : ∀ c ∈ s, c < 10 := fun _ hc => tape_mem hc
  have hd := next_lt d
  obtain ⟨r,hl,hr,hs⟩ := fill_more s.length (fill_one h.1.2.2)
    (by change ∀ c ∈ s ++ [Erasure.next s], c < 10
        simpa [or_imp,forall_and] using And.intro d hd)
  obtain ⟨m,hm,hw⟩ := encode (r:=r) (show Erasure.next s ≠ 0 from h.2) (by simpa using And.intro hd hr)
  have lm : (word m).length = cut k + 1 := by rw [hw,List.length_cons,hl]; rfl
  have hf : Fits s m := by
    rw [Fits, hw, show s ++ (Erasure.next s :: r) = (s ++ [Erasure.next s]) ++ r by simp]
    refine ⟨hs,?_⟩
    rw [Erasure.next, if_neg (by simp only [List.length_append,List.length_singleton,hl]; omega)]
    decide
  have hn : m ∉ terms k := by
    intro he
    have le : (word m).length ≤ cut k := size he
    omega
  have le : a (k+1) ≤ m := (step k).2 (show Fresh _ _ from ⟨hm,hn,hf⟩)
  rw [←lm]
  exact le_of_not_gt (fun ht => le.not_gt (shorter ht))

end
end Suffix303

-- New counting argument.
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure Suffix303
namespace RowCount
noncomputable section

/-- At every offset where the doubled position is forced, a shorter word
must agree with the actual term. A forced digit immediately after it must
be nonzero, so that another term can start there. -/
theorem shorter_hit {k x : ℕ} (hx : 0 < x)
    (lt : (word x).length < (W k).length)
    (agree : ∀ j < (word x).length, (cut k + j) % 2 = 0 →
      (word x).getD j 0 = (W k).getD j 0)
    (guard : (cut k + (word x).length) % 2 = 0 →
      (W k).getD (word x).length 0 ≠ 0) :
    ∃ i < k, a (i+1) = x := by
  have hc : (word x).length ≤ cut k := by have := cap k; omega
  have hs : SelfSimilar (stream k ++ W k) := (step k).1.2.2.1
  unfold cut at *
  have fit : Fits (stream k) x := by
    constructor
    · intro i hi
      rw [List.length_append] at hi
      have hh := hs i (by rw [List.length_append]; omega)
      rw [List.getD_append _ _ _ i (by omega)] at hh ⊢
      refine Eq.trans ?_ hh
      by_cases h : 2*i < (stream k).length
      · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ h]
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      exact agree _ (by omega) (by omega)
    · unfold Erasure.next
      rw [List.length_append]
      split
      · rename_i h
        rcases hc.eq_or_lt with he|hl
        · rw [show ((stream k).length + (word x).length)/2 = (stream k).length by omega,
            List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
          exact lead hx
        have hh := hs (((stream k).length + (word x).length)/2)
          (by rw [List.length_append]; omega)
        rw [show 2 * (((stream k).length + (word x).length)/2) =
            (stream k).length + (word x).length by omega,
          List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
          List.getD_append _ _ _ _ (by omega)] at hh
        rw [List.getD_append _ _ _ _ (by omega), ← hh]
        exact guard h.2
      · decide
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (earlier (k:=k) hx fit (shorter lt))
  have hk := terms_length k
  refine ⟨i,by omega,?_⟩
  rw [← terms_getD_eq_a (N:=k) (by omega) (by omega), Nat.add_sub_cancel,
    List.getD_eq_getElem _ _ hi,e]

theorem last_digit {k r : ℕ} (hw : (W k).length = r + 1) :
    (W k).getD r 0 = a (k+1) % 10 := by
  unfold W word at *
  rw [List.length_reverse] at hw
  rw [List.getD_reverse _ (by omega),show (Nat.digits 10 (a (k+1))).length - 1 - r = 0 by omega,
    Nat.digits_def' (by decide : 1 < 10) (step k).1.1,List.getD_cons_zero]

theorem readStream (k : ℕ) :
    digitStr (fun i => a (i+1)) k = stream k := by
  have eq : (List.range k).map (fun i => a (i+1)) = terms k := by
    apply List.ext_getElem (by simp [terms_length])
    intro i hi hj
    have hik : i < k := by simpa [terms_length] using hj
    rw [List.getElem_map, List.getElem_range,
      ← terms_getD_eq_a (N:=k) (by omega) (by omega), Nat.add_sub_cancel,
      List.getD_eq_getElem _ _ hj]
  unfold stream tape
  rw [← eq, List.map_map]
  rfl

/-- Preserve the forced positions and overwrite the free ones through
the first position after m. At a start of opposite parity, this makes m
eligible, including the guard just beyond m. -/
def patch (m par k j : ℕ) : ℕ :=
  if (par+j)%2 = 1 ∧ j ≤ (word m).length then
    if j < (word m).length then (word m).getD j 0 else 1
  else (W k).getD j 0

def Short (r par i : ℕ) := (W i).length = r ∧ cut i % 2 = par
def Long (r par k : ℕ) := Short (r+1) par k ∧ a (k+1)%10 ≠ 0

theorem charge {m N r par k : ℕ} (hm : 0 < m)
    (miss : ¬ ∃ i < N, a (i+1) = m)
    (hr : (word m).length < r) (hk : k < N) (hl : Long r par k) :
    ∃ i < k, Short r par i ∧ ∀ j < r, (W i).getD j 0 = patch m par k j := by
  obtain ⟨⟨hw,hp⟩,hne⟩ := hl
  let f := patch m par k
  have bound : ∀ j, f j < 10 := by
    intro j
    unfold f patch
    split_ifs
    · exact word_bound _ _
    · decide
    · exact word_bound _ _
  have nz : f 0 ≠ 0 := by
    unfold f patch
    split
    · rw [if_pos (headsize hm)]
      exact lead hm
    · exact lead (step k).1.1
  let L := List.ofFn (fun j : Fin r => f j.val)
  have sizeL : L.length = r := List.length_ofFn
  have atL : ∀ j < r, L.getD j 0 = f j := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_ofFn _
  obtain ⟨x,hx,he⟩ : ∃ x, 0 < x ∧ word x = L := by
    have nd : L.getD 0 0 ≠ 0 := (atL 0 (by omega)).symm ▸ nz
    have bd : ∀ c ∈ L, c < 10 := by
      intro c hc
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
      rw [← List.getD_eq_getElem L 0 hj, atL j (by omega)]
      exact bound j
    cases hL : L with
    | nil => rw [hL] at sizeL; simp at sizeL; omega
    | cons h t =>
      rw [hL] at nd bd
      exact encode (by simpa using nd) bd
  have lx : (word x).length = r := he ▸ sizeL
  have ax : ∀ j < r, (word x).getD j 0 = f j := by rwa [he]
  obtain ⟨i,hi,hei⟩ := shorter_hit (k:=k) hx (by omega)
    (by
      intro j hj hjp
      rw [ax j (by omega)]
      unfold f patch
      rw [if_neg (by omega)])
    (by
      intro _
      rw [lx, last_digit hw]
      exact hne)
  have ew : W i = word x := congrArg word hei
  have wi : (W i).length = r := by rw [ew,lx]
  have ai : ∀ j < r, (W i).getD j 0 = f j := by rwa [ew]
  refine ⟨i, hi, ⟨wi, ?_⟩, ai⟩
  by_contra op
  have flip : ∀ j, (cut i + j) % 2 = 0 → (par+j)%2 = 1 := by
    intro j hj
    omega
  obtain ⟨u,hu,heu⟩ := shorter_hit (k:=i) hm (by omega)
    (by
      intro j hj hjp
      rw [ai j (by omega)]
      unfold f patch
      rw [if_pos ⟨flip j hjp,hj.le⟩, if_pos hj])
    (by
      intro hjp
      rw [ai _ hr]
      unfold f patch
      rw [if_pos ⟨flip _ hjp,le_rfl⟩, if_neg (lt_irrefl _)]
      decide)
  exact miss ⟨u,by omega,heu⟩

/-- Only the offsets of parity opposite to par up to and including the
guard are discarded. Keep them in order, and keep the last digit separately. -/
def slots (m par : ℕ) := ((word m).length + 1 + par) / 2

def saved (m par k : ℕ) : Fin (slots m par) → Fin 10 :=
  fun i => ⟨(W k).getD (2*i.val + (1-par)) 0, word_bound _ _⟩

theorem same_word {m par r k l : ℕ} (hp : par < 2)
    (hk : (W k).length = r + 1) (hl : (W l).length = r + 1)
    (ht : a (k+1)%10 = a (l+1)%10)
    (hs : saved m par k = saved m par l)
    (he : ∀ j < r, patch m par k j = patch m par l j) : W k = W l := by
  apply List.ext_getElem (hk.trans hl.symm)
  intro j hj hj'
  rw [← List.getD_eq_getElem _ 0 hj, ← List.getD_eq_getElem _ 0 hj']
  by_cases e : j = r
  · rw [e, last_digit hk, last_digit hl, ht]
  by_cases lost : (par+j)%2 = 1 ∧ j ≤ (word m).length
  · let i : Fin (slots m par) := ⟨j/2, by unfold slots; omega⟩
    have eq := congrArg Fin.val (congrFun hs i)
    have hjj : 2*i.val + (1-par) = j := by dsimp [i]; omega
    simpa only [saved, hjj] using eq
  · simpa only [patch, if_neg lost] using he j (by omega)

theorem position {k l : ℕ} (he : W k = W l) : k = l := by
  have eq : a (k+1) = a (l+1) := by
    simpa only [W, word, List.reverse_reverse, Nat.digits_inj_iff] using
      congrArg List.reverse he
  have diff : ∀ i j : ℕ, i < j → a (i+1) ≠ a (j+1) := by
    intro i j hij hij'
    apply (step j).1.2.1
    have t : i < (terms j).length := by simpa [terms_length]
    rw [← hij', ← terms_getD_eq_a (N:=j) (by omega) (by omega),
      Nat.add_sub_cancel, List.getD_eq_getElem _ _ t]
    exact List.getElem_mem _
  exact le_antisymm (le_of_not_gt fun h => diff _ _ h eq.symm)
    (le_of_not_gt fun h => diff _ _ h eq)

/-- Compare the two sets of start indices by a reversible encoding.
The multiplicity is independent of the width r and the cutoff N. -/
theorem count {m N r par : ℕ} (hm : 0 < m) (hp : par < 2)
    (miss : ¬ ∃ i < N, a (i+1) = m)
    (hr : (word m).length < r)
    (A B : Finset ℕ)
    (ha : ∀ k, k ∈ A ↔ k < N ∧ Long r par k)
    (hb : ∀ i, i ∈ B ↔ i < N ∧ Short r par i) :
    A.card ≤ 9 * 10 ^ slots m par * B.card := by
  classical
  have h (k : A) := (ha k.val).mp k.property
  have hit : ∀ k : A, ∃ i : B, ∀ j < r, (W i.val).getD j 0 = patch m par k.val j := by
    intro k
    obtain ⟨i,hi,hu,he⟩ := charge hm miss hr (h k).1 (h k).2
    exact ⟨⟨i, (hb _).mpr ⟨hi.trans (h k).1,hu⟩⟩,he⟩
  choose prev hpv using hit
  let last : A → Fin 9 := fun k =>
    ⟨a (k.val+1)%10 - 1, by omega⟩
  let code : A → (Fin 9 × (Fin (slots m par) → Fin 10)) × B :=
    fun k => ((last k, saved m par k.val), prev k)
  have inj : Function.Injective code := by
    intro k l e
    have el : last k = last l := congrArg (fun z => z.1.1) e
    have es : saved m par k.val = saved m par l.val := congrArg (fun z => z.1.2) e
    have ep : prev k = prev l := congrArg Prod.snd e
    apply Subtype.ext
    apply position
    refine same_word hp (h k).2.1.1 (h l).2.1.1 ?_ es ?_
    · have eq := congrArg Fin.val el
      dsimp [last] at eq
      have nk := (h k).2.2
      have nl := (h l).2.2
      omega
    · intro j hj
      rw [← hpv k j hj, ← hpv l j hj, ep]
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    using Fintype.card_le_of_injective code inj

/-- The guarded estimate also works without restricting par+r.
The exponent counts only positions overwritten by the patch. -/
theorem estimate :
  ∀ m N r par : ℕ, 0 < m → par < 2 → (Nat.digits 10 m).length + 1 ≤ r →
    (∃ i < N, a (i + 1) = m) ∨
    ((Finset.range N).filter fun k =>
        (Nat.digits 10 (a (k + 1))).length = r + 1 ∧
        (digitStr (fun i => a (i + 1)) k).length % 2 = par ∧
        a (k + 1) % 10 ≠ 0).card ≤
      9 * 10 ^ (((Nat.digits 10 m).length + 1 + par) / 2) *
        ((Finset.range N).filter fun i =>
          (Nat.digits 10 (a (i + 1))).length = r ∧
          (digitStr (fun j => a (j + 1)) i).length % 2 = par).card := by
  intro m N r par hm hp hr
  by_cases hit : ∃ i < N, a (i + 1) = m
  · exact Or.inl hit
  right
  have hh : (word m).length < r := by simpa [word] using hr
  have hslots : slots m par = ((Nat.digits 10 m).length + 1 + par) / 2 := by
    simp [slots, word]
  rw [← hslots]
  apply count hm hp hit hh
  · intro k
    simp only [Finset.mem_filter, Finset.mem_range, Long, Short, W, word,
      List.length_reverse, readStream, cut, and_assoc]
  · intro i
    simp only [Finset.mem_filter, Finset.mem_range, Short, W, word,
      List.length_reverse, readStream, cut]

end
end RowCount

theorem OMA.solution : OMA.R_oeis_a303462_R1_H2_R2_H2_R2.H1 := by
  intro m N r par hm hp hr _
  rcases RowCount.estimate m N r par hm hp hr with hit | bound
  · exact Or.inl hit
  right
  refine bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
  exact Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)

