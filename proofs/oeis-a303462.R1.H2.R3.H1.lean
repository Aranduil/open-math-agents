import OMAReductions.R_oeis_a303462_R1_H2_R3
import Mathlib

-- Step oeis-a303462.R1.H2.R3.H1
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
-- The proof in Suffix303 derives grid recurrence and actual suffixes from these.
-- https://github.com/Magicalliuning/math-research-supplements/tree/a5f99d54d428457d951c49d9186b379773286c0e/increments/erase303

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

lemma longer_tape (k : ℕ) : k ≤ (tape (terms k)).length := by
  induction k with
  | zero => omega
  | succ k ih =>
    have H : terms (k+1) = terms k ++ [a (k+1)] := by rw [unroll k];rfl
    have hj := headsize (show 0 < a (k+1) from (step k).1.1)
    rw [H,tape_add,tape_single,List.length_append]
    omega

lemma divergent : Filter.Tendsto (fun k => a (k+1)) Filter.atTop Filter.atTop := by
  rw [←Nat.cofinite_eq_atTop]
  apply Function.Injective.tendsto_cofinite
  intro i j e
  change a (i+1) = a (j+1) at e
  have ha (k N : ℕ) (hk : k < N) : (terms N).getD k 0 = a (k+1) := by
    simpa using terms_getD_eq_a (n:=k+1) (N:=N) (by omega) (by omega)
  let N := i+j+1
  have hi : i < N := by unfold N;omega
  have hj : j < N := by unfold N;omega
  rw [←ha i N hi,←ha j N hj,List.getD_eq_getElem _ _ (by rw [terms_length];exact hi),
    List.getD_eq_getElem _ _ (by rw [terms_length];exact hj)] at e
  exact (good N).1.1.getElem_inj_iff.mp e

noncomputable def stream (k : ℕ) := tape (terms k)
def Supports (p : ℕ) (u : ℕ → ℕ) :=
  (∀ i, u i < 10) ∧ (p = 0 → u 0 ≠ 0)

lemma large_word (s : ℕ → ℕ) (h : Supports 0 s) (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧ (word m).length = n+1 ∧ ∀ j < n+1, (word m).getD j 0 = s j := by
  let t := (List.range (n+1)).map s
  have ht : t = s 0 :: (List.range n).map (fun i => s (i+1)) := by
    simp [t,List.range_succ_eq_map,Function.comp_def]
  have hd : ∀ x ∈ t, x < 10 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact h.1 i
  rw [ht] at hd
  obtain ⟨m,hm,e⟩ := encode (h.2 rfl) hd
  rw [←ht] at e
  exact ⟨m,hm, by rw [e];simp [t],fun j hj => by rw [e];exact atSeg s hj⟩

end Erasure

namespace Erasure
lemma hit {m k : ℕ} (hp : 0 < m) (hf : Fits (tape (terms k)) m) (h : m ≤ a (k+1)) :
    ∃ n, 1 ≤ n ∧ a n = m := by
  rcases h.eq_or_lt with e|e
  · exact ⟨k+1,by omega,e.symm⟩
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (earlier hp hf e)
  have hk := terms_length k
  refine ⟨i+1,by omega,?_⟩
  rw [←terms_getD_eq_a (N:=k) (by omega) (by omega),Nat.add_sub_cancel,
    List.getD_eq_getElem _ _ hi,he]
lemma word_bound (m j : ℕ) : (word m).getD j 0 < 10 := by
  by_cases h : j < (word m).length
  · rw [List.getD_eq_getElem _ _ h]
    exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp (List.getElem_mem h))
  rw [List.getD_eq_default _ _ (by omega)]
  decide
end Erasure

/-!
# Lifting a block to a suffix of an actual term of OEIS A303462

Liuning Peng (Magicalliuning), with OpenAI Codex.
Uses the local criterion and encoding lemmas of @Ho2ru on the Left to Solve board.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

def cut (k : ℕ) := (stream k).length
def D (i : ℕ) := (stream (i+1)).getD i 0
def W (k : ℕ) := word (a (k+1))

theorem append (k : ℕ) : stream (k+1) = stream k ++ W k := by
  have e : terms (k+1) = terms k ++ [a (k+1)] := by rw [unroll k]; rfl
  simp only [stream, e, tape_add, tape_single, W]

theorem add (k : ℕ) : cut (k+1) = cut k + (W k).length := by
  simp only [cut, append, List.length_append]

theorem mono : StrictMono cut := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [add]
  exact Nat.lt_add_of_pos_right (headsize (step k).1.1)

theorem stable {i k : ℕ} (hi : i < cut k) : (stream k).getD i 0 = D i := by
  have keep {u v : ℕ} (h : u ≤ v) (hb : i < cut u) :
      (stream v).getD i 0 = (stream u).getD i 0 := by
    induction v, h using Nat.le_induction with
    | base => rfl
    | succ v huv ih =>
      rw [append, List.getD_append _ _ _ _ (hb.trans_le (mono.monotone huv)), ih]
  rcases le_total k (i+1) with e|e
  · exact (keep e hi).symm
  · exact keep e (lt_of_lt_of_le (by omega) (longer_tape _))

theorem digit (k j : ℕ) (hj : j < (W k).length) :
    D (cut k+j) = (W k).getD j 0 := by
  rw [←stable (k:=k+1) (by rw [add]; omega), append,
    List.getD_append_right _ _ _ _ (by unfold cut; omega)]
  simp [cut]

theorem bounded (i : ℕ) : D i < 10 := by
  have e : i < (stream (i+1)).length := lt_of_lt_of_le (by omega) (longer_tape _)
  rw [D, List.getD_eq_getElem _ _ e]
  exact tape_mem (List.getElem_mem _)

theorem shorter {x y : ℕ} (h : (word x).length < (word y).length) : x < y := by
  simp only [word, List.length_reverse] at h
  by_contra! hn
  exact h.not_ge ((Nat.digits_length_le_iff (by decide : 1 < 10) y).mpr
    (lt_of_le_of_lt hn (Nat.lt_base_pow_length_digits (by decide))))

theorem wide (b : ℕ) : ∃ K, ∀ k ≥ K, b < (W k).length := by
  obtain ⟨K,h⟩ := Filter.eventually_atTop.1
    (divergent.eventually (Filter.eventually_ge_atTop (10^b)))
  refine ⟨K,fun k hk => ?_⟩
  have e : 10^b ≤ a (k+1) := h k hk
  simp only [W,word,List.length_reverse]
  exact lt_of_not_ge (fun le => e.not_gt
    ((Nat.digits_length_le_iff (by decide : 1 < 10) _).mp le))

/-- The one-step construction in the board's 'grow' proof has exactly L+1 digits. -/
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

/-- A prescribed block starting on an odd absolute digit, ending on an even one.
The suffix is in the real inventory before k, with a (possibly different) start parity. -/
theorem lift {k x n : ℕ} (left : cut k + 1 < 2*x)
    (right : 2*(x+n)+1 < cut (k+1)) (g : ℕ → ℕ) (hg : ∀ j, g j < 10) :
    ∃ i < k, ∃ o, o + (2*n+2) = (W i).length ∧
      2*x = cut k + o + 1 ∧
      ∀ j < 2*n+2, (W i).getD (o+j) 0 =
        if j%2 = 0 then g j else D (x+j/2) := by
  let o := 2*x - (cut k+1)
  let t := o+(2*n+2)
  have eo : 2*x = cut k + o + 1 := by unfold o; omega
  have et : cut k + t = 2*(x+n)+1 := by unfold t; omega
  rw [add] at right
  have lim := cap k
  have ht : t ≤ cut k := by omega
  let f (j : ℕ) := if (cut k+j)%2 = 0 then D ((cut k+j)/2)
    else if j < o then 1 else g (j-o)
  have hf : Supports 0 f := by
    constructor
    · intro j
      unfold f
      split
      · exact bounded _
      split
      · decide
      exact hg _
    · intro _
      unfold f
      split
      · rename_i he
        have h0 : Erasure.next (stream k) ≠ 0 := (good k).2
        rw [Erasure.next, if_pos (by change 0 < cut k ∧ cut k%2 = 0; omega),
          stable (by change cut k / 2 < cut k; omega)] at h0
        simpa [cut] using h0
      · rw [if_pos (by omega)]
        decide
  obtain ⟨m,hm,hl,hw⟩ := large_word f hf (t-1)
  rw [Nat.sub_add_cancel (by unfold t; omega : 1 ≤ t)] at hl hw
  have hfits : Fits (stream k) m := by
    constructor
    · intro i hi
      rw [List.length_append,hl] at hi
      change 2*i < cut k+t at hi
      rw [List.getD_append _ _ _ i (by change i < cut k; omega)]
      by_cases h : 2*i < cut k
      · rw [List.getD_append _ _ _ _ h]
        exact (good k).1.2.2 i h
      · rw [List.getD_append_right _ _ _ _ (by change cut k ≤ 2*i; omega),
          hw _ (by change 2*i-cut k < t; omega),stable (by omega)]
        change f (2*i-cut k) = D i
        unfold f
        rw [Nat.add_sub_of_le (by omega : cut k ≤ 2*i),if_pos (by omega),
          show 2*i/2 = i by omega]
    · rw [Erasure.next,if_neg (by rw [List.length_append,hl];change ¬(0 < cut k+t ∧ (cut k+t)%2=0); omega)]
      decide
  have lt : m < a (k+1) := shorter (by rw [hl]; change t < (W k).length; omega)
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (earlier hm hfits lt)
  have ik := hi
  rw [terms_length] at ik
  have aw : W i = word m := by
    have e := terms_getD_eq_a (n:=i+1) (N:=k) (by omega) (by omega)
    rw [Nat.add_sub_cancel,List.getD_eq_getElem _ _ hi,he] at e
    rw [W, ←e]
  refine ⟨i,ik,o,by rw [aw,hl],eo,?_⟩
  intro j hj
  rw [aw,hw _ (by unfold t; omega)]
  unfold f
  split
  · rw [if_neg (by omega),show (cut k+(o+j))/2 = x+j/2 by omega]
  · rw [if_neg (by omega), Nat.add_sub_cancel_left,if_pos (by omega)]
end
end Suffix303

/-!
# Arbitrary suffixes in the A303462 orbit

Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

/-- Repeated blocks in the digit stream, on a fixed grid. -/
def Grid (f : ℕ → ℕ) (t p : ℕ) : Prop :=
  ∀ r b : ℕ, ∃ x ≥ b, ∀ i ≤ r, ∀ j < t, D (x+p*i+j) = f j

theorem locate (u : ℕ) : ∃ k, cut k ≤ u ∧ u < cut (k+1) := by
  have e : ∃ k, u < cut k := ⟨u+1, lt_of_lt_of_le (by omega) (longer_tape _)⟩
  have h := Nat.find_spec e
  have z : cut 0 = 0 := rfl
  cases eq : Nat.find e with
  | zero => rw [eq,z] at h; omega
  | succ k =>
    rw [eq] at h
    exact ⟨k, le_of_not_gt (fun ht => by have := Nat.find_min' e (m:=k) ht; omega),h⟩

/-- Two well-separated copies guarantee enough room in one actual chunk. -/
theorem room (n b s : ℕ) (hs : b+n+2 ≤ s) :
    ∃ M, ∀ x ≥ M, ∃ k q, (q = x ∨ q = x+2*s) ∧
    cut k + b + 1 < 2*q ∧ 2*(q+n)+1 < cut (k+1) := by
  obtain ⟨K,hK⟩ := wide (4*s+2*n+b+4)
  refine ⟨cut K, ?_⟩
  intro x hx
  obtain ⟨k,hk,he⟩ := locate (2*(x+s))
  have hkK : K ≤ k := by
    by_contra! h
    have := mono.monotone (show k+1 ≤ K by omega)
    omega
  have len := hK k hkK
  have eq := add k
  by_cases h : cut k + b + 1 < 2*x
  · exact ⟨k,x,.inl rfl,h,by omega⟩
  · exact ⟨k,x+2*s,.inr rfl,by omega,by omega⟩

theorem insert {f : ℕ → ℕ} {t p : ℕ} (hp : 0 < p) (H : Grid f t p)
    (r b n : ℕ) (g : ℕ → ℕ) (hg : ∀ j, g j < 10) :
    ∃ i o, b < o ∧ o + (2*n+2) = (W i).length ∧
    ∀ a ≤ r, ∀ j < t, 2*(p*a+j)+2 ≤ 2*n+2 →
      (W i).getD (o+(2*(p*a+j)+1)) 0 = f j ∧
      (W i).getD (o+2*(p*a+j)) 0 = g (2*(p*a+j)) := by
  let v := b+n+2
  let s := p*v
  have hs : b+n+2 ≤ s := Nat.le_mul_of_pos_left _ hp
  obtain ⟨M, hM⟩ := room n b s hs
  obtain ⟨x,hx,h⟩ := H (2*v+r) M
  obtain ⟨k,q,hq,hl,hr⟩ := hM x hx
  obtain ⟨i,_,o,ho,eo,hw⟩ := lift (by omega : cut k+1 < 2*q) hr g hg
  refine ⟨i,o,by omega,ho,?_⟩
  intro a ha j hj hb
  have he : D (q+(p*a+j)) = f j := by
    rcases hq with e|e
    · rw [e, ←Nat.add_assoc]
      exact h a (by omega) j hj
    · rw [e,show x+2*s+(p*a+j) = x+p*(2*v+a)+j by unfold s; ring]
      exact h (2*v+a) (by omega) j hj
  rw [hw _ (by omega), hw _ (by omega), if_neg (by omega),if_pos (by omega),
    show (2*(p*a+j)+1)/2 = p*a+j by omega, he]
  exact ⟨rfl,rfl⟩

/-- For every pattern length one grid spacing works for *all* patterns.
The first digit of a copy is placed in a free slot. -/
theorem grids (t : ℕ) :
    ∃ p > t, ∀ f : ℕ → ℕ, (∀ j, f j < 10) → Grid f t p := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hz : t = 0
    · exact ⟨1,by omega,fun _ _ _ b => ⟨b,le_rfl,by intro i hi j hj; omega⟩⟩
    obtain ⟨p,hp,h⟩ := ih (t/2) (by omega)
    refine ⟨2*p,by omega,?_⟩
    intro f hf r b
    let F := fun j => f (2*j+1)
    let g := fun j => f (j % (2*p))
    let n := p*r+t
    -- Record the whole even-slot prescription too, including a last unpaired digit.
    let v := b+n+2
    let s := p*v
    have hs : b+n+2 ≤ s := Nat.le_mul_of_pos_left _ (by omega : 0 < p)
    obtain ⟨M,hM⟩ := room n b s hs
    obtain ⟨x,hx,H⟩ := h F (fun _ => hf _) (2*v+r) M
    obtain ⟨k,q,hq,hl,hr⟩ := hM x hx
    obtain ⟨i,_,o,ho,eo,hw⟩ := lift (by omega : cut k+1 < 2*q) hr g (fun _ => hf _)
    refine ⟨cut i+o, by omega, ?_⟩
    intro a ha j hj
    have hb : p*a ≤ p*r := Nat.mul_le_mul_left _ ha
    have lt : 2*p*a+j < 2*n+2 := by unfold n; rw [Nat.mul_assoc]; omega
    rw [show cut i+o+2*p*a+j = cut i+(o+(2*p*a+j)) by omega,
        digit i _ (by omega),hw _ lt]
    rw [Nat.mul_assoc]
    split
    · unfold g
      rw [show 2*(p*a)+j = j+2*p*a by ring,Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega : j < 2*p)]
    · have jj : j/2 < t/2 := by omega
      have he : D (q+(p*a+j/2)) = F (j/2) := by
        rcases hq with e|e
        · rw [e, ←Nat.add_assoc]
          exact H a (by omega) _ jj
        · rw [e,show x+2*s+(p*a+j/2) = x+p*(2*v+a)+j/2 by unfold s; ring]
          exact H (2*v+a) (by omega) _ jj
      rw [show (2*(p*a)+j)/2 = p*a+j/2 by omega,he]
      unfold F
      rw [show 2*(j/2)+1 = j by omega]

theorem even_suffix (t : ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j < 10) (b : ℕ) :
    ∃ i o, b < o ∧ o + (2*t+2) = (W i).length ∧
    ∀ j < 2*t+2, (W i).getD (o+j) 0 = f j := by
  obtain ⟨p,hp,H⟩ := grids (t+1)
  obtain ⟨i,o,ho,he,hw⟩ := insert (by omega : 0 < p)
    (H (fun j => f (2*j+1)) (fun _ => hf _)) 0 b t f hf
  refine ⟨i,o,ho,he,?_⟩
  intro j hj
  have e := hw 0 le_rfl (j/2) (by omega) (by simp only [Nat.mul_zero]; omega)
  simp only [Nat.mul_zero,Nat.zero_add] at e
  by_cases h : j%2 = 0
  · simpa only [show 2*(j/2) = j by omega] using e.2
  · simpa only [show 2*(j/2)+1 = j by omega] using e.1

/-- Every finite string, including one starting with zeros, is a suffix
of an arbitrarily late term. No normality or recurrence hypothesis. -/
theorem every_suffix (t : ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j < 10) (B : ℕ) :
    ∃ i ≥ B, ∃ o, o+t = (W i).length ∧ ∀ j < t, (W i).getD (o+j) 0 = f j := by
  obtain ⟨i,o,ho,he,hw⟩ := even_suffix t (fun j => f (j-(t+2))) (fun _ => hf _) (cut B)
  have hi : B ≤ i := by
    by_contra! h
    have := mono.monotone (show i+1 ≤ B by omega)
    rw [add] at this
    omega
  refine ⟨i,hi,o+(t+2),by omega,?_⟩
  intro j hj
  rw [Nat.add_assoc,hw _ (by omega),Nat.add_sub_cancel_left]
end
end Suffix303

/-!
# A projected start in every family closed under shifts and inverse decimation

Liuning Peng (Magicalliuning), with OpenAI Codex.
This generalizes the periodic-orbit argument of @Ho2ru (A303462 board 2663211).
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

/-- Lower bound on the *actual* inventory. Every binary free assignment to a
suffix yields a distinct term because suffixes of equal length can be read back. -/
theorem many {k x n : ℕ} (left : cut k + 1 < 2*x)
    (right : 2*(x+n)+1 < cut (k+1)) : 2^n ≤ k := by
  let write (f : Fin n → Fin 2) (j : ℕ) : ℕ := if h : j/2 < n then (f ⟨j/2,h⟩).val else 0
  have ex (f : Fin n → Fin 2) : ∃ i : Fin k, ∃ o, o + (2*n+2) = (W i.val).length ∧
      ∀ a : Fin n, (W i.val).getD (o+2*a.val) 0 = (f a).val := by
    have bd (j : ℕ) : write f j < 10 := by
      unfold write
      split
      · rename_i h
        exact lt_trans (f ⟨j/2,h⟩).isLt (by decide)
      · decide
    obtain ⟨i,hi,o,he,_,H⟩ := lift left right (write f) bd
    refine ⟨⟨i,hi⟩,o,he,?_⟩
    intro a
    change (W i).getD (o+2*a.val) 0 = _
    rw [H _ (by omega),if_pos (by omega)]
    simp [write,a.isLt]
  choose atIndex off h using ex
  have inj : Function.Injective atIndex := by
    intro f g eq
    have a := (h f).1
    rw [eq] at a
    have b := (h g).1
    have eo : off f = off g := by omega
    funext j
    apply Fin.ext
    rw [←(h f).2 j,←(h g).2 j,eq,eo]
  simpa using Fintype.card_le_of_injective atIndex inj

def Shadow (F : (ℕ → ℕ) → Prop) (x n : ℕ) : Prop :=
  ∃ f, F f ∧ ∀ j < n, D (x+j) = f j

def headAt (k : ℕ) := (cut k+1)/2

structure Rays (F : (ℕ → ℕ) → Prop) : Prop where
  nonempty : ∃ f, F f
  decimal : ∀ f, F f → ∀ j, f j < 10
  shift : ∀ f, F f → ∀ s : ℕ, F (fun j => f (s+j))
  inflate : ∀ f, F f → ∃ g, F g ∧ ∀ j, g (2*j+1) = f j

variable {F : (ℕ → ℕ) → Prop}

/-- A late factor avoiding the designated projected cuts expands. Only a fixed
margin is lost and the end of the new factor is at most twice the old end. -/
theorem expand (A : Rays F) {B h x d c : ℕ} (hc : c = cut B+h+5)
    (bad : ∀ k ≥ B, ¬ Shadow F (headAt k) h)
    (late : cut B ≤ x) (block : Shadow F x (2*c+d)) :
    2^d ≤ 2*x ∧ ∃ y ≥ cut B, y+(2*c+2*d) ≤ 2*(x+(2*c+d)) ∧
      Shadow F y (2*c+2*d) := by
  obtain ⟨f,hf,e⟩ := block
  obtain ⟨k,hk,hr⟩ := locate (2*x)
  have hB : B ≤ k+1 := by
    by_contra! hn
    have := mono.monotone hn.le
    omega
  have gap : x + (2*c+d) < headAt (k+1) + h := by
    by_contra! hn
    apply bad (k+1) hB
    let s := headAt (k+1)-x
    refine ⟨_,A.shift _ hf s,?_⟩
    intro j hj
    have hs : headAt (k+1) = x+s := by unfold s headAt;omega
    rw [hs,Nat.add_assoc]
    exact e _ (by omega)
  unfold headAt at gap
  let s := cut B+2
  let z := x+s
  let n := c+d
  have left : cut k+1 < 2*z := by unfold z s; omega
  have right : 2*(z+n)+1 < cut (k+1) := by unfold z s n; omega
  have count : 2^d ≤ 2*x :=
    (Nat.pow_le_pow_right (by decide) (by unfold n;omega : d ≤ n)).trans
      ((many left right).trans ((show k ≤ cut k from longer_tape k).trans hk))
  obtain ⟨g,hg,eg⟩ := A.inflate _ (A.shift _ hf s)
  obtain ⟨i,ik,o,len,eo,hw⟩ := lift left right g (A.decimal _ hg)
  have endi := mono.monotone (show i+1 ≤ k by omega)
  rw [add] at endi
  refine ⟨count,cut i+o,?_,?_,g,hg,?_⟩
  · unfold z s at eo;omega
  · unfold n at len; omega
  intro j hj
  have lj : j < 2*n+2 := by unfold n;omega
  rw [Nat.add_assoc,digit _ _ (by omega),hw _ lj]
  split
  · rfl
  · have gj : g j = f (s+j/2) := by
      have E := eg (j/2)
      rw [show 2*(j/2)+1=j by omega] at E
      exact E
    rw [gj,show z + j/2 = x+(s+j/2) by unfold z;omega]
    exact e _ (by unfold s; omega)

/-- Arbitrarily late projected starts realize arbitrarily long prefixes
from the family. Which ray, and which parity, may depend on the cut. -/
theorem projected (A : Rays F) (B h : ℕ) :
    ∃ k ≥ B, Shadow F (headAt k) h := by
  by_contra! bad
  let c := cut B+h+5
  obtain ⟨f,hf⟩ := A.nonempty
  obtain ⟨i,hi,o,ho,hw⟩ := every_suffix (2*c+1) f (A.decimal _ hf) B
  let C := cut i+o+(2*c+1)
  have build (m : ℕ) : ∃ d ≥ m+1, ∃ x ≥ cut B, x+(2*c+d) ≤ C*d ∧ Shadow F x (2*c+d) := by
    induction m with
    | zero =>
      have := mono.monotone hi
      refine ⟨1,le_rfl,cut i+o,by omega,by simp [C],f,hf,?_⟩
      intro j hj
      rw [Nat.add_assoc,digit _ _ (by omega),hw j hj]
    | succ m ih =>
      obtain ⟨d,hd,x,hx,hc,H⟩ := ih
      obtain ⟨y,hy,le,hh⟩ := (expand A rfl bad hx H).2
      exact ⟨2*d,by omega,y,hy,by rw [show C*(2*d) = 2*(C*d) by ring];omega,hh⟩
  obtain ⟨d,hd,x,hx,hc,H⟩ := build (8*C+4)
  have lo := (expand A rfl bad hx H).1
  have u : d/2+1 ≤ 2^(d/2) := Nat.lt_two_pow_self
  have sq : (d/2+1)^2 ≤ 2^d := by
    have t := Nat.pow_le_pow_left u 2
    rw [←pow_mul] at t
    exact t.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 : d ≤ 2*(d/2+1) := by omega
  have h2 : 4*C < d/2+1 := by omega
  nlinarith [Nat.mul_le_mul_left C h1, Nat.mul_lt_mul_of_pos_right h2 (show 0 < d/2+1 by omega)]
end
end Suffix303

/-!
# Placing any decimal block within a quadratic distance of a projected start

Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
namespace Suffix303
noncomputable section

def period (b : ℕ) := 2^(2*b+1) - 1

theorem per_val (b : ℕ) : period b + 1 = 2^b * 2^b * 2 := by
  unfold period
  rw [Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide)),pow_succ,two_mul,pow_add]

theorem cycle (b : ℕ) : 2^(2*b+1) ≡ 1 [MOD period b] := by
  conv_lhs => rw [←Nat.sub_add_cancel (Nat.one_le_pow (2*b+1) 2 (by decide) : 1 ≤ 2^(2*b+1))]
  exact (show period b+1 ≡ 1 [MOD period b] from by
    simpa only [mul_one] using (Nat.ModEq.modulus_mul_add (m:=period b) (a:=1) (b:=1)))

theorem disjoint {b u v d : ℕ} (bpos : 0 < b)
    (hu : u < 2^b) (hv : v < 2^b) (hd : 0 < d) (hle : d ≤ b)
    (eq : 2^d * (2^b+u) ≡ 2^b+v [MOD period b]) : False := by
  have p := per_val b
  have hb : 2 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) bpos
  have e1 : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have e2 : 2^d ≤ 2^b := Nat.pow_le_pow_right (by decide) hle
  have h1 : 2^b+v < 2^d * (2^b+u) := by
    have := Nat.mul_le_mul_right (2^b+u) e1
    omega
  have h2 : 2^d * (2^b+u) < period b := by
    have lo := Nat.mul_le_mul_right (2^b+u) e2
    have hi := Nat.mul_le_mul_left (2^b) hu
    nlinarith
  exact h1.ne (eq.eq_of_lt_of_lt h2 (h1.trans h2)).symm

theorem same_tag {b u v d : ℕ} (hb : 0 < b)
    (hu : u < 2^b) (hv : v < 2^b)
    (eq : 2^d * (2^b+u) ≡ 2^b+v [MOD period b]) : u = v := by
  let r := d % (2*b+1)
  have hr : r < 2*b+1 := Nat.mod_lt _ (by omega)
  have er : 2^d ≡ 2^r [MOD period b] := by
    calc
      2^d = 2^(r + (2*b+1)*(d/(2*b+1))) := by rw [show r + _ = d from Nat.mod_add_div _ _]
      _ ≡ 2^r [MOD period b] := by
        rw [pow_add,pow_mul]
        simpa only [one_pow,mul_one] using
          (((cycle b).pow (d/(2*b+1))).mul_left (2^r))
  have e := (er.symm.mul_right (2^b+u)).trans eq
  by_cases hz : r = 0
  · rw [hz,pow_zero,one_mul] at e
    have hb' : 2 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    have p := per_val b
    have := e.eq_of_lt_of_lt (by nlinarith) (by nlinarith)
    omega
  by_cases small : r ≤ b
  · exact False.elim (disjoint hb hu hv (by omega) small e)
  have back := e.symm.mul_left (2^(2*b+1-r))
  rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hr.le] at back
  have t := back.trans ((cycle b).mul_right (2^b+u))
  rw [one_mul] at t
  exact False.elim (disjoint hb hv hu (by omega) (by omega) t)

/-- Distinct indices in the marker interval belong to disjoint doubling orbits. -/
def Label (b n x j : ℕ) : Prop :=
  j < n ∧ ∃ d : ℕ, 2^d * x ≡ 2^b+j [MOD period b]

theorem distinct {b n x u v : ℕ} (hb : 0 < b) (hn : n ≤ 2^b)
    (a : Label b n x u) (c : Label b n x v) : u = v := by
  obtain ⟨hu,i,hi⟩ := a
  obtain ⟨hv,j,hj⟩ := c
  rcases le_total i j with h|h
  · apply same_tag (d:=j-i) hb (hu.trans_le hn) (hv.trans_le hn)
    have e := hi.symm.mul_left (2^(j-i))
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel h] at e
    exact e.trans hj
  · symm
    apply same_tag (d:=i-j) hb (hv.trans_le hn) (hu.trans_le hn)
    have e := hj.symm.mul_left (2^(i-j))
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel h] at e
    exact e.trans hi

theorem label_congr {b n x y : ℕ} (e : x ≡ y [MOD period b]) :
    Label b n x = Label b n y := by
  funext j
  apply propext
  constructor
  · rintro ⟨h,d,hd⟩
    exact ⟨h,d,(e.symm.mul_left _).trans hd⟩
  · rintro ⟨h,d,hd⟩
    exact ⟨h,d,(e.mul_left _).trans hd⟩

theorem label_double (b n x : ℕ) : Label b n (2*x) = Label b n x := by
  funext j
  apply propext
  constructor
  · rintro ⟨h,d,hd⟩
    exact ⟨h,d+1,by rw [pow_succ,mul_assoc];exact hd⟩
  · rintro ⟨h,d,hd⟩
    refine ⟨h,d+2*b,?_⟩
    rw [pow_add,mul_assoc,←mul_assoc (2^(2*b)),←pow_succ]
    simpa only [one_mul] using (((cycle b).mul_right x).mul_left (2^d)).trans
      (by rw [one_mul];exact hd : 2^d*(1*x) ≡ 2^b+j [MOD period b])

open Classical in
def color (f : ℕ → ℕ) (S : ℕ → Prop) : ℕ := if h : ∃ j, S j then f h.choose else 0

theorem marker {b n : ℕ} (hb : 0 < b) (hn : n ≤ 2^b)
    (f : ℕ → ℕ) (hf : ∀ j, f j < 10) :
    ∃ w : ℕ → ℕ, (∀ j, w j < 10) ∧ (∀ j, w (2*j) = w j) ∧
      (∀ x y, x ≡ y [MOD period b] → w x = w y) ∧
      ∀ j < n, w (2^b+j) = f j := by
  refine ⟨fun x => color f (Label b n x),?_,?_,?_,?_⟩
  · intro j
    dsimp only
    unfold color
    split
    · exact hf _
    · decide
  · intro j
    dsimp only
    rw [label_double]
  · intro x y h
    dsimp only
    rw [label_congr h]
  · intro j hj
    dsimp only
    have lab : Label b n (2^b+j) j := ⟨hj,0,by rw [pow_zero,one_mul]⟩
    have ex : ∃ t, Label b n (2^b+j) t := ⟨j,lab⟩
    rw [color,dif_pos ex,distinct hb hn ex.choose_spec lab]
end
end Suffix303

namespace Suffix303
noncomputable section

theorem shifts {w : ℕ → ℕ} {P : ℕ} (hp : 0 < P) (hw : ∀ j, w j < 10)
    (hd : ∀ j, w (2*j) = w j) (per : ∀ x y, x ≡ y [MOD P] → w x = w y) :
    Rays (fun f => ∃ s : ℕ, f = fun j => w (s+j)) := by
  constructor
  · exact ⟨_,0,rfl⟩
  · rintro _ ⟨s,rfl⟩ j
    exact hw _
  · rintro _ ⟨s,rfl⟩ t
    exact ⟨s+t,by funext j;rw [Nat.add_assoc]⟩
  · rintro _ ⟨s,rfl⟩
    refine ⟨_,⟨2*(s+P)-1,rfl⟩,?_⟩
    intro j
    change w (2*(s+P)-1+(2*j+1)) = w (s+j)
    rw [show 2*(s+P)-1+(2*j+1) = 2*(s+j+P) by omega,hd]
    exact per _ _ (Nat.add_mod_right _ _)
end
end Suffix303

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

/-- Forced matches at the current cut, with the guard read from the longer term. -/
theorem compatible {k m : ℕ} (len : (word m).length < (W k).length)
    (agree : ∀ j < (word m).length, (cut k+j)%2 = 0 →
      (word m).getD j 0 = (W k).getD j 0)
    (guard : (cut k + (word m).length)%2 = 0 →
      (W k).getD (word m).length 0 ≠ 0) :
    Fits (stream k) m := by
  have lim := cap k
  have small : (word m).length ≤ cut k := by omega
  have full : SelfSimilar (stream k ++ W k) := (step k).1.2.2.1
  have val (j : ℕ) (hj : cut k+j < 2*cut k) (jt : j < (W k).length)
      (he : (cut k+j)%2 = 0) :
      (W k).getD j 0 = (stream k).getD ((cut k+j)/2) 0 := by
    have e := full ((cut k+j)/2) (by rw [List.length_append];change _ < cut k + _;omega)
    rw [show 2*((cut k+j)/2) = cut k+j by omega,
      List.getD_append_right _ _ _ _ (by change cut k ≤ cut k+j;omega),
      List.getD_append _ _ _ _ (by change (cut k+j)/2 < cut k;omega)] at e
    simpa only [cut, Nat.add_sub_cancel_left] using e
  constructor
  · intro i hi
    rw [List.length_append] at hi
    change 2*i < cut k+_ at hi
    rw [List.getD_append _ _ _ i (by change i < cut k;omega)]
    by_cases h : 2*i < cut k
    · rw [List.getD_append _ _ _ _ h]
      exact (good k).1.2.2 i h
    · rw [List.getD_append_right _ _ _ _ (show cut k ≤ 2*i by omega)]
      change (word m).getD (2*i-cut k) 0 = _
      rw [agree _ (by omega) (by omega),val _ (by omega) (by omega) (by omega),
        show (cut k+(2*i-cut k))/2=i by omega]
  · unfold Erasure.next
    split
    · rename_i h
      rw [List.length_append] at h ⊢
      change 0 < cut k+_ ∧ (cut k+_)%2 = 0 at h
      have g := guard h.2
      -- Equality at the old length is the unique self-referential guard.
      by_cases strict : (word m).length < cut k
      · rw [List.getD_append _ _ _ _ (by change (cut k+_)/2 < cut k;omega)]
        rw [val _ (by omega) len h.2] at g
        exact g
      · rw [List.getD_append_right _ _ _ _ (by change cut k ≤ (cut k+_)/2;omega)]
        have pos : 0 < m := by
          by_contra! hz
          have : (word m).length = 0 := by simp [word,show m = 0 by omega]
          omega
        rw [show ((stream k).length+(word m).length)/2-(stream k).length = 0 by
          change (cut k+_)/2-cut k=0;omega]
        exact lead pos
    · decide
end
end Suffix303

namespace Suffix303
noncomputable def atW (k j : ℕ) := (W k).getD j 0
end Suffix303

namespace Suffix303
noncomputable section

/-- The coefficient word has *fixed* period independently of the length to
which we ask to see it at bounded distance from a real projected head. -/
theorem periodic_window (t : ℕ) (ht : 0 < t) (f : ℕ → ℕ) (hf : ∀ j, f j < 10) :
    ∃ p, 0 < p ∧ p ≤ 8*t^2 ∧ ∃ w : ℕ → ℕ, (∀ j, w j < 10) ∧
      (∀ j, w (j+p) = w j) ∧ (∀ j < t, w j = f j) ∧
      ∀ r B, ∃ k ≥ B, ∃ s, 2 ≤ s ∧ s ≤ 10*t^2 ∧
        ∀ j < r, D (headAt k+s+j) = w j := by
  let b := Nat.log 2 t + 1
  have hb : 0 < b := by unfold b;omega
  have hA : t ≤ 2^b := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  have ha : 2^b ≤ 2*t := by
    unfold b
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 ht.ne')
  have ha' : 2 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have pe := per_val b
  have pos : 0 < period b := by nlinarith
  have bd : period b + 2^b ≤ 10*t^2 := by nlinarith [Nat.mul_le_mul ha ha]
  obtain ⟨w,hw,hd,hp,copy⟩ := marker hb hA f hf
  refine ⟨period b,pos,by nlinarith [Nat.mul_le_mul ha ha],fun j => w (2^b+j),
    fun _ => hw _,?_,copy,?_⟩
  · intro j
    exact hp _ _ (by rw [←Nat.add_assoc];exact Nat.add_mod_right _ _)
  intro r B
  obtain ⟨k,hk,_,⟨u,rfl⟩,e⟩ := projected (shifts pos hw hd hp) B (period b+2^b+r)
  let s := period b + 2^b - u % period b
  have hrem := Nat.mod_lt u pos
  have lo : 2 ≤ s := by unfold s;omega
  have hi : s ≤ period b + 2^b := by unfold s;omega
  have same : u+s ≡ 2^b [MOD period b] := by
    have h : u ≡ u % period b [MOD period b] := (Nat.mod_mod _ _).symm
    apply (h.add (Nat.ModEq.refl s)).trans
    rw [show u % period b + s = period b + 2^b by unfold s;omega,Nat.add_comm]
    exact Nat.add_mod_right _ _
  refine ⟨k,hk,s,lo,hi.trans bd,?_⟩
  intro j hj
  rw [Nat.add_assoc,e _ (by omega)]
  change w (u+(s+j)) = w (2^b+j)
  rw [←Nat.add_assoc,hp _ _ (same.add (Nat.ModEq.refl j))]

/-- Context 0 is the empty string. Other contexts are ordinary decimal numerals. -/
def WithLeft (u : ℕ) (g : ℕ → ℕ) (r : ℕ) : Prop :=
  ∃ k, (W k).length = (word u).length + r ∧
    (∀ j < (word u).length, atW k j = (word u).getD j 0) ∧
    ∀ j < r, atW k ((word u).length+j) = g j

open Classical in
def leftSet (S : ℕ) (g : ℕ → ℕ) (r : ℕ) :=
  (Finset.range (10^S)).filter fun u => WithLeft u g r

@[simp] theorem mem_leftSet {S u r : ℕ} {g : ℕ → ℕ} :
    u ∈ leftSet S g r ↔ u < 10^S ∧ WithLeft u g r := by
  classical
  simp only [leftSet,Finset.mem_filter,Finset.mem_range]

theorem left_exists {i o S r : ℕ} {g : ℕ → ℕ} (bound : o ≤ S)
    (len : o+r = (W i).length) (tail : ∀ j < r, atW i (o+j) = g j) :
    (leftSet S g r).Nonempty := by
  have ex : ∃ u, (word u).length = o ∧ ∀ j < o, atW i j = (word u).getD j 0 := by
    cases o with
    | zero => exact ⟨0,by simp [word],by simp⟩
    | succ o =>
      have ok : Supports 0 (atW i) := ⟨fun _ => word_bound _ _,fun _ => lead (step i).1.1⟩
      obtain ⟨u,_,hu,e⟩ := large_word _ ok o
      exact ⟨u,hu,fun j hj => (e j hj).symm⟩
  obtain ⟨u,hu,he⟩ := ex
  refine ⟨u,mem_leftSet.mpr ⟨?_,i,?_⟩⟩
  · apply (Nat.digits_length_le_iff (by decide) u).mp
    simpa only [word,List.length_reverse] using hu.le.trans bound
  · rw [hu]
    exact ⟨len.symm,he,tail⟩

theorem truncate {k d : ℕ} (hd : 0 < d) (hl : d < (W k).length)
    (guard : atW k d ≠ 0) :
    ∃ i, (W i).length = d ∧ ∀ j < d, atW i j = atW k j := by
  have ok : Supports 0 (atW k) := ⟨fun _ => word_bound _ _,fun _ => lead (step k).1.1⟩
  obtain ⟨x,hx,lx,wx⟩ := large_word _ ok (d-1)
  rw [Nat.sub_add_cancel hd] at lx wx
  have short : (word x).length < (W k).length := lx.trans_lt hl
  have fit : Fits (stream k) x := by
    apply compatible short
    · rw [lx]; exact fun j hj _ => wx j hj
    · rw [lx];exact fun _ => guard
  obtain ⟨_|i,hi,eq⟩ := hit hx fit (shorter short).le
  · omega
  refine ⟨i,by rw [W,eq,lx],?_⟩
  intro j hj
  rw [atW,W,eq]
  exact wx j hj

theorem left_subset {g h : ℕ → ℕ} {r n : ℕ} (S : ℕ) (pos : 0 < r) (lt : r < n)
    (agree : ∀ j < r, h j = g j) (guard : h r ≠ 0) :
    leftSet S h n ⊆ leftSet S g r := by
  intro u hu
  obtain ⟨lim,k,len,pre,e⟩ := mem_leftSet.mp hu
  obtain ⟨i,hi,he⟩ := truncate (k:=k) (d:=(word u).length+r)
    (by omega) (by omega) (by rw [e r lt];exact guard)
  refine mem_leftSet.mpr ⟨lim,i,hi,fun j hj => (he _ (by omega)).trans (pre j hj),?_⟩
  intro j hj
  exact (he _ (by omega)).trans ((e _ (by omega)).trans (agree _ hj))

/-- The fixed relative odd positions allow all choices of the remaining
digits, at *every* positive even width. -/
def Stripe (w g : ℕ → ℕ) : Prop :=
  (∀ j, g j < 10) ∧ ∀ j : ℕ, g (2*j+1) = w j

theorem fixed_stripe (t : ℕ) (ht : 0 < t) (f : ℕ → ℕ) (hf : ∀ j, f j < 10) :
    ∃ p, 0 < p ∧ p ≤ 8*t^2 ∧ ∃ w : ℕ → ℕ, (∀ j, w j < 10) ∧
      (∀ j, w (j+p) = w j) ∧ (∀ j < t, w j = f (2*j+1)) ∧
      ∀ g, Stripe w g → ∀ n, (leftSet (20*t^2) g (2*n+2)).Nonempty := by
  obtain ⟨p,hp,pb,w,hw,per,copy,hitw⟩ := periodic_window t ht (fun j => f (2*j+1)) (fun _ => hf _)
  refine ⟨p,hp,pb,w,hw,per,copy,?_⟩
  intro g hg n
  obtain ⟨K,hK⟩ := wide (20*t^2+2*n+3)
  obtain ⟨k,hk,s,lo,hi,e⟩ := hitw (n+1) K
  have wide' := hK k hk
  have left : cut k+1 < 2*(headAt k+s) := by unfold headAt;omega
  have right : 2*(headAt k+s+n)+1 < cut (k+1) := by rw [add];unfold headAt;omega
  obtain ⟨i,_,o,hw',eo,ej⟩ := lift left right g hg.1
  apply left_exists (i:=i) (o:=o) (by unfold headAt at eo;omega) hw'
  intro j hj
  rw [atW,ej j hj]
  split
  · rfl
  · rw [e _ (by omega),←hg.2,show 2*(j/2)+1 = j by omega]

end
end Suffix303

namespace Suffix303

/-- A single finite context set survives *every* longer compatible word
once a suitable finite seed has been selected. -/
theorem stabilize {t : ℕ} (ht : 0 < t) (f : ℕ → ℕ) (hf : ∀ j, f j < 10)
    (S : ℕ) (big : 20*t^2 ≤ S) :
    ∃ p w r v, 0 < p ∧ p ≤ 8*t^2 ∧ Function.Periodic w p ∧
      2*p ∣ r ∧ t ≤ r ∧ Function.Periodic v r ∧ Stripe w v ∧
      (∀ j < t, v j = f j) ∧ (leftSet S v r).Nonempty ∧
      ∀ h, Stripe w h → (∀ j < r, h j = v j) → h r ≠ 0 →
      ∀ n, r < n → 2*p ∣ n → leftSet S h n = leftSet S v r := by
  classical
  obtain ⟨p,hp,pb,w,hw,per,e,rich⟩ := fixed_stripe t ht f hf
  let P (d : ℕ) := ∃ r g, 2*p ∣ r ∧ t ≤ r ∧ Stripe w g ∧
    (∀ j < t, g j = f j) ∧ (leftSet S g r).card = d
  have ex : ∃ d, P d := by
    let y (j : ℕ) := if j%2 = 0 then f j else w (j/2)
    refine ⟨_,2*p*t,y,dvd_mul_right _ _,Nat.le_mul_of_pos_left t (by omega),⟨?_,?_⟩,?_,rfl⟩
    · intro j
      unfold y
      split
      · exact hf j
      · exact hw _
    · intro j
      unfold y
      rw [if_neg (by omega),show (2*j+1)/2 = j by omega]
    · intro j hj
      unfold y
      split
      · rfl
      · rw [e _ (by omega),show 2*(j/2)+1=j by omega]
  obtain ⟨r,g,mult,rt,hg,copy,card⟩ := Nat.find_spec ex
  have rp : 0 < r := by omega
  obtain ⟨a,ha⟩ := mult
  have r2 : r = 2*(p*a) := by rw [ha,mul_assoc]
  have ev : r%2 = 0 := by omega
  have wa : Function.Periodic w (p*a) := by
    have h : Function.Periodic w p := per
    simpa only [smul_eq_mul,mul_comm] using h.nsmul a
  let v (j : ℕ) := if j%2 = 0 then g (j%r) else w (j/2)
  have vg (j : ℕ) (hj : j < r) : v j = g j := by
    unfold v
    split
    · rw [Nat.mod_eq_of_lt hj]
    · rw [←hg.2,show 2*(j/2)+1=j by omega]
  have vr : Function.Periodic v r := by
    intro j
    unfold v
    rw [show (j+r)%2=j%2 by omega,Nat.add_mod_right,
        show (j+r)/2=j/2+p*a by omega,wa _]
  have stripe : Stripe w v := by
    constructor
    · intro j
      unfold v
      split
      · exact hg.1 _
      · exact hw _
    · intro j
      unfold v
      rw [if_neg (by omega),show (2*j+1)/2=j by omega]
  have same : leftSet S v r = leftSet S g r := by
    ext u
    simp only [mem_leftSet,WithLeft]
    constructor
    · rintro ⟨b,k,l,z,h⟩
      exact ⟨b,k,l,z,fun j hj => (h j hj).trans (vg j hj)⟩
    · rintro ⟨b,k,l,z,h⟩
      exact ⟨b,k,l,z,fun j hj => (h j hj).trans (vg j hj).symm⟩
  refine ⟨p,w,r,v,hp,pb,per,⟨a,ha⟩,rt,vr,stripe,
    fun j hj => (vg j (hj.trans_le rt)).trans (copy j hj),?_,?_⟩
  · have h := rich v stripe (r/2-1)
    rw [show 2*(r/2-1)+2=r by omega] at h
    obtain ⟨u,hu⟩ := h
    obtain ⟨bd,wit⟩ := mem_leftSet.mp hu
    exact ⟨u,mem_leftSet.mpr ⟨bd.trans_le (Nat.pow_le_pow_right (by decide) big),wit⟩⟩
  intro h hh agree hz n ln nm
  apply Finset.eq_of_subset_of_card_le (left_subset S rp ln agree hz)
  rw [same,card]
  apply Nat.find_min' ex
  exact ⟨n,h,nm,by omega,hh,fun j hj =>
    (agree j (by omega)).trans ((vg j (by omega)).trans (copy j hj)),rfl⟩
end Suffix303

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section

def InImage (x : ℕ) := ∃ k : ℕ, a (k+1) = x
def appendBlock (b x : ℕ) := 10^(word b).length*x+b

theorem append_digits (b x : ℕ) :
    word (appendBlock b x) = word x ++ word b := by
  by_cases h : x = 0
  · simp [h,word,appendBlock]
  let l := Nat.digits 10 b ++ Nat.digits 10 x
  have val : Nat.ofDigits 10 l = appendBlock b x := by
    simp [l,Nat.ofDigits_append,Nat.ofDigits_digits,appendBlock,word,add_comm]
  have repr : Nat.digits 10 (Nat.ofDigits 10 l) = l := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      rcases List.mem_append.mp hd with u|u <;> exact Nat.digits_lt_base (by decide) u
    · intro hn
      have hx := (Nat.digits_ne_nil_iff_ne_zero (b:=10)).mpr h
      unfold l
      rw [List.getLast_append_of_right_ne_nil _ _ hx]
      exact Nat.getLast_digit_ne_zero 10 h
  rw [←val, word,repr]
  simp [l,word]

theorem iterate_digits {b r : ℕ} {v : ℕ → ℕ} (block : word b = seg v r)
    (per : Function.Periodic v r) (x n : ℕ) :
    word ((appendBlock b)^[n] x) = word x ++ seg v (r*n) := by
  induction n with
  | zero => simp [seg]
  | succ n ih =>
    have p : Function.Periodic v (r*n) := by
      simpa only [smul_eq_mul,mul_comm] using per.nsmul n
    have eq : seg v (r*(n+1)) = seg v (r*n) ++ seg v r := by
      unfold seg
      rw [Nat.mul_succ,List.range_add,List.map_append,List.map_map]
      have h : v ∘ (fun y => r*n+y) = v := by
        funext i
        change v (r*n+i) = v i
        rw [Nat.add_comm,p i]
      rw [h]
    rw [Function.iterate_succ_apply',append_digits,ih,block,eq,List.append_assoc]

theorem withLeft_iff {u : ℕ} {v : ℕ → ℕ} {r : ℕ} :
    WithLeft u v r ↔ ∃ k, W k = word u ++ seg v r := by
  constructor
  · rintro ⟨k,l,h,e⟩
    refine ⟨k,List.ext_getElem (by rw [l,List.length_append,seglen]) ?_⟩
    intro j hj hj'
    rw [←List.getD_eq_getElem _ 0 hj,←List.getD_eq_getElem _ 0 hj']
    by_cases lt : j < (word u).length
    · rw [List.getD_append _ _ _ _ lt]
      exact h _ lt
    · rw [List.getD_append_right _ _ _ _ (by omega),atSeg _ (by omega)]
      have z := e (j-(word u).length) (by omega)
      rw [Nat.add_sub_of_le (by omega : (word u).length ≤ j)] at z
      exact z
  · rintro ⟨k,eq⟩
    refine ⟨k,by rw [eq,List.length_append,seglen],?_,?_⟩
    · intro j hj
      rw [atW,eq,List.getD_append _ _ _ _ hj]
    · intro j hj
      rw [atW,eq,List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left,atSeg _ hj]

theorem iterate_iff {b r : ℕ} {v : ℕ → ℕ} (block : word b = seg v r)
    (per : Function.Periodic v r) (x n : ℕ) :
    InImage ((appendBlock b)^[n] x) ↔ WithLeft x v (r*n) := by
  rw [withLeft_iff,←iterate_digits block per]
  constructor
  · rintro ⟨k,e⟩
    exact ⟨k,by rw [W,e]⟩
  · rintro ⟨k,e⟩
    refine ⟨k,?_⟩
    have q := congrArg (fun l : List ℕ => Nat.ofDigits 10 l.reverse) e
    simpa only [W,word,List.reverse_reverse,Nat.ofDigits_digits] using q
end
end Suffix303

namespace Suffix303
open OMA.S_oeis_a303462 Erasure

lemma encode_seg {v : ℕ → ℕ} {r : ℕ} (hr : 0 < r)
    (hd : ∀ j, v j < 10) (lead : v 0 ≠ 0) :
    ∃ x, 0 < x ∧ word x = seg v r := by
  obtain ⟨x,hx,l,e⟩ := large_word v ⟨hd,fun _ => lead⟩ (r-1)
  rw [Nat.sub_add_cancel hr] at l e
  refine ⟨x,hx,List.ext_getElem (by rw [l,seglen]) ?_⟩
  intro j hj hj'
  rw [←List.getD_eq_getElem _ 0 hj,←List.getD_eq_getElem _ 0 hj',atSeg _ (by omega)]
  exact e _ (by omega)

theorem branch_step : OMA.R_oeis_a303462_R1_H2_R3.H1 := by
  intro m hm
  let d := (word m).length
  let f (j : ℕ) := if j < d then (word m).getD j 0 else 1
  have bound (j) : f j < 10 := by
    unfold f
    split
    · exact word_bound _ _
    · decide
  obtain ⟨p,w,r,v,hp,_,_,pr,hr,per,hv,e,ne,stableSet⟩ :=
    stabilize (Nat.succ_pos d) f bound _ le_rfl
  have first (j) (hj : j < d) : v j = (word m).getD j 0 :=
    (e j (by omega)).trans (if_pos hj)
  have one : v d = 1 := (e d (by omega)).trans (if_neg (by omega))
  have zero : v 0 ≠ 0 := (first 0 (headsize hm)).symm ▸ lead hm
  obtain ⟨z,hz,dig⟩ := encode_seg (v:=fun j => v (d+j)) (r:=r-d)
    (by omega) (fun j => hv.1 _) (by simpa only [Nat.add_zero,one] using (by decide : (1:ℕ) ≠ 0))
  let b := 10^(Nat.digits 10 z).length*m+z
  have blk : word b = seg v r := by
    have em : word m = seg v d := by
      apply List.ext_getElem (by rw [seglen])
      intro j hj hj'
      rw [←List.getD_eq_getElem _ 0 hj,←List.getD_eq_getElem _ 0 hj',atSeg _ hj]
      exact (first j hj).symm
    rw [show b = appendBlock z m by simp [b,appendBlock,word],append_digits,dig,em]
    have join : seg v d ++ seg (fun j => v (d+j)) (r-d) = seg v (d+(r-d)) := by
      simp only [seg,List.range_add,List.map_append,List.map_map,Function.comp_def]
    exact join.trans (by rw [Nat.add_sub_of_le (by omega : d ≤ r)])
  obtain ⟨u,hu⟩ := ne
  refine ⟨z,hz,u,?_⟩
  intro n hn
  have mul : WithLeft u v (r*n) := by
    have eq : leftSet (20*(d+1)^2) v (r*n) = leftSet (20*(d+1)^2) v r := by
      rcases (show 1 ≤ n from hn).eq_or_lt with h|h
      · rw [←h,mul_one]
      · have nz : v r ≠ 0 := by simpa using (show v (0+r) ≠ 0 by rw [per 0];exact zero)
        have rp : 0 < r := by omega
        exact stableSet v hv (fun _ _ => rfl) nz _ (by nlinarith) (dvd_mul_of_dvd_left pr _)
    exact (mem_leftSet.mp (by rw [eq];exact hu : u ∈ leftSet (20*(d+1)^2) v (r*n))).2
  have image := (iterate_iff blk per u n).mpr mul
  change ∃ i, a (i+1) = (fun x => 10^(Nat.digits 10 b).length*x+b)^[n] u
  have eqf : appendBlock b = fun x => 10^(Nat.digits 10 b).length*x+b := by
    funext x
    simp only [appendBlock,word,List.length_reverse]
  rw [←eqf]
  exact image
end Suffix303

theorem OMA.solution : OMA.R_oeis_a303462_R1_H2_R3.H1 := Suffix303.branch_step
