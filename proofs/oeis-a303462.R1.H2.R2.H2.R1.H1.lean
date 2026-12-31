import OMAReductions.R_oeis_a303462_R1_H2_R2_H2_R1
import Mathlib

-- Step oeis-a303462.R1.H2.R2.H2.R1.H1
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
-- https://github.com/Magicalliuning/math-research-supplements/tree/4d0b3c33220f48483c15b6ba36f8ee1edefcf1b3/increments/erase303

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

/-! Decimal residues along A303462. Liuning Peng, with OpenAI Codex. -/
open OMA.S_oeis_a303462 Erasure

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
namespace Suffix303
def InImage (x : ℕ) := ∃ k : ℕ, OMA.S_oeis_a303462.a (k + 1) = x
end Suffix303
/-!
# Many distinct actual values on every odd projection scale

Liuning Peng (Magicalliuning), with OpenAI Codex.
The periodic-orbit counting idea is due to @Ho2ru, parent board
2663211 and 2663323. This proof gives an explicit polynomial loss using
the Lean family theorem instead of a normality estimate.
-/
open OMA.S_oeis_a303462 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

def values (x : ℕ) := x=0 ∨ InImage x
def levels (n : ℕ) := (Finset.range (10^n)).filter values

variable {q : ℕ}

def orbit (f : ZMod q → Fin 10) (g : ℕ → ℕ) :=
  ∃ a b : ZMod q, Function.Surjective (fun y : ZMod q => a*y+b) ∧
    ∀ j : ℕ, g j = (f (a*j+b)).val

theorem orbit_rays (odd : Odd q) (f : ZMod q → Fin 10) : Rays (orbit f) := by
  have unit : IsUnit (2 : ZMod q) := by
    simpa using (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr odd)
  obtain ⟨c,hc⟩ : ∃ c : ZMod q, c*2=1 := by
    obtain ⟨u,hu⟩ := unit
    exact ⟨↑(u⁻¹),by rw [←hu];simp⟩
  constructor
  · exact ⟨fun j => (f (j:ZMod q)).val,1,0,fun y => ⟨y,by simp⟩,by simp⟩
  · rintro g ⟨a,b,_,e⟩ j
    rw [e];exact Fin.isLt _
  · rintro g ⟨a,b,sur,e⟩ t
    refine ⟨a,a*t+b,?_,?_⟩
    · intro x
      obtain ⟨y,hy⟩ := sur x
      exact ⟨y-t,by rw [←hy];ring⟩
    intro j
    dsimp only
    rw [e,Nat.cast_add];congr 2;ring
  · rintro g ⟨a,b,sur,e⟩
    let h (j : ℕ) := (f ((a*c)*j+(b-a*c))).val
    refine ⟨h,⟨a*c,b-a*c,?_,fun _ => rfl⟩,?_⟩
    · intro x
      obtain ⟨y,hy⟩ := sur x
      refine ⟨2*y+1,?_⟩
      rw [←hy]
      linear_combination a*y*hc
    · intro j
      rw [e]
      unfold h
      push_cast
      have z : a*c*(2*(j : ZMod q)+1)+(b-a*c)=a*j+b := by linear_combination a*(j : ZMod q)*hc
      rw [z]

/-- Recover both input words from an actual term, two affine parameters,
the offset (one or two digits) and one missing initial digit. -/
theorem code_exists (hq : 2 ≤ q) (odd : Odd q)
    (f : ZMod q → Fin 10) (g : Fin (q-1) → Fin 10) :
    ∃ x ∈ levels (2*q), ∃ o : Fin 3, ∃ a b : ZMod q, ∃ d : Fin 10,
      Function.Surjective (fun y : ZMod q => a*y+b) ∧ f b = d ∧
      ∀ j : Fin (q-1),
        (word x).getD (o.val+2*j.val) 0 = (g j).val ∧
        (word x).getD (o.val+(2*j.val+1)) 0 = (f (a*(↑j.val+1)+b)).val := by
  obtain ⟨K,hK⟩ := wide (2*q+5)
  obtain ⟨k,hk,h,⟨a,b,sur,e⟩,matchh⟩ := projected (orbit_rays odd f) K q
  have bound := hK k hk
  let y := headAt k+1
  have left : cut k+1 < 2*y := by unfold y headAt;omega
  have right : 2*(y+(q-2))+1 < cut (k+1) := by rw [add];unfold y headAt;omega
  let free (j : ℕ) := if h : j/2 < q-1 then (g ⟨j/2,h⟩).val else 0
  have fd (j : ℕ) : free j < 10 := by
    unfold free
    split
    · exact Fin.isLt _
    · decide
  obtain ⟨i,_,o,sz,eo,hw⟩ := lift left right free fd
  have lo : o < 3 := by unfold y headAt at eo;omega
  refine ⟨OMA.S_oeis_a303462.a (i+1),?_,⟨o,lo⟩,a,b,f b,sur,rfl,?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,Or.inr ⟨i,rfl⟩⟩
    apply (Nat.digits_length_le_iff (by decide) _).mp
    unfold W word at sz
    rw [List.length_reverse] at sz
    omega
  intro j
  change (W i).getD (o+2*j.val) 0 = _ ∧ (W i).getD (o+(2*j.val+1)) 0 = _
  rw [hw _ (by omega),hw _ (by omega),if_pos (by omega),if_neg (by omega)]
  constructor
  · simp [free,j.isLt]
  · rw [show y+(2*j.val+1)/2 = headAt k+(j.val+1) by unfold y;omega,
      matchh _ (by omega),e,Nat.cast_add,Nat.cast_one]

theorem size_bound (hq : 2 ≤ q) (odd : Odd q) :
    10^(2*q) ≤ 300*q^2*(levels (2*q)).card := by
  let _ : NeZero q := ⟨by omega⟩
  let Input := (ZMod q → Fin 10) × (Fin (q-1) → Fin 10)
  let Output := ↥(levels (2*q)) × Fin 3 × ZMod q × ZMod q × Fin 10
  have ex (v : Input) := code_exists hq odd v.1 v.2
  choose x hx o a b d he using ex
  let encode' : Input → Output := fun v => (⟨x v,hx v⟩,o v,a v,b v,d v)
  have inj : Function.Injective encode' := by
    intro v w eq
    have xe : x v = x w := congrArg (fun t : Output => t.1.val) eq
    have oe : o v = o w := congrArg (fun t : Output => t.2.1) eq
    have ae : a v = a w := congrArg (fun t : Output => t.2.2.1) eq
    have be : b v = b w := congrArg (fun t : Output => t.2.2.2.1) eq
    have de : d v = d w := congrArg (fun t : Output => t.2.2.2.2) eq
    obtain ⟨sur,fst,rest⟩ := he v
    simp only [xe,oe,ae,be,de] at fst rest sur
    obtain ⟨_,fst',rest'⟩ := he w
    apply Prod.ext
    · funext t
      obtain ⟨y,hy⟩ := sur t
      change a w*y+b w=t at hy
      rw [←hy]
      by_cases z : y.val = 0
      · have yz : y = 0 := by simpa only [z,Nat.cast_zero] using (ZMod.natCast_zmod_val y).symm
        rw [yz,mul_zero,zero_add,fst,fst']
      let j : Fin (q-1) := ⟨y.val-1,by have := y.val_lt;omega⟩
      have yj : (j.val : ZMod q)+1=y := by
        rw [←Nat.cast_succ,show j.val.succ=y.val by change (y.val-1).succ=y.val;omega,ZMod.natCast_zmod_val]
      have hh := (rest j).2.symm.trans (rest' j).2
      rw [yj] at hh
      exact Fin.ext hh
    · funext j
      exact Fin.ext ((rest j).1.symm.trans (rest' j).1)
  have card := Fintype.card_le_of_injective encode' inj
  simp only [Input,Output,Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin,
    Fintype.card_coe] at card
  calc
    10^(2*q) = 10*(10^q * 10^(q-1)) := by
      rw [←pow_add,←pow_succ',show q+(q-1)+1=2*q by omega]
    _ ≤ _ := by
      apply (Nat.mul_le_mul_left 10 card).trans
      exact le_of_eq (by ring)
end
end Suffix303

namespace Suffix303
open scoped Classical
theorem density_step : OMA.R_oeis_a303462_R1_H2_R2_H2_R1.H1 := by
  refine ⟨1000000, 2, by decide, fun n hn => ?_⟩
  by_cases h6 : n < 6
  · refine ⟨{0}, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact ⟨by positivity, Or.inl rfl⟩
    · rw [Finset.card_singleton, mul_one]
      have h1 : 10 ^ n ≤ 10 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 1 ≤ n ^ 2 := by nlinarith
      nlinarith
  · let q := if (n / 2) % 2 = 1 then n / 2 else n / 2 - 1
    have hq2 : 2 ≤ q := by dsimp [q]; split <;> omega
    have hq_odd : Odd q := by
      dsimp [q]; split
      · rename_i h; exact ⟨n / 2 / 2, by omega⟩
      · rename_i h; exact ⟨(n / 2 - 1) / 2, by omega⟩
    have h2q_le : 2 * q ≤ n := by dsimp [q]; split <;> omega
    have hn_le : n ≤ 2 * q + 3 := by dsimp [q]; split <;> omega
    have hq_le : q ≤ n := by omega
    have hsb := size_bound hq2 hq_odd
    refine ⟨levels (2 * q), ?_, ?_⟩
    · intro x hx
      obtain ⟨hlt, hv⟩ := Finset.mem_filter.mp hx
      refine ⟨(Finset.mem_range.mp hlt).trans_le (Nat.pow_le_pow_right (by decide) h2q_le), ?_⟩
      rcases hv with rfl | ⟨k, hk⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k + 1, by omega, hk⟩
    · have hpow : 10 ^ n ≤ 1000 * 10 ^ (2 * q) := by
        calc 10 ^ n ≤ 10 ^ (2 * q + 3) := Nat.pow_le_pow_right (by decide) hn_le
          _ = 1000 * 10 ^ (2 * q) := by rw [pow_add]; ring
      have hqsq : q ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hq_le 2
      calc 10 ^ n ≤ 1000 * 10 ^ (2 * q) := hpow
        _ ≤ 1000 * (300 * q ^ 2 * (levels (2 * q)).card) := Nat.mul_le_mul_left _ hsb
        _ = 300000 * q ^ 2 * (levels (2 * q)).card := by ring
        _ ≤ 1000000 * n ^ 2 * (levels (2 * q)).card := by
            apply Nat.mul_le_mul_right
            nlinarith
end Suffix303

theorem OMA.solution : OMA.R_oeis_a303462_R1_H2_R2_H2_R1.H1 := Suffix303.density_step
