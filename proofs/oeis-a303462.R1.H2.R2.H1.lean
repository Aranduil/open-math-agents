import OMAReductions.R_oeis_a303462_R1_H2_R2
import Mathlib

-- Step oeis-a303462.R1.H2.R2.H1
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

theorem grow {l : List ℕ} (h : Good l) : ∃ m, Good (l ++ [m]) ∧ (word m).length = (tape l).length + 1 := by
  let s := tape l
  have d : ∀ x ∈ s, x < 10 := fun _ hx => tape_mem hx
  have hd := next_lt d
  obtain ⟨r,hl,hr,hs⟩ := fill_more s.length (fill_one h.1.2.2)
    (by change ∀ x ∈ s ++ [next s], x < 10; simpa [or_imp,forall_and] using And.intro d hd)
  obtain ⟨m,hm,hw⟩ := encode (r:=r) h.2 (by simpa using And.intro hd hr)
  have H : tape (l ++ [m]) = (s ++ [next s]) ++ r := by simp [hw,s]
  refine ⟨m,⟨⟨?_,?_,by rw [H]; exact hs⟩,?_⟩,by rw [hw,List.length_cons,hl]⟩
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
  ⟨l.val ++ [(grow l.property).choose],(grow l.property).choose_spec.1⟩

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
    exact List.inj_on_of_nodup_map (f := f) (l := List.range (i+j+1)) (all (i+j+1)).1
      (x := i) (y := j) (List.mem_range.mpr (by omega)) (List.mem_range.mpr (by omega)) e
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
    obtain ⟨x,hx,_⟩ := grow ih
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
  obtain ⟨m,hm,_⟩ := hx
  exact ⟨Nat.sInf_mem ⟨m,(ext_iff _).mpr hm⟩,fun _ h => Nat.sInf_le h⟩
lemma earlier {m k : ℕ} (hp : 0 < m) (hf : Fits (tape (terms k)) m) (h : m < a (k+1)) :
    m ∈ terms k := by
  by_contra hn
  exact (not_le.mpr h) ((step k).2 (show Fresh _ _ from ⟨hp,hn,hf⟩))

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
  · exact keep e (lt_of_lt_of_le (Nat.lt_succ_self i) (mono.id_le (i+1)))

theorem digit (k j : ℕ) (hj : j < (W k).length) :
    D (cut k+j) = (W k).getD j 0 := by
  rw [←stable (k:=k+1) (by rw [add]; omega), append,
    List.getD_append_right _ _ _ _ (by unfold cut; omega)]
  simp [cut]

theorem bounded (i : ℕ) : D i < 10 := by
  have e : i < (stream (i+1)).length := lt_of_lt_of_le (Nat.lt_succ_self i) (mono.id_le (i+1))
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
  obtain ⟨m, hm, lm⟩ := grow (good k)
  have le := (step k).2 ((allowed (good k) m).mp ((ext_iff _).mpr hm))
  change (word (a (k+1))).length ≤ (tape (terms k)).length + 1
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
  have e : ∃ k, u < cut k := ⟨u+1, lt_of_lt_of_le (Nat.lt_succ_self u) (mono.id_le (u+1))⟩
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
    ∃ i o q, b < o ∧ o + (2*n+2) = (W i).length ∧
    (∀ a ≤ r, ∀ j < t, D (q+(p*a+j)) = f j) ∧
    ∀ j < 2*n+2, (W i).getD (o+j) 0 =
      if j%2 = 0 then g j else D (q+j/2) := by
  let v := b+n+2
  let s := p*v
  have hs : b+n+2 ≤ s := Nat.le_mul_of_pos_left _ hp
  obtain ⟨M, hM⟩ := room n b s hs
  obtain ⟨x,hx,h⟩ := H (2*v+r) M
  obtain ⟨k,q,hq,hl,hr⟩ := hM x hx
  obtain ⟨i,_,o,ho,eo,hw⟩ := lift (by omega : cut k+1 < 2*q) hr g hg
  refine ⟨i,o,q,by omega,ho,?_,hw⟩
  intro a ha j hj
  rcases hq with e|e
  · rw [e, ←Nat.add_assoc]
    exact h a (by omega) j hj
  · rw [e,show x+2*s+(p*a+j) = x+p*(2*v+a)+j by unfold s; ring]
    exact h (2*v+a) (by omega) j hj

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
    obtain ⟨i,o,q,hbo,ho,hq,hw⟩ := insert (by omega : 0 < p)
      (h F (fun _ => hf _)) r b n g (fun _ => hf _)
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
      have he := hq a ha (j/2) jj
      rw [show (2*(p*a)+j)/2 = p*a+j/2 by omega,he]
      unfold F
      rw [show 2*(j/2)+1 = j by omega]

theorem even_suffix (t : ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j < 10) (b : ℕ) :
    ∃ i o, b < o ∧ o + (2*t+2) = (W i).length ∧
    ∀ j < 2*t+2, (W i).getD (o+j) 0 = f j := by
  obtain ⟨p,hp,H⟩ := grids (t+1)
  obtain ⟨i,o,q,ho,he,hq,hw⟩ := insert (by omega : 0 < p)
    (H (fun j => f (2*j+1)) (fun _ => hf _)) 0 b t f hf
  refine ⟨i,o,ho,he,?_⟩
  intro j hj
  rw [hw _ hj]
  split
  · rfl
  · have h := hq 0 le_rfl (j/2) (by omega)
    simp only [Nat.mul_zero,Nat.zero_add] at h
    rw [h, show 2*(j/2)+1 = j by omega]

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
namespace Suffix303

theorem zeros (r : ℕ) : Nat.ofDigits 10 (List.replicate r 0) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ,Nat.ofDigits,ih]

theorem residue (d m B : ℕ) (hm : m < 10^d) :
    ∃ n > B, a n % 10^d = m := by
  let v := Nat.digits 10 m
  have hv : v.length ≤ d := (Nat.digits_length_le_iff (by decide) _).mpr hm
  let f := fun j : ℕ => v.getD (d-1-j) 0
  have hf : ∀ j, f j < 10 := by
    intro j
    unfold f
    by_cases h : d-1-j < v.length
    · rw [List.getD_eq_getElem _ _ h]
      exact Nat.digits_lt_base (by decide) (List.getElem_mem _)
    rw [List.getD_eq_default _ _ (by omega)]
    decide
  obtain ⟨i,hi,o,ho,hw⟩ := every_suffix d f hf B
  let u := Nat.digits 10 (a (i+1))
  have hu : o+d = u.length := by simpa only [W,word,List.length_reverse] using ho
  have hl : (u.take d).length = d := by simp only [List.length_take];omega
  have e : u.take d = v ++ List.replicate (d-v.length) 0 := by
    apply List.ext_getElem (by rw [hl,List.length_append,List.length_replicate];omega)
    intro j h₁ h₂
    rw [hl] at h₁
    have hx := hw (d-1-j) (by omega)
    change u.reverse.getD (o+(d-1-j)) 0 = v.getD (d-1-(d-1-j)) 0 at hx
    rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse];omega),List.getElem_reverse] at hx
    simp only [show u.length-1-(o+(d-1-j)) = j by omega, show d-1-(d-1-j)=j by omega] at hx
    rw [List.getElem_take,hx]
    by_cases hj : j < v.length
    · rw [List.getElem_append_left hj,List.getD_eq_getElem _ _ hj]
    · rw [List.getElem_append_right (by omega),List.getElem_replicate,List.getD_eq_default _ _ (by omega)]
  have val : Nat.ofDigits 10 (u.take d) = m := by
    rw [e,Nat.ofDigits_append,zeros,Nat.mul_zero,Nat.add_zero]
    exact Nat.ofDigits_digits _ _
  have eq : a (i+1) = Nat.ofDigits 10 (u.take d ++ u.drop d) := by
    rw [List.take_append_drop]
    exact (Nat.ofDigits_digits _ _).symm
  refine ⟨i+1,by omega,?_⟩
  rw [eq,Nat.ofDigits_append,hl,val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]
end Suffix303

theorem OMA.solution : OMA.R_oeis_a303462_R1_H2_R2.H1 := by
  intro d m _ hm
  obtain ⟨n,hn,h⟩ := Suffix303.residue d m 0 hm
  exact ⟨n,hn,h⟩
