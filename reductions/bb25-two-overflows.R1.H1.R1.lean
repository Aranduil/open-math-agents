import OMAReductions.R_bb25_two_overflows_R1

-- Credit: @PythonProgrammer77
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8bd6caa301f3abf2c2e19b0ae6e9a8a634ddd986/reductions/bb25-two-overflows.R1.lean
-- Credit: @MattGaiser for the scan model and the logarithmic envelopes.
-- Machine 1RB2RB4LA2RA1LA_2LA4RA3LA---3RA, statement by @thatoneguy006.

/-!
# A fixed number of columns for the two overflow tests

At scale k use W = 3k-4 columns, all initialized to 10. After an ordinary
scan the width does not change. For each shifted scan discard any excess
over the input length. H1 asks that the ordinary scans miss the last
column. H2 asks for W overflow events from the shifted scans in total.

The key congruence is exact commutation of an odd scan with appending 10.
Even if the last bit is true, the extra input pair supplies precisely the
same new bit as the unpaired case. Both the output up to padding and the
length increment can thus be recovered without tracking the evolving width.
The finite tests below are sufficient conditions. Neither test refers to
the growing orbit. The proof also gives the ordinary read bound on it.
Separately, growth proves 4(n+1) ≤ 2^m unconditionally for the m pairs
after n rounds. Read the first bit of each pair as a binary digit, least
significant first, and append a high 1. The two ordinary scans conserve
this number. Each shifted scan gains at least 4 from the two initial
zero control bits, even if it creates a new pair.
-/

namespace OMA.R_bb25_two_overflows_R1_H1_R1

open Finset

/-- The two ordinary reads avoid the final column. -/
def H1 : Prop :=
    let go := fun w : List Bool =>
      List.rec (motive := fun _ => Option Bool → List Bool × ℕ)
        (fun p => match p with
          | none => ([],1)
          | some a => ([a,!a,false],0))
        (fun x xs recFn p => match p with
          | none =>
            let z := recFn (some x)
            (z.1,z.2+1)
          | some a =>
            if a && !x then (true :: true :: xs,1) else
            let z := recFn none
            (a :: (if a then false else x) :: z.1,z.2+1)) w none
    let f := fun w => (go w).1
    let trim := fun z : List Bool => (f z).take z.length
    let start := fun w => false :: f (f w)
    let tick := fun w => (trim (trim (start w))).tail
    ∀ k : ℕ, 4 ≤ k →
      let W := 3*k-4
      let z := fun n : ℕ => tick^[n] (List.replicate W [true,false]).flatten
      ∀ n : ℕ, n < 2^k-1 →
        (go (z n)).2 < 2*W ∧ (go (f (z n))).2 < 2*W

/-- Count the discarded bits in both shifted scans. Each overflow discards two. -/
def H2 : Prop :=
    let go := fun w : List Bool =>
      List.rec (motive := fun _ => Option Bool → List Bool × ℕ)
        (fun p => match p with
          | none => ([],1)
          | some a => ([a,!a,false],0))
        (fun x xs recFn p => match p with
          | none =>
            let z := recFn (some x)
            (z.1,z.2+1)
          | some a =>
            if a && !x then (true :: true :: xs,1) else
            let z := recFn none
            (a :: (if a then false else x) :: z.1,z.2+1)) w none
    let f := fun w => (go w).1
    let trim := fun z : List Bool => (f z).take z.length
    let start := fun w => false :: f (f w)
    let tick := fun w => (trim (trim (start w))).tail
    ∀ k : ℕ, 4 ≤ k →
      let W := 3*k-4
      let z := fun n : ℕ => tick^[n] (List.replicate W [true,false]).flatten
      let extra := fun v : List Bool => (f v).length - v.length
      2*W ≤ ∑ n ∈ range (2^k-1), (extra (start (z n)) + extra (trim (start (z n))))

section Scans

variable (g : List Bool → List Bool × ℕ)
  (empty : g [] = ([],1))
  (one : ∀ a, g [a] = ([a,!a,false],1))
  (pair : ∀ a b u, g (a :: b :: u) =
    if a && !b then (true :: true :: u,2) else
      (a :: (if a then false else b) :: (g u).1,(g u).2+2))

lemma last_pair (a b : Bool) (u : List Bool) (h : u ≠ []) :
    (a :: b :: u).getLast? = u.getLast? := by
  cases u with
  | nil => contradiction
  | cons => rfl

include empty pair in
lemma even_scan (w : List Bool) (e : w.length % 2 = 0) :
    (g w).1.length = w.length ∧
    (∀ t : List Bool, t.length % 2 = 0 → (g w).2 ≤ w.length ∨ (g (w++t)).2 ≤ w.length →
      g (w++t) = ((g w).1 ++ t,(g w).2)) ∧
    ((g w).2 < w.length → w.getLast? = some false → (g w).1.getLast? = some false) := by
  induction w using List.twoStepInduction with
  | nil =>
    rw [empty]
    simp only [List.length_nil]
    refine ⟨trivial, ?_, by simp⟩
    intro t et h
    have pos : 0 < (g t).2 := by
      match t with
      | [] => rw [empty]; decide
      | [a] => simp at et
      | a :: b :: u => rw [pair]; split <;> simp
    simp only [List.nil_append] at h
    omega
  | singleton a => simp at e
  | cons_cons a b u ih _ =>
    obtain ⟨l, ext, last⟩ := ih (by simp at e; omega)
    rw [pair]
    split
    · rename_i h
      refine ⟨rfl, ?_, ?_⟩
      · intro t _ _
        rw [List.cons_append, List.cons_append, pair, if_pos h]
        rfl
      · intro lt endw
        by_cases he : u = []
        · subst u; simp at lt
        simpa only [last_pair _ _ _ he] using endw
    · rename_i h
      refine ⟨by simp [l], ?_, ?_⟩
      · intro t et ht
        rw [List.cons_append, List.cons_append, pair, if_neg h] at ht ⊢
        simp only [List.length_cons] at ht
        rw [ext t et (by omega)]
        rfl
      · intro lt endw
        simp only [List.length_cons] at lt
        have hn : u ≠ [] := by rintro rfl; simp at lt
        have hn' : (g u).1 ≠ [] := fun h0 => hn (List.eq_nil_of_length_eq_zero (by rw [← l,h0]; rfl))
        have hu : u.getLast? = some false := by simpa only [last_pair _ _ _ hn] using endw
        rw [last_pair _ _ _ hn']; exact last (by omega) hu

include one pair in
lemma odd_scan (w : List Bool) (e : w.length % 2 = 1) :
    w.length ≤ (g w).1.length ∧ (g w).1.length % 2 = 1 ∧
    (g (w ++ [true,false])).1 = (g w).1 ++ [true,false] ∧
    (w.getLast? = some false →
      ∃ t : List Bool, t.length = w.length ∧ t.getLast? = some false ∧
        ((g w).1 = t ∨ (g w).1 = t ++ [true,false])) := by
  induction w using List.twoStepInduction with
  | nil => simp at e
  | singleton a =>
    cases a <;> simp only [List.cons_append,List.nil_append,pair,one] <;>
      refine ⟨by decide,by decide,rfl,?_⟩
    · intro _
      exact ⟨[false],rfl,rfl,Or.inr rfl⟩
    · intro h; contradiction
  | cons_cons a b u ih _ =>
    have hn : u ≠ [] := by rintro rfl; simp at e
    obtain ⟨l, o, p, last⟩ := ih (by simp at e; omega)
    rw [List.cons_append, List.cons_append,pair,pair]
    split
    · refine ⟨le_rfl, e, rfl, ?_⟩
      intro he
      exact ⟨true :: true :: u,rfl, by simpa only [last_pair _ _ _ hn] using he, Or.inl rfl⟩
    · simp only [List.length_cons] at e ⊢
      refine ⟨by omega,by omega,?_,?_⟩
      · simp only [p,List.cons_append]
      · intro he
        rw [last_pair _ _ _ hn] at he
        obtain ⟨t,lt,ht,eq⟩ := last he
        have tn : t ≠ [] := by rintro rfl; contradiction
        refine ⟨a :: (if a then false else b) :: t, by simp [lt], last_pair _ _ _ tn |>.trans ht, ?_⟩
        rcases eq with eq|eq
        · exact Or.inl (by rw [eq])
        · exact Or.inr (by rw [eq]; rfl)

include empty pair in
lemma even_read (w : List Bool) (e : w.length % 2 = 0) (h : (g w).2 ≤ w.length) :
    (g w).2 % 2 = 0 := by
  induction w using List.twoStepInduction with
  | nil => simp [empty] at h
  | singleton => simp at e
  | cons_cons a b u ih _ =>
    rw [pair] at h ⊢
    split
    · norm_num
    · rename_i hn
      rw [if_neg hn] at h
      simp only [List.length_cons] at e h
      have := ih (by omega) (by omega)
      omega

end Scans

section Padding

variable {g : List Bool → List Bool × ℕ} {P : ℕ → List Bool}
    (nilg : g [] = ([],1)) (one : ∀ a, g [a] = ([a,!a,false],1))
    (pair : ∀ a b u, g (a :: b :: u) =
      if a && !b then (true :: true :: u,2) else
        (a :: (if a then false else b) :: (g u).1,(g u).2+2))
    (p0 : P 0 = []) (ps : ∀ i, P (i+1) = [true,false] ++ P i)

include p0 ps in
lemma plen (i : ℕ) : (P i).length = 2*i := by
  induction i with
  | zero => simp [p0]
  | succ i ih => rw [ps,List.length_append,ih]; simp; omega

include one pair p0 ps in
lemma pad_odd (a : List Bool) (ha : a.length % 2 = 1) (i : ℕ) :
    (g (a ++ P i)).1 = (g a).1 ++ P i := by
  induction i generalizing a with
  | zero => simp [p0]
  | succ i ih =>
    rw [ps, ← List.append_assoc, ih (a ++ [true,false]) (by simp; omega),
      (odd_scan g one pair a ha).2.2.1,List.append_assoc]

include nilg pair p0 ps in
lemma match_even {a b : List Bool} (ea : a.length % 2 = 0) (eb : b.length % 2 = 0)
    (hb : b.getLast? = some false) (r : ∃ i j, a ++ P i = b ++ P j)
    (sb : (g b).2 < b.length) (sa : (g b).2 ≤ a.length ∨ (g a).2 ≤ a.length) :
    (g a).1.length = a.length ∧ (g b).1.length = b.length ∧
    (g b).1.getLast? = some false ∧ (g a).2 = (g b).2 ∧
    ∃ i j, (g a).1 ++ P i = (g b).1 ++ P j := by
  obtain ⟨i,j,eq⟩ := r
  obtain ⟨la, xa,_⟩ := even_scan g nilg pair a ea
  obtain ⟨lb, xb,last⟩ := even_scan g nilg pair b eb
  have ext := xb (P j) (by rw [plen p0 ps]; omega) (.inl sb.le)
  rw [← eq] at ext
  have h : (g a).2 ≤ a.length ∨ (g (a ++ P i)).2 ≤ a.length := by rw [ext]; exact sa.symm
  rw [xa (P i) (by rw [plen p0 ps]; omega) h] at ext
  exact ⟨la,lb,last sb hb,(Prod.mk.inj ext).2,i,j,(Prod.mk.inj ext).1⟩

include one pair p0 ps in
lemma match_odd {a b : List Bool} (ea : a.length % 2 = 1) (eb : b.length % 2 = 1)
    (hb : b.getLast? = some false) (r : ∃ i j, a ++ P i = b ++ P j) :
    let t := (g b).1.take b.length
    (g a).1.length % 2 = 1 ∧ t.length = b.length ∧ t.getLast? = some false ∧
    (g a).1.length = a.length + ((g b).1.length - b.length) ∧
    ∃ i j, (g a).1 ++ P i = t ++ P j := by
  intro t
  obtain ⟨i,j,eq⟩ := r
  have E := congrArg (fun w => (g w).1) eq
  rw [pad_odd one pair p0 ps a ea, pad_odd one pair p0 ps b eb] at E
  obtain ⟨le,ao,_⟩ := odd_scan g one pair a ea
  obtain ⟨u,lu,hu,form⟩ := (odd_scan g one pair b eb).2.2.2 hb
  have tu : t = u := by
    unfold t
    rcases form with h|h <;> rw [h, ← lu] <;> simp
  rw [tu]
  refine ⟨ao,lu,hu,?_,?_⟩
  · have c := congrArg List.length eq
    have c' := congrArg List.length E
    simp only [List.length_append] at c c'
    omega
  · rcases form with h|h
    · exact ⟨i,j,by rw [E,h]⟩
    · exact ⟨i,j+1,by rw [E,h,ps,List.append_assoc]⟩

include nilg pair p0 ps in
lemma ordinary {a b : List Bool} (ea : a.length % 2 = 0) (eb : b.length % 2 = 0)
    (hb : b.getLast? = some false) (r : ∃ i j, a ++ P i = b ++ P j)
    (sb : (g b).2 < b.length ∧ (g (g b).1).2 < b.length)
    (sa : ((g b).2 ≤ a.length ∧ (g (g b).1).2 ≤ a.length) ∨
      (g a).2 ≤ a.length ∧ (g (g a).1).2 ≤ a.length) :
    (g a).2 = (g b).2 ∧ (g (g a).1).2 = (g (g b).1).2 ∧
    (g (g a).1).1.length = a.length ∧ (g (g b).1).1.length = b.length ∧
    (g (g b).1).1.getLast? = some false ∧
    ∃ i j, (g (g a).1).1 ++ P i = (g (g b).1).1 ++ P j := by
  obtain ⟨la,lb,last,c,r'⟩ := match_even nilg pair p0 ps ea eb hb r sb.1 (by omega)
  obtain ⟨l'a,l'b,h,c',q⟩ := match_even nilg pair p0 ps (a:=(g a).1)
    (by omega) (by omega) last r' (by omega) (by omega)
  exact ⟨c,c',l'a.trans la,l'b.trans lb,h,q⟩

include nilg one pair p0 ps in
lemma couple (W : ℕ) (hw : 2 ≤ W)
    (a b : ℕ → List Bool) (start : List Bool → List Bool)
    (si : ∀ x, start x = false :: (g (g x).1).1)
    (trim : List Bool → List Bool) (ti : ∀ z, trim z = (g z).1.take z.length)
    (a0 : a 0 = [true,false,true,false]) (b0 : b 0 = P W)
    (aS : ∀ i, a (i+1) = (g (g (start (a i))).1).1.tail)
    (bS : ∀ i, b (i+1) = (trim (trim (start (b i)))).tail)
    (n : ℕ)
    (ha : ∀ i < n, (g (a i)).2 ≤ (a i).length ∧ (g (g (a i)).1).2 ≤ (a i).length)
    (hb : ∀ i < n, (g (b i)).2 < 2*W ∧ (g (g (b i)).1).2 < 2*W) :
    (a n).length % 2 = 0 ∧ (b n).length = 2*W ∧ (b n).getLast? = some false ∧
    (∃ i j, a n ++ P i = b n ++ P j) ∧
    (a n).length = 4 + ∑ i ∈ range n,
      (((g (start (b i))).1.length - (start (b i)).length) +
        ((g (trim (start (b i)))).1.length - (trim (start (b i))).length)) := by
  induction n with
  | zero =>
    have endp : ∀ i, (P (i+1)).getLast? = some false := by
      intro i
      induction i with
      | zero => rw [ps,p0]; rfl
      | succ i ih =>
        have ne : P (i+1) ≠ [] := fun z => by rw [z] at ih; contradiction
        rw [ps (i+1)]
        exact (last_pair _ _ _ ne).trans ih
    rw [a0,b0,range_zero,sum_empty]
    refine ⟨rfl,plen p0 ps _,?_,⟨W-2,0,?_⟩,rfl⟩
    · simpa [Nat.sub_add_cancel (show 1 ≤ W by omega)] using endp (W-1)
    · rw [p0,List.append_nil]
      conv => rhs; rw [show W = W-2+1+1 by omega,ps,ps]
      rfl
  | succ n ih =>
    obtain ⟨ea,lb,endb,r,tot⟩ := ih (fun i h => ha i (by omega)) (fun i h => hb i (by omega))
    have sb := hb n (by omega)
    rw [← lb] at sb
    obtain ⟨_,_,la',lb',endb',r'⟩ := ordinary nilg pair p0 ps ea (by omega) endb r sb
      (.inr (ha n (by omega)))
    have la : (start (a n)).length = (a n).length+1 := by rw [si,List.length_cons,la']
    have lz : (start (b n)).length = 2*W+1 := by rw [si,List.length_cons,lb',lb]
    have ze : (start (b n)).getLast? = some false := by
      rw [si]
      generalize he : (g (g (b n)).1).1 = z at *
      cases z with
      | nil => contradiction
      | cons => exact endb'
    have rz : ∃ i j, start (a n) ++ P i = start (b n) ++ P j := by
      obtain ⟨i,j,h⟩ := r'
      exact ⟨i,j,by rw [si,si,List.cons_append,List.cons_append,h]⟩
    have first := match_odd one pair p0 ps (a:=start (a n)) (by omega) (by omega) ze rz
    dsimp only at first
    rw [← ti] at first
    obtain ⟨e,l,t,c,q⟩ := first
    have second := match_odd one pair p0 ps e (by omega) t q
    dsimp only at second
    rw [← ti] at second
    obtain ⟨e',l',t',c',i,j,h⟩ := second
    rw [aS,bS,sum_range_succ]
    refine ⟨?_,?_,?_,⟨i,j,?_⟩,?_⟩
    · rw [List.length_tail]; omega
    · rw [List.length_tail]; omega
    · generalize hq : trim (trim (start (b n))) = w at t' l' ⊢
      match w with
      | [] => contradiction
      | [x] => simp at l'; omega
      | x::y::u => exact t'
    · have drop := congrArg List.tail h
      have na : (g (g (start (a n))).1).1 ≠ [] := by intro he; rw [he] at e'; contradiction
      have nb : trim (trim (start (b n))) ≠ [] := by intro he; rw [he] at t'; contradiction
      simpa only [List.tail_append_of_ne_nil na,List.tail_append_of_ne_nil nb] using drop
    · rw [List.length_tail]; omega

end Padding


/- The finite tests suffice for both logarithmic envelopes. -/
set_option maxHeartbeats 2000000 in
theorem both (reads : H1) (mass : H2) :
    OMA.R_bb25_two_overflows_R1.H1 ∧ OMA.R_bb25_two_overflows_R1.H2 := by
  let go := fun w : List Bool =>
    List.rec (motive := fun _ => Option Bool → List Bool × ℕ)
      (fun p => match p with
        | none => ([],1)
        | some a => ([a,!a,false],0))
      (fun x xs recFn p => match p with
        | none =>
          let z := recFn (some x)
          (z.1,z.2+1)
        | some a =>
          if a && !x then (true :: true :: xs,1) else
          let z := recFn none
          (a :: (if a then false else x) :: z.1,z.2+1)) w none
  let f := fun w => (go w).1
  let next := fun w => (f (f (false :: f (f w)))).tail
  let orbit := fun n : ℕ => next^[n] [true,false,true,false]
  let bound := fun n : ℕ => 2 * (if n < 4 then n+2 else 3 * (n+1).log2 - 2)
  let start := fun w => false :: f (f w)
  let trim := fun z : List Bool => (f z).take z.length
  let tick := fun w => (trim (trim (start w))).tail
  let P := fun W => (List.replicate W [true,false]).flatten
  let z := fun k (n : ℕ) => tick^[n] (P (3*k-4))
  let extra := fun v : List Bool => (f v).length - v.length
  have p0 : P 0 = [] := rfl
  have ps (i : ℕ) : P (i+1) = [true,false] ++ P i := by
    simp only [P,List.replicate_succ,List.flatten_cons]
  have nilg : go [] = ([],1) := rfl
  have one (a : Bool) : go [a] = ([a,!a,false],1) := by cases a <;> rfl
  have pair (a b : Bool) (u : List Bool) : go (a :: b :: u) =
      if a && !b then (true :: true :: u,2) else
        (a :: (if a then false else b) :: (go u).1,(go u).2+2) := by
    cases a <;> cases b <;> rfl
  have x (k : ℕ) (hk : 4 ≤ k) (i : ℕ) (hi : i < 2^k-1) :
      (go (z k i)).2 < 2*(3*k-4) ∧ (go (f (z k i))).2 < 2*(3*k-4) :=
    reads k hk i hi
  have y (k : ℕ) (hk : 4 ≤ k) :
      2*(3*k-4) ≤ ∑ i ∈ range (2^k-1),
        (extra (start (z k i)) + extra (trim (start (z k i)))) := mass k hk
  have step (i : ℕ) : orbit (i+1) = (f (f (start (orbit i)))).tail :=
    Function.iterate_succ_apply' _ _ _
  have grow : Monotone (fun i => (orbit i).length) := by
    apply monotone_nat_of_le_succ
    intro i
    have len (w : List Bool) : w.length ≤ (f w).length :=
      (OMA.R_bb25_two_overflows_R1.sizes w).1
    have l := len (orbit i)
    have m := len (f (orbit i))
    have j := len (start (orbit i))
    have q := len (f (start (orbit i)))
    have u : (start (orbit i)).length = (f (f (orbit i))).length+1 := rfl
    simp only [step,List.length_tail]
    omega
  have all (n : ℕ) :
      bound n ≤ (orbit n).length ∧
      (go (orbit n)).2 ≤ bound n ∧ (go (f (orbit n))).2 ≤ bound n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n < 15
      · interval_cases n <;> decide +kernel
      let j := (n+1).log2
      have hj : 4 ≤ j := by
        by_contra! h
        have t := (Nat.log2_lt (n:=n+1) (by omega)).mp h
        omega
      have l : 2^j - 1 ≤ n := by
        have := Nat.log2_self_le (n:=n+1) (by omega)
        unfold j
        omega
      have u : n < 2^(j+1)-1 := by
        have := Nat.lt_log2_self (n:=n+1)
        unfold j
        omega
      have b : bound n = 2*(3*j-2) := by
        simp only [bound,if_neg (show ¬n<4 by omega),j]
      have safe (i : ℕ) (hi : i < n) :
          (go (orbit i)).2 ≤ (orbit i).length ∧ (go (f (orbit i))).2 ≤ (orbit i).length := by
        obtain ⟨a,c,d⟩ := ih i hi
        exact ⟨c.trans a,d.trans a⟩
      have sim (k : ℕ) (hk : 4 ≤ k) (t : ℕ) (tn : t ≤ n) (tk : t ≤ 2^k-1) :=
        couple nilg one pair p0 ps (3*k-4) (by omega) orbit (z k) start
          (fun _ => rfl) trim (fun _ => rfl) rfl rfl step
          (fun i => Function.iterate_succ_apply' _ _ _) t
          (fun i hi => safe i (hi.trans_le tn)) (fun i hi => x k hk i (hi.trans_le tk))
      have low : bound n ≤ (orbit n).length := by
        apply le_trans _ (grow l)
        obtain ⟨_,_,_,_,e⟩ := sim j hj _ l le_rfl
        change (orbit (2^j-1)).length = 4 + ∑ i ∈ range (2^j-1),
          (extra (start (z j i)) + extra (trim (start (z j i)))) at e
        change bound n ≤ (orbit (2^j-1)).length
        rw [b,e]
        have ym := y j hj
        omega
      obtain ⟨ea,sz,en,r,_⟩ := sim (j+1) (by omega) n le_rfl u.le
      have sb := x (j+1) (by omega) n u
      rw [← sz] at sb
      have ev : (z (j+1) n).length % 2 = 0 := by omega
      have e1 := even_read go nilg pair _ ev sb.1.le
      have lz : (f (z (j+1) n)).length = (z (j+1) n).length :=
        (even_scan go nilg pair _ ev).1
      have e2 := even_read go nilg pair (f (z (j+1) n)) (by omega) (by omega)
      have lim : (go (z (j+1) n)).2 ≤ bound n ∧ (go (f (z (j+1) n))).2 ≤ bound n := by omega
      obtain ⟨e,e',_⟩ := ordinary nilg pair p0 ps ea (by omega) en r sb (.inl ⟨lim.1.trans low,lim.2.trans low⟩)
      refine ⟨low,?_,?_⟩
      · rw [e]; exact lim.1
      · change (go (go (orbit n)).1).2 ≤ bound n
        rw [e']
        change (go (f (z (j+1) n))).2 ≤ bound n
        exact lim.2
  exact ⟨fun n => (all n).1,fun n => (all n).2⟩

theorem main : H1 → H2 → OMA.R_bb25_two_overflows_R1.H1 :=
  fun h q => (both h q).1

section Numerical

variable {g : List Bool → List Bool × ℕ} {V : List Bool → ℕ}
    (nilg : g [] = ([],1)) (one : ∀ a, g [a] = ([a,!a,false],1))
    (pair : ∀ a b u, g (a :: b :: u) =
      if a && !b then (true :: true :: u,2) else
        (a :: (if a then false else b) :: (g u).1,(g u).2+2))
    (vs : ∀ a, V [a] = 1)
    (vp : ∀ a b t, V (a :: b :: t) = 2*V t + (if b then 1 else 0))

include nilg pair vs vp in
lemma conserved (w : List Bool) (he : w.length % 2 = 0) :
    V (false :: (g w).1) = V (false :: w) := by
  induction w using List.twoStepInduction with
  | nil => rw [nilg]
  | singleton => simp at he
  | cons_cons a b u ih _ =>
    have ih' := ih (by simp at he; omega)
    have aux (x : Bool) (t : List Bool) : V (x :: t) = V (false :: t) := by
      cases t with
      | nil => rw [vs,vs]
      | cons => rw [vp,vp]
    rw [pair]
    split
    · rename_i h
      have ha : a = true := (Bool.and_eq_true _ _).mp h |>.1
      rw [vp,vp,aux true,aux b,ha]
    · rw [vp,vp,aux (if a then false else b),aux b,ih']

include one pair vs vp in
lemma advance_odd (w : List Bool) (he : w.length % 2 = 1) :
    V w + 1 ≤ V (g w).1 := by
  induction w using List.twoStepInduction with
  | nil => simp at he
  | singleton a =>
    rw [one,vs,vp,vs]; omega
  | cons_cons a b u ih _ =>
    have ih' := ih (by simp at he; omega)
    rw [pair]
    split
    · rename_i h
      have hb : b = false := by simp at h; exact h.2
      rw [vp,vp,hb]; simp
    · rw [vp,vp]; split_ifs <;> omega

include one pair vs vp in
lemma double_zero (w : List Bool) (even : w.length % 2 = 0) :
    ∃ t : List Bool, (g (false :: true :: false :: w)).1 = false :: true :: false :: t ∧
      t.length % 2 = 0 ∧
      V (false :: true :: false :: w) + 4 ≤ V (false :: true :: false :: t) := by
  have parity := (odd_scan g one pair (false :: true :: false :: w) (by simp; omega)).2.1
  cases w with
  | nil =>
    simp only [pair,Bool.false_and, Bool.false_eq_true, if_false,one] at parity ⊢
    refine ⟨[true,false],rfl,by decide,?_⟩
    rw [vp,vp,vp,vs]; norm_num
  | cons x u =>
    have inc := advance_odd one pair vs vp u (by simp at even; omega)
    simp only [pair,Bool.false_and, Bool.false_eq_true, if_false,List.length_cons] at parity ⊢
    refine ⟨x :: (g u).1,rfl,by simp; omega,?_⟩
    simp only [vp]; omega

include vs vp in
lemma cap (w : List Bool) (he : w.length % 2 = 1) :
    V w + 1 ≤ 2^(w.length/2+1) := by
  induction w using List.twoStepInduction with
  | nil => simp at he
  | singleton => rw [vs]; norm_num
  | cons_cons a b u ih _ =>
    have ih' := ih (by simp at he; omega)
    rw [vp,show (a :: b :: u).length/2+1 = u.length/2+1+1 by simp; omega,pow_succ]
    split <;> omega

end Numerical


/-- Without any of the finite tests, every n rounds require at least
log₂(4(n+1)) pairs. This is the projected first track with a high sentinel. -/
theorem growth :
    let go := fun w : List Bool =>
      List.rec (motive := fun _ => Option Bool → List Bool × ℕ)
        (fun p => match p with
          | none => ([],1)
          | some a => ([a,!a,false],0))
        (fun x xs recFn p => match p with
          | none =>
            let z := recFn (some x)
            (z.1,z.2+1)
          | some a =>
            if a && !x then (true :: true :: xs,1) else
            let z := recFn none
            (a :: (if a then false else x) :: z.1,z.2+1)) w none
    let f := fun w => (go w).1
    let next := fun w => (f (f (false :: f (f w)))).tail
    let orbit := fun n : ℕ => next^[n] [true,false,true,false]
    ∀ n : ℕ, 4*(n+1) ≤ 2^((orbit n).length/2) := by
  intro g f next orbit
  let V := fun z : List Bool =>
    List.rec (motive := fun _ => Bool → ℕ)
      (fun _ => 1)
      (fun x _ r b => if b then r false else 2*r true + if x then 1 else 0)
      z true
  have vs (x : Bool) : V [x] = 1 := rfl
  have vp (x y : Bool) (u : List Bool) :
      V (x :: y :: u) = 2*V u + (if y then 1 else 0) := rfl
  have nilg : g [] = ([],1) := rfl
  have one (a : Bool) : g [a] = ([a,!a,false],1) := by cases a <;> rfl
  have pair (a b : Bool) (u : List Bool) : g (a :: b :: u) =
      if a && !b then (true :: true :: u,2) else
        (a :: (if a then false else b) :: (g u).1,(g u).2+2) := by
    cases a <;> cases b <;> rfl
  have inv (n : ℕ) : ∃ t : List Bool, orbit n = true :: false :: t ∧ t.length % 2 = 0 ∧
      8*n+7 ≤ V (false :: orbit n) := by
    induction n with
    | zero => exact ⟨[true,false],rfl,by decide,le_rfl⟩
    | succ n ih =>
      obtain ⟨t,ht,e,c⟩ := ih
      rw [ht] at c
      have pre : f (f (true :: false :: t)) = true :: false :: f t := by
        change (g (g (true :: false :: t)).1).1 = _
        rw [pair]; simp only [Bool.not_false,Bool.and_self,if_true]; rw [pair]; rfl
      have ef : (f t).length % 2 = 0 := by
        change (g t).1.length % 2 = 0
        rw [(even_scan g nilg pair t e).1,e]
      have keep : V (false :: f t) = V (false :: t) := conserved nilg pair vs vp t e
      obtain ⟨u,hu,eu,c1⟩ := double_zero one pair vs vp (f t) ef
      obtain ⟨v,hv,ev,c2⟩ := double_zero one pair vs vp u eu
      have h : orbit (n+1) = true :: false :: v := by
        change next^[n+1] [true,false,true,false] = _
        rw [Function.iterate_succ_apply']
        change (g (g (false :: f (f (orbit n)))).1).1.tail = _
        rw [ht,pre,hu,hv]; rfl
      refine ⟨v,h,ev,?_⟩
      rw [h]
      have eq : V (false :: true :: false :: f t) = V (false :: true :: false :: t) := by
        exact congrArg (fun x : ℕ => 2*x+1) keep
      omega
  intro n
  obtain ⟨t,ht,e,c⟩ := inv n
  have top := cap vs vp (false :: orbit n) (by rw [ht]; simp; omega)
  rw [show (false :: orbit n).length/2 = (orbit n).length/2 by rw [ht]; simp; omega,
    pow_succ] at top
  omega

end OMA.R_bb25_two_overflows_R1_H1_R1
